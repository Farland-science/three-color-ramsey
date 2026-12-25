"""Verify release hashes and cross-check the stored Lean transcript. Python 3.10+."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent
LEAN = BASE / "lean"
ARITHMETIC = [
    [
        "compare.py",
        "examples.txt"
    ],
    [
        "check/verify.py",
        "check/receipt.txt"
    ],
    [
        "recount/planes.py",
        "recount/plane-log.txt"
    ],
    [
        "recount/curves.py",
        "recount/curve-log.txt"
    ]
]
NMODULE, NDECL, NCLAIMS = 161, 24455, 7


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(root):
    entries = {}
    for line in (root / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(m, "Invalid inventory row")
        value, name = m.groups()
        path = root / name
        require(not path.is_symlink() and path.resolve().is_relative_to(root) and
                path.is_file() and name not in entries, f"Invalid entry: {name}")
        require(digest(path) == value, f"SHA-256 mismatch: {name}")
        entries[name] = value
    return entries


def check_receipt():
    checked = inventory(BASE)
    require("verify.py" in checked and "lean/SHA256SUMS" in checked, "Wrong inventory")
    files = inventory(LEAN)
    require(all(checked.get("lean/" + n) == h for n,h in files.items()),
            "Inconsistent proof inventories")
    require({"modules.json", "receipt.json", "proof-output.txt", "endpoints.txt",
             "Replay.lean", "check.py"} <= files.keys(), "Incomplete proof files")
    manifest = json.loads((LEAN / "modules.json").read_text(encoding="utf8"))
    r = json.loads((LEAN / "receipt.json").read_text(encoding="utf8"))
    modules = manifest["order"]
    require(NMODULE == len(set(modules)) == len(modules), "Unexpected module count")
    require(set(r["objects"]) == set(modules), "Object inventory mismatch")
    require({m+".lean" for m in modules} | {"Replay.lean"} ==
            {p.name for p in LEAN.glob("*.lean")}, "Unexpected Lean source set")
    require(all(files.get(n) == h for n,h in r["sources"].items()) and
            all(m+".lean" in r["sources"] for m in modules), "Source mismatch")
    require(r["declarations"] == NDECL and r["skipped"] == 0, "Incomplete replay")
    require(r["endpoints"] == manifest["targets"] and len(r["endpoints"]) == NCLAIMS,
            "Changed statement list")
    names = (LEAN / "endpoints.txt").read_text(encoding="utf8").splitlines()
    require(names == list(r["endpoints"]), "Changed endpoint order")
    log = (LEAN / "proof-output.txt").read_text(encoding="utf8").splitlines()
    require(log == [r["lean"]] + ["Built " + m for m in modules] + r["replay"],
            "Transcript mismatch")
    a = [re.fullmatch(r"(?:claims|proof) objects (\d+) declarations (\d+) skipped 0", x)
         for x in r["replay"]]
    counts = [(int(x[1]),int(x[2])) for x in a if x]
    require(len(counts) == 2 and sum(q[0] for q in counts) == NMODULE and
            sum(q[1] for q in counts) == NDECL, "Recorded counts do not match")
    permitted = {"Classical.choice", "propext", "Quot.sound"}
    found = set()
    for line in r["replay"]:
        ax = re.fullmatch(r"(\S+) #\[(.*)\]", line)
        if ax:
            require(set(filter(None, ax[2].split(", "))) <= permitted, "Unexpected axiom")
            found.add(ax[1])
    for theorem, statement in r["endpoints"].items():
        require(f"{theorem} matches {statement}" in log and theorem in found,
                f"Missing recorded check for {theorem}")
    require(log[-1] == f"PASS {NCLAIMS} endpoints", "Missing final record")
    print(f"Files matching SHA-256: {len(checked)}")
    print(f"Stored Lean record: {NMODULE} modules, {NDECL} declarations, "
          f"0 skipped, {NCLAIMS} theorem statements.")
    print("This checks recorded evidence. For a new kernel replay see lean/README.md.")


def main():
    if not __debug__ or sys.version_info < (3,10):
        raise SystemExit("Use Python 3.10 or later, without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipts-only",action="store_true",
                        help="Skip the article calculations.")
    opt = parser.parse_args()
    check_receipt()
    if not opt.receipts_only:
        for rel,record in ARITHMETIC:
            print(f"Checking {rel} ...",flush=True)
            p = subprocess.run([sys.executable,"-B","-S",str(BASE / rel)],
                               cwd=BASE,check=True,stdout=subprocess.PIPE)
            require(p.stdout.decode("utf8").splitlines() ==
                    (BASE / record).read_text(encoding="utf8").splitlines(),
                    f"Different numerical output for {rel}")
            print(f"Matched {record}")
    print("PASS")


if __name__ == "__main__":
    main()
