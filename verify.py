"""Verify release hashes and inspect the recorded Lean checks. Python 3.10+."""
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
    checked, files = inventory(BASE), inventory(LEAN)
    require({"verify.py", "lean/SHA256SUMS", "LICENSE", "paper/affine.pdf"} <= checked.keys(),
            "Incomplete release inventory")
    require({k[5:]: h for k, h in checked.items() if k.startswith("lean/") and
             k != "lean/SHA256SUMS"} == files, "Inconsistent proof inventories")
    require({"Challenge.lean", "Solution.lean", "check.py", "endpoints.txt",
             "comparator.json", "formalization.yaml", "receipt.json",
             "proof-output.txt", "lean-toolchain", "lakefile.toml", "lake-manifest.json"}
            <= files.keys(), "Incomplete proof files")
    # Use the same record parser as the checker without starting Lean.
    import importlib.util
    spec = importlib.util.spec_from_file_location("ramsey_check", LEAN / "check.py")
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    record = json.loads((LEAN / "receipt.json").read_text(encoding="utf8"))
    require(record["source_sha256"] == checker.inputs(), "Proof inputs differ from receipt")
    require(record["toolchain"] == (LEAN / "lean-toolchain").read_text().strip(),
            "Unexpected toolchain")
    modules = checker.proof_modules()
    require(len(modules) == 162 and record["module_replay"] == modules,
            "Proof module list or replay record changed")
    inspected = checker.parse_axioms((LEAN / "proof-output.txt").read_text(encoding="utf8"))
    require(record["axiom_dependencies"] == inspected, "Axiom audit does not match")
    require(record["configuration"] == checker.configuration(), "Different Comparator targets")
    require(record["judgement"] == "accepted" and record["sandboxed"] is True,
            "Missing sandboxed acceptance")
    require(record["kernel_judgements"] == dict.fromkeys(checker.KERNELS, "success"),
            "Missing kernel verdict")
    require(record["stages"] == dict.fromkeys(checker.STAGES, "success"),
            "Missing Comparator stage")
    print(f"Files matching SHA-256: {len(checked)}")
    print(f"Recorded proof replay: {len(modules)} modules, {len(inspected)} theorem axiom sets.")
    print("Recorded comparison: three statements accepted by Lean, con-ron and NanoDa.")
    print("This reads stored evidence. Use lean/check.py for a new proof check.")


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
