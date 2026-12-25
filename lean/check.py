"""Build the Ramsey proof, check its axiom dependencies and run sandboxed Comparator."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CLAIMS = ["ThreeColourRamsey." + n for n in ("uniform", "eventual", "root")]
TOOLS = {"nanoda": "nanoda_bin", "con-ron": "con-ron"}
KERNELS = {"Lean default", *TOOLS}
STAGES = ("resolve_dependencies", "build_challenge", "build_solution",
          "export_challenge", "export_solution", "compare_statements", "check_axioms")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def command(*args, capture=False):
    return subprocess.run(args, cwd=HERE, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def inputs():
    files = [*HERE.glob("*.lean"), *(HERE / n for n in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        "comparator.json", "endpoints.txt"))]
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(files)}


def configuration():
    cfg = json.loads((HERE / "comparator.json").read_text())
    require(cfg == {"challenge_module": "Challenge", "solution_module": "Solution",
                    "theorem_names": CLAIMS, "definition_names": [],
                    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]},
            "Unexpected comparison targets or options")
    return cfg


def proof_modules():
    return sorted(p.stem for p in HERE.glob("*.lean") if p.stem != "Challenge")


def dependencies():
    roots = set()
    for path in HERE.glob("*.lean"):
        roots.update(re.findall(r"^(?:public )?import (Mathlib\.[\w.]+)$",
                                path.read_text(), flags=re.M))
    return sorted(roots)


def parse_axioms(text):
    names = (HERE / "endpoints.txt").read_text().splitlines() + CLAIMS
    hits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
    require(len(hits) == len(names) == 10 and {n for n, _ in hits} == set(names),
            "Incomplete axiom audit")
    result = {n: sorted(x.strip() for x in s.split(",")) for n, s in hits}
    require(all(set(xs) <= AXIOMS for xs in result.values()), "Unexpected axiom")
    return result


def check_report(raw):
    require(raw["sandboxed"] is True and raw["judgement"] == "accepted",
            "Comparator did not accept the proof in its sandbox")
    report = raw["report"]
    cfg = report["config"]
    for name, value in configuration().items():
        require(cfg[name] == value, f"Unexpected Comparator field {name}")
    for key in STAGES:
        require(report[key]["judgement"] == "success", f"Failed step {key}")
    kernels = report["kernel_reports"]
    require(set(kernels) == KERNELS, "Missing or extra kernel")
    for name, obj in kernels.items():
        require(obj["judgement"] == "success", f"Kernel failure in {name}")
    return {name: kernels[name]["judgement"] for name in sorted(kernels)}


def compare(tmp):
    cfg = configuration()
    prefix = Path(command("lean", "--print-prefix", capture=True).strip())
    cfg["external_kernels"] = {key: [str(prefix / "bin" / exe)]
                               for key, exe in TOOLS.items()}
    path = tmp / "kernels.json"
    path.write_text(json.dumps(cfg))
    proc = subprocess.run(["lake", "comparator", "--config", path, "--json"],
                          cwd=HERE, text=True, stdout=subprocess.PIPE)
    if proc.returncode:
        print(proc.stdout, file=sys.stderr)
        proc.check_returncode()
    return check_report(json.loads(proc.stdout))


def check_replay(text):
    modules = [line.removeprefix("replaying ") for line in text.splitlines()
               if line.startswith("replaying ")]
    require(sorted(modules) == proof_modules(), "Incomplete module replay")
    return len(modules)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true",
                        help="Use the existing Mathlib cache instead of fetching it.")
    parser.add_argument("--replay-modules", action="store_true",
                        help="Also replay each proof module with leanchecker.")
    args = parser.parse_args()
    require(sys.version_info >= (3, 10), "Use Python 3.10 or newer")
    require(shutil.which("bwrap"), "Linux with bubblewrap is required")
    before = inputs()
    configuration()
    version = command("lean", "--version", capture=True).strip()
    require("version 4.37.1," in version, "Expected Lean 4.37.1")
    print(version, flush=True)
    if not args.cached:
        command("lake", "exe", "cache", "get", *dependencies())
    command("lake", "--wfail", "build", "Solution")
    command("lake", "build", "Challenge")
    with tempfile.TemporaryDirectory() as dirname:
        tmp = Path(dirname)
        names = (HERE / "endpoints.txt").read_text().splitlines() + CLAIMS
        audit = tmp / "Inspect.lean"
        audit.write_text("import Solution\n" + "".join(f"#print axioms {n}\n" for n in names))
        found = parse_axioms(command("lake", "env", "lean", audit, capture=True))
        print(f"Standard axiom check passed for {len(found)} theorems.", flush=True)
        print("Comparing statements and checking the proof in three kernels.", flush=True)
        print(json.dumps(compare(tmp), sort_keys=True), flush=True)
        if args.replay_modules:
            text = command("lake", "env", "leanchecker", "--verbose",
                           *proof_modules(), capture=True)
            print(f"Additional replay passed for {check_replay(text)} modules.")
    require(inputs() == before, "Proof inputs changed during verification")
    print("PASS")


if __name__ == "__main__":
    main()
