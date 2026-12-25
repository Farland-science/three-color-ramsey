#!/usr/bin/env python3
"""Compile the complete source in an empty directory, then replay every local declaration.

The verifier uses an existing Lean toolchain and prebuilt pinned Mathlib. It
does not install packages, download artifacts or evaluate a numerical script.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


BASE = Path(__file__).resolve().parent
PIN = 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7'
VERSION = '4.24.0'
FLAGS = ['-j1', '-DElab.async=false', '-M4500']
BLOCKED = re.compile(
    r'\b(?:axiom|sorry|admit|unsafe|partial|sorryAx|native_decide|implemented_by)\b'
    r'|decide\s+\+native|^\s*#(?:eval|run|reduce)\b'
    r'|\bset_option (?!max(?:Heartbeats|RecDepth) [1-9][0-9]* in$)',
    flags=re.MULTILINE,
)
FAILURE = re.compile(
    r'warning:|error(?:\([^)]+\))?:|sorryAx|uncaught exception|panic|stack overflow|excluded',
    flags=re.IGNORECASE,
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(2**20), b''):
            h.update(chunk)
    return h.hexdigest()


def git(repo: Path, *args: str) -> str:
    return subprocess.check_output(
        ['git', '--no-optional-locks', '-C', str(repo), *args], text=True
    ).strip()


class Project:
    def __init__(self, lean: Path, ml: Path):
        self.lean = lean.resolve()
        self.ml = ml.resolve()
        require(self.lean.is_file() and self.ml.is_dir(), 'Missing local Lean or Mathlib')
        require((BASE / 'lean-toolchain').read_text().strip() == f'leanprover/lean4:v{VERSION}',
                'Unexpected toolchain pin')
        self.version = subprocess.check_output([str(self.lean), '--version'], text=True,
                                               cwd=BASE).strip()
        require(f'version {VERSION},' in self.version, 'Unexpected Lean version')
        meta = json.loads((BASE / 'modules.json').read_text())
        self.order = meta['order']
        self.targets = meta['targets']
        require(meta['questions'] == ['AffineStatement'] and self.order[0] == 'AffineStatement',
                'Statements must precede proofs')
        require(sorted(self.order) == sorted(p.stem for p in BASE.glob('*.lean')
                                              if p.name != 'Replay.lean'), 'Source inventory differs')
        require(len(set(self.order)) == len(self.order), 'Duplicate module')
        require(list(self.targets) == (BASE / 'endpoints.txt').read_text().splitlines(),
                'Endpoint inventory differs')
        self.paths: list[Path] = []
        self.revisions: dict[str, str] = {}
        for dep in json.loads((BASE / 'lake-manifest.json').read_text())['packages']:
            name = dep['name']
            path = self.ml if name == 'mathlib' else self.ml / '.lake/packages' / name
            if not path.is_dir():
                path = self.ml.parent / name
            require(git(path, 'rev-parse', 'HEAD') == dep['rev'], f'Wrong revision for {name}')
            require(not git(path, 'status', '--porcelain', '--untracked-files=no'),
                    f'Modified dependency {name}')
            self.revisions[name] = dep['rev']
            lib = path / '.lake/build/lib/lean'
            if lib.is_dir():
                self.paths.append(lib)
        require(self.revisions.get('mathlib') == PIN, 'Broken Mathlib pin')
        files = [name + '.lean' for name in self.order] + [
            'Replay.lean', 'check.py', 'lakefile.toml', 'lean-toolchain',
            'lake-manifest.json', 'modules.json', 'endpoints.txt',
        ]
        self.snapshot = {name: digest(BASE / name) for name in files}
        deps = set()
        done = set()
        self.imports = {}
        for name in self.order:
            require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name), 'Invalid module name')
            text = (BASE / (name + '.lean')).read_text()
            require(not BLOCKED.search(text), f'Unexpected declaration or option in {name}')
            imports = re.findall(r'^import (\S+)$', text, re.MULTILINE)
            self.imports[name] = imports
            for dep in imports:
                if dep.startswith('Mathlib.'):
                    deps.add(dep)
                else:
                    require(dep in done, f'Unexpected dependency {dep} in {name}')
            done.add(name)
        require(sorted(deps) == meta['dependencies'], 'Direct dependency set differs')
        self.external = {
            name: self.ml / '.lake/build/lib/lean' / (name.replace('.', '/') + '.olean')
            for name in sorted(deps)
        }
        self.before = {name: digest(path) for name, path in self.external.items()}

    def environment(self, work: Path, local: bool) -> dict[str, str]:
        libs = [work, *self.paths] if local else self.paths
        return {
            'LEAN_NUM_THREADS': '1',
            'TMPDIR': str(work),
            'LEAN_PATH': os.pathsep.join(map(str, libs)),
            'PATH': str(self.lean.parent) + os.pathsep + os.environ.get('PATH', ''),
            'HOME': str(Path.home()),
            'LC_ALL': 'C',
        }

    def run(self, work: Path, local: bool, *argv: str | Path) -> str:
        run = subprocess.run([str(self.lean), *FLAGS, *map(str, argv)],
                             env=self.environment(work, local), cwd=BASE, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=21600)
        require(run.returncode == 0 and not FAILURE.search(run.stdout),
                run.stdout[-8000:] or 'Lean terminated unexpectedly')
        return run.stdout

    def compile(self, work: Path) -> dict[str, str]:
        require(not any(work.iterdir()), 'Need an empty object directory')
        objects = {}
        for name in self.order:
            obj = work / (name + '.olean')
            self.run(work, True, '-o', obj, name + '.lean')
            objects[name] = digest(obj)
            print('Built', name, flush=True)
        return objects

    def replay_inputs(self, work: Path) -> list[str | Path]:
        deps = work / 'deps.txt'
        deps.write_text('\n'.join(self.before) + '\n')
        return ['--run', 'Replay.lean', deps, work, 'endpoints.txt', work / 'names.tsv']

    def receipt(self, work: Path, objects: dict[str, str], result: str) -> dict:
        require(not FAILURE.search(result), result[-8000:])
        for name, target in self.targets.items():
            require(f'{name} matches {target}' in result.splitlines(), f'Type mismatch for {name}')
        require(result.rstrip().endswith(f'PASS {len(self.targets)} endpoints'), 'Kernel replay failed')
        counts = [tuple(map(int, row)) for row in
                  re.findall(r'objects (\d+) declarations (\d+) skipped (\d+)', result)]
        replayed = re.findall(r'^Replayed (\S+) (\d+)$', result, re.MULTILINE)
        require([n for n, _ in replayed] == self.order, 'Replayed module list differs')
        inventory = (work / 'names.tsv').read_text().splitlines()
        require(len(counts) == 2 and sum(x[0] for x in counts) == len(self.order)
                and sum(x[1] for x in counts) == len(inventory) and all(x[2] == 0 for x in counts),
                'Incomplete declaration inventory')
        require(sum(int(c) for _, c in replayed) == len(inventory), 'Declaration count differs')
        for col in (1, 2):
            require(len(set(row.split('\t')[col] for row in inventory)) == len(inventory),
                    'Duplicate replayed declaration')
        require(self.snapshot == {n: digest(BASE / n) for n in self.snapshot}, 'Sources changed')
        require(self.before == {n: digest(p) for n, p in self.external.items()}, 'Imports changed')
        require(objects == {n: digest(work / (n + '.olean')) for n in self.order}, 'Objects changed')
        return dict(lean=self.version, flags=FLAGS, packages=self.revisions, sources=self.snapshot,
                    dependencies=self.before, objects=objects, declarations=len(inventory),
                    skipped=0, endpoints=self.targets, replay=result.splitlines())


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('--mathlib', type=Path, default=BASE / '.lake/packages/mathlib')
    parser.add_argument('--lean', type=Path, default=Path.home() /
                        '.elan/toolchains/leanprover--lean4---v4.24.0/bin/lean')
    parser.add_argument('--output', type=Path, help='Optional new JSON receipt in this directory')
    args = parser.parse_args()
    if args.output:
        out = args.output.resolve()
        require(out.parent == BASE and out.suffix == '.json' and not out.exists() and
                out.name not in {'modules.json', 'lake-manifest.json', 'receipt.json'},
                'Choose a new receipt name in the proof directory')
    project = Project(args.lean, args.mathlib)
    print(project.version, flush=True)
    with tempfile.TemporaryDirectory(prefix='.replay-', dir=BASE) as folder:
        work = Path(folder)
        objects = project.compile(work)
        result = project.run(work, False, *project.replay_inputs(work))
        receipt = project.receipt(work, objects, result)
        print(result, end='', flush=True)
        if args.output:
            out.write_text(json.dumps(receipt, indent=2) + '\n')


if __name__ == '__main__':
    main()
