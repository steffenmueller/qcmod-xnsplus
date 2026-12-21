#!/usr/bin/env python3
"""Regenerate MANIFEST.json and SHA256SUMS from the files tracked by git.

MANIFEST.json pins what the interface launcher (start.py) verifies before it
starts: start.py itself and everything under Code/ and Models for X_ns+(N)/.
SHA256SUMS lists every other tracked file. Run this from the repository root after
any deliberate change, and stage new files first so that git lists them.
Only the standard library is used.
"""
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PINNED = ('start.py', 'Code/', 'Models for X_ns+(N)/')
PINNED_SKIP = {'MANIFEST.json', 'SHA256SUMS'}
ENGINE_NOTE = ('QCMod fork audited and corrected 21-23 October 2026, restricted to the '
               'X_ns^+(N) modules and examples; engine at Code/QCMod, helper modules xnsplus_*.m')
SCOPE = ('No arithmetic checkpoints, run folders, logs or binaries are pinned; '
         'Code/Data and Code/QCMod/output are local and ignored by git.')


def tracked():
    raw = subprocess.run(['git', '-C', str(ROOT), 'ls-files', '-z'], check=True, capture_output=True).stdout
    return sorted(p for p in raw.decode().split('\0') if p and p != 'SHA256SUMS' and (ROOT / p).is_file())


def digest(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def main():
    files = tracked()
    pinned = {p: digest(p) for p in files if p not in PINNED_SKIP and any(p == r or p.startswith(r) for r in PINNED)}
    catalogue = json.loads((ROOT / 'Models for X_ns+(N)/catalogue.json').read_text())
    levels, cells = [], 0
    for path in sorted((ROOT / 'Models for X_ns+(N)/Interface data').glob('N*.json')):
        data = json.loads(path.read_text())
        levels.append(data['level'])
        cells += len(data['menu']['profiles'])
    manifest = {'kit': 'qcmod-xnsplus',
                'engine': 'qcmod-xnsplus', 'levels': sorted(levels),
                'runnable_levels': [13, 17, 19, 23, 29], 'model_count': len(catalogue),
                'model_prime_cells': cells, 'engine_note': ENGINE_NOTE, 'scope': SCOPE, 'files': pinned}
    (ROOT / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
    (ROOT / 'SHA256SUMS').write_text(''.join(f'{digest(p)}  {p}\n' for p in files))
    print(f'MANIFEST.json: {len(pinned)} pinned files; SHA256SUMS: {len(files)} files')


if __name__ == '__main__':
    main()
