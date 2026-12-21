#!/usr/bin/env python3
"""Check this kit, find local Magma, and open the unchanged QCMod interface."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from urllib.request import urlopen
import webbrowser

sys.dont_write_bytecode = True
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
ROOT = Path(__file__).resolve().parent
UI = ROOT / 'Code/qcmod_interactive'
ENGINE = ROOT / 'Code'
RUNTIME = ROOT / 'Code/Data/interactive_runs/interface_server'


def verify():
    manifest = json.loads((ROOT / 'MANIFEST.json').read_text())
    for name, expected in manifest['files'].items():
        path = (ROOT / name).resolve()
        if not path.is_relative_to(ROOT) or not path.is_file():
            raise RuntimeError('A required kit file is missing: ' + name)
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise RuntimeError('A kit file changed: ' + name + '. Restore the shared original before starting a new run.')
    return manifest


def existing(record):
    try:
        with urlopen(record['url'] + 'kit-info', timeout=1) as response:
            data = json.load(response)
        return data['root'] == str(ROOT)
    except (OSError, ValueError, KeyError):
        return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--magma', help='Path to your own Magma executable or standard launcher.')
    parser.add_argument('--check', action='store_true', help='Check files and a real Magma calculation, without starting the interface.')
    parser.add_argument('--no-browser', action='store_true', help='Print the URL without opening a browser.')
    parser.add_argument('--port', type=int, default=0, help='Optional local port; default chooses a free port.')
    args = parser.parse_args()
    if sys.version_info < (3, 11):
        raise RuntimeError('Use Python 3.11 or newer. No third-party Python packages are required.')
    if os.name != 'posix':
        raise RuntimeError('Use macOS, Linux, or WSL with Magma installed in that environment. Native Windows process control is not supported.')
    manifest = verify()
    sys.path[:0] = [str(UI), str(ENGINE)]
    import magma_runtime
    import portable_metadata
    for level in manifest['levels']:
        portable_metadata.load(level)
    settings = RUNTIME / 'magma.json'
    selected = args.magma or os.environ.get('QCMOD_MAGMA')
    if selected is None and settings.exists():
        selected = json.loads(settings.read_text())['executable']
    checked = magma_runtime.check(selected)
    print(checked['output'], flush=True)
    if args.check:
        print('All kit files and the local Magma calculation passed. No QC run started.')
        return
    RUNTIME.mkdir(parents=True, exist_ok=True)
    selected = checked['executable']
    os.environ['QCMOD_MAGMA'] = selected
    record_path = RUNTIME / 'server.json'
    record = json.loads(record_path.read_text()) if record_path.exists() else {}
    if record and existing(record):
        if record['magma'] != selected:
            raise RuntimeError('The existing interface uses a different Magma executable. Finish or stop its runs, then stop that display server before changing Magma.')
    else:
        log_path = RUNTIME / f'server-{time.time_ns()}.log'
        with log_path.open('w') as log:
            child = subprocess.Popen([sys.executable, str(UI / 'menu.py'), '--port', str(args.port)],
                                     stdin=subprocess.DEVNULL, stdout=log, stderr=log,
                                     env=os.environ.copy(), start_new_session=True)
        for _ in range(100):
            lines = log_path.read_text().splitlines()
            announcement = next((line for line in lines if line.startswith('{"menu_url":')), None)
            if announcement:
                url = json.loads(announcement)['menu_url'] + '/'
                record = {'url': url, 'pid': child.pid, 'magma': selected}
                if existing(record):
                    break
            if child.poll() is not None:
                detail = log_path.read_text()[-4000:]
                if 'PermissionError' in detail and 'bind' in detail:
                    raise RuntimeError('The agent environment blocked the local HTTP server. Allow loopback server access or run start.py in your normal terminal. Details: ' + str(log_path))
                raise RuntimeError('The interface did not start:\n' + detail)
            time.sleep(0.1)
        else:
            child.terminate()
            raise RuntimeError('The display server did not respond. Read ' + str(log_path))
        record_path.write_text(json.dumps(record, indent=2) + '\n')
    settings.write_text(json.dumps({'executable': selected}, indent=2) + '\n')
    print('QCMod interface: ' + record['url'], flush=True)
    if not args.no_browser:
        webbrowser.open(record['url'])


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as error:
        print('QCMod could not start: ' + str(error), file=sys.stderr)
        raise SystemExit(1)
