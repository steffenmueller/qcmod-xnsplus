"""Locate the local Magma; never distribute a binary or licence."""
from pathlib import Path
import os
import shutil
import sys


def command(explicit=None):
    chosen = explicit or os.environ.get('QCMOD_MAGMA')
    if chosen:
        executable = shutil.which(chosen) or str(Path(chosen).expanduser().resolve())
    else:
        executable = shutil.which('magma')
        if not executable and Path('/Applications/Magma/magma').is_file():
            executable = '/Applications/Magma/magma'
    if not executable or not Path(executable).is_file() or not os.access(executable, os.X_OK):
        raise RuntimeError('Magma was not found. Run start.py --magma /full/path/to/magma using your licensed local installation.')
    executable = Path(executable).resolve()
    env = os.environ.copy()
    # Standard installations ship a shell launcher beside bin/magma.exe.
    # Launch the native child directly so CPU and RSS describe Magma itself.
    install = executable.parent.parent if executable.name == 'magma.exe' and executable.parent.name == 'bin' else executable.parent
    native = install / 'bin/magma.exe'
    if native.is_file() and (install / 'package/spec').is_file():
        executable = native
        defaults = {'MAGMAPASSFILE': install / 'magmapassfile',
                    'MAGMA_SYSTEM_SPEC': install / 'package/spec',
                    'MAGMA_LIBRARY_ROOT': install / 'libs',
                    'MAGMA_HELP_DIR': install / 'InternalHelp',
                    'MAGMA_HTML_DIR': install / 'doc/html'}
        for key, value in defaults.items():
            if value.exists():
                env.setdefault(key, str(value))
        env.setdefault('MAGMA_LIBRARIES', 'c9lattices:examples:galpols:intro:isolgps:matgps:pergps:simgps:solgps')
    # An interactive startup file is not a clean QC input.
    env['MAGMA_STARTUP_FILE'] = os.devnull
    return str(executable), env


def limits(cpu=None):
    import math
    import resource
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    stack = 16 * 1024 * 1024
    if hard != resource.RLIM_INFINITY:
        stack = min(stack, hard)
    resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))
    if cpu is not None and math.isfinite(cpu):
        cap = math.ceil(cpu)
        resource.setrlimit(resource.RLIMIT_CPU, (cap, cap + 2))


def check(explicit=None):
    """A small real calculation, including the modular-symbols database."""
    import subprocess
    executable, env = command(explicit)
    program = ('a,b,c := GetVersion(); printf "QCMOD_MAGMA_VERSION %o.%o-%o\\n", a,b,c;\n'
               'assert 2+2 eq 4;\n'
               'M := ModularSymbols(13,2); assert Dimension(M) gt 0;\n'
               'print "QCMOD_INSTALLATION_OK"; quit;\n')
    result = subprocess.run([executable, '-b'], input=program, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env=env, timeout=60, preexec_fn=limits)
    if result.returncode or 'QCMOD_INSTALLATION_OK' not in result.stdout or any(
            marker in result.stdout for marker in ('Runtime error', 'Assertion failed', 'User error')):
        raise RuntimeError('The local Magma installation check failed:\n' + result.stdout[-4000:])
    return {'executable': executable, 'output': result.stdout.strip()}
