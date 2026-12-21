#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
PYTHON="${PYTHON:-python3}"
if ! "$PYTHON" -c 'import sys; sys.exit(0 if sys.version_info >= (3,6) else 1)'; then
    printf '%s\n' 'Python 3.6 or newer is required; set PYTHON to its executable.'
    exit 1
fi
exec "$PYTHON" "$ROOT/server.py" "$@"
