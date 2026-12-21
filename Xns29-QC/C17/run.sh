#!/usr/bin/env bash
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
exec python3 "$here/../run_patch.py" C17 "$@"
