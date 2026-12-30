#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
cd "$(dirname "$0")/../.."
project_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/formal/NormWires/.local/build:$project_path"
export LEAN_NUM_THREADS=1
exec nice -n 12 lean -j1 -DwarningAsError=true -R formal "$@"
