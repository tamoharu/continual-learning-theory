#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if [[ ! -d .lake/packages/mathlib ]]; then
  lake exe cache get $(awk '/^import Mathlib\./ {print $2}' ContinualLearning/*.lean | sort -u)
fi
for src in ContinualLearning/*.lean; do
  module="ContinualLearning.$(basename "$src" .lean)"
  grep -Fxq "import $module" ContinualLearning.lean || {
    echo "Missing root import: $module" >&2
    exit 1
  }
done
lake build
lake env lean -DwarningAsError=true Audit.lean
