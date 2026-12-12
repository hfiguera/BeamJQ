#!/usr/bin/env bash
# Run from the project root. Keep reports outside the temporary checkout.
set -euo pipefail
export MIX_ENV=prod
reference=aa30d4d8314aefdbcaa92dfb5c6f577081897291
mkdir -p tmp/bench
out=$(mktemp -d "$PWD/tmp/bench/ci.XXXXXXXX")
echo "Performance reports in $out"
git worktree add --detach "$out/reference" "$reference"
trap 'git worktree remove --force "$out/reference"' EXIT
mv "$out/reference/bench" "$out/original"
cp -R bench "$out/reference/bench"

measure() {
  local tree=$1 label=$2
  (
    cd "$tree"
    for suite in core extended; do
      runner=bench/run.exs
      if [[ $suite == extended ]]; then runner=bench/extended/run.exs; fi
      mix run --no-start "$runner" --sizes 1000,8000 --samples 11 \
        --output "$out/$suite-$label.json"
    done
  )
}

measure "$out/reference" before1
measure "$PWD" after1
measure "$PWD" after2
measure "$out/reference" before2
elixir bench/ci/check.exs "$out"
