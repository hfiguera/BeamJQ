# M19 performance audit

M18 ran faster than M1 in **160 of 162 in-process cases**. All 162 used
fewer BEAM reductions, and 158 allocated fewer estimated heap bytes.
This is a count of individual workload and size pairs. Weighting them
equally would overstate the benefit for applications that rarely update
arrays or subtract large sets.

## Evidence

We checked out the M1 library at `a96760b` and M18 at `aa30d4d` in separate
worktrees and ran the M18 harness against each. Both reports match the
historical library hashes and share the same benchmark hash, runtime,
settings and cases. The Apple M4 Max ran Elixir 1.20.5 on OTP 29.1.3 in
production mode with 16 schedulers. Each median uses seven fresh workers
after two warmups. Each operation was checked against its expected output.
M1 ran first. Small wall-clock differences can reflect run order or load.

- [Core M1](m1.json) and [core M18](m18.json) include five external jq
  process timings that are excluded from the 162 BeamJQ cases.
- [Extended M1](m1-extended.json) and [extended M18](m18-extended.json)
  cover 76 additional cases, including input distributions absent from M1.
- The original [M1](../baselines/m1.json) and [M18](../baselines/m18.json)
  snapshots had different harness hashes. They independently showed lower
  times in 85 of 86 BeamJQ cases and every size-8,000 workload.

## What changed

Increasing input eightfold from 1,000 to 8,000 raised elapsed time for
nested updates by 61.8× in M1 and 7.9× in M18. Indexed navigation moved
from 46.5× to 7.9× and overlapping subtraction from 62.5× to 10.6×.
These trends are consistent with eliminating repeated full traversals.
The largest speedup below is for disjoint string ranges. Overlapping and
duplicate-heavy data also improved substantially.

Time to first output and peak memory need separate scrutiny.

- Last-element access at size 32 rose from 1,041 to 1,209 ns and the first
  ID at 1,000 rose from 709 to 833 ns. Neither increase recurred at 8,000.
- The membership index increased estimated allocation for overlapping IDs
  at 1,000–8,000, reaching 370,536 bytes from 321,888 at 8,000.
- Peak observed heap rose in 20 cases. The largest increase was duplicate
  subtraction at 8,000, from 344,096 to 513,624 bytes, even as cumulative
  allocation fell 60%. Final live heap after collection never increased.
  These measurements exclude off-heap binary data and native allocations.
- The end-to-end orders case uses Elixir's standard JSON codec and includes
  file I/O. Direct BeamJQ JSON workloads measure a different operation.

## Results

Rows use size 8,000 or a fixed compile input. Speedup divides M1 median
time by M18 median time. Work (reductions), estimated allocated bytes
and peak observed heap are M18 as a percentage of M1. Smaller is better
for those three columns. Raw samples and all sizes are in the reports.

### Core

| Workload | M1 ms | M18 ms | Speedup | Work | Allocated | Peak heap |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| compile.orders | 0.160125 | 0.051208 | 3.13× | 14.12% | 35.20% | 2.75% |
| navigation.last | 0.017666 | 0.01425 | 1.24× | 47.88% | 69.92% | 99.88% |
| navigation.indexed | 35.774459 | 0.3935 | 90.91× | 0.39% | 25.96% | 82.45% |
| arithmetic.map | 1.561166 | 0.441292 | 3.54× | 29.26% | 11.65% | 106.83% |
| arithmetic.add | 1.968958 | 0.270459 | 7.28× | 16.19% | 3.08% | 84.52% |
| assignments.values | 330.424042 | 0.55275 | 597.78× | 0.14% | 0.23% | 65.70% |
| assignments.nested | 384.566708 | 0.762959 | 504.05× | 0.18% | 0.35% | 47.40% |
| assignments.mapped | 5.655167 | 0.715583 | 7.90× | 10.65% | 5.05% | 41.04% |
| collections.entries | 55.294791 | 0.235208 | 235.09× | 0.13% | 2.88% | 22.47% |
| collections.concat | 66.326542 | 0.248375 | 267.04× | 2.73% | 0.17% | 68.00% |
| collections.subtract | 1208.874667 | 0.260667 | 4,637.62× | 0.01% | 28.57% | 79.95% |
| collections.sort | 3.511375 | 0.540666 | 6.49× | 5.92% | 18.22% | 82.05% |
| regex.literal | 29.171583 | 0.664708 | 43.89× | 7.81% | 1.60% | 95.77% |
| streaming.first | 0.0005 | 0.000292 | 1.71× | 50.00% | 36.76% | 99.82% |
| streaming.all | 0.91225 | 0.342334 | 2.66× | 24.21% | 12.45% | 100.00% |
| streaming.inputs | 0.866166 | 0.148666 | 5.83× | 20.09% | 6.79% | 97.04% |
| records.orders | 3.662625 | 1.151292 | 3.18× | 22.66% | 9.79% | 49.25% |
| json.beamjq | 8.341666 | 5.0165 | 1.66× | 54.27% | 36.39% | 81.08% |
| json.jq | 13.174958 | 13.131833 | 1.00× | — | — | — |

### Extended

| Workload | M1 ms | M18 ms | Speedup | Work | Allocated | Peak heap |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| json.parse | 59.682667 | 18.586958 | 3.21× | 39.41% | 46.57% | 62.43% |
| json.serialize | 26.131834 | 2.750458 | 9.50× | 23.06% | 23.56% | 88.47% |
| json.roundtrip | 111.397959 | 28.243083 | 3.94× | 45.76% | 50.54% | 99.95% |
| logs.first | 0.042541 | 0.009417 | 4.52× | 45.29% | 48.40% | 94.49% |
| logs.all | 51.947208 | 11.405375 | 4.55× | 44.83% | 48.06% | 88.26% |
| invoices.totals | 18.199458 | 3.747334 | 4.86× | 22.44% | 9.21% | 96.90% |
| compile.alerts | 0.163666 | 0.046417 | 3.53× | 15.11% | 42.38% | 2.19% |
| orders.group | 5.253958 | 1.575666 | 3.33× | 5.38% | 18.82% | 85.13% |
| orders.unique | 5.146959 | 1.283625 | 4.01× | 3.41% | 9.97% | 90.33% |
| orders.optional | 3.372459 | 1.174459 | 2.87× | 7.66% | 22.67% | 79.27% |
| orders.sort | 5.313667 | 1.549959 | 3.43× | 5.98% | 17.64% | 91.93% |
| subtract.overlap | 811.163375 | 0.930333 | 871.91× | 0.01% | 115.11% | 98.39% |
| subtract.duplicates | 287.07075 | 0.374 | 767.57× | 0.01% | 40.14% | 149.27% |
| regex.ids | 29.507459 | 0.6815 | 43.30× | 8.76% | 1.65% | 97.30% |
| regex.contains | 25.132375 | 0.579917 | 43.34× | 7.29% | 2.00% | 95.61% |
| regex.general | 39.925708 | 2.469417 | 16.17× | 3.93% | 1.50% | 101.16% |

## Reproduce

Run from the project root with the [pinned jq executable](../../docs/compatibility.md#run-locally).
Choose fresh worktree paths and run on an idle machine. Both suites use the
same M18 scripts. Checkout paths under `tmp/bench` are ignored by Git.

```sh
set -eu
root=$PWD
export MIX_ENV=prod
mkdir -p tmp/bench
for spec in m1:a96760b m18:aa30d4d; do
  name=${spec%:*}
  work=$(mktemp -d "$root/tmp/bench/audit-$name.XXXXXXXX")
  git worktree add --detach "$work" "${spec#*:}"
  git archive aa30d4d 'bench/*.exs' | tar -x -C "$work"
  (cd "$work" && mix run --no-start bench/run.exs --jq "$root/.compat/jq" --output core.json &&
    mix run --no-start bench/extended/run.exs --output extended.json)
  echo "$work"
done
```

Compare the checked-in reports with the following commands. Substitute
the printed paths for a fresh comparison. Remove the temporary worktrees
with `git worktree remove` after saving your reports and cleaning generated
files.

```sh
elixir bench/compare.exs bench/audit/m1.json bench/audit/m18.json
elixir bench/compare.exs bench/audit/m1-extended.json bench/audit/m18-extended.json
```
