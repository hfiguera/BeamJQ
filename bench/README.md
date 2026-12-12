# BeamJQ benchmarks

The [M1 baseline](baselines/m1.json) records the production library at `a96760b` before performance work. Use the benchmark scripts in this directory with the versions in [`.tool-versions`](../.tool-versions). No benchmark package or production dependency is required.

See the [M19 audit](audit/README.md) for a matched replay of M1 and M18, scaling trends and memory trade-offs.

## Reproduce the baseline

Run from the project root on an otherwise idle machine, with the same power settings and scheduler count for each run. Use the [compatibility setup](../docs/compatibility.md#run-locally) for the optional jq executable. The benchmark checks its version and records its SHA-256 digest. It does not need the upstream fixture checkout.

```sh
MIX_ENV=prod mix run --no-start bench/run.exs --jq .compat/jq --output tmp/bench/current.json
elixir bench/compare.exs bench/baselines/m1.json tmp/bench/current.json
```

Omit `--jq .compat/jq` to skip just the external command. Omit `--output` for console results only. Reports use exclusive creation so an existing baseline cannot be overwritten. Choose a new filename for each run.

For a quick check of just the array updates, run

```sh
MIX_ENV=prod mix run --no-start bench/run.exs \
  --only assignments.values,assignments.nested,assignments.mapped \
  --sizes 1000,2000,4000 --warmup 1 --samples 3 --output tmp/bench/updates.json
elixir bench/compare.exs bench/baselines/m1.json tmp/bench/updates.json
```

The default run uses sizes 32, 1,000, 2,000, 4,000 and 8,000, with two warmups and seven measured trials per size. Compilation has one fixed source. The report stores every measured time and reduction count, the filter, settings, runtime details, Git HEAD and separate hashes of the library and benchmark sources. HEAD identifies the checkout at measurement time. The hashes also reflect uncommitted source changes.

The comparison matches each current row to its baseline by scenario, size, kind and filter. The ratios divide current by baseline for elapsed time, BEAM reductions, estimated allocation, peak observed heap and final live heap. **0.50x means half the previous cost.** Missing metrics appear as dashes. Check environment warnings and inspect the raw samples before drawing conclusions. For a new machine, record a local baseline before editing the library and compare against that run.

## M1 findings

Median elapsed milliseconds on an Apple M4 Max, Elixir 1.20.5, OTP 29.1.3 and 16 online schedulers.

| Scenario | 1,000 | 2,000 | 4,000 | 8,000 |
| --- | ---: | ---: | ---: | ---: |
| `arithmetic.map` | 0.19 | 0.39 | 0.82 | 1.54 |
| `assignments.values` | 5.75 | 21.80 | 84.29 | 334.62 |
| `assignments.nested` | 6.26 | 23.76 | 99.71 | 372.84 |
| `assignments.mapped` | 0.69 | 1.40 | 2.78 | 5.54 |
| `collections.subtract` | 18.82 | 73.81 | 297.13 | 1,172.17 |
| `collections.concat` | 1.05 | 3.78 | 15.14 | 65.04 |
| `collections.entries` | 0.98 | 3.08 | 30.37 | 55.19 |
| `navigation.indexed` | 0.75 | 2.34 | 8.93 | 35.87 |

The nested and mapped updates both increment every record's count on the same generated data. At 8,000 records, the nested expression used 139 million reductions and the mapped expression used 2 million. Subtraction uses two disjoint arrays of **each** specified size, forcing all membership misses. These are workload-specific measurements. Do not use the times as cross-machine pass thresholds.

## M2 single-pass array updates

The [M2 report](baselines/m2.json) uses the same machine, benchmark sources,
settings and jq executable as M1. Compare all 91 rows with
`elixir bench/compare.exs bench/baselines/m1.json bench/baselines/m2.json`.
The report records the M1 commit as HEAD and hashes the updated library in
the working tree.

| Filter at 8,000 elements | M1 median | M2 median | M1 → M2 estimated allocation |
| --- | ---: | ---: | ---: |
| `map_values(. + 1)` | 334.62 ms | 1.71 ms | 526.15 → 7.88 MB |
| `.items[].count += 1` | 372.84 ms | 3.80 ms | 535.87 → 14.85 MB |
| `.items \|= map(.count += 1)` | 5.54 ms | 5.72 ms | 27.89 → 27.89 MB |

From 1,000 to 8,000 elements the first two filters used about eight times as
many reductions in M2, compared with roughly sixty times as many in M1.
The nested update's peak observed heap grew from 2.90 to 3.27 MB even as its
cumulative allocations fell. The mapped control used 0.8% more reductions and
took 3.3% longer in this run.

The evaluator visits each original slot once for `.[]`, `.items[]`, `.[].count`
and `.items[].count` with any static field names. It builds the surviving
values in reverse order and reverses them once. The cost of the update filter
itself still applies per slot. Tracked paths, object iteration, computed
selectors, overlaps and deeper targets continue through the general evaluator.

## M3 collection operations

The [M3 report](baselines/m3.json) uses the same 91 workload and size combinations,
machine, benchmark sources, runtime and jq binary as [M2](baselines/m2.json).
HEAD was `e0ee1f8` with the M3 library in the working tree. Run
`elixir bench/compare.exs bench/baselines/m2.json bench/baselines/m3.json`
to compare all rows.

| Workload at 8,000 elements | M2 median | M3 median | Speedup | M2 → M3 estimated allocation |
| --- | ---: | ---: | ---: | ---: |
| Subtract disjoint string arrays | 1,182.064 ms | 1.060 ms | 1,115× | 0.45 → 0.50 MB |
| `add` on singleton arrays | 64.985 ms | 0.900 ms | 72.2× | 440.24 → 5.12 MB |
| `to_entries` on an array | 53.921 ms | 1.286 ms | 41.9× | 15.95 → 3.46 MB |

A second full M3 run measured 1.088, 0.915 and 1.644 ms respectively.
Some unrelated workloads also varied between runs. For example, indexed
navigation took 29.93 ms in the saved M2 report and 37.04 ms in M3.
Repeating that case back to back with the M2 and M3 libraries gave 35.88
and 35.60 ms with identical reduction counts.

- Subtraction indexes scalar exclusions, preserving the order and duplicates
  of survivors. The lookup table raised observed peak heap from 0.96 to
  1.14 MB for this workload. Two arrays of nested containers can still require
  pairwise comparisons to preserve jq's equality errors and shared identities.
- `add` collects array segments in reverse order and joins them once, keeping
  nested elements intact. A failed addition still reports the prefix accumulated
  so far and stops before reading another input.
- `to_entries` pairs each array element with its index in one traversal and
  uses the existing enumeration order for objects. Both `add` and `to_entries`
  retain the general evaluator during path tracking.

## M4 regex preparation and reuse

The [M4 report](baselines/m4.json) uses the same 91 cases, benchmark sources,
machine, runtime, settings and jq executable as [M3](baselines/m3.json).
HEAD was `9355404` with the M4 library in the working tree. Compare them with
`elixir bench/compare.exs bench/baselines/m3.json bench/baselines/m4.json`.

| Strings in `map(test("^foo[0-9]+$"))` | M3 median | M4 median | Speedup |
| ---: | ---: | ---: | ---: |
| 32 | 0.124 ms | 0.014 ms | 9.0× |
| 1,000 | 3.953 ms | 0.283 ms | 14.0× |
| 2,000 | 7.628 ms | 0.563 ms | 13.5× |
| 4,000 | 15.066 ms | 1.183 ms | 12.7× |
| 8,000 | 30.583 ms | 2.424 ms | 12.6× |

At 8,000 strings a second full run measured 2.416 ms. Median reductions fell
from 3,067,754 to 207,536 and estimated heap allocation from 48.99 to 3.80 MB.
Observed peak heap stayed close to 0.39 MB. These figures exclude native regex
storage and the initial filter compilation.

Literal `test` and `match` calls with constant string patterns and string or
null flags now prepare the regex once per call site during filter compilation.
Errors remain catchable at evaluation time. Ordinary boolean tests skip capture
output. Longest-match candidates and Unicode continuation adjustments still
depend on the current subject.

Dynamic calls evaluate their arguments each time. The evaluator retains one
successful preparation keyed by pattern and flags, skipping keys that reference
more than 8 KiB of binary storage. A separate nine-sample comparison against
`9355404` used `map(test(.;""))` with two warmups and 8,000 strings. Repeating
`"foo123"` took 18.84 ms in M3 and 5.18 ms in M4. Using `"foo1"` through
`"foo8000"` took 19.36 and 11.96 ms respectively. The latter case has no cache
hits and benefits from skipping unnecessary pattern scans.

## M5 indexed array access

The [M5 report](baselines/m5.json) uses the same 91 cases, benchmark sources,
machine, runtime, settings and jq executable as [M4](baselines/m4.json).
HEAD was `d61dfab` with the M5 library in the working tree. Compare all rows
with `elixir bench/compare.exs bench/baselines/m4.json bench/baselines/m5.json`.

| Elements in `[range(0; length) as $i \| .[$i]]` | M4 median | M5 median | Speedup |
| ---: | ---: | ---: | ---: |
| 32 | 0.0119 ms | 0.0046 ms | 2.6× |
| 1,000 | 0.747 ms | 0.068 ms | 11.0× |
| 2,000 | 2.488 ms | 0.129 ms | 19.2× |
| 4,000 | 8.291 ms | 0.251 ms | 33.1× |
| 8,000 | 31.366 ms | 0.507 ms | 61.9× |

The full forward scan now uses the array iterator. At 8,000 elements, reductions
fell from 32,748,017 to 143,524 and estimated heap allocation from 9.70 to
3.53 MB. A second full run measured 0.510 ms. Reading `.[-1].id` took 0.011 ms
against 0.021 ms in M4, with the same estimated allocation of 1,968 bytes.

For other repeated numeric reads, the evaluator starts indexing on the third
deep or negative read of the same list. It records a tail every 32 elements
up to the requested block or the end of the list. It retains one array index
at a time and clears it between top-level inputs. Positions 0 through 31 stay
direct. Tracked paths use the original reader to preserve selector spelling
and provenance.

Separate back-to-back runs against `d61dfab` used two warmups, seven samples
and the integers 1 through 8,000. The shuffled case used those values in
`.values` and `rem(i * 353, 8000)` for each `i` from 0 through 7,999 in `.indices`.

| Additional workload | M4 median | M5 median | M4 → M5 estimated allocation |
| --- | ---: | ---: | ---: |
| `[range(length-1;-1;-1) as $i \| .[$i]]` | 37.282 ms | 2.623 ms | 9.64 → 10.65 MB |
| `[range(-length;0) as $i \| .[$i]]` | 73.978 ms | 2.474 ms | 9.67 → 10.71 MB |
| `[.values[.indices[]]]` | 62.263 ms | 1.541 ms | 4.30 → 5.24 MB |

The index trades some allocation for faster repeated reads. The unrelated
`streaming.all` control at 8,000 records also took 0.939 ms against 0.893 ms
in the saved M4 run. Two paired 51-sample checks measured 0.018 and 0.069 ms
more time in M5, with essentially unchanged reductions and allocations.

## M6 evaluator and streaming

The [M6 report](baselines/m6.json) uses the same 91 cases, benchmark sources,
machine, runtime, settings and jq executable as [M5](baselines/m5.json).
HEAD was `d80d74b` with the M6 library in the working tree. Compare all rows
with `elixir bench/compare.exs bench/baselines/m5.json bench/baselines/m6.json`.

| Scenario at size 8,000 | M5 median | M6 median | Speedup | M5 → M6 estimated allocation |
| --- | ---: | ---: | ---: | ---: |
| First `.id` result | 0.541 µs | 0.292 µs | 1.85× | 1,480 → 712 bytes |
| All `.id` results | 0.939 ms | 0.406 ms | 2.31× | 5.14 → 1.41 MB |
| `., inputs` | 0.844 ms | 0.417 ms | 2.02× | 7.56 → 2.45 MB |
| `map(. + 1)` | 1.641 ms | 1.061 ms | 1.55× | 6.60 → 3.66 MB |
| Indexed scan | 0.507 ms | 0.369 ms | 1.37× | 3.53 → 2.52 MB |
| Order filtering and projection | 3.816 ms | 3.578 ms | 1.07× | 13.31 → 11.10 MB |

Identity and single-field filters can emit one event per input without
starting the general evaluator. List and range cursors advance directly.
Other enumerables still suspend between reads. The evaluator reuses the
`inputs` frame and skips intermediate frames for common expressions.
At 8,000 elements, reductions fell 61% for all `.id` results and 63% for
`., inputs`. A second full run measured 0.366 and 0.424 ms respectively.
First-result timings are particularly sensitive to noise at this scale.

To check the general enumerable path, separate runs wrapped the 8,000
records and the range in `Stream.map(source, &Function.identity/1)`.
With two warmups and 51 trials, the median for all `.id` results fell from
1.001 to 0.441 ms and `., inputs` fell from 0.962 to 0.582 ms.

Peak observed heap rose 7–8% for sorting, order processing and the BeamJQ
JSON workload at size 8,000 despite lower total estimated allocation.
Sorting and subtraction took 2.1% and 1.2% longer in the saved run.
Back-to-back 51-trial runs against `d80d74b` measured 3.699 → 3.635 ms
and 1.029 → 1.027 ms respectively. The slower compile time in the saved
run (0.148 → 0.188 ms) also did not recur (0.132 → 0.131 ms).

## M7 ordering and object output

The [M7 report](baselines/m7.json) uses the same 91 cases, benchmark sources,
machine, runtime, settings and jq executable as [M6](baselines/m6.json).
HEAD was `f6f2c06` with the M7 library in the working tree. Compare all rows
with `elixir bench/compare.exs bench/baselines/m6.json bench/baselines/m7.json`.

| Scenario at size 8,000 | M6 median | M7 median | Speedup | M6 → M7 estimated allocation |
| --- | ---: | ---: | ---: | ---: |
| `sort_by(.count)` | 3.711 ms | 0.587 ms | 6.32× | 8.68 → 2.08 MB |
| `to_entries` | 1.256 ms | 1.079 ms | 1.16× | 3.46 → 1.60 MB |
| Nested update | 3.525 ms | 3.346 ms | 1.05× | 12.99 → 10.31 MB |
| Mapped update | 5.202 ms | 5.000 ms | 1.04× | 25.03 → 22.34 MB |
| Order filtering and projection | 3.578 ms | 3.320 ms | 1.08× | 11.10 → 9.86 MB |
| BeamJQ JSON workload | 7.979 ms | 7.815 ms | 1.02× | 16.72 → 15.48 MB |

For `sort_by(.count)`, reductions fell from 3,027,166 to 212,327 and peak
observed heap from 1.95 to 1.31 MB. The speedup ranged from 3.68× at 32
records to 6.32× at 8,000. A second full run measured 0.595 ms at 8,000.
Two back-to-back 51-trial comparisons with M6, reversing the run order
between comparisons, measured 3.578 → 0.870 ms and 3.612 → 0.602 ms.

Identity and single-field selectors read one key per item before any
comparison. Integer and binary keys can use stable OTP key sorting directly.
Other key types retain singleton arrays for jq comparison and depth checks.
Filters that can read inputs, branch or invoke callbacks still run through
the general evaluator. For objects of up to four fields, output conversion
reuses the field map and replaces only changed values. Repeated updates
became more expensive on wider objects, which keep the bulk conversion.

Additional paired runs against `f6f2c06` used two warmups and 21 trials.
For `i` from 1 to 8,000, each value was `rem(i * 37, 101)`. The keyed
workloads used records with that value in `k` and the zero-based position
in `id`. Each trial checked the full public output.

| Filter | M6 median | M7 median |
| --- | ---: | ---: |
| `sort` | 1.339 ms | 0.316 ms |
| `unique` | 1.340 ms | 0.148 ms |
| `group_by(.k)` | 3.729 ms | 0.827 ms |
| `unique_by(.k)` | 3.782 ms | 0.729 ms |
| `min_by(.k)` | 1.403 ms | 0.302 ms |
| `max_by(.k)` | 1.412 ms | 0.305 ms |

At size 8,000 the saved first-result median rose from 0.292 to 0.375 µs.
A paired 51-trial run measured 0.250 µs for both versions. The saved
`streaming.inputs` and `collections.concat` medians rose 3.3% and 2.4%
with unchanged reductions and allocation. Both timing differences reversed
when M7 ran first.

## M8 array maps, updates and addition

The [M8 report](baselines/m8.json) uses the same 91 cases, benchmark sources,
machine, runtime, settings and jq executable as [M7](baselines/m7.json).
HEAD was `b709def` with the M8 library in the working tree. Compare all rows
with `elixir bench/compare.exs bench/baselines/m7.json bench/baselines/m8.json`.

| Scenario at size 8,000 | M7 median | M8 median | Speedup | M7 → M8 estimated allocation |
| --- | ---: | ---: | ---: | ---: |
| `map(. + 1)` | 1.070 ms | 0.650 ms | 1.65× | 3.66 → 1.03 MB |
| `map_values(. + 1)` | 1.379 ms | 0.807 ms | 1.71× | 6.03 → 1.82 MB |
| `.items[].count += 1` | 3.346 ms | 2.558 ms | 1.31× | 10.31 → 4.57 MB |
| `.items \|= map(.count += 1)` | 5.000 ms | 1.756 ms | 2.85× | 22.34 → 3.71 MB |
| Numeric `add` | 0.839 ms | 0.280 ms | 3.00× | 4.48 → 0.64 MB |
| Array concatenation with `add` | 0.747 ms | 0.252 ms | 2.96× | 4.10 → 0.77 MB |

The mapped update previously scheduled a separate field path and update
for each record. M8 prepares supported one-result operations once per array
and reuses the field read for the update. The general evaluator still runs
filters that can emit multiple results, delete a slot, read input or call
user code. Path tracking also keeps the general evaluator. Materialized
arrays feed the existing `add` accumulator directly. Finite arithmetic now
checks the overflow sign only when the operation overflows.

All six workloads improved at every measured size. In a second full run,
the mapped update took 2.225 ms and the two `add` workloads took 0.294 and
0.257 ms. Two paired 51-trial checks against `b709def`, reversing the run
order between checks, measured 5.073 → 1.734 ms and 5.061 → 1.754 ms for
the mapped update. Its reductions fell from 1,621,946 to 406,126 in the
saved reports.

Peak observed heap rose about 16% for both `map(. + 1)` and the mapped
field update despite lower total estimated allocation. At size 8,000 the
saved `sort_by(.count)` median rose from 0.587 to 0.689 ms with unchanged
reductions and allocation. Both paired checks measured faster sorting in
M8 (0.662 → 0.624 ms and 0.641 → 0.634 ms). The paired `streaming.inputs`
medians rose 1–3% and `to_entries` ranged from essentially unchanged to
8% slower. The end-to-end JSON workload was close to M7 at 7.603 ms
against 7.815 ms, with 7.926 ms in the repeat.

## M9 record selection and projection

The [M9 report](baselines/m9.json) uses the same 91 cases, benchmark sources,
machine, runtime, settings and jq executable as [M8](baselines/m8.json).
HEAD was `9d2648a` with the M9 library in the working tree. Compare all rows
with `elixir bench/compare.exs bench/baselines/m8.json bench/baselines/m9.json`.

| Scenario at size 8,000 | M8 median | M9 median | Speedup | M8 → M9 estimated allocation |
| --- | ---: | ---: | ---: | ---: |
| Order filtering and projection | 3.315 ms | 1.471 ms | 2.25× | 9.18 → 2.28 MB |
| End-to-end orders JSON | 7.603 ms | 5.425 ms | 1.40× | 14.80 → 7.91 MB |
| Literal regex test over an array | 2.380 ms | 1.965 ms | 1.21× | 2.78 → 0.55 MB |

M9 prepares supported predicates and object fields once per array or stream.
Rejected rows skip construction. Retained rows share the object key order
and evaluate each value expression in source order, including overwritten
fields. The same collector can call a prepared regex directly. Filters that
consume input, call user code or produce multiple results still use the
general evaluator. Updates keep their separate deletion semantics.

All three workloads improved at every size in the saved comparison. At
8,000 rows, order evaluation fell from 858,633 to 380,072 reductions. Peak
observed heap fell about 25% for both orders workloads and rose 19% for
regex (382 → 455 kB), even though its estimated allocation fell 80%.

The first of five full runs slowed across several unrelated workloads.
The saved report is the middle run ranked by the geometric mean of M9/M8
time ratios at size 8,000 for eight controls (`navigation.indexed`,
`arithmetic.add`, `assignments.values`, `assignments.nested`,
`collections.entries`, `collections.concat`, `collections.sort` and
`streaming.inputs`). Across all five runs the order, JSON and regex
medians ranged from 1.387–1.795, 5.163–6.778 and 1.904–2.378 ms respectively.

Two 51-trial comparisons against a clean M8 build reversed the run order.
Order evaluation improved 2.24–2.26×, JSON 1.42–1.44× and regex 1.19–1.22×.
The saved `map(. + 1)` median rose 6.4% with unchanged allocation, while
both paired checks measured about 2% faster. Streaming just `.id` varied
from 12% faster to 10% slower. In two additional 101-trial checks, streaming
the 8,000 order records individually through
`select(.active) | {id, total: (.price * .qty)}` took 1.298 and 1.302 ms,
down from 2.995 and 2.959 ms with M8. These checks used the orders fixture
and collected all outputs from a precompiled program.

## M10 entry output and arithmetic in array updates

The [M10 report](baselines/m10.json) uses the same 91 cases, benchmark
sources, machine, runtime, settings and jq executable as [M9](baselines/m9.json).
HEAD was `be863ea` with the M10 library in the working tree. Compare all rows
with `elixir bench/compare.exs bench/baselines/m9.json bench/baselines/m10.json`.

| Scenario at size 8,000 | M9 median | M10 median | Speedup | M9 → M10 estimated allocation |
| --- | ---: | ---: | ---: | ---: |
| `to_entries` | 1.129 ms | 0.218 ms | 5.18× | 1.60 → 0.46 MB |
| `.items[].count += 1` | 2.525 ms | 1.589 ms | 1.59× | 4.57 → 3.91 MB |
| `map(. + 1)` | 0.692 ms | 0.445 ms | 1.55× | 1.03 → 0.77 MB |
| `map_values(. + 1)` | 0.778 ms | 0.571 ms | 1.36× | 1.82 → 1.19 MB |
| Numeric `add` | 0.286 ms | 0.280 ms | 1.02× | 0.64 → 0.39 MB |
| `.items \|= map(.count += 1)` | 1.662 ms | 1.678 ms | 0.99× | 3.71 → 3.46 MB |

When `to_entries` is the whole public filter, it builds Elixir maps directly.
The same array traversal still produces ordered objects and wrapped indices
for internal events and further jq processing. Prepared arithmetic converts
a numeric right-hand literal to binary64 once, retaining the exact literal
for other types and error messages. Inlining the finite arithmetic helper
avoids allocating a closure for each operation. Single-result array edits
skip the per-item deletion bookkeeping and still validate each write.

The saved report is one complete run out of five. It ranked third by the
geometric mean of M10/M9 time ratios at size 8,000 for seven controls
(`navigation.indexed`, `collections.subtract`, `collections.concat`,
`collections.sort`, `regex.literal`, `streaming.all` and `streaming.inputs`).
Across the five runs, `to_entries` took 0.209–0.225 ms and the nested field
update took 1.589–1.675 ms. At size 32, the nested update and arithmetic
map took 3% and 2% longer in the saved report. Both improved at every
larger size.

Two 51-trial comparisons at size 8,000 against a clean build of `be863ea`
reversed the run order. They measured 5.05–5.69× for `to_entries`, 1.55–1.57×
for the nested update and 1.39–1.49× for the arithmetic map. The mapped
field update took 8–9% less time in the paired runs. Streaming all IDs and
concatenating arrays took 13% and 7% longer in the saved report, with
unchanged reductions and allocation. Both were within 3% of M9 in each
paired run. Peak observed heap rose 19% for the nested update and 17%
for end-to-end JSON despite lower estimated allocation.

## M11 stream reduction and final field updates

The [M11 report](baselines/m11.json) uses the same 91 cases, benchmark
sources, machine, runtime, settings and jq executable as [M10](baselines/m10.json).
HEAD was `77f7b29` with the M11 library in the working tree. Compare all rows
with `elixir bench/compare.exs bench/baselines/m10.json bench/baselines/m11.json`.

| Scenario at size 8,000 | M10 median | M11 median | Speedup | M10 → M11 estimated allocation |
| --- | ---: | ---: | ---: | ---: |
| `., inputs` over a range | 0.430 ms | 0.145 ms | 2.96× | 2.45 → 0.51 MB |
| `.items \|= map(.count += 1)` | 1.678 ms | 0.732 ms | 2.29× | 3.46 → 1.41 MB |
| `.items[].count += 1` | 1.589 ms | 0.812 ms | 1.96× | 3.91 → 1.86 MB |
| Stream all IDs with `.id` | 0.409 ms | 0.330 ms | 1.24× | 1.41 → 0.64 MB |

For supported projections on lists and ranges, the source now passes each
result directly to the consumer. Other enumerables retain the resource
cursor and its cleanup callback. The complete filters `., inputs` in ordinary
mode and `inputs` in null-input mode each pass through the source once.
Nested uses still share the evaluator cursor.

For eligible field edits that produce a final array or replace one array
in a document, M11 converts only the updated field and reuses the other
Elixir values. The same collectors still enforce write bounds and stop on
errors. Internal events and intermediate filters retain ordered jq objects.
Peak observed heap fell 54% for the mapped update and 58% for the nested
update at size 8,000.

All four rows improved at every measured size. Of five full runs, the
saved report ranked third by the geometric mean of M11/M10 time ratios at
size 8,000 for seven controls (`navigation.indexed`, `arithmetic.add`,
`arithmetic.map`, `assignments.values`, `collections.concat`,
`collections.sort` and `regex.literal`). Two 51-trial comparisons against
a clean build of `77f7b29` reversed the run order. They measured 2.14–2.16×
for the mapped update and 2.00–2.05× for the nested update.

The saved medians for last-element access and sorting rose about 11%,
indexed navigation rose 6% and `map_values(. + 1)` rose 5%. Both paired
checks measured slightly faster navigation. Sorting varied from 1% faster
to 35% slower. Two further 151-trial comparisons measured sorting and
`map_values(. + 1)` within 2% of M10. They measured 2.81–2.85× for
`., inputs` and 1.19–1.27× for streaming all IDs.

## M12 final array projections

The [M12 report](baselines/m12.json) compares the working tree against
M11 (`32c0cfe`). Terminal projections now build public maps directly.
Intermediate values still preserve key order. Member evaluations run in
source order, including duplicate keys and failures.

At 8,000 orders, evaluation fell from 1.468 to 1.054 ms. Estimated allocation
fell from 2,113,968 to 1,303,248 bytes and reductions fell 22%. The saved
run narrowly missed the 1 ms and 1.30 MB targets. JSON decoding, evaluation
and encoding together fell from 5.307 to 4.921 ms. Two 51-trial comparisons
against a clean M11 build, reversing run order, measured 0.949–0.955 ms
for evaluation (1.42–1.45× faster) and 4.87–4.89 ms for JSON.

For M12 through M16 the 91 cases and settings remain unchanged. Each
report uses the middle of three full runs ranked by the geometric mean
of time ratios to the preceding report at 8,000 for `arithmetic.add`,
`arithmetic.map`, `assignments.values`, `collections.concat` and
`navigation.indexed`. Small timings fluctuate. In M12 compilation rose
12% and time to first result rose 42 ns.

## M13 short regex tests

The [M13 report](baselines/m13.json) compares with M12 (`671143c`).
After successful OTP compilation, short flagless literal searches,
prefixes, exact strings and anchored literals ending in one repeated
ASCII range can use a boolean predicate. Captures, flags, long subjects,
malformed UTF-8 and final newlines keep the general matcher.

At 8,000 subjects `regex.literal` fell from 1.796 to 0.582 ms (2.93–3.08×
in the paired runs). More matching happens in Elixir. Reductions rose
from 85,087 to 239,447 and estimated allocation from 548,512 to 785,552
bytes. Peak observed heap fell from 454,728 to 372,168 bytes.

Before changing the matcher we added [varied subjects](extended/workloads.exs).
A 31-trial replay at size 8,000 measured 1.934 → 0.667 ms for distinct IDs
with 50% misses, 1.774 → 0.556 ms for literal search in Unicode messages,
and 2.277 → 2.388 ms for case-insensitive alternatives. The latter uses
OTP throughout. The saved mapped-update time rose 32% with unchanged
reductions and allocation.

## M14 array subtraction

The [M14 report](baselines/m14.json) compares with M13 (`380ac34`).
For direct scalar keys, the first pair determines which array might be
entirely below the other. Strict separation allows reuse of the left
array. Overlap uses exact map membership. Mixed numbers, containers and
depth errors still go through the original jq comparison logic.

At size 8,000 disjoint subtraction fell from 1.052 to 0.284 ms, with
119,543 → 48,102 reductions and 499,568 → 128,536 estimated allocated bytes.
Both 51-trial comparisons measured 3.9–4.0×. The supplemental 31-trial
runs measured 1.113 → 0.948 ms for overlapping string IDs and 0.406 →
0.369 ms for duplicate integers. The saved entries workload rose 16%
with unchanged work. Paired mapped updates were within 2%.

## M15 stable field ordering

The [M15 report](baselines/m15.json) compares with M14 (`b6bcd2d`).
Field projections collect key/value pairs in one pass. Direct keys use
stable key sorting and first-occurrence deduplication. A separate ordering
for null, booleans, integers and strings handles optional fields. General
keys retain the singleton array depth budget and ordered error checks.

At 8,000 rows `collections.sort` fell from 0.633 to 0.530 ms (10–13% less
time in the paired runs). Allocation fell from 2,084,360 to 1,764,360
bytes, while peak observed heap rose from 1,306,256 to 1,484,640 bytes.
Compilation and full stream timings rose 12% and 16% in the saved run.

The first supplemental comparison showed 19–20% slower string sorting
and grouping alongside a 32% slower subtraction control. Two reverse-order
31-trial checks with subtraction within 1% measured 5–6% less time for
string sorting, 4–7% less for grouping, 20–22% less for deduplication
and 51–56% less for sorting optional priorities.

## M16 compilation and resolution

The [M16 report](baselines/m16.json) compares with M15 (`73067de`).
The compiler scans ordinary ASCII identifiers directly and stops operator
lookup at closing delimiters. Standalone filters without `ENV` in the
source can skip copying the process environment. Imports still get one
shared snapshot, explicit bindings take priority and `env` remains live.

`compile.orders` fell from 163.6 to 39.1 µs, 7,591 to 1,064 reductions
and 56,480 to 19,984 estimated allocated bytes. Both paired comparisons
measured 4.5–4.6×. Compilation cost depends on the host environment.
The full JSON workflow remained near 5 ms (1.6–3.0% slower in the paired
runs). Mapped updates and streaming inputs rose 18% and 11% in the saved
report with unchanged reductions and allocation.

## M17 workloads and live heap profiles

The [core report](baselines/m17.json) uses the same 91 cases as M16.
The [extended report](baselines/m17-extended.json) adds 61 measurements
across 13 scenarios. Both use the M16 library (`ae18a36`) unchanged.
The core run used the same middle-of-three selection as M12–M16.
Timing differences from M16 reflect measurement variation. The benchmark
hash now includes the scripts in subdirectories. Comparing with older
reports will print a benchmark hash warning.

Run the extended suite separately. It supports the same size, sampling,
warmup, selection and output options as the core suite. The optional jq
executable applies only to the core suite.

```sh
MIX_ENV=prod mix run --no-start bench/extended/run.exs --output tmp/bench/extended.json
elixir bench/compare.exs bench/baselines/m17-extended.json tmp/bench/extended.json
```

[Extended fixtures](extended/workloads.exs) check first and full streams
of JSON log lines, paid invoice totals, alert compilation, region sorting,
grouping and deduplication, missing priorities, overlapping and duplicate
exclusions, and three regex input distributions. Log lines are encoded
before timing. The filter parses each consumed line with `fromjson` and
projects one alert per seven records. Compilation uses eight lines to
check the program outside timing.

| Scenario at 8,000 | Median | Estimated allocated bytes | Peak bytes above initial heap | GCs |
| --- | ---: | ---: | ---: | ---: |
| First alert | 0.040 ms | 82,488 | 82,488 | 0 |
| All alerts | 51.590 ms | 93,495,088 | 345,192 | 413 |
| Invoice totals | 3.717 ms | 8,704,800 | 1,352,448 | 9 |
| Group by region | 1.666 ms | 1,851,560 | 971,944 | 3 |

The worker reports live heap after both forced boundary collections.
`initial_live_heap_bytes` includes the resident input and operation.
`final_live_heap_bytes` includes any still-reachable inputs and the
result. `peak_above_initial_bytes` subtracts the initial live heap from
the largest observed pre-collection heap, with a floor of zero. The
all-alerts case illustrates why cumulative allocation and peak heap
need separate measurements. Off-heap binaries are outside both figures.

## M18 JSON parsing and serialization

The [M18 core report](baselines/m18.json) keeps all 91 M17 cases. The
[extended suite](extended/workloads.exs) adds 15 measurements for the
codec itself. We ran the expanded suite on the [M17 library](baselines/m17-extended-replay.json)
from `9d4743a` before editing it and on the [M18 library](baselines/m18-extended.json).
Both extended reports use identical filters, fixtures, settings and benchmark
hashes. The original M17 reports remain unchanged. Comparing an original
report to an M18 report warns about the benchmark hash.

```sh
elixir bench/compare.exs bench/baselines/m17.json bench/baselines/m18.json
elixir bench/compare.exs bench/baselines/m17-extended-replay.json bench/baselines/m18-extended.json
MIX_ENV=prod mix run --no-start bench/extended/run.exs --only json.parse,json.serialize,json.roundtrip,logs.first,logs.all --sizes 8000 --samples 21
```

| Scenario at 8,000 | M17 replay | M18 | Speedup | Estimated allocation reduction |
| --- | ---: | ---: | ---: | ---: |
| Parse a record array | 57.292 ms | 18.711 ms | 3.06× | 52% |
| Serialize a record array | 24.849 ms | 2.738 ms | 9.07× | 76% |
| Parse and serialize escaped records | 107.251 ms | 28.282 ms | 3.79× | 48% |
| First log alert | 0.0439 ms | 0.0098 ms | 4.47× | 51% |
| All log alerts | 46.486 ms | 10.579 ms | 4.39× | 51% |

The first two cases use one array of records with nested tags. The third
checks exact output bytes for separate lines including Unicode, escapes,
ordered keys, decimal scale, signed zero and integers above 2⁵³.
All five workloads improved at all five sizes. Two 21-trial comparisons
in opposite orders measured 3.23–3.32× for parsing, 8.45–9.49× for
serialization and 4.50–4.52× for all alerts. The original M17 all-alerts
median was 51.590 ms. Allocation fell from 93,495,088 to 45,810,824 bytes
and collections from 413 to 200. Peak observed heap stayed near 1.05 MB.

The scanner reads plain strings directly from the source and combines
adjacent key and colon handling. Integers reuse the decimal storage rules.
The encoder builds lists of byte spans and separators, flattening once
at the output boundary. It preserves jq's lowercase control escapes and
DEL handling. Long strings can use the standard encoder when its output
needs no adjustment.

The core `json.beamjq` workload uses Elixir's standard JSON codec around
the orders filter. Its saved median rose from 4.944 to 5.334 ms. The
other two M18 runs measured 4.850 and 4.922 ms. The saved run used the
same middle-of-three control ranking as M17. Full ID streaming and orders
evaluation rose 15% and 7% in that run. Two further 151-trial comparisons
measured the standard-codec workflow within 1.1% of M17, with orders
evaluation 2–6% faster and full ID streaming between 11% faster and 0.2%
slower.

## Measurement boundaries

[Scenarios](scenarios.exs) build deterministic inputs and expected output sequences in Elixir. Every warmup, timed trial and heap profile checks its result outside the timed interval. A mismatch aborts the run before the report is written. The public API checks use strict equality. The jq comparison allows equivalent integer and floating-point JSON numbers.

| Scenario group | Timed work |
| --- | --- |
| `compile.orders` | Compile the orders filter. Execute each resulting program on eight records outside the timer. |
| `navigation.*`, `arithmetic.*`, `assignments.*`, `collections.*`, `regex.literal`, `records.orders` | Compile once per case before warmup. Stream a document through the program and collect all public outputs. |
| `streaming.first` | Start a stream of records, take one ID and close the stream. |
| `streaming.all`, `streaming.inputs` | Collect all IDs from separate records or consume an integer range via jq's shared input cursor. |
| `json.beamjq` | Compile, read an orders file, decode JSON, evaluate and encode compact JSON in the running VM. |
| `json.jq` | Launch jq 1.8.2 on the same file contents and filter, then capture compact JSON stdout. This includes process startup. |

Fixture construction, worker startup, input transfer, forced initial GC, result transfer and validation are outside timing. Each trial runs in a fresh task. Time uses the monotonic clock. Operations per second is the reciprocal of the median duration for one whole invocation. For very short operations, timer overhead and scheduler noise can dominate. Prefer trends across sizes and repeat runs.

A separate invocation traces garbage collections in the worker. Estimated allocated bytes sum positive changes in used young and old heap words between collections. Peak observed heap bytes use the largest pre-collection usage, including resident inputs. Two forced boundary collections capture short operations and are excluded from the GC count. These estimates exclude off-heap binary storage, stacks, other processes and native allocations. They cannot measure total system peak memory. External jq rows report time only.

## Adding a scenario

Add its unique name, mode and filter to `Scenarios.all/0` and an independent fixture to `Scenarios.fixture/2`. Include small sizes, including one element. Keep dataset construction and validation outside the measured function. Run `mix test test/benchmark_test.exs` for the in-process smoke checks and rerun the affected sizes in production mode. Preserve the original M1 file for future comparisons.

## M20 performance checks in CI

Run `bash bench/ci/check.sh` from the repository root with Git history
containing M18 (`aa30d4d`). The [performance job](../.github/workflows/ci.yml)
runs on pushes and pull requests. It builds M18 in a temporary worktree
and copies the candidate harness there. Both libraries run on the same
host in production mode, in the order M18, candidate, candidate, M18.
The script prints the directory containing the eight raw reports under
`tmp/bench`. The temporary checkout is removed on exit.

The two suites cover 66 cases at sizes 1,000 and 8,000 plus fixed compile
inputs, with 11 timing samples after two warmups. The external jq command
is excluded. Historical reports define required coverage. A new baseline
should be an explicit change to the pinned commit and coverage files.

The [checker](ci/regression.exs) fails a case when **the same metric**
exceeds both limits in both comparisons. It also rejects incompatible
reports, missing cases and invalid measurements. The starting limits
allow for scheduling noise and changes in the BEAM heap size class.

| Metric | Relative increase | Absolute increase |
| --- | ---: | ---: |
| Median elapsed time | 50% | 100 µs |
| Median reductions | 20% | 2,000 |
| Estimated allocation | 25% | 64 KiB |
| Peak observed heap | 50% | 128 KiB |

This check aims to catch substantial repeatable regressions. Smaller
changes and long-term drift still merit review using the full reports.

## M21 stress and retained memory

Run the [stress suite](stress/suite.exs) with the same production settings
as the performance job. Choose a new output path on each run.

```sh
MIX_ENV=prod mix run --no-start bench/stress/run.exs tmp/bench/stress.json
```

The [M21 report](stress/m21.json) measures three separate long-lived
workers. Each sends 20 checkpoints to its parent, which holds the history.
The original M18 library was unchanged.

| Workload | Verified activity | Post-GC process memory, bytes | Growth, bytes |
| --- | --- | ---: | ---: |
| JSON stream | One million generated lines, checking every ID and 512-byte payload length | 4,088 | 0 |
| Early halt | 10,000 resources closed after exactly one 8 KiB read each | 2,832–3,976 | 0 |
| Large arrays | 20 rounds of indexed access, nested updates, sorting and subtraction at size 100,000 | 2,960 | 0 |

Each checkpoint forces collection and measures process memory and the
total sizes of distinct reference-counted binaries held by that worker.
All binary samples were zero in this run. The job fails if either metric's
median over the last three checkpoints exceeds its first-three median by
more than 1 MiB. Tests also exercise sustained growth and a real retained
binary. The report is written before the growth check so failed runs can
be diagnosed.

These checkpoints cover retention in the measured worker. Short-lived
peaks, other processes, allocator reservations and whole-VM resident
memory are outside this check. For allocation and observed heap peaks
during individual operations use the core and extended suites.
