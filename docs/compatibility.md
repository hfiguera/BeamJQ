# Compatibility with jq 1.8.2

BeamJQ targets the jq 1.8.2 filter language. It runs on Elixir values, so
command-line flags, terminal rendering and CLI input modes fall outside its
scope. For example, use `null_input: true` in Elixir where you would use
`jq -n` on the command line.

## Known compatibility limits

The examples below use the jq 1.8.2 macOS arm64 release as the reference.

### Regular expressions

jq uses Oniguruma. BeamJQ uses Erlang/OTP's regex engine (PCRE on OTP 27,
PCRE2 from OTP 28) and translates some Oniguruma syntax. A pattern can
match differently or fail to compile.

```jq
"ab-cab" | [match("(?~|c|.*)"; "g") | .string]
```

jq returns `["ab-","","ab",""]`. BeamJQ raises a regular expression error
for this absent expression.

### Specialized math

jq uses the platform's C math library. BeamJQ implements `lgamma` and the
Bessel functions in Elixir. A rounding difference can change the result of
an equality check or the last digit of serialized output.

For `5 | lgamma | tostring`, jq returns `"3.1780538303479453"` and BeamJQ
returns `"3.178053830347944"`.

### Sorting cyclic keys

An exact integer can compare equal to a computed binary64 number while
comparing differently to another integer. Adding a secondary key can create
a cycle in which no single order satisfies every pairwise comparison.

```jq
[
  {id: "rounded", k: (9007199254740992 + 0), t: 1},
  {id: "higher",  k: 9007199254740993,       t: 0},
  {id: "lower",   k: 9007199254740992,       t: 2}
] | sort_by(.k, .t) | map(.id)
```

jq returns `["higher","rounded","lower"]`. BeamJQ returns
`["lower","higher","rounded"]`. The order depends on the sorting algorithm.

### Custom time zones

`strflocaltime("%Z")` can report a different abbreviation for a custom TZif
file. In a two-period file with standard abbreviation `AAA` and daylight
abbreviation `BBB`, both implementations applied the same UTC offset at
the transition. During the daylight period jq returned `AAA` and BeamJQ
returned `BBB`, the abbreviation in the selected record.

## Week dates at year boundaries

BeamJQ follows the pinned jq 1.8.2 releases for Linux amd64 and macOS
arm64. The two releases can return different `strptime` arrays for the
same week date. For example, `"2024 53 0" | strptime("%Y %W %w")` returns
`[2024,11,36,0,0,0,0,370]` on Linux and `[2025,0,5,0,0,0,0,4]` on macOS.
Both produce January 5, 2025 after `mktime`. Week 52 can also cross into
January.

Week 00 covers the days before the first Monday (`%W`) or Sunday (`%U`).
If the requested weekday falls before January 1, macOS rejects the input.
The pinned Linux binary returns a negative month and day instead. Other
Linux builds can give different values for these impossible dates. To
reject them on either platform, check for a negative day of year
(`.[7] < 0`) before calling `mktime`.

On macOS, jq also reports the weekday one day early for January and
February of non-leap century years such as 2100. BeamJQ reproduces that
`strptime` field. The date passed to `mktime` is unchanged.

## What the tests compare

The [compatibility runner](../compat/mix/tasks/beamjq.compat.ex) reports four
groups of results. The total includes checks of the reference executable.

| Suite | What it checks |
| --- | --- |
| Upstream jq | jq runs its own test harness on seven unmodified fixture files. |
| BeamJQ upstream | BeamJQ runs the same filters and compares ordered values. Invalid filters must fail to compile. |
| Supplemental | The pinned jq executable runs additional cases, including multiple inputs, errors and filters from upstream shell tests. |
| BeamJQ compared with jq | The public Elixir API runs the applicable supplemental cases. The runner compares output values and runtime error messages in two separate lists. |

The upstream harness treats a runtime error as the end of the results.
The supplemental comparison preserves the order within each list, so it
cannot detect an error moving relative to a value. The
[stream tests](../test/evaluator_stream_test.exs) check examples of interleaved
values and errors directly.

## Run locally

You only need the reference executable and fixtures for compatibility checks.
From the repository root, use the versions in [.tool-versions](../.tool-versions).
This example uses Apple silicon. On other platforms, substitute the matching
[jq 1.8.2 release asset](https://github.com/jqlang/jq/releases/tag/jq-1.8.2).

```sh
mix deps.get
mkdir -p .compat
git clone --depth 1 --branch jq-1.8.2 https://github.com/jqlang/jq.git .compat/source
curl -fL https://github.com/jqlang/jq/releases/download/jq-1.8.2/jq-macos-arm64 -o .compat/jq
chmod +x .compat/jq
mix beamjq.compat --strict-upstream
```

Use `--jq` and `--source` to point at an existing executable and source checkout. The [CI workflow](../.github/workflows/ci.yml) checks out the exact upstream commit and verifies the Linux executable’s SHA-256 digest.

The default run treats failures listed in [upstream_gaps.txt](../compat/upstream_gaps.txt)
as skips. CI uses `--strict-upstream` on every Elixir and OTP pair in the
test matrix. Any mismatch fails the check, including a listed gap. See the
[verification guide](verification.md) for the Elixir tests and Lean proofs.
