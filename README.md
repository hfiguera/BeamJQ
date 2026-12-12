# BeamJQ

BeamJQ is a pure Elixir library for running jq filters directly on JSON-compatible Elixir data. The intended Hex package name is `beamjq` and the public module is `BeamJQ`.

## Compatibility goal

Target the full jq 1.8.2 filter language. Preserve each filter’s ordered outputs and errors, including the distinction between no output, a single null, and a single empty array. The library should support filters that consume multiple inputs. The project scope is the library API. Applications should be able to use it without installing jq, invoking a shell command, or loading native bindings.

### Known compatibility limits

- **Regular expressions.** jq uses Oniguruma’s Perl NG syntax. BeamJQ uses Erlang/OTP’s PCRE2-based engine and translates some Oniguruma constructs. Other constructs can produce different matches or raise a regex error. For example, `"ab-cab" | [match("(?~|c|.*)"; "g") | .string]` returns `["ab-","","ab",""]` in jq 1.8.2. BeamJQ raises a regex error for this absent expression.
- **Specialized math.** jq uses the platform’s C math library. BeamJQ implements functions such as `lgamma` and the Bessel functions in Elixir, and their results can round differently. For example, `5 | lgamma | tostring` returns `"3.1780538303479453"` in the jq 1.8.2 macOS arm64 release and `"3.178053830347944"` in BeamJQ. These differences can affect exact equality and serialized output.
- **Sorting cyclic keys.** An exact integer can compare equal to a computed binary64 value while comparing differently to another integer. With secondary keys this can form a comparison cycle. For example, `[{id:"rounded",k:(9007199254740992+0),t:1},{id:"higher",k:9007199254740993,t:0},{id:"lower",k:9007199254740992,t:2}] | sort_by(.k,.t) | map(.id)` returns `["higher","rounded","lower"]` in the jq 1.8.2 macOS arm64 release and `["lower","higher","rounded"]` in BeamJQ. The result can depend on the sort algorithm when the keys have no consistent order.
- **Custom time-zone abbreviations.** `strflocaltime("%Z")` can differ for a custom TZif file. In a two-period file with standard abbreviation `AAA` and daylight abbreviation `BBB`, both implementations applied the same offset at the transition. The jq 1.8.2 macOS arm64 release returned `AAA` during the daylight period, and BeamJQ returned the selected record's `BBB`.

## Usage

Compile a filter once and pass the compiled program to `BeamJQ.stream/2` with an enumerable of input values. Wrap a single input value in a list.

```elixir
{:ok, program} = BeamJQ.compile("., 1, 2")
Enum.to_list(BeamJQ.stream(program, ["first", "second"]))
# => ["first", 1, 2, "second", 1, 2]
```

The evaluator supports `.`, `empty`, `null`, `[]`, integer literals, comma expressions, `inputs`, and pipes. Object fields support `.name`, `.user.name`, and `.["display-name"]`. Array indexing accepts integer literals such as `.[0]` and `.[-1]`. Indices are zero-based, with negative indices counting from the end. Missing keys and out-of-range indices emit `nil`.

```elixir
{:ok, program} = BeamJQ.compile(".team | .[-1].name")
input = %{"team" => [%{"name" => "Ada"}, %{"name" => "Grace"}]}
Enum.to_list(BeamJQ.stream(program, [input]))
# => ["Grace"]
```

Wrap a filter in brackets to collect all its results into one array. An object constructor can copy fields with `{name}`, rename fields with `{title: .name}`, or compute keys with `{(.name): .value}`. If several fields each produce multiple results, the constructor emits one object per combination in filter order.

```elixir
{:ok, program} = BeamJQ.compile(~S({names: [.team[] | .name?], "team-size": .size}))
input = %{"team" => [%{"name" => "Ada"}, false, %{"name" => "Grace"}], "size" => 3}
Enum.to_list(BeamJQ.stream(program, [input]))
# => [%{"names" => ["Ada", "Grace"], "team-size" => 3}]
```

Constructed objects preserve field order when a later filter iterates them. BeamJQ returns those objects as Elixir maps.

Arithmetic supports unary `-` and binary `+`, `-`, `*`, `/`, and `%`. This includes jq’s string concatenation, repetition and splitting, array concatenation and subtraction, and shallow and recursive object merges. Comparisons support `==`, `!=`, `<`, `<=`, `>`, and `>=` using jq’s JSON type ordering. Both operands receive the current input. When operands emit multiple values, the right operand runs first and the left runs for each of its results.

```elixir
{:ok, program} = BeamJQ.compile("{total: .price * .quantity, bulk: .quantity >= 10}")
Enum.to_list(BeamJQ.stream(program, [%{"price" => 4, "quantity" => 12}]))
# => [%{"bulk" => true, "total" => 48.0}]
```

Numeric arithmetic uses binary64. Comparisons between decimal literals retain their decimal digits inside a filter. Decimal values returned to Elixir use floating-point values.

The boolean operators use jq truthiness. Only `false` and `null` are falsey. `and` and `or` short-circuit for each result from the left operand, and `not` inverts the truthiness of its current input.

Use `if test then yes else no end` to select a branch for each result of `test`. The selected branch receives the original input. An `elif` adds another condition, and an omitted `else` returns the original input when no branch matches.

```elixir
{:ok, program} = BeamJQ.compile(~S'{status: if .active and .count > 0 then "ready" else "waiting" end, inactive: .active | not}')
Enum.to_list(BeamJQ.stream(program, [%{"active" => true, "count" => 2}]))
# => [%{"inactive" => false, "status" => "ready"}]
```

Use `left // fallback` to emit the truthy results of `left`. If that filter produces only `false`, `null`, or no results, `fallback` runs against the original input and emits all its results.

`try expression catch handler` passes the error value to `handler` as its input. Built-in runtime errors pass a message string. Use `error(value)` to raise a structured value or `error` to raise the current value. `try expression` suppresses the error and keeps any results already emitted. Group an arithmetic expression or pipeline in parentheses to put the whole expression inside `try`.

```elixir
{:ok, program} = BeamJQ.compile(~S'{name: .name // "anonymous", result: try (10 / .count) catch {error: .}}')
Enum.to_list(BeamJQ.stream(program, [%{"count" => 0}]))
# => [%{"name" => "anonymous", "result" => %{"error" => "number (10) and number (0) cannot be divided because the divisor is zero"}}]
```

Use `source as $name | body` to bind each result of `source` to `$name`. Each evaluation of `body` receives the original input. A binding can also supply a string key or numeric index, as in `.key as $key | .data[$key]`.

Bindings can destructure arrays and objects, as in `. as [$first, $second]` or `. as {name: $name}`. The `?//` operator tries another pattern if matching or the body raises. Variables absent from the selected pattern are `null`. These patterns also work in `reduce` and `foreach`.

Use `label $name | filter` with `break $name` to stop a lexically enclosing filter early.

Use `def name: filter;` for a filter with no arguments. Separate parameters and call arguments with semicolons. A filter parameter runs against the input where it is used. A parameter written as `$name` evaluates its argument against the input at the call site and binds each result as a value. Definitions and variables are lexically scoped, and filters can call themselves recursively.

```elixir
{:ok, program} = BeamJQ.compile(~S'.factor as $factor | def scale($n): $n * $factor; [.items[] | scale(.)]')
Enum.to_list(BeamJQ.stream(program, [%{"factor" => 3, "items" => [2, 4]}]))
# => [[6.0, 12.0]]
```

Use `reduce source as $item (initial; update)` to emit the final accumulator. `foreach source as $item (initial; update; extract)` emits the results of `extract` for each update result. When `extract` is omitted, `foreach` emits the updated accumulator directly.

The initializer receives the original input. When it emits multiple values, `foreach` runs the generator with the original input each time. `reduce` uses the original input for the first generator run and `null` for subsequent runs. In `update`, `.` is the current accumulator and `$item` is the generated value. In `extract`, `.` is the updated accumulator. The last result of `update` carries forward, and an update with no results leaves a `null` accumulator.

```elixir
{:ok, total} = BeamJQ.compile(~S'reduce .[] as $item (0; . + $item)')
{:ok, running} = BeamJQ.compile(~S'foreach .[] as $item (0; . + $item)')
Enum.to_list(BeamJQ.stream(total, [[1, 2, 3]]))
# => [6.0]
Enum.to_list(BeamJQ.stream(running, [[1, 2, 3]]))
# => [1.0, 3.0, 6.0]
```

Use `path = value` to replace the values selected by a path. The right-hand filter receives the original input and yields one modified document per result. Group multiple targets with parentheses, as in `(.a, .b) = 0`.

Use `path |= update` to run the update filter on the current value at each selected path. The first update result becomes the replacement. An empty update deletes the path, with array deletions applied together after the updates.

```elixir
{:ok, program} = BeamJQ.compile(~S'(.items[] | .count) |= . + 1')
Enum.to_list(BeamJQ.stream(program, [%{"items" => [%{"count" => 2}, %{"count" => 4}]}]))
# => [%{"items" => [%{"count" => 3.0}, %{"count" => 5.0}]}]
```

The compound operators `+=`, `-=`, `*=`, `/=`, and `%=` apply arithmetic to the current value at each selected path. Use `//=` to replace a missing, `null`, or `false` value. All six operators evaluate the right-hand filter on the original input and emit one modified document for each result. For example, `(.a, .b) += .step` adds the same value to both fields, and `.timeout //= 30` sets a default timeout.

Use `path(filter)` to emit the path to each value selected by the filter. Paths are arrays of object keys, array indices, and slice objects. The empty array represents the root. An exact path such as `path(.a[0].b)` can describe a location that is still missing.

Use `getpath(p)` to read an explicit path, `setpath(p; value)` to replace it and create missing containers, and `delpaths([p1, p2])` to remove several paths. At each array level, jq applies descendant edits first, then removes terminal indices and slices together from the resulting array. Within that final pass, indices do not shift between removals. For example, `delpaths([path(.items[] | if . == null then . else empty end)])` removes the null elements of `.items`.

Use `.[]` to emit each element of an array or value of an object. Objects supplied as Elixir maps follow map enumeration order, which is also their order when encoded for the jq reference. Use `?` to suppress runtime errors in an access such as `.name?` or `.[]?`, or in a grouped filter such as `(.team[].name)?`.

Use `..` or `recurse` to emit the input and then visit its descendants in depth-first order. Use `recurse(step)` to supply a custom child filter, or `recurse(step; condition)` to keep and visit only the generated children whose condition yields a truthy result. The root is emitted first.

```elixir
{:ok, program} = BeamJQ.compile("[path(..)]")
Enum.to_list(BeamJQ.stream(program, [%{"a" => [1]}]))
# => [[[], ["a"], ["a", 0]]]

{:ok, program} = BeamJQ.compile("recurse(. * .; . < 20)")
Enum.to_list(BeamJQ.stream(program, [2]))
# => [2, 4.0, 16.0]
```

Use `select(predicate)` to emit the input once for each truthy result of the predicate. Use `map(filter)` to apply a filter to each array element or object value and collect every result into an array. Use `map_values(filter)` to keep the container shape, take the first result for each entry, and remove entries whose filter yields no results.

```elixir
{:ok, program} = BeamJQ.compile("map(select(. >= 2))")
Enum.to_list(BeamJQ.stream(program, [[1, 5, 3, 0, 7]]))
# => [[5, 3, 7]]

{:ok, program} = BeamJQ.compile("map_values(. // empty)")
Enum.to_list(BeamJQ.stream(program, [%{"a" => nil, "b" => true, "c" => false}]))
# => [%{"b" => true}]
```

Use `length` to count array elements, object fields, or Unicode code points in a string. For a number it returns the absolute value, and for `null` it returns zero. Use `type` to get the JSON type name, `keys` to list sorted object keys or array indices, and `has(key)` to check for a field or index even when its value is `null`.

```elixir
{:ok, program} = BeamJQ.compile(~S'[type, length, keys, has("a")]')
Enum.to_list(BeamJQ.stream(program, [%{"b" => 2, "a" => nil}]))
# => [["object", 2, ["a", "b"], true]]
```

Use `sort` to order an array by jq's value ordering. Use `sort_by(filter)` to order by the filter results for each element. The results are compared in sequence, so `sort_by(.team, .score)` sorts by team and uses score to break ties. Elements with equal keys retain their input order.

Use `group_by(filter)` to collect elements with equal keys into groups ordered by key. Use `unique` to sort an array and remove duplicates, and `unique_by(filter)` to keep the first input element for each key in sorted key order.

BeamJQ keeps input order when a key comparison reaches two NaN values. Grouping and duplicate removal compare array slices by their contents.

```elixir
{:ok, program} = BeamJQ.compile("unique_by(length)")
Enum.to_list(BeamJQ.stream(program, [["pear", "kiwi", "fig", "banana"]]))
# => [["fig", "pear", "banana"]]
```

Use `min` and `max` to select an array's smallest or largest element. Use `min_by(filter)` and `max_by(filter)` to compare the results of a key filter and return the selected original element. For tied keys, `min_by` keeps the first element and `max_by` keeps the last. All four filters return `null` for an empty array.

```elixir
{:ok, program} = BeamJQ.compile("max_by(.score) | .name")
Enum.to_list(BeamJQ.stream(program, [[%{"name" => "Ada", "score" => 4}, %{"name" => "Grace", "score" => 7}]]))
# => ["Grace"]
```

Use `add` to combine array elements or object values in order using the rules for `+`. Use `add(generator)` to combine the outputs of a filter. Both forms return `null` when there are no terms.

Use `any` and `all` to test the truthiness of array elements or object values. The one-argument forms apply a condition to each value. The two-argument forms, `any(generator; condition)` and `all(generator; condition)`, apply it to the generator's outputs. Conditions that emit nothing contribute no result. `any` stops at the first truthy result and returns `false` for an empty search. `all` stops at the first `false` or `null` result and returns `true` for an empty search.

```elixir
{:ok, program} = BeamJQ.compile("[add, any(. > 2), all(. > 0)]")
Enum.to_list(BeamJQ.stream(program, [[1, 2, 3]]))
# => [[6.0, true, true]]
```

Use `flatten` to collapse nested arrays in order. Use `flatten(depth)` to collapse up to that many levels. Both forms also accept an object and flatten its values into an array. Objects encountered inside the input remain intact.

Use `range(end)` to stream numbers from zero, or `range(start; end)` to set the starting value. Both forms step by one. Use `range(start; end; step)` for a custom increment, including negative and fractional steps. The end is exclusive and a zero step emits no results.

Use `limit(count; generator)` to emit up to that many results from a filter. It stops the generator once it reaches the count. Zero skips the generator, negative counts raise an error, and positive fractional counts round up.

```elixir
{:ok, program} = BeamJQ.compile("[limit(3; range(8; 0; -2))]")
Enum.to_list(BeamJQ.stream(program, [nil]))
# => [[8, 6.0, 4.0]]
```

Use `first`, `last`, and `nth(index)` to select an array element. Indices start at zero and negative indices count from the end. An empty array or an out-of-range index returns `null`.

Use `first(generator)`, `last(generator)`, and `nth(index; generator)` to select one output of a filter. These forms emit nothing when there is no matching output. `first` and `nth` stop as soon as they find the requested result. `last` reads the generator to completion. Generator indices start at zero and negative indices raise an error.

```elixir
{:ok, program} = BeamJQ.compile("[first(range(.)), last(range(.)), nth(5; range(.))]")
Enum.to_list(BeamJQ.stream(program, [10]))
# => [[0, 9.0, 5.0]]
```

Use `index(pattern)` and `rindex(pattern)` to find the first and last matching position. Use `indices(pattern)` to collect all matching positions, including overlaps. A string search counts Unicode codepoints from zero. An array search matches a single element or a contiguous sequence given as an array. A search with no matches returns `null` from `index` or `rindex` and `[]` from `indices`.

```elixir
{:ok, program} = BeamJQ.compile(~S'[index("aba"), rindex("aba"), indices("aba")]')
Enum.to_list(BeamJQ.stream(program, ["éababa"]))
# => [[1, 3, [1, 3]]]
```

Use `contains(pattern)` to test whether the input contains a value, and `inside(container)` to test the reverse. Strings match substrings. For arrays, each requested element must be contained in some input element. Matches can reuse input elements in any order. For objects, each requested key must exist, and its value must recursively match. Numbers use equality. Different kinds at the top level raise an error, including when comparing `true` with `false`.

```elixir
{:ok, program} = BeamJQ.compile(~S'contains({tags: ["blue"]})')
input = %{"tags" => ["dark blue", "green"], "active" => true}
Enum.to_list(BeamJQ.stream(program, [input]))
# => [true]
```

Use `startswith(prefix)` and `endswith(suffix)` to test the beginning or end of a string. Both require a string input and a string argument. The match is case-sensitive, and an empty prefix or suffix matches every string.

```elixir
{:ok, program} = BeamJQ.compile(~S'.[] | select(startswith("report-") and endswith(".json"))')
Enum.to_list(BeamJQ.stream(program, [["report-weekly.json", "notes.json", "report-monthly.csv"]]))
# => ["report-weekly.json"]
```

Use `ltrimstr(prefix)` to remove one matching prefix and `rtrimstr(suffix)` to remove one matching suffix. Both require strings and return the input unchanged when the requested prefix or suffix is absent or empty.

```elixir
{:ok, program} = BeamJQ.compile(~S'ltrimstr("report-") | rtrimstr(".json")')
Enum.to_list(BeamJQ.stream(program, ["report-weekly.json"]))
# => ["weekly"]
```

Use `trimstr(pattern)` to remove one matching prefix and then one matching suffix from the remaining string. Use `trim` to remove Unicode whitespace from both ends, `ltrim` to remove it from the beginning, and `rtrim` to remove it from the end. Whitespace in the middle is preserved.

```elixir
{:ok, program} = BeamJQ.compile(~S'trim | trimstr("*")')
Enum.to_list(BeamJQ.stream(program, ["  *hello world*  "]))
# => ["hello world"]
```

Use `explode` to turn a string into an array of Unicode codepoints. Use `implode` to turn an array of numbers back into a string. `implode` truncates fractional values toward zero and uses the replacement character U+FFFD for out-of-range codepoints and UTF-16 surrogates.

```elixir
{:ok, program} = BeamJQ.compile("[explode, (explode | implode)]")
Enum.to_list(BeamJQ.stream(program, ["é💡"]))
# => [[[233, 128161], "é💡"]]
```

Use `split(separator)` to split a string at a literal separator. Empty fields around separators are preserved. An empty input returns `[]`, and an empty separator splits into individual Unicode codepoints. Use `join(separator)` to combine array elements or object values in iteration order. It converts numbers and booleans to strings and treats null elements as empty strings.

```elixir
{:ok, program} = BeamJQ.compile(~S'split(",") | join(" / ")')
Enum.to_list(BeamJQ.stream(program, ["one,,three"]))
# => ["one /  / three"]
```

`split(pattern; flags)` splits at regular expression matches. Use `splits` to emit pieces individually, `test` to check for a match, `match` to inspect match positions and captures, and `capture` to return named captures as an object. Use `scan` to emit matched text or capture arrays, and `sub` and `gsub` to replace matches. See [Known compatibility limits](#known-compatibility-limits) for regex engine differences.

Use `ascii_downcase` to change `A` through `Z` to lowercase and `ascii_upcase` to change `a` through `z` to uppercase. Other characters are preserved.

```elixir
{:ok, program} = BeamJQ.compile("[ascii_downcase, ascii_upcase]")
Enum.to_list(BeamJQ.stream(program, ["Café 42"]))
# => [["café 42", "CAFé 42"]]
```

Use `tonumber` to parse a numeric string or pass through a number. It preserves exact decimal digits for comparison and conversion back to text. Invalid input raises a runtime error. Use `tostring` to pass through a string or encode any other value as compact JSON.

```elixir
{:ok, program} = BeamJQ.compile("tonumber | tostring")
Enum.to_list(BeamJQ.stream(program, ["+000.50", "9007199254740993"]))
# => ["0.50", "9007199254740993"]
```

Use `tojson` to encode any value as compact JSON text, including quotes and escapes around string inputs. Use `fromjson` to parse a string containing one JSON value. Parsed objects preserve key order, and parsed numbers retain their decimal digits and scale for serialization.

```elixir
{:ok, program} = BeamJQ.compile("fromjson | [.amount, tojson]")
Enum.to_list(BeamJQ.stream(program, [~S'{"amount":1.250,"currency":"USD"}']))
# => [[1.25, ~S'{"amount":1.250,"currency":"USD"}']]
```

Use `@text` to format the current value like `tostring` and `@json` to encode it like `tojson`. When a formatter precedes a quoted string, it formats each `\(filter)` interpolation and preserves the surrounding literal text. Quoted templates without a formatter use text formatting.

Use `@csv` and `@tsv` for array rows, `@html` and `@sh` for escaping, and `@uri`, `@urid`, `@base64`, and `@base64d` for encoding and decoding. Use `format(name)` to select a formatter at runtime.

```elixir
{:ok, program} = BeamJQ.compile(~S'@json "user=\(.name), active=\(.active)"')
Enum.to_list(BeamJQ.stream(program, [%{"name" => "Ana", "active" => true}]))
# => ["user=\"Ana\", active=true"]
```

Use `.[start:end]` to slice arrays or strings with bounds supplied by filters. The start is inclusive and the end is exclusive. Omit one bound to use that end of the value, as in `.[1:]` or `.[:3]`. Negative bounds count from the end. String bounds count Unicode codepoints.

```elixir
{:ok, program} = BeamJQ.compile(".team[1:][] | .name?")
input = %{"team" => [%{"name" => "Ada"}, false, %{"name" => "Grace"}]}
Enum.to_list(BeamJQ.stream(program, [input]))
# => ["Grace"]
```

The `inputs` builtin consumes the values after the current input. Pass `null_input: true` to start with `nil` and make the entire input enumerable available to `inputs`.

```elixir
{:ok, program} = BeamJQ.compile("inputs")
Enum.take(BeamJQ.stream(program, 1..1_000_000, null_input: true), 3)
# => [1, 2, 3]
```

An uncaught runtime error raises `BeamJQ.RuntimeError` when the stream reaches it. Pass `on_error: :emit` to receive `{:error, exception}` in the stream and continue with the next input value. Exceptions raised by the Elixir input enumerable propagate to the caller.

Use `BeamJQ.compile/2` with `module_paths: ["/path/to/modules"]` to resolve `import` and `include` directives at compile time. Namespaced imports expose filters through names such as `tools::filter`. Data imports read JSON values into an array, or return the file as text with `{raw:true}`. The `bindings` and `arguments` options populate `$ARGS.named` and `$ARGS.positional`. Pass `source_name` to set the file name reported by `$__loc__`.

The date and time filters accept timestamps or jq datetime arrays as appropriate. Use `fromdate` and `todate` for UTC ISO 8601 conversion, `strptime` and `strftime` for custom formats, and `localtime` or `strflocaltime` for local time. The `time_zone` stream option accepts a name from the system time zone database, such as `"Asia/Tokyo"`.

Use `halt` to end a stream and `halt_error(code)` to end it with a `BeamJQ.RuntimeError` carrying the exit status and current value. Supply `on_debug` and `on_stderr` callbacks to receive the corresponding filter values while consuming the stream.

## Performance baseline

Run `MIX_ENV=prod mix run --no-start bench/run.exs` from the project root. The
[benchmark guide](bench/README.md) explains how to reproduce the
[M1 measurements](bench/baselines/m1.json), compare two reports, and include
the optional jq 1.8.2 command-line workload. For [workload and heap profiles](bench/README.md#m17-workloads-and-live-heap-profiles)
and the [M18 JSON benchmarks](bench/README.md#m18-json-parsing-and-serialization), run
`MIX_ENV=prod mix run --no-start bench/extended/run.exs` separately.

The [M1–M18 audit](bench/audit/README.md) covers scaling and memory costs.
The [CI checks](bench/README.md#m20-performance-checks-in-ci),
[stress suite](bench/README.md#m21-stress-and-retained-memory) and
[maintainability review](docs/performance-review.md) describe how to
verify changes to optimized paths.

## Compatibility baseline

The runner reads the seven upstream language fixture files unchanged and reports passed, failed, and skipped counts. It uses jq’s native fixture harness so upstream compile diagnostics and numeric values retain their original semantics. Additional filter cases check multiple inputs, output order, compile and runtime errors, and language behavior from upstream shell tests. CLI formatting, flag parsing, and terminal behavior are outside the compatibility target.

The runner also compares BeamJQ’s ordered outputs and runtime error messages directly with the pinned jq executable for the supported filter cases. It reports those comparisons in a separate suite.

The BeamJQ upstream suites run the same fixture inputs through the Elixir evaluator. They compare ordered output values and verify that invalid filters fail to compile. The compatibility runner tracks remaining failures by fixture location in `compat/upstream_gaps.txt`. Run `mix beamjq.compat --strict-upstream` to show every outstanding failure.

### Run locally

Install the versions in [.tool-versions](.tool-versions), then fetch the fixtures and an executable from the [jq 1.8.2 release](https://github.com/jqlang/jq/releases/tag/jq-1.8.2). This example uses Apple silicon. Use the matching release asset for your platform.

```sh
mix deps.get
mkdir -p .compat
git clone --depth 1 --branch jq-1.8.2 https://github.com/jqlang/jq.git .compat/source
curl -fL https://github.com/jqlang/jq/releases/download/jq-1.8.2/jq-macos-arm64 -o .compat/jq
chmod +x .compat/jq
mix beamjq.compat
```

Use `--jq` and `--source` to point at an existing executable and source checkout. The [CI workflow](.github/workflows/ci.yml) checks out the exact upstream commit and verifies the Linux executable’s SHA-256 digest.

### Bugs found during verification

Pinned jq 1.8.2 supplied these counterexamples while the Lynx laws were being developed.

- **Equal values in different slots.** With `{"row":[[1,2],[1,2],[3]]}`, `path(.row[0.3] as $v | .row[1.8] | $v)` used to return `["row",1.8]`. Pinned jq raised `Invalid path expression with result [1,2]` because the fractional selectors address slots `0` and `1`. The Lynx laws verify index normalization for decimal selectors with up to 17 coefficient digits and a finite cached value. Within that domain, aliases that normalize to the same index compare identically. The location proof distinguishes different nonnegative indices after a common path prefix. Pinned jq checks that a valid `path` result still returns the original selector, such as `0.8`. [jq fixture](compat/supplemental.ex#L4898) · [Selector proof](test/decimal_selector_laws/Selector.lean) · [Location proof](test/core_evaluator_laws/Navigation.lean)
- **Embedded NUL in escaped output.** `@html`, `@tsv`, `@csv`, and `@sh` used to emit a literal NUL byte. Pinned jq emitted the two characters `\0`. The Lynx proofs verify that the shared scanner applies each byte’s substitution once in input order, including the NUL rule. They also verify the delimiter and quote rules for CSV and shell fields. [HTML and TSV fixture](compat/supplemental.ex#L813) · [CSV and shell fixture](compat/supplemental.ex#L819) · [Byte substitution proof](test/format_escape_laws/ByteEscapes.lean) · [Quoting proof](test/format_escape_laws/Quotes.lean)
- **Arrays supplied as Elixir lists.** Pinned jq formatted the input array and the array rebuilt by `[.[]]` the same way. BeamJQ’s `@csv` and `@tsv` rejected an input passed as a plain Elixir list, and `@sh` treated it as a single field. Lynx checks concrete formatter calls for the two array representations. The general row laws verify that successful fields keep their order, retain empty fields, and have one separator between adjacent fields. The first field error stops the scan. [Raw and rebuilt array fixture](compat/supplemental.ex#L825) · [Shell fixture](compat/supplemental.ex#L819) · [Row proofs](test/format_escape_laws/Rows.lean)
- **Input filename after an empty read.** With synthetic null input, `input_filename` starts as null. Once `inputs` tries to read an empty source, pinned jq reports `<stdin>` and line `0`. BeamJQ kept returning null because it relied on the number of successful reads. The Lynx laws now verify metadata projection for unopened, suspended, and exhausted input sources. [EOF fixture](compat/supplemental.ex#L94) · [Input metadata proofs](test/input_effect_laws_test.exs)

### Quality checks

The [jq filter-language verification checklist](docs/verification-checklist.md) maps input domains and error cases to the Lynx laws and tracks scoped proof progress and blockers.

The builtin registry laws check the date aliases and both `paths` signatures. They verify that source lookup selects the declared date definition by name and arity and rejects an undeclared arity. Pinned jq checks the full ordered signature list and the behavior of the date aliases.

The pattern capture law checks any capture map and name. It lowers a present capture to the variable for its slot and an absent capture to a null literal. Pinned jq checks destructuring alternatives that fill absent variables with null. The full pattern compiler still reaches the `Enum.reduce/3` translation cycle in Lynx 0.2.0.

The regex laws verify that a global match advances by its byte length or by one byte for an empty match. A single match advances past the end of the subject. A separate law checks the rewrites for `\p{Word}` and `\P{Word}`. Pinned jq checks these rules with actual matches. The complete matcher depends on OTP's native regex engine and its diagnostic paths.

The Bessel endpoint laws verify the `J` and `Y` branches at zero and positive infinity. At zero, `J` returns one for order zero and zero for every other integer order, and `Y` returns negative infinity. Both return zero at positive infinity. Pinned jq exercises the public Bessel filters at those endpoints. The general approximation reaches OTP's unsupported native math functions.

The gamma pole law verifies that the zero handler returns infinity with the same sign as either binary64 zero. Pinned jq checks `tgamma` with zeros produced by `copysign`. The full gamma dispatch probe reaches the unsupported `:erlang.system_info/1` through `:os.type/0`, and general gamma evaluation uses native logarithm, sine, and exponentiation.

The boolean conversion laws verify that the string helper recognizes exactly `"true"` and `"false"` and sends each other value to the invalid-type diagnostic. Pinned jq also checks boolean passthrough in the evaluator and the diagnostic text. The presence laws verify that `has` on null returns false for every key.

The value laws verify `type` for supported representations and count the elements of any finite array. For valid UTF-8, `length` counts the same Unicode scalars as `explode`. Plain and insertion-ordered objects count distinct binary keys, including fields with null values. Overwriting a field preserves the count. The proof cuts off the `invalid_length` diagnostic, whose translation reaches a cycle through `RuntimeError` and `Value.type/1` in Lynx 0.2.0.

The value helper laws verify byte counts for arbitrary binaries, string-key presence in plain and insertion-ordered objects, and numeric magnitude for native and wrapped numbers. For finite arrays, the `has` proof checks any wrapped binary64 selector against the open interval from `-1` to `2_147_483_648`, truncates toward zero within those bounds, and verifies the lookup by index even when the slot contains null. NaN and both infinities return false. The evaluator uses a direct list walk for that lookup, avoiding the `Enum.fetch/2` translation cycle in Lynx 0.2.0. The decimal law verifies the stored sign for binary coefficients with finite approximations. The byte count proof cuts off non-binary error formatting, and the array presence proof cuts off high-precision decimal rounding and invalid-argument diagnostics.

The `explode` proof verifies the translated decoder on the UTF-8 encoding of any finite sequence of Unicode scalars. It returns one numeric code point per scalar in the original order. Pinned jq checks cover all four encoding widths, the boundaries around surrogate code points, and the largest Unicode scalar. The proof uses a cutoff for non-string error formatting.

The `implode` proof verifies scalar normalization for wrapped finite binary64 values and both infinities, including truncation toward zero and substitution of U+FFFD for out-of-range values and surrogates. It verifies the ordered UTF-8 chunks for any finite sequence in that domain and proves that an invalid value stops the walk before later entries. Lynx's iodata lemmas connect the chunk sequence to the returned UTF-8 binary, including for empty input. The composition with `explode` proves that any finite UTF-8 sequence of Unicode scalars round-trips byte for byte. Valid wrapped integer code points pass directly to the UTF-8 encoder. Pinned jq also checks error formatting.

The `startswith` and `endswith` proof covers arbitrary binary inputs and patterns. A match requires the pattern to fit and equal the byte slice at the requested edge. This includes empty patterns, whole-string matches, and patterns longer than the input. The proof covers the binary branches of Elixir's string helpers and cuts off non-binary diagnostics and other pattern types. Pinned jq checks include multibyte UTF-8 and embedded null bytes.

The string `contains` proof verifies that any literal binary pattern matches exactly when it occurs as consecutive bytes in the subject. It connects the production string branch to Lynx's byte matching model and verifies that the empty pattern always matches. The proof leaves structural containment and type-error diagnostics to their separate checks.

The literal `split` proof covers arbitrary binary subjects and nonempty separators. Each cut takes the leftmost match in the remaining bytes, consumes the full separator, and retains the field before it even when empty. The last field is always retained after a cut. For one-byte separators, the proof also shows that joining the fields reconstructs the subject and that splitting joined separator-free fields recovers them in order. An empty subject returns `[]`. For an empty separator, the proof verifies that the UTF-8 encoding of any finite sequence of Unicode scalars splits into the separate encoding of each scalar in order. Pinned jq checks combining marks, embedded nulls, and encoding boundary values.

The HTML, TSV, CSV, and shell escaping laws connect their production replacement tables to a byte-by-byte substitution. Each input byte contributes its replacement or is copied as-is. The result preserves order and leaves replacement text intact, including ampersands and backslashes introduced by escaping. Embedded NUL produces a literal backslash and zero, as in jq. The CSV and shell proofs also verify the surrounding delimiters and each format’s rule for quoting its delimiter inside a field. The row laws preserve field order and insert one separator between adjacent fields, including empty fields. The first field error stops the scan. Pinned jq checks raw and constructed array inputs.

The URI encoding proof connects the production formatter and its OTP callback to the unreserved ASCII set. For any binary, it copies unreserved bytes and converts each other byte to a percent sign and two uppercase hexadecimal digits. This includes NUL and each byte of a multibyte UTF-8 character. The URI decoder syntax law checks that every percent sign is followed by two ASCII hexadecimal digits. The round-trip proof connects both formatters and verifies that decoding the encoder's output recovers the exact original bytes for any input that passes Elixir's UTF-8 validity check.

The core evaluator transition proof covers identity, literals, `empty`, comma, pipes, `inputs`, truthiness, logical negation, and conditionals. Each scheduler step preserves the specified order of values and input requests, including reads through pipes and predicates. Conditional branches use the original value for each result produced by the predicate. For a resolved core filter, a current value, and a finite input list, the complete-run law proves that the scheduler model terminates with the specified ordered outputs and unread input. The proof boundary is the resolved-filter scheduler and its finite input model.

The finite control laws verify that `input` requests one value and produces a catchable `"break"` error at EOF. `halt` discards pending work and retains the unread source for cleanup. The [input cursor laws](test/input_cursor_laws_test.exs) verify that a list read preserves its tail and an in-bounds integer range read advances by its signed step. [Stream tests](test/evaluator_stream_test.exs) compare list and range projections with suspended enumerables. They cover skipping, suspension before the first read, resumption after emitted errors, early termination, input metadata and resource cleanup.

The resolved control model composes the finite scheduler with `input`, raised errors, `try`/`catch`, pipes, comma, and `halt`. The protected-run theorem preserves the ordered outputs, terminal outcome, and unread input of the corresponding trace. Only a body error enters its handler. An error or halt in the downstream continuation bypasses that handler, and a halt leaves the pending work unrun. This proof starts from resolved filters and models source reads with a finite list.

The compiler's `and` and `or` lowering is also verified. Each left-hand result determines whether the right-hand filter runs, and short-circuiting skips its input requests.

The binary operator frame and finite trace laws verify right-first evaluation. Each right result runs the left filter on the original input, and all of its left results pair with that right value before the next right result. Both filters share the same source cursor. The operator's arithmetic or comparison runs after the pairs are formed.

The arithmetic laws check division by either signed zero, the signs of selected infinite and zero results, and NaN from indeterminate operations. For any finite binary64 operands, remainder truncates toward zero, saturates both operands to signed 64-bit integers, and rejects a divisor that becomes zero. It evaluates the signed integer remainder and uses Lynx's model of Erlang's float conversion for the result. Additional cases check saturation of both infinities and NaN propagation through remainder. The proof cuts off high-precision decimal rounding.

For arbitrary finite binary64 operands, addition, subtraction, multiplication, and division return the rounded result from Lynx's Erlang arithmetic model. Subtraction flips the second operand's sign and uses addition. When rounding overflows, addition and subtraction return the first operand's sign, and multiplication and division return a negative infinity exactly when the operand sign bits differ. This proof starts from wrapped binary64 operands and uses the separate zero-divisor law.

The numeric predicate laws verify that `isnormal` is true for a wrapped finite binary64 value exactly when its encoded exponent is nonzero, regardless of sign. All wrapped finite values return false for `isinfinite` and `isnan`. Both infinities satisfy only `isinfinite`, and NaN satisfies only `isnan` among these three predicates. The proof starts from the wrapped value. Pinned jq checks also exercise conversion of decimal literals around the normal boundary.

The operator laws verify that adding any value to null returns that value, adding binary strings concatenates their bytes, and adding two tagged arrays concatenates their elements in order. They also cover mixed raw and tagged array examples. Negation changes only the sign bit of a wrapped finite binary64 value, including either signed zero. It exchanges the two infinities and preserves NaN.

The array collector proof covers any finite sequence of events returned by its evaluator callback. On success it returns every value in order, including an empty array when the body emits nothing. On an error it discards the partial array and returns the error with the callback's final state.

The error routing proof verifies that `try` uses the first active handler in the failing continuation. It restores that handler's saved context and discards pending work up to its boundary. A suspended handler outside the failing continuation cannot catch the error. The production router passes an explicit error payload through unchanged, including null, false, arrays, and objects. Errors with only a diagnostic supply the message to the catch handler.

The optional-access dispatch law preserves successful lookups, skips optional lookup errors, and forwards invalid-path errors. The constructor key check runs when a value is emitted. In the finite value trace model, an invalid key fails at the first output, with the source left at that point. An earlier value error retains its payload, and an empty value trace produces no member or key error.

The `//` proof covers scheduling the fallback and processing any finite sequence of left-hand results. It preserves truthy results in order, cancels only the matching fallback after a truthy result, and retains that fallback when the left side emits only falsey values or emits nothing.

The resolved variable-binding laws verify that writes retain the value and its origin, subsequent reads at other slots are preserved, and ordinary binding bodies receive their original input. A nested tail scope preserves the continuation's existing restoration to the caller's scope.

The function-call laws verify that a body keeps the definition's fields and stores each filter argument with the caller's scope. Destructuring retries preserve the original item and remaining alternatives. The handler installation and routing laws verify that a retry resumes with the context saved before the failed attempt.

The module laws verify that signatures keep the declaration order and parameter counts for any finite declaration chain. Appending exports preserves the existing declarations and their bodies. The `include` branch preserves the export names, and the namespace callback prefixes each name while keeping its arity and binding. These laws start with compiled declarations and export entries.

The array iteration cursor proof covers finite arrays of any length. It yields each element at its original index, resumes with the same continuation and context, and preserves the caller's pending work.

The constructed-object cursor visits the stored insertion-order keys and reads each corresponding field exactly once. The `map` lowering and finite trace proof connect ordered iteration to per-element filter results. Every result is kept in order, and the next element receives the input cursor left by the preceding element.

The [projection laws](test/array_collector_laws/Collection.lean) prove that the direct array collector preserves the order of retained results for any finite sequence of successful projections and skipped items. A separate law shows that a failure after one success discards the partial array without visiting the remaining items. [Differential tests](test/projection_test.exs) compare the supported filter shapes with the general collector.

The [entry traversal proof](test/collection_traversal_laws/Traversal.lean) covers both forms of `to_entries` for finite arrays. Each value keeps its original zero-based index. A standalone `to_entries` filter can return Elixir maps directly. Internal events and intermediate results retain ordered objects and jq numeric indices.

The ordered enumeration laws connect `Object.entries` and `keys_unsorted` to the stored insertion order. For any finite list of stored keys whose fields are present, they verify that production enumeration returns the matching key-value pairs, then projects the keys in the same order.

The object constructor frame laws keep the original input for both computed keys and values. For finite key and value traces that complete successfully, the constructor model finishes each value branch and its remaining members before backtracking. This gives the ordered cross product and threads a single input cursor through all branches. The ordered object write laws cover repeated keys. A pinned jq case exercises both properties together with computed keys and values that call `input`.

The recursion scheduling proof verifies that a node is emitted before the step filter runs. Given a finite model of the step filter's ordered children, the traversal visits each subtree before the next sibling and preserves the caller's pending work.

The `range` proof covers any finite sequence described by a step function and bound decision. The scheduler emits each unfinished value, saves exactly one continuation with the original range mode and context, and resumes the caller's queue when the bound is reached. For unit-step ranges with wrapped binary64 values, the proof connects the production comparison to that scheduler. It orders finite values by their exact rational values, treats signed zeros as equal, orders both infinities, and continues if either operand is NaN. The finite trace model takes the step as an input. A separate production law verifies unit and explicit addition for wrapped binary64 inputs with a finite result. The directional stop proof verifies that an ascending range stops at or above the bound and a descending range stops at or below it when both values are wrapped finite numbers. Pinned jq checks shared input reads and computed fractional steps.

The `any` and `all` laws verify the decision over a finite trace of predicate results and errors. Each quantifier returns on its first decisive value or error, leaving later events unexamined. With no decisive event, `any` returns false and `all` returns true.

The `select` proof connects the resolver's conditional lowering to the finite-source scheduler. It emits the original input once for each truthy predicate result and keeps the predicate's input requests in order.

The `first(generator)` proof verifies that the selector calls the generator's advance function once and returns that observation with its state. A first value, an error, or exhaustion ends the search without requesting another observation.

The `nth(index; generator)` proof verifies that the search skips the requested number of values when the counter implements a zero-based countdown. It returns the selected value with its generator state, or returns exhaustion or the first error if either arrives before selection. A separate law verifies the production countdown for wrapped binary64 indices when subtracting one yields a finite value. It continues with the rounded difference when that value is nonnegative, and selects the current result when it is negative. Pinned jq checks exercise the full filter with literal and computed fractional indices and shared inputs.

The `last` proof covers finite generator traces. At exhaustion the search returns the final value, or emits nothing for an empty generator, while keeping the generator's final state with the selected path restored. An earlier value is discarded if the generator raises an error, and the search returns the state at that first error.

The `min`, `max`, `min_by`, and `max_by` selection proof connects the production comparator to a left-to-right scan for arbitrary finite batches in the bounded comparator domain below. A depth error stops the scan. When the key comparisons agree with a single ordering, the proof returns the original value at the first minimum or last maximum, and returns null on empty input. Mixed integer and computed float keys can produce rounding ties that depend on the pair being compared. In those batches the scan still follows jq's pairwise selection rules. Pinned jq checks also cover NaN keys.

The grouping and uniqueness laws cover the maximal equal-key runs produced after sorting. Each group retains its input order, and `unique` and `unique_by` keep the first entry of each run. The run collector is verified with the production equality callback for bare integers and wrapped binary64 keys. It compares each candidate with the first key in its run, including when rounding creates ties. For a transitive order and a consistent comparator that accepts ties in both directions, Lean verifies that every successful run of the translated OTP sorter returns an ordered permutation and preserves the input order within every tied key class. This covers arbitrary finite inputs and all run-splitting and merge passes. Pinned jq checks exercise the production comparator, sorter, grouping, and deduplication together, including arrays of keys emitted by `group_by` and `unique_by`.

The bounded comparator agrees with recursive lexicographic comparison for finite nested arrays containing nulls, booleans, binary strings, bare integers, wrapped binary64 numbers, infinities, and NaN. It compares two bare integers exactly. When a bare integer meets a wrapped number, it uses Lynx's integer-to-binary64 conversion within the finite range and the corresponding signed infinity beyond that range. Finite binary64 values compare by their exact rational values, with both signed zeros equal. Subsequent elements break ties from rounding or equal infinities. A left-hand NaN compares as less even against another NaN, so the extrema proof uses the pairwise scan rule at that position. These proofs cover raw lists and tagged arrays, including their depth limit. They use Lynx's binary comparison model and leave objects, decimals, and container identity outside their domain.

The object comparison laws connect the production comparator to lexicographic comparison of the binary key lists returned by sorting, within its depth budget. A differing key decides the result before any value is read. For equal key lists, the field scan reads the matching fields in order and stops at the first non-equal comparison, including a depth error. The general law takes successful key extraction, sorting, and field comparison outcomes as inputs. The full production entry point is checked for singleton maps with different names and with arbitrary integer values under the same name. Shared-container equality still depends on the opaque `:erts_debug.same/2` operation.

The sorted object `keys` laws connect production key extraction to `:lists.sort/1`. Every successful native sort of a finite key list returns a proper list ordered by the modeled Erlang comparator. The result is a permutation of the enumerated field names, including for arbitrarily many keys. The proofs cover both directions of the run splitters and every two-way and three-way merge pass. For binary names, the comparator uses UTF-8 byte order. The insertion-order law covers `keys_unsorted`.

For any finite array, `keys` and `keys_unsorted` return each zero-based index in order, independently of the elements. The proof covers both raw lists and tagged arrays, including an empty array.

The decimal comparison laws cover any pair of stored binary coefficients with integer scales and boolean signs. The production comparator orders by sign, then by adjusted scale and the bytes after removing trailing ASCII zeros. Magnitude ordering reverses for two negative values. The coefficient `"0"` compares the same at every sign and scale, and cached approximations have no effect. Pinned jq checks include distinct decimals whose approximations tie or underflow.

The arithmetic coefficient proof verifies the production half-even step for any retained integer coefficient and discarded digit sequence. A first discarded digit above five rounds up. With five, an odd retained coefficient or a later nonzero digit rounds up. A separate law follows a 20-digit coefficient through rounding and its adjusted exponent for arbitrary exponents outside the binary64 range. Overflow produces the signed infinity and underflow produces the signed zero, independently of the cached value. Pinned jq checks both shortcuts and binary64 results around exact ties and nearby values.

For a nonempty stored decimal coefficient, the conversion proof verifies the signed scientific text sent to Erlang, the modeled binary64 rounding for any integer exponent, and the signed infinity fallback. A composition law follows a rounded 20-digit coefficient to the binary64 encoding for either sign, independently of its cache. Pinned jq checks finite values, overflow near the largest finite value, and subnormal values.

The keyed ordering laws cover the shared lowering for `sort_by`, `group_by`, `unique_by`, `min_by`, and `max_by`. On finite successful traces, each item contributes one array of all its key results, including an empty array for a key filter that emits nothing. The next item receives the cursor left by the previous key filter. The positional pairing proof covers the zip used by sorting, grouping, and deduplication. A `sort_by` law for the general ordering path verifies the actual zip, comparison callback, OTP sorter, and value projection for any successful finite sort whose key comparisons agree with a transitive total order. The result is an ordered permutation of the paired entries and preserves the input order of ties. The binary-key law verifies this order for arbitrary finite batches in which each item contributes one binary key, using the production UTF-8 byte comparison. The production ordering fixtures cover binary prefixes, ties, and nested keys. The numeric cycle law verifies all three strict comparisons in the cyclic sort example and the order emitted by the production sorter. Pinned jq agrees on the comparisons and can produce a different permutation for the same cycle.

The general sorter preserves each paired value and its multiplicity for any successful `sort_by` run, including batches with cyclic comparisons. For identity and single-field selectors, the evaluator can read one key per item directly. If every key is an integer or binary, the [direct key law](test/ieee_path_order_laws/DirectKeys.lean) proves that BEAM ordering agrees with jq comparison of the corresponding singleton key arrays. [Ordering tests](test/ordering_test.exs) check the optimized sorting, grouping, deduplication and extrema paths. The direct key proof covers the comparison rule. The general sorter proof does not cover the separate OTP `:lists.keysort/2` implementation.

The `reduce` and `foreach` proofs cover accumulator updates and their pending continuations. Starting an update moves the prior value into the update and clears the accumulator to null. Given a finite trace of update values, the last becomes the accumulator, and `foreach` schedules extraction for each value in order. Updates preserve the surrounding pending work. A separate law verifies that a `reduce` generator takes the original input from its frame and clears it for the next generator run.

The `add` and `join` lowering laws verify their null-seeded folds. The finite `add` model combines results in order and stops reading at the first failed addition. The `join` model inserts the separator between successive text values, including empty values, and returns an empty string for no values. The models take addition and text conversion as inputs. Separate production conversion laws verify that `join` preserves binary strings, converts null to empty text, and passes tagged arrays through to addition. Pinned jq also checks rendering numbers and booleans, which goes through the JSON encoder.

The `limit` proof verifies the pending queue once the count comparison is available. A positive remaining count updates only the matching frame. At exhaustion the search discards the generator's pending work through that frame and retains the caller's suffix, including enclosing limits. The evaluator scans its pending list directly. A production law connects subtraction and comparison to replacement or removal of a head limit frame for wrapped binary64 counts with a finite decremented value. Pinned jq checks count arithmetic and nested input reads.

The `flatten` proof verifies the worklist's depth-first traversal. It collects the leaves of each opened array in order before moving to the next sibling, skips opened empty arrays, and keeps a nested array intact when the depth policy says to stop. The first error aborts the traversal and discards partial output. Unbounded traversal opens arrays directly. The bounded proof covers arbitrary finite array forests and well-formed ordered objects. It applies the exact zero check and the modeled binary64 decrement at each nested array, and restores the original depth for later siblings. It covers bare and wrapped floats, bare and wrapped integers with a modeled conversion, and parsed decimal depths, including positive values whose conversion underflows to zero or overflows to infinity. The evaluator’s decision laws verify when a classified depth produces the negative-depth error and when a path is accepted, cleared, or rejected. The diagnostic proofs verify message assembly from rendered bytes and UTF-8 truncation at complete scalar boundaries. The complete value-to-message proof still depends on JSON rendering. Pinned jq checks those messages and the precedence of depth validation over path validation.

The general update assignment proof covers the per-path step used by `|=` and `map_values`. It calls the update once, writes its first value through the path writer, or queues the original path for deletion if the update emits nothing. The assignment loop processes finite path traces in order, threads each changed root, deferred deletion list, and source state into the next step, and stops at the first path or edit error. These proofs use callbacks for path generation and editing, alongside the path laws for the supported read and write cases. The [direct field update proof](test/path_laws/PathLaws.lean) shows that a successful projection on a valid single-field path in the read-back domain writes the same result as `Path.set/3`. The law exercises a projection that wraps the old value in an array. A separate [public output law](test/path_laws_test.exs) checks the two-field case with arbitrary values. The updated field contains the converted list and the sibling retains its original value.

A scoped composition law passes the real `Path.set` to the assignment update and reads its result with `Path.get`. For every valid path in the read-back domain and one observed update value, it preserves that value, the deferred deletions, and the source state. Pinned jq checks a mixed-path update that leaves the next input unread. A separate multi-target law connects the plain assignment loop to its production `Path.set` writer for any finite target trace. Each successful edit passes the changed root to the next target, and a write error retains the unread suffix. The array fixture revisits a slot through a signed alias and verifies that sibling values and the source are preserved. These laws start with resolved target paths. Translating the full evaluator callbacks for target generation and update-filter execution still reaches the streaming and atomics limits.

The multi-target update law connects the production loop to `Path.get` and `Path.set` for finite traces of resolved targets and observed update outcomes. An empty update queues the path and leaves the root in place. A later update reads the changed root, including through a signed array alias. Read, write, and update errors stop the pass and leave its unread suffix intact. The proof ends with the updated root and pending deletions. Pinned jq checks the subsequent deletion and the shared input cursor as part of the full filter run.

The compound assignment laws verify that each right-hand result starts a path pass from the saved root. The update filter uses the path's current value and a literal right operand. The `//=` model keeps truthy values and otherwise uses that literal. A pinned jq case exercises shared input reads, multiple right-hand results, and repeated targets in the same pass.

The `map_values` lowering uses update assignment over the iteration cursor. Across any finite run of empty updates, queued deletions leave the original root available to the next path and are retained in reverse visit order. A cursor law checks the next element and index after an empty array update, and the deletion laws verify removal by original indices when the batch is applied.

#### Lynx translation limit

The `Program` laws verify that compiler packaging preserves the exact resolved filter, evaluator extraction reads it back unchanged, and failed resolution preserves the original error. A composition law checks the resolved identity, `empty`, and literal transitions after packaging. Pinned jq checks their observable output across multiple inputs. These laws start at the resolver's return value. Establishing that arbitrary source text resolves to a well-formed filter still requires translating the parser and resolver.

The public option laws verify omitted compile and stream defaults, explicit named and positional arguments, and stream overrides for the ambient time zone, `null_input`, and `on_error`. The mode laws cover every input value. A non-boolean `null_input` takes precedence over an invalid error mode, and the accepted error modes are `:raise` and `:emit`. The normalization proofs use `Keyword.validate/2` on successful layouts. Lynx still encounters the `Enum.reduce/3` cycle in `Keyword.validate!/2` while translating rejected-key diagnostics. ExUnit checks those diagnostics at the public API, and pinned jq checks the observable equivalents of named arguments and synthetic-null input.

Lynx 0.2.0 fails to translate the library's entry points even for the identity filter `.`. The public `BeamJQ.compile/2` probe encounters a cyclic call to `Enum.reduce/3` through `Keyword` and Elixir's inspection dependencies. The parser's OTP regex path also reaches the unsupported `:erlang.nif_error/1` placeholder. Passing a pre-resolved identity program to `BeamJQ.stream/3` hits that placeholder in OTP Unicode. Passing it directly to `BeamJQ.Evaluator.events/4` encounters a cyclic call to `Enumerable.reduce/3` while translating the generic input reader. The cursor laws exclude that reader.

When testing a future Lynx release, retry these entry points with the identity filter in Lean-backed ExUnit laws.

1. Compile `"."` with `BeamJQ.compile/2` and check that it resolves to the identity filter.
2. Pass `%BeamJQ.Program{filter: :identity}` directly to `BeamJQ.Evaluator.events/4` with one input and check for the corresponding value event.
3. Pass the pre-resolved program and one input to `BeamJQ.stream/3` and check that it emits the input once. Repeat with the compiled program once compilation is translatable.

These checks establish whether Lynx can translate each entry point. The full filter-language correctness proof requires composing the parser, resolver, evaluator, and stream semantics. That proof can claim agreement for the supported behavior described in this README. The [known compatibility limits](#known-compatibility-limits) include concrete differences from jq, so exact equivalence over all filters is outside that claim. The resolved-filter component laws and pinned jq checks can run while the end-to-end proof is pending.

The time-zone laws verify that fixed UTC zones return a zero offset for every timestamp and that the transition scan selects the last reached record index for a decoded sequence of ordered transitions. At an exact transition timestamp, the scan selects the new period. The TZif header proof verifies that the production decoder reads all six unsigned counts in big-endian order and returns the untouched payload. The block selection law accounts for every section in the legacy byte count. It returns the four-byte transition block for legacy files and skips to the eight-byte transition block for versions 2, 3, and 4. The block reader proof verifies that the decoder splits the transition times, indices, records, and abbreviations at the declared sizes and reads the selected record. The record law decodes the signed offset and reads the abbreviation up to its first NUL. The raw data law connects these steps after file loading. It follows the decoded transition table to the record it selects for any integer timestamp. A legacy block with zero transitions reads its first record for every timestamp. Pinned jq checks the conversion at daylight-saving boundaries and with historical timestamps.

The calendar field law proves that the `mktime` field helper truncates any finite binary64 value toward zero and clamps it to the signed 32-bit range. It also verifies the clamp for bare integers and both infinities. Pinned jq checks the complete `mktime` filter on fractional fields and both bounds. The live clock probe reaches the `Enum.reduce/3` translation cycle through `System`, and translating the calendar field extractor through `DateTime` reaches the unsupported `:erlang.atom_to_list/1`.

The time-format laws verify the century cutoff at `68` and `69` and conversion of every valid 12-hour clock value for `AM` and `PM`, including midnight and noon. Pinned jq checks these through `strptime`. Translation of the complete parsing and formatting paths still reaches OTP's native regex functions.

The `ltrim`, `rtrim`, and `trim` proofs follow the production UTF-8 scanners for any finite sequence of Unicode scalars. They remove the maximal runs at the requested ends using jq's whitespace set. The trailing scan finds the boundary immediately after the last non-whitespace scalar, and the binary slice preserves the original bytes before that boundary. Pinned jq checks include combining marks, zero-width characters, and all-whitespace strings.

Component translation probes exposed these additional boundaries in Lynx 0.2.0.
- Decimal normalization preserves the significant coefficient bytes, including trailing zeros, and represents an all-zero coefficient as `"0"`. The exponent proof removes leading zeros before checking its length. It proves the signed saturation shortcut for any exponent longer than ten significant digits and the clamp after integer decoding for shorter exponents. The finite decimal syntax proof covers optional ASCII signs, leading or trailing decimal points with at least one mantissa digit, and complete exponents across arbitrary binary inputs. The special-value proof verifies case-insensitive infinity and NaN recognition, preserves the infinity sign, and accepts only zero digits in a NaN payload. The component proof verifies that the native byte split chooses the first exponent marker, then combines the whole and fractional digits and adjusts the decoded exponent by the fractional byte count. The storage proof verifies zero exponent clamping and sign preservation. At the minimum exponent, the parser rounds up at a first discarded digit of five or higher when no digit is retained. The comparison and arithmetic proofs start from stored coefficients.
- The JSON Unicode laws verify that the decoder removes a leading BOM without changing the payload. They cover four-byte hexadecimal escapes, including mixed case and invalid digits, and verify the arithmetic for a valid surrogate pair over the full supplementary Unicode range. An unpaired low surrogate yields U+FFFD and leaves the suffix intact. The full JSON parser probe reaches the `Enum.reduce/3` cycle through diagnostic formatting. Cutting off the diagnostic conversion and regex calls exposed an unsupported `:erlang.atom_to_list/1` call. The full encoder still depends on native string escaping and recursive formatting.
- The JSON encoder depth law proves that every value at a depth above 10,000 returns the depth marker before any encoding branch runs. Pinned jq checks `tojson` on both sides of that boundary. The public encoder and decoder probes both reach the `Enum.reduce/3` translation cycle. The depth proof cuts off the rendering branches that are unreachable past the bound.
- The Base64 input law verifies that the decoder considers only the bytes before the first `=`, rejects any byte outside the standard alphabet, and reports a trailing byte when the valid prefix length is one modulo four. It checks all 256 entries of the alphabet lookup table and proves that the eight-byte scan and short tail accept exactly the same alphabet. The Base64 encoder probe exceeds Lean's recursion limit when compiling the generated encoding table, even at a recursion depth of 12,000. Elixir's `Base.decode64!/2` reaches the `Enum.reduce/3` translation cycle through `Access` and exception formatting. Pinned jq checks exercise both formatters.

#### Object and path laws

The evaluator's path result law accepts any result when tracking is off. Under active tracking, it checks exact term equality between the result and the expected value, independent of the path keys and mode. Pinned jq checks identity, a changed result, and a missing field through `path`. The law covers the local check in the evaluator. The public event loop still requires `:atomics.new/2`.

The evaluator navigation laws verify that selectors record each step and that `getpath` appends its path to the tracked location. Computed keys and predicates run with a separate path and restore the saved path when they return. The provenance law compares locations after their common prefix. Distinct object keys or nonnegative array indices distinguish equal values reached from the same root. The evaluator uses normalized indices for that comparison and preserves the original selectors in `path` output.

The index proof verifies that BeamJQ truncates the cached binary64 value toward zero and clamps it to the signed 32-bit range for decimal selectors with at most 17 coefficient digits and a finite cache. Aliases that yield the same index normalize identically in the same location, including `.row[0.3]` and `.row[0.8]`. The pinned jq check verifies that `path` still emits the original selector. The Lynx proof starts from the cached value and cuts off high-precision decimal rounding.

For repeated array reads, the [block lookup proof](test/array_index_laws/Address.lean) verifies that the block number and offset recover any nonnegative position. Reading that offset from the corresponding list tail gives the same element or out-of-bounds result as indexing the original list. [Differential tests](test/array_index_test.exs) cover building and reusing the index, switching arrays and streaming full forward scans.

The test suite includes Lynx proofs for ordered object writes and for `getpath` and `setpath` on paths through objects and arrays. The read and write laws cover mixed paths, creation from missing or null values, negative indices, and array growth with null padding. Sibling preservation compares distinct slots and covers negative sibling indices when the array length stays fixed.

The `delpaths` laws verify removal of requested object fields and preservation of unrelated values along mixed paths. The sorter proofs establish ordering, preservation of every path, and stability for a total preorder. The integer-path laws verify the actual comparator and follow an unsorted alias batch through grouping, recursive writes, and deferred terminal removal.

Direct `ObjectDeletion` laws verify that each successful `prepare/2` plan at the production depth limit classifies a queried path by its relation to the normalized requests. A removal covers every descendant, edits below the query mark it as affected, and an unrelated path stays untouched. For successful `delete/2` traversals, the laws verify field removal and preservation, read-back at remapped surviving paths through mixed containers, and survivor order using original array indices. Separate laws verify fallback for a one-step path with a zero depth budget and for conflicting signed selectors of a one-element array. Pinned jq checks a batch with overlapping parent and child requests, a duplicate removal, and signed array indices in forward and reverse order. The separate `delpaths` laws cover the sorted traversal after fallback.

The IEEE-wrapper fallback proof covers every successful sort of a signed-alias batch, in any input order. It covers both path lists and the tagged arrays produced by the evaluator. The translated OTP sorter preserves each path's multiplicity and emits one contiguous group per signed selector in ascending order. The group order holds regardless of how descendants compare within a group. A separate law proves the exact order of a batch mixing NaN, both infinities, and finite numbers, with arbitrary trailing keys on the NaN paths.

The end-to-end IEEE deletion laws start at the same path deletion entry point as `delpaths`. They verify full-range deletion with a negative-infinite start and NaN end, and a nested NaN-to-positive-infinity slice edit that writes back before terminal selectors are applied. Both slice laws cover empty arrays and arrays of arbitrary length. The fractional alias law covers fractional and integer selectors that both address the first slot.

The signed alias traversal proof covers any number of writable slots at signed 32-bit offsets from the end. Each alias can have any number of nested paths within the implementation's depth limit. Each negative selector edits its child first, the corresponding nonnegative selector sees that intermediate value, and every unselected slot keeps its original value and index.

For integer-only paths, the sort-and-traverse proof accepts any permutation of the batch. It verifies that sorting gathers each selector's paths in lexicographic order and visits the negative groups before the nonnegative groups. For the IEEE fallback, when each selector has one descendant path, the group order fixes the entire sorted batch and the proof carries that result through deletion. The end-to-end IEEE law exercises this with all 24 permutations of a four-path, two-slot batch. Pinned jq also checks rotated and reversed ten-path batches with three aliased slots, repeated paths, NaN, and both infinities.

The array laws verify clipping, fractional rounding, removal of the union of spans, and preservation of survivor order. They also verify that negative fractional bounds add the current array length before clipping and rounding. A proof computes the binary64 shifts for `-2.5` and `-1.5` and traces the resulting edit through slice read, recursive deletion, and write-back. Pinned jq checks cover other numeric inputs, including tiny negative bounds and null endpoints. High-precision decimal rounding remains outside the proofs.

For any finite prefix, selected span, and suffix, the slice laws verify that the production reader returns the span and the splice helper replaces it while preserving both surrounding lists in order. This includes empty spans and replacements of any length. The proof uses normalized bounds. Pinned jq checks the full `getpath` and `setpath` calls.

The `bsearch` proof connects the production bounded comparator to the binary-search loop for arbitrary finite tuples of supported keys when their comparisons agree with a common ranking. A hit is an in-bounds matching index. A miss encodes the insertion point as `-1 - index`, with all smaller keys before the point and all larger keys after it. A separate law verifies both cases for any bare integer target and single bare integer key. The proof starts after the array entries become a tuple because Lynx 0.2.0 cannot translate `:erlang.list_to_tuple/1`. The pinned jq checks exercise the full filter, including duplicate keys and nested keys.

Array search verifies each candidate offset, including overlapping windows, and connects the production equality callback to that scan for finite lists of bare integers and wrapped binary64 values, including infinities and NaN. Bare integers compare exactly with each other. Mixed representations follow the numeric comparison rules above, and scalar NaN never matches. Nested element identity and decimal literals remain outside this proof. The `index` and `rindex` resolver laws select the first position or the first entry of the final one-position slice. Structural containment checks each requested object field and lets each requested array element match any container element, including an element already used for another match. The containment proofs assume the recursive comparison result, and the `inside` lowering swaps the container and pattern.

Install Elan and run `lean --version` from the repository root to select the version in `lean-toolchain`. Run `mix test --only laws` to check just the proofs. [Elan setup](https://github.com/leanprover/elan)

```sh
mix format --check-formatted
mix test --warnings-as-errors
mix credo --strict
mix ex_dna lib compat --max-clones 0
mix run --no-start compat/check_credence.exs
mix dialyzer
```
