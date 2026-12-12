# Writing jq filters in Elixir

A filter takes one value and can return any number of results. The examples
below use `Enum.to_list/1` so you can see exactly what each filter emits.
Paste any example into IEx with BeamJQ loaded. See the [README](../README.md)
for setup and the [compatibility notes](compatibility.md) for differences from jq.

- [Fields and arrays](#fields-and-arrays)
- [Decisions and errors](#decisions-and-errors)
- [Variables and functions](#variables-and-functions)
- [Updates and paths](#updates-and-paths)
- [Collections](#collections)
- [Generators](#generators)
- [Search and strings](#search-and-strings)
- [Numbers, JSON and formatting](#numbers-json-and-formatting)
- [Inputs, modules and time](#inputs-modules-and-time)

## Fields and arrays

The dot (`.`) is the current input. A comma runs both filters on that input
and emits their results in order. A pipe (`|`) passes each result on the left
to the filter on the right.

```elixir
{:ok, program} = BeamJQ.compile("., 1, 2")
Enum.to_list(BeamJQ.stream(program, ["first", "second"]))
# => ["first", 1, 2, "second", 1, 2]
```

Read a field with `.name` or `.["display-name"]`. Array indices start at
zero and count from the end when negative. Missing keys and out-of-range
indices produce `nil`.

```elixir
{:ok, program} = BeamJQ.compile(".team | .[-1].name")
input = %{"team" => [%{"name" => "Ada"}, %{"name" => "Grace"}]}
Enum.to_list(BeamJQ.stream(program, [input]))
# => ["Grace"]
```

Use `.[]` to emit each element of an array or value of an object. Objects supplied as Elixir maps follow map enumeration order, which is also their order when encoded for the jq reference. Use `?` to suppress runtime errors in an access such as `.name?` or `.[]?`, or in a grouped filter such as `(.team[].name)?`.

Use `.[start:end]` to slice arrays or strings with bounds supplied by filters. The start is inclusive and the end is exclusive. Omit one bound to use that end of the value, as in `.[1:]` or `.[:3]`. Negative bounds count from the end. String bounds count Unicode code points.

```elixir
{:ok, program} = BeamJQ.compile(".team[1:][] | .name?")
input = %{"team" => [%{"name" => "Ada"}, false, %{"name" => "Grace"}]}
Enum.to_list(BeamJQ.stream(program, [input]))
# => ["Grace"]
```

### Building objects and arrays

Wrap a filter in brackets to collect all its results into one array. An object constructor can copy fields with `{name}`, rename fields with `{title: .name}`, or compute keys with `{(.name): .value}`. If several fields each produce multiple results, the constructor emits one object per combination in filter order.

```elixir
{:ok, program} = BeamJQ.compile(~S({names: [.team[] | .name?], "team-size": .size}))
input = %{"team" => [%{"name" => "Ada"}, false, %{"name" => "Grace"}], "size" => 3}
Enum.to_list(BeamJQ.stream(program, [input]))
# => [%{"names" => ["Ada", "Grace"], "team-size" => 3}]
```

Constructed objects preserve field order when a later filter iterates them. BeamJQ returns those objects as Elixir maps.

## Decisions and errors

### Arithmetic and comparisons

Arithmetic supports unary `-` and binary `+`, `-`, `*`, `/`, and `%`. This includes jq’s string concatenation, repetition and splitting, array concatenation and subtraction, and shallow and recursive object merges. Comparisons support `==`, `!=`, `<`, `<=`, `>`, and `>=` using jq’s JSON type ordering. Both operands receive the current input. When operands emit multiple values, the right operand runs first and the left runs for each of its results.

```elixir
{:ok, program} = BeamJQ.compile("{total: .price * .quantity, bulk: .quantity >= 10}")
Enum.to_list(BeamJQ.stream(program, [%{"price" => 4, "quantity" => 12}]))
# => [%{"bulk" => true, "total" => 48.0}]
```

Numeric arithmetic uses binary64. Comparisons between decimal literals retain their decimal digits inside a filter. Decimal values returned to Elixir use floating-point values.

### Conditions and defaults

The boolean operators use jq truthiness. Only `false` and `null` are falsey. `and` and `or` short-circuit for each result from the left operand, and `not` inverts the truthiness of its current input.

Use `if test then yes else no end` to select a branch for each result of `test`. The selected branch receives the original input. An `elif` adds another condition, and an omitted `else` returns the original input when no branch matches.

```elixir
{:ok, program} = BeamJQ.compile(~S'{status: if .active and .count > 0 then "ready" else "waiting" end, inactive: .active | not}')
Enum.to_list(BeamJQ.stream(program, [%{"active" => true, "count" => 2}]))
# => [%{"inactive" => false, "status" => "ready"}]
```

Use `left // fallback` to emit the truthy results of `left`. If that filter produces only `false`, `null`, or no results, `fallback` runs against the original input and emits all its results.

### Catching errors

`try expression catch handler` passes the error value to `handler` as its input. Built-in runtime errors pass a message string. Use `error(value)` to raise a structured value or `error` to raise the current value. `try expression` suppresses the error and keeps any results already emitted. Group an arithmetic expression or pipeline in parentheses to put the whole expression inside `try`.

```elixir
{:ok, program} = BeamJQ.compile(~S'{name: .name // "anonymous", result: try (10 / .count) catch {error: .}}')
Enum.to_list(BeamJQ.stream(program, [%{"count" => 0}]))
# => [%{"name" => "anonymous", "result" => %{"error" => "number (10) and number (0) cannot be divided because the divisor is zero"}}]
```

## Variables and functions

Use `source as $name | body` to bind each result of `source` to `$name`. Each evaluation of `body` receives the original input. A binding can also supply a string key or numeric index, as in `.key as $key | .data[$key]`.

Bindings can destructure arrays and objects, as in `. as [$first, $second]` or `. as {name: $name}`. The `?//` operator tries another pattern if matching or the body raises. Variables absent from the selected pattern are `null`. These patterns also work in `reduce` and `foreach`.

Use `label $name | filter` with `break $name` to stop a lexically enclosing filter early.

Use `def name: filter;` for a filter with no arguments. Separate parameters and call arguments with semicolons. A filter parameter runs against the input where it is used. A parameter written as `$name` evaluates its argument against the input at the call site and binds each result as a value. Definitions and variables are lexically scoped, and filters can call themselves recursively.

```elixir
{:ok, program} = BeamJQ.compile(~S'.factor as $factor | def scale($n): $n * $factor; [.items[] | scale(.)]')
Enum.to_list(BeamJQ.stream(program, [%{"factor" => 3, "items" => [2, 4]}]))
# => [[6.0, 12.0]]
```

### Accumulating results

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

## Updates and paths

Use `path = value` to replace the values selected by a path. The right-hand filter receives the original input and yields one modified document per result. Group multiple targets with parentheses, as in `(.a, .b) = 0`.

Use `path |= update` to run the update filter on the current value at each selected path. The first update result becomes the replacement. An empty update deletes the path, with array deletions applied together after the updates.

```elixir
{:ok, program} = BeamJQ.compile(~S'(.items[] | .count) |= . + 1')
Enum.to_list(BeamJQ.stream(program, [%{"items" => [%{"count" => 2}, %{"count" => 4}]}]))
# => [%{"items" => [%{"count" => 3.0}, %{"count" => 5.0}]}]
```

The compound operators `+=`, `-=`, `*=`, `/=`, and `%=` apply arithmetic to the current value at each selected path. Use `//=` to replace a missing, `null`, or `false` value. All six operators evaluate the right-hand filter on the original input and emit one modified document for each result. For example, `(.a, .b) += .step` adds the same value to both fields, and `.timeout //= 30` sets a default timeout.

### Reading and deleting paths

Use `path(filter)` to emit the path to each value selected by the filter. Paths are arrays of object keys, array indices, and slice objects. The empty array represents the root. An exact path such as `path(.a[0].b)` can describe a location that is still missing.

Use `getpath(p)` to read an explicit path, `setpath(p; value)` to replace it and create missing containers, and `delpaths([p1, p2])` to remove several paths. At each array level, jq applies descendant edits first, then removes terminal indices and slices together from the resulting array. Within that final pass, indices do not shift between removals. For example, `delpaths([path(.items[] | if . == null then . else empty end)])` removes the null elements of `.items`.

### Recursive descent

Use `..` or `recurse` to emit the input and then visit its descendants in depth-first order. Use `recurse(step)` to supply a custom child filter, or `recurse(step; condition)` to keep and visit only the generated children whose condition yields a truthy result. The root is emitted first.

```elixir
{:ok, program} = BeamJQ.compile("[path(..)]")
Enum.to_list(BeamJQ.stream(program, [%{"a" => [1]}]))
# => [[[], ["a"], ["a", 0]]]

{:ok, program} = BeamJQ.compile("recurse(. * .; . < 20)")
Enum.to_list(BeamJQ.stream(program, [2]))
# => [2, 4.0, 16.0]
```

## Collections

### Selecting and mapping

Use `select(predicate)` to emit the input once for each truthy result of the predicate. Use `map(filter)` to apply a filter to each array element or object value and collect every result into an array. Use `map_values(filter)` to keep the container shape, take the first result for each entry, and remove entries whose filter yields no results.

```elixir
{:ok, program} = BeamJQ.compile("map(select(. >= 2))")
Enum.to_list(BeamJQ.stream(program, [[1, 5, 3, 0, 7]]))
# => [[5, 3, 7]]

{:ok, program} = BeamJQ.compile("map_values(. // empty)")
Enum.to_list(BeamJQ.stream(program, [%{"a" => nil, "b" => true, "c" => false}]))
# => [%{"b" => true}]
```

### Inspecting values

Use `length` to count array elements, object fields, or Unicode code points in a string. For a number it returns the absolute value, and for `null` it returns zero. Use `type` to get the JSON type name, `keys` to list sorted object keys or array indices, and `has(key)` to check for a field or index even when its value is `null`.

```elixir
{:ok, program} = BeamJQ.compile(~S'[type, length, keys, has("a")]')
Enum.to_list(BeamJQ.stream(program, [%{"b" => 2, "a" => nil}]))
# => [["object", 2, ["a", "b"], true]]
```

### Sorting, grouping and finding extremes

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

### Summing, testing and flattening

Use `add` to combine array elements or object values in order using the rules for `+`. Use `add(generator)` to combine the outputs of a filter. Both forms return `null` when there are no terms.

Use `any` and `all` to test the truthiness of array elements or object values. The one-argument forms apply a condition to each value. The two-argument forms, `any(generator; condition)` and `all(generator; condition)`, apply it to the generator's outputs. Conditions that emit nothing contribute no result. `any` stops at the first truthy result and returns `false` for an empty search. `all` stops at the first `false` or `null` result and returns `true` for an empty search.

```elixir
{:ok, program} = BeamJQ.compile("[add, any(. > 2), all(. > 0)]")
Enum.to_list(BeamJQ.stream(program, [[1, 2, 3]]))
# => [[6.0, true, true]]
```

Use `flatten` to collapse nested arrays in order. Use `flatten(depth)` to collapse up to that many levels. Both forms also accept an object and flatten its values into an array. Objects encountered inside the input remain intact.

## Generators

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

## Search and strings

### Finding matches

Use `index(pattern)` and `rindex(pattern)` to find the first and last matching position. Use `indices(pattern)` to collect all matching positions, including overlaps. A string search counts Unicode code points from zero. An array search matches a single element or a contiguous sequence given as an array. A search with no matches returns `null` from `index` or `rindex` and `[]` from `indices`.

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

### Prefixes, suffixes and whitespace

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

### Unicode and case

Use `explode` to turn a string into an array of Unicode code points. Use `implode` to turn an array of numbers back into a string. `implode` truncates fractional values toward zero and uses the replacement character U+FFFD for out-of-range code points and UTF-16 surrogates.

```elixir
{:ok, program} = BeamJQ.compile("[explode, (explode | implode)]")
Enum.to_list(BeamJQ.stream(program, ["é💡"]))
# => [[[233, 128161], "é💡"]]
```

Use `ascii_downcase` to change `A` through `Z` to lowercase and `ascii_upcase` to change `a` through `z` to uppercase. Other characters are preserved.

```elixir
{:ok, program} = BeamJQ.compile("[ascii_downcase, ascii_upcase]")
Enum.to_list(BeamJQ.stream(program, ["Café 42"]))
# => [["café 42", "CAFé 42"]]
```

### Splitting, joining and regular expressions

Use `split(separator)` to split a string at a literal separator. Empty fields around separators are preserved. An empty input returns `[]`, and an empty separator splits into individual Unicode code points. Use `join(separator)` to combine array elements or object values in iteration order. It converts numbers and booleans to strings and treats null elements as empty strings.

```elixir
{:ok, program} = BeamJQ.compile(~S'split(",") | join(" / ")')
Enum.to_list(BeamJQ.stream(program, ["one,,three"]))
# => ["one /  / three"]
```

`split(pattern; flags)` splits at regular expression matches. Use `splits` to emit pieces individually, `test` to check for a match, `match` to inspect match positions and captures, and `capture` to return named captures as an object. Use `scan` to emit matched text or capture arrays, and `sub` and `gsub` to replace matches. See [Known compatibility limits](compatibility.md#known-compatibility-limits) for regex engine differences.

## Numbers, JSON and formatting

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

### Formatting output

Use `@text` to format the current value like `tostring` and `@json` to encode it like `tojson`. When a formatter precedes a quoted string, it formats each `\(filter)` interpolation and preserves the surrounding literal text. Quoted templates without a formatter use text formatting.

Use `@csv` and `@tsv` for array rows, `@html` and `@sh` for escaping, and `@uri`, `@urid`, `@base64`, and `@base64d` for encoding and decoding. Use `format(name)` to select a formatter at runtime.

```elixir
{:ok, program} = BeamJQ.compile(~S'@json "user=\(.name), active=\(.active)"')
Enum.to_list(BeamJQ.stream(program, [%{"name" => "Ana", "active" => true}]))
# => ["user=\"Ana\", active=true"]
```

## Inputs, modules and time

### Reading more than one input

The `inputs` builtin consumes the values after the current input. Pass `null_input: true` to start with `nil` and make the entire input enumerable available to `inputs`.

```elixir
{:ok, program} = BeamJQ.compile("inputs")
Enum.take(BeamJQ.stream(program, 1..1_000_000, null_input: true), 3)
# => [1, 2, 3]
```

An uncaught runtime error raises `BeamJQ.RuntimeError` when the stream reaches it. Pass `on_error: :emit` to receive `{:error, exception}` in the stream and continue with the next input value. Exceptions raised by the Elixir input enumerable propagate to the caller.

Use `halt` to end a stream and `halt_error(code)` to end it with a `BeamJQ.RuntimeError` carrying the exit status and current value. Supply `on_debug` and `on_stderr` callbacks to receive the corresponding filter values while consuming the stream.

### Loading modules and passing arguments

Use `BeamJQ.compile/2` with `module_paths: ["/path/to/modules"]` to resolve `import` and `include` directives at compile time. Namespaced imports expose filters through names such as `tools::filter`. Data imports read JSON values into an array, or return the file as text with `{raw:true}`. The `bindings` and `arguments` options populate `$ARGS.named` and `$ARGS.positional`. Pass `source_name` to set the file name reported by `$__loc__`.

The `module_paths` list adds search locations. Even with an empty list, imports can use the working directory or a `search` override. To disable file loading through modules, compile with `allow_imports: false`. This also disables `modulemeta`, `get_prog_origin`, and `get_jq_origin`. The filter `get_search_list` then returns an empty array.

### Reading environment variables

By default, `$ENV` holds a snapshot from compilation and `env` reads the host environment each time it runs. Pass a map of strings at compile time to give both readers the same fixed values. Missing keys return `null`. A local jq binding can still shadow `$ENV`.

```elixir
{:ok, program} = BeamJQ.compile("[$ENV.LANG, env.LANG, env.MISSING]", env: %{"LANG" => "en"})
Enum.to_list(BeamJQ.stream(program, [nil]))
# => [["en", "en", nil]]
```

### Dates and time zones

The date and time filters accept timestamps or jq datetime arrays as appropriate. Use `fromdate` and `todate` for UTC ISO 8601 conversion, `strptime` and `strftime` for custom formats, and `localtime` or `strflocaltime` for local time. The `time_zone` stream option accepts a name from the system time zone database, such as `"Asia/Tokyo"`. Use `time_zone: "UTC"` to skip the host `TZ` lookup and local zone files. The compile option `:env` does not set the stream time zone.

For week dates, include both the calendar year and a weekday for consistent results across hosts. Week 01 starts on the first Monday with `%W` or the first Sunday with `%U`. Earlier days in January belong to week 00. Use `%w` (Sunday is 0), `%u` (Sunday is 7), or a weekday name with `%a` or `%A`.

```elixir
{:ok, program} = BeamJQ.compile(~S'strptime("%Y %W %w") | mktime | todate')
Enum.to_list(BeamJQ.stream(program, ["2024 02 1"]))
# => ["2024-01-08T00:00:00Z"]
```
