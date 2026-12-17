# BeamJQ

[![CI](https://github.com/hfiguera/BeamJQ/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hfiguera/BeamJQ/actions/workflows/ci.yml)
[![Hex version](https://img.shields.io/hexpm/v/beamjq.svg)](https://hex.pm/packages/beamjq)
[![HexDocs](https://img.shields.io/badge/HexDocs-API-6B46A1.svg)](https://hexdocs.pm/beamjq/)

Run [jq](https://jqlang.org/) filters directly on Elixir maps, lists, and streams.
BeamJQ is written in pure Elixir and has no runtime dependencies. You can use
it without installing jq or starting an external process.

For example, here’s how to get the IDs of paid orders from an API response.

```elixir
orders = [
  %{"id" => 101, "status" => "paid"},
  %{"id" => 102, "status" => "pending"},
  %{"id" => 103, "status" => "paid"}
]

{:ok, program} = BeamJQ.compile(~S'.[] | select(.status == "paid") | .id')
Enum.to_list(BeamJQ.stream(program, [orders]))
# => [101, 103]
```

`.[]` visits each order, `select` keeps the paid ones, and `.id` returns
their IDs. Reuse the compiled program for each page of results.

[Installation](#installation) · [Inputs and outputs](#inputs-and-outputs) ·
[Bindings](#passing-values-to-a-filter) · [Host access](#controlling-host-access) · [Streaming](#streaming-json-lines) · [Errors](#handling-errors) ·
[Compatibility](#compatibility) · [Guides](#guides)

## Installation

BeamJQ supports Elixir 1.18 or later in the 1.x series with Erlang/OTP 27
or later. It uses Elixir's built-in JSON module. For development, the
[pinned versions](.tool-versions) reproduce the proof and benchmark runs.

For [BeamJQ 0.2.2 on Hex](https://hex.pm/packages/beamjq/0.2.2), add this entry
to `deps/0` in your application's `mix.exs` and run `mix deps.get`.

```elixir
{:beamjq, "~> 0.2.2"}
```

To try the examples directly from a checkout, run these commands in the BeamJQ directory.

```sh
mix deps.get
iex -S mix
```

To use a local checkout in another Mix project, use a path dependency
instead. Adjust the path to match your directory layout.

```elixir
{:beamjq, path: "../BeamJQ"}
```

## Inputs and outputs

`BeamJQ.compile/1` turns a filter string into a reusable program.
`BeamJQ.stream/2` takes that program and an enumerable of input values.
It returns a lazy stream, so evaluation starts when you ask for results.

**Wrap a single document in a list, even when the document is itself a list.**
The opening example passes `[orders]` so jq sees the whole array. Try
`length` with and without that outer list.

```elixir
{:ok, program} = BeamJQ.compile("length")

Enum.to_list(BeamJQ.stream(program, [["red", "blue"]]))
# => [2]

Enum.to_list(BeamJQ.stream(program, ["red", "blue"]))
# => [3, 4]
```

The first call counts the elements of one array. The second counts the
characters in each of two strings.

Use maps with string keys for JSON objects, lists for arrays, and `nil` for
`null`. Strings, numbers, and booleans pass in as ordinary Elixir values.
Each input can produce zero, one, or many results.

| Filter | One input document | Results after `Enum.to_list/1` |
| --- | --- | --- |
| `empty` | `%{}` | `[]` |
| `.missing` | `%{}` | `[nil]` |
| `[]` | `%{}` | `[[]]` |
| `.[]` | `[1, 2]` | `[1, 2]` |
| `[.[]]` | `[1, 2]` | `[[1, 2]]` |

## Passing values to a filter

Use `bindings` to pass a value by name. A key such as `"minimum"` becomes
`$minimum` in the filter. This keeps the filter text independent of the data.

```elixir
{:ok, program} = BeamJQ.compile("select(. >= $minimum)", bindings: %{"minimum" => 3})
Enum.to_list(BeamJQ.stream(program, [2, 5, 1, 3]))
# => [5, 3]
```

## Controlling host access

By default, `$ENV` captures the host environment during compilation, `env`
reads it during evaluation, and filters can load modules from disk. To
run the same filter with a fixed environment on every machine, supply
a map when you compile it.

```elixir
options = [env: %{"REGION" => "west"}, allow_imports: false]
{:ok, program} = BeamJQ.compile("{id: .id, region: env.REGION}", options)
Enum.to_list(BeamJQ.stream(program, [%{"id" => 42}], time_zone: "UTC"))
# => [%{"id" => 42, "region" => "west"}]
```

- `env: %{}` exposes an empty object through both `env` and `$ENV`. Any
  supplied map replaces the entire environment, even in imported modules.
- `allow_imports: false` rejects module and data imports, includes, and
  calls to module metadata and origin builtins during compilation.
- `time_zone: "UTC"` on the stream avoids looking up the host's `TZ` and
  reading local zone files. Timezone selection is independent of `:env`.

**Only compile trusted filters.** These controls do not limit CPU time,
memory, or output size. See the [security guide](SECURITY.md) for details.

## Streaming JSON Lines

Suppose each line of `requests.jsonl` looks like `{"status":503,"path":"/orders"}`.
You can find the first ten requests that returned a server error without
loading the entire file into memory.

```elixir
filter = "fromjson | select(.status >= 500 and .status < 600) | .path"
{:ok, program} = BeamJQ.compile(filter)
lines = File.stream!("requests.jsonl")

Enum.take(BeamJQ.stream(program, lines), 10)
```

`fromjson` parses each line as the stream reads it. Leave it out if your
application already decoded the JSON.
Filters such as `[inputs]` collect all remaining values before they emit
a result, so use them only when the collection fits in memory.

To let a filter read the entire input source itself, pass `null_input: true`.
The filter runs once with `nil` as its starting value, and `inputs` can read
every item, including the first one.

```elixir
{:ok, program} = BeamJQ.compile("reduce inputs as $n (0; . + $n)")
Enum.to_list(BeamJQ.stream(program, 1..4, null_input: true))
# => [10.0]
```

## Handling errors

An invalid filter returns `{:error, message}` at compile time. A runtime
error raises `BeamJQ.RuntimeError` when you reach it in the stream.

Use `on_error: :emit` to receive the error in place and continue with the
next input. Here the second row is a number, so `.id` fails on that row
and the third row still produces a result.

```elixir
{:ok, program} = BeamJQ.compile(".id")
rows = [%{"id" => 101}, 42, %{"id" => 103}]

results = BeamJQ.stream(program, rows, on_error: :emit)

Enum.map(results, fn
  {:error, %BeamJQ.RuntimeError{}} -> :invalid_row
  id -> id
end)
# => [101, :invalid_row, 103]
```

Exceptions raised by the input enumerable, such as a file read failure,
still propagate to the caller.

## Compatibility

BeamJQ targets the **jq 1.8.2 filter language**. The test suite runs upstream
fixtures and compares additional filters directly with the jq executable.
The [compatibility guide](docs/compatibility.md) shows known differences in
regular expressions, math functions, sorting, and time zone abbreviations.

Two details matter when moving between jq and Elixir.

- **Object order.** Objects built inside a filter retain field order. Elixir
  maps follow map enumeration order. Use `tojson` inside the filter if you
  need the original field order of an object parsed with `fromjson`.
- **Numbers.** Arithmetic uses double precision. If the spelling of a decimal
  matters, use `tostring` or `tojson` before returning it to Elixir.

## Guides

See the [API reference](https://hexdocs.pm/beamjq/BeamJQ.html) for all options
and their defaults. In IEx, type `h BeamJQ.compile/2` or `h BeamJQ.stream/3`.

- [Writing jq filters](docs/filters.md) covers selection, updates, grouping,
  recursion, formatting, and more with runnable Elixir examples.
- [Testing and verification](docs/verification.md) explains how to run the
  tests and Lean proofs. The [verification checklist](docs/verification-checklist.md)
  shows which inputs each proof covers, including when `unique_by(.key)`
  keeps the first row for each distinct key.
- The [benchmark guide](bench/README.md) explains how to measure speed, memory use,
  and time to first output.

## Contributing

The [contributing guide](CONTRIBUTING.md) shows how to reproduce a difference
with jq, run the tests, and submit a change. See the [changelog](CHANGELOG.md)
for release notes. To report a vulnerability privately, follow the
[security policy](SECURITY.md).

## License

BeamJQ is available under the [MIT License](LICENSE).
The [filter definitions adapted from jq](lib/beam_jq/builtins.ex) retain
Stephen Dolan's original copyright and permission notice.
