# Security

## Report a vulnerability privately

Use [GitHub's private vulnerability report form](https://github.com/hfiguera/BeamJQ/security/advisories/new).
If the form is unavailable, open an issue asking the maintainer for a
private contact method. Keep the vulnerability details, sample inputs, and
logs out of public issues and pull requests.

In the private report, include the affected BeamJQ version or commit,
Elixir and Erlang/OTP versions, the smallest example that reproduces the
problem, and the impact on your application. Replace credentials and
customer data with invented values.

## Treat filters as code

Only compile filters and load modules you trust. By default, BeamJQ resolves imports
and captures `$ENV` during compilation. The `env` filter reads the process
environment during evaluation. A filter can also run indefinitely or
collect an entire input stream in memory.

Keep the filter source fixed when accepting a value from a user. For
example, pass a search term through a binding so it stays a string even
if it contains jq syntax.

```elixir
term = "tea"
{:ok, program} = BeamJQ.compile("select(.name == $term)", bindings: %{"term" => term})
Enum.to_list(BeamJQ.stream(program, [%{"name" => "tea"}, %{"name" => "coffee"}]))
# => [%{"name" => "tea"}]
```

## Limit what a filter can read

If the filter needs no host variables or modules, set both compile options.
Pass a fixed time zone separately when creating each stream.

```elixir
{:ok, program} =
  BeamJQ.compile("[$ENV, env, get_search_list]", env: %{}, allow_imports: false)

Enum.to_list(BeamJQ.stream(program, [nil], time_zone: "UTC"))
# => [[%{}, %{}, []]]
```

- The `:env` map replaces both environment readers. Its keys and values must
  be UTF-8 strings. Supply only values the filter may disclose. Under the
  default `env: :system`, an `"ENV"` binding shadows `$ENV` alone. Combining
  that binding with an explicit environment map raises `ArgumentError`.
- `allow_imports: false` rejects `import` and `include` before file lookup,
  including optional imports, raw data, and custom search paths. The
  compiler rejects calls that resolve to the builtins `modulemeta`,
  `get_prog_origin`, and `get_jq_origin`. The search list is empty and
  `$__loc__` still reports the supplied source name. Leave `:module_paths`
  empty in this mode. With imports enabled, an empty search list alone
  still allows imports from the working directory and metadata overrides.
- Local time filters use the stream's `:time_zone`. Without an explicit
  zone, BeamJQ checks the host's `TZ` even if `:env` is empty. Use `"UTC"`
  to avoid zone file reads. Treat other zone names and paths as trusted
  configuration.

A compiled program can retain environment values, arguments, bindings,
and imported data. When caching programs, separate entries by configuration
and trust boundary. Avoid logging compiled programs that contain secrets.

## Bound resource use separately

These options do not sandbox arbitrary code. A filter can allocate a large
value before producing its first result. For example, `Enum.take(stream, 1)`
limits the number of results, but `[inputs]` still collects the entire
remaining input. Apply resource limits to both compilation and enumeration.
Use an external isolation boundary when you need hard memory or CPU limits.
