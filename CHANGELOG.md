# Changelog

## 0.2.2 — 2026-12-16

This maintenance release expands formal verification with Lynx 0.4.0.
The public API and runtime requirements are unchanged. BeamJQ still has
no runtime dependencies.

- Verify that the optimized `sort_by(.key)` and `group_by(.key)` paths
  preserve input order on ties and `unique_by(.key)` keeps the first row
  for each distinct key. The proofs cover arrays of any finite length
  with null, boolean, integer or string keys. Missing fields count as null.
- Verify that array subtraction keeps every surviving occurrence in its
  original order for arrays of nulls, booleans, integers and strings.
- Check that object comparison sorts field names independently of insertion
  order. Extend `bsearch` proofs to cover duplicate matches, insertion
  points and comparison depth errors.

## 0.2.1 — 2026-12-12

- Fix `strptime` ignoring week numbers and weekdays in `%W` and `%U` dates.
  For example, `"2024 02 1" | strptime("%Y %W %w") | mktime | todate`
  now returns `"2024-01-08T00:00:00Z"`.
- Match jq 1.8.2 on Linux and macOS when weeks 00, 52, or 53 cross a
  calendar year boundary. On Linux, impossible week-zero dates can return
  negative month and day fields.
- Match jq's weekday calculation on macOS for January and February of
  non-leap century years such as 2100.

## 0.2.0 — 2026-12-12

- Pass `env: %{}` or a map of string pairs to `BeamJQ.compile/2` to replace
  both `$ENV` and `env` throughout a program and its imported modules.
- Set `allow_imports: false` to reject imports, includes, module metadata
  lookups, and origin queries. The default still allows module loading and
  uses the system environment.
- An explicit `:time_zone` on `BeamJQ.stream/3` now skips the host `TZ`
  lookup. Use `"UTC"` to avoid reading local zone files.

## 0.1.0 — 2026-12-12

BeamJQ runs jq filters directly on Elixir values. This first release targets
the jq 1.8.2 filter language and has no runtime dependencies.

- Compile a filter once with `BeamJQ.compile/2` and reuse it across requests.
  Pass values through named bindings or positional arguments.
- Run the filter over any enumerable of JSON-compatible values with
  `BeamJQ.stream/3`. Read just the first few results with `Enum.take/2`,
  or let the filter consume multiple inputs with `input` and `inputs`.
- Choose how to handle runtime errors. By default, an error raises when
  you reach it. Use `on_error: :emit` to receive errors alongside results.

Requires Elixir 1.18 or later in the 1.x series and Erlang/OTP 27 or later.
