# BeamJQ

BeamJQ is a planned pure Elixir library for running jq filters directly on JSON-compatible Elixir data. The intended Hex package name is `beamjq` and the public module is `BeamJQ`.

## Compatibility goal

Target the full jq filter language from a pinned upstream release. Preserve each filter’s ordered outputs and errors, including the distinction between no output, a single null, and a single empty array. The library should support filters that consume multiple inputs. The project scope is the library API. Applications should be able to use it without installing jq, invoking a shell command, or loading native bindings.

## First milestone

Choose the reference release and build the compatibility test runner first. Read upstream’s language fixtures unchanged and report passed, failed, and skipped cases. Include observable language behavior covered by upstream shell tests. Use the pinned jq executable as a reference in CI for additional cases. CLI-specific behavior is outside the compatibility target.

Compiling a filter once and consuming its results as an Elixir stream is a proposed API. The exact signatures and target jq release are still open.

[Upstream jq repository](https://github.com/jqlang/jq)
