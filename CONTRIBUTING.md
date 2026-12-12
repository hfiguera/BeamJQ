# Contributing to BeamJQ

If a filter surprised you, a small example is a useful contribution on its
own. Include the filter, the input, and what you expected to see. For a
possible vulnerability, follow the [security policy](SECURITY.md).

## Reproduce a difference with jq

BeamJQ targets the jq 1.8.2 filter language. Check the
[known differences](docs/compatibility.md#known-compatibility-limits) first.
Then try the same filter and input on both sides. For example, this command
passes one array to jq and prints two numbers on separate lines.

```sh
printf '%s\n' '[{"id":1},{"id":2}]' | jq -c '.[] | .id'
```

In IEx, wrap the array in a list so BeamJQ also receives one document.

```elixir
{:ok, program} = BeamJQ.compile(".[] | .id")
rows = [%{"id" => 1}, %{"id" => 2}]
Enum.to_list(BeamJQ.stream(program, [rows]))
# => [1, 2]
```

If the results differ, include both outputs, any error messages, and the
versions from `jq --version` and `elixir --version`. Use made-up data and
remove secrets from logs.

## Run the tests

Use the Elixir and Erlang versions in [.tool-versions](.tool-versions).
Install [Elan](https://github.com/leanprover/elan) for the test dependency
Lynx. Lynx builds its Lean support on the first test run, even when you
skip the proofs. From the repository root, run

```sh
lean --version
mix deps.get --check-locked
mix test --warnings-as-errors --exclude laws
```

To run a single test file, try `mix test test/beam_jq_test.exs`.
To explore a filter interactively, start `iex -S mix`.

## Choose a regression test

- **Elixir API or streaming.** Add an ExUnit test under [test/](test/).
  For lazy streams, check what gets read when a caller stops early.
- **jq behavior.** Add a case to [compat/supplemental.ex](compat/supplemental.ex)
  alongside similar filters. Follow the [fixture setup](docs/compatibility.md#run-locally)
  and run `mix beamjq.compat --strict-upstream`. Leave the upstream fixtures
  unchanged so the same example runs against both implementations.
- **A function covered by a proof.** Find its laws in the
  [verification checklist](docs/verification-checklist.md) and run the
  affected proof groups using the [verification guide](docs/verification.md).

## Open a pull request

Keep the change focused. Describe what a caller will see, include the
example that led to the change, and list the checks you ran. If you changed
public behavior, update the relevant guide or API example.

Run `mix format` on changed Elixir files. For documentation changes, run
`mix docs --warnings-as-errors` and check the rendered page in `doc/`.
For performance changes, include before-and-after measurements using the
[benchmark guide](bench/README.md).
