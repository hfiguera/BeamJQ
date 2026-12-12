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

Only compile filters and load modules you trust. BeamJQ resolves imports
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
