defmodule BeamJQ.ValueLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Value

  laws "value classification and array length" do
    postlude("value_laws")

    law(classifies_atomic_values(),
      expects:
        Value.type(nil) === "null" and Value.type(false) === "boolean" and
          Value.type(true) === "boolean",
      proof: ~LEAN"rfl"
    )

    law(classifies_tagged_values(payload, token, sign, digits, exponent),
      expects:
        Value.type({:array, payload}) === "array" and Value.type({:number, payload}) === "number" and
          Value.type({:decimal, token, sign, digits, exponent}) === "number",
      proof: ~LEAN"rfl"
    )

    law(classifies_builtin_values(value),
      requires: is_number(value) or is_binary(value) or is_list(value) or is_map(value),
      expects:
        Value.type(value) ===
          cond do
            is_number(value) -> "number"
            is_binary(value) -> "string"
            is_list(value) -> "array"
            is_map(value) -> "object"
          end,
      proof: ~LEAN"exact builtin_classification_law value requires"
    )

    law(array_length_counts_one_more(first, rest),
      requires: is_integer(length(rest)),
      expects: Value.array_length([first | rest]) === {:ok, {:number, length(rest) + 1}},
      proof: ~LEAN"exact array_length_cons_law first rest requires"
    )
  end
end
