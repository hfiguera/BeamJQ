defmodule BeamJQ.LiteralSplitLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{RuntimeError, Value}

  laws "literal split with nonempty separators" do
    postlude("literal_split_laws")
    cutoff(&RuntimeError.from_value/1)
    cutoff(&String.codepoints/1)

    law(literal_split_keeps_empty_fields(separator),
      requires: is_binary(separator),
      ensures:
        {Value.split(":é::", ":"), Value.split("", separator)} ===
          {{:ok, {:array, ["", "é", "", ""]}}, {:ok, {:array, []}}},
      proof: ~LEAN"exact literal_split_law separator requires"
    )

    law(multibyte_split_consumes_each_leftmost_separator(overlapping),
      requires: is_boolean(overlapping),
      ensures:
        if overlapping do
          Value.split("aaaaa", "aa") === {:ok, {:array, ["", "", "a"]}}
        else
          Value.split("éaéé", "é") === {:ok, {:array, ["", "a", "", ""]}} and
            Value.split("", "é") === {:ok, {:array, []}}
        end,
      proof: ~LEAN"""
      have choices : overlapping = Lynx.Term.true ∨ overlapping = Lynx.Term.false := by
        unfold «multibyte_split_consumes_each_leftmost_separator:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact multibyte_split_law true
      · exact multibyte_split_law false
      """
    )
  end
end
