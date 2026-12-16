defmodule BeamJQ.Verification.S12LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "regex compiler flag mapping" do
    law(compiler_flags_map_to_regex_options(flag),
      ensures:
        BeamJQ.RegexEngine.compile_option(flag) ===
          case flag do
            ?i -> [:caseless]
            ?x -> [:extended]
            ?m -> [:dotall]
            ?p -> [:dotall]
            _ -> []
          end,
      proof: ~LEAN"""
      cases flag <;> try rfl
      rename_i code
      by_cases i : code = 105 <;> by_cases x : code = 120 <;> by_cases m : code = 109 <;> by_cases p : code = 112 <;>
        simp_all [«compiler_flags_map_to_regex_options:ensures/1», Elixir.BeamJQ.RegexEngine.«compile_option/1», Lynx.Term.isMember, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
