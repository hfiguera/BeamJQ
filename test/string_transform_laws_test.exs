defmodule BeamJQ.StringTransformLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Compiler, Resolver}

  laws "literal trims, ASCII case, and interpolation lowering" do
    law(literal_trim_uses_one_binding_and_a_slice_at_the_requested_end(pattern, slot),
      ensures:
        {Resolver.trim_string(:startswith, pattern, slot),
         Resolver.trim_string(:endswith, pattern, slot),
         Resolver.trim_string(:both, pattern, slot)} ===
          {{:bind, slot, pattern, prefix_trim(slot)}, {:bind, slot, pattern, suffix_trim(slot)},
           {:bind, slot, pattern, {:pipe, prefix_trim(slot), suffix_trim(slot)}}},
      proof: ~LEAN"""
      simp [«literal_trim_uses_one_binding_and_a_slice_at_the_requested_end:ensures/2»,
        Elixir.BeamJQ.Resolver.«trim_string/3», Elixir.BeamJQ.Resolver.«trim_match/2»,
        Elixir.BeamJQ.Resolver.«trim_bounds/2», «prefix_trim/1», «suffix_trim/1», «trim_slice/2»,
        Erlang.erlang.«=:=/2»]
      """
    )

    law(ascii_case_changes_only_the_inclusive_codepoint_range(first, last, offset),
      ensures:
        Resolver.ascii_case_filter(first, last, offset) ===
          {:pipe, :explode,
           {:pipe,
            {:array,
             {:pipe, :iterate,
              {:conditional, {:binary, :gte, :identity, {:literal, first}},
               {:conditional, {:binary, :lte, :identity, {:literal, last}},
                {:binary, :add, :identity, {:literal, offset}}, :identity}, :identity}}},
            :implode}},
      proof: ~LEAN"""
      simp [«ascii_case_changes_only_the_inclusive_codepoint_range:ensures/3»,
        Elixir.BeamJQ.Resolver.«ascii_case_filter/3», Elixir.BeamJQ.Resolver.«map_filter/1»,
        Erlang.erlang.«=:=/2»]
      """
    )

    law(interpolation_formats_only_the_expression_and_appends_it(prefix, expression, formatter),
      ensures:
        Compiler.interpolate_string(prefix, expression, formatter) ===
          {:binary, :add, prefix, {:pipe, expression, {:format, formatter}}},
      proof: ~LEAN"""
      simp [«interpolation_formats_only_the_expression_and_appends_it:ensures/3»,
        Elixir.BeamJQ.Compiler.«interpolate_string/3», Erlang.erlang.«=:=/2»]
      """
    )
  end

  defp prefix_trim(slot) do
    variable = {:variable, slot}
    condition = {:string_predicate, :startswith, variable}
    {:conditional, condition, trim_slice({:pipe, variable, :length}, {:literal, nil}), :identity}
  end

  defp suffix_trim(slot) do
    variable = {:variable, slot}
    condition = {:string_predicate, :endswith, variable}
    finish = {:binary, :subtract, :length, {:pipe, variable, :length}}
    {:conditional, condition, trim_slice({:literal, nil}, finish), :identity}
  end

  defp trim_slice(first, last) do
    {:index, :identity, {:object, [{{:literal, "start"}, first}, {{:literal, "end"}, last}]},
     false}
  end
end
