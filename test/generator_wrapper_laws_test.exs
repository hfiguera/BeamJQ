defmodule BeamJQ.GeneratorWrapperLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Resolver

  laws "generator and type-selection wrappers" do
    law(isempty_takes_false_from_the_first_result_or_true_on_exhaustion(generator),
      ensures:
        Resolver.isempty_filter(generator) ===
          {:first, {:comma, [{:pipe, generator, {:literal, false}}, {:literal, true}]}},
      proof: ~LEAN"""
      simp [«isempty_takes_false_from_the_first_result_or_true_on_exhaustion:ensures/1»,
        Elixir.BeamJQ.Resolver.«isempty_filter/1», Erlang.erlang.«=:=/2»]
      """
    )

    law(
      skip_binds_the_count_once_and_branches_before_reading(count_filter, count, generator, item),
      ensures:
        case Resolver.skip_filter(count_filter, count, generator, item) do
          {:bind, slot, source, {:conditional, positive, _, other}} ->
            zero = {:literal, {:decimal, "0", 0, false, 0}}

            nonpositive =
              {:conditional, {:binary, :eq, {:variable, count}, zero}, generator,
               {:raise, {:literal, "skip doesn't support negative count"}}}

            {slot, source, positive, other} ===
              {count, count_filter, {:binary, :gt, {:variable, count}, zero}, nonpositive}
        end,
      proof: ~LEAN"""
      simp [«skip_binds_the_count_once_and_branches_before_reading:ensures/4»,
        Elixir.BeamJQ.Resolver.«skip_filter/4», Erlang.erlang.«=:=/2»]
      exact Lynx.Term.compareExact_self _
      """
    )

    law(skip_counts_each_item_before_deciding_to_emit(count_filter, count, generator, item),
      ensures:
        case Resolver.skip_filter(count_filter, count, generator, item) do
          {:bind, _, _, {:conditional, _, positive, _}} ->
            positive ===
              {:fold, generator, item, {:variable, count},
               {:binary, :subtract, :identity, {:literal, {:decimal, "1", 0, false, 1}}},
               {:foreach,
                {:conditional,
                 {:binary, :lt, :identity, {:literal, {:decimal, "0", 0, false, 0}}},
                 {:variable, item}, :empty}}}
        end,
      proof: ~LEAN"""
      simp [«skip_counts_each_item_before_deciding_to_emit:ensures/4»,
        Elixir.BeamJQ.Resolver.«skip_filter/4», Erlang.erlang.«=:=/2»]
      """
    )

    law(type_selectors_keep_the_original_value_on_a_match(type),
      ensures:
        Resolver.type_selector_filter(type) ===
          {:conditional, {:binary, :eq, :type, {:literal, type}}, :identity, :empty},
      proof: ~LEAN"""
      simp [«type_selectors_keep_the_original_value_on_a_match:ensures/1»,
        Elixir.BeamJQ.Resolver.«type_selector_filter/1», Elixir.BeamJQ.Resolver.«select_filter/1»,
        Erlang.erlang.«=:=/2»]
      """
    )
  end
end
