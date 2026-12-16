defmodule BeamJQ.CoreEvaluatorLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.{Assignment, Core, Navigation}
  alias BeamJQ.Number

  laws "core evaluator transitions" do
    postlude("core_evaluator_laws")
    termination_suffix(&:lists.keydelete3/3, ~LEAN"partial_fixpoint")
    termination_suffix(&:lists.zip/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Navigation.separate_locations?/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    cutoff(&BeamJQ.Decimal.arithmetic_value/1)

    law(
      navigation_records_steps_and_isolates_subexpressions(
        keys,
        previous,
        mode,
        key,
        value,
        pipeline
      ),
      ensures:
        Navigation.append({keys, previous, mode}, key, value) === {[key | keys], value, mode} and
          Navigation.subexpression({keys, previous, mode}, pipeline) ===
            [{:restore_path, {keys, previous, mode}} | pipeline],
      proof: ~LEAN"exact navigation_records_steps_law _ _ _ _ _ _"
    )

    law(getpath_extends_location(keys, current, mode, first, second, value),
      ensures:
        Navigation.track({keys, current, mode}, current, {:array, [first, second]}, value) ===
          {[second, first | keys], value, mode},
      proof: ~LEAN"exact getpath_extends_location_law _ _ _ _ _ _"
    )

    law(equal_values_keep_distinct_array_locations(id, item),
      ensures:
        Navigation.binding_changes_path?({[1], [item], {:strict, id}}, [item], {id, [0]}) === true and
          Navigation.binding_changes_path?({[0], [item], {:strict, id}}, [item], {id, [0]}) ===
            false,
      proof: ~LEAN"exact binding_location_law _ _"
    )

    law(raise_schedules_payload_before_error(filter, current, pipeline, pending, context),
      ensures:
        Core.step({:raise, filter}, current, pipeline, pending, context) ===
          {:evaluate, filter, current, [:raise_result | pipeline], pending},
      proof: ~LEAN"exact raise_transition_law _ _ _ _ _"
    )

    law(add_lowers_to_a_null_seeded_fold(generator, slot),
      ensures:
        BeamJQ.Resolver.add_filter(generator, slot) ===
          {:fold, generator, slot, {:literal, nil}, {:binary, :add, :identity, {:variable, slot}},
           :reduce},
      proof: ~LEAN"exact add_lowering_law _ _"
    )

    law(join_lowers_to_a_separator_bound_fold(separator, separator_slot, item),
      ensures:
        BeamJQ.Resolver.join_filter(separator, separator_slot, item) ===
          {:bind, separator_slot, separator,
           {:alternative,
            {:fold, :iterate, item, {:literal, nil},
             {:binary, :add,
              {:conditional, {:binary, :eq, :identity, {:literal, nil}}, {:literal, ""},
               {:binary, :add, :identity, {:variable, separator_slot}}},
              {:pipe, {:variable, item}, :join_value}}, :reduce}, {:literal, ""}}},
      proof: ~LEAN"exact join_lowering_law _ _ _"
    )

    law(keyed_order_collects_one_array_per_item(mode, key),
      ensures:
        BeamJQ.Resolver.order_filter(mode, key) ===
          {:order_by, mode, {:array, {:pipe, :iterate, {:array, key}}}},
      proof: ~LEAN"exact keyed_order_lowering_law _ _"
    )

    law(key_pairing_keeps_positions(first, second, item),
      ensures: :lists.zip([first, second], [item], :trim) === [{first, item}],
      proof: ~LEAN"exact key_pairing_law _ _ _"
    )

    law(binary_left_uses_original_input(operator, left, right, original, pipeline),
      ensures:
        Core.binary_right_frame(operator, left, original) ===
          {:right_operand, operator, left, original} and
          Core.binary_left_step(operator, left, right, original, pipeline) ===
            {left, original, [{:left_operand, operator, right} | pipeline]},
      proof: ~LEAN"exact operand_frames_law _ _ _ _ _"
    )

    law(optional_lookup_only_suppresses_lookup_errors(value, error),
      ensures:
        Core.access_action({:ok, value}, true) === {:ok, value} and
          Core.access_action({:error, error}, true) === :advance and
          Core.access_action({:error, error}, false) === {:error, error} and
          Core.access_action(:invalid_path, true) === :invalid_path,
      proof: ~LEAN"exact optional_lookup_law _ _"
    )

    law(object_member_requires_a_binary_key(key),
      ensures:
        Core.object_member_action(key) === if(is_binary(key), do: :write, else: :invalid_key),
      proof: ~LEAN"exact object_member_key_law _"
    )

    law(compound_remembers_original_root(operator, target, root),
      ensures:
        Core.compound_frame(operator, target, root) === {:compound_value, operator, target, root},
      proof: ~LEAN"exact compound_frame_law _ _ _"
    )

    law(compound_binds_one_rhs(operator, value),
      ensures:
        Assignment.compound_update(operator, value) ===
          if operator === :alternative do
            {:alternative, :identity, {:literal, value}}
          else
            {:binary, operator, :identity, {:literal, value}}
          end,
      proof: ~LEAN"exact compound_binds_one_rhs_law _ _"
    )

    law(range_resumes_only_when_unfinished(current, bound, mode, pipeline, pending, context),
      ensures:
        Core.range_action(true, current, bound, mode, pipeline, pending, context) === :advance and
          Core.range_action(false, current, bound, mode, pipeline, pending, context) ===
            {:emit, current, [{:range_next, {current, bound, mode}, pipeline, context} | pending]},
      proof: ~LEAN"exact range_resumes_law _ _ _ _ _ _"
    )

    law(unit_range_uses_ieee_order(left, right),
      requires: is_float(left) and is_float(right),
      ensures: Number.double_gte?({:number, left}, {:number, right}) === left >= right,
      proof: ~LEAN"exact finite_range_bound_law _ _ requires"
    )

    law(nan_bound_schedules_unit_successor(pipeline, pending, context),
      ensures:
        Core.range_action(
          Number.double_gte?({:number, 2.0}, {:number, :nan}),
          {:number, 2.0},
          {:number, :nan},
          :unit,
          pipeline,
          pending,
          context
        ) ===
          {:emit, {:number, 2.0},
           [{:range_next, {{:number, 2.0}, {:number, :nan}, :unit}, pipeline, context} | pending]},
      proof: ~LEAN"exact nan_range_bound_law _ _ _"
    )

    law(input_requests_one_read(current, pipeline, pending, context),
      ensures: Core.step(:input, current, pipeline, pending, context) === {:read_input, "break"},
      proof: ~LEAN"rfl"
    )

    law(halt_clears_pending_and_stops_source(current, pipeline, pending, context, source),
      ensures:
        Core.step(:halt, current, pipeline, pending, context) === :halt and
          case Core.stop(:halt, %{source: source, pending: pending, scope: context}) do
            {[:halt], %{source: {:stopped, stopped}, pending: [], scope: scope}} ->
              stopped === source and scope === context
          end,
      proof: ~LEAN"exact halt_clears_pending_law _ _ _ _ _"
    )

    law(object_constructor_preserves_original(key, filter, object, members, original, pipeline),
      requires: filter !== :shorthand,
      ensures:
        Core.object_key_frame(filter, object, members, original) ===
          {:object_key, filter, object, members, original} and
          Core.object_value_step(key, filter, object, members, original, pipeline) ===
            {filter, original, [{:object_value, key, object, members, original} | pipeline]},
      proof: ~LEAN"exact object_constructor_frame_law _ _ _ _ _ _ requires"
    )

    law(object_shorthand_reads_computed_key(key, object, members, original, pipeline),
      ensures:
        Core.object_value_step(key, :shorthand, object, members, original, pipeline) ===
          {{:access, key}, original, [{:object_value, key, object, members, original} | pipeline]},
      proof: ~LEAN"exact object_shorthand_frame_law _ _ _ _ _"
    )

    law(object_keys_read_in_insertion_order(first, second),
      ensures:
        BeamJQ.Object.keys(%BeamJQ.Object{reverse_keys: [second, first]}) === [first, second],
      proof: ~LEAN"exact object_key_order_law _ _"
    )

    law(object_item_preserves_cursor(key, next, rest, fields, pipeline, pending, context),
      requires: is_map_key(fields, key),
      ensures:
        Core.object_item([key, next | rest], fields, pipeline, pending, context) ===
          {key, :erlang.map_get(key, fields),
           [{:constructed_items, {[next | rest], fields}, pipeline, context} | pending]},
      proof: ~LEAN"exact object_item_law _ _ _ _ _ _ _ requires"
    )

    law(lowers_map(filter),
      ensures: BeamJQ.Resolver.map_filter(filter) === {:array, {:pipe, :iterate, filter}},
      proof: ~LEAN"exact map_lowering_law _"
    )

    law(schedules_pipe(left, right, value, pipeline, pending, context),
      ensures:
        Core.step({:pipe, left, right}, value, pipeline, pending, context) ===
          {:evaluate, left, value, [right | pipeline], pending},
      proof: ~LEAN"""
      exact schedules_pipe_law _ _ _ _ _ _
      """
    )

    law(logical_negation(value, pipeline, pending, context),
      ensures:
        Core.step(:not, value, pipeline, pending, context) === {:emit, value in [false, nil]},
      proof: ~LEAN"""
      exact logical_negation_law _ _ _ _
      """
    )

    law(lowers_booleans(left, right),
      ensures:
        BeamJQ.Compiler.infix_filter(:and, left, right) ===
          {:conditional, left, {:pipe, right, :truthy}, {:literal, false}} and
          BeamJQ.Compiler.infix_filter(:or, left, right) ===
            {:conditional, left, {:literal, true}, {:pipe, right, :truthy}},
      proof: ~LEAN"""
      exact lowers_booleans_law _ _
      """
    )

    law(lowers_select(predicate),
      ensures:
        BeamJQ.Resolver.select_filter(predicate) === {:conditional, predicate, :identity, :empty},
      proof: ~LEAN"exact lowers_select_law _"
    )

    law(schedules_alternative(id, right, current, pipeline, pending, context),
      ensures:
        Core.schedule_alternative(id, right, current, pipeline, pending, context) ===
          {[{:alternative_result, id} | pipeline],
           [{id, :alternative_fallback, right, current, pipeline, context} | pending]},
      proof: ~LEAN"""
      exact schedules_alternative_law _ _ _ _ _ _
      """
    )

    law(skips_false_alternative(id, pending),
      ensures: Core.alternative_output(false, id, pending) === :advance,
      proof: ~LEAN"""
      exact skips_false_alternative_law _ _
      """
    )

    law(cancels_only_own_fallback(id, pending),
      ensures:
        Core.alternative_output(0, id, [{id, :alternative_fallback} | pending]) ===
          {:emit, 0, pending},
      proof: ~LEAN"""
      exact cancels_only_own_fallback_law _ _
      """
    )

    law(schedules_inputs(value, pipeline, pending, context),
      ensures:
        Core.step(:inputs, value, pipeline, pending, context) ===
          {:read_inputs, [{:inputs, value, pipeline, context} | pending]},
      proof: ~LEAN"""
      exact schedules_inputs_law _ _ _ _
      """
    )

    law(resumes_array_iteration(value, next, rest, index, pipeline, pending, context),
      requires: is_integer(index),
      ensures:
        Core.array_item([value, next | rest], index, pipeline, pending, context) ===
          {:emit, value,
           [{:array_items, {[next | rest], index + 1}, pipeline, context} | pending]},
      proof: ~LEAN"""
      exact resumes_array_iteration_law _ _ _ _ _ _ _ requires
      """
    )

    law(defers_recursion_until_after_current(step, value, pipeline, pending, context),
      ensures:
        Core.schedule_recursion(step, value, pipeline, pending, context) ===
          {value, [{step, value, [{:recurse, step} | pipeline], context} | pending]},
      proof: ~LEAN"""
      exact defers_recursion_until_after_current_law _ _ _ _ _
      """
    )

    law(accepts_decisive_predicate_result(value),
      ensures:
        if Core.truthy?(value) do
          Core.quantifier_result(value, true) === {:emit, true} and
            Core.quantifier_result(value, false) === :advance
        else
          Core.quantifier_result(value, false) === {:emit, false} and
            Core.quantifier_result(value, true) === :advance
        end,
      proof: ~LEAN"""
      exact accepts_decisive_predicate_result_law _
      """
    )

    law(exhausted_quantifier_defaults(decisive),
      requires: is_boolean(decisive),
      ensures: Core.quantifier_default(decisive) === {:literal, not decisive},
      proof: ~LEAN"""
      have choices : decisive = Lynx.Term.true ∨ decisive = Lynx.Term.false := by
        unfold «exhausted_quantifier_defaults:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl <;> cbv
      """
    )
  end
end
