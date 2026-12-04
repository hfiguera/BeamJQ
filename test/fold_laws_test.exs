defmodule BeamJQ.FoldLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.{Fold, Limit}

  laws "keyed pending work" do
    postlude("fold_laws")

    law(takes_input_once(id, current, later),
      expects:
        Fold.take_input([{id, {:reduce_input, current}} | later], id) ===
          {current, [{id, {:reduce_input, nil}} | later]},
      proof: ~LEAN"exact takes_input_once_law _ _ _"
    )

    law(an_empty_update_leaves_null(id, value, mode, pipeline, context, later),
      expects:
        Fold.take_accumulator([{id, {:fold_finish, value, mode, pipeline, context}} | later], id) ===
          {value, [{id, {:fold_finish, nil, mode, pipeline, context}} | later]},
      proof: ~LEAN"exact takes_accumulator_law _ _ _ _ _ _"
    )

    law(
      foreach_extracts_the_committed_update(id, before, value, filter, pipeline, context, later),
      expects:
        Fold.accept_update(
          [{id, {:fold_finish, before, {:foreach, filter}, pipeline, context}} | later],
          id,
          value,
          {:foreach, filter}
        ) ===
          {:extract, filter, value,
           [{id, {:fold_finish, value, {:foreach, filter}, pipeline, context}} | later]},
      proof: ~LEAN"exact foreach_extracts_committed_update_law _ _ _ _ _ _ _"
    )

    law(limit_stops_at_its_boundary(id, filter, current, pipeline, context, count, later),
      expects:
        Limit.update_pending(
          [{filter, current, pipeline, context}, {id, {:limit_remaining, count}} | later],
          id,
          0,
          :eq
        ) === later,
      proof: ~LEAN"exact limit_stops_at_boundary_law _ _ _ _ _ _ _"
    )

    law(limit_preserves_the_queue_while_counting(id, count, remaining, later),
      expects:
        Limit.update_pending([{id, {:limit_remaining, count}} | later], id, remaining, :gt) ===
          [{id, {:limit_remaining, remaining}} | later],
      proof: ~LEAN"exact limit_continues_law _ _ _ _"
    )
  end
end
