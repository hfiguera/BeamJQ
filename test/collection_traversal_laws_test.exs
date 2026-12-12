defmodule BeamJQ.CollectionTraversalLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.{Add, Entries}

  @compile {:no_warn_undefined, [{Entries, :enumerate, 4}, {Entries, :entry, 2}]}

  laws "array segment order and entry indices" do
    postlude("collection_traversal_laws")
    termination_suffix(&Entries.enumerate/4, ~LEAN"partial_fixpoint")

    law(segments_preserve_order_and_nesting(x, y),
      expects: Add.finish({:segments, [[[y]], [], [x]]}) === {:array, [x, [y]]},
      proof: ~LEAN"exact ⟨0, fun depth _ => segment_example depth x y⟩"
    )

    law(entries_keep_the_original_position(x, y),
      expects:
        Entries.enumerate([x, y], 0, [], :ordered) ===
          [Entries.entry({:number, 0}, x), Entries.entry({:number, 1}, y)],
      proof: ~LEAN"exact entry_example x y"
    )

    law(public_entries_keep_the_original_position(x, y),
      expects:
        Entries.enumerate([x, y], 0, [], :public) ===
          [%{"key" => 0, "value" => x}, %{"key" => 1, "value" => y}],
      proof: ~LEAN"exact public_entry_example x y"
    )
  end
end
