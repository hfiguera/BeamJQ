defmodule BeamJQ.SliceLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.ArrayDeletion

  laws "array slice splicing" do
    postlude("slice_laws")

    law(splice_replaces_the_selected_span(first, removed, last, replacement),
      ensures:
        ArrayDeletion.splice([first, removed, last], 1, 2, [replacement, replacement]) ===
          [first, replacement, replacement, last],
      proof: ~LEAN"exact splice_selected_law first removed last replacement"
    )

    law(slice_keeps_only_the_selected_span(first, selected, last),
      ensures: ArrayDeletion.slice([first, selected, last], 1, 2) === [selected],
      proof: ~LEAN"exact slice_selected_law first selected last"
    )
  end
end
