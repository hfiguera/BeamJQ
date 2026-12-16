defmodule BeamJQ.CounterLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Counters

  laws "stream counters" do
    law(labels_and_inputs_advance_independently(),
      ensures:
        (
          stream = Counters.new()
          other = Counters.new()
          initial = Counters.input_count(stream)
          first = Counters.next_label(stream)
          Counters.count_input(stream)
          second = Counters.next_label(stream)
          Counters.count_input(stream)

          {initial, first, second, Counters.input_count(stream), Counters.input_count(other),
           Counters.next_label(other)} === {0, 0, 1, 2, 0, 0}
        ),
      proof: ~LEAN"lynx_check (depth := 16)"
    )
  end
end
