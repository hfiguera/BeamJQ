defmodule BeamJQ.CounterLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator

  laws "stream counters" do
    law(labels_and_inputs_advance_independently(),
      ensures:
        (
          stream = Evaluator.new_counters()
          other = Evaluator.new_counters()
          initial = Evaluator.input_count(stream)
          first = Evaluator.next_label(stream)
          Evaluator.count_input(stream)
          second = Evaluator.next_label(stream)
          Evaluator.count_input(stream)

          {initial, first, second, Evaluator.input_count(stream), Evaluator.input_count(other),
           Evaluator.next_label(other)} === {0, 0, 1, 2, 0, 0}
        ),
      proof: ~LEAN"lynx_check (depth := 16)"
    )
  end
end
