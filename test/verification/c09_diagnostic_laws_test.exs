defmodule BeamJQ.Verification.C09DiagnosticLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.RuntimeError

  @compile {:no_warn_undefined, {RuntimeError, :iteration_message, 2}}
  @compile {:no_warn_undefined, {RuntimeError, :path_message, 2}}
  @compile {:no_warn_undefined, {RuntimeError, :operands_message, 5}}

  laws "flatten diagnostic message assembly" do
    postlude("../c09_diagnostic_laws")

    law(iteration_message_preserves_type_and_preview(type, rendered),
      requires: is_binary(type) and is_binary(rendered),
      expects:
        RuntimeError.iteration_message(type, rendered) ===
          :erlang.iolist_to_binary(["Cannot iterate over ", type, " (", rendered, ")"]),
      proof: ~LEAN"exact iteration_message_law type rendered requires"
    )

    law(path_messages_preserve_the_preview(rendered),
      requires: is_binary(rendered),
      expects:
        {RuntimeError.path_message(:result, rendered),
         RuntimeError.path_message(:iterate, rendered)} ===
          {:erlang.iolist_to_binary(["Invalid path expression with result ", rendered]),
           :erlang.iolist_to_binary([
             "Invalid path expression near attempt to iterate through ",
             rendered
           ])},
      proof: ~LEAN"exact path_messages_law rendered requires"
    )

    law(
      operand_message_preserves_both_operands_and_description(
        left_type,
        left,
        right_type,
        right,
        description
      ),
      requires:
        is_binary(left_type) and is_binary(left) and is_binary(right_type) and is_binary(right) and
          is_binary(description),
      expects:
        RuntimeError.operands_message(left_type, left, right_type, right, description) ===
          :erlang.iolist_to_binary([
            left_type,
            " (",
            left,
            ") and ",
            right_type,
            " (",
            right,
            ") ",
            description
          ]),
      proof: ~LEAN"exact operand_message_law left_type left right_type right description requires"
    )
  end
end
