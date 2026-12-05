defmodule BeamJQ.Verification.C09DiagnosticLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.RuntimeError

  @compile {:no_warn_undefined, {RuntimeError, :iteration_message, 2}}
  @compile {:no_warn_undefined, {RuntimeError, :path_message, 2}}
  @compile {:no_warn_undefined, {RuntimeError, :operands_message, 5}}
  @compile {:no_warn_undefined, {RuntimeError, :truncate, 1}}
  @compile {:no_warn_undefined, {RuntimeError, :utf8_prefix, 2}}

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

  laws "flatten diagnostic UTF-8 truncation" do
    postlude("../c09_truncation_laws")
    termination_suffix(&RuntimeError.utf8_suffix/2, ~LEAN"partial_fixpoint")

    law(short_previews_keep_every_byte(encoded),
      requires: is_binary(encoded) and byte_size(encoded) <= 29,
      expects: RuntimeError.truncate(encoded) === encoded,
      proof: ~LEAN"exact short_previews_keep_every_byte_law encoded requires"
    )

    law(utf8_preview_keeps_only_complete_scalars(),
      expects:
        {RuntimeError.utf8_prefix("aé🙂Z", 2), RuntimeError.utf8_prefix("aé🙂Z", 3),
         RuntimeError.utf8_prefix("aé🙂Z", 5), RuntimeError.utf8_prefix("aé🙂Z", 7)} ===
          {"a", "aé", "aé", "aé🙂"},
      proof: ~LEAN"set_option maxRecDepth 4096 in cbv"
    )
  end
end
