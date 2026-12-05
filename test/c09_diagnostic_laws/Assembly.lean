module

public import Elixir.BeamJQ.Verification.C09DiagnosticLawsTest
public import Elixir.BeamJQ.RuntimeError

@[expose] public section

namespace Elixir.BeamJQ.Verification.C09DiagnosticLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.RuntimeError Erlang.erlang

def diagnosticBytes (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

def textBytes (text : String) : List UInt8 := text.toUTF8.data.toList

private theorem diagnostic_binary_shape (value : Term) (binary : «is_binary/1» value = .ok Term.true) :
    ∃ bytes : List UInt8, value = diagnosticBytes bytes := by
  cases value <;> simp [«is_binary/1», Term.true] at binary
  rename_i bytes bits valid
  obtain ⟨bits, limit⟩ := bits
  cases bits with
  | zero => exact ⟨bytes.data.toList, by simp [diagnosticBytes]⟩
  | succ bits => simp at binary

theorem diagnostic_fragments_join_in_order (fragments : List (List UInt8)) :
    «iolist_to_binary/1» (Term.list (fragments.map diagnosticBytes)) =
      .ok (diagnosticBytes fragments.flatten) := by
  induction fragments with
  | nil => exact iolist_to_binary_nil
  | cons fragment rest ih =>
    have head : «iolist_to_binary/1» (diagnosticBytes fragment) = .ok (diagnosticBytes fragment) :=
      iolist_to_binary_binary _
    have joined := iolist_to_binary_join (diagnosticBytes fragment)
      (Term.list (rest.map diagnosticBytes)) ⟨fragment.toArray⟩ ⟨rest.flatten.toArray⟩ head ih
    have bytes : (⟨fragment.toArray⟩ : ByteArray) ++ ⟨rest.flatten.toArray⟩ =
        ⟨(fragment ++ rest.flatten).toArray⟩ := by
      apply ByteArray.ext
      simp [List.append_toArray]
    rw [bytes] at joined
    exact joined

theorem iteration_message_joins_bytes (kind preview : List UInt8) :
    «iteration_message/2» (diagnosticBytes kind) (diagnosticBytes preview) =
      .ok (diagnosticBytes (textBytes "Cannot iterate over " ++ kind ++ textBytes " (" ++ preview ++ textBytes ")")) := by
  unfold «iteration_message/2»
  change «iolist_to_binary/1» (Term.list
    ([textBytes "Cannot iterate over ", kind, textBytes " (", preview, textBytes ")"].map diagnosticBytes)) = _
  simpa [List.flatten_cons, List.append_assoc] using
    diagnostic_fragments_join_in_order [textBytes "Cannot iterate over ", kind, textBytes " (", preview, textBytes ")"]

theorem path_result_message_joins_bytes (preview : List UInt8) :
    «path_message/2» (.atom "result") (diagnosticBytes preview) =
      .ok (diagnosticBytes (textBytes "Invalid path expression with result " ++ preview)) := by
  unfold «path_message/2»
  change «iolist_to_binary/1» (Term.list
    ([textBytes "Invalid path expression with result ", preview].map diagnosticBytes)) = _
  simpa using diagnostic_fragments_join_in_order [textBytes "Invalid path expression with result ", preview]

theorem path_iteration_message_joins_bytes (preview : List UInt8) :
    «path_message/2» (.atom "iterate") (diagnosticBytes preview) =
      .ok (diagnosticBytes (textBytes "Invalid path expression near attempt to iterate through " ++ preview)) := by
  unfold «path_message/2»
  change «iolist_to_binary/1» (Term.list
    ([textBytes "Invalid path expression near attempt to iterate through ", preview].map diagnosticBytes)) = _
  simpa using diagnostic_fragments_join_in_order [textBytes "Invalid path expression near attempt to iterate through ", preview]

def operandFragments (leftType left rightType right description : List UInt8) : List (List UInt8) :=
  [leftType, textBytes " (", left, textBytes ") and ", rightType, textBytes " (", right, textBytes ") ", description]

theorem operand_message_joins_bytes (leftType left rightType right description : List UInt8) :
    «operands_message/5» (diagnosticBytes leftType) (diagnosticBytes left) (diagnosticBytes rightType)
      (diagnosticBytes right) (diagnosticBytes description) =
      .ok (diagnosticBytes (operandFragments leftType left rightType right description).flatten) := by
  unfold «operands_message/5»
  change «iolist_to_binary/1» (Term.list
    ((operandFragments leftType left rightType right description).map diagnosticBytes)) = _
  exact diagnostic_fragments_join_in_order _

theorem iteration_message_law (kind preview : Term)
    (required : «iteration_message_preserves_type_and_preview:requires/2» kind preview = .ok Term.true) :
    «iteration_message_preserves_type_and_preview:ensures/2» kind preview = .ok Term.true := by
  unfold «iteration_message_preserves_type_and_preview:requires/2» at required
  obtain ⟨kindBinary, previewBinary⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp required
  obtain ⟨kind, rfl⟩ := diagnostic_binary_shape _ kindBinary
  obtain ⟨preview, rfl⟩ := diagnostic_binary_shape _ previewBinary
  unfold «iteration_message_preserves_type_and_preview:ensures/2»
  rw [iteration_message_joins_bytes, Lynx.Except.ok_bind]
  change («iolist_to_binary/1» (Term.list
    ([textBytes "Cannot iterate over ", kind, textBytes " (", preview, textBytes ")"].map diagnosticBytes)) >>= _) = _
  rw [diagnostic_fragments_join_in_order, Lynx.Except.ok_bind]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  exact «=:=/2_self» _

theorem path_messages_law (preview : Term)
    (required : «path_messages_preserve_the_preview:requires/1» preview = .ok Term.true) :
    «path_messages_preserve_the_preview:ensures/1» preview = .ok Term.true := by
  obtain ⟨preview, rfl⟩ := diagnostic_binary_shape _ required
  unfold «path_messages_preserve_the_preview:ensures/1»
  rw [path_result_message_joins_bytes, Lynx.Except.ok_bind, path_iteration_message_joins_bytes, Lynx.Except.ok_bind]
  change («iolist_to_binary/1» (Term.list
    ([textBytes "Invalid path expression with result ", preview].map diagnosticBytes)) >>= _) = _
  rw [diagnostic_fragments_join_in_order, Lynx.Except.ok_bind]
  change («iolist_to_binary/1» (Term.list
    ([textBytes "Invalid path expression near attempt to iterate through ", preview].map diagnosticBytes)) >>= _) = _
  rw [diagnostic_fragments_join_in_order, Lynx.Except.ok_bind]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  exact «=:=/2_self» _

theorem operand_message_law (leftType left rightType right description : Term)
    (required : «operand_message_preserves_both_operands_and_description:requires/5»
      leftType left rightType right description = .ok Term.true) :
    «operand_message_preserves_both_operands_and_description:ensures/5»
      leftType left rightType right description = .ok Term.true := by
  unfold «operand_message_preserves_both_operands_and_description:requires/5» at required
  simp only [Lynx.Except.andAlso_eq_true, Term.true] at required
  obtain ⟨⟨⟨⟨leftTypeBinary, leftBinary⟩, rightTypeBinary⟩, rightBinary⟩, descriptionBinary⟩ := required
  obtain ⟨leftType, rfl⟩ := diagnostic_binary_shape _ leftTypeBinary
  obtain ⟨left, rfl⟩ := diagnostic_binary_shape _ leftBinary
  obtain ⟨rightType, rfl⟩ := diagnostic_binary_shape _ rightTypeBinary
  obtain ⟨right, rfl⟩ := diagnostic_binary_shape _ rightBinary
  obtain ⟨description, rfl⟩ := diagnostic_binary_shape _ descriptionBinary
  unfold «operand_message_preserves_both_operands_and_description:ensures/5»
  rw [operand_message_joins_bytes, Lynx.Except.ok_bind]
  change («iolist_to_binary/1» (Term.list
    ((operandFragments leftType left rightType right description).map diagnosticBytes)) >>= _) = _
  rw [diagnostic_fragments_join_in_order, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.Verification.C09DiagnosticLawsTest
