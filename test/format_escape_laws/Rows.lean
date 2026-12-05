module

public import Quotes
public import Erlang.lists

@[expose] public section

namespace Elixir.BeamJQ.FormatEscapeLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Format Erlang.erlang

def byteFields (fields : List (List UInt8)) : Term := Term.list (fields.map escapedBinary)

private theorem join_prepend_inserts_before_each_field (separator : List UInt8) (fields : List (List UInt8)) :
    Erlang.lists.«join_prepend/2» (escapedBinary separator) (byteFields fields) =
      .ok (byteFields (if fields.isEmpty then [] else separator :: fields.intersperse separator)) := by
  induction fields with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil => rfl
    | cons next tail =>
      change (Erlang.lists.«join_prepend/2» (escapedBinary separator) (byteFields (next :: tail)) >>= _) = _
      rw [ih]
      rfl

private theorem joins_fields_with_separators (separator : List UInt8) (fields : List (List UInt8)) :
    Erlang.lists.«join/2» (escapedBinary separator) (byteFields fields) =
      .ok (byteFields (fields.intersperse separator)) := by
  cases fields with
  | nil => rfl
  | cons first rest =>
    change (Erlang.lists.«join_prepend/2» (escapedBinary separator) (byteFields rest) >>= _) = _
    rw [join_prepend_inserts_before_each_field]
    cases rest <;> rfl

private theorem reverses_fields (fields suffix : List (List UInt8)) :
    Erlang.lists.«reverse/2» (byteFields fields) (byteFields suffix) =
      .ok (byteFields (fields.reverse ++ suffix)) := by
  induction fields generalizing suffix with
  | nil => rfl
  | cons first rest ih =>
    simpa only [byteFields, List.map_cons, Term.list, Erlang.lists.«reverse/2», List.reverse_cons,
      List.append_assoc, List.singleton_append] using ih (first :: suffix)

private theorem joins_binary_fields (fields : List (List UInt8)) :
    «iolist_to_binary/1» (byteFields fields) = .ok (escapedBinary fields.flatten) := by
  induction fields with
  | nil => exact iolist_to_binary_nil
  | cons first rest ih =>
    have inner := iolist_to_binary_join (escapedBinary first) (byteFields rest) ⟨first.toArray⟩
      ⟨rest.flatten.toArray⟩ (iolist_to_binary_binary _) ih
    have bytes : (⟨first.toArray⟩ : ByteArray) ++ ⟨rest.flatten.toArray⟩ =
        ⟨(first ++ rest.flatten).toArray⟩ := by
      apply ByteArray.ext
      simp [List.append_toArray]
    simp only [bytes] at inner
    exact inner

def successfulField (bytes : List UInt8) : Term :=
  .tuple #[.atom "ok", escapedBinary bytes]

inductive RenderedFields (format : Term) : List Term → List (List UInt8) → Prop
  | nil : RenderedFields format [] []
  | cons {value : Term} {input : List Term} {field : List UInt8} {output : List (List UInt8)}
      (rendered : «field/2» value format = .ok (successfulField field))
      (rest : RenderedFields format input output) :
      RenderedFields format (value :: input) (field :: output)

theorem row_preserves_field_order_and_separators (format : Term) (sep : List UInt8)
    (separator : «separator/1» format = .ok (escapedBinary sep))
    {input : List Term} {fields : List (List UInt8)} (rendered : RenderedFields format input fields)
    (accumulator : List (List UInt8)) :
    «row/3» (Term.list input) format (byteFields accumulator) =
      .ok (successfulField (((accumulator.reverse ++ fields).intersperse sep).flatten)) := by
  induction rendered generalizing accumulator with
  | nil =>
    rw [«row/3».eq_def]
    change («separator/1» format >>= _) = _
    have reversed : Erlang.lists.«reverse/2» (byteFields accumulator) Term.nil =
        .ok (byteFields (accumulator.reverse ++ [])) := reverses_fields accumulator []
    rw [separator, Lynx.Except.ok_bind, reversed, Lynx.Except.ok_bind,
      joins_fields_with_separators, Lynx.Except.ok_bind, joins_binary_fields]
    rfl
  | @cons value input field output head tail ih =>
    rw [«row/3».eq_def]
    change («field/2» value format >>= _) = _
    rw [head, Lynx.Except.ok_bind]
    simpa only [successfulField, byteFields, Term.list, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] using ih (field :: accumulator)

theorem row_stops_at_the_first_field_error (format reason : Term)
    {input : List Term} {fields : List (List UInt8)} (rendered : RenderedFields format input fields)
    (value : Term) (unread : List Term) (accumulator : List (List UInt8))
    (failure : «field/2» value format = .ok (.tuple #[.atom "error", reason])) :
    «row/3» (Term.list (input ++ value :: unread)) format (byteFields accumulator) =
      .ok (.tuple #[.atom "error", reason]) := by
  induction rendered generalizing accumulator with
  | nil =>
    rw [«row/3».eq_def]
    change («field/2» value format >>= _) = _
    rw [failure]
    rfl
  | @cons current input field output head tail ih =>
    rw [«row/3».eq_def]
    change («field/2» current format >>= _) = _
    rw [head, Lynx.Except.ok_bind]
    exact ih (field :: accumulator)

private theorem blank_and_quoted_csv_fields :
    RenderedFields (escapedBinary [99, 115, 118])
      [.atom "nil", escapedBinary [195, 169, 0], .atom "nil"]
      [[], [34, 195, 169, 92, 48, 34], []] := by
  refine .cons rfl (.cons ?_ (.cons rfl .nil))
  change («quote_field/2» (escapedBinary [195, 169, 0]) (escapedBinary [99, 115, 118]) >>= _) = _
  rw [csv_doubles_inner_quotes]
  rfl

private theorem blank_and_escaped_tsv_fields :
    RenderedFields (escapedBinary [116, 115, 118])
      [.atom "nil", escapedBinary [195, 169, 9], .atom "nil"]
      [[], [195, 169, 92, 116], []] := by
  refine .cons rfl (.cons ?_ (.cons rfl .nil))
  change («quote_field/2» (escapedBinary [195, 169, 9]) (escapedBinary [116, 115, 118]) >>= _) = _
  rw [tsv_escapes_separators_and_nul]
  rfl

private theorem shell_fields_include_an_empty_word :
    RenderedFields (escapedBinary [115, 104])
      [escapedBinary [97], escapedBinary [], escapedBinary [99]]
      [[39, 97, 39], [39, 39], [39, 99, 39]] := by
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  all_goals
    change («quote_field/2» (escapedBinary _) (escapedBinary [115, 104]) >>= _) = _
    rw [shell_quotes_single_quote_bytes]
    rfl

theorem row_examples : «table_rows_keep_empty_fields_and_accept_both_array_representations:ensures/0» =
    .ok Term.true := by
  have csvRow := row_preserves_field_order_and_separators (escapedBinary [99, 115, 118]) [44]
    rfl blank_and_quoted_csv_fields []
  have tsvRow := row_preserves_field_order_and_separators (escapedBinary [116, 115, 118]) [9]
    rfl blank_and_escaped_tsv_fields []
  have shellRow := row_preserves_field_order_and_separators (escapedBinary [115, 104]) [32]
    rfl shell_fields_include_an_empty_word []
  unfold «table_rows_keep_empty_fields_and_accept_both_array_representations:ensures/0»
  change (do
    let csv ← «row/3» (Term.list [.atom "nil", escapedBinary [195, 169, 0], .atom "nil"])
      (escapedBinary [99, 115, 118]) (byteFields [])
    let tagged ← «row/3» (Term.list [.atom "nil", escapedBinary [195, 169, 0], .atom "nil"])
      (escapedBinary [99, 115, 118]) (byteFields [])
    let tsv ← «row/3» (Term.list [.atom "nil", escapedBinary [195, 169, 9], .atom "nil"])
      (escapedBinary [116, 115, 118]) (byteFields [])
    let shell ← «row/3» (Term.list [escapedBinary [97], escapedBinary [], escapedBinary [99]])
      (escapedBinary [115, 104]) (byteFields [])
    «=:=/2» (.tuple #[csv, tagged, tsv, shell]) _) = _
  simp only [csvRow, tsvRow, shellRow, Lynx.Except.ok_bind]
  rfl

end Elixir.BeamJQ.FormatEscapeLawsTest
