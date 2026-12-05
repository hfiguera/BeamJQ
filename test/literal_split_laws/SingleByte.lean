module

public import Elixir.BeamJQ.LiteralSplitLawsTest
import all Lynx.Modules.Erlang.binary

@[expose] public section

namespace Elixir.BeamJQ.LiteralSplitLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Value
open Erlang.erlang

def bytesTerm (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)

def splitArray (pieces : List (List UInt8)) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "array", Term.list (pieces.map bytesTerm)]]

theorem split_uses_global (subject separator : List UInt8) (hasSubject : subject ≠ []) (hasSeparator : separator ≠ []) :
    «split/2» (bytesTerm subject) (bytesTerm separator) =
      (Erlang.binary.«split/3» (bytesTerm subject) (bytesTerm separator) (Term.list [.atom "global"]) >>=
        fun pieces => .ok (.tuple #[.atom "ok", .tuple #[.atom "array", pieces]])) := by
  cases subject <;> cases separator <;> first | contradiction | (unfold «split/2» bytesTerm; rfl)

theorem split_empty_subject (separator : UInt8) :
    «split/2» (bytesTerm []) (bytesTerm [separator]) = .ok (splitArray []) := rfl

theorem split_joined_fields (separator : UInt8) (fields : List (List UInt8))
    (fieldsExist : fields ≠ []) (subjectExists : List.intercalate [separator] fields ≠ [])
    (fieldContainsNoSeparator : ∀ field ∈ fields, separator ∉ field) :
    «split/2» (bytesTerm (List.intercalate [separator] fields)) (bytesTerm [separator]) =
      .ok (splitArray fields) := by
  rw [split_uses_global _ _ subjectExists (by simp)]
  have recovered := Erlang.binary.split_global_intercalate separator fields fieldsExist fieldContainsNoSeparator
  change Erlang.binary.«split/3» (bytesTerm (List.intercalate [separator] fields)) (bytesTerm [separator])
    (Term.list [.atom "global"]) = .ok (Term.list (fields.map bytesTerm)) at recovered
  rw [recovered, Lynx.Except.ok_bind]
  rfl

theorem split_reconstructs_subject (subject : List UInt8) (separator : UInt8) (nonempty : subject ≠ []) :
    ∃ fields : List (List UInt8),
      «split/2» (bytesTerm subject) (bytesTerm [separator]) = .ok (splitArray fields) ∧
      fields ≠ [] ∧ List.intercalate [separator] fields = subject ∧
      (∀ field ∈ fields, separator ∉ field) := by
  let fields := Erlang.binary.separated separator subject
  obtain ⟨existsFields, joins, bounded⟩ := Erlang.binary.separated_spec separator subject
  refine ⟨fields, ?_, existsFields, joins, fun field member => (bounded field member).1⟩
  have recovers := split_joined_fields separator fields existsFields (by rwa [joins])
    (fun field member => (bounded field member).1)
  rwa [joins] at recovers

theorem literal_split_law :
    «literal_split_keeps_empty_fields:ensures/0» = .ok Term.true := by
  let fields : List (List UInt8) := [[], [195, 169], [], []]
  let subject := List.intercalate [58] fields
  have recovered := split_joined_fields 58 fields (by decide) (by decide) (by
    intro field member
    simp [fields] at member
    rcases member with rfl | rfl | rfl <;> decide)
  have empty := split_empty_subject 58
  unfold «literal_split_keeps_empty_fields:ensures/0»
  change («split/2» (bytesTerm subject) (bytesTerm [58]) >>= _) = _
  rw [recovered, Lynx.Except.ok_bind]
  change («split/2» (bytesTerm []) (bytesTerm [58]) >>= _) = _
  rw [empty]
  rfl

end Elixir.BeamJQ.LiteralSplitLawsTest
