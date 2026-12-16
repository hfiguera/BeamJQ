module

public import SingleByte
import all Lynx.Modules.Erlang.binary

@[expose] public section

namespace Elixir.BeamJQ.LiteralSplitLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Value
open Lynx.Binary (find longest parts)
open Erlang.erlang

-- Each cut is a separator at the earliest remaining offset.
inductive SplitFields (separator : List UInt8) : List UInt8 → List (List UInt8) → Prop
  | last {subject : List UInt8} (noMatch : ¬separator <:+: subject) :
      SplitFields separator subject [subject]
  | cut {before rest : List UInt8} {fields : List (List UInt8)}
      (first : ∀ i < before.length, ¬separator <+: (before ++ separator ++ rest).drop i)
      (remaining : SplitFields separator rest fields) :
      SplitFields separator (before ++ separator ++ rest) (before :: fields)

private def SearchCorrect (separator subject : List UInt8) (offset : Nat) : Option (Nat × Nat) → Prop
  | none => ¬separator <:+: subject
  | some (position, length) =>
      offset ≤ position ∧ length = separator.length ∧ separator <+: subject.drop (position - offset) ∧
      ∀ i < position - offset, ¬separator <+: subject.drop i

private theorem find_first_separator (separator subject : List UInt8) (nonempty : separator ≠ []) (offset : Nat) :
    SearchCorrect separator subject offset (find [separator] 0 (offset + subject.length) subject offset) := by
  induction subject generalizing offset with
  | nil => simp [find, SearchCorrect, nonempty]
  | cons head rest ih =>
    have available : ¬offset + (head :: rest).length ≤ offset := by simp
    rw [find, ite_eq_right available, ite_eq_right (Nat.not_lt_zero _), Nat.add_sub_cancel_left]
    by_cases starts : separator <+: head :: rest
    · have fits : separator.length ≤ rest.length + 1 := starts.length_le
      simp [longest, starts, fits, SearchCorrect]
    · simp only [longest, List.foldl_cons, List.foldl_nil, List.isPrefixOf_iff_prefix,
        starts, and_false, ite_false]
      rw [show offset + (head :: rest).length = offset + 1 + rest.length by simp; omega]
      have correct := ih (offset + 1)
      cases found : find [separator] 0 (offset + 1 + rest.length) rest (offset + 1) with
      | none => simpa [found, SearchCorrect, List.infix_cons_iff, starts] using correct
      | some result =>
        obtain ⟨position, length⟩ := result
        simp only [found, SearchCorrect] at correct
        obtain ⟨later, consumed, matchesHere, noEarlier⟩ := correct
        have step : position - offset = (position - (offset + 1)) + 1 := by omega
        refine ⟨by omega, consumed, ?_, ?_⟩
        · simpa only [step, List.drop_succ_cons] using matchesHere
        · intro i before
          cases i with
          | zero => simpa using starts
          | succ i =>
            simpa only [Nat.succ_eq_add_one, List.drop_succ_cons] using noEarlier i (by omega)

private theorem parts_are_greedy (separator subject : List UInt8) (nonempty : separator ≠ [])
    (fuel offset : Nat) (enough : subject.length ≤ fuel) :
    SplitFields separator subject (parts [separator] 0 (offset + subject.length) true fuel subject offset) := by
  induction fuel generalizing subject offset with
  | zero =>
    have empty : subject = [] := List.length_eq_zero_iff.mp (by omega)
    subst subject
    exact .last (by simpa)
  | succ fuel ih =>
    have found := find_first_separator separator subject nonempty offset
    rw [parts]
    cases search : find [separator] 0 (offset + subject.length) subject offset with
    | none =>
      rw [search] at found
      exact .last found
    | some hit =>
      rw [search] at found
      obtain ⟨position, length⟩ := hit
      obtain ⟨later, rfl, ⟨rest, hasSeparator⟩, noEarlier⟩ := found
      let before := subject.take (position - offset)
      have joined : before ++ separator ++ rest = subject := by
        rw [List.append_assoc, hasSeparator]
        exact List.take_append_drop ..
      have afterCut : subject.drop (position - offset + separator.length) = rest := by
        rw [← List.drop_drop, ← hasSeparator]
        simp
      have offsetFits : position - offset ≤ subject.length := by
        have size := congrArg List.length hasSeparator
        have nonzero : 0 < separator.length := List.length_pos_iff.mpr nonempty
        simp only [List.length_append, List.length_drop] at size
        omega
      have first : ∀ i < before.length, ¬separator <+: (before ++ separator ++ rest).drop i := by
        rw [joined]
        exact fun i earlier => noEarlier i (by simpa [before, List.length_take, Nat.min_eq_left offsetFits] using earlier)
      have totalSize : before.length + separator.length + rest.length = subject.length := by
        simpa only [List.length_append] using congrArg List.length joined
      have remainingFuel : rest.length ≤ fuel := by
        have nonzero : 0 < separator.length := List.length_pos_iff.mpr nonempty
        omega
      have restBudget : position + separator.length + rest.length = offset + subject.length := by
        simp only [before, List.length_take, Nat.min_eq_left offsetFits] at totalSize
        omega
      simp only [afterCut, ite_true]
      rw [← restBudget]
      have cut := SplitFields.cut first (ih rest (position + separator.length) remainingFuel)
      rwa [joined] at cut

private theorem split_matches_binary_model (subject separator : List UInt8)
    (hasSubject : subject ≠ []) (hasSeparator : separator ≠ []) :
    «split/2» (bytesTerm subject) (bytesTerm separator) =
      .ok (splitArray (parts [separator] 0 subject.length true subject.length subject 0)) := by
  rw [split_uses_global _ _ hasSubject hasSeparator]
  cases separator with
  | nil => exact (hasSeparator rfl).elim
  | cons first rest =>
    simp [Erlang.binary.«split/3», Lynx.Binary.bytes?, Lynx.Binary.patterns?, Term.properList?,
      Lynx.Binary.splitOptions?, Erlang.binary.binary_eq, bytesTerm, splitArray]
    rfl

theorem literal_split_is_greedy (subject separator : List UInt8) (hasSubject : subject ≠ [])
    (hasSeparator : separator ≠ []) :
    ∃ fields, SplitFields separator subject fields ∧
      «split/2» (bytesTerm subject) (bytesTerm separator) = .ok (splitArray fields) := by
  refine ⟨_, ?_, split_matches_binary_model subject separator hasSubject hasSeparator⟩
  simpa only [Nat.zero_add] using parts_are_greedy separator subject hasSeparator subject.length 0 (by omega)

theorem multibyte_split_law (overlapping : Bool) :
    «multibyte_split_consumes_each_leftmost_separator:ensures/1» (if overlapping then Term.true else Term.false) = .ok Term.true := by
  let a : List UInt8 := [97, 97, 97, 97, 97]
  let aa : List UInt8 := [97, 97]
  let text : List UInt8 := [195, 169, 97, 195, 169, 195, 169]
  let accent : List UInt8 := [195, 169]
  have cutsA : parts [aa] 0 a.length true a.length a 0 = [[], [], [97]] := by decide +kernel
  have cutsText : parts [accent] 0 text.length true text.length text 0 = [[], [97], [], []] := by decide +kernel
  have repeated := split_matches_binary_model a aa (by decide) (by decide)
  have utf8 := split_matches_binary_model text accent (by decide) (by decide)
  rw [cutsA] at repeated
  rw [cutsText] at utf8
  cases overlapping
  · change («split/2» (bytesTerm text) (bytesTerm accent) >>= _) = _
    rw [utf8]
    rfl
  · change («split/2» (bytesTerm a) (bytesTerm aa) >>= _) = _
    rw [repeated]
    rfl

end Elixir.BeamJQ.LiteralSplitLawsTest
