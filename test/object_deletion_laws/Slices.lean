module

public import ArrayFrame

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.ArrayDeletion

abbrev Spans := List (Int × Int)

def spanTerm (first last : Int) : Term := .tuple #[.integer first, .integer last]

def spanTerms (spans : Spans) : Term :=
  Term.list (spans.map fun (first, last) => spanTerm first last)

def covered (spans : Spans) (position : Int) : Bool :=
  spans.any fun (first, last) => decide (first ≤ position ∧ position < last)

def survivors (spans : Spans) (position : Int) : List Term → List Term
  | [] => []
  | item :: rest =>
    if covered spans position then survivors spans (position + 1) rest
    else item :: survivors spans (position + 1) rest

private theorem span_witness {input : Term} (valid : «span_list?/1» input = .ok Term.true) :
    ∃ spans, input = spanTerms spans := by
  cases input with
  | nil => exact ⟨[], rfl⟩
  | cons key tail =>
    unfold «span_list?/1» at valid
    split at valid
    · rename_i first last rest shape
      have ⟨headIs, tailIs⟩ := Term.cons.inj shape
      subst key rest
      cases first <;> cases last <;> simp [«is_integer/1», Term.true, Term.false] at valid
      obtain ⟨spans, rfl⟩ := span_witness valid
      exact ⟨(_, _) :: spans, rfl⟩
    · simp [Term.true] at valid
  | _ =>
    unfold «span_list?/1» at valid
    simp [Term.true] at valid
termination_by sizeOf input

private theorem mark_step (entries : Entries) (first last : Int) (inside : first < last) :
    «mark/3» (.map entries) (.integer first) (.integer last) =
      «mark/3» (.map ((.integer first, Term.true) :: entries)) (.integer (first + 1)) (.integer last) := by
  conv => lhs; unfold «mark/3»
  simp [«</2_integers», inside, Term.true, Erlang.maps.«put/3», «+/2_integers»]

private theorem mark_empty (entries : Entries) (first last : Int) (empty : last ≤ first) :
    «mark/3» (.map entries) (.integer first) (.integer last) = .ok (.map entries) := by
  unfold «mark/3»
  simp [«</2_integers», Int.not_lt.mpr empty, Term.false]

private theorem mark_spec (entries : Entries) (first last : Int) :
    ∃ marked, «mark/3» (.map entries) (.integer first) (.integer last) = .ok (.map marked) ∧
      ∀ position, lookup marked (.integer position) =
        if first ≤ position ∧ position < last then some Term.true else lookup entries (.integer position) := by
  by_cases nonempty : first < last
  · rw [mark_step _ _ _ nonempty]
    obtain ⟨marked, computed, queries⟩ := mark_spec ((.integer first, Term.true) :: entries) (first + 1) last
    refine ⟨marked, computed, fun position => ?_⟩
    rw [queries, lookup_cons]
    by_cases equal : position = first
    · subst position
      simp [nonempty]
    · have later : first ≤ position ↔ first + 1 ≤ position := by omega
      simp [Term.compareExact_eq_integer, equal, later]
  · exact ⟨entries, mark_empty _ _ _ (by omega), fun position => (ite_eq_right (by omega)).symm⟩
termination_by (last - first).toNat
decreasing_by omega

private theorem collect_spec (spans : Spans) (entries : Entries) :
    ∃ marked, «collect/2» (spanTerms spans) (.map entries) = .ok (.map marked) ∧
      ∀ position, lookup marked (.integer position) =
        if covered spans position then some Term.true else lookup entries (.integer position) := by
  induction spans generalizing entries with
  | nil => exact ⟨entries, by unfold «collect/2»; rfl, fun _ => rfl⟩
  | cons span rest ih =>
    rcases span with ⟨first, last⟩
    obtain ⟨withSpan, step, spanLookup⟩ := mark_spec entries first last
    obtain ⟨marked, computed, tailLookup⟩ := ih withSpan
    refine ⟨marked, ?_, fun position => ?_⟩
    · change «collect/2» (.cons (spanTerm first last) (spanTerms rest)) (.map entries) = _
      unfold «collect/2» spanTerm
      simp [step, computed]
    · rw [tailLookup, spanLookup]
      change _ = if (decide (first ≤ position ∧ position < last) || covered rest position) then _ else _
      by_cases here : first ≤ position ∧ position < last <;>
        cases covered rest position <;> simp [here]

private theorem discard_spec (items : List Term) (spans : Spans) (position : Int) (entries : Entries)
    (queries : ∀ index, lookup entries (.integer index) =
      if covered spans index then some Term.true else none) :
    «discard/3» (Term.list items) (.map entries) (.integer position) =
      .ok (Term.list (survivors spans position items)) := by
  induction items generalizing position with
  | nil => unfold «discard/3» survivors; rfl
  | cons item rest ih =>
    have read := map_get entries (.integer position) nothing
    change Elixir.Map.«get/2» (.map entries) (.integer position) = _ at read
    rw [queries] at read
    cases hit : covered spans position
    · conv => lhs; unfold «discard/3»
      simp [read, hit, survivors, nothing, Term.isMember, «+/2_integers», ih]
    · conv => lhs; unfold «discard/3»
      simp [read, hit, survivors, nothing, Term.true, Term.isMember, «+/2_integers», ih]

private theorem reference_covered (spans : Spans) (position : Int) :
    «covered?/2» (spanTerms spans) (.integer position) =
      .ok (if covered spans position then Term.true else Term.false) := by
  induction spans with
  | nil => unfold «covered?/2»; rfl
  | cons span rest ih =>
    rcases span with ⟨first, last⟩
    change «covered?/2» (.cons (spanTerm first last) (spanTerms rest)) (.integer position) = _
    unfold «covered?/2» spanTerm
    change _ = Except.ok (if decide (first ≤ position ∧ position < last) || covered rest position
      then Term.true else Term.false)
    by_cases lower : first ≤ position <;> by_cases upper : position < last <;>
      cases later : covered rest position <;>
      simp [lower, upper, later, «=</2_integers», «</2_integers», Term.true, Term.false, ih]

private theorem reference_survivors (items : List Term) (spans : Spans) (position : Int) :
    «slice_survivors/3» (Term.list items) (spanTerms spans) (.integer position) =
      .ok (Term.list (survivors spans position items)) := by
  induction items generalizing position with
  | nil => unfold «slice_survivors/3» survivors; rfl
  | cons item rest ih =>
    conv => lhs; unfold «slice_survivors/3»
    cases hit : covered spans position <;>
      simp [reference_covered, «+/2_integers», ih, hit, survivors, Term.true, Term.false, Term.isMember]

private theorem discard_survivors (items : List Term) (spans : Spans) :
    «discard/2» (Term.list items) (spanTerms spans) = .ok (Term.list (survivors spans 0 items)) := by
  obtain ⟨entries, computed, queries⟩ := collect_spec spans []
  unfold «discard/2»
  rw [computed, Lynx.Except.ok_bind]
  exact discard_spec items spans 0 entries queries

theorem slice_survivor_law (items spans size : Term)
    (required : «keeps_slots_outside_slices:requires/3» items spans size = .ok Term.true) :
    «keeps_slots_outside_slices:ensures/3» items spans size = .ok Term.true := by
  unfold «keeps_slots_outside_slices:requires/3» at required
  obtain ⟨length, measured, accepted⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨_, spansOk⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp accepted
  obtain ⟨original, rfl, _⟩ := length_witness items length measured
  obtain ⟨ranges, rfl⟩ := span_witness spansOk
  simp [«keeps_slots_outside_slices:ensures/3», discard_survivors, reference_survivors, «=:=/2»]

private theorem duplicate_span (items : List Term) (spans : Spans) (span : Int × Int) (position : Int) :
    survivors (span :: span :: spans) position items =
      survivors (span :: spans) position items := by
  induction items generalizing position with
  | nil => rfl
  | cons item rest ih =>
    have same : covered (span :: span :: spans) position = covered (span :: spans) position := by
      simp [covered]
    simp only [survivors, same, ih]

private theorem alias_witness {index size : Term} (valid : «valid_alias?/2» index size = .ok Term.true) :
    ∃ (i n : Int), index = .integer i ∧ size = .integer n ∧ 0 ≤ i ∧ i < n := by
  unfold «valid_alias?/2» at valid
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at valid
  obtain ⟨⟨⟨indexInt, sizeInt⟩, nonnegative⟩, inBounds⟩ := valid
  cases index <;> simp [«is_integer/1»] at indexInt
  cases size <;> simp [«is_integer/1»] at sizeInt
  rename_i i n
  have low : 0 ≤ i := by simpa [«=</2_integers», Term.true, Term.false] using nonnegative
  have high : i < n := by simpa [«</2_integers», Term.true, Term.false] using inBounds
  exact ⟨i, n, rfl, rfl, low, high⟩

theorem aliased_slot_law (items spans index size : Term)
    (required : «deletes_aliased_slot_once:requires/4» items spans index size = .ok Term.true) :
    «deletes_aliased_slot_once:ensures/4» items spans index size = .ok Term.true := by
  unfold «deletes_aliased_slot_once:requires/4» at required
  obtain ⟨length, measured, accepted⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨matched, spansOk⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp accepted
  obtain ⟨equal, aliasOk⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp matched
  obtain ⟨original, rfl, rfl⟩ := length_witness items length measured
  have same : size = .integer original.length := by
    simpa [«=:=/2», Term.equalExact_eq_decide, Term.true, Term.false] using equal
  subst size
  obtain ⟨ranges, rfl⟩ := span_witness spansOk
  obtain ⟨index, n, rfl, sizeIs, _, _⟩ := alias_witness aliasOk
  have lengthIs : n = (original.length : Int) := by simpa using sizeIs.symm
  subst n
  unfold «deletes_aliased_slot_once:ensures/4» «discard_aliases/4» «index_span/2»
  simp only [«+/2_integers», «-/2», Lynx.Except.ok_bind, Int.add_zero, Int.sub_add_cancel]
  change (do
    let result ← «discard/2» (Term.list original) (spanTerms ((index, index + 1) :: (index, index + 1) :: ranges))
    let expected ← «slice_survivors/3» (Term.list original) (spanTerms ((index, index + 1) :: ranges)) (.integer 0)
    «=:=/2» result expected) = .ok Term.true
  simp [discard_survivors, reference_survivors, duplicate_span, «=:=/2»]

theorem distinct_alias_groups_law (index size : Term)
    (required : «keeps_alias_groups_distinct:requires/2» index size = .ok Term.true) :
    «keeps_alias_groups_distinct:ensures/2» index size = .ok Term.true := by
  unfold «keeps_alias_groups_distinct:requires/2» at required
  obtain ⟨i, n, rfl, rfl, low, high⟩ := alias_witness required
  have negative : i - n < 0 := by omega
  have different : i - n ≠ i := by omega
  unfold «keeps_alias_groups_distinct:ensures/2» Elixir.BeamJQ.Path.«same_deletion_group?/2» «position/2»
  simp [«+/2_integers», «</2_integers», «is_integer/1», «=:=/2»,
    Term.equalExact_eq_decide, Term.true, Term.false, negative, low, different]
  omega

private def relative (size bound : Int) : Int := if bound < 0 then size + bound else bound

private def clamp (size bound : Int) : Int := min (max bound 0) size

private theorem max_integer (left right : Int) :
    «max/2» (.integer left) (.integer right) = .ok (.integer (max left right)) := by
  by_cases order : right ≤ left
  · simp [«max/2», Int.isGE_compare, order, Int.max_eq_left order]
  · simp [«max/2», Int.isGE_compare, order, Int.max_eq_right (Int.le_of_not_le order)]

private theorem min_integer (left right : Int) :
    «min/2» (.integer left) (.integer right) = .ok (.integer (min left right)) := by
  simp [«min/2», Int.isLE_compare, Int.min_def]
  split <;> rfl

private theorem clip_integer (size bound : Int) :
    «clip_bound/2» (.integer bound) (.integer size) = .ok (.integer (clamp size (relative size bound))) := by
  unfold «clip_bound/2» «position/2»
  by_cases negative : bound < 0 <;>
    simp [clamp, relative, negative, «</2_integers», «+/2_integers», max_integer, min_integer, Term.true, Term.false]

private theorem reference_bound (size bound : Int) :
    «relative_bound/2» (.integer bound) (.integer size) = .ok (.integer (relative size bound)) := by
  unfold «relative_bound/2»
  by_cases negative : bound < 0 <;>
    simp [relative, negative, «</2_integers», «+/2_integers», Term.true, Term.false, Int.add_comm]

private theorem clipped_slot {size position : Int} (first last : Int)
    (lower : 0 ≤ position) (upper : position < size) :
    (clamp size first ≤ position ∧ position < max (clamp size first) (clamp size last)) ↔
      first ≤ position ∧ position < last := by
  simp only [clamp]
  omega

private theorem clipped_survivors (items : List Term) (size first last position : Int)
    (lower : 0 ≤ position) (upper : position + items.length ≤ size) :
    survivors [(clamp size first, max (clamp size first) (clamp size last))] position items =
      survivors [(first, last)] position items := by
  induction items generalizing position with
  | nil => rfl
  | cons item rest ih =>
    have within : position < size := by simp at upper; omega
    have eqCovered :
        covered [(clamp size first, max (clamp size first) (clamp size last))] position =
          covered [(first, last)] position := by
      change (decide _ || false) = (decide _ || false)
      simp only [Bool.or_false]
      exact decide_eq_decide.mpr (clipped_slot first last lower within)
    have tailCovered := ih (position + 1) (by omega) (by simp at upper; omega)
    simp only [survivors, eqCovered, tailCovered]

theorem clips_integral_slice_law (items first last size : Term)
    (required : «clips_integral_slice:requires/4» items first last size = .ok Term.true) :
    «clips_integral_slice:ensures/4» items first last size = .ok Term.true := by
  unfold «clips_integral_slice:requires/4» at required
  obtain ⟨length, measured, accepted⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨checked, lastInt⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp accepted
  obtain ⟨equal, firstInt⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp checked
  obtain ⟨original, rfl, rfl⟩ := length_witness items length measured
  have same : size = .integer original.length := by
    simpa [«=:=/2», Term.equalExact_eq_decide, Term.true, Term.false] using equal
  subst size
  cases first <;> simp [«is_integer/1», Term.true] at firstInt
  cases last <;> simp [«is_integer/1», Term.true] at lastInt
  rename_i first last
  let n : Int := original.length
  let a := relative n first
  let b := relative n last
  unfold «clips_integral_slice:ensures/4» «discard_integral_slice/4» «slice_span/2»
  simp only [clip_integer, reference_bound, «floor/1», «ceil/1», max_integer, Lynx.Except.ok_bind]
  change (do
    let result ← «discard/2» (Term.list original) (spanTerms [(clamp n a, max (clamp n a) (clamp n b))])
    let expected ← «slice_survivors/3» (Term.list original) (spanTerms [(a, b)]) (.integer 0)
    «=:=/2» result expected) = .ok Term.true
  have clipped := clipped_survivors original n a b 0 (by omega) (by simp [n])
  simp [discard_survivors, reference_survivors, clipped, «=:=/2»]

end Elixir.BeamJQ.ObjectDeletionLawsTest
