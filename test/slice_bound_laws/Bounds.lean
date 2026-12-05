module

public import Elixir.BeamJQ.Verification.N05LawsTest
public import Elixir.BeamJQ.ArrayDeletion
public import Elixir.BeamJQ.Path
public import Elixir.BeamJQ.Number

@[expose] public section

namespace Elixir.BeamJQ.Verification.N05LawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.ArrayDeletion
open Elixir.BeamJQ.Path

private def relative (size bound : Int) : Int := if bound < 0 then size + bound else bound

private def clip (size bound : Int) : Int := min (max (relative size bound) 0) size

theorem max_int (left right : Int) :
    «max/2» (.integer left) (.integer right) = .ok (.integer (max left right)) := by
  by_cases order : right ≤ left
  · simp [«max/2», Int.isGE_compare, order, Int.max_eq_left order]
  · simp [«max/2», Int.isGE_compare, order, Int.max_eq_right (Int.le_of_not_le order)]

private theorem min_int (left right : Int) :
    «min/2» (.integer left) (.integer right) = .ok (.integer (min left right)) := by
  simp [«min/2», Int.isLE_compare, Int.min_def]
  split <;> rfl

private theorem clips (bound size : Int) :
    «clip_bound/2» (.integer bound) (.integer size) = .ok (.integer (clip size bound)) := by
  unfold «clip_bound/2» «position/2»
  by_cases negative : bound < 0 <;>
    simp [clip, relative, negative, «</2_integers», «+/2_integers», max_int, min_int,
      Term.true, Term.false]

theorem integral_span_law (first last size : Term)
    (required : «integral_endpoints_define_a_bounded_span:requires/3» first last size = .ok Term.true) :
    «integral_endpoints_define_a_bounded_span:ensures/3» first last size = .ok Term.true := by
  change Lynx.Except.andAlso
    (Lynx.Except.andAlso (Lynx.Except.andAlso («is_integer/1» first) («is_integer/1» last))
      («is_integer/1» size)) («>=/2» size (.integer 0)) = .ok (.atom "true") at required
  simp only [Lynx.Except.andAlso_eq_true] at required
  obtain ⟨⟨⟨firstInt, lastInt⟩, sizeInt⟩, nonnegative⟩ := required
  cases first <;> simp [«is_integer/1», Term.true] at firstInt
  cases last <;> simp [«is_integer/1», Term.true] at lastInt
  cases size <;> simp [«is_integer/1», Term.true] at sizeInt
  rename_i first last size
  have sizeBound : 0 ≤ size := by simpa [«>=/2_integers», Term.true, Term.false] using nonnegative
  have lower : 0 ≤ clip size first := Int.le_min.mpr ⟨Int.le_max_right _ _, sizeBound⟩
  have ordered : clip size first ≤ max (clip size first) (clip size last) := Int.le_max_left _ _
  have upper : max (clip size first) (clip size last) ≤ size :=
    Int.max_le.mpr ⟨Int.min_le_right _ _, Int.min_le_right _ _⟩
  simp [«integral_endpoints_define_a_bounded_span:ensures/3», «slice_span/2», clips, max_int,
    «floor/1», «ceil/1», «>=/2_integers», lower, ordered, upper, Lynx.Except.andAlso, Term.true]

theorem special_endpoint_law (size default : Term) :
    «ieee_endpoints_use_the_actual_container_size_or_default:ensures/2» size default = .ok Term.true := by
  simp [«ieee_endpoints_use_the_actual_container_size_or_default:ensures/2», Elixir.BeamJQ.Path.«slice_bound/3»,
    Elixir.BeamJQ.Number.«double/1».eq_def, «=:=/2», «is_number/1», «is_tuple/1»,
    «element/2», «tuple_size/1», «==/2», Lynx.Except.orElse, Lynx.Except.andAlso, Term.true, Term.false]

def sliceKey (first last : Term) : Term :=
  match «slice_key/2» first last with
  | .ok key => key
  | .error _ => .nil

theorem slice_key_resolves (first last : Term) :
    «slice_key/2» first last = .ok (sliceKey first last) := by rfl

def rangeResult (first last : Int) : Term := .tuple #[.atom "ok", .integer first, .integer last]
def boundResult (value : Term) : Term := .tuple #[.atom "ok", value]
def wrapped (value : Term) : Term := .tuple #[.atom "number", value]

theorem resolves_range (size first last lower upper : Term) (start stop : Int)
    (resolveFirst : «slice_bound/3» first size (.integer 0) = .ok (boundResult lower))
    (resolveLast : «slice_bound/3» last size size = .ok (boundResult upper))
    (span : «slice_span/2» lower upper = .ok (.tuple #[.integer start, .integer stop])) :
    «slice_range/2» size (sliceKey first last) = .ok (rangeResult start stop) := by
  let endKey := Term.bitstring ⟨#[101, 110, 100]⟩ 0 (by decide)
  let startKey := Term.bitstring ⟨#[115, 116, 97, 114, 116]⟩ 0 (by decide)
  have ready : ∃ fields, Elixir.BeamJQ.Object.«fields/1» (sliceKey first last) = .ok fields ∧
      Term.getMapKeys [endKey, startKey] fields = [last, first] := ⟨_, rfl, rfl⟩
  obtain ⟨fields, read, bounds⟩ := ready
  simp only [«slice_range/2», read, Lynx.Except.ok_bind, endKey, startKey, bounds,
    resolveFirst, resolveLast, span, boundResult, rangeResult]
  rfl

theorem nonnegative_integer (size : Term)
    (integer : «is_integer/1» size = .ok Term.true)
    (nonnegative : «>=/2» size (.integer 0) = .ok Term.true) :
    ∃ s : Int, size = .integer s ∧ 0 ≤ s := by
  cases size <;> simp [«is_integer/1», Term.true] at integer
  rename_i s
  exact ⟨s, rfl, by simpa [«>=/2_integers», Term.true, Term.false] using nonnegative⟩

private theorem special_bound (size default : Term) :
    «slice_bound/3» (wrapped (.atom "nan")) size default = .ok (boundResult default) ∧
    «slice_bound/3» (wrapped (.atom "negative_infinity")) size default = .ok (boundResult (.integer 0)) ∧
    «slice_bound/3» (wrapped (.atom "positive_infinity")) size default = .ok (boundResult size) := by
  simp [wrapped, boundResult, «slice_bound/3», Elixir.BeamJQ.Number.«double/1».eq_def,
    «is_number/1», «is_tuple/1», «element/2», «tuple_size/1», «==/2»,
    Lynx.Except.orElse, Lynx.Except.andAlso, Term.true, Term.false]

theorem special_span_law (size : Term)
    (required : «default_and_special_endpoints_form_a_complete_or_empty_span:requires/1» size =
      .ok Term.true) :
    «default_and_special_endpoints_form_a_complete_or_empty_span:ensures/1» size = .ok Term.true := by
  unfold «default_and_special_endpoints_form_a_complete_or_empty_span:requires/1» at required
  obtain ⟨integer, valid⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp required
  obtain ⟨s, rfl, positive⟩ := nonnegative_integer size integer valid
  have complete : «slice_span/2» (.integer 0) (.integer s) = .ok (.tuple #[.integer 0, .integer s]) := by
    simp [«slice_span/2», «floor/1», «ceil/1», max_int, Int.max_eq_right positive]
  have reversed : «slice_span/2» (.integer s) (.integer 0) = .ok (.tuple #[.integer s, .integer s]) := by
    simp [«slice_span/2», «floor/1», «ceil/1», max_int, Int.max_eq_left positive]
  have nilBound (default : Term) :
      «slice_bound/3» (.atom "nil") (.integer s) default = .ok (boundResult default) := rfl
  have omitted := resolves_range _ _ _ _ _ _ _ (nilBound (.integer 0))
    (special_bound (.integer s) (.integer s)).1 complete
  have fromStart := resolves_range _ _ _ _ _ _ _
    (special_bound (.integer s) (.integer 0)).2.1 (nilBound (.integer s)) complete
  have atEnd := resolves_range _ _ _ _ _ _ _
    (special_bound (.integer s) (.integer 0)).2.2 (special_bound (.integer s) (.integer s)).2.1 reversed
  change (do
    let a ← «slice_key/2» (.atom "nil") (wrapped (.atom "nan"))
    let x ← «slice_range/2» (.integer s) a
    let b ← «slice_key/2» (wrapped (.atom "negative_infinity")) (.atom "nil")
    let y ← «slice_range/2» (.integer s) b
    let c ← «slice_key/2» (wrapped (.atom "positive_infinity")) (wrapped (.atom "negative_infinity"))
    let z ← «slice_range/2» (.integer s) c
    «=:=/2» (.tuple #[x, y, z]) _) = _
  simp only [slice_key_resolves, omitted, fromStart, atEnd, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.Verification.N05LawsTest
