module

public import Elixir.BeamJQ.Verification.N05LawsTest
public import Elixir.BeamJQ.ArrayDeletion
public import Elixir.BeamJQ.Path
public import Elixir.BeamJQ.Number

@[expose] public section

namespace Elixir.BeamJQ.Verification.N05LawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.ArrayDeletion

private def relative (size bound : Int) : Int := if bound < 0 then size + bound else bound

private def clip (size bound : Int) : Int := min (max (relative size bound) 0) size

private theorem max_int (left right : Int) :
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

end Elixir.BeamJQ.Verification.N05LawsTest
