module

public import Elixir.BeamJQ.TimeFieldLawsTest
public import Elixir.BeamJQ.Time

@[expose] public section

namespace Elixir.BeamJQ.TimeFieldLawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.Time

private theorem min_int (a b : Int) :
    «min/2» (.integer a) (.integer b) = .ok (.integer (min a b)) := by
  simp [«min/2», Int.isLE_compare, Int.min_def]
  split <;> rfl

private theorem max_int (a b : Int) :
    «max/2» (.integer a) (.integer b) = .ok (.integer (max a b)) := by
  by_cases order : b ≤ a
  · simp [«max/2», Int.isGE_compare, order, Int.max_eq_left order]
  · simp [«max/2», Int.isGE_compare, order, Int.max_eq_right (Int.le_of_not_le order)]

private theorem clamp_piecewise (value : Int) :
    «clamp/1» (.integer value) = .ok (.integer (max (min value 2147483647) (-2147483648))) := by
  by_cases low : value < -2147483648 <;> by_cases high : 2147483647 < value <;>
    simp [«clamp/1», low, high, Term.true, Term.false] <;> omega

theorem field_clamp_law (value : Term)
    (numeric : «calendar_fields_truncate_then_saturate:requires/1» value = .ok Term.true) :
    «calendar_fields_truncate_then_saturate:ensures/1» value = .ok Term.true := by
  cases value <;> simp [«calendar_fields_truncate_then_saturate:requires/1», «is_integer/1»,
    «is_float/1», Term.true, Term.false] at numeric
  all_goals
    simp [«calendar_fields_truncate_then_saturate:ensures/1», «integer_field/1», «trunc/1»,
      min_int, max_int, clamp_piecewise, «=:=/2»]

end Elixir.BeamJQ.TimeFieldLawsTest
