module

public import Elixir.BeamJQ.TimeFormatLawsTest
public import Elixir.BeamJQ.TimeFormat

@[expose] public section

namespace Elixir.BeamJQ.TimeFormatLawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.TimeFormat

theorem week_number_law (first week offset : Term)
    (valid : «week_number_recovers_parsed_week:requires/3» first week offset = .ok Term.true) :
    «week_number_recovers_parsed_week:ensures/3» first week offset = .ok Term.true := by
  cases first <;> simp [«week_number_recovers_parsed_week:requires/3», «is_integer/1»,
    Term.true, Term.false] at valid
  case integer f =>
    cases week <;> simp at valid
    case integer w =>
      cases offset <;> simp at valid
      case integer d =>
        have nonnegative : 0 ≤ f + (w - 1) * 7 + d + 6 - d := by omega
        have recover : (f + (w - 1) * 7 + d + 6 - d) / 7 = w := by omega
        simp [«week_number_recovers_parsed_week:ensures/3», «week_number/2», «week_ordinal/3»,
          Int.tdiv_eq_ediv_of_nonneg nonnegative, recover, Term.true, «=:=/2»]

theorem two_digit_year_law (year : Term)
    (integer : «two_digit_years_use_the_century_cutoff:requires/1» year = .ok Term.true) :
    «two_digit_years_use_the_century_cutoff:ensures/1» year = .ok Term.true := by
  cases year <;> simp [«two_digit_years_use_the_century_cutoff:requires/1», «is_integer/1»,
    Term.true, Term.false] at integer
  case integer year =>
    have cutoff : year < 69 ↔ year ≤ 68 := by omega
    by_cases early : year ≤ 68 <;>
      simp [«two_digit_years_use_the_century_cutoff:ensures/1», «year/1», Term.getMapKeys,
        cutoff, early, Term.true, Term.false, Int.add_comm, «=:=/2»]

theorem half_day_law (hour : Term)
    (clock : «hours_in_the_twelve_hour_clock_map_to_the_correct_half_day:requires/1» hour = .ok Term.true) :
    «hours_in_the_twelve_hour_clock_map_to_the_correct_half_day:ensures/1» hour = .ok Term.true := by
  cases hour <;> simp [«hours_in_the_twelve_hour_clock_map_to_the_correct_half_day:requires/1»,
    «is_integer/1», Term.true, Term.false] at clock
  case integer hour =>
    obtain ⟨low, high⟩ := clock
    by_cases twelve : hour = 12
    · subst hour; rfl
    · have remainder : hour.tmod 12 = hour := by
        rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.emod_eq_of_lt] <;> omega
      simp [«hours_in_the_twelve_hour_clock_map_to_the_correct_half_day:ensures/1», «hour/1»,
        Term.getMapKeys, Term.true, Term.false, remainder, twelve, «==/2», «=:=/2»,
        Term.binary_compare_eq]

end Elixir.BeamJQ.TimeFormatLawsTest
