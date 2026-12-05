module

public import Elixir.BeamJQ.RegexEngineLawsTest
public import Elixir.BeamJQ.RegexEngine

@[expose] public section

namespace Elixir.BeamJQ.RegexEngineLawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.RegexEngine

theorem single_offset_law (subject start length : Term)
    (binary : «single_matches_advance_past_the_subject:requires/3» subject start length = .ok Term.true) :
    «single_matches_advance_past_the_subject:ensures/3» subject start length = .ok Term.true := by
  cases subject <;> simp [«single_matches_advance_past_the_subject:requires/3», «is_binary/1»,
    Term.true, Term.false] at binary
  simp [«single_matches_advance_past_the_subject:ensures/3», «next_offset/4», «byte_size/1», «=:=/2»]

theorem global_offset_law (subject start length : Term)
    (numeric : «global_matches_advance_at_least_one_byte:requires/3» subject start length = .ok Term.true) :
    «global_matches_advance_at_least_one_byte:ensures/3» subject start length = .ok Term.true := by
  cases start <;> simp [«global_matches_advance_at_least_one_byte:requires/3», «is_integer/1»,
    Term.true, Term.false] at numeric
  case integer start =>
    cases length <;> simp [Term.true, Term.false] at numeric
    case integer length =>
      by_cases empty : length = 0
      · subst length; simp [«global_matches_advance_at_least_one_byte:ensures/3», «next_offset/4»,
          «max/2», Int.isGE_compare, «=:=/2»]
      · have positive : 1 ≤ length := by omega
        simp [«global_matches_advance_at_least_one_byte:ensures/3», «next_offset/4»,
          «max/2», Int.isGE_compare, positive, empty, «=:=/2»]

end Elixir.BeamJQ.RegexEngineLawsTest
