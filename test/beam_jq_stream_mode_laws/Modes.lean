module

public import Elixir.BeamJQ.OptionLawsTest
public import Elixir.BeamJQ.Options

@[expose] public section

namespace Elixir.BeamJQ.OptionLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Options Erlang.erlang

private theorem boolean_values (input : Term) (valid : «is_boolean/1» input = .ok Term.true) :
    input = Term.true ∨ input = Term.false := by
  cases input <;> simp [«is_boolean/1», Term.true, Term.false] at valid
  case atom name =>
    by_cases yes : name = "true" <;> by_cases no : name = "false" <;>
      simp_all [Term.true, Term.false]

theorem invalid_null_input_law (nullInput onError : Term)
    (invalid : «invalid_null_input_takes_priority:requires/2» nullInput onError = .ok Term.true) :
    «invalid_null_input_takes_priority:ensures/2» nullInput onError = .ok Term.true := by
  cases nullInput <;> simp [«invalid_null_input_takes_priority:requires/2», «is_boolean/1»,
    «not/1», Term.true, Term.false] at invalid
  all_goals
    first
    | rfl
    | rename_i name
      by_cases yes : name = "true" <;> by_cases no : name = "false" <;>
        simp_all [«invalid_null_input_takes_priority:ensures/2», «stream_mode/2»,
          «is_boolean/1», «not/1», Term.true, Term.false]

theorem accepted_modes_law (nullInput : Term)
    (valid : «accepted_modes_preserve_the_boolean_and_error_action:requires/1» nullInput = .ok Term.true) :
    «accepted_modes_preserve_the_boolean_and_error_action:ensures/1» nullInput = .ok Term.true := by
  rcases boolean_values nullInput valid with rfl | rfl <;> rfl

theorem invalid_error_mode_law (nullInput onError : Term)
    (invalid : «other_error_actions_are_rejected:requires/2» nullInput onError = .ok Term.true) :
    «other_error_actions_are_rejected:ensures/2» nullInput onError = .ok Term.true := by
  simp only [«other_error_actions_are_rejected:requires/2», Lynx.Except.andAlso_eq_true,
    Term.true] at invalid
  obtain ⟨⟨valid, notRaise⟩, notEmit⟩ := invalid
  rcases boolean_values nullInput valid with rfl | rfl <;>
    cases onError <;> try rfl
  all_goals
    rename_i name
    by_cases raiseMode : name = "raise" <;> by_cases emitMode : name = "emit" <;>
      simp_all [«other_error_actions_are_rejected:ensures/2», «stream_mode/2»,
        «=/=/2», «is_boolean/1», «not/1», Term.true, Term.false]

end Elixir.BeamJQ.OptionLawsTest
