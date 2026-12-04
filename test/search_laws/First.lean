module

public import Last

@[expose] public section

namespace Elixir.BeamJQ.SearchLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.Search

-- The generator callback supplies one observation, including the state at
-- that observation. The selection never asks that state for another event.
theorem first_observes_once (dispatch : Dispatcher) (advance state : Term) :
    «first/2» dispatch advance state = dispatch.pure advance #[state] := rfl

theorem first_event_law (depth : Nat) (event rest : Term) :
    Lynx.apply «first_keeps_the_observed_event_and_unread_state:ensures/2» Erlang.program.fun_table depth event rest =
      .ok Term.true := by
  unfold Lynx.apply «first_keeps_the_observed_event_and_unread_state:ensures/2»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, first_observes_once]
  rw [Erlang.program.«Elixir.BeamJQ.SearchLawsTest:next_event/1».pure]
  simp [«next_event/1», Erlang.erlang.«=:=/2»]

theorem first_empty_law (depth : Nat) (state : Term) :
    Lynx.apply «first_emits_nothing_for_an_empty_generator:ensures/1» Erlang.program.fun_table depth state =
      .ok Term.true := by
  unfold Lynx.apply «first_emits_nothing_for_an_empty_generator:ensures/1»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, first_observes_once]
  rw [Erlang.program.«Elixir.BeamJQ.SearchLawsTest:halt/1».pure]
  simp [«halt/1», Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.SearchLawsTest
