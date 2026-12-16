defmodule BeamJQ.InputCursorLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Input

  laws "direct input cursors" do
    cutoff(&Input.next_enumerable/1)
    termination_suffix(&Input.next/1, ~LEAN"partial_fixpoint")

    law(list_step_preserves_tail(head, tail),
      ensures: Input.next([head | tail]) === {:ok, head, tail},
      proof: ~LEAN"""
      unfold «list_step_preserves_tail:ensures/2»
      rw [Elixir.BeamJQ.Evaluator.Input.«next/1»]
      simp [Erlang.erlang.«=:=/2»]
      """
    )

    law(exhausted_cursors_stop(first, last, step),
      requires:
        is_integer(first) and is_integer(last) and is_integer(step) and
          ((step > 0 and first > last) or (step < 0 and first < last)),
      ensures:
        {Input.next([]), Input.next(:done), Input.next({:range, first, last, step})} ===
          {:done, :done, :done},
      proof: ~LEAN"""
      cases first <;> simp [«exhausted_cursors_stop:requires/3», Erlang.erlang.«is_integer/1», Lynx.Term.true, Lynx.Term.false] at requires
      case integer first =>
        cases last <;> simp [Lynx.Term.true, Lynx.Term.false] at requires
        case integer last =>
          cases step <;> simp [Lynx.Term.true, Lynx.Term.false] at requires
          case integer step =>
            rcases requires with ⟨positive, past⟩ | ⟨_, negative, past⟩ <;>
              simp [«exhausted_cursors_stop:ensures/3», Elixir.BeamJQ.Evaluator.Input.«next/1», Erlang.erlang.«=:=/2»,
                Erlang.erlang.«or/2», Lynx.Term.true, Lynx.Term.false] <;> (repeat' split) <;> first | omega | rfl
      """
    )

    law(range_step_keeps_bound_and_stride(first, last, step),
      requires:
        is_integer(first) and is_integer(last) and is_integer(step) and
          ((step > 0 and first <= last) or (step < 0 and first >= last)),
      ensures:
        Input.next({:range, first, last, step}) ===
          {:ok, first, {:range, first + step, last, step}},
      proof: ~LEAN"""
      cases first <;> simp [«range_step_keeps_bound_and_stride:requires/3», Erlang.erlang.«is_integer/1»,
        Lynx.Term.true, Lynx.Term.false] at requires
      case integer first =>
        cases last <;> simp [Lynx.Term.true, Lynx.Term.false] at requires
        case integer last =>
          cases step <;> simp [Lynx.Term.true, Lynx.Term.false] at requires
          case integer step =>
            rcases requires with ⟨positive, within⟩ | ⟨_, negative, within⟩
            · simp [«range_step_keeps_bound_and_stride:ensures/3», Elixir.BeamJQ.Evaluator.Input.«next/1»,
                Erlang.erlang.«=:=/2», Erlang.erlang.«or/2», positive, within, show ¬ step < 0 by omega,
                Lynx.Term.true, Lynx.Term.false]
            · simp [«range_step_keeps_bound_and_stride:ensures/3», Elixir.BeamJQ.Evaluator.Input.«next/1»,
                Erlang.erlang.«=:=/2», Erlang.erlang.«or/2», negative, within, show ¬ 0 < step by omega,
                Lynx.Term.true, Lynx.Term.false]
      """
    )
  end
end
