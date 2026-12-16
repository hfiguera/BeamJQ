defmodule BeamJQ.Verification.E09LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "halt status normalization" do
    law(status_truncates_and_saturates(code),
      ensures:
        BeamJQ.Evaluator.halt_status(code) ===
          if(is_float(code) and code >= -2_147_483_648 and code < 2_147_483_648,
            do: trunc(code),
            else: -2_147_483_648
          ),
      proof: ~LEAN"""
      cases code <;> simp [«status_truncates_and_saturates:ensures/1», Elixir.BeamJQ.Evaluator.«halt_status/1», Erlang.erlang.«is_float/1»,
        Lynx.Term.true, Lynx.Term.false, Erlang.erlang.«=:=/2»]
      rename_i f
      simp [Erlang.erlang.«>=/2», Erlang.erlang.«</2», Erlang.erlang.«trunc/1»]
      (repeat' split) <;> simp_all
      """
    )
  end
end
