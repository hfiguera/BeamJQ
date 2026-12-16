defmodule BeamJQ.Verification.S07LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "text conversion preserves binary identity" do
    cutoff(&BeamJQ.JSON.encode/1)

    law(binary_text_is_unchanged(text),
      requires: is_binary(text),
      ensures: BeamJQ.Format.as_text(text) === text,
      proof: ~LEAN"""
      cases text <;> simp [«binary_text_is_unchanged:requires/1», Erlang.erlang.«is_binary/1», Lynx.Term.true, Lynx.Term.false] at requires
      rename_i bytes bits valid
      by_cases aligned : bits = 0
      case neg => simp [aligned] at requires
      subst bits
      simp [«binary_text_is_unchanged:ensures/1», Elixir.BeamJQ.Format.«as_text/1», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
