defmodule BeamJQ.Verification.V08LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Operators, :merge_member, 3}}
  laws "recursive merge replaces a scalar member with the right value" do
    cutoff(&BeamJQ.Operators.merge_objects/3)

    law(verified_v08(right, depth),
      expects: BeamJQ.Operators.merge_member(false, right, depth) === right,
      proof: ~LEAN"""
      simp [«verified_v08:ensures/2», Elixir.BeamJQ.Operators.«merge_member/3», Erlang.erlang.«is_map/1», Lynx.Except.andAlso, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
