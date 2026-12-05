defmodule BeamJQ.Verification.N05LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Path, :slice_bound, 3}}
  laws "default and invalid slice bounds" do
    cutoff(&BeamJQ.Number.double/1)

    law(omitted_and_invalid_slice_bounds(size, default),
      expects:
        {BeamJQ.Path.slice_bound(nil, size, default),
         BeamJQ.Path.slice_bound(false, size, default),
         BeamJQ.Path.slice_bound("bad", size, default)} === {{:ok, default}, :invalid, :invalid},
      proof: ~LEAN"""
      simp [«omitted_and_invalid_slice_bounds:ensures/2», Elixir.BeamJQ.Path.«slice_bound/3», Erlang.erlang.«=:=/2», Lynx.Except.andAlso, Lynx.Except.orElse, Erlang.erlang.«is_number/1», Erlang.erlang.«is_tuple/1»]
      """
    )
  end
end
