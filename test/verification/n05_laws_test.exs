defmodule BeamJQ.Verification.N05LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{ArrayDeletion, Decimal, Number, Path}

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

  laws "slice spans and special endpoint normalization" do
    postlude("../slice_bound_laws")
    cutoff(&Decimal.arithmetic_value/1)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")

    law(integral_endpoints_define_a_bounded_span(first, last, size),
      requires: is_integer(first) and is_integer(last) and is_integer(size) and size >= 0,
      expects:
        case ArrayDeletion.slice_span(
               ArrayDeletion.clip_bound(first, size),
               ArrayDeletion.clip_bound(last, size)
             ) do
          {start, stop} -> start >= 0 and stop >= start and size >= stop
        end,
      proof: ~LEAN"exact integral_span_law first last size requires"
    )

    law(ieee_endpoints_use_the_actual_container_size_or_default(size, default),
      expects:
        {Path.slice_bound({:number, :nan}, size, default),
         Path.slice_bound({:number, :negative_infinity}, size, default),
         Path.slice_bound({:number, :positive_infinity}, size, default)} ===
          {{:ok, default}, {:ok, 0}, {:ok, size}},
      proof: ~LEAN"exact special_endpoint_law size default"
    )
  end
end
