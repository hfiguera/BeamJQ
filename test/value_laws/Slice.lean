module

public import Utf8Slice
public import Elixir.BeamJQ.ValueLawsTest

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Erlang.erlang

theorem utf8_slice_example : «slices_complete_utf8_scalars:ensures/0» = .ok Term.true := by
  cbv

end Elixir.BeamJQ.ValueLawsTest
