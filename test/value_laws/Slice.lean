module

public import Utf8Slice
public import Elixir.BeamJQ.ValueLawsTest

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Erlang.erlang

theorem utf8_slice_example (index : Term)
    (valid : index = .integer 0 ∨ index = .integer 1 ∨ index = .integer 2 ∨ index = .integer 3 ∨ index = .integer 4) :
    «slices_complete_utf8_scalars:ensures/1» index = .ok Term.true := by
  rcases valid with rfl | rfl | rfl | rfl | rfl <;> cbv

end Elixir.BeamJQ.ValueLawsTest
