module

public import Elixir.BeamJQ.JSONEncoderLawsTest
public import Elixir.BeamJQ.JSON

@[expose] public section

namespace Elixir.BeamJQ.JSONEncoderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.JSON Erlang.erlang

theorem encoder_depth_guard_law (value depth : Term)
    (exceeds : «depth_guard_handles_every_value_beyond_the_limit:requires/2» value depth = .ok Term.true) :
    «depth_guard_handles_every_value_beyond_the_limit:ensures/2» value depth = .ok Term.true := by
  cases depth <;> simp [«depth_guard_handles_every_value_beyond_the_limit:requires/2»,
    «is_integer/1», Term.true, Term.false] at exceeds
  case integer depth =>
    unfold «depth_guard_handles_every_value_beyond_the_limit:ensures/2»
    rw [«encode/2».eq_def]
    simp [exceeds, Term.true, «=:=/2»]

end Elixir.BeamJQ.JSONEncoderLawsTest
