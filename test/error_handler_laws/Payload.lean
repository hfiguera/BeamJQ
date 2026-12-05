module

public import Routing
public import Elixir.BeamJQ.RuntimeError

@[expose] public section

namespace Elixir.BeamJQ.ErrorHandlerLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.ErrorHandler
open Elixir.BeamJQ.RuntimeError
open Erlang.erlang

def received (handler value continuation context pending : Term) : Term :=
  .tuple #[.atom "caught", handler, value, continuation, context, pending]

theorem route_caught (error pipeline jobs handler continuation context pending value : Term)
    (routed : «unwind/2» pipeline jobs = .ok (caught handler continuation context pending))
    (projected : «catch_value/1» error = .ok value) :
    «route/3» error pipeline jobs = .ok (received handler value continuation context pending) := by
  unfold «route/3»
  rw [routed, Lynx.Except.ok_bind]
  change («catch_value/1» error >>= _) = _
  rw [projected]
  rfl

theorem first_active_handler_receives_catch_value (above : List Term) (continuation : Term)
    (waiting : List Term) (pending id handler context error value : Term)
    (inactive : ∀ frame ∈ above, «active?/1» frame = .ok Term.false)
    (other : ∀ frame ∈ waiting, «matches?/2» frame (boundary id) = .ok Term.false)
    (projected : «catch_value/1» error = .ok value) :
    «route/3» error (above.foldr Term.cons (.cons (boundary id) continuation))
      (waiting.foldr Term.cons (.cons (handlerFrame id handler context) pending)) =
      .ok (received handler value continuation context pending) :=
  route_caught _ _ _ _ _ _ _ _
    (routes_first_active_handler above continuation waiting pending id handler context inactive other)
    projected

theorem route_uncaught (error pipeline jobs : Term)
    (routed : «unwind/2» pipeline jobs = .ok (.atom "uncaught")) :
    «route/3» error pipeline jobs = .ok (.atom "uncaught") := by
  unfold «route/3»
  rw [routed]
  rfl

theorem catch_retains_value_law (payload message exitStatus : Term) :
    «catch_retains_value:ensures/3» payload message exitStatus = .ok Term.true := by
  unfold «catch_retains_value:ensures/3»
  simp [«catch_value/1», Term.getMapKeys, «=:=/2»]

theorem catch_uses_diagnostic_law (message exitStatus : Term) :
    «catch_uses_diagnostic:ensures/2» message exitStatus = .ok Term.true := by
  unfold «catch_uses_diagnostic:ensures/2»
  simp [«catch_value/1», Term.getMapKeys, «=:=/2»]

private def payloadError (payload message : Term) : Term :=
  .map [(.atom "payload", .tuple #[.atom "value", payload]), (.atom "message", message),
    (.atom "exit_status", .atom "nil"), (.atom "__exception__", .atom "true"),
    (.atom "__struct__", .atom "Elixir.BeamJQ.RuntimeError")]

theorem installed_handler_receives_value_law (id handler pipeline pending context payload message : Term) :
    «installed_handler_receives_value:ensures/7» id handler pipeline pending context payload message =
      .ok Term.true := by
  have projected : «catch_value/1» (payloadError payload message) = .ok payload := by
    simp [«catch_value/1», payloadError, Term.getMapKeys]
  have routed := first_active_handler_receives_catch_value [] pipeline [] pending id handler context
    (payloadError payload message) payload (by simp) (by simp) projected
  simp only [List.foldr_nil] at routed
  unfold «installed_handler_receives_value:ensures/7» «install/5»
  change («route/3» (payloadError payload message) (.cons (boundary id) pipeline)
    (.cons (handlerFrame id handler context) pending) >>= _) = _
  rw [routed, Lynx.Except.ok_bind]
  simp [received, «=:=/2»]

end Elixir.BeamJQ.ErrorHandlerLawsTest
