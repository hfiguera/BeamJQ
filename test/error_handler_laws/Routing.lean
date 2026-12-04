module

public import Elixir.BeamJQ.ErrorHandlerLawsTest
public import Elixir.BeamJQ.Evaluator.ErrorHandler

@[expose] public section

namespace Elixir.BeamJQ.ErrorHandlerLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.ErrorHandler

def boundary (id : Term) : Term := .tuple #[.atom "handler_boundary", id]

def handlerFrame (id handler context : Term) : Term := .tuple #[boundary id, handler, context]

def caught (handler continuation context pending : Term) : Term :=
  .tuple #[.atom "caught", handler, continuation, context, pending]

private theorem skip_inactive (frames : List Term) (tail : Term)
    (inactive : ∀ frame ∈ frames, «active?/1» frame = .ok Term.false) :
    «active_boundary/1» (frames.foldr Term.cons tail) =
      «active_boundary/1» tail := by
  induction frames with
  | nil => rfl
  | cons frame remaining ih =>
    change «active_boundary/1» (.cons frame (remaining.foldr Term.cons tail)) = _
    conv => lhs; unfold «active_boundary/1»
    simp [inactive frame List.mem_cons_self, Term.false]
    exact ih (fun frame member => inactive frame (List.mem_cons_of_mem _ member))

private theorem skip_other_pending (frames : List Term) (tail target : Term)
    (other : ∀ frame ∈ frames, «matches?/2» frame target = .ok Term.false) :
    «pending_boundary/2» (frames.foldr Term.cons tail) target = «pending_boundary/2» tail target := by
  induction frames with
  | nil => rfl
  | cons frame remaining ih =>
    change «pending_boundary/2» (.cons frame (remaining.foldr Term.cons tail)) target = _
    conv => lhs; unfold «pending_boundary/2»
    simp [other frame List.mem_cons_self, Term.false]
    exact ih (fun frame member => other frame (List.mem_cons_of_mem _ member))

theorem routes_first_active_handler (above : List Term) (continuation : Term)
    (waiting : List Term) (pending id handler context : Term)
    (inactive : ∀ frame ∈ above, «active?/1» frame = .ok Term.false)
    (other : ∀ frame ∈ waiting, «matches?/2» frame (boundary id) = .ok Term.false) :
    «unwind/2» (above.foldr Term.cons (.cons (boundary id) continuation))
      (waiting.foldr Term.cons (.cons (handlerFrame id handler context) pending)) =
      .ok (caught handler continuation context pending) := by
  unfold «unwind/2»
  have active : «active_boundary/1» (.cons (boundary id) continuation) =
      .ok (.cons (boundary id) continuation) := by
    simp [«active_boundary/1», «active?/1», boundary]
  rw [skip_inactive above _ inactive, active, Lynx.Except.ok_bind]
  change («pending_boundary/2» (waiting.foldr Term.cons (.cons (handlerFrame id handler context) pending))
    (boundary id) >>= _) = _
  rw [skip_other_pending waiting _ _ other]
  have found : «pending_boundary/2» (.cons (handlerFrame id handler context) pending) (boundary id) =
      .ok (.cons (handlerFrame id handler context) pending) := by
    simp [«pending_boundary/2», «matches?/2», handlerFrame, Erlang.erlang.«=:=/2», Term.true]
  rw [found, Lynx.Except.ok_bind]
  simp [handlerFrame, Erlang.erlang.«=:=/2», caught, Term.true]

theorem uncaught_without_active_handler (pipeline : List Term) (pending : Term)
    (inactive : ∀ frame ∈ pipeline, «active?/1» frame = .ok Term.false) :
    «unwind/2» (pipeline.foldr Term.cons .nil) pending = .ok (.atom "uncaught") := by
  unfold «unwind/2»
  rw [skip_inactive pipeline .nil inactive]
  simp [«active_boundary/1»]

theorem installed_handler_law (id handler pipeline pending context : Term) :
    «installed_handler_restores_context:ensures/5» id handler pipeline pending context = .ok Term.true := by
  have routed := routes_first_active_handler [] pipeline [] pending id handler context (by simp) (by simp)
  simp only [List.foldr_nil] at routed
  unfold «installed_handler_restores_context:ensures/5» «install/5»
  change («unwind/2» (.cons (boundary id) pipeline) (.cons (handlerFrame id handler context) pending) >>= _) = _
  rw [routed, Lynx.Except.ok_bind]
  simp [caught, Erlang.erlang.«=:=/2»]

theorem catches_inner_handler_law (id handler context outerId outerHandler remaining : Term) :
    «catches_inner_handler:ensures/6» id handler context outerId outerHandler remaining = .ok Term.true := by
  unfold «catches_inner_handler:ensures/6»
  have routed := routes_first_active_handler [.atom "ordinary"] (Term.list [boundary outerId])
    [.atom "unfinished"] (.cons (handlerFrame outerId outerHandler context) remaining)
    id handler context (by simp [«active?/1»]) (by simp [«matches?/2»])
  change («unwind/2» ([.atom "ordinary"].foldr Term.cons (.cons (boundary id) (Term.list [boundary outerId])))
    ([.atom "unfinished"].foldr Term.cons (.cons (handlerFrame id handler context)
      (.cons (handlerFrame outerId outerHandler context) remaining))) >>= _) = _
  rw [routed, Lynx.Except.ok_bind]
  simp [caught, boundary, handlerFrame, Erlang.erlang.«=:=/2», Term.true]

theorem ignores_suspended_handler_law (id handler context pending : Term) :
    «ignores_suspended_handler:ensures/4» id handler context pending = .ok Term.true := by
  unfold «ignores_suspended_handler:ensures/4»
  change («unwind/2» ([.atom "ordinary"].foldr Term.cons .nil)
    (.cons (handlerFrame id handler context) pending) >>= _) = _
  rw [uncaught_without_active_handler _ _ (by simp [«active?/1»]), Lynx.Except.ok_bind]
  simp [Erlang.erlang.«=:=/2», Term.true]

end Elixir.BeamJQ.ErrorHandlerLawsTest
