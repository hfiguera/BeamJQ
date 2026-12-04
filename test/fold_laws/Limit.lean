module

public import Fold
public import Elixir.BeamJQ.Evaluator.Limit

@[expose] public section

namespace Elixir.BeamJQ.FoldLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Limit
open Erlang.erlang

def limitFrame (count : Term) : Term := .tuple #[.atom "limit_remaining", count]

def atBoundary (id : Term) : Term → Bool
  | .tuple ⟨[key, _]⟩ => Term.equalExact (Term.fuel id key) id key
  | _ => false

private theorem boundary_checks_head (id frame pending : Term) :
    «boundary/2» (.cons frame pending) id =
      if atBoundary id frame then .ok (.cons frame pending) else «boundary/2» pending id := by
  conv => lhs; unfold «boundary/2»
  cases frame <;> try rfl
  rename_i entries
  rcases entries with ⟨items⟩
  rcases items with _ | ⟨key, rest⟩
  · rfl
  rcases rest with _ | ⟨payload, rest⟩
  · rfl
  rcases rest with _ | ⟨other, rest⟩
  · by_cases keyed : Term.compareExact (Term.fuel id key) id key = .eq <;>
      simp [atBoundary, «=:=/2», keyed, Term.true, Term.false]
  · rfl

theorem boundary_keeps_suffix (id count pending : Term) (earlier : List Term)
    (beforeBoundary : ∀ frame ∈ earlier, atBoundary id frame = false) :
    «boundary/2» (earlier.foldr Term.cons (.cons (job id [limitFrame count]) pending)) id =
      .ok (.cons (job id [limitFrame count]) pending) := by
  induction earlier with
  | nil =>
    rw [List.foldr_nil, boundary_checks_head]
    simp [job, atBoundary]
  | cons frame rest ih =>
    rw [List.foldr_cons, boundary_checks_head, beforeBoundary frame List.mem_cons_self]
    exact ih (fun entry member => beforeBoundary entry (List.mem_cons_of_mem _ member))

theorem exhausted_limit_preserves_caller (id count remaining pending order : Term) (earlier : List Term)
    (beforeBoundary : ∀ frame ∈ earlier, atBoundary id frame = false)
    (exhausted : order = .atom "lt" ∨ order = .atom "eq") :
    «update_pending/4» (earlier.foldr Term.cons (.cons (job id [limitFrame count]) pending)) id remaining order =
      .ok pending := by
  rcases exhausted with rfl | rfl <;>
    unfold «update_pending/4» <;>
    rw [boundary_keeps_suffix _ _ _ _ beforeBoundary, Lynx.Except.ok_bind] <;>
    simp [job, «=:=/2», Term.true]

theorem continuing_limit_preserves_queue (id count remaining pending : Term)
    (earlier : List (Term × List Term)) (other : independent id earlier) :
    «update_pending/4» (prependJobs earlier (.cons (job id [limitFrame count]) pending)) id remaining (.atom "gt") =
      .ok (prependJobs earlier (.cons (job id [limitFrame remaining]) pending)) :=
  replaces_pending_frame _ _ _ _ _ other

theorem limit_stops_at_boundary_law (id filter current pipeline context count later : Term) :
    «limit_stops_at_its_boundary:ensures/7» id filter current pipeline context count later = .ok Term.true := by
  let jobBefore : Term := .tuple #[filter, current, pipeline, context]
  have stop := exhausted_limit_preserves_caller id count (.integer 0) later (.atom "eq") [jobBefore]
    (by simp [jobBefore, atBoundary]) (Or.inr rfl)
  unfold «limit_stops_at_its_boundary:ensures/7»
  change («update_pending/4» (List.foldr Term.cons (.cons (job id [limitFrame count]) later) [jobBefore])
    id (.integer 0) (.atom "eq") >>= _) = _
  rw [stop, Lynx.Except.ok_bind]
  simp [«=:=/2»]

theorem limit_continues_law (id count remaining later : Term) :
    «limit_preserves_the_queue_while_counting:ensures/4» id count remaining later = .ok Term.true := by
  have continued := continuing_limit_preserves_queue id count remaining later [] (by simp [independent])
  unfold «limit_preserves_the_queue_while_counting:ensures/4»
  change («update_pending/4» (prependJobs [] (.cons (job id [limitFrame count]) later)) id remaining (.atom "gt")
    >>= _) = _
  rw [continued, Lynx.Except.ok_bind]
  simp [prependJobs, job, limitFrame, «=:=/2»]

end Elixir.BeamJQ.FoldLawsTest
