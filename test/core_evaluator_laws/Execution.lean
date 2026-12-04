module

public import Semantics

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core

-- A scheduler operation produces events immediately only when a value
-- reaches the end of its pipeline.
def deliver (job : Job) (pending : List Job) (value : Term) : List Term × List Job :=
  match job.pipeline with
  | [] => ([value], pending)
  | first :: rest => ([], ⟨first, value, rest, job.context⟩ :: pending)

def resume (job : Job) (pending : List Job) : Operation → List Term × List Job
  | .advance => ([], pending)
  | .emit value | .emitChanged value => deliver job pending value
  | .evaluate next following => ([], next :: following)

def turn (job : Job) (pending : List Job) : List Term × List Job :=
  resume job pending (job.operation pending)

private theorem resumed_outputs (job : Job) (pending : List Job) (operation : Operation) :
    (resume job pending operation).1 ++ queueResults (resume job pending operation).2 =
      operation.results job pending := by
  cases operation with
  | advance | evaluate => simp [resume, Operation.results, queueResults]
  | emit value | emitChanged value =>
    cases pipeline : job.pipeline <;>
      simp [resume, deliver, pipeline, Operation.results, queueResults, Job.results, through]

theorem turn_preserves_outputs (job : Job) (pending : List Job) :
    (turn job pending).1 ++ queueResults (turn job pending).2 = queueResults (job :: pending) := by
  rw [turn, resumed_outputs, core_step_preserves_outputs]
  rfl

-- Count pending evaluation work. A pipe multiplies the work of its left
-- operand by the work of its continuation. Comma also budgets a step for
-- splitting off each remaining branch.
mutual
  def work : Filter → Nat
    | .identity | .literal _ => 2
    | .empty => 1
    | .pipe left right => work left * work right + 1
    | .comma children => branchWork children + 1

  def branchWork : List Filter → Nat
    | [] => 0
    | first :: rest => work first + 1 + branchWork rest
end

private theorem work_positive (filter : Filter) : 0 < work filter := by
  cases filter <;> simp [work]

def continuationWork : List Filter → Nat
  | [] => 1
  | first :: rest => work first * continuationWork rest

private theorem continuation_positive (pipeline : List Filter) : 0 < continuationWork pipeline := by
  induction pipeline with
  | nil => decide
  | cons first rest ih => exact Nat.mul_pos (work_positive first) ih

def Job.cost (job : Job) : Nat := work job.filter * continuationWork job.pipeline

def queueWork : List Job → Nat
  | [] => 0
  | first :: rest => first.cost + queueWork rest

private theorem work_decreases (job : Job) (pending : List Job) :
    queueWork (turn job pending).2 < queueWork (job :: pending) := by
  rcases job with ⟨filter, input, pipeline, context⟩
  have positive := continuation_positive pipeline
  cases filter with
  | identity | literal =>
    cases pipeline <;>
      simp [turn, Job.operation, resume, deliver, queueWork, Job.cost, work, continuationWork] at positive ⊢ <;>
      omega
  | empty => simp [turn, Job.operation, resume, queueWork, Job.cost, work, positive]
  | pipe left right =>
    simp [turn, Job.operation, resume, queueWork, Job.cost, work, continuationWork,
      Nat.add_mul, Nat.mul_assoc, positive]
  | comma children =>
    cases children with
    | nil => simp [turn, Job.operation, resume, queueWork, Job.cost, work, branchWork, positive]
    | cons first rest =>
      cases rest <;>
        simp [turn, Job.operation, resume, queueWork, Job.cost, work, branchWork,
          Nat.add_mul] <;> omega

def run : List Job → List Term
  | [] => []
  | job :: pending => (turn job pending).1 ++ run (turn job pending).2
termination_by jobs => queueWork jobs
decreasing_by exact work_decreases _ _

/-- Complete scheduler runs produce exactly the independent ordered
denotation. The decreasing work measure covers arbitrary finite jobs. -/
theorem run_produces_outputs (jobs : List Job) : run jobs = queueResults jobs := by
  cases jobs with
  | nil => rw [run]; rfl
  | cons first pending =>
    rw [run, run_produces_outputs (turn first pending).2]
    exact turn_preserves_outputs first pending
termination_by queueWork jobs
decreasing_by exact work_decreases _ _

end Elixir.BeamJQ.CoreEvaluatorLawsTest
