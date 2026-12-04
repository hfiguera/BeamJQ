module

public import Streaming

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)

structure Configuration where
  jobs : List StreamJob
  source : List Term

def continueWith (job : StreamJob) (pending : List StreamJob) (value : Term) (source : List Term) :
    List Term × Configuration :=
  match job.pipeline with
  | [] => ([value], ⟨pending, source⟩)
  | first :: rest => ([], ⟨⟨first, value, rest, job.context⟩ :: pending, source⟩)

def executeStep (job : StreamJob) (pending : List StreamJob) (source : List Term) :
    List Term × Configuration :=
  match job.next pending with
  | .advance => ([], ⟨pending, source⟩)
  | .emit value | .emitChanged value => continueWith job pending value source
  | .evaluate next following => ([], ⟨next :: following, source⟩)
  | .subexpression next => ([], ⟨next :: pending, source⟩)
  | .readInputs allowance =>
    match source, allowance with
    | [], _ => ([], ⟨pending, []⟩)
    | _ :: rest, 0 => ([], ⟨pending, rest⟩)
    | value :: rest, next + 1 =>
      continueWith job ({job with filter := .inputs next} :: pending) value rest

def Configuration.observe (config : Configuration) : List Term × List Term :=
  (queueTrace config.jobs).consume config.source

def withOutput (values : List Term) (observation : List Term × List Term) : List Term × List Term :=
  (values ++ observation.1, observation.2)

private theorem continued_outputs (job : StreamJob) (pending : List StreamJob) (value : Term)
    (source : List Term) :
    let step := continueWith job pending value source
    withOutput step.1 step.2.observe = ((pipelineTrace job.pipeline value).append (queueTrace pending)).consume source := by
  cases pipeline : job.pipeline <;>
    simp [continueWith, pipeline, Configuration.observe, withOutput, queueTrace, Trace.consume,
      pipelineTrace, StreamJob.trace, Trace.append]

theorem executes_observation (job : StreamJob) (pending : List StreamJob) (source : List Term) :
    let step := executeStep job pending source
    withOutput step.1 step.2.observe = (queueTrace (job :: pending)).consume source := by
  rw [← streaming_step_preserves_trace]
  unfold executeStep
  cases job.next pending with
  | advance | evaluate | subexpression => rfl
  | emit value | emitChanged value => exact continued_outputs job pending value source
  | readInputs allowance =>
    cases source with
    | nil => cases allowance <;> rfl
    | cons value rest =>
      cases allowance with
      | zero => rfl
      | succ allowance =>
        exact continued_outputs job ({job with filter := .inputs allowance} :: pending) value rest

-- Successful requests consume one input. Between requests, the finite
-- scheduler uses the same work bound as the pure core.
mutual
  def streamWork : StreamFilter → Nat
    | .identity | .literal _ | .boolean _ => 2
    | .empty | .inputs _ => 1
    | .pipe left right => streamWork left * streamWork right + 1
    | .comma children => streamBranchWork children + 1
    | .conditional condition yes no => streamWork condition * (max (streamWork yes) (streamWork no) + 1) + 1
    | .branch yes no _ => max (streamWork yes) (streamWork no) + 1

  def streamBranchWork : List StreamFilter → Nat
    | [] => 0
    | first :: rest => streamWork first + 1 + streamBranchWork rest
end

private theorem streamWork_positive (filter : StreamFilter) : 0 < streamWork filter := by
  cases filter <;> simp [streamWork]

def streamContinuationWork : List StreamFilter → Nat
  | [] => 1
  | first :: rest => streamWork first * streamContinuationWork rest

private theorem streamContinuation_positive (pipeline : List StreamFilter) : 0 < streamContinuationWork pipeline := by
  induction pipeline with
  | nil => decide
  | cons first _ ih => exact Nat.mul_pos (streamWork_positive first) ih

def StreamJob.cost (job : StreamJob) : Nat := streamWork job.filter * streamContinuationWork job.pipeline

def streamQueueWork : List StreamJob → Nat
  | [] => 0
  | first :: rest => first.cost + streamQueueWork rest

def Configuration.cost (config : Configuration) : Nat × Nat :=
  (config.source.length, streamQueueWork config.jobs)

private theorem step_decreases (job : StreamJob) (pending : List StreamJob) (source : List Term) :
    Prod.Lex (· < ·) (· < ·) (executeStep job pending source).2.cost
      (Configuration.mk (job :: pending) source).cost := by
  rcases job with ⟨filter, input, pipeline, context⟩
  have positive := streamContinuation_positive pipeline
  cases filter with
  | identity | literal | boolean =>
    cases pipeline <;> apply Prod.Lex.right <;>
      simp [executeStep, continueWith, StreamJob.next, streamQueueWork, StreamJob.cost,
        streamWork, streamContinuationWork] at positive ⊢ <;> omega
  | empty =>
    apply Prod.Lex.right
    simp [executeStep, StreamJob.next, streamQueueWork, StreamJob.cost, streamWork, positive]
  | inputs allowance =>
    cases source with
    | nil =>
      apply Prod.Lex.right
      simp [executeStep, StreamJob.next, streamQueueWork, StreamJob.cost, streamWork, positive]
    | cons value rest =>
      cases allowance with
      | zero => exact Prod.Lex.left _ _ (by simp [executeStep, StreamJob.next])
      | succ allowance =>
        cases pipeline <;>
          exact Prod.Lex.left _ _ (by simp [executeStep, StreamJob.next, continueWith])
  | pipe left right =>
    apply Prod.Lex.right
    simp [executeStep, StreamJob.next, streamQueueWork, StreamJob.cost, streamWork,
      streamContinuationWork, Nat.add_mul, Nat.mul_assoc, positive]
  | conditional condition yes no =>
    apply Prod.Lex.right
    simp [executeStep, StreamJob.next, streamQueueWork, StreamJob.cost, streamWork,
      streamContinuationWork, Nat.add_mul, Nat.mul_assoc, positive]
  | branch yes no original =>
    apply Prod.Lex.right
    have belowYes : streamWork yes < max (streamWork yes) (streamWork no) + 1 :=
      Nat.lt_succ_of_le (Nat.le_max_left _ _)
    have belowNo : streamWork no < max (streamWork yes) (streamWork no) + 1 :=
      Nat.lt_succ_of_le (Nat.le_max_right _ _)
    cases test : jqTruthy input <;>
      simp [executeStep, StreamJob.next, streamQueueWork, StreamJob.cost, streamWork, test]
    · exact Nat.mul_lt_mul_of_pos_right belowNo positive
    · exact Nat.mul_lt_mul_of_pos_right belowYes positive
  | comma children =>
    cases children with
    | nil =>
      apply Prod.Lex.right
      simp [executeStep, StreamJob.next, streamQueueWork, StreamJob.cost,
        streamWork, streamBranchWork, positive]
    | cons first rest =>
      cases rest <;> apply Prod.Lex.right <;>
        simp [executeStep, StreamJob.next, streamQueueWork, StreamJob.cost,
          streamWork, streamBranchWork, Nat.add_mul] <;> omega

def execute : Configuration → List Term × List Term
  | ⟨[], source⟩ => ([], source)
  | ⟨job :: pending, source⟩ =>
    let step := executeStep job pending source
    withOutput step.1 (execute step.2)
termination_by config => config.cost
decreasing_by exact step_decreases _ _ _

theorem finite_source_correct (config : Configuration) :
    execute config = config.observe := by
  rcases config with ⟨jobs, source⟩
  cases jobs with
  | nil => rw [execute]; rfl
  | cons job pending =>
    rw [execute, finite_source_correct (executeStep job pending source).2]
    exact executes_observation job pending source
termination_by config.cost
decreasing_by exact step_decreases _ _ _

mutual
  def allowances : StreamFilter → List Nat
    | .inputs count => [count]
    | .pipe left right => allowances left ++ allowances right
    | .comma children => branchAllowances children
    | .conditional condition yes no => allowances condition ++ (allowances yes ++ allowances no)
    | .branch yes no _ => allowances yes ++ allowances no
    | _ => []

  def branchAllowances : List StreamFilter → List Nat
    | [] => []
    | first :: rest => allowances first ++ branchAllowances rest
end

def StreamJob.ready (job : StreamJob) (size : Nat) : Prop :=
  (∀ limit ∈ allowances job.filter, size ≤ limit) ∧
    (∀ limit ∈ branchAllowances job.pipeline, size ≤ limit)

def queueReady (jobs : List StreamJob) (size : Nat) : Prop :=
  ∀ job ∈ jobs, job.ready size

def Configuration.ready (config : Configuration) : Prop := queueReady config.jobs config.source.length

private theorem queueReady_smaller {jobs : List StreamJob} {before after : Nat}
    (ready : queueReady jobs before) (fits : after ≤ before) : queueReady jobs after := by
  intro job member
  obtain ⟨filter, pipeline⟩ := ready job member
  exact ⟨fun limit member => Nat.le_trans fits (filter limit member),
    fun limit member => Nat.le_trans fits (pipeline limit member)⟩

private theorem continue_ready (job : StreamJob) (pending : List StreamJob) (value : Term)
    (source : List Term) (continuation : ∀ limit ∈ branchAllowances job.pipeline, source.length ≤ limit)
    (waiting : queueReady pending source.length) : (continueWith job pending value source).2.ready := by
  cases pipe : job.pipeline with
  | nil => simpa [continueWith, pipe, Configuration.ready] using waiting
  | cons first rest =>
    simp only [continueWith, pipe, Configuration.ready]
    change queueReady (⟨first, value, rest, job.context⟩ :: pending) source.length
    refine List.forall_mem_cons.mpr ⟨?_, waiting⟩
    simp only [pipe, branchAllowances] at continuation
    exact List.forall_mem_append.mp continuation

theorem input_allowance_preserved (job : StreamJob) (pending : List StreamJob) (source : List Term)
    (ready : Configuration.ready ⟨job :: pending, source⟩) :
    (executeStep job pending source).2.ready := by
  obtain ⟨current, waiting⟩ := List.forall_mem_cons.mp ready
  rcases job with ⟨filter, input, pipeline, context⟩
  cases filter with
  | identity | literal | boolean => exact continue_ready _ pending _ source current.2 waiting
  | empty => exact waiting
  | pipe left right =>
    obtain ⟨leftBound, rightBound⟩ := List.forall_mem_append.mp current.1
    refine List.forall_mem_cons.mpr ⟨⟨leftBound, ?_⟩, waiting⟩
    exact List.forall_mem_append.mpr ⟨rightBound, current.2⟩
  | conditional condition yes no =>
    obtain ⟨conditionBound, branchBound⟩ := List.forall_mem_append.mp current.1
    refine List.forall_mem_cons.mpr ⟨⟨conditionBound, ?_⟩, waiting⟩
    exact List.forall_mem_append.mpr ⟨branchBound, current.2⟩
  | branch yes no original =>
    obtain ⟨yesBound, noBound⟩ := List.forall_mem_append.mp current.1
    cases test : jqTruthy input
    · simpa [executeStep, StreamJob.next, test, Configuration.ready, queueReady] using
        (List.forall_mem_cons.mpr ⟨⟨noBound, current.2⟩, waiting⟩ :
          queueReady (⟨no, original, pipeline, context⟩ :: pending) source.length)
    · simpa [executeStep, StreamJob.next, test, Configuration.ready, queueReady] using
        (List.forall_mem_cons.mpr ⟨⟨yesBound, current.2⟩, waiting⟩ :
          queueReady (⟨yes, original, pipeline, context⟩ :: pending) source.length)
  | comma branches =>
    cases branches with
    | nil => exact waiting
    | cons first rest =>
      obtain ⟨firstBound, restBound⟩ := List.forall_mem_append.mp current.1
      cases rest with
      | nil => exact List.forall_mem_cons.mpr ⟨⟨firstBound, current.2⟩, waiting⟩
      | cons second rest =>
        exact List.forall_mem_cons.mpr
          ⟨⟨firstBound, current.2⟩, List.forall_mem_cons.mpr ⟨⟨restBound, current.2⟩, waiting⟩⟩
  | inputs allowance =>
    cases source with
    | nil => exact waiting
    | cons value rest =>
      have enough := current.1 allowance (by simp [allowances])
      cases allowance with
      | zero => simp at enough
      | succ allowance =>
        have continuation (limit : Nat) (member : limit ∈ branchAllowances pipeline) : rest.length ≤ limit :=
          Nat.le_trans (by simp) (current.2 limit member)
        apply continue_ready _ _ _ _ continuation
        refine List.forall_mem_cons.mpr ⟨⟨?_, continuation⟩, queueReady_smaller waiting (by simp)⟩
        have smaller : rest.length ≤ allowance := by
          simp only [List.length_cons, Nat.succ_le_succ_iff] at enough
          exact enough
        simpa [allowances] using smaller

theorem zero_allowance_has_no_input (job : StreamJob) (pending : List StreamJob) (source : List Term)
    (exhausted : job.filter = .inputs 0) (ready : Configuration.ready ⟨job :: pending, source⟩) :
    source = [] := by
  have first := (List.forall_mem_cons.mp ready).1.1
  have bounded := first 0 (by simp [exhausted, allowances])
  simpa using bounded

-- Give each syntactic inputs occurrence the full initial source length. The
-- allowance is proof data and leaves the filter sent to Elixir unchanged.
mutual
  def supply (size : Nat) : StreamFilter → StreamFilter
    | .inputs _ => .inputs size
    | .pipe left right => .pipe (supply size left) (supply size right)
    | .comma children => .comma (supplyMany size children)
    | .conditional condition yes no => .conditional (supply size condition) (supply size yes) (supply size no)
    | .branch yes no original => .branch (supply size yes) (supply size no) original
    | filter => filter

  def supplyMany (size : Nat) : List StreamFilter → List StreamFilter
    | [] => []
    | first :: rest => supply size first :: supplyMany size rest
end

mutual
  theorem supplied_filter (size : Nat) (filter : StreamFilter) :
      (supply size filter).encode = filter.encode ∧
      (∀ limit ∈ allowances (supply size filter), size ≤ limit) := by
    cases filter with
    | identity | literal | boolean | empty | inputs => simp [supply, StreamFilter.encode, allowances]
    | pipe left right =>
      obtain ⟨leftEncoding, leftBound⟩ := supplied_filter size left
      obtain ⟨rightEncoding, rightBound⟩ := supplied_filter size right
      refine ⟨by simp [supply, StreamFilter.encode, leftEncoding, rightEncoding], ?_⟩
      exact List.forall_mem_append.mpr ⟨leftBound, rightBound⟩
    | conditional condition yes no =>
      obtain ⟨conditionEncoding, conditionBound⟩ := supplied_filter size condition
      obtain ⟨yesEncoding, yesBound⟩ := supplied_filter size yes
      obtain ⟨noEncoding, noBound⟩ := supplied_filter size no
      refine ⟨by simp [supply, StreamFilter.encode, conditionEncoding, yesEncoding, noEncoding], ?_⟩
      exact List.forall_mem_append.mpr ⟨conditionBound, List.forall_mem_append.mpr ⟨yesBound, noBound⟩⟩
    | branch yes no original =>
      obtain ⟨yesEncoding, yesBound⟩ := supplied_filter size yes
      obtain ⟨noEncoding, noBound⟩ := supplied_filter size no
      refine ⟨by simp [supply, StreamFilter.encode, yesEncoding, noEncoding], ?_⟩
      exact List.forall_mem_append.mpr ⟨yesBound, noBound⟩
    | comma children =>
      obtain ⟨encoding, bound⟩ := supplied_many size children
      exact ⟨by simp [supply, StreamFilter.encode, encoding], bound⟩

  theorem supplied_many (size : Nat) (filters : List StreamFilter) :
      encodeStreamFilters (supplyMany size filters) = encodeStreamFilters filters ∧
      (∀ limit ∈ branchAllowances (supplyMany size filters), size ≤ limit) := by
    cases filters with
    | nil => simp [supplyMany, branchAllowances]
    | cons first rest =>
      obtain ⟨firstEncoding, firstBound⟩ := supplied_filter size first
      obtain ⟨restEncoding, restBound⟩ := supplied_many size rest
      refine ⟨by simp [supplyMany, encodeStreamFilters, firstEncoding, restEncoding], ?_⟩
      exact List.forall_mem_append.mpr ⟨firstBound, restBound⟩
end

theorem finite_filter_correct (filter : StreamFilter) (current : Term) (source : List Term) (context : Term) :
    let filled := supply source.length filter
    let config : Configuration := ⟨[⟨filled, current, [], context⟩], source⟩
    filled.encode = filter.encode ∧ config.ready ∧
      execute config = ((meaning filled current).bind (pipelineTrace [])).consume source := by
  obtain ⟨encoding, expected⟩ := supplied_filter source.length filter
  refine ⟨encoding, ?_, ?_⟩
  · simpa [Configuration.ready, queueReady, StreamJob.ready, branchAllowances] using expected
  · rw [finite_source_correct]
    simp [Configuration.observe, queueTrace, StreamJob.trace, trace_append_done]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
