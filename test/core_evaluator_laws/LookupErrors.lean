module

public import TraceVisit

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Erlang.erlang

theorem optional_lookup_law (value error : Term) :
    «optional_lookup_only_suppresses_lookup_errors:ensures/2» value error = .ok Term.true := by
  simp [«optional_lookup_only_suppresses_lookup_errors:ensures/2», «access_action/2», «=:=/2»]

theorem object_member_key_law (key : Term) :
    «object_member_requires_a_binary_key:ensures/1» key = .ok Term.true := by
  cases key <;> try rfl
  case bitstring bytes bits valid =>
    obtain ⟨bits, inRange⟩ := bits
    cases bits <;> rfl

inductive ValueEvent where
  | done
  | output (value : Term)
  | failure (error : Term)

inductive ValueEffects where
  | done
  | yield (value : Term) (rest : ValueEffects)
  | fail (error : Term)
  | read (onValue : Term → ValueEffects) (onEOF : ValueEffects)

def firstValueEvent : ValueEffects → List Term → ValueEvent × List Term
  | .done, source => (.done, source)
  | .yield value _, source => (.output value, source)
  | .fail error, source => (.failure error, source)
  | .read _ onEOF, [] => firstValueEvent onEOF []
  | .read onValue _, input :: rest => firstValueEvent (onValue input) rest

-- Each key's value generator runs until an output or error reaches its
-- continuation. The key check is part of the output continuation.
def validateEmissions (badKey : Term) : ValueEffects → ValueEffects
  | .done => .done
  | .yield _ _ => .fail badKey
  | .fail error => .fail error
  | .read onValue onEOF => .read (fun input => validateEmissions badKey (onValue input))
      (validateEmissions badKey onEOF)

def onInvalidKey (key : Term) : ValueEvent → ValueEvent
  | .output _ => .failure key
  | event => event

theorem invalid_key_preserves_value_effects (key : Term) (trace : ValueEffects) (source : List Term) :
    firstValueEvent (validateEmissions key trace) source =
      let (event, unread) := firstValueEvent trace source
      (onInvalidKey key event, unread) := by
  induction trace generalizing source with
  | done | yield | fail => rfl
  | read onValue onEOF ihValue ihEOF =>
    cases source with
    | nil => exact ihEOF []
    | cons value rest => exact ihValue value rest

theorem invalid_member_stops_at_first_value (key : Term) (trace : ValueEffects) (source : List Term)
    (invalid : «is_binary/1» key = .ok Term.false) :
    «object_member_action/1» key = .ok (.atom "invalid_key") ∧
      firstValueEvent (validateEmissions key trace) source =
        let (event, unread) := firstValueEvent trace source
        (onInvalidKey key event, unread) := by
  refine ⟨?_, invalid_key_preserves_value_effects _ _ _⟩
  cases key <;> try rfl
  case bitstring bytes bits valid =>
    obtain ⟨bits, inRange⟩ := bits
    cases bits
    · simp [«is_binary/1», Term.true, Term.false] at invalid
    · rfl

end Elixir.BeamJQ.CoreEvaluatorLawsTest
