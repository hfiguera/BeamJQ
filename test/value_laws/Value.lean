module

public import Elixir.BeamJQ.ValueLawsTest
public import Elixir.BeamJQ.Value

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Erlang.erlang
open Elixir.BeamJQ.Value

theorem builtin_classification_law (value : Term)
    (required : «classifies_builtin_values:requires/1» value = .ok Term.true) :
    «classifies_builtin_values:ensures/1» value = .ok Term.true := by
  unfold «classifies_builtin_values:requires/1» at required
  cases value <;> first
    | rfl
    | (simp [«is_number/1», «is_binary/1», «is_list/1», «is_map/1»,
              Lynx.Except.orElse_eq, Term.true, Term.false] at required; done)
    | skip
  case bitstring bytes bits valid =>
    obtain ⟨bits, inRange⟩ := bits
    cases bits <;> first
      | rfl
      | simp [«is_number/1», «is_binary/1», «is_list/1», «is_map/1»,
              Lynx.Except.orElse_eq, Term.true, Term.false] at required

theorem proper_list_length (values : List Term) :
    Erlang.erlang.«length/1» (Term.list values) = .ok (.integer values.length) := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    simp [Erlang.erlang.«length/1», ih, Int.natCast_succ]

theorem array_length_counts_entries (values : List Term) :
    «array_length/1» (Term.list values) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "number", .integer values.length]]) := by
  unfold «array_length/1»
  rw [proper_list_length, Lynx.Except.ok_bind]
  rfl

theorem array_length_cons_law (first rest : Term)
    (required : «array_length_counts_one_more:requires/2» first rest = .ok Term.true) :
    «array_length_counts_one_more:ensures/2» first rest = .ok Term.true := by
  unfold «array_length_counts_one_more:requires/2» at required
  cases found : Erlang.erlang.«length/1» rest with
  | error reason => simp [found] at required
  | ok value =>
    cases value <;> simp [found, «is_integer/1», Term.true, Term.false] at required
    simp [«array_length_counts_one_more:ensures/2», «array_length/1», Erlang.erlang.«length/1», found, «+/2_integers», «=:=/2»]

end Elixir.BeamJQ.ValueLawsTest
