module

public import Elixir.BeamJQ.DecimalComparisonLawsTest
public import Elixir.BeamJQ.Decimal
import all Lynx.Term.Bitstring.Matching

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal
open Erlang.erlang

def coefficient (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

def cachedDecimal (bytes : List UInt8) (exponent : Int) (negative : Bool) (cache : Term) : Term :=
  .tuple #[.atom "decimal", coefficient bytes, .integer exponent,
    if negative then Term.true else Term.false, cache]

private theorem coefficient_bytes (bytes : List UInt8) :
    «byte_size/1» (coefficient bytes) = .ok (.integer bytes.length) := by
  simp [«byte_size/1», coefficient, ByteArray.size]

private theorem captures_prefix (before : List UInt8) (last : UInt8) :
    matchBinary (coefficient (before ++ [last])) (.integer before.length) 8 =
      some (coefficient before, coefficient [last]) := by
  simp only [coefficient, matchBinary, toBits_append, Int.toNat_natCast]
  have prefixBits : before.flatMap (fun b => (List.range 8).map fun i => b.toBitVec.getMsbD i) =
      toBits ⟨before.toArray⟩ 0 := by
    have empty : toBits ⟨([] : List UInt8).toArray⟩ 0 = [] := rfl
    simpa only [List.append_nil, empty] using (toBits_append before []).symm
  rw [prefixBits]
  have length : (toBits ⟨before.toArray⟩ 0).length = before.length * 8 := by
    simp [toBits_length_aligned, ByteArray.size]
  rw [← length]
  have enough : (toBits ⟨before.toArray⟩ 0).length ≤
      (toBits ⟨before.toArray⟩ 0 ++ toBits ⟨[last].toArray⟩ 0).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have fits : 0 ≤ (before.length : Int) ∧ 1 ≤ (8 : Nat) ∧ 8 ≤ 256 ∧ _ :=
    ⟨Int.natCast_nonneg _, by decide, by decide, enough⟩
  rw [ite_eq_left fits, List.take_left, List.drop_left, ofBits_toBits_aligned, ofBits_toBits_aligned]

private theorem trims_last_byte (before : List UInt8) (last : UInt8) :
    «trim_coefficient_zeros/1» (coefficient (before ++ [last])) =
      if last = 48 then «trim_coefficient_zeros/1» (coefficient before)
      else .ok (coefficient (before ++ [last])) := by
  conv => lhs; rw [«trim_coefficient_zeros/1».eq_def]
  rw [coefficient_bytes, Lynx.Except.ok_bind]
  have size : «-/2» (.integer ((before ++ [last]).length : Nat)) (.integer 1) =
      .ok (.integer before.length) := by simp [«-/2_integers»]
  rw [size, Lynx.Except.ok_bind, captures_prefix]
  simp only [extract]
  have byte : matchInteger (coefficient [last]) (.integer 8) 1 false false =
      some (.integer last.toNat, coefficient []) :=
    matchInteger_byte last [] _
  rw [byte]
  by_cases zero : last = 48
  · subst last
    rfl
  · have different : (last.toNat : Int) ≠ 48 := by
      intro equal
      apply zero
      apply UInt8.toNat_inj.mp
      exact Int.ofNat_inj.mp equal
    rw [ite_eq_right zero]
    change (match Term.integer last.toNat with
      | .integer 48 => «trim_coefficient_zeros/1» (coefficient before)
      | _ => .ok (coefficient (before ++ [last]))) = _
    split
    · rename_i _ matched
      exact (different (Term.integer.inj matched)).elim
    · rfl

def trimmedBytes (bytes : List UInt8) : List UInt8 :=
  (bytes.reverse.dropWhile (· == 48)).reverse

theorem trims_only_trailing_zero_bytes (bytes : List UInt8) :
    «trim_coefficient_zeros/1» (coefficient bytes) = .ok (coefficient (trimmedBytes bytes)) := by
  have reverse_form (reversed : List UInt8) :
      «trim_coefficient_zeros/1» (coefficient reversed.reverse) =
        .ok (coefficient ((reversed.dropWhile (· == 48)).reverse)) := by
    induction reversed with
    | nil => rw [«trim_coefficient_zeros/1».eq_def]; rfl
    | cons last before ih =>
      rw [List.reverse_cons, trims_last_byte]
      by_cases zero : last = 48
      · subst last
        simpa using ih
      · have noMatch : (last == (48 : UInt8)) = false := by simpa using zero
        simp [zero, noMatch]
  simpa [trimmedBytes] using reverse_form bytes.reverse

def coefficientSign (bytes : List UInt8) (negative : Bool) : Int :=
  if bytes = [48] then 0 else if negative then -1 else 1

def magnitude (bytes : List UInt8) (exponent : Int) : Term :=
  if bytes = [48] then .atom "nil"
  else .tuple #[.integer (bytes.length + exponent), coefficient (trimmedBytes bytes)]

def normalizedKey (bytes : List UInt8) (exponent : Int) (negative : Bool) : Term :=
  .tuple #[.integer (coefficientSign bytes negative), magnitude bytes exponent]

theorem ordering_uses_the_coefficient_and_scale (bytes : List UInt8) (exponent : Int) (negative : Bool)
    (cache : Term) :
    «ordering_key/1» (cachedDecimal bytes exponent negative cache) = .ok (normalizedKey bytes exponent negative) := by
  by_cases zero : bytes = [48]
  · subst bytes
    rw [«ordering_key/1».eq_def]
    rfl
  · unfold cachedDecimal
    rw [«ordering_key/1».eq_def]
    split
    next => contradiction
    next => contradiction
    next =>
      rename_i _ _ _ _ _ equal
      simp [coefficient] at equal
      exact (zero equal.1).elim
    next =>
      rename_i _ _ _ _ equal
      simp [coefficient] at equal
    next =>
      rename_i _ digits exp sign value _ _ equal
      simp at equal
      obtain ⟨rfl, rfl, rfl, rfl⟩ := equal
      cases negative <;> simp [normalizedKey, magnitude, coefficientSign, zero, Term.isMember_cons, coefficient_bytes,
        «+/2_integers», trims_only_trailing_zero_bytes]
    next =>
      rename_i _ _ _ _ _ denied
      exact (denied _ _ _ _ rfl).elim

def orderAtom : Ordering → Term
  | .lt => .atom "lt"
  | .eq => .atom "eq"
  | .gt => .atom "gt"

def ordinaryOrder (left right : Term) : Ordering := Term.compare (left.fuel right) left right
def exactOrder (left right : Term) : Ordering := Term.compareExact (left.fuel right) left right

private theorem order_when_exact_agrees (left right : Term)
    (agreement : exactOrder right left = (ordinaryOrder left right).swap) :
    «order/2» left right = .ok (orderAtom (ordinaryOrder left right)) := by
  unfold «order/2» «=:=/2» «</2»
  change (Lynx.Except.guard (.ok (if Term.equalExact (right.fuel left) right left then Term.true else Term.false))
    _ _) = _
  simp only [Term.equalExact_eq_decide, decide_eq_true_eq]
  change Lynx.Except.guard (.ok (if exactOrder right left = .eq then Term.true else Term.false))
    _ _ = _
  rw [agreement]
  change Lynx.Except.guard _ (fun _ => .ok (Term.atom "eq"))
    (fun _ => Lynx.Except.guard (.ok (if (ordinaryOrder left right).isLT then Term.true else Term.false))
      (fun _ => .ok (Term.atom "lt")) (fun _ => .ok (Term.atom "gt"))) = _
  cases ordinaryOrder left right <;> rfl

private theorem integer_order (left right : Int) :
    «order/2» (.integer left) (.integer right) = .ok (orderAtom (compare left right)) := by
  rw [order_when_exact_agrees]
  · simp [ordinaryOrder]
  · simp only [ordinaryOrder, exactOrder, Term.compareExact_integers, Term.compare_integers]
    exact Std.OrientedCmp.eq_swap (cmp := compare)

def compareMagnitude (left : List UInt8) (leftExp : Int) (right : List UInt8) (rightExp : Int) : Ordering :=
  (compare (↑left.length + leftExp) (↑right.length + rightExp)).then
    (List.compareLex compare (toBits ⟨(trimmedBytes left).toArray⟩ 0) (toBits ⟨(trimmedBytes right).toArray⟩ 0))

private theorem magnitude_order (left : List UInt8) (leftExp : Int) (right : List UInt8) (rightExp : Int)
    (leftNonzero : left ≠ [48]) (rightNonzero : right ≠ [48]) :
    «order/2» (magnitude left leftExp) (magnitude right rightExp) =
      .ok (orderAtom (compareMagnitude left leftExp right rightExp)) := by
  rw [order_when_exact_agrees]
  · unfold ordinaryOrder magnitude
    rw [ite_eq_right leftNonzero, ite_eq_right rightNonzero, Term.compare_tuple]
    simp only [compareMagnitude, List.compareLex_cons_cons, Term.compare_integers, coefficient]
    rw [Term.compare_step]
    simp only [Term.Compare.compareStep, List.compareLex_nil_nil, Ordering.then_eq]
    rfl
  · have agree (a b : List UInt8) (exA exB : Int) (nzA : a ≠ [48]) (nzB : b ≠ [48]) :
        exactOrder (magnitude a exA) (magnitude b exB) = ordinaryOrder (magnitude a exA) (magnitude b exB) := by
      unfold exactOrder ordinaryOrder magnitude
      rw [ite_eq_right nzA, ite_eq_right nzB, Term.compareExact_tuple, Term.compare_tuple]
      simp only [List.compareLex_cons_cons, Term.compareExact_integers, Term.compare_integers, coefficient]
      rw [Term.compareExact_step, Term.compare_step]
      rfl
    rw [agree _ _ _ _ rightNonzero leftNonzero]
    exact Term.compare_swap (magnitude right rightExp) (magnitude left leftExp)

def decimalOrder (left : List UInt8) (leftExp : Int) (negativeLeft : Bool)
    (right : List UInt8) (rightExp : Int) (negativeRight : Bool) : Ordering :=
  let sign := coefficientSign left negativeLeft
  match compare sign (coefficientSign right negativeRight) with
  | .eq =>
    if sign = 0 then .eq
    else if sign = -1 then compareMagnitude right rightExp left leftExp
    else compareMagnitude left leftExp right rightExp
  | result => result

theorem compare_stored_coefficients (left : List UInt8) (leftExp : Int) (negativeLeft : Bool)
    (right : List UInt8) (rightExp : Int) (negativeRight : Bool) (leftCache rightCache : Term) :
    «compare/2» (cachedDecimal left leftExp negativeLeft leftCache)
      (cachedDecimal right rightExp negativeRight rightCache) =
      .ok (orderAtom (decimalOrder left leftExp negativeLeft right rightExp negativeRight)) := by
  unfold «compare/2»
  simp only [ordering_uses_the_coefficient_and_scale, Lynx.Except.ok_bind, normalizedKey]
  change («order/2» (.integer (coefficientSign left negativeLeft))
    (.integer (coefficientSign right negativeRight)) >>= _) = _
  rw [integer_order, Lynx.Except.ok_bind]
  have zeros (leftExp rightExp : Int) : «order/2» (magnitude [48] leftExp) (magnitude [48] rightExp) =
      .ok (.atom "eq") := rfl
  by_cases zeroL : left = [48] <;> by_cases zeroR : right = [48] <;>
    cases negativeLeft <;> cases negativeRight <;>
    simp [decimalOrder, coefficientSign, zeroL, zeroR, orderAtom, magnitude_order, zeros, Term.true, Term.false] <;>
    rfl

theorem normalized_order_law (left right : Term) :
    «normalized_decimal_order_ignores_the_cache:ensures/2» left right = .ok Term.true := by
  change (do
    let a ← «compare/2» (cachedDecimal [49, 50, 48, 48] (-2) false left)
      (cachedDecimal [49, 50] 0 false right)
    let b ← «compare/2» (cachedDecimal [50, 48] 0 true left)
      (cachedDecimal [49, 57, 48] (-1) true right)
    let c ← «compare/2» (cachedDecimal [57, 57] (-1) false left)
      (cachedDecimal [49] 1 false right)
    let d ← «compare/2» (cachedDecimal [48] (-3) true left) (cachedDecimal [48] 10 false right)
    «=:=/2» (.tuple #[a, b, c, d]) (.tuple #[.atom "eq", .atom "lt", .atom "lt", .atom "eq"])) = _
  simp only [compare_stored_coefficients]
  rfl

end Elixir.BeamJQ.DecimalComparisonLawsTest
