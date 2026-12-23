module

public import CantorSpectrum.Computable

/-! The common sequence as a recursion on finite words. The input at
stage n consists only of the n previous bits. -/

@[expose] public section
open Finset
open scoped ENNReal

namespace CantorSpectrum.Random.FiniteBits
open Greedy

variable {n : ℕ}

/-- Append one bit to the word. -/
def push (w : Fin n → Bool) (x : Bool) : Fin (n+1) → Bool :=
  fun i => if h : i.val < n then w ⟨i.val,h⟩ else x

/-- Total conditional mass on a candidate child, including every admitted
test through stage n. The comparison uses rationals throughout. -/
def score (w : Fin n → Bool) (x : Bool) : ℚ :=
  ∑ j ∈ range (n+1), ∑ i ∈ range (j+1),
    if admitted (tests j i) j then
      ∑ v ∈ (tests j i).bad, fee v (fill (push w x)) (n+1)
    else 0

/-- A tie selects zero. -/
def step (w : Fin n → Bool) : Bool :=
  decide (score w true < score w false)

/-- The n-bit word obtained after n stages from the empty word. -/
def word : (n : ℕ) → Fin n → Bool
  | 0 => fun _ => false
  | n+1 => let w := word n; push w (step w)

/-- Compute only through the required stage. -/
def output (n : ℕ) : Bool := word (n+1) ⟨n,Nat.lt_succ_self n⟩

private theorem fill_push (w : Fin n → Bool) (x : Bool) :
    fill (push w x) = insertBit (fill w) n x := by
  funext i
  rcases lt_trichotomy i n with h|h|h
  · simp [fill,insertBit,push,h,h.ne,Nat.lt_succ_of_lt h]
  · subst i
    simp [fill,insertBit,push]
  · simp [fill,insertBit,h.ne',not_lt.mpr h.le,not_lt.mpr (Nat.succ_le_of_lt h)]

theorem score_eq (w : Fin n → Bool) (x : Bool) :
    score w x = total tests (n+1) (insertBit (fill w) n x) (n+1) := by
  rw [← fill_push]
  rfl

private theorem step_eq (w : Fin n → Bool) :
    step w = nextBit tests (fill w) n := by
  unfold step nextBit
  rw [score_eq,score_eq]

theorem fill_word (n : ℕ) : fill (word n) = prefixPath tests n := by
  induction n with
  | zero =>
    funext i
    simp [fill,prefixPath]
  | succ n ih =>
    change fill (push (word n) (step (word n))) = _
    rw [fill_push,step_eq,ih]
    rfl

theorem word_agrees (i : Fin n) : word n i = universalBits i.val := by
  have h := (congrFun (fill_word n) i.val).trans (prefix_stable tests i.isLt)
  simpa [fill,i.isLt,universalBits] using h

theorem compatible {m : ℕ} (h : m ≤ n) (i : Fin m) :
    word n ⟨i.val,i.isLt.trans_le h⟩ = word m i := by
  rw [word_agrees,word_agrees]

theorem output_eq : output = universalBits := by
  funext n
  exact word_agrees (n := n+1) ⟨n,Nat.lt_succ_self n⟩

theorem output_step (n : ℕ) : output n = step (word n) := by
  change push (word n) (step (word n)) ⟨n,Nat.lt_succ_self n⟩ = _
  simp [push]

/-- The score comparison alone determines the whole path. -/
theorem rule_iff (b : Path) :
    (∀ n : ℕ, b n = decide (score (takeBits n b) true < score (takeBits n b) false)) ↔
      b = output := by
  constructor
  · intro h
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hp : takeBits n b = word n := by
        funext i
        exact (ih i.val i.isLt).trans ((congrFun output_eq i.val).trans (word_agrees i).symm)
      change b n = output n
      exact (h n).trans ((congrArg step hp).trans (output_step n).symm)
  · rintro rfl n
    have hp : takeBits n output = word n := by
      funext i
      exact (congrFun output_eq i.val).trans (word_agrees i).symm
    exact (output_step n).trans (congrArg step hp.symm)

theorem output_universal (τ : ℝ) (hτ : 2 ≤ τ) (N : ℕ) (hN : τ+2 < N) (e : Listing) :
    Spectrum (ENNReal.ofReal τ) (Set.range (point τ N e output)) := by
  rw [output_eq]
  exact computable_universal τ hτ N hN e

/-- One path satisfies the finite score rule and works for every
admissible parameter, starting index and listing at once. -/
theorem unique_universal :
    ∃! b : Path,
      (∀ n : ℕ, b n = decide (score (takeBits n b) true < score (takeBits n b) false)) ∧
      ∀ τ : ℝ, 2 ≤ τ → ∀ N : ℕ, τ+2 < N → ∀ e : Listing,
        Spectrum (ENNReal.ofReal τ) (Set.range (point τ N e b)) :=
  ⟨output, ⟨(rule_iff output).mpr rfl, output_universal⟩, fun b hb => (rule_iff b).mp hb.1⟩

end CantorSpectrum.Random.FiniteBits
