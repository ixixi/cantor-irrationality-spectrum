module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Fintype.BigOperators

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/- Comparator statements. No proof imports this module. -/
public section

open Filter Finset Classical
open scoped ENNReal

namespace CantorCertificate

/-- Theorem 1.1. All quantities in the conclusion are expressed in mathlib. -/
theorem spectrum_exists {τ : ℝ} (hτ : 2 ≤ τ) :
    ∃ K : Set ℝ, Nonempty ((ℕ → Bool) ≃ₜ K) ∧
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun x : K => ((x : ℝ) : ℂ)) ∧
      ∀ {r : ℕ} (x : Fin r → K), Function.Injective x →
        ∀ c : Fin r → ℚ, c ≠ 0 →
          let z := ∑ i, (c i : ℝ) * (x i : ℝ)
          (⨆ p : ℝ, ⨆ _ : {q : ℚ | 0 < |z - q| ∧ |z - q| < (q.den : ℝ) ^ (-p)}.Infinite,
            ENNReal.ofReal p) =
          if (∑ i, c i) = 0 then ∞ else
            if ∃ i, 2 * c i = ∑ j, c j then ENNReal.ofReal τ else 2 :=
  by sorry

/-- Write each positive index as n + 1. A sign is negative precisely at a power
of two with a matching prefix. For any finite tuple of distinct paths and any
nonzero rational coefficient vector, the nonzero signed sums select infinitely
many stages. At those stages the ratio of the new weight to the sum of the
earlier retained weights has exactly the stated limsup. -/
theorem prefix_spectrum {r : ℕ}
    (e : ℕ ≃ (Σ k : ℕ, Fin (k + 1) → Bool))
    (x : Fin r → ℕ → Bool) (hx : Function.Injective x) (c : Fin r → ℚ) (hc : c ≠ 0) :
    let flip := fun (n : ℕ) i => ∃ t : ℕ, 2 ^ (t + 1) - 1 = n ∧
      (fun k : Fin ((e t).1 + 1) => x i k.val) = (e t).2
    let keep := fun n => (∑ i, if flip n i then -c i else c i) ≠ 0
    let j := fun k => Nat.nth keep k + 1
    let S := ∑ i, c i
    {n | keep n}.Infinite ∧
      limsup (fun k : ℕ => ENNReal.ofReal
        (3 ^ j (k + 1) / ∑ i ∈ range (k + 1), (3 : ℝ) ^ j i)) atTop =
        if S = 0 then ∞ else if ∃ i, 2 * c i = S then 6 else 2 :=
  by sorry

/-- The entire integer-base image, including the case d = 2 at four. -/
theorem integer_spectrum (b d : ℕ) (hb : 1 < b) (hd : 1 < d)
    (e : ℕ ≃ (Σ k : ℕ, Fin (k + 1) → Bool)) :
    let flip := fun (n : ℕ) (w : ℕ → Bool) => ∃ t : ℕ, 2 ^ (t + 1) - 1 = n ∧
      (fun k : Fin ((e t).1 + 1) => w k.val) = (e t).2
    let K := Set.range (fun w : ℕ → Bool =>
      ∑' n : ℕ, (if flip n w then (-1:ℝ) else 1) / (b:ℝ)^(d^(n+1) : ℕ))
    Nonempty ((ℕ → Bool) ≃ₜ K) ∧
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun x : K => ((x : ℝ) : ℂ)) ∧
      ∀ {r : ℕ} (x : Fin r → K), Function.Injective x →
        ∀ c : Fin r → ℚ, c ≠ 0 →
          let z := ∑ i, (c i : ℝ) * (x i : ℝ)
          (⨆ p : ℝ, ⨆ _ : {q : ℚ | 0 < |z - q| ∧ |z - q| < (q.den : ℝ) ^ (-p)}.Infinite,
            ENNReal.ofReal p) =
          if (∑ i, c i) = 0 then ∞ else
            if ∃ i, 2 * c i = ∑ j, c j then (d:ℝ≥0∞)^2 else d :=
  by sorry

end CantorCertificate
