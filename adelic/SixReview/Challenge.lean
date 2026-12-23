module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

public section
open Classical
open scoped ENNReal
namespace CantorCertificate

/-- The explicit image at six for every nonintegral rational base above one. -/
theorem explicit_six (A : ℚ) (hA : 1 < A) (hn : A.den ≠ 1)
    (e : ℕ ≃ (Σ k : ℕ, Fin (k + 1) → Bool)) :
    let flip := fun (n : ℕ) (w : ℕ → Bool) => ∃ t : ℕ, 2 ^ (t + 1) - 1 = n ∧
      (fun k : Fin ((e t).1 + 1) => w k.val) = (e t).2
    let K := Set.range (fun w : ℕ → Bool =>
      ∑' n : ℕ, (if flip n w then (-1:ℝ) else 1) / (⌊(A:ℝ)^(3^(n+1) : ℕ)⌋₊ : ℝ))
    Nonempty ((ℕ → Bool) ≃ₜ K) ∧
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun x : K => ((x : ℝ) : ℂ)) ∧
      ∀ {r : ℕ} (x : Fin r → K), Function.Injective x →
        ∀ c : Fin r → ℚ, c ≠ 0 →
          let z := ∑ i, (c i : ℝ) * (x i : ℝ)
          (⨆ p : ℝ, ⨆ _ : {q : ℚ | 0 < |z - q| ∧ |z - q| < (q.den : ℝ) ^ (-p)}.Infinite,
            ENNReal.ofReal p) =
          if (∑ i, c i) = 0 then ∞ else
            if ∃ i, 2 * c i = ∑ j, c j then 6 else 2 :=
  by sorry

end CantorCertificate
