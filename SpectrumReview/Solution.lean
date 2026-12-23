module

public import CantorSpectrum.Certificate
public import CantorSpectrum.IntegerCase
public import CantorSpectrum.FairSpectrum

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
  by
    obtain ⟨K,hK⟩ := CantorSpectrum.spectrum_exists hτ
    exact ⟨K,hK.cantor,hK.independent,fun x hx c hc => hK.classify x hx c hc⟩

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
  by
    intro flip K
    have he : K = Set.range (CantorSpectrum.integerPath b d e) := by
      apply congrArg Set.range
      funext w
      apply tsum_congr
      intro n
      change (if CantorSpectrum.Flip e n w then (-1:ℝ) else 1) / _ =
        (CantorSpectrum.sign (CantorSpectrum.Flip e n w) : ℝ) / _
      by_cases h : CantorSpectrum.Flip e n w <;> simp [h, CantorSpectrum.sign]
    rw [he]
    exact CantorSpectrum.integer_spectrum hb hd e

end CantorCertificate
