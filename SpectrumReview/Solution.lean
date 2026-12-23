module

public import CantorSpectrum.Certificate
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

end CantorCertificate
