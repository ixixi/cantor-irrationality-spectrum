module

public import CantorSpectrum.Prefix
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Basic

/-! A simultaneous first Borel–Cantelli argument on finite sign patterns. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace CantorSpectrum

/-- The countable type indexes tests, including arity, polynomial or rational coefficients.
The choice of a pattern at a scale can depend on the entire sample. -/
theorem uniform_avoidance {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Countable I]
    (r : I → ℕ) (T : I → ℕ → ℕ)
    (bad : ∀ i n, (Fin (T i n) → Fin (r i) → Bool) → Set Ω)
    (bound : I → ℕ → ℝ≥0∞)
    (hm : ∀ i n b, μ (bad i n b) ≤ bound i n)
    (hs : ∀ i, ∑' n, (2 : ℝ≥0∞) ^ (r i * T i n) * bound i n ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ i, ∀ᶠ n in atTop, ∀ b, ω ∉ bad i n b := by
  apply ae_all_iff.mpr
  intro i
  let s (n : ℕ) := ⋃ b, bad i n b
  have h (n : ℕ) : μ (s n) ≤ (2 : ℝ≥0∞) ^ (r i * T i n) * bound i n := by
    refine (measure_iUnion_le (bad i n)).trans ?_
    refine (ENNReal.tsum_le_tsum (g := fun _ => bound i n) (hm i n)).trans ?_
    simp [tsum_fintype, pow_mul]
  have ht : ∑' n, μ (s n) ≠ ∞ := ne_top_of_le_ne_top (hs i) (ENNReal.tsum_le_tsum h)
  filter_upwards [ae_eventually_notMem ht] with ω hω
  filter_upwards [hω] with n hn b hb
  exact hn (Set.mem_iUnion.mpr ⟨b, hb⟩)

end CantorSpectrum
