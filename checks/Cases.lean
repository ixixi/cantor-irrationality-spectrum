module

import CantorSpectrum

open CantorSpectrum MeasureTheory
open scoped ENNReal

-- A zero coefficient is allowed. With zero total it also satisfies the half-sum
-- test, so this case detects a reversal of the two branches.
example : prediction 6 ![(1 : ℚ), -1, 0] = ∞ := by
  norm_num [prediction, Fin.sum_univ_three]

example : prediction 6 ![(2 : ℚ), 1, 1] = 6 := by
  norm_num [prediction, Fin.sum_univ_three, Fin.exists_fin_succ]

example : prediction 6 ![(1 : ℚ), 1, 1] = 2 := by
  norm_num [prediction, Fin.sum_univ_three, Fin.exists_fin_succ]

example : prediction 2 ![(1 : ℚ), 1] = 2 := by
  norm_num [prediction, Fin.sum_univ_two]

example : prediction 6 ![(1 : ℚ), 0] = 2 := by
  norm_num [prediction, Fin.sum_univ_two, Fin.exists_fin_two]

example (x : Path) : ¬Function.Injective ![x, x] := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (h rfl)

example : (⟨3/2, by norm_num, by norm_num⟩ : Base).val = 3/2 := rfl

example (e : Listing) (y : Path) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun w : {w : Path // w ≠ y} => ((point 2 e w.val - point 2 e y : ℝ) : ℂ)) :=
  floor_differences_independent (by norm_num : (1:ℚ) < 2) e y

example : ∃ K : Set ℝ, Spectrum 2 K := by
  simpa using spectrum_exists (by norm_num : (2:ℝ) ≤ 2)

example : ∃ K : Set ℝ, Spectrum (ENNReal.ofReal (5/2)) K :=
  spectrum_exists (by norm_num)

example : ∃ K : Set ℝ, Spectrum (ENNReal.ofReal (2+Real.sqrt 2)) K :=
  spectrum_exists (le_add_of_nonneg_right (Real.sqrt_nonneg _))

example (e : Listing) : ∀ᵐ b ∂Random.fairBits,
    Spectrum 2 (Set.range (Random.point 2 5 e b)) := by
  simpa using Random.ae_spectrum (by norm_num : (2:ℝ) ≤ 2)
    (by norm_num : (2:ℝ)+2 < (5:ℕ)) e

-- One sequence may be reused even when both the real parameter and the
-- ordering of the words change.
example : ∃ b : Path, ∀ e e' : Listing,
    Spectrum 2 (Set.range (Random.point 2 5 e b)) ∧
    Spectrum (ENNReal.ofReal (5/2)) (Set.range (Random.point (5/2) 5 e' b)) := by
  obtain ⟨b,hb⟩ := Random.universal
  refine ⟨b,fun e e' => ⟨?_,hb _ (by norm_num) _ (by norm_num) e'⟩⟩
  simpa using hb 2 (by norm_num) 5 (by norm_num) e
