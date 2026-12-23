module

import CantorSpectrum

open CantorSpectrum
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
