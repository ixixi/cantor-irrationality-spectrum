module

import CantorSpectrum

open CantorSpectrum
open scoped ENNReal

-- Check the base and the shift in the summation index.
example (b : ℕ) (e : Listing) (w : Path) :
    DoublePower.point b e w =
      ∑' n : ℕ, (sign (Flip e n w) : ℝ) / (b:ℝ)^(2^(n+1) : ℕ) := by
  simp [DoublePower.point, DoublePower.value, DoublePower.stage]

-- A zero coordinate can trigger both tests. The zero-sum test takes precedence.
example : integerPrediction 3 ![(1 : ℚ), -1, 0] = ∞ := by
  norm_num [integerPrediction, Fin.sum_univ_three]

example : integerPrediction 3 ![(2 : ℚ), 1, 1] = 9 := by
  norm_num [integerPrediction, Fin.sum_univ_three, Fin.exists_fin_succ]

example : integerPrediction 3 ![(1 : ℚ), 0] = 3 := by
  norm_num [integerPrediction, Fin.sum_univ_two, Fin.exists_fin_two]

-- Test the smallest base on the entire signed image.
example (e : Listing) (w : Path) : exponent (DoublePower.point 2 e w) = 2 := by
  have hi : Function.Injective (fun _ : Fin 1 ↦ w) := fun _ _ _ ↦ Subsingleton.elim _ _
  have h := (DoublePower.linear (by decide : 1 < (2:ℕ)) e hi (c := fun _ ↦ 1)
    (by intro h; simpa using congrFun h 0)).2
  simpa [prediction] using h

example (e : Listing) (x y : Path) (hxy : x ≠ y) :
    exponent (DoublePower.point 2 e x + DoublePower.point 2 e y) = 4 ∧
    exponent (DoublePower.point 2 e x - DoublePower.point 2 e y) = ∞ := by
  have hi : Function.Injective ![x,y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy]
  have hp := (DoublePower.linear (by decide : 1 < (2:ℕ)) e hi (c:=![1,1])
    (by intro h; simpa using congrFun h 0)).2
  have hm := (DoublePower.linear (by decide : 1 < (2:ℕ)) e hi (c:=![1,-1])
    (by intro h; simpa using congrFun h 0)).2
  norm_num [prediction, Fin.sum_univ_two, Fin.exists_fin_two, sub_eq_add_neg] at hp hm ⊢
  exact ⟨hp,hm⟩

example (e : Listing) : Spectrum 4 (Set.range (DoublePower.point 2 e)) :=
  DoublePower.spectrum (by decide) e

example (e : Listing) (x y : Path) (hxy : x ≠ y) :
    exponent (point 2 e x) = 3 ∧ exponent (point 2 e x + point 2 e y) = 9 ∧
      exponent (point 2 e x - point 2 e y) = ∞ := by
  simpa using And.intro (integer_point (by decide : 1 < (2:ℕ)) e x)
    (And.intro (integer_sum (by decide : 1 < (2:ℕ)) e hxy)
      (integer_difference (by decide : 1 < (2:ℕ)) e hxy))

set_option pp.funBinderTypes true

#print CantorSpectrum.integerPrediction
#print CantorSpectrum.DoublePower.stage
#print CantorSpectrum.DoublePower.value
#print CantorSpectrum.DoublePower.point

#check CantorSpectrum.integer_partial_sum
#check CantorSpectrum.integer_gap_formula
#check CantorSpectrum.integer_linear
#check CantorSpectrum.integer_cantor
#check CantorSpectrum.integer_point
#check CantorSpectrum.integer_sum
#check CantorSpectrum.integer_difference
#check CantorSpectrum.DoublePower.full
#check CantorSpectrum.DoublePower.isolated
#check CantorSpectrum.DoublePower.sparse
#check CantorSpectrum.DoublePower.continuous_point
#check CantorSpectrum.DoublePower.value_coeff
#check CantorSpectrum.DoublePower.linear
#check CantorSpectrum.DoublePower.injective_point
#check CantorSpectrum.DoublePower.cantor
#check CantorSpectrum.DoublePower.gap_formula
#check CantorSpectrum.integer_independent
#check CantorSpectrum.DoublePower.spectrum

#print axioms CantorSpectrum.integer_partial_sum
#print axioms CantorSpectrum.integer_gap_formula
#print axioms CantorSpectrum.integer_linear
#print axioms CantorSpectrum.integer_cantor
#print axioms CantorSpectrum.integer_point
#print axioms CantorSpectrum.integer_sum
#print axioms CantorSpectrum.integer_difference
#print axioms CantorSpectrum.DoublePower.full
#print axioms CantorSpectrum.DoublePower.isolated
#print axioms CantorSpectrum.DoublePower.sparse
#print axioms CantorSpectrum.DoublePower.continuous_point
#print axioms CantorSpectrum.DoublePower.value_coeff
#print axioms CantorSpectrum.DoublePower.linear
#print axioms CantorSpectrum.DoublePower.injective_point
#print axioms CantorSpectrum.DoublePower.cantor
#print axioms CantorSpectrum.DoublePower.gap_formula
#print axioms CantorSpectrum.integer_independent
#print axioms CantorSpectrum.DoublePower.spectrum

#check CantorSpectrum.integer_cubic_independent
#print axioms CantorSpectrum.integer_cubic_independent

#check CantorSpectrum.integer_image
#print axioms CantorSpectrum.integer_image

#check CantorSpectrum.PowerGap.exact_formula
#print axioms CantorSpectrum.PowerGap.exact_formula
#check CantorSpectrum.integer_path_gap
#print axioms CantorSpectrum.integer_path_gap
#check CantorSpectrum.integer_spectrum
#print axioms CantorSpectrum.integer_spectrum

-- A composite base and a ratio above three.
example (e : Listing) (x y : Set.range (integerPath 6 5 e)) (h : x ≠ y) :
    exponent ((x:ℝ) + y) = 25 := by
  have hi : Function.Injective ![x,y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]
  have hp := (integer_spectrum (b:=6) (d:=5) (by decide) (by decide) e).2.2 ![x,y] hi ![1,1]
    (by intro h; simpa using congrFun h 0)
  norm_num [integerPrediction, Fin.sum_univ_two, Fin.exists_fin_two] at hp
  exact hp
