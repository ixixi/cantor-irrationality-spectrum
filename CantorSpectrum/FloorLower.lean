module

public import CantorSpectrum.Explicit
public import ReciprocalFloorSeries.Lower

/-! Unconditional results for the signed floor series. The arithmetic input is
proved in the pinned reciprocal-floor-series package. -/

@[expose] public section

open Filter
open scoped ENNReal

namespace CantorSpectrum

variable {A : ℚ} {r : ℕ}

/-- Transfer the lower bound to the reduced-fraction convention. -/
theorem floor_series_lower (hA : 1 < A) {a : ℕ → ℚ} (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    Irrational (series A a) ∧ growth a ≤ exponent (series A a) := by
  have h : (1 : ℝ) < A := by exact_mod_cast hA
  rw [exponent_eq]
  exact ⟨ReciprocalFloorSeries.irrational_series h hf ha,
    ReciprocalFloorSeries.growth_le_exponent h hf ha⟩

theorem floor_linear_lower (hA : 1 < A) (e : Listing) {x : Fin r → Path}
    (hx : Function.Injective x) {c : Fin r → ℚ} (hc : c ≠ 0) :
    let z := ∑ i, (c i : ℝ) * point A e (x i)
    Irrational z ∧ prediction 6 c ≤ exponent z := by
  have hf : (Set.range (coeff e x c)).Finite :=
    (Set.finite_range (signed c)).subset (by
      rintro _ ⟨n, rfl⟩
      exact ⟨row e x n, rfl⟩)
  have h := floor_series_lower hA hf (coeff_frequent e hx hc)
  rw [series_coeff hA, growth_coeff e hx hc] at h
  exact h

theorem floor_point_injective (hA : 1 < A) (e : Listing) :
    Function.Injective (point A e) := by
  intro x y he
  by_contra h
  have hi : Function.Injective ![x,y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]
  have hz := (floor_linear_lower hA e hi (c := ![1,-1])
    (by intro h; simpa using congrFun h 0)).1
  have hn := hz.ne_rat 0
  norm_num [Fin.sum_univ_two, he] at hn

/-- A Cantor image with an irrationality lower bound for every nonzero rational
linear form on distinct points. The zero-sum branch is exact. -/
theorem floor_cantor_lower (hA : 1 < A) (e : Listing) :
    let K := Set.range (point A e)
    Nonempty (Path ≃ₜ K) ∧
    ∀ {r : ℕ} (x : Fin r → K), Function.Injective x →
      ∀ c : Fin r → ℚ, c ≠ 0 →
        let z := ∑ i, (c i : ℝ) * (x i : ℝ)
        Irrational z ∧ prediction 6 c ≤ exponent z ∧
          ((∑ i, c i) = 0 → exponent z = ∞) := by
  have hi := floor_point_injective hA e
  let b := Equiv.ofInjective (point A e) hi
  have hb : ∀ y : Set.range (point A e), point A e (b.symm y) = y.val :=
    fun y => congrArg Subtype.val (b.apply_symm_apply y)
  refine ⟨⟨((continuous_point hA e).isClosedEmbedding hi).isEmbedding.toHomeomorph⟩, ?_⟩
  intro r x hx c hc
  have hz := floor_linear_lower hA e (b.symm.injective.comp hx) hc
  simp only [Function.comp_def, hb] at hz
  exact ⟨hz.1, hz.2, fun hs => top_unique (by simpa [prediction, hs] using hz.2)⟩

theorem floor_sum (hA : 1 < A) (e : Listing) {x y : Path} (hxy : x ≠ y) :
    6 ≤ exponent (point A e x + point A e y) := by
  have hi : Function.Injective ![x,y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy]
  have hz := (floor_linear_lower hA e hi (c := ![1,1])
    (by intro h; simpa using congrFun h 0)).2
  norm_num [prediction, Fin.sum_univ_two, Fin.exists_fin_two] at hz
  exact hz

theorem floor_difference (hA : 1 < A) (e : Listing) {x y : Path} (hxy : x ≠ y) :
    exponent (point A e x - point A e y) = ∞ := by
  have hi : Function.Injective ![x,y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy]
  have hz := (floor_linear_lower hA e hi (c := ![1,-1])
    (by intro h; simpa using congrFun h 0)).2
  apply top_unique
  simpa [prediction, Fin.sum_univ_two, sub_eq_add_neg] using hz

end CantorSpectrum
