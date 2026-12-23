module

public import CantorSpectrum.Schedule
public import CantorSpectrum.Exponent
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Uniform convergence of signed floor series and reduction to integral coefficients. -/

@[expose] public section

open Filter Finset
open scoped ENNReal

namespace CantorSpectrum

noncomputable section

variable {A : ℚ} {r : ℕ}

def weight (A : ℚ) (n : ℕ) : ℝ := (⌊(A : ℝ) ^ (3 ^ (n + 1) : ℕ)⌋₊ : ℝ)⁻¹

def series (A : ℚ) (a : ℕ → ℚ) : ℝ := ∑' n, (a n : ℝ) * weight A n

open Classical in
def sign (p : Prop) : ℚ := if p then -1 else 1

def point (A : ℚ) (e : Listing) (w : Path) : ℝ :=
  series A (fun n => sign (Flip e n w))

theorem weight_bound (hA : 1 < A) (n : ℕ) : weight A n ≤ 2 * (A : ℝ)⁻¹ ^ n := by
  have ha : (1 : ℝ) < A := by exact_mod_cast hA
  have ha' : 0 < (A : ℝ) := by linarith
  let z := (A : ℝ) ^ (3 ^ (n + 1) : ℕ)
  have h₁ : (1 : ℝ) ≤ ⌊z⌋₊ := by
    exact_mod_cast (Nat.le_floor (by simpa [z] using (one_le_pow₀ ha.le (n := 3 ^ (n + 1)))) : 1 ≤ ⌊z⌋₊)
  have h₂ : (A : ℝ)^n ≤ z :=
    pow_le_pow_right₀ ha.le ((Nat.le_succ n).trans (Nat.lt_pow_self (by decide : 1 < 3)).le)
  have hp : (0 : ℝ) < ⌊z⌋₊ := by linarith
  change (⌊z⌋₊ : ℝ)⁻¹ ≤ _
  rw [inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hp (by positivity)]
  linarith [Nat.lt_floor_add_one z]

theorem weight_summable (hA : 1 < A) : Summable (weight A) := by
  have ha : (1 : ℝ) < A := by exact_mod_cast hA
  have ha' : 0 < (A : ℝ) := by linarith
  exact Summable.of_nonneg_of_le (fun n => by unfold weight; positivity) (weight_bound hA)
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha)).mul_left 2)

theorem term_norm (A : ℚ) (n : ℕ) (p : Prop) :
    ‖(sign p : ℝ) * weight A n‖ = weight A n := by
  have h : 0 ≤ weight A n := by unfold weight; positivity
  unfold sign
  split <;> simp [Real.norm_eq_abs, abs_of_nonneg h]

theorem continuous_flip (e : Listing) (n : ℕ) :
    Continuous fun w => (sign (Flip e n w) : ℝ) := by
  by_cases hn : n ∈ Set.range marker
  · obtain ⟨t, rfl⟩ := hn
    let f : (Fin ((e t).1 + 1) → Bool) → ℝ := fun v => sign (v = (e t).2)
    have hc : Continuous fun w : Path => initial w (e t).1 :=
      continuous_pi fun i => continuous_apply i.val
    have hf : Continuous f := continuous_of_discreteTopology
    simpa [Function.comp_def, f, Flip, marker_strict.injective.eq_iff, Matches] using hf.comp hc
  · have h : ∀ w, ¬Flip e n w := fun _ ⟨t, ht, _⟩ => hn ⟨t, ht⟩
    simp_rw [h]
    exact continuous_const

theorem continuous_point (hA : 1 < A) (e : Listing) : Continuous (point A e) :=
  continuous_tsum (fun n => (continuous_flip e n).mul continuous_const) (weight_summable hA)
    (fun n _ => (term_norm A n _).le)

theorem series_coeff (hA : 1 < A) (e : Listing) (x : Fin r → Path) (c : Fin r → ℚ) :
    series A (coeff e x c) = ∑ i, (c i : ℝ) * point A e (x i) := by
  let f := fun (i : Fin r) (n : ℕ) => (c i : ℝ) * ((sign (Flip e n (x i)) : ℝ) * weight A n)
  have hf : ∀ i ∈ univ, Summable (f i) := by
    intro i _
    apply Summable.mul_left
    apply Summable.of_norm
    simp_rw [term_norm]
    exact weight_summable hA
  calc
    _ = ∑' n, ∑ i, f i n := by
      apply tsum_congr
      intro n
      rw [coeff, signed, Rat.cast_sum, sum_mul]
      apply sum_congr rfl
      intro i _
      unfold f row sign
      split <;> simp_all only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, mul_neg]
    _ = _ := by rw [Summable.tsum_finsetSum hf]; simp only [f, tsum_mul_left, point, series]

/-- B6, specialized to q = 3. Zero entries encode omitted indices. -/
def B6 (A : ℚ) : Prop :=
  ∀ a : ℕ → ℚ, (Set.range a).Finite → (∀ n, ∃ z : ℤ, a n = z) →
    (∃ᶠ n in atTop, a n ≠ 0) → exponent (series A a) = growth a

theorem clear_denominators {ι : Type*} {a : ι → ℚ} (h : (Set.range a).Finite) :
    ∃ d : ℚ, d ≠ 0 ∧ ∀ n, ∃ z : ℤ, d * a n = z := by
  classical
  let D := ∏ q ∈ h.toFinset, q.den
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun q _ => q.den_pos.ne'
  refine ⟨D, by exact_mod_cast hd, fun n => ?_⟩
  obtain ⟨m, hm⟩ : (a n).den ∣ D :=
    dvd_prod_of_mem Rat.den (h.mem_toFinset.mpr (Set.mem_range_self n))
  refine ⟨(m : ℤ) * (a n).num, ?_⟩
  rw [hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm, ← mul_assoc,
    Rat.mul_den_eq_num, mul_comm]

theorem growth_scale {d : ℚ} (hd : d ≠ 0) (a : ℕ → ℚ) :
    growth (fun n => d * a n) = growth a := by
  simp only [growth, ratio, mass, mul_eq_zero, hd, false_or]

theorem B6.rational (h : B6 A) {a : ℕ → ℚ} (hfin : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) : exponent (series A a) = growth a := by
  obtain ⟨d, hd, hz⟩ := clear_denominators hfin
  have hf : (Set.range fun n => d * a n).Finite :=
    (hfin.image (d * ·)).subset (by rintro _ ⟨n, rfl⟩; exact ⟨a n, ⟨n, rfl⟩, rfl⟩)
  have he := h _ hf hz (ha.mono fun _ hn => mul_ne_zero hd hn)
  rw [growth_scale hd] at he
  simpa only [series, Rat.cast_mul, mul_assoc, tsum_mul_left, exponent_rat_mul hd] using he

theorem B6.classify (h : B6 A) (hA : 1 < A) (e : Listing) {x : Fin r → Path}
    (hx : Function.Injective x) {c : Fin r → ℚ} (hc : c ≠ 0) :
    exponent (∑ i, (c i : ℝ) * point A e (x i)) = prediction 6 c := by
  have hf : (Set.range (coeff e x c)).Finite :=
    (Set.finite_range (signed c)).subset (by
      rintro _ ⟨n, rfl⟩
      exact ⟨row e x n, rfl⟩)
  rw [← series_coeff hA, h.rational hf (coeff_frequent e hx hc), growth_coeff e hx hc]

end

end CantorSpectrum
