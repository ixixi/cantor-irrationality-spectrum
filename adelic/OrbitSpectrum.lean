module

public import CantorSpectrum.FloorFamily
public import FloorAdelic.Realization
public import FloorAdelic.Deletions
public import FloorAdelic.Prefix

/-! Deterministic Cantor sets for the whole finite floor-series spectrum
above two. A prefix match activates all the zero digits of one word. -/

@[expose] public section
noncomputable section
namespace CantorSpectrum.Orbit
open Filter Finset FloorAdelic
open scoped ENNReal Classical

variable {r : ℕ} {t : ℝ} {x : Fin r → Path} {c : Fin r → ℚ} {A : ℚ}

def flip (t : ℝ) (e : Listing) (n : ℕ) (w : Path) : Prop :=
  omitAt t n ∧ Matches (e n.sqrt) w

def value (t : ℝ) (A : ℚ) (e : Listing) (w : Path) :=
  series A fun n => sign (flip t e n w)

def mask (t : ℝ) (e : Listing) (x : Fin r → Path) (n : ℕ) : Fin r → Prop :=
  fun i => flip t e n (x i)

def letters (t : ℝ) (e : Listing) (x : Fin r → Path) (c : Fin r → ℚ) (n : ℕ) :=
  signed c (mask t e x n)

theorem plain (e : Listing) {n : ℕ} (h : ¬ omitAt t n) :
    letters t e x c n = ∑ i, c i :=
  signed_plain c fun _ hi => h hi.1

theorem active (e : Listing) {k j : ℕ} (hj : j < k) (h : omitAt t (cut k + j)) :
    letters t e x c (cut k + j) = signed c (Hits e x k) := by
  have he : (cut k + j).sqrt = k := block_sqrt (by unfold cut; omega)
    (by rw [← cut_add]; omega)
  unfold letters mask Hits
  simp [flip, h, he]

theorem follows (t : ℝ) (e : Listing) (x : Fin r → Path) (hs : (∑ i, c i) ≠ 0) :
    Follows (letters t e x c) t := by
  intro n hn
  by_contra h
  exact hs ((plain e h).symm.trans hn)

theorem frequent (ht : t ≤ 1/3) (e : Listing) (hx : Function.Injective x) (hc : c ≠ 0) :
    ∃ᶠ n in atTop, letters t e x c n ≠ 0 := by
  by_cases hs : (∑ i, c i) = 0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨k,hk,h⟩ := frequently_atTop.mp (single_hits e hx i) (N+1)
    have hj : k-1 < k := by omega
    have ho : omitAt t (cut k + (k-1)) := by
      rw [omit_back t hj, show k - (k-1+1) = 0 by omega]
      exact ht
    refine ⟨_, show N ≤ cut k + (k-1) by unfold cut; omega, ?_⟩
    rw [active e hj ho, signed_single c h, hs]
    simp [show c i ≠ 0 from hi]
  · exact (follows t e x hs).infinite

theorem growth_law (ht0 : 0 < t) (ht : t ∈ cantorSet) (hm : ∀ k : ℕ, t ≤ shift3^[k] t)
    (ht' : t ≤ 1/3) (e : Listing) (hx : Function.Injective x) (hc : c ≠ 0) :
    ReciprocalFloorSeries.growth (letters t e x c) = prediction (ENNReal.ofReal (2/t)) c := by
  have ha := frequent ht' e hx hc
  unfold prediction
  split
  next hs =>
    by_contra h
    obtain ⟨K,hK⟩ := (growth_finite_iff ha).mp h
    obtain ⟨N,hN⟩ := eventually_atTop.mp hK
    let k := K+N+1
    obtain ⟨j,hj,hj',hne⟩ := hN (k^2) (by exact (show N ≤ k by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) k))
    exact hne ((plain e (keep_front t hj (by unfold cut; omega))).trans hs)
  next hs =>
    have h := follows t e x hs
    split
    next he =>
      apply h.growth_eq ht0 ht hm
      exact ((zero_blocks_iff e hx hs).mpr he).mono fun _ hk _ hj ho =>
        (active e hj ho).trans hk
    next he =>
      have hn := mt (zero_blocks_iff e hx hs).mp he
      rw [not_frequently] at hn
      obtain ⟨N,hN⟩ := eventually_atTop.mp hn
      have hcov : Covered (letters t e x c) 1 := by
        filter_upwards [eventually_ge_atTop (N^2)] with n hn'
        refine ⟨n,le_rfl,by omega,?_⟩
        by_cases ho : omitAt t n
        · have hh := hN n.sqrt (Nat.le_sqrt'.mpr hn')
          unfold letters mask
          unfold Hits at hh
          simpa [flip, ho] using hh
        · rwa [plain e ho]
      exact le_antisymm (by have hle := growth_le_of_covered hcov; norm_num at hle; exact hle)
        (ReciprocalFloorSeries.two_le_growth ha)

theorem continuous_value (hA : 1 < A) (t : ℝ) (e : Listing) :
    Continuous (value t A e) := by
  have h (n : ℕ) : Continuous fun w => (sign (flip t e n w) : ℝ) := by
    let f : (Fin ((e n.sqrt).1 + 1) → Bool) → ℝ :=
      fun v => sign (omitAt t n ∧ v = (e n.sqrt).2)
    have hc : Continuous fun w : Path => initial w (e n.sqrt).1 :=
      continuous_pi fun i => continuous_apply i.val
    have hf : Continuous f := continuous_of_discreteTopology
    exact hf.comp hc
  exact continuous_tsum (fun n => (h n).mul continuous_const) (weight_summable hA)
    (fun n _ => (term_norm A n _).le)

theorem series_letters (hA : 1 < A) (t : ℝ) (e : Listing) (x : Fin r → Path) (c : Fin r → ℚ) :
    series A (letters t e x c) = ∑ i, (c i : ℝ) * value t A e (x i) := by
  let f := fun (i : Fin r) (n : ℕ) => (c i : ℝ) * ((sign (flip t e n (x i)) : ℝ) * weight A n)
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
      rw [letters, signed, Rat.cast_sum, sum_mul]
      apply sum_congr rfl
      intro i _
      unfold f mask sign
      split <;> simp_all only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, mul_neg]
    _ = _ := by rw [Summable.tsum_finsetSum hf]; simp only [f, tsum_mul_left, value, series]

theorem independent (A : Base) (ht : t ≤ 1/3) (e : Listing) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun w => (value t A.val e w : ℂ)) := by
  have h := B2_of_prefix_estimate A.property.1
    (prefix_estimate_rat A.property.1 A.property.2)
  apply algebraicIndependent_of_finite_type
  intro s hs
  let := hs.fintype
  let f := Fintype.equivFin s
  let x : Fin (Fintype.card s) → Path := fun i => (f.symm i).val
  have hx : Function.Injective x := Subtype.val_injective.comp f.symm.injective
  have hi := h _ (mask t e x) (fun _ hc => frequent ht e hx hc)
  change AlgebraicIndependent _ (fun i => (value t A.val e (x i) : ℂ)) at hi
  simpa only [Function.comp_def, x, Equiv.symm_apply_apply] using hi.comp f f.injective

/-- The deterministic law at every positive Cantor parameter minimal
along its shift orbit with initial digit zero. -/
theorem explicit (A : Base) (e : Listing) (ht0 : 0 < t) (ht : t ∈ cantorSet)
    (hm : ∀ k : ℕ, t ≤ shift3^[k] t) (ht' : t ≤ 1/3) :
    Spectrum (ENNReal.ofReal (2/t)) (Set.range (value t A.val e)) := by
  apply spectrum_of_paths (continuous_value A.property.1 t e) (independent A ht' e)
  intro r x hx c hc
  have hf : (Set.range (letters t e x c)).Finite :=
    (Set.finite_range (signed c)).subset (by
      rintro _ ⟨n,rfl⟩
      exact ⟨mask t e x n,rfl⟩)
  have ha := frequent ht' e hx hc
  rw [← series_letters A.property.1, CantorSpectrum.exponent_eq]
  exact (FloorAdelic.exponent_eq A.property.1 A.property.2 hf ha).trans <|
    (ReciprocalFloorSeries.growth_eq_subsequence ha).symm.trans (growth_law ht0 ht hm ht' e hx hc)

/-- The attainable finite exponents at least six give deterministic laws
at the same base and with any enumeration of nonempty binary words. -/
theorem attainable (A : Base) (e : Listing) {τ : ℝ} (hτ : 6 ≤ τ)
    (h : ∃ a : ℕ → ℚ, (Set.range a).Finite ∧ (∃ᶠ n in atTop, a n ≠ 0) ∧
      ReciprocalFloorSeries.exponent (ReciprocalFloorSeries.series A.val a) =
        ENNReal.ofReal τ) :
    Spectrum (ENNReal.ofReal τ) (Set.range (value (2/τ) A.val e)) := by
  have hp : 0 < τ := by linarith
  have he : 2 / (2/τ) = τ := by field_simp
  have ht : 0 < 2/τ := by positivity
  have hm := (spectrum_iff A.property.1 A.property.2 ht).mp (by rwa [he])
  have hl : 2/τ ≤ 1/3 := (div_le_iff₀ hp).mpr (by linarith)
  simpa only [he] using explicit A e ht hm.1 hm.2 hl

theorem eight (A : Base) (e : Listing) :
    Spectrum 8 (Set.range (value (1/4) A.val e)) := by
  have hi (n : ℕ) : shift3^[n] (1/4) = 1/4 ∨ shift3^[n] (1/4) = 3/4 := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h|h <;> rw [h] <;> norm_num [shift3,max_def,min_def]
  have hm (n : ℕ) : 1/4 ≤ shift3^[n] (1/4) := by
    rcases hi n with h|h
    · rw [h]
    · rw [h]; norm_num
  convert explicit A e (by norm_num : (0:ℝ) < 1/4) quarter_mem_cantorSet hm
    (by norm_num) using 1; norm_num

theorem powers (A : Base) (e : Listing) {m : ℕ} (hm : 1 ≤ m) :
    Spectrum (ENNReal.ofReal (2 * 3^m)) (Set.range (value (2/(2*3^m)) A.val e)) := by
  refine attainable A e ?_ ⟨deletions Set.univ m, ?_, ?_,
    deletion_exponent A.property.1 A.property.2 Set.infinite_univ m⟩
  · have hh : (3:ℝ)^1 ≤ (3:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  · apply (Set.finite_singleton (1:ℚ)).insert 0 |>.subset
    rintro _ ⟨n,rfl⟩
    unfold deletions
    split <;> simp
  · apply thin_infinite (k := m)
    apply thin_of_dyadic
    intro n hn
    unfold deletions at hn
    split at hn
    · rename_i hh
      exact ⟨hh.choose,hh.choose_spec.2⟩
    · norm_num at hn

end CantorSpectrum.Orbit
