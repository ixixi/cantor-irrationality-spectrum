module

public import CantorSpectrum.FairBits
public import ReciprocalFloorSeries.Stability

/-! The sparse corrections in the common-bit construction. -/

@[expose] public section
noncomputable section

open Filter Finset MvPolynomial
open scoped Topology

namespace CantorSpectrum.Random
open Windows ReciprocalFloorSeries.Family

variable {τ : ℝ} {N r : ℕ} {e : Listing} {b : Path}

def prefixValue (d : ℕ → ℤ) (l : ℕ) : ℝ :=
  ∑ i ∈ range l, (d i : ℝ) / 2 ^ (i+1)

theorem prefix_grid (d : ℕ → ℤ) (l : ℕ) : ∃ p : ℤ, prefixValue d l * 2 ^ l = p := by
  refine ⟨∑ i ∈ range l, d i * 2 ^ (l - (i+1)), ?_⟩
  unfold prefixValue
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [pow_sub₀ _ (by norm_num) (mem_range.mp hi), div_eq_mul_inv]
  ac_rfl

def bit (b : Path) (i : ℕ) : ℤ := if b i then 1 else 0

theorem bit_bound (b : Path) (i : ℕ) : |(bit b i : ℝ)| ≤ 1 := by
  unfold bit
  split <;> norm_num

open Classical in
def activeBits (τ : ℝ) (N : ℕ) (e : Listing) (b w : Path) (i : ℕ) : Bool :=
  if NegAt τ N e i w then b i else false

def corrDigit (τ : ℝ) (N : ℕ) (e : Listing) (b w : Path) (i : ℕ) : ℤ :=
  -2 * bit (activeBits τ N e b w) i

def corr (τ : ℝ) (N : ℕ) (e : Listing) (b w : Path) : ℝ :=
  binary (corrDigit τ N e b w)

theorem corr_bound (τ : ℝ) (N : ℕ) (e : Listing) (b w : Path) (i : ℕ) :
    |(corrDigit τ N e b w i : ℝ)| ≤ 2 := by
  simp only [corrDigit, Int.cast_mul, abs_mul]
  norm_num
  exact bit_bound _ _

theorem point_eq (τ : ℝ) (N : ℕ) (e : Listing) (b w : Path) :
    point τ N e b w = binary (bit b) + corr τ N e b w := by
  unfold point corr binary
  rw [← (binary_summable (bit_bound b)).tsum_add (binary_summable (corr_bound τ N e b w))]
  apply tsum_congr
  intro i
  by_cases h : NegAt τ N e i w <;> cases hb : b i <;>
    norm_num [digit, corrDigit, bit, activeBits, h, hb]
  ring

theorem corr_gap (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing) (b w : Path) (t : ℕ) :
    |corr τ N e b w - prefixValue (corrDigit τ N e b w) (stop τ N t)| ≤
      2 / 2 ^ start N (t+1) := by
  have he : prefixValue (corrDigit τ N e b w) (start N (t+1)) =
      prefixValue (corrDigit τ N e b w) (stop τ N t) := by
    symm
    apply sum_subset (range_mono (stop_lt hτ hN t).le)
    intro i hi hi'
    have hz : ¬NegAt τ N e i w := fun ⟨s,hs,_⟩ =>
      between hτ hN (le_of_not_gt (mt mem_range.mpr hi')) (mem_range.mp hi) s hs
    simp [corrDigit, bit, activeBits, hz]
  rw [← he]
  exact binary_error (corr_bound τ N e b w) _

/-- A polynomial on a bounded box is Lipschitz in the maximum norm. -/
theorem polynomial_lip (P : MvPolynomial (Fin r) ℚ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x : Fin r → ℝ, (∀ i, |x i| ≤ R) → |aeval x P| ≤ B) ∧
      ∀ (x y : Fin r → ℝ) (δ : ℝ), 0 ≤ δ →
        (∀ i, |x i| ≤ R) → (∀ i, |y i| ≤ R) → (∀ i, |x i - y i| ≤ δ) →
        |aeval x P - aeval y P| ≤ B * δ := by
  induction P using MvPolynomial.induction_on with
  | C d =>
    refine ⟨|(d : ℝ)|, abs_nonneg _, by simp, ?_⟩
    intro x y δ hδ _ _ _
    simp only [aeval_C, sub_self, abs_zero]
    positivity
  | add P Q hp hq =>
    obtain ⟨B,hB,hb,hp⟩ := hp
    obtain ⟨D,hD,hd,hq⟩ := hq
    refine ⟨B+D,by positivity,?_,?_⟩
    · intro x hx
      rw [map_add]
      exact (abs_add_le _ _).trans (add_le_add (hb x hx) (hd x hx))
    intro x y δ hδ hx hy he
    rw [map_add, map_add, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hp x y δ hδ hx hy he) (hq x y δ hδ hx hy he))
  | mul_X P i hp =>
    obtain ⟨B,hB,hb,hp⟩ := hp
    refine ⟨B*R+B,by positivity,?_,?_⟩
    · intro x hx
      rw [map_mul, aeval_X, abs_mul]
      exact (mul_le_mul (hb x hx) (hx i) (abs_nonneg _) hB).trans (le_add_of_nonneg_right hB)
    intro x y δ hδ hx hy he
    rw [map_mul, map_mul, aeval_X, aeval_X,
      show aeval x P * x i - aeval y P * y i =
        (aeval x P - aeval y P) * x i + aeval y P * (x i - y i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, add_mul, mul_right_comm B R]
    exact add_le_add (mul_le_mul (hp x y δ hδ hx hy he) (hx i) (abs_nonneg _) (by positivity))
      (mul_le_mul (hb y hy) (he i) (abs_nonneg _) hB)

/-- A fixed denominator factor clears the rational coefficients. -/
theorem polynomial_grid (P : MvPolynomial (Fin r) ℚ) :
    ∃ D k : ℕ, 0 < D ∧ ∀ (x : Fin r → ℝ) (l : ℕ),
      (∀ i, ∃ p : ℤ, x i * 2 ^ l = p) →
        ∃ p : ℤ, aeval x P * (D * (2 : ℝ) ^ (l*k)) = p := by
  induction P using MvPolynomial.induction_on with
  | C d =>
    refine ⟨d.den, 0, d.den_pos, fun x l _ => ⟨d.num, ?_⟩⟩
    simp only [aeval_C, Nat.mul_zero, pow_zero, mul_one, eq_ratCast]
    exact_mod_cast d.mul_den_eq_num
  | add P Q hp hq =>
    obtain ⟨D,k,hD,hp⟩ := hp
    obtain ⟨E,j,hE,hq⟩ := hq
    refine ⟨D*E,k+j,by positivity,fun x l hx => ?_⟩
    obtain ⟨a,ha⟩ := hp x l hx
    obtain ⟨b,hb⟩ := hq x l hx
    refine ⟨a * E * 2 ^ (l*j) + b * D * 2 ^ (l*k),?_⟩
    rw [map_add, mul_add l, pow_add]
    push_cast
    rw [← ha, ← hb]
    ring
  | mul_X P i hp =>
    obtain ⟨D,k,hD,hp⟩ := hp
    refine ⟨D,k+1,hD,fun x l hx => ?_⟩
    obtain ⟨a,ha⟩ := hp x l hx
    obtain ⟨b,hb⟩ := hx i
    refine ⟨a * b,?_⟩
    rw [map_mul, aeval_X, mul_add l, mul_one, pow_add, Int.cast_mul, ← ha, ← hb]
    ring


theorem stop_top (hτ : 2 ≤ τ) (hN : τ + 2 < N) :
    Tendsto (stop τ N) atTop atTop := by
  have hn : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  exact tendsto_atTop_mono (start_le_stop hτ N) (increasing hn).tendsto_atTop

theorem gap_dominates (hτ : 2 ≤ τ) (hN : τ + 2 < N) (C : ℝ) (k : ℕ) :
    ∀ᶠ t in atTop, C * (2 : ℝ) ^ (stop τ N t * k) < 2 ^ start N (t+1) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (stop_top hτ hN)
  filter_upwards [long_gaps hτ hN (k+1), ht.eventually (eventually_gt_atTop C)] with t hl hb
  apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl)
  rw [mul_add, mul_one, pow_add, mul_comm C]
  exact mul_lt_mul_of_pos_left hb (by positivity)

def truncCorr (τ : ℝ) (N : ℕ) (e : Listing) (b : Path) (x : Fin r → Path) (t : ℕ) (i : Fin r) :
    ℝ := prefixValue (corrDigit τ N e b (x i)) (stop τ N t)

theorem corr_abs (τ : ℝ) (N : ℕ) (e : Listing) (b w : Path) :
    |corr τ N e b w| ≤ 2 := by
  simpa [corr] using binary_error (corr_bound τ N e b w) 0

theorem stable_corr (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing) (b : Path)
    (x : Fin r → Path) (P : MvPolynomial (Fin r) ℚ) (hP : aeval (corr τ N e b ∘ x) P = 0) :
    ∀ᶠ t in atTop, aeval (truncCorr τ N e b x t) P = 0 := by
  obtain ⟨D,k,hD,hgrid⟩ := polynomial_grid P
  obtain ⟨B,hB,_,hlip⟩ := polynomial_lip P 4 (by norm_num)
  filter_upwards [gap_dominates hτ hN (B*2*D) k] with t ht
  let u := truncCorr τ N e b x t
  let v := corr τ N e b ∘ x
  have hv (i) : |v i| ≤ 2 := corr_abs _ _ _ _ _
  have hclose (i) : |v i - u i| ≤ 2 / 2 ^ start N (t+1) := corr_gap hτ hN e b (x i) t
  have hu (i) : |u i| ≤ 4 := by
    have ha := abs_sub_abs_le_abs_sub (u i) (v i)
    rw [abs_sub_comm (u i)] at ha
    have hb := div_le_self (by norm_num : (0:ℝ) ≤ 2)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := start N (t+1)))
    linarith [hv i,hclose i]
  have hp := hlip v u _ (by positivity) (fun i => (hv i).trans (by norm_num)) hu hclose
  change aeval v P = 0 at hP
  rw [hP, zero_sub, abs_neg] at hp
  obtain ⟨p,he⟩ := hgrid u (stop τ N t) (fun i => prefix_grid _ _)
  have hp' : |(p : ℝ)| < 1 := by
    rw [← he, abs_mul, abs_of_pos (by positivity : (0:ℝ) < D * 2 ^ (stop τ N t*k))]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp (by positivity))
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_one (by positivity)]
    simpa only [mul_assoc] using ht
  have hz : p = 0 := by
    by_contra h
    exact hp'.not_ge (by exact_mod_cast Int.one_le_abs h)
  rw [hz, Int.cast_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (by positivity)


/-- Variant of the line division in ReciprocalFloorSeries.Stability, allowing
zero increments at finitely many early stages. -/
private theorem divide_corr {x : Fin r → ℝ} {u : ℕ → Fin r → ℝ} {w : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 0)) (hne : ∀ᶠ n in atTop, w n ≠ 0)
    (h : ∀ P : MvPolynomial (Fin r) ℚ, aeval x P = 0 → ∀ᶠ n in atTop, aeval (u n) P = 0)
    (N : ℕ) (c : ℕ → MvPolynomial (Fin r) ℚ)
    (hz : ∃ᶠ n in atTop, ∑ j ∈ range N, aeval (u n) (c j) * w n ^ j = 0) (s : ℝ) :
    ∑ j ∈ range N, aeval x (c j) * s ^ j = 0 := by
  induction N generalizing c with
  | zero => simp
  | succ N ih =>
    have split_sum (y : Fin r → ℝ) (t : ℝ) :
        ∑ j ∈ range (N+1), aeval y (c j) * t ^ j =
          (∑ j ∈ range N, aeval y (c (j+1)) * t ^ j) * t + aeval y (c 0) := by
      rw [sum_range_succ', sum_mul]
      simp [pow_succ, mul_assoc]
    have ht : Tendsto (fun n => ∑ j ∈ range (N+1), aeval (u n) (c j) * w n ^ j)
        atTop (𝓝 (∑ j ∈ range (N+1), aeval x (c j) * (0:ℝ) ^ j)) :=
      tendsto_finsetSum _ fun i _ => (((continuous_aeval (c i)).tendsto _).comp hu).mul (hw.pow i)
    have hc : aeval x (c 0) = 0 := by
      simpa only [split_sum, mul_zero, zero_add] using
        tendsto_nhds_unique_of_frequently_eq ht tendsto_const_nhds hz
    rw [split_sum, hc, add_zero, ih (fun i => c (i+1)) ?_, zero_mul]
    refine (hz.and_eventually ((h _ hc).and hne)).mono fun n hn => ?_
    have he := hn.1
    rw [split_sum, hn.2.1, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hn.2.2


open Classical in
def corrRow (e : Listing) (x : Fin r → Path) (t : ℕ) (i : Fin r) : ℚ :=
  if Hits e x (t+1) i then -2 else 0

theorem corr_step (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing) (b : Path)
    (x : Fin r → Path) (t : ℕ) :
    truncCorr τ N e b x (t+1) = fun i =>
      truncCorr τ N e b x t i + increment τ N b (t+1) * corrRow e x t i := by
  classical
  funext i
  let d := corrDigit τ N e b (x i)
  have he : prefixValue d (start N (t+1)) = prefixValue d (stop τ N t) := by
    symm
    apply sum_subset (range_mono (stop_lt hτ hN t).le)
    intro j hj hj'
    have hz : ¬NegAt τ N e j (x i) := fun ⟨s,hs,_⟩ =>
      between hτ hN (le_of_not_gt (mt mem_range.mpr hj')) (mem_range.mp hj) s hs
    simp [d, corrDigit, bit, activeBits, hz]
  change prefixValue d _ = prefixValue d _ + _
  rw [← he]
  unfold prefixValue increment
  rw [← sum_range_add_sum_Ico _ (start_le_stop hτ N (t+1)), sum_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hn := neg_iff e hτ hN (t := t+1) (i := j) (mem_Ico.mp hj) (x i)
  by_cases h : Matches (e (t+1)) (x i) <;> cases hb : b j <;>
    norm_num [d, corrDigit, bit, activeBits, hn, corrRow, Hits, h, hb]
  ring

theorem corr_tendsto (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing) (b : Path)
    (x : Fin r → Path) :
    Tendsto (truncCorr τ N e b x) atTop (𝓝 (corr τ N e b ∘ x)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact (binary_summable (corr_bound τ N e b (x i))).hasSum.tendsto_sum_nat.comp (stop_top hτ hN)

theorem increment_tendsto (hτ : 2 ≤ τ) (hN : τ + 2 < N) (b : Path) :
    Tendsto (increment τ N b) atTop (𝓝 0) := by
  have hn : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  have hu := (binary_summable (bit_bound b)).hasSum.tendsto_sum_nat
  have ht := (hu.comp (stop_top hτ hN)).sub (hu.comp (increasing hn).tendsto_atTop)
  rw [sub_self] at ht
  apply ht.congr
  intro t
  simp only [Function.comp_apply, ← sum_range_add_sum_Ico _ (start_le_stop hτ N t),
    add_sub_cancel_left]
  apply sum_congr rfl
  intro i hi
  cases hb : b i <;> simp [bit,hb]

theorem corr_independent (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing)
    (hb : ∀ᶠ t in atTop, 0 < increment τ N b t) {x : Fin r → Path}
    (hx : Function.Injective x) : AlgebraicIndependent ℚ (corr τ N e b ∘ x) := by
  classical
  have hf : (Set.range (corrRow e x)).Finite := by
    let f (p : Fin r → Prop) (i : Fin r) := if p i then (-2:ℚ) else 0
    exact (Set.finite_range f).subset (by rintro _ ⟨n,rfl⟩; exact ⟨Hits e x (n+1),rfl⟩)
  have hd : Detects (corrRow e x) := by
    intro c hc
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    apply frequently_atTop.mpr
    intro m
    obtain ⟨s,hs,hs'⟩ := frequently_atTop.mp (single_hits e hx i) (m+1)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    refine ⟨t,by omega,?_⟩
    simp [corrRow, hs', mul_ite, show c i ≠ 0 from hi]
  apply independent_of_translates hf hd
  intro P hP v hv s
  obtain ⟨l,c,hc⟩ := line_expansion P v
  have he : translate (corr τ N e b ∘ x) v s =
      fun i => (corr τ N e b ∘ x) i + (s : ℝ) * v i := by
    funext i; simp [translate]
  rw [he,hc]
  have hshift := tendsto_add_atTop_nat 1
  apply divide_corr (corr_tendsto hτ hN e b x) ((increment_tendsto hτ hN b).comp hshift)
    (hshift.eventually (hb.mono fun _ h => h.ne')) (stable_corr hτ hN e b x)
  refine (hv.and_eventually (hshift.eventually (stable_corr hτ hN e b x P hP))).mono fun n h => ?_
  rw [← hc, ← h.1]
  simp only [Function.comp_apply]
  rw [← corr_step hτ hN]
  exact h.2


/-- The sparse corrections themselves form an independent family. The
condition on the increments allows arbitrary bits in between the windows. -/
theorem corr_independent_all (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing)
    (hb : ∀ᶠ t in atTop, 0 < increment τ N b t) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun w => (corr τ N e b w : ℂ)) := by
  have hi : AlgebraicIndependent ℚ (corr τ N e b) := by
    apply algebraicIndependent_of_finite_type
    intro s hs
    let := hs.fintype
    let f := Fintype.equivFin s
    have hh := corr_independent hτ hN e hb (x := fun i => (f.symm i).val)
      (Subtype.val_injective.comp f.symm.injective)
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using hh.comp f f.injective
  exact (hi.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) (FaithfulSMul.algebraMap_injective ℝ ℂ)
    ).extendScalars (algebraicClosure ℚ ℂ)

end CantorSpectrum.Random
