module

public import CantorSpectrum.Correction
public import Mathlib.Data.Finsupp.Encodable

/-! Avoiding polynomial relations by a common random translation.
A bad sample specifies a polynomial root along the diagonal. Within a
countable collection of local bounds at such roots, two samples with
identical correction prefixes have very close unsigned sums. -/

@[expose] public section
noncomputable section

open Filter Finset MvPolynomial MeasureTheory
open scoped Topology ENNReal

namespace CantorSpectrum.Random
open Windows ReciprocalFloorSeries.Family

variable {τ : ℝ} {N r : ℕ} {e : Listing} {b b' : Path}

/-- Local vanishing order at the origin, avoiding root multiplicity conventions. -/
private theorem local_power (n : ℕ) (c : ℕ → ℝ)
    (h : ∃ t : ℝ, ∑ i ∈ range n, c i * t ^ i ≠ 0) :
    ∃ d K : ℕ, ∀ᶠ s : ℝ in 𝓝 0,
      |s| ^ d ≤ K * |∑ i ∈ range n, c i * s ^ i| := by
  induction n generalizing c with
  | zero => simp at h
  | succ n ih =>
    have split_sum (s : ℝ) : ∑ i ∈ range (n+1), c i * s ^ i =
        (∑ i ∈ range n, c (i+1) * s ^ i) * s + c 0 := by
      rw [sum_range_succ', sum_mul]
      simp [pow_succ, mul_assoc]
    by_cases hz : c 0 = 0
    · obtain ⟨t,ht⟩ := h
      rw [split_sum, hz, add_zero] at ht
      obtain ⟨d,K,hK⟩ := ih (fun i => c (i+1)) ⟨t,left_ne_zero_of_mul ht⟩
      refine ⟨d+1,K,?_⟩
      filter_upwards [hK] with s hs
      rw [split_sum, hz, add_zero, abs_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    · obtain ⟨K,hK⟩ := exists_nat_gt (1 / |c 0|)
      have hk := (div_lt_iff₀ (abs_pos.mpr hz)).mp hK
      let f (s : ℝ) := (K : ℝ) * |∑ i ∈ range (n+1), c i * s ^ i|
      have hf : Continuous f := by
        unfold f
        exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
          continuous_const.mul (continuous_id.pow i)).abs
      have hv : 1 < f 0 := by simpa [f,split_sum] using hk
      exact ⟨0,K,by simpa only [pow_zero] using
        ((hf.continuousAt (x := 0)).eventually (lt_mem_nhds hv)).mono fun _ hs => le_of_lt hs⟩

def Chart (P : MvPolynomial (Fin r) ℚ) (d K l : ℕ) (y : Fin r → ℝ) : Prop :=
  aeval y P = 0 ∧ ∀ s : ℝ, |s| ≤ 2 / (2 : ℝ) ^ l →
    |s| ^ d ≤ K * |aeval (fun i => y i + s) P|

theorem chart_of_root (P : MvPolynomial (Fin r) ℚ) (y : Fin r → ℝ)
    (hy : aeval y P = 0) (ht : ∃ t : ℝ, aeval (fun i => y i + t) P ≠ 0) :
    ∃ d K l : ℕ, Chart P d K l y := by
  obtain ⟨n,c,hc⟩ := line_expansion P (fun _ => 1)
  simp only [Rat.cast_one,mul_one] at hc
  obtain ⟨d,K,hK⟩ := local_power n (fun i => aeval y (c i)) (by simpa only [hc] using ht)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hK
  have hu := tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)) (a := (2:ℝ))
  obtain ⟨l,hl⟩ := (hu.eventually (gt_mem_nhds hδ)).exists
  refine ⟨d,K,l,hy,fun s hs => ?_⟩
  rw [hc]
  exact h (by simpa [Real.dist_eq] using hs.trans_lt hl)

private theorem same_bits {k : ℕ} (h : takeBits k b = takeBits k b') :
    prefixValue (bit b) k = prefixValue (bit b') k := by
  apply sum_congr rfl
  intro i hi
  have he : b i = b' i := congrFun h ⟨i,mem_range.mp hi⟩
  simp only [bit,he]

private theorem unsigned_close {k : ℕ} (h : takeBits k b = takeBits k b') :
    |binary (bit b') - binary (bit b)| ≤ 2 / 2 ^ k := by
  have hb : |binary (bit b) - prefixValue (bit b) k| ≤ 1 / 2 ^ k :=
    binary_error (bit_bound b) k
  have hb' : |binary (bit b') - prefixValue (bit b') k| ≤ 1 / 2 ^ k :=
    binary_error (bit_bound b') k
  rw [same_bits h,abs_sub_comm] at hb
  exact (abs_sub_le _ _ _).trans ((add_le_add hb' hb).trans_eq (by ring))

/-- Binary prefix numerators are injective, including leading zeroes. -/
theorem takeBits_of_eq {k : ℕ} (h : prefixValue (bit b) k = prefixValue (bit b') k) :
    takeBits k b = takeBits k b' := by
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    obtain ⟨p,hp⟩ := prefix_grid (bit b) k
    obtain ⟨q,hq⟩ := prefix_grid (bit b') k
    have hs (a : Path) : prefixValue (bit a) (k+1) * 2 ^ (k+1) =
        prefixValue (bit a) k * 2 ^ k * 2 + bit a k := by
      rw [prefixValue, prefixValue, sum_range_succ, add_mul, div_mul_cancel₀ _ (by positivity),
        pow_succ,mul_assoc]
    have ht := congrArg (fun u : ℝ => u * 2 ^ (k+1)) h
    simp only [hs,hp,hq] at ht
    have he : p * 2 + bit b k = q * 2 + bit b' k := by exact_mod_cast ht
    have hlast : b k = b' k ∧ p = q := by
      unfold bit at he
      cases hb : b k <;> cases hb' : b' k <;> simp [hb,hb'] at he ⊢ <;> omega
    have hu := ih (mul_right_cancel₀ (by positivity : (2:ℝ)^k ≠ 0)
      (hp.trans ((congrArg Int.cast hlast.2).trans hq.symm)))
    funext i
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi|hi
    · exact congrFun hu ⟨i.val,hi⟩
    · simp [takeBits,hi,hlast.1]

/-- Fixing two final digits separates distinct dyadic prefixes by four grid steps. -/
private theorem takeBits_of_close {k : ℕ} (h : |binary (bit b') - binary (bit b)| <
    1 / 2 ^ (k+2)) (h₀ : b k = b' k) (h₁ : b (k+1) = b' (k+1)) :
    takeBits (k+2) b = takeBits (k+2) b' := by
  have hb : |binary (bit b) - prefixValue (bit b) (k+2)| ≤ 1 / 2 ^ (k+2) :=
    binary_error (bit_bound b) _
  have hb' : |binary (bit b') - prefixValue (bit b') (k+2)| ≤ 1 / 2 ^ (k+2) :=
    binary_error (bit_bound b') _
  have hp : |prefixValue (bit b) (k+2) - prefixValue (bit b') (k+2)| < 1 / 2^k := by
    rw [abs_sub_comm] at h hb
    apply lt_of_le_of_lt (abs_sub_le _ (binary (bit b)) _)
    apply lt_of_le_of_lt (add_le_add hb (abs_sub_le _ (binary (bit b')) _))
    apply lt_of_lt_of_le (add_lt_add_right (add_lt_add_of_lt_of_le h hb') _)
    rw [pow_add]
    field_simp
    norm_num
  obtain ⟨p,hp₁⟩ := prefix_grid (bit b) k
  obtain ⟨q,hp₂⟩ := prefix_grid (bit b') k
  have he : prefixValue (bit b) (k+2) - prefixValue (bit b') (k+2) =
      prefixValue (bit b) k - prefixValue (bit b') k := by
    simp [prefixValue, sum_range_succ, bit, h₀, h₁]
  rw [he, lt_div_iff₀ (by positivity)] at hp
  have hdiff : |((p-q : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub,← hp₁,← hp₂,← sub_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^k)]
    exact hp
  have hz : p - q = 0 := by
    by_contra hn
    exact hdiff.not_ge (by exact_mod_cast Int.one_le_abs hn)
  have hu : prefixValue (bit b) k = prefixValue (bit b') k := by
    apply mul_right_cancel₀ (by positivity : (2:ℝ)^k ≠ 0)
    rw [hp₁,hp₂,sub_eq_zero.mp hz]
  exact takeBits_of_eq (sub_eq_zero.mp (he.trans (sub_eq_zero.mpr hu)))


def rare (τ : ℝ) (N : ℕ) (P : MvPolynomial (Fin r) ℚ)
    (d K l : ℕ) : Set Path :=
  {b | ∃ (σ : ℝ) (e : Listing) (x : Fin r → Path),
    (2 ≤ σ ∧ σ ≤ τ) ∧ Chart P d K l (point σ N e b ∘ x)}

private theorem gap_uniform (hτ : 2 ≤ τ) (hN : τ + 2 < N) {σ : ℝ} (hs : 2 ≤ σ ∧ σ ≤ τ)
    (e : Listing) (b w : Path) (t : ℕ) :
    |corr σ N e b w - prefixValue (corrDigit σ N e b w) (stop τ N t)| ≤
      2 / 2 ^ start N (t+1) := by
  have hl : stop σ N t ≤ stop τ N t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hs.2 (by positivity))
  have he : prefixValue (corrDigit σ N e b w) (stop σ N t) =
      prefixValue (corrDigit σ N e b w) (stop τ N t) := by
    apply sum_subset (range_mono hl)
    intro i hi hi'
    have hz : ¬NegAt σ N e i w := fun ⟨s,hs',_⟩ =>
      between hs.1 (by linarith [hs.2] : σ + 2 < N) (le_of_not_gt (mt mem_range.mpr hi'))
        ((mem_range.mp hi).trans (stop_lt hτ hN t)) s hs'
    simp [corrDigit, bit, activeBits, hz]
  rw [← he]
  exact corr_gap hs.1 (by linarith [hs.2]) _ _ _ _

private theorem corr_close (hτ : 2 ≤ τ) (hN : τ + 2 < N) {σ σ' : ℝ} {e' : Listing}
    (hs : 2 ≤ σ ∧ σ ≤ τ) (hs' : 2 ≤ σ' ∧ σ' ≤ τ) {w w' : Path} {t : ℕ}
    (ha : takeBits (stop τ N t) (activeBits σ N e b w) =
      takeBits (stop τ N t) (activeBits σ' N e' b' w')) :
    |corr σ N e b w - corr σ' N e' b' w'| ≤ 4 / (2:ℝ) ^ start N (t+1) := by
  have h₁ := gap_uniform hτ hN hs e b w t
  have h₂ := gap_uniform hτ hN hs' e' b' w' t
  have he : prefixValue (corrDigit σ N e b w) (stop τ N t) =
      prefixValue (corrDigit σ' N e' b' w') (stop τ N t) := by
    apply sum_congr rfl
    intro j hj
    have he : activeBits σ N e b w j = activeBits σ' N e' b' w' j :=
      congrFun ha ⟨j,mem_range.mp hj⟩
    simp only [corrDigit,bit,he]
  rw [he] at h₁
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem chart_close (hτ : 2 ≤ τ) (hN : τ + 2 < N)
    (P : MvPolynomial (Fin r) ℚ) (d K l : ℕ) :
    ∀ᶠ t in atTop, ∀ (σ σ' : ℝ) (e e' : Listing) (b b' : Path) (x x' : Fin r → Path),
      (2 ≤ σ ∧ σ ≤ τ) → (2 ≤ σ' ∧ σ' ≤ τ) →
      Chart P d K l (point σ N e b ∘ x) → Chart P d K l (point σ' N e' b' ∘ x') →
      takeBits l b = takeBits l b' →
      (∀ i, takeBits (stop τ N t) (activeBits σ N e b (x i)) =
        takeBits (stop τ N t) (activeBits σ' N e' b' (x' i))) →
      |binary (bit b') - binary (bit b)| < 1 / 2 ^ (stop τ N t * (r+2) + 2) := by
  obtain ⟨B,hB,_,hlip⟩ := polynomial_lip P 4 (by norm_num)
  filter_upwards [gap_dominates hτ hN (K * B * 4 * 2 ^ (2*d)) ((r+2)*d)]
    with t ht σ σ' e e' b b' x x' hσ hσ' hx hx' hl ha
  let s := binary (bit b') - binary (bit b)
  let y (i) := point σ N e b (x i) + s
  let z := point σ' N e' b' ∘ x'
  have hab (α : ℝ) (f : Listing) (a w : Path) : |point α N f a w| ≤ 1 := by
    simpa [point] using binary_error (digit_bound f a α N w) 0
  have hs : |s| ≤ 2 / 2 ^ l := unsigned_close hl
  have hs' : |s| ≤ 2 := hs.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have hy (i) : |y i| ≤ 4 :=
    (abs_add_le _ _).trans ((add_le_add (hab _ _ _ _) hs').trans (by norm_num))
  have hz (i) : |z i| ≤ 4 := (hab _ _ _ _).trans (by norm_num)
  have he (i) : |y i - z i| ≤ 4 / (2:ℝ) ^ start N (t+1) := by
    have he' : y i - z i = corr σ N e b (x i) - corr σ' N e' b' (x' i) := by
      simp only [y,z,s,Function.comp_apply,point_eq]
      ring
    rw [he']
    exact corr_close hτ hN hσ hσ' (ha i)
  have hp := hlip y z _ (by positivity) hy hz he
  rw [show aeval z P = 0 from hx'.1, sub_zero] at hp
  have hu := (hx.2 s hs).trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K))
  by_contra! hn
  have hh := (pow_le_pow_left₀ (by positivity) hn d).trans hu
  rw [div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,← pow_mul,add_mul,pow_add] at hh
  apply ht.not_ge
  rw [← mul_assoc (stop τ N t) (r+2) d]
  convert hh using 1
  ring

private theorem rare_count (hτ : 2 ≤ τ) (hN : τ + 2 < N)
    (P : MvPolynomial (Fin r) ℚ) (d K l : ℕ) :
    ∀ᶠ t in atTop, let L := stop τ N t
                    let k := L * (r+2)
                    (takeBits (k+2) '' rare τ N P d K l).ncard ≤ 2^(l+2+L*r) := by
  classical
  filter_upwards [chart_close hτ hN P d K l] with t ht
  let L := stop τ N t
  let k := L * (r+2)
  let S := takeBits (k+2) '' rare τ N P d K l
  have h (a : S) : ∃ (b : Path) (σ : ℝ) (e : Listing) (x : Fin r → Path), takeBits (k+2) b = a.val ∧
      (2 ≤ σ ∧ σ ≤ τ) ∧ Chart P d K l (point σ N e b ∘ x) := by
    obtain ⟨b,⟨σ,e,x,hx⟩,he⟩ := a.property
    exact ⟨b,σ,e,x,he,hx⟩
  choose b σ e x hb hσ hx using h
  let f (a : S) : (Fin l → Bool) × Bool × Bool × (Fin r → Fin L → Bool) :=
    (takeBits l (b a),b a k,b a (k+1),fun i => takeBits L (activeBits (σ a) N (e a) (b a) (x a i)))
  have hi : Function.Injective f := by
    intro a a' he
    simp only [f,Prod.mk.injEq] at he
    have hs := ht _ _ _ _ _ _ _ _ (hσ a) (hσ a') (hx a) (hx a') he.1 (congrFun he.2.2.2)
    exact Subtype.ext ((hb a).symm.trans ((takeBits_of_close hs he.2.1 he.2.2.1).trans (hb a')))
  change S.ncard ≤ 2^(l+2+L*r)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  apply (Fintype.card_le_of_injective f hi).trans
  simp [pow_add,pow_mul,mul_assoc]
  omega


/-- The witnesses in `rare` range over all exponents up to τ, listings and paths.
The only countable intersections are over degrees, bounds and polynomials. -/
theorem rare_null (hτ : 2 ≤ τ) (hN : τ + 2 < N)
    (P : MvPolynomial (Fin r) ℚ) (d K l : ℕ) :
    fairBits (rare τ N P d K l) = 0 := by
  apply le_antisymm _ bot_le
  have hu := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)).comp (stop_top hτ hN)
  apply ge_of_tendsto hu
  filter_upwards [rare_count hτ hN P d K l,(stop_top hτ hN).eventually (eventually_ge_atTop l)]
    with t ht hl
  let L := stop τ N t
  let k := L * (r+2)
  apply (prefix_measure_le fairBits (k+2) _ (fairBits_prefix _)).trans
  have hpow : l+2+L*r ≤ L*r+L+2 := by change l ≤ L at hl; omega
  have hc : (takeBits (k+2) '' rare τ N P d K l).ncard ≤ 2^(L*r+L+2) :=
    ht.trans (Nat.pow_le_pow_right (by decide) hpow)
  apply (mul_le_mul_left (show ((takeBits (k+2) '' rare τ N P d K l).ncard : ℝ≥0∞)
    ≤ 2^(L*r+L+2) by exact_mod_cast hc) _).trans
  change (2:ℝ≥0∞) ^ (L*r+L+2) * ((2:ℝ≥0∞) ^ (k+2))⁻¹ ≤ (2⁻¹:ℝ≥0∞) ^ L
  rw [show k+2 = (L*r+L+2)+L by unfold k; ring, pow_add (2:ℝ≥0∞) (L*r+L+2) L, ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul, ENNReal.inv_pow]

theorem ae_independent_upto (hτ : 2 ≤ τ) (hN : τ + 2 < N) :
    ∀ᵐ b ∂fairBits, ∀ σ : ℝ, 2 ≤ σ → σ ≤ τ → ∀ (e : Listing), AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun w => (point σ N e b w : ℂ)) := by
  have (s : ℕ) : Countable (MvPolynomial (Fin s) ℚ) := AddMonoidAlgebra.coeff_injective.countable
  have hall : ∀ᵐ b ∂fairBits, ∀ (r : ℕ) (P : MvPolynomial (Fin r) ℚ)
      (d K l : ℕ), b ∉ rare τ N P d K l := by
    refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun P => ae_all_iff.mpr fun d =>
      ae_all_iff.mpr fun K => ae_all_iff.mpr fun l => ?_
    simpa [ae_iff] using rare_null hτ hN P d K l
  filter_upwards [hall, ae_window_hit (by norm_num : (2:ℝ) ≤ 2)
    (by linarith : (2:ℝ)+2 < N)] with b hb hhit σ hσ hs e
  have hinc : ∀ᶠ t in atTop, 0 < increment σ N b t := by
    filter_upwards [hhit] with t ht
    obtain ⟨i,hi,hb'⟩ := ht
    have hl : stop 2 N t ≤ stop σ N t :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hσ (by positivity))
    apply sum_pos'
    · intro j _
      split <;> positivity
    exact ⟨i,mem_Ico.mpr ⟨hi.1,hi.2.trans_le hl⟩,by rw [ite_eq_left hb']; positivity⟩
  have hfin (r : ℕ) (x : Fin r → Path) (hx : Function.Injective x) :
      AlgebraicIndependent ℚ (point σ N e b ∘ x) := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hn
    have hu : aeval (corr σ N e b ∘ x) P ≠ 0 :=
      fun h => hn ((algebraicIndependent_iff.mp (corr_independent hσ (by linarith : σ + 2 < N) e hinc hx)) P h)
    have he : ∃ t : ℝ, aeval (fun i => (point σ N e b ∘ x) i + t) P ≠ 0 := by
      refine ⟨-binary (bit b),?_⟩
      simpa [Function.comp_def,point_eq,add_right_comm] using hu
    obtain ⟨d,K,l,hchart⟩ := chart_of_root P _ hP he
    exact hb r P d K l ⟨σ,e,x,⟨hσ,hs⟩,hchart⟩
  have hi : AlgebraicIndependent ℚ (point σ N e b) := by
    apply algebraicIndependent_of_finite_type
    intro s hs
    let := hs.fintype
    let f := Fintype.equivFin s
    have hh := hfin _ (fun i => (f.symm i).val) (Subtype.val_injective.comp f.symm.injective)
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using hh.comp f f.injective
  exact (hi.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) (FaithfulSMul.algebraMap_injective ℝ ℂ)
    ).extendScalars (algebraicClosure ℚ ℂ)

theorem ae_independent (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing) :
    ∀ᵐ b ∂fairBits, AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun w => (point τ N e b w : ℂ)) := by
  filter_upwards [ae_independent_upto hτ hN] with b hb
  exact hb τ hτ le_rfl e

/-- General existence now reduces solely to the finite rational-approximation test. -/
theorem exists_of_counts (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing)
    (hs : SummableTests fairBits τ N e) : ∃ K : Set ℝ, Spectrum (ENNReal.ofReal τ) K :=
  exists_of_estimates hτ hN (ae_independent hτ hN e) hs

end CantorSpectrum.Random
