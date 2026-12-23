module

public import CantorSpectrum.FairSpectrum

/-! One shared sequence works simultaneously for every real exponent,
every admissible starting point and every ordering of the words.
Only integer data enter the exceptional sets for the upper bound. -/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal

namespace CantorSpectrum.Random

private theorem obstruction_prob (A n F L m C d : ℕ) {S : ℤ} (hS : S ≠ 0) :
    fairBits (obstruction A n F L m C d S) ≤ (Test.cost C : ℝ≥0∞) * (2⁻¹:ℝ≥0∞)^d := by
  apply (prefix_measure_le fairBits L _ (fairBits_prefix _)).trans
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv (Test.cost C : ℝ≥0∞),
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)),
    mul_right_comm, ENNReal.mul_inv_le_iff (by positivity) (by finiteness)]
  exact_mod_cast obstruction_count A n F L m C d hS

private theorem poly_geometric :
    ∑' d : ℕ, (d:ℝ≥0∞)^5 * (2⁻¹:ℝ≥0∞)^d ≠ ∞ := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 5
    (by norm_num : ‖(2⁻¹:ℝ)‖ < 1)
  have he := ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) h
  have step (d : ℕ) : ENNReal.ofReal ((d:ℝ)^5 * (2⁻¹:ℝ)^d) =
      (d:ℝ≥0∞)^5 * (2⁻¹:ℝ≥0∞)^d := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]
  simp only [step] at he
  rw [← he]
  exact ENNReal.ofReal_ne_top

abbrev Cuts (B : ℕ) := Fin B × Fin B × Fin B × Fin B × Fin B

def possible (C R d : ℕ) (S : ℤ) : Set Path :=
  ⋃ p : Cuts (R*d), obstruction p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 C d S

theorem possible_summable (C R : ℕ) {S : ℤ} (hS : S ≠ 0) :
    ∑' d, fairBits (possible C R d S) ≠ ∞ := by
  have h (d : ℕ) : fairBits (possible C R d S) ≤
      ((R:ℝ≥0∞)^5 * Test.cost C) * ((d:ℝ≥0∞)^5 * (2⁻¹:ℝ≥0∞)^d) := by
    unfold possible
    apply (measure_iUnion_fintype_le _ _).trans
    apply (sum_le_card_nsmul _ _ _ (fun p _ => obstruction_prob _ _ _ _ _ C d hS)).trans
    rw [card_univ,nsmul_eq_mul]
    simp only [Cuts,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    apply le_of_eq
    ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by finiteness) poly_geometric

def AvoidsCuts (b : Path) : Prop :=
  ∀ (C R : ℕ) (S : ℤ), S ≠ 0 → ∀ᶠ d in atTop, b ∉ possible C R d S

theorem ae_avoids_cuts : ∀ᵐ b ∂fairBits, AvoidsCuts b :=
  ae_all_iff.mpr fun C => ae_all_iff.mpr fun R => ae_all_iff.mpr fun S =>
    ae_all_iff.mpr fun hS => ae_eventually_notMem (possible_summable (S := S) C R hS)

variable {b : Path} {τ : ℝ} {N r : ℕ} {c : Fin r → ℤ}

theorem AvoidsCuts.avoids (hb : AvoidsCuts b) (hτ : 2 ≤ τ) (hN : τ + 2 < N)
    (e : Listing) (hc : (∑ i, c i) ≠ 0) (cut : Option ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, b ∉ badPrefix τ N e c cut ε m := by
  obtain ⟨k,R,hk,ht⟩ := prefix_obstruction hτ hN e c cut hε
  have hd : Tendsto (fun m : ℕ => m/k) atTop atTop := by
    refine tendsto_atTop.2 fun l => ?_
    filter_upwards [eventually_ge_atTop (l*k)] with m hm
    exact (Nat.le_div_iff_mul_le hk).mpr hm
  filter_upwards [ht,hd.eventually (hb (amplitude c) R _ hc)] with m hm havoid hbad
  obtain ⟨A,n,F,hA,hn,hf,hml,hL,hs⟩ := hm
  apply havoid
  exact Set.mem_iUnion.mpr ⟨(⟨A,(hA.trans (hn.trans hf)).trans_lt hL⟩,
    ⟨n,(hn.trans hf).trans_lt hL⟩,⟨F,hf.trans_lt hL⟩,⟨_,hL⟩,⟨m,hml.trans_lt hL⟩),hs hbad⟩

theorem AvoidsCuts.upper (hb : AvoidsCuts b) (hτ : 2 ≤ τ) (hN : τ + 2 < N)
    (e : Listing) : UpperEstimates τ e (point τ N e b) := by
  intro r x c hc
  constructor
  · exact avoid_of_prefixes hτ (fun _ hε => hb.avoids hτ hN e hc none hε) x (by simp)
  · intro hf
    obtain ⟨J,hJ⟩ := eventually_atTop.mp hf
    exact avoid_of_prefixes hτ (fun _ hε => hb.avoids hτ hN e hc (some J) hε) x
      (by simpa using hJ)

/-- The order of quantifiers allows all parameters to be chosen after the sample. -/
theorem ae_universal :
    ∀ᵐ b ∂fairBits, ∀ (τ : ℝ), 2 ≤ τ → ∀ N : ℕ, τ + 2 < N → ∀ e : Listing,
      Spectrum (ENNReal.ofReal τ) (Set.range (point τ N e b)) := by
  have h : ∀ᵐ b ∂fairBits, ∀ (T : ℚ) (N : ℕ), (2:ℝ) ≤ T → (T:ℝ)+2 < N →
      ∀ τ : ℝ, 2 ≤ τ → τ ≤ T → ∀ e : Listing,
        AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun w => (point τ N e b w : ℂ)) :=
    ae_all_iff.mpr fun T => ae_all_iff.mpr fun N => ae_all_iff.mpr fun hT =>
      ae_all_iff.mpr fun hN => ae_independent_upto hT hN
  filter_upwards [h,ae_avoids_cuts] with b hi hu τ hτ N hN e
  obtain ⟨T,hT,hT'⟩ := exists_rat_btwn (show τ < (N:ℝ)-2 by linarith)
  exact spectrum hτ hN e b (hi T N (hτ.trans hT.le) (by linarith) τ hτ hT.le e)
    (hu.upper hτ hN e)

theorem universal :
    ∃ b : Path, ∀ (τ : ℝ), 2 ≤ τ → ∀ N : ℕ, τ + 2 < N → ∀ e : Listing,
      Spectrum (ENNReal.ofReal τ) (Set.range (point τ N e b)) :=
  ae_universal.exists

end CantorSpectrum.Random
