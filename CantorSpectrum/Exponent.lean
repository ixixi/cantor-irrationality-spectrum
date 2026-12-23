module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The reduced-fraction convention and its connection with mathlib's LiouvilleWith. -/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace CantorSpectrum

def approximants (x p : ℝ) : Set ℚ :=
  {q | 0 < |x - q| ∧ |x - q| < (q.den : ℝ) ^ (-p)}

noncomputable def exponent (x : ℝ) : ℝ≥0∞ :=
  ⨆ p : ℝ, ⨆ _ : (approximants x p).Infinite, ENNReal.ofReal p

variable {x p : ℝ}

theorem unbounded_den_iff (hp : 0 ≤ p) :
    (approximants x p).Infinite ↔ ∀ B : ℕ, ∃ q ∈ approximants x p, B < q.den := by
  constructor
  · intro h B
    by_contra! hB
    obtain ⟨M, hM⟩ := exists_nat_gt ((|x| + 1) * B)
    apply h
    apply (((Set.finite_Icc (-(M : ℤ)) M).prod (Set.finite_Iic B)).image
      (fun v : ℤ × ℕ => (v.1 : ℚ) / v.2)).subset
    intro q hq
    refine ⟨(q.num, q.den), ⟨?_, hB q hq⟩, Rat.num_div_den q⟩
    have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    have he : |x - q| < 1 := hq.2.trans_le (by
      simpa using Real.rpow_le_rpow_of_exponent_le hd (neg_nonpos.mpr hp))
    have hq' : |(q : ℝ)| ≤ |x| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (q : ℝ) x, abs_sub_comm x (q : ℝ)]
    have hnum : |(q.num : ℝ)| ≤ M := by
      calc
        _ = |(q : ℝ)| * q.den := by
          rw [Rat.cast_def, abs_div, Nat.abs_cast, div_mul_cancel₀ _ (by linarith)]
        _ ≤ (|x| + 1) * B := by gcongr; exact hB q hq
        _ ≤ _ := hM.le
    exact Set.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hnum : |q.num| ≤ (M : ℤ)))
  · intro h hf
    obtain ⟨B, hB⟩ := (hf.image Rat.den).bddAbove
    obtain ⟨q, hq, hgt⟩ := h B
    exact hgt.not_ge (hB (Set.mem_image_of_mem _ hq))

private theorem toLiouville (hp : 0 ≤ p) (h : (approximants x p).Infinite) :
    LiouvilleWith p x := by
  refine ⟨1, frequently_atTop.mpr fun B => ?_⟩
  obtain ⟨q, hq, hB⟩ := (unbounded_den_iff hp).mp h B
  refine ⟨q.den, hB.le, q.num, ?_, ?_⟩
  · rw [← Rat.cast_def]
    exact sub_ne_zero.mp (abs_pos.mp hq.1)
  · rw [← Rat.cast_def, one_div, ← Real.rpow_neg (by positivity)]
    exact hq.2

private theorem fromLiouville {s : ℝ} (hs : 0 < s) (hsp : s < p) (h : LiouvilleWith p x) :
    (approximants x s).Infinite := by
  have hf := (eventually_gt_atTop 0).and_frequently (h.frequently_lt_rpow_neg hsp)
  have make : ∀ (n : ℕ), 0 < n → ∀ m : ℤ, x ≠ m / (n : ℝ) →
      |x - m / (n : ℝ)| < (n : ℝ) ^ (-s) → (m : ℚ) / n ∈ approximants x s := by
    intro n hn m hx hlt
    have hd : ((m : ℚ) / n).den ≤ n := by
      have hdvd : (((m : ℚ) / n).den : ℤ) ∣ (n : ℤ) := by
        simpa [← Rat.intCast_div_eq_divInt] using Rat.den_dvd m n
      exact_mod_cast Int.le_of_dvd (by exact_mod_cast hn : (0 : ℤ) < n) hdvd
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr (by simpa using hx)), ?_⟩
    apply lt_of_lt_of_le _ (Real.rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr (Rat.den_pos _)) (Nat.cast_le.mpr hd) (neg_nonpos.mpr hs.le))
    simpa using hlt
  intro fin
  obtain ⟨n, hn, m, hx, hlt⟩ := hf.exists
  obtain ⟨q, hq, hmin⟩ := Set.exists_min_image _ (fun q : ℚ => |x - q|) fin
    ⟨_, make n hn m hx hlt⟩
  have ht := (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk, hk', b, hb, he⟩ := ((ht.eventually (gt_mem_nhds hq.1)).and_frequently hf).exists
  have hle := hmin _ (make k hk' b hb he)
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at hle
  exact hk.not_ge (hle.trans he.le)

theorem exponent_eq (x : ℝ) :
    exponent x = ⨆ p : ℝ, ⨆ _ : LiouvilleWith p x, ENNReal.ofReal p := by
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun h => ?_
    by_cases hp : 0 ≤ p
    · exact le_iSup₂_of_le p (toLiouville hp h) le_rfl
    · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hp)]
  · refine iSup_le fun p => iSup_le fun h => ?_
    by_contra! he
    obtain ⟨s, _, hs, hsp⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
    have hs' := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hs)
    have hlt : s < p := by
      simpa [ENNReal.toReal_ofReal hs'.le] using
        (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top).mp hsp
    exact hs.not_ge (le_iSup₂_of_le s (fromLiouville hs' hlt h) le_rfl)

theorem exponent_rat_mul {q : ℚ} (hq : q ≠ 0) (x : ℝ) :
    exponent (q * x) = exponent x := by
  simp only [exponent_eq, LiouvilleWith.rat_mul_iff hq]

theorem two_le_exponent (hx : Irrational x) : 2 ≤ exponent x := by
  have hi : (approximants x 2).Infinite := by
    apply (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx).mono
    intro q hq
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr (hx.ne_rat q)), ?_⟩
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← one_div]
    exact hq
  rw [← ENNReal.ofReal_ofNat 2]
  exact le_iSup₂_of_le 2 hi le_rfl

end CantorSpectrum
