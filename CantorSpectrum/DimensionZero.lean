module

public import CantorSpectrum.Exponent
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.PSeries

/-! A set with Liouville differences has Hausdorff dimension zero. -/
@[expose] public noncomputable section
namespace CantorSpectrum
open Set Real Filter MeasureTheory Measure Metric
open scoped ENNReal NNReal Topology

private abbrev GridIndex := (b : ℕ) × Fin (b+1)

private def cover (p : ℝ) (n : ℕ) (i : GridIndex) : Set ℝ :=
  if n ≤ i.1 then eball ((i.2.val : ℝ) / i.1) (.ofReal ((i.1:ℝ) ^ (-p))) else ∅

private theorem cover_le (p : ℝ) (n : ℕ) (i : GridIndex) :
    ediam (cover p n i) ≤ ENNReal.ofReal (2 * (i.1 : ℝ) ^ (-p)) := by
  unfold cover
  split
  · rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact ediam_eball_le
  simp

private theorem unit_cover {x p : ℝ} (hx : Liouville x) (h : x ∈ Ico (0:ℝ) 1)
    (hp : 1 ≤ p) (n : ℕ) : x ∈ ⋃ i, cover p n i := by
  obtain ⟨b,⟨a,_,ha⟩,hb⟩ := (((hx.liouvilleWith (p+1)).frequently_lt_rpow_neg
    (by linarith : p < p+1)).and_eventually (eventually_ge_atTop (max 1 n))).exists
  have hb' : (1:ℝ) ≤ b := Nat.one_le_cast.mpr (le_trans (le_max_left _ _) hb)
  have hb0 : (0:ℝ) < b := zero_lt_one.trans_le hb'
  have h1 : |x - a / b| < 1 / b := by
    rw [one_div,← Real.rpow_neg_one]
    exact ha.trans_le (Real.rpow_le_rpow_of_exponent_le hb' (by linarith))
  rw [sub_div' hb0.ne', abs_div, abs_of_pos hb0, div_lt_div_iff_of_pos_right hb0,
    abs_lt] at h1
  have h2 : (-1:ℝ) < a := by nlinarith [h.1]
  have h3 : (a:ℝ) < b+1 := by nlinarith [h.2]
  have h4 : (-1:ℤ) < a := by exact_mod_cast h2
  have h5 : a < (b:ℤ)+1 := by exact_mod_cast h3
  refine mem_iUnion.mpr ⟨⟨b,⟨a.toNat,by omega⟩⟩,?_⟩
  simp only [cover, ite_eq_left (le_trans (le_max_right _ _) hb), mem_eball, edist_dist,
    Real.dist_eq, ← Int.cast_natCast (R := ℝ) a.toNat, Int.toNat_of_nonneg (show 0 ≤ a by omega)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _ ) |>.mpr ha

private theorem cost {p d : ℝ} (hd : 0 ≤ d) (hp : 2 < p*d) :
    (∑' i : GridIndex, (ENNReal.ofReal (2 * (i.1:ℝ) ^ (-p))) ^ d) ≠ ∞ := by
  let f (n : ℕ) := ((n:ℝ)+1) * (2 * (n:ℝ) ^ (-p)) ^ d
  have hf : Summable f := by
    have h1 : Summable (fun n : ℕ ↦ (n:ℝ) ^ (1 + -p*d)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have h2 : Summable (fun n : ℕ ↦ (n:ℝ) ^ (-p*d)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine ((h1.add h2).mul_left ((2:ℝ)^d)).congr fun n ↦ ?_
    simp only [f, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Real.rpow_mul (Nat.cast_nonneg _)]
    rw [Real.rpow_add' (Nat.cast_nonneg n) (by linarith : 1 + -p*d ≠ 0),Real.rpow_one]
    ring
  have he : (∑' i : GridIndex, (ENNReal.ofReal (2 * (i.1:ℝ) ^ (-p))) ^ d) =
      ENNReal.ofReal (∑' n, f n) := by
    rw [ENNReal.tsum_sigma (fun n (_ : Fin (n+1)) ↦
      (ENNReal.ofReal (2 * (n:ℝ) ^ (-p))) ^ d),
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by unfold f; positivity) hf]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype,Finset.sum_const, ENNReal.ofReal_rpow_of_nonneg (by positivity : (0:ℝ) ≤ 2 * (n:ℝ)^(-p)) hd]
    simp [nsmul_eq_mul, f, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ n+1),
      ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]
  rw [he]
  exact ENNReal.ofReal_ne_top

private theorem dim_unit : dimH {x : ℝ | Liouville x ∧ x ∈ Ico (0:ℝ) 1} = 0 := by
  refine le_antisymm (dimH_le fun d htop ↦ ?_) bot_le
  by_contra! h
  have hd : (0:ℝ) < d := by exact_mod_cast (ENNReal.coe_pos.mp h)
  obtain ⟨p,h1,h2⟩ := exists_gt (max 1 (2 / (d:ℝ))) |>.imp fun _ h ↦ max_lt_iff.mp h
  have hp : 2 < p*d := (div_lt_iff₀ hd).mp h2
  let r := fun n : ℕ ↦ ENNReal.ofReal (2 * (n:ℝ)^(-p))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r,Function.comp_def] using ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop (by linarith : 0 < p)).comp
      tendsto_natCast_atTop_atTop).const_mul (2:ℝ))
  have ht : ∀ᶠ n in atTop, ∀ i : GridIndex, ediam (cover p n i) ≤ r n := by
    filter_upwards [eventually_ge_atTop 1] with n hn i
    by_cases hh : n ≤ i.1
    · refine (cover_le _ _ _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn : (0:ℝ) < n)
        (by exact_mod_cast hh) (by linarith)
    simp [cover,hh]
  have hm := hausdorffMeasure_le_liminf_tsum (d:ℝ)
    {x : ℝ | Liouville x ∧ x ∈ Ico (0:ℝ) 1} r hr (cover p) ht
    (Eventually.of_forall fun n _ hx ↦ unit_cover hx.1 hx.2 h1.le n)
  refine cost hd.le hp (top_unique ?_)
  rw [← htop]
  refine hm.trans (liminf_le_of_le (h := ?_))
  intro y hy
  obtain ⟨n,hn⟩ := hy.exists
  exact hn.trans (ENNReal.tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow (cover_le p n i) hd.le)

theorem dimension_liouville : dimH {x : ℝ | Liouville x} = 0 := by
  let S := {x : ℝ | Liouville x ∧ x ∈ Ico (0:ℝ) 1}
  have hi : {x : ℝ | Liouville x} ⊆ ⋃ n : ℤ, (fun x : ℝ ↦ x + n) '' S := by
    intro x hx
    refine mem_iUnion.mpr ⟨⌊x⌋,x-⌊x⌋,⟨?_,?_,?_⟩,sub_add_cancel _ _⟩
    · exact forall_liouvilleWith_iff.mp fun p ↦ (Liouville.liouvilleWith hx p).sub_int _
    · exact sub_nonneg.mpr (Int.floor_le x)
    · linarith [Int.lt_floor_add_one x]
  refine le_antisymm ((dimH_mono hi).trans ?_) bot_le
  rw [dimH_iUnion]
  exact iSup_le fun n ↦ ((isometry_add_right (n:ℝ)).dimH_image S).le.trans dim_unit.le

theorem dimension_zero_of_differences {K : Set ℝ}
    (h : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → exponent (x-y) = ∞) : dimH K = 0 := by
  obtain hK | ⟨y, hy⟩ := K.eq_empty_or_nonempty
  · simp [hK]
  have hi : K ⊆ {y} ∪ (fun t : ℝ ↦ t + y) '' {x | Liouville x} := by
    intro x hx
    by_cases he : x = y
    · exact Or.inl he
    refine Or.inr ⟨x-y,forall_liouvilleWith_iff.mp fun p ↦ ?_,sub_add_cancel _ _⟩
    have hp : ENNReal.ofReal p < exponent (x-y) := by
      rw [h x hx y hy he]
      exact ENNReal.ofReal_lt_top
    rw [exponent_eq] at hp
    obtain ⟨q,hq⟩ := lt_iSup_iff.mp hp
    obtain ⟨hq',hl⟩ := lt_iSup_iff.mp hq
    exact hq'.mono (le_of_not_ge fun hh ↦ hl.not_ge (ENNReal.ofReal_le_ofReal hh))
  refine le_antisymm ((dimH_mono hi).trans ?_) bot_le
  rw [dimH_union, dimH_singleton,(isometry_add_right y).dimH_image,dimension_liouville,max_self]

end CantorSpectrum
