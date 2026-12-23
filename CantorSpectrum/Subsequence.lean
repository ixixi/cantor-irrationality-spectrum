module

public import CantorSpectrum.Schedule
public import Mathlib.Data.Nat.Nth

/-! Reindexing the limsup by the increasing list of retained stages. -/

@[expose] public section

open Filter Finset
open scoped ENNReal

namespace CantorSpectrum

/-- The positive stage numbers j₁,j₂,…, with the first stored at index 0. -/
noncomputable def retained (a : ℕ → ℚ) (k : ℕ) := Nat.nth (fun n => a n ≠ 0) k + 1

noncomputable def subsequenceGrowth (a : ℕ → ℚ) : ℝ≥0∞ :=
  limsup (fun k : ℕ => ENNReal.ofReal
    (3 ^ retained a (k+1) / ∑ i ∈ range (k+1), (3 : ℝ) ^ retained a i)) atTop

theorem growth_eq_subsequence {a : ℕ → ℚ} (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    growth a = subsequenceGrowth a := by
  let j := Nat.nth (fun n => a n ≠ 0)
  have hi : (Set.ofPred fun n => a n ≠ 0).Infinite := Nat.frequently_atTop_iff_infinite.mp ha
  have hj : StrictMono j := Nat.nth_strictMono hi
  have hj' (k) : a (j k) ≠ 0 := Nat.nth_mem_of_infinite hi k
  have hr {n} (hn : a n ≠ 0) : ∃ k, j k = n := Nat.subset_range_nth (p := fun i => a i ≠ 0) hn
  let u := fun n => ENNReal.ofReal (ratio a n)
  have he : growth a = limsup (u ∘ j) atTop := by
    refine le_antisymm ?_ (hj.tendsto_atTop.limsup_comp_le_limsup (u := u))
    change limsup u atTop ≤ _
    rw [limsup_le_iff]
    intro y hy
    obtain ⟨k, hk⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hy)
    filter_upwards [eventually_ge_atTop (j k)] with n hn
    by_cases h : a n = 0
    · have hy' : 0 < y := bot_le.trans_lt hy
      simpa [u, ratio, h] using hy'
    · obtain ⟨i, rfl⟩ := hr h
      exact hk i (hj.le_iff_le.mp hn)
  have hm (k) : (∑ i ∈ range k, (3 : ℝ) ^ retained a i) = mass a (j k) * 3 := by
    have hs : (∑ i ∈ range k, (3 : ℝ) ^ j i) = mass a (j k) := by
      have h : (∑ n ∈ range (j k) with a n ≠ 0, (3 : ℝ)^n) = mass a (j k) := by
        simp [mass, sum_filter]
      rw [← h]
      apply sum_bij (fun i _ => j i)
      · exact fun i hi' => mem_filter.mpr ⟨mem_range.mpr (hj (mem_range.mp hi')), hj' i⟩
      · exact fun _ _ _ _ h => hj.injective h
      · intro b hb
        obtain ⟨hb', hn⟩ := mem_filter.mp hb
        obtain ⟨i, rfl⟩ := hr hn
        exact ⟨i, mem_range.mpr (hj.lt_iff_lt.mp (mem_range.mp hb')), rfl⟩
      · exact fun _ _ => rfl
    rw [← hs, sum_mul]
    exact sum_congr rfl fun i _ => pow_succ _ _
  rw [he, ← limsup_nat_add (u ∘ j) 1]
  unfold subsequenceGrowth
  congr 1
  funext k
  rw [hm, Function.comp_apply]
  dsimp only [u, ratio]
  rw [ite_eq_right (hj' _)]
  change _ = ENNReal.ofReal ((3 : ℝ) ^ (j (k+1) + 1) / _)
  rw [pow_succ, mul_div_mul_right _ _ (by norm_num : (3 : ℝ) ≠ 0)]

theorem subsequence_trichotomy {r : ℕ} (e : Listing) {x : Fin r → Path}
    (hx : Function.Injective x) {c : Fin r → ℚ} (hc : c ≠ 0) :
    subsequenceGrowth (coeff e x c) = prediction 6 c :=
  (growth_eq_subsequence (coeff_frequent e hx hc)).symm.trans (growth_coeff e hx hc)

end CantorSpectrum
