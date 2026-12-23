module

public import CantorSpectrum.Dyadic
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Truncation estimates allowing signed digits and carries. Digit i has place i + 1. -/

@[expose] public section

open Filter Finset
open scoped ENNReal

namespace CantorSpectrum

noncomputable def binary (d : ℕ → ℤ) : ℝ := ∑' i, (d i : ℝ) / 2 ^ (i+1)

variable {C : ℝ} {d : ℕ → ℤ}

theorem tail_majorant (hd : ∀ i, |(d i : ℝ)| ≤ C) (l i : ℕ) :
    ‖(d (i+l) : ℝ) / 2 ^ (i+l+1)‖ ≤ C / 2 ^ l / 2 / 2 ^ i := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (i+l+1)),
    show i+l+1 = l+1+i by omega, pow_add, pow_succ, ← div_div, ← div_div]
  gcongr
  exact hd _

theorem binary_summable (hd : ∀ i, |(d i : ℝ)| ≤ C) :
    Summable (fun i => (d i : ℝ) / 2 ^ (i+1)) := by
  apply Summable.of_norm_bounded (summable_geometric_two' C)
  intro i
  simpa using tail_majorant hd 0 i

theorem binary_error (hd : ∀ i, |(d i : ℝ)| ≤ C) (l : ℕ) :
    |binary d - ∑ i ∈ range l, (d i : ℝ) / 2 ^ (i+1)| ≤ C / 2 ^ l := by
  let f (i : ℕ) := (d i : ℝ) / 2 ^ (i+1)
  change |binary d - ∑ i ∈ range l, f i| ≤ _
  have he : binary d = ∑ i ∈ range l, f i + ∑' i, f (i+l) :=
    ((binary_summable hd).sum_add_tsum_nat_add l).symm
  rw [he, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hs := summable_geometric_two' (C / 2 ^ l)
  have hnorm : Summable fun i => ‖f (i+l)‖ :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (tail_majorant hd l) hs
  exact (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum (tail_majorant hd l) hs).trans_eq (tsum_geometric_two' _))

theorem binary_gap (hd : ∀ i, |(d i : ℝ)| ≤ C) {n l : ℕ} (hn : n ≤ l)
    (hg : ∀ i, n ≤ i → i < l → d i = 0) : DyadicApprox (binary d) C n l := by
  let f (i : ℕ) := (d i : ℝ) / 2 ^ (i+1)
  have hcut : ∑ i ∈ range l, f i = ∑ i ∈ range n, f i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [sum_range_add]
    suffices ∑ i ∈ range k, f (n+i) = 0 by rw [this, add_zero]
    apply sum_eq_zero
    intro i hi
    simp [f, hg _ (by omega) (Nat.add_lt_add_left (mem_range.mp hi) n)]
  let b : ℤ := ∑ i ∈ range n, d i * 2 ^ (n - (i+1))
  have hb : (b : ℝ) / 2 ^ n = ∑ i ∈ range n, f i := by
    rw [div_eq_iff (by positivity)]
    dsimp [b, f]
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [pow_sub₀ _ (by norm_num) (mem_range.mp hi), div_eq_mul_inv]
    ac_rfl
  refine ⟨b, ?_⟩
  rw [hb, ← hcut]
  exact binary_error hd l

end CantorSpectrum
