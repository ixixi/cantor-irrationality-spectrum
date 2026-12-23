module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
For a coefficient sequence indexed from zero, the stage with index n has weight
3^n. Indexing from one multiplies all weights by three and leaves ratios unchanged.
At a retained stage n the denominator includes precisely the earlier retained stages.
-/

@[expose] public section

open Filter Finset
open scoped ENNReal

namespace CantorSpectrum

/-- Every fixed backward window eventually contains no other occurrence. -/
def Sparse (p : ℕ → Prop) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in atTop, p n → ∀ i < n, n ≤ i + k → ¬ p i

theorem Sparse.mono {p q : ℕ → Prop} (hp : Sparse p) (h : ∀ n, q n → p n) : Sparse q := by
  intro k
  filter_upwards [hp k] with n hn hq i hi hik hqi
  exact hn (h n hq) i hi hik (h i hqi)

theorem Sparse.next {p : ℕ → Prop} (hp : Sparse p) :
    ∀ᶠ n in atTop, p n → ¬p (n + 1) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hp 1)
  filter_upwards [eventually_ge_atTop m] with n hn h h'
  exact hm (n + 1) (by omega) h' n (by omega) le_rfl h

noncomputable def mass (a : ℕ → ℚ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if a i = 0 then 0 else (3 : ℝ) ^ i

noncomputable def ratio (a : ℕ → ℚ) (n : ℕ) : ℝ :=
  if a n = 0 then 0 else 3 ^ n / mass a n

noncomputable def growth (a : ℕ → ℚ) : ℝ≥0∞ :=
  limsup (fun n => ENNReal.ofReal (ratio a n)) atTop

variable {a : ℕ → ℚ}

theorem mass_nonneg (a : ℕ → ℚ) (n : ℕ) : 0 ≤ mass a n := by
  unfold mass
  apply sum_nonneg
  intro i _
  split <;> positivity

theorem mass_succ (a : ℕ → ℚ) (n : ℕ) :
    mass a (n + 1) = mass a n + if a n = 0 then 0 else 3 ^ n :=
  sum_range_succ _ _

theorem mass_bound (a : ℕ → ℚ) (n : ℕ) : 2 * mass a n < 3 ^ n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_succ, pow_succ]
    split <;> linarith [show 0 < (3 : ℝ)^n by positivity]

theorem mass_eventually_pos (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    ∀ᶠ n in atTop, 0 < mass a n := by
  obtain ⟨i, hi⟩ := ha.exists
  filter_upwards [eventually_gt_atTop i] with n hn
  unfold mass
  apply sum_pos'
  · intro j _
    split <;> positivity
  · exact ⟨i, mem_range.mpr hn, by simp [hi]⟩

/-- The last k retained terms alone suffice for an upper bound on the ratio. -/
theorem mass_full {m k : ℕ} (h : ∀ i, m ≤ i → i < m + k → a i ≠ 0) :
    3 ^ (m + k) - 3 ^ m ≤ 2 * mass a (m + k) := by
  induction k with
  | zero => simpa using mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (mass_nonneg a m)
  | succ k ih =>
    specialize ih (fun i hi hi' => h i hi (by omega))
    rw [← Nat.add_assoc, mass_succ, ite_eq_right (h _ (by omega) (by omega)), pow_succ]
    linarith

theorem mass_empty {m k : ℕ} (h : ∀ i, m ≤ i → i < m + k → a i = 0) :
    mass a (m + k) = mass a m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, mass_succ, ite_eq_left (h _ (by omega) (by omega)), add_zero]
    exact ih (fun i hi hi' => h i hi (by omega))

private theorem upper {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ k : ℕ, ∀ᶠ n in atTop,
      (3 ^ k - 1) * (3 : ℝ) ^ n ≤ b * 3 ^ k * mass a n) :
    growth a ≤ ENNReal.ofReal b := by
  rw [growth, limsup_le_iff]
  intro y hy
  by_cases htop : y = ∞
  · exact Eventually.of_forall fun _ => htop ▸ ENNReal.ofReal_lt_top
  have hy' := (ENNReal.ofReal_lt_iff_lt_toReal hb htop).mp hy
  have hy0 := hb.trans_lt hy'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (y.toReal / (y.toReal - b)) (show (1 : ℝ) < 3 by norm_num)
  have hk' := (div_lt_iff₀ (sub_pos.mpr hy')).mp hk
  have hpos : (0 : ℝ) < 3 ^ k - 1 := by
    have := mul_nonneg hb (show (0 : ℝ) ≤ 3 ^ k by positivity)
    apply pos_of_mul_pos_right _ hy0.le
    linarith
  filter_upwards [h k] with n hn
  have hm : 0 < mass a n := (mass_nonneg a n).lt_of_ne fun he => by
    rw [← he, mul_zero] at hn
    exact (not_lt_of_ge hn) (by positivity)
  apply (ENNReal.ofReal_lt_iff_lt_toReal _ htop).mpr
  · unfold ratio
    split
    · exact hy0
    rw [div_lt_iff₀ hm]
    apply lt_of_mul_lt_mul_left _ hpos.le
    have ht : b * 3 ^ k < (3 ^ k - 1) * y.toReal := by linarith
    exact hn.trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right ht hm)
  · unfold ratio
    split <;> positivity

private theorem lower {b : ℝ} (h : ∃ᶠ n in atTop, b ≤ ratio a n) :
    ENNReal.ofReal b ≤ growth a := by
  rw [growth, le_limsup_iff]
  exact fun _ hy =>
    h.mono fun _ hn => hy.trans_le (ENNReal.ofReal_le_ofReal hn)

theorem growth_full (ha : ∀ᶠ n in atTop, a n ≠ 0) : growth a = 2 := by
  rw [← ENNReal.ofReal_ofNat 2]
  apply le_antisymm
  · apply upper (by norm_num)
    intro k
    obtain ⟨m, hm⟩ := eventually_atTop.mp ha
    filter_upwards [eventually_ge_atTop (m + k)] with n hn
    obtain ⟨u, rfl⟩ : ∃ u, n = u + k := ⟨n - k, by omega⟩
    have h := mass_full (a := a) (m := u) (k := k) fun i hi _ => hm i (by omega)
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 3^k by positivity)
    rw [pow_add] at h' ⊢
    linarith
  · apply lower
    apply Eventually.frequently
    filter_upwards [ha, mass_eventually_pos ha.frequently] with n hn hp
    rw [ratio, ite_eq_right hn, le_div_iff₀ hp]
    exact (mass_bound a n).le

theorem growth_isolated (hs : Sparse fun n => a n = 0) (hz : ∃ᶠ n in atTop, a n = 0) :
    growth a = 6 := by
  rw [← ENNReal.ofReal_ofNat 6]
  apply le_antisymm
  · apply upper (by norm_num)
    intro k
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hs k)
    filter_upwards [eventually_gt_atTop (m + k)] with n hn
    obtain ⟨u, rfl⟩ : ∃ u, n = u + k + 1 := ⟨n - k - 1, by omega⟩
    have h : 3 ^ (u + k) - 3 ^ u ≤ 2 * mass a (u + k + 1) := by
      rw [mass_succ]
      split
      · next hz' =>
        rw [add_zero]
        exact mass_full fun i hi hi' => hm (u+k) (by omega) hz' i hi' (by omega)
      · linarith [mass_nonneg a (u+k), show 0 < (3 : ℝ)^u by positivity,
          show 0 < (3 : ℝ)^(u+k) by positivity]
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 3^k by positivity)
    rw [pow_add] at h'
    rw [pow_succ, pow_add]
    linarith
  · apply lower
    have hf : ∃ᶠ n in atTop, a n ≠ 0 := by
      apply frequently_atTop.mpr
      intro m
      obtain ⟨n, hmn, hn, hz'⟩ := frequently_atTop.mp (hs.next.and_frequently hz) m
      exact ⟨n + 1, by omega, hn hz'⟩
    apply frequently_atTop.mpr
    intro m
    obtain ⟨n, hmn, ⟨hn, hp⟩, hz'⟩ :=
      frequently_atTop.mp ((hs.next.and (mass_eventually_pos hf)).and_frequently hz) m
    refine ⟨n + 1, by omega, ?_⟩
    rw [ratio, ite_eq_right (hn hz'), mass_succ, ite_eq_left hz', add_zero, le_div_iff₀ hp, pow_succ]
    linarith [mass_bound a n]

theorem growth_sparse (hs : Sparse fun n => a n ≠ 0) (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    growth a = ∞ := by
  apply top_unique
  rw [growth, le_limsup_iff]
  intro y hy
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt y.toReal (show (1 : ℝ) < 3 by norm_num)
  refine (((hs k).and ((mass_eventually_pos ha).and (eventually_ge_atTop k))).and_frequently
    ha).mono ?_
  rintro n ⟨⟨hn, hp, hnk⟩, hne⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  apply (ENNReal.lt_ofReal_iff_toReal_lt hy.ne).mpr
  rw [ratio, ite_eq_right hne, lt_div_iff₀ hp]
  apply (mul_lt_mul_of_pos_right hk hp).trans
  rw [mass_empty (m := m) (k := k) (fun i hi hi' => not_not.mp (hn hne i hi' (by omega))),
    pow_add, mul_comm]
  exact mul_lt_mul_of_pos_right (by linarith [mass_bound a m, mass_nonneg a m]) (by positivity)

end CantorSpectrum
