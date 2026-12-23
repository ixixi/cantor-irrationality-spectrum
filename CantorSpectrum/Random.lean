module

public import CantorSpectrum.Windows

/-! The common-bit family. Continuity and lower bounds are deterministic:
the bits are arbitrary and the lower bounds require irrationality of the sum. -/

@[expose] public section

open Filter Finset
open scoped ENNReal

namespace CantorSpectrum.Random

open Windows

def NegAt (τ : ℝ) (N : ℕ) (e : Listing) (i : ℕ) (w : Path) : Prop :=
  ∃ t, Active τ N t i ∧ Matches (e t) w

open Classical in
noncomputable def digit (τ : ℝ) (N : ℕ) (e : Listing) (b w : Path) (i : ℕ) : ℤ :=
  if b i then (if NegAt τ N e i w then -1 else 1) else 0

noncomputable def point (τ : ℝ) (N : ℕ) (e : Listing) (b w : Path) : ℝ :=
  binary (digit τ N e b w)

variable {τ : ℝ} {N : ℕ} {r : ℕ} (e : Listing) (b : Path)

theorem neg_iff (hτ : 2 ≤ τ) (hN : τ + 2 < N) {t i : ℕ} (hi : Active τ N t i)
    (w : Path) : NegAt τ N e i w ↔ Matches (e t) w := by
  constructor
  · rintro ⟨s, hs, hw⟩
    exact unique hτ hN hs hi ▸ hw
  · exact fun hw => ⟨t, hi, hw⟩

theorem digit_bound (τ : ℝ) (N : ℕ) (w : Path) (i : ℕ) :
    |(digit τ N e b w i : ℝ)| ≤ 1 := by
  unfold digit
  split_ifs <;> norm_num

theorem continuous_point (hτ : 2 ≤ τ) (hN : τ + 2 < N) : Continuous (point τ N e b) := by
  classical
  apply continuous_tsum (u := fun i => 1 / 2 / (2 : ℝ)^i) _ (summable_geometric_two' 1)
  · intro i w
    simpa using tail_majorant (digit_bound e b τ N w) 0 i
  intro i
  by_cases h : ∃ t, Active τ N t i
  · obtain ⟨t, ht⟩ := h
    let f : (Fin ((e t).1 + 1) → Bool) → ℝ := fun v =>
      ((if b i then if v = (e t).2 then (-1 : ℤ) else 1 else 0 : ℤ) : ℝ) / 2 ^ (i+1)
    have hc : Continuous fun w : Path => initial w (e t).1 :=
      continuous_pi fun j => continuous_apply j.val
    have hf : Continuous f := continuous_of_discreteTopology
    simpa [Function.comp_def, f, digit, neg_iff e hτ hN ht, Matches] using hf.comp hc
  · have hz : ∀ w, ¬NegAt τ N e i w := fun _ ⟨t, ht, _⟩ => h ⟨t, ht⟩
    simp only [digit, hz, ↓reduceIte]
    exact continuous_const

variable (x : Fin r → Path) (c : Fin r → ℤ)

noncomputable def combined (τ : ℝ) (N : ℕ) (i : ℕ) : ℤ :=
  ∑ j, c j * digit τ N e b (x j) i

theorem combined_bound (τ : ℝ) (N i : ℕ) :
    |(combined e b x c τ N i : ℝ)| ≤ ∑ j, |(c j : ℝ)| := by
  unfold combined
  push_cast
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (digit_bound e b τ N (x j) i)

theorem combined_eq (τ : ℝ) (N : ℕ) :
    binary (combined e b x c τ N) = ∑ j, (c j : ℝ) * point τ N e b (x j) := by
  let f := fun j i => (c j : ℝ) * ((digit τ N e b (x j) i : ℝ) / 2 ^ (i+1))
  have hf : ∀ j ∈ univ, Summable (f j) := fun j _ =>
    (binary_summable (digit_bound e b τ N (x j))).mul_left _
  calc
    _ = ∑' i, ∑ j, f j i := by
      apply tsum_congr
      intro i
      simp [combined, f, div_eq_mul_inv, sum_mul, mul_assoc]
    _ = _ := by rw [Summable.tsum_finsetSum hf]; simp only [f, tsum_mul_left, point, binary]

theorem combined_zero {i : ℕ} {p : Fin r → Prop} (hp : ∀ j, NegAt τ N e i (x j) ↔ p j)
    (hz : signed (fun j => (c j : ℚ)) p = 0) : combined e b x c τ N i = 0 := by
  classical
  by_cases h : b i = true
  · have he : (combined e b x c τ N i : ℚ) = signed (fun j => (c j : ℚ)) p := by
      rw [combined, Int.cast_sum, signed]
      apply sum_congr rfl
      intro j _
      by_cases hj : p j <;> simp [digit, h, hp, hj]
    exact_mod_cast he.trans hz
  · simp [combined, digit, h]

theorem lower (hτ : 2 ≤ τ) (hN : τ + 2 < N) (hx : Function.Injective x)
    (hz : Irrational (∑ j, (c j : ℝ) * point τ N e b (x j))) :
    prediction (ENNReal.ofReal τ) (fun j => (c j : ℚ)) ≤
      exponent (∑ j, (c j : ℝ) * point τ N e b (x j)) := by
  rw [← combined_eq] at hz ⊢
  have h : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  have hC : 0 ≤ ∑ j, |(c j : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
  have hd := combined_bound e b x c τ N
  unfold prediction
  split
  · next hs =>
    have ht : Tendsto (stop τ N) atTop atTop :=
      tendsto_atTop_mono (start_le_stop hτ N) (increasing h).tendsto_atTop
    suffices exponent (binary (combined e b x c τ N)) = ∞ from this.ge
    apply long_gap_exponent hz hC
    intro k
    apply ht.frequently
    refine (long_gaps hτ hN k).frequently.mono fun t hk => ⟨start N (t+1), hk, ?_⟩
    apply binary_gap hd (stop_lt hτ hN t).le
    intro i hi hi'
    apply combined_zero e b x c (p := fun _ => False)
    · exact fun _ => iff_false_intro fun ⟨s, hsi, _⟩ => between hτ hN hi hi' s hsi
    · exact (signed_plain _ (fun _ => id)).trans hs
  · next hs =>
    split
    · next hit =>
      apply zero_block_lower hz hC
      apply (increasing h).tendsto_atTop.frequently
      refine ((zero_blocks_iff e hx hs).mpr hit).mono fun t ht => ?_
      apply binary_gap hd (start_le_stop hτ N t)
      intro i hi hi'
      exact combined_zero e b x c (fun j => neg_iff e hτ hN (t := t) ⟨hi, hi'⟩ (x j)) ht
    · exact two_le_exponent hz

end CantorSpectrum.Random
