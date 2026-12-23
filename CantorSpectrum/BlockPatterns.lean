module

public import CantorSpectrum.CommonTranslation

/-! Explicit finite bounds for the block schedule in Lemma 2.2. -/

@[expose] public section
noncomputable section

open Filter Finset
namespace CantorSpectrum.Windows

variable {N L r : ℕ} {τ : ℝ}

def observed (N L : ℕ) := (range L).filter (fun t => start N t < L)

theorem observed_iff (hn : 1 < N) {t : ℕ} : t ∈ observed N L ↔ start N t < L := by
  simp only [observed,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨((increasing hn).id_le t).trans_lt h,h⟩⟩

theorem observed_bound (hn : 1 < N) (L : ℕ) :
    (observed N L).card ≤ Nat.log 3 (Nat.log 2 L) + 1 := by
  rw [← card_range (Nat.log 3 (Nat.log 2 L)+1)]
  apply card_le_card
  intro t ht
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.le_log_of_pow_le (by decide)
  apply Nat.le_log_of_pow_le (by decide)
  exact (Nat.pow_le_pow_left hn _).trans ((observed_iff hn).mp ht).le

/-- The last start in the sum is the cube root of the next one. -/
theorem prior_length (hτ : 2 ≤ τ) (hn : 1 < N) (t : ℕ) :
    ((∑ i ∈ range (t+1), (stop τ N i - start N i)) : ℕ) ≤
      2 * τ * (start N t : ℝ) := by
  have hu : ∑ i ∈ range (t+1), start N i ≤ 2 * start N t := by
    induction t with
    | zero => simp; omega
    | succ t ih =>
      have hh : 2 ≤ start N t :=
        (le_trans (show 2 ≤ start N 0 by simpa [start] using (show 2 ≤ N from hn)) ((increasing hn).monotone (Nat.zero_le t)))
      have hm : 2 * start N t ≤ start N t ^ 3 := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      rw [sum_range_succ, cube]
      omega
  calc
    _ ≤ ∑ i ∈ range (t+1), (stop τ N i : ℝ) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro i _
      exact_mod_cast Nat.sub_le (stop τ N i) (start N i)
    _ ≤ ∑ i ∈ range (t+1), τ * start N i := by
      apply sum_le_sum
      intro i _
      exact Nat.floor_le (mul_nonneg (by linarith) (by positivity))
    _ ≤ _ := by
      rw [← mul_sum]
      have hb : ∑ i ∈ range (t+1), (start N i : ℝ) ≤ 2 * start N t := by exact_mod_cast hu
      nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ τ)]

open Classical in
def signs (τ : ℝ) (N L : ℕ) (e : Listing) (x : Fin r → Path) (i : Fin L) (j : Fin r) : Bool :=
  decide (Random.NegAt τ N e i (x j))

/-- Number of actual sign arrays through the observation length. -/
theorem signs_bound (hτ : 2 ≤ τ) (hN : τ+2 < N) (e : Listing) (L r : ℕ) :
    (Set.range (signs τ N L e (r := r))).ncard ≤ 2 ^ (r*(observed N L).card) := by
  classical
  have hn : 1 < N := by exact_mod_cast (show (1:ℝ)<N by linarith)
  let T := (observed N L).card
  let f : Fin T ≃ ↥(observed N L) := (observed N L).equivFin.symm
  have hp (i : Fin L) (h : ∃ t, Active τ N t i) : h.choose ∈ observed N L :=
    (observed_iff hn).mpr (h.choose_spec.1.trans_lt i.isLt)
  let block (i : Fin L) : Option (Fin T) :=
    if h : ∃ t, Active τ N t i then some (f.symm ⟨h.choose,hp i h⟩) else none
  apply le_trans _ (pattern_count (r := r) block)
  refine Set.ncard_le_ncard ?_ (Set.finite_range _)
  rintro _ ⟨x,rfl⟩
  refine ⟨fun t j => decide (Matches (e (f t).val) (x j)),?_⟩
  funext i j
  by_cases h : ∃ t, Active τ N t i
  · simp [block,h,signs,Random.neg_iff e hτ hN h.choose_spec]
  · have hz : ¬Random.NegAt τ N e i (x j) := fun ⟨t,ht,_⟩ => h ⟨t,ht⟩
    simp [block,h,signs,hz]

end CantorSpectrum.Windows
