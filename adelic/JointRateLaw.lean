module

public import JointDefs
public import JointRate

/-! Each cancellation in a linear form contributes one rate. The least
parameter among the relevant orbits determines the largest rate. -/

@[expose] public section
noncomputable section

namespace CantorSpectrum.Joint
open Filter Finset FloorAdelic
open scoped ENNReal Classical

variable {R : Type} [Fintype R] {r : ℕ}

def law (u v : R → ℚ) (x : Fin r → Ω R) (c : Fin r → ℚ) : ℝ≥0∞ :=
  if (∑ i, c i) = 0 then ⊤ else
  ⨆ i : Fin r, ⨆ ρ : R, if v ρ * (∑ j, c j) + (u ρ - v ρ) * c i = 0 then
    rate (target (x i) ρ) else 2

variable {u v : R → ℚ} {e : Labels R} {x : Fin r → Ω R} {c : Fin r → ℚ}

private theorem plain {n : ℕ}
    (h : ∀ i, ¬ (hit e n.sqrt (x i) ∧ omitAt (target (x i) (e n.sqrt).1) n)) :
    letters u v e x c n = v (e n.sqrt).1 * ∑ j, c j := by
  rw [letters, mul_sum]
  exact sum_congr rfl fun i _ => by simp [digit, h i, mul_comm]

private theorem front (hv : ∀ ρ, 0 < v ρ) (hs : (∑ i, c i) ≠ 0) :
    Front (letters u v e x c) := by
  intro k i hi
  rw [plain (fun j h => keep_front _ (Nat.le_add_right _ i) (by unfold cut; omega) h.2)]
  exact mul_ne_zero (hv _).ne' hs

private theorem active {k j : ℕ} (hj : j < k) {i : Fin r}
    (he : ∀ l, hit e k (x l) ↔ l = i) :
    letters u v e x c (cut k + j) =
      v (e k).1 * (∑ l, c l) +
        if omitAt (target (x i) (e k).1) (cut k+j) then
          (u (e k).1 - v (e k).1) * c i else 0 := by
  have hroot : (cut k + j).sqrt = k := block_sqrt (by unfold cut; omega)
    (by rw [← cut_add]; omega)
  rw [← sub_eq_iff_eq_add', letters, mul_sum, ← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ i)]
  · simp only [digit, hroot, (he i).mpr rfl, true_and]
    split <;> ring
  · intro l _ hl
    simp [digit, hroot, he, hl, mul_comm]

theorem frequent (u v : R → ℚ) (hu : ∀ ρ, v ρ < u ρ) (hv : ∀ ρ, 0 < v ρ)
    (e : Labels R) {x : Fin r → Ω R} (hx : Function.Injective x) {c : Fin r → ℚ}
    (hc : c ≠ 0) : ∃ᶠ n in atTop, letters u v e x c n ≠ 0 := by
  by_cases hs : (∑ i, c i) = 0
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    obtain ⟨ρ, ht⟩ := target_witness (x i)
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨k, hk, he, hitk⟩ := frequently_atTop.mp (single_hit e hx ρ i) (N+1)
    have hj : k-1 < k := by omega
    have ho : omitAt (target (x i) ρ) (cut k + (k-1)) := by
      rw [omit_back _ hj, show k - (k-1+1) = 0 by omega]
      exact ht
    refine ⟨_, show N ≤ cut k + (k-1) by unfold cut; omega, ?_⟩
    rw [active hj hitk, he, ite_eq_left ho, hs, mul_zero, zero_add]
    exact mul_ne_zero (sub_ne_zero.mpr (hu ρ).ne') hi
  · exact (front hv hs).infinite

private theorem one_spec : (1:ℝ) ∈ cantorSet ∧ ∀ n : ℕ, shift3^[n] 1 = 1 := by
  refine ⟨?_, Function.iterate_fixed (show shift3 1 = 1 by norm_num [shift3])⟩
  simp only [cantorSet, Set.mem_iInter]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1, ih, by norm_num⟩

private def param (u v : R → ℚ) (x : Fin r → Ω R) (c : Fin r → ℚ) (p : Fin r × R) :=
  if v p.2 * (∑ j, c j) + (u p.2 - v p.2) * c p.1 = 0 then target (x p.1) p.2 else 1

omit [Fintype R] in
private theorem param_spec (p : Fin r × R) :
    param u v x c p ∈ cantorSet ∧
    ∀ n : ℕ, param u v x c p ≤ shift3^[n] (param u v x c p) := by
  unfold param
  split
  · exact target_spec _ _
  · exact ⟨one_spec.1, fun n => (one_spec.2 n).ge⟩

private theorem back_hit (hv : ∀ ρ, 0 < v ρ) (hs : (∑ i, c i) ≠ 0)
    {k : ℕ} {i : Fin r} (he : ∀ l, hit e k (x l) ↔ l = i) :
    ∀ j < k, letters u v e x c (cut k+j) = 0 ↔
      omitAt (param u v x c (i, (e k).1)) (cut k+j) := by
  intro j hj
  have hn := mul_ne_zero (hv (e k).1).ne' hs
  rw [active hj he]
  simp only [param]
  split
  · rename_i ho
    split
    · exact iff_of_true (by assumption) ho
    · rw [omit_back _ hj, one_spec.2]
      exact iff_of_false (by assumption) (by norm_num)
  · rename_i ho
    rw [add_zero]
    split
    · exact iff_of_false hn ho
    · rw [omit_back _ hj, one_spec.2]
      exact iff_of_false hn (by norm_num)

theorem growth_law (u v : R → ℚ) (hu : ∀ ρ, v ρ < u ρ) (hv : ∀ ρ, 0 < v ρ)
    (e : Labels R) {x : Fin r → Ω R} (hx : Function.Injective x) {c : Fin r → ℚ}
    (hc : c ≠ 0) : ReciprocalFloorSeries.growth (letters u v e x c) = law u v x c := by
  unfold law
  split
  next hs =>
    by_contra h
    obtain ⟨K, hK⟩ := (growth_finite_iff (frequent u v hu hv e hx hc)).mp h
    obtain ⟨N, hN⟩ := eventually_atTop.mp hK
    let k := K + N + 1
    obtain ⟨j,hj,hj',hne⟩ := hN (k^2)
      ((show N ≤ k by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) k))
    apply hne
    rw [plain (fun i h => keep_front _ hj (by unfold cut; omega) h.2), hs, mul_zero]
  next hs =>
    obtain ⟨i₀, _⟩ := Function.ne_iff.mp hc
    obtain ⟨p, _, hmin⟩ := exists_min_image univ (param u v x c)
      ⟨(i₀, (e 0).1), mem_univ _⟩
    have hspec := param_spec (u := u) (v := v) (x := x) (c := c)
    trans rate (param u v x c p)
    · apply varying_blocks (front hv hs) (hspec p).1
      · filter_upwards [unique_hit e hx] with k hk
        by_cases hh : ∃ i, hit e k (x i)
        · obtain ⟨i,hi⟩ := hh
          let q := (i,(e k).1)
          have he : ∀ j, hit e k (x j) ↔ j = i :=
            fun j => ⟨fun hj => hk j i hj hi, fun h => h.symm ▸ hi⟩
          exact ⟨_, (hspec q).1, fun n => (hmin q (mem_univ _)).trans ((hspec q).2 n),
            fun j hj => (back_hit hv hs he j hj).mp⟩
        · refine ⟨1, one_spec.1, fun n => ?_, ?_⟩
          · rw [one_spec.2]
            exact (cantorSet_subset_unitInterval (hspec p).1).2
          · intro j hj ha
            have hroot : (cut k+j).sqrt = k := block_sqrt (by unfold cut; omega)
              (by rw [← cut_add]; omega)
            rw [plain (fun i h => hh ⟨i, hroot ▸ h.1⟩)] at ha
            exact (mul_ne_zero (hv _).ne' hs ha).elim
      · refine (single_hit e hx p.2 p.1).mono fun k hk => ?_
        have h := back_hit (u := u) hv hs hk.2
        rwa [hk.1, Prod.mk.eta] at h
    · have hrate (i : Fin r) (ρ : R) :
          (if v ρ * (∑ j, c j) + (u ρ - v ρ) * c i = 0 then rate (target (x i) ρ)
           else 2) = rate (param u v x c (i, ρ)) := by
        simp only [param]
        split <;> simp [rate_one]
      simp_rw [hrate]
      exact le_antisymm (le_iSup_of_le p.1 (le_iSup_of_le p.2 le_rfl))
        (iSup_le fun i => iSup_le fun ρ => rate_anti (hmin (i,ρ) (mem_univ _)))

end CantorSpectrum.Joint
