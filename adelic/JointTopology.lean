module

public import JointDefs

/-! The parameter space is a Cantor space. We prove the needed
characterization directly by successive clopen binary partitions. -/

@[expose] public section
noncomputable section

namespace CantorSpectrum.Joint
open Filter FloorAdelic
open scoped Classical Topology

theorem continuous_shift3 : Continuous shift3 := by unfold shift3; fun_prop

instance compactP : CompactSpace P := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact (cantorSet ∩ {t : ℝ | ∀ k : ℕ, t ≤ shift3^[k] t})
  refine isCompact_cantorSet.inter_right ?_
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro k
  exact isClosed_le continuous_id (continuous_shift3.iterate k)

instance compactTargets {R : Type} [Fintype R] : CompactSpace (Targets R) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {t : R → P | ∃ ρ, (t ρ).val ≤ 1/3}
  rw [Set.ofPred_exists]
  exact isCompact_iUnion fun ρ =>
    (isClosed_le (continuous_subtype_val.comp (continuous_apply ρ)) continuous_const).isCompact

instance nonemptyTargets {R : Type} [Nonempty R] : Nonempty (Targets R) := by
  have h : ∀ k : ℕ, 0 ≤ shift3^[k] 0 :=
    fun k => (cantorSet_subset_unitInterval (shift3_mem zero_mem_cantorSet k)).1
  exact ⟨⟨fun _ => ⟨0, zero_mem_cantorSet, h⟩, Classical.arbitrary R, by norm_num⟩⟩

/-- If the first digit is two, minimality forces the value to be one. -/
theorem first_digit (t : P) : t.val ≤ 1/3 ∨ t.val = 1 := by
  by_cases h : t.val ≤ 1/3
  · exact Or.inl h
  right
  have ht := t.property.1
  have hs : t.val ≤ shift3 t.val := t.property.2 1
  replace ht := (congrArg (fun s : Set ℝ => t.val ∈ s) cantorSet_eq_union_halves).mp ht
  rcases ht with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
  · exact (h (by linarith [(cantorSet_subset_unitInterval hz).2])).elim
  · rw [← he, shift3_two hz] at hs
    linarith [(cantorSet_subset_unitInterval hz).2]

namespace Partition

variable {X : Type} (f : X → Path)

/-- A bit varies on a set if both Boolean values occur. -/
private def varies (s : Set X) (n : ℕ) : Prop :=
  ∀ b : Bool, ∃ x ∈ s, f x n = b

/-- Split on the next required bit if possible. Otherwise choose
another varying bit. The required bit is then already constant. -/
private def test (s : Set X) (n : ℕ) : ℕ :=
  if varies f s n then n
  else if h : ∃ m, varies f s m then h.choose else 0

private def cell (x : X) : ℕ → Set X
  | 0 => Set.univ
  | n+1 => {y ∈ cell x n | f y (test f (cell x n) n) = f x (test f (cell x n) n)}

private def address (x : X) : Path := fun n => f x (test f (cell f x n) n)

private theorem self_mem (x : X) (n : ℕ) : x ∈ cell f x n := by
  induction n with
  | zero => exact Set.mem_univ _
  | succ n ih => exact ⟨ih, rfl⟩

private theorem cell_eq {x y : X} {n : ℕ} (h : y ∈ cell f x n) :
    cell f y n = cell f x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cell] at h ⊢
    rw [cell, ih h.1, h.2]

private theorem mem_iff (x y : X) (n : ℕ) :
    y ∈ cell f x n ↔ ∀ i < n, address f y i = address f x i := by
  induction n with
  | zero => simp [cell]
  | succ n ih =>
    rw [cell, Set.mem_ofPred_eq, Nat.forall_lt_succ_right, ← ih]
    refine and_congr_right fun h => ?_
    simp only [address, cell_eq f h]

private theorem separates {x y : X} {n : ℕ}
    (h : y ∈ cell f x (n+1)) : f y n = f x n := by
  rw [cell] at h
  by_cases hv : varies f (cell f x n) n
  · simpa only [test, ite_eq_left hv] using h.2
  by_contra hne
  apply hv
  intro b
  by_cases hb : f y n = b
  · exact ⟨y, h.1, hb⟩
  · refine ⟨x, self_mem f x n, ?_⟩
    cases hy : f y n <;> cases hx : f x n <;> cases b <;> simp_all

variable [TopologicalSpace X]

private theorem clopen_cell (hf : Continuous f) (x : X) (n : ℕ) : IsClopen (cell f x n) := by
  induction n with
  | zero => exact isClopen_univ
  | succ n ih =>
    rw [cell]
    exact ih.inter ((isClopen_discrete {_}).preimage ((continuous_apply _).comp hf))

private theorem continuous_address (hf : Continuous f) : Continuous (address f) := by
  refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun x => ?_
  have hm := (clopen_cell f hf x (n+1)).isOpen.mem_nhds (self_mem f x (n+1))
  apply ContinuousAt.congr (f := fun _ => address f x n) continuousAt_const
  filter_upwards [hm] with y hy
  exact ((mem_iff f x y (n+1)).mp hy n (Nat.lt_succ_self _)).symm

private theorem surjective_address [CompactSpace X] [Nonempty X] (hf : Continuous f)
    (hsplit : ∀ s : Set X, IsOpen s → s.Nonempty → ∃ m, varies f s m) :
    Function.Surjective (address f) := by
  intro p
  let s (n : ℕ) := {x : X | ∀ i < n, address f x i = p i}
  have hn (n : ℕ) : (s n).Nonempty := by
    induction n with
    | zero => exact ⟨Classical.arbitrary X, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      have he := hsplit _ (clopen_cell f hf x n).isOpen ⟨x, self_mem f x n⟩
      have hv : varies f (cell f x n) (test f (cell f x n) n) := by
        unfold test
        split
        · assumption
        · exact he.choose_spec
      obtain ⟨y,hy,hb⟩ := hv (p n)
      refine ⟨y, ?_⟩
      change ∀ i < n + 1, address f y i = p i
      rw [Nat.forall_lt_succ_right]
      refine ⟨fun i hi => ((mem_iff f x y n).mp hy i hi).trans (hx i hi), ?_⟩
      simpa only [address, cell_eq f hy] using hb
  have hc (n : ℕ) : IsClosed (s n) := by
    unfold s
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro _
    exact isClosed_eq ((continuous_apply i).comp (continuous_address f hf)) continuous_const
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    (fun _ _ h i hi => h i (by omega)) hn (hc 0).isCompact hc
  exact ⟨x, funext fun i => Set.mem_iInter.mp hx (i+1) i (Nat.lt_succ_self _)⟩

theorem cantor [CompactSpace X] [Nonempty X] (hf : Continuous f)
    (hi : Function.Injective f)
    (h : ∀ s : Set X, IsOpen s → s.Nonempty → ∃ x ∈ s, ∃ y ∈ s, x ≠ y) :
    Nonempty (Path ≃ₜ X) := by
  have inj : Function.Injective (address f) := by
    intro x y he
    apply hi
    funext n
    exact separates f ((mem_iff f y x (n+1)).mpr fun i _ => congrFun he i)
  have surj : Function.Surjective (address f) := by
    apply surjective_address f hf
    intro s hs hn
    obtain ⟨x, hx, y, hy, hne⟩ := h s hs hn
    obtain ⟨n, hbit⟩ := Function.ne_iff.mp (hi.ne hne)
    refine ⟨n, fun b => ?_⟩
    by_cases hb : f x n = b
    · exact ⟨x, hx, hb⟩
    · refine ⟨y, hy, ?_⟩
      cases hx' : f x n <;> cases hy' : f y n <;> cases b <;> simp_all
  let e := Equiv.ofBijective (address f) ⟨inj,surj⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_address f hf)).symm⟩

end Partition

theorem omega_cantor {R : Type} [Fintype R] [Nonempty R] : Nonempty (Path ≃ₜ Ω R) := by
  apply Partition.cantor code continuous_code code_injective
  intro s hs hn
  obtain ⟨x, hx⟩ := hn
  let y (n : ℕ) : Ω R := (x.1, fun i => if i = n then !(x.2 i) else x.2 i)
  have hy : Tendsto y atTop (𝓝 x) := by
    refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [hn.ne]
  obtain ⟨n,hn⟩ := (hy.eventually (hs.mem_nhds hx)).exists
  refine ⟨x, hx, y n, hn, fun he => ?_⟩
  have he' := congrArg (fun z : Ω R => z.2 n) he
  simp [y] at he'

end CantorSpectrum.Joint
