module

public import Mathlib.Basic.Denumerable
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Linarith

/-! Nonempty binary words, with any enumeration without repetitions. -/

@[expose] public section

open Filter Finset

namespace CantorSpectrum

abbrev Path := ℕ → Bool
abbrev Word := Σ n : ℕ, Fin (n + 1) → Bool
abbrev Listing := ℕ ≃ Word

def initial (x : Path) (n : ℕ) : Fin (n + 1) → Bool := fun i => x i.val

def Matches (w : Word) (x : Path) : Prop := initial x w.1 = w.2

theorem listing_exists : Nonempty Listing := by
  let f : ℕ → Word := fun n => ⟨n, fun _ => false⟩
  have : Infinite Word := Infinite.of_injective f fun _ _ h => congrArg Sigma.fst h
  exact nonempty_equiv_of_countable

theorem lengths_tendsto (e : Listing) :
    Tendsto (fun t => (e t).1) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  let f : (Σ k : Fin n, Fin (k.val + 1) → Bool) → ℕ :=
    fun w => e.symm ⟨w.1.val, w.2⟩
  obtain ⟨m, hm⟩ := (Set.finite_range f).bddAbove
  filter_upwards [eventually_gt_atTop m] with t ht
  by_contra! h
  have hmem : t ∈ Set.range f :=
    ⟨⟨⟨(e t).1, h⟩, (e t).2⟩, e.symm_apply_apply t⟩
  exact ht.not_ge (hm hmem)

variable {r : ℕ} {x : Fin r → Path}

/-- The same length works for all pairs and all longer words. -/
theorem prefixSeparation (hx : Function.Injective x) :
    ∀ᶠ n in atTop, Function.Injective (fun i => initial (x i) n) := by
  change ∀ᶠ n in atTop, ∀ ⦃i j : Fin r⦄, initial (x i) n = initial (x j) n → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  have hne : ∃ k, x i k ≠ x j k := by
    by_contra! heq
    exact h (hx (funext heq))
  obtain ⟨k, hk⟩ := hne
  filter_upwards [eventually_ge_atTop k] with n hn heq
  exact (hk (congrFun heq ⟨k, Nat.lt_succ_of_le hn⟩)).elim

def Hits (e : Listing) (x : Fin r → Path) (t : ℕ) : Fin r → Prop :=
  fun i => Matches (e t) (x i)

theorem eventually_unique (e : Listing) (hx : Function.Injective x) :
    ∀ᶠ t in atTop, ∀ i j, Hits e x t i → Hits e x t j → i = j := by
  filter_upwards [(lengths_tendsto e).eventually (prefixSeparation hx)] with t ht i j hi hj
  exact ht (hi.trans hj.symm)

/-- The word cut from the selected path at each length gives unboundedly many stages. -/
theorem single_hits (e : Listing) (hx : Function.Injective x) (i : Fin r) :
    ∃ᶠ t in atTop, ∀ j, Hits e x t j ↔ j = i := by
  have hf : ∃ᶠ t in atTop, Hits e x t i := by
    apply frequently_atTop.mpr
    intro m
    let n := (range m).sup (fun t => (e t).1) + 1
    obtain ⟨t, ht⟩ := e.surjective ⟨n, initial (x i) n⟩
    refine ⟨t, ?_, by unfold Hits; rw [ht]; rfl⟩
    by_contra! h
    have hle := le_sup (f := fun u => (e u).1) (mem_range.mpr h)
    rw [ht] at hle
    exact Nat.not_succ_le_self _ hle
  exact ((eventually_unique e hx).and_frequently hf).mono fun _ ht j =>
    ⟨fun h => ht.1 j i h ht.2, fun h => h.symm ▸ ht.2⟩

open Classical in
noncomputable def signed (c : Fin r → ℚ) (p : Fin r → Prop) : ℚ :=
  ∑ j, if p j then -c j else c j

theorem signed_plain (c : Fin r → ℚ) {p : Fin r → Prop} (hp : ∀ i, ¬ p i) :
    signed c p = ∑ j, c j := by simp [signed, hp]

theorem signed_single (c : Fin r → ℚ) {p : Fin r → Prop} {i : Fin r}
    (hp : ∀ j, p j ↔ j = i) :
    signed c p = (∑ j, c j) - 2 * c i := by
  classical
  calc
    _ = ∑ j, (c j - if j = i then 2 * c i else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = i
      · simp [hp, h]; ring
      · simp [hp, h]
    _ = _ := by rw [sum_sub_distrib]; simp

theorem eventually_signed (e : Listing) (hx : Function.Injective x) (c : Fin r → ℚ) :
    ∀ᶠ t in atTop, signed c (Hits e x t) = ∑ j, c j ∨
      ∃ i, signed c (Hits e x t) = (∑ j, c j) - 2 * c i := by
  filter_upwards [eventually_unique e hx] with t ht
  by_cases h : ∃ i, Hits e x t i
  · obtain ⟨i, hi⟩ := h
    exact .inr ⟨i, signed_single c fun j => ⟨fun hj => ht j i hj hi, fun h => h.symm ▸ hi⟩⟩
  · exact .inl (signed_plain c (not_exists.mp h))

theorem zero_blocks_iff (e : Listing) (hx : Function.Injective x) {c : Fin r → ℚ}
    (hs : (∑ j, c j) ≠ 0) :
    (∃ᶠ t in atTop, signed c (Hits e x t) = 0) ↔ ∃ i, 2 * c i = ∑ j, c j := by
  constructor
  · intro h
    obtain ⟨t, ht, hz⟩ := ((eventually_signed e hx c).and_frequently h).exists
    rcases ht with h | ⟨i, h⟩
    · exact (hs (h.symm.trans hz)).elim
    · exact ⟨i, (sub_eq_zero.mp (h.symm.trans hz)).symm⟩
  · rintro ⟨i, hi⟩
    exact (single_hits e hx i).mono fun _ h => (signed_single c h).trans (sub_eq_zero.mpr hi.symm)

/-- One Boolean choice per coordinate per *whole block*, regardless of its length. -/
theorem pattern_count {T N : ℕ} (block : Fin N → Option (Fin T)) :
    (Set.range fun b : Fin T → Fin r → Bool =>
      fun j : Fin N => (block j).elim (fun _ => false) b).ncard ≤ 2 ^ (r * T) := by
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.finite_univ)).trans ?_
  simp [Nat.card_eq_fintype_card, pow_mul]

end CantorSpectrum
