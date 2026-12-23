module

public import CantorSpectrum.FloorFamily
public import FloorAdelic.Realization
public import FloorAdelic.Prefix

/-! Independent orbit minima with a free binary sequence. A labelled prefix
selects one coordinate and tests the entire point, including the free bits. -/

@[expose] public section
noncomputable section

namespace CantorSpectrum.Joint
open Filter Finset FloorAdelic
open scoped Classical

abbrev P := {t : ℝ // t ∈ cantorSet ∧ ∀ k : ℕ, t ≤ shift3^[k] t}

abbrev Targets (R : Type) := {t : R → P // ∃ ρ, (t ρ).val ≤ 1/3}

abbrev Ω (R : Type) := Targets R × Path

abbrev Labels (R : Type) := ℕ ≃ R × Word

variable {R : Type} {r : ℕ}

def target (w : Ω R) (ρ : R) : ℝ := (w.1.val ρ).val

theorem target_spec (w : Ω R) (ρ : R) :
    target w ρ ∈ cantorSet ∧ ∀ k : ℕ, target w ρ ≤ shift3^[k] (target w ρ) :=
  (w.1.val ρ).property

theorem target_witness (w : Ω R) : ∃ ρ, target w ρ ≤ 1/3 := w.1.property

theorem continuous_target (ρ : R) : Continuous fun w : Ω R => target w ρ :=
  continuous_subtype_val.comp ((continuous_apply ρ).comp (continuous_subtype_val.comp continuous_fst))

variable [Fintype R]

theorem labels_exist [Nonempty R] : Nonempty (Labels R) := by
  let f : ℕ → R × Word := fun n => ⟨Classical.arbitrary R, n, fun _ => false⟩
  have : Infinite (R × Word) := Infinite.of_injective f fun _ _ h => congrArg (fun p => p.2.1) h
  exact nonempty_equiv_of_countable

def streams (w : Ω R) : Option R → Path
  | none => w.2
  | some ρ => cantorSetHomeomorphNatToBool ⟨target w ρ, (target_spec w ρ).1⟩

def indices (R : Type) [Fintype R] : ℕ → Option R :=
  Classical.choose (exists_surjective_nat (Option R))

/-- Interleave the ternary codes of the parameters and the free bits. -/
def code (w : Ω R) : Path :=
  cantorSpaceHomeomorphNatToCantorSpace.symm fun n => streams w (indices R n)

theorem continuous_code : Continuous (code (R := R)) := by
  apply cantorSpaceHomeomorphNatToCantorSpace.symm.continuous.comp
  apply continuous_pi
  intro n
  cases indices R n with
  | none => exact continuous_snd
  | some ρ =>
    exact cantorSetHomeomorphNatToBool.continuous.comp
      ((continuous_target ρ).subtype_mk fun w => (target_spec w ρ).1)

theorem code_injective : Function.Injective (code (R := R)) := by
  intro x y h
  have he := cantorSpaceHomeomorphNatToCantorSpace.symm.injective h
  have hall (i : Option R) : streams x i = streams y i := by
    obtain ⟨n, rfl⟩ := (show Function.Surjective (indices R) from
      Classical.choose_spec (exists_surjective_nat (Option R))) i
    exact congrFun he n
  refine Prod.ext (Subtype.ext (funext fun ρ => Subtype.ext ?_)) (hall none)
  exact congrArg (fun t : cantorSet => t.val) (cantorSetHomeomorphNatToBool.injective (hall (some ρ)))

def hit (e : Labels R) (k : ℕ) (w : Ω R) : Prop := Matches (e k).2 (code w)

def digit (u v : R → ℚ) (e : Labels R) (n : ℕ) (w : Ω R) : ℚ :=
  if hit e n.sqrt w ∧ omitAt (target w (e n.sqrt).1) n then u (e n.sqrt).1 else v (e n.sqrt).1

def letters (u v : R → ℚ) (e : Labels R) (x : Fin r → Ω R) (c : Fin r → ℚ) (n : ℕ) : ℚ :=
  ∑ i, c i * digit u v e n (x i)

theorem label_lengths (e : Labels R) :
    Tendsto (fun k => (e k).2.1) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  let f : R × (Σ k : Fin n, Fin (k.val + 1) → Bool) → ℕ :=
    fun p => e.symm ⟨p.1, p.2.1.val, p.2.2⟩
  obtain ⟨m, hm⟩ := (Set.finite_range f).bddAbove
  filter_upwards [eventually_gt_atTop m] with k hk
  by_contra! h
  have hmem : k ∈ Set.range f :=
    ⟨⟨(e k).1, ⟨(e k).2.1, h⟩, (e k).2.2⟩, e.symm_apply_apply k⟩
  exact hk.not_ge (hm hmem)

theorem unique_hit (e : Labels R) {x : Fin r → Ω R} (hx : Function.Injective x) :
    ∀ᶠ k in atTop, ∀ i j, hit e k (x i) → hit e k (x j) → i = j := by
  have hp := prefixSeparation (code_injective.comp hx)
  filter_upwards [(label_lengths e).eventually hp] with k hk i j hi hj
  exact hk (hi.trans hj.symm)

theorem single_hit (e : Labels R) {x : Fin r → Ω R} (hx : Function.Injective x)
    (ρ : R) (i : Fin r) :
    ∃ᶠ k in atTop, (e k).1 = ρ ∧ ∀ j, hit e k (x j) ↔ j = i := by
  have hf : ∃ᶠ k in atTop, (e k).1 = ρ ∧ hit e k (x i) := by
    apply frequently_atTop.mpr
    intro m
    let n := (range m).sup (fun k => (e k).2.1) + 1
    obtain ⟨k, hk⟩ := e.surjective ⟨ρ, n, initial (code (x i)) n⟩
    refine ⟨k, ?_, by rw [hk], by unfold hit; rw [hk]; rfl⟩
    by_contra! h
    have hle := le_sup (f := fun t => (e t).2.1) (mem_range.mpr h)
    rw [hk] at hle
    exact Nat.not_succ_le_self _ hle
  exact ((unique_hit e hx).and_frequently hf).mono fun _ h =>
    ⟨h.2.1, fun j => ⟨fun hj => h.1 j i hj h.2.2, fun hj => hj.symm ▸ h.2.2⟩⟩

end CantorSpectrum.Joint
