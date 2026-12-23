module

public import CantorSpectrum.Series
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Tactic.FinCases

/-! A conditional Cantor-set theorem for a nonintegral rational base. -/

@[expose] public section

open Filter
open scoped ENNReal

namespace CantorSpectrum

/-- B2 restricted to sums of signed reciprocal floors. The alphabet is finite,
so testing a dot product infinitely often tests a recurrent row. -/
def B2 (A : ℚ) : Prop :=
  ∀ (r : ℕ) (p : ℕ → Fin r → Prop),
    (∀ c : Fin r → ℚ, c ≠ 0 → ∃ᶠ n in atTop, signed c (p n) ≠ 0) →
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => (series A (fun n => sign (p n i)) : ℂ))

/-- The same set must work for all arities, distinct tuples and nonzero rational vectors. -/
structure Spectrum (τ : ℝ≥0∞) (K : Set ℝ) : Prop where
  cantor : Nonempty (Path ≃ₜ K)
  independent : AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun x : K => ((x : ℝ) : ℂ))
  classify : ∀ {r : ℕ} (x : Fin r → K), Function.Injective x →
    ∀ c : Fin r → ℚ, c ≠ 0 → exponent (∑ i, (c i : ℝ) * (x i : ℝ)) = prediction τ c

theorem B2.independent {A : ℚ} (h : B2 A) (e : Listing) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun w => (point A e w : ℂ)) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  let := hs.fintype
  let f := Fintype.equivFin s
  let x : Fin (Fintype.card s) → Path := fun i => (f.symm i).val
  have hx : Function.Injective x := Subtype.val_injective.comp f.symm.injective
  have hi := h _ (row e x) (fun _ hc => coeff_frequent e hx hc)
  change AlgebraicIndependent _ (fun i => (point A e (x i) : ℂ)) at hi
  simpa only [Function.comp_def, x, Equiv.symm_apply_apply] using hi.comp f f.injective

/-- Transfer the simultaneous law from the parametrizing paths to their image. -/
theorem spectrum_of_paths {τ : ℝ≥0∞} {f : Path → ℝ} (hf : Continuous f)
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun w => (f w : ℂ)))
    (hl : ∀ {r : ℕ} (x : Fin r → Path), Function.Injective x →
      ∀ c : Fin r → ℚ, c ≠ 0 → exponent (∑ i, (c i : ℝ) * f (x i)) = prediction τ c) :
    Spectrum τ (Set.range f) := by
  have hinj : Function.Injective f := fun _ _ he => hi.injective (congrArg Complex.ofReal he)
  let b := Equiv.ofInjective f hinj
  have hb : ∀ y : Set.range f, f (b.symm y) = y.val :=
    fun y => congrArg Subtype.val (b.apply_symm_apply y)
  refine ⟨⟨(hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph⟩, ?_, ?_⟩
  · simpa only [Function.comp_def, hb] using hi.comp b.symm b.symm.injective
  · intro r x hx c hc
    simpa only [Function.comp_def, hb] using hl (b.symm ∘ x) (b.symm.injective.comp hx) c hc

abbrev Base := {A : ℚ // 1 < A ∧ A.den ≠ 1}

/-- Conditional on the two explicitly stated floor-series inputs at this one base. -/
theorem explicit_cantor (A : Base) (e : Listing) (h₂ : B2 A.val) (h₆ : B6 A.val) :
    Spectrum 6 (Set.range (point A.val e)) :=
  spectrum_of_paths (continuous_point A.property.1 e) (h₂.independent e)
    fun _ hx _ hc => h₆.classify A.property.1 e hx hc

theorem explicit_exists (A : Base) (h₂ : B2 A.val) (h₆ : B6 A.val) :
    ∃ K : Set ℝ, Spectrum 6 K := by
  obtain ⟨e⟩ := listing_exists
  exact ⟨_, explicit_cantor A e h₂ h₆⟩

variable {τ : ℝ≥0∞} {K : Set ℝ}

theorem Spectrum.single (h : Spectrum τ K) (x : K) : exponent x = 2 := by
  have ht := h.classify (fun _ : Fin 1 => x) (Function.injective_of_subsingleton _)
    (fun _ => 1) (by intro he; simpa using congrFun he 0)
  norm_num [prediction] at ht
  exact ht

theorem Spectrum.pair (h : Spectrum τ K) {x y : K} (hxy : x ≠ y) :
    exponent ((x : ℝ) + y) = τ ∧ exponent ((x : ℝ) - y) = ∞ := by
  have hi : Function.Injective ![x, y] := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy]
  have hp := h.classify ![x, y] hi ![1, 1] (by intro he; simpa using congrFun he 0)
  have hm := h.classify ![x, y] hi ![1, -1] (by intro he; simpa using congrFun he 0)
  norm_num [prediction, Fin.sum_univ_two, Fin.exists_fin_two, sub_eq_add_neg] at hp hm ⊢
  exact ⟨hp, hm⟩

end CantorSpectrum
