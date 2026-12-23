module

public import CantorSpectrum.Explicit
public import CantorSpectrum.Random

/-! Deterministic assembly of the common-bit construction. -/

@[expose] public section

open Filter Finset
open scoped ENNReal

namespace CantorSpectrum

variable {r : ℕ}

open MvPolynomial in
theorem irrational_linear {f : Fin r → ℝ}
    (h : AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => (f i : ℂ)))
    {c : Fin r → ℤ} (hc : c ≠ 0) : Irrational (∑ i, (c i : ℝ) * f i) := by
  rintro ⟨q, hq⟩
  have h' : AlgebraicIndependent ℚ (fun i => (f i : ℂ)) :=
    h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have he : (∑ i, C (c i : ℚ) * X i : MvPolynomial (Fin r) ℚ) = C q := by
    apply (algebraicIndependent_iff_injective_aeval.mp h')
    simpa using congrArg Complex.ofReal hq.symm
  have hzero := congrArg (eval (fun _ : Fin r => (0 : ℚ))) he
  simp at hzero
  apply hc
  funext i
  have hsingle := congrArg (eval (fun j : Fin r => if j = i then (1 : ℚ) else 0)) he
  simpa [← hzero] using hsingle

theorem prediction_scale {d : ℚ} (hd : d ≠ 0) (τ : ℝ≥0∞) (c : Fin r → ℚ) :
    prediction τ (fun i => d * c i) = prediction τ c := by
  have h (i) : 2 * (d * c i) = d * ∑ j, c j ↔ 2 * c i = ∑ j, c j := by
    rw [mul_left_comm, mul_right_inj' hd]
  simp only [prediction, ← mul_sum, mul_eq_zero, hd, false_or, h]

theorem integer_to_rational (τ : ℝ≥0∞) (f : Fin r → ℝ)
    (hl : ∀ c : Fin r → ℤ, c ≠ 0 → exponent (∑ i, (c i : ℝ) * f i) =
      prediction τ (fun i => (c i : ℚ))) (c : Fin r → ℚ) (hc : c ≠ 0) :
    exponent (∑ i, (c i : ℝ) * f i) = prediction τ c := by
  obtain ⟨d, hd, h⟩ := clear_denominators (Set.finite_range c)
  choose a ha using h
  have hn : a ≠ 0 := by
    intro he
    apply hc
    funext i
    simpa [he, hd] using ha i
  have he := hl a hn
  have hp : (fun i => (a i : ℚ)) = fun i => d * c i := funext fun i => (ha i).symm
  have hsum : (∑ i, (a i : ℝ) * f i) = d * ∑ i, (c i : ℝ) * f i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc]
    congr 1
    exact_mod_cast (ha i).symm
  rwa [hp, prediction_scale hd, hsum, exponent_rat_mul hd] at he

namespace Random

/-- Exclude too-close rationals in every sufficiently large denominator bin. -/
def Avoid (s x : ℝ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ q : ℚ,
    2 ^ m ≤ q.den → q.den < 2 ^ (m + 1) → (2 : ℝ) ^ (-((s + ε) * m)) ≤ |x - q|

/-- The two families of upper estimates required of a common sample. -/
def UpperEstimates (τ : ℝ) (e : Listing) (f : Path → ℝ) : Prop :=
  ∀ (r : ℕ) (x : Fin r → Path) (c : Fin r → ℤ), (∑ i, c i) ≠ 0 →
    let z := ∑ i, (c i : ℝ) * f (x i)
    Avoid τ z ∧ ((∀ᶠ t in atTop, signed (fun j => (c j : ℚ)) (Hits e x t) ≠ 0) → Avoid 2 z)

/-- Given independence and the uniform upper estimates for one bit sequence,
the full conclusion follows. Neither hypothesis refers to any floor series. -/
theorem spectrum {τ : ℝ} {N : ℕ} (hτ : 2 ≤ τ) (hN : τ + 2 < N)
    (e : Listing) (b : Path)
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun w => (point τ N e b w : ℂ)))
    (hu : UpperEstimates τ e (point τ N e b)) :
    Spectrum (ENNReal.ofReal τ) (Set.range (point τ N e b)) := by
  apply spectrum_of_paths (continuous_point e b hτ hN) hi
  intro r x hx
  apply integer_to_rational
  intro c hc
  have hirr := irrational_linear (f := point τ N e b ∘ x) (hi.comp x hx) hc
  apply le_antisymm _ (lower e b x c hτ hN hx hirr)
  unfold prediction
  split
  · exact le_top
  · next hs =>
    have h := hu r x c (by intro he; apply hs; simp only; exact_mod_cast he)
    split
    · exact dyadic_upper (by linarith) h.1
    · next hn =>
      rw [← ENNReal.ofReal_ofNat 2]
      exact dyadic_upper (by norm_num) (h.2 (not_frequently.mp (mt (zero_blocks_iff e hx hs).mp hn)))

end Random

end CantorSpectrum
