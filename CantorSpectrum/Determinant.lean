module

public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! A uniform bound for near misses between two rational grids, excluding exact hits. -/

@[expose] public section

namespace CantorSpectrum

/-- For a fixed q and one period 0 ≤ b < D, at most 2H pairs (b,p) have
0 < |qb - Dp| ≤ H. No coprimality between the two denominators is required. -/
theorem determinant_count (s : Finset (ℤ × ℤ)) {D : ℤ} (hD : 0 < D) (q : ℤ) (H : ℕ)
    (hb : ∀ z ∈ s, 0 ≤ z.1 ∧ z.1 < D)
    (hr : ∀ z ∈ s, 0 < |q * z.1 - D * z.2| ∧ |q * z.1 - D * z.2| ≤ H) :
    s.card ≤ 2 * H := by
  let g : ℤ := D.gcd q
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left q hD.ne'
  let r := fun z : s => q * z.val.1 - D * z.val.2
  let k := fun z : s => g * z.val.1 / D
  have hd : ∀ z, g ∣ |r z| := fun z => (dvd_abs _ _).mpr
    (dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_right D q) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left D q) _))
  have h₁ (z : s) : g ≤ |r z| := Int.le_of_dvd (hr _ z.property).1 (hd z)
  have h₂ (z : s) : |r z| ≤ H := (hr _ z.property).2
  have hk (z : s) : 0 ≤ k z ∧ k z < g :=
    ⟨Int.ediv_nonneg (mul_nonneg hg.le (hb _ z.property).1) hD.le,
      (Int.ediv_lt_iff_lt_mul hD).mpr (mul_lt_mul_of_pos_left (hb _ z.property).2 hg)⟩
  -- Each nonzero absolute determinant reserves the preceding g slots.
  let f : s → Bool × Fin H := fun z =>
    (decide (0 < r z), ⟨(|r z| - k z - 1).toNat, by have := hk z; have := h₁ z; have := h₂ z; omega⟩)
  have inj : Function.Injective f := by
    intro x y he
    have hsign : 0 < r x ↔ 0 < r y := by
      simpa [f] using congrArg Prod.fst he
    have hcode : (|r x| - k x - 1).toNat = (|r y| - k y - 1).toNat :=
      congrArg (fun v => v.2.val) he
    have hx := hk x
    have hy := hk y
    have hx' := h₁ x
    have hy' := h₁ y
    have ha : |r x| = |r y| := by
      rcases lt_trichotomy |r x| |r y| with h | h | h
      · have := Int.le_of_dvd (sub_pos.mpr h) (dvd_sub (hd y) (hd x))
        omega
      · exact h
      · have := Int.le_of_dvd (sub_pos.mpr h) (dvd_sub (hd x) (hd y))
        omega
    have heq : r x = r y := by
      rcases abs_eq_abs.mp ha with h | h
      · exact h
      · omega
    have hk' : k x = k y := by omega
    unfold r at heq
    have hmod : g * x.val.1 % D = g * y.val.1 % D := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.dvd_iff_emod_eq_zero.mp
      refine ⟨D.gcdA q * (x.val.1 - y.val.1) + D.gcdB q * (x.val.2 - y.val.2), ?_⟩
      dsimp [g]
      rw [Int.gcd_eq_gcd_ab]
      linear_combination D.gcdB q * heq
    have he₁ : x.val.1 = y.val.1 := by
      apply mul_left_cancel₀ hg.ne'
      have h := Int.emod_add_mul_ediv (g * x.val.1) D
      unfold k at hk'
      rw [hmod, hk', Int.emod_add_mul_ediv] at h
      exact h.symm
    rw [he₁] at heq
    exact Subtype.ext (Prod.ext he₁ (mul_left_cancel₀ hD.ne' (sub_right_inj.mp heq)))
  simpa using Fintype.card_le_of_injective f inj

end CantorSpectrum
