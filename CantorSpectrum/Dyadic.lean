module

public import CantorSpectrum.Exponent
public import Mathlib.Data.Nat.Log

/-! Transfer estimates at binary scales to the exponent with reduced denominators. -/

@[expose] public section

open Filter
open scoped ENNReal

namespace CantorSpectrum

/-- An integer multiple of 2^(-n) with error at most C times 2^(-l).
The numerator can have arbitrary powers of two as factors. -/
def DyadicApprox (x C : ℝ) (n l : ℕ) : Prop :=
  ∃ b : ℤ, |x - b / (2 : ℝ) ^ n| ≤ C / (2 : ℝ) ^ l

variable {x C s : ℝ}

theorem dyadic_lower (hx : Irrational x) (hC : 0 ≤ C)
    (h : ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, n * s ≤ l + 1 ∧ DyadicApprox x C n l) :
    ENNReal.ofReal s ≤ exponent x := by
  rw [exponent_eq]
  suffices hl : LiouvilleWith s x from le_iSup₂_of_le s hl le_rfl
  refine ⟨2*C+1, (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).frequently ?_⟩
  refine h.mono ?_
  rintro n ⟨l, hl, b, hb⟩
  refine ⟨b, by simpa using hx.ne_rational b ((2 : ℕ)^n), ?_⟩
  push_cast
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hl
  rw [Real.rpow_natCast_mul (by norm_num), Real.rpow_add (by norm_num),
    Real.rpow_natCast, Real.rpow_one] at hpow
  apply hb.trans_lt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hpow hC, show 0 < (2 : ℝ)^l by positivity]

theorem zero_block_lower (hx : Irrational x) (hC : 0 ≤ C)
    (h : ∃ᶠ n : ℕ in atTop, DyadicApprox x C n ⌊s * n⌋₊) :
    ENNReal.ofReal s ≤ exponent x := by
  apply dyadic_lower hx hC
  exact h.mono fun n hn => ⟨_, by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le, hn⟩

theorem long_gap_exponent (hx : Irrational x) (hC : 0 ≤ C)
    (h : ∀ k : ℕ, ∃ᶠ n : ℕ in atTop, ∃ l : ℕ, n * k ≤ l ∧ DyadicApprox x C n l) :
    exponent x = ∞ := by
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun k => ?_
  rw [← ENNReal.ofReal_natCast]
  apply dyadic_lower hx hC
  refine (h k).mono ?_
  rintro n ⟨l, hl, ha⟩
  exact ⟨l, (show (n : ℝ) * k ≤ l by exact_mod_cast hl).trans (by simp), ha⟩

/-- The exceptional events need only be excluded for positive rational margins. -/
theorem dyadic_upper (hs : 0 ≤ s)
    (h : ∀ ε : ℚ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ q : ℚ,
      2 ^ m ≤ q.den → q.den < 2 ^ (m + 1) →
      (2 : ℝ) ^ (-((s + ε) * m)) ≤ |x - q|) :
    exponent x ≤ ENNReal.ofReal s := by
  refine iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal ?_
  by_contra! hsp
  obtain ⟨ε, hε, hε'⟩ := exists_rat_btwn (sub_pos.mpr hsp)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h ε (by exact_mod_cast hε))
  obtain ⟨q, hq, hden⟩ := (unbounded_den_iff (hs.trans hsp.le)).mp hp (2 ^ M)
  let m := Nat.log 2 q.den
  have h₁ : 2 ^ m ≤ q.den := Nat.pow_log_le_self _ q.den_pos.ne'
  have h₂ : q.den < 2 ^ (m+1) := Nat.lt_pow_succ_log_self (by decide) q.den
  have he := hM m (Nat.le_log_of_pow_le (by decide) hden.le) q h₁ h₂
  apply hq.2.not_ge
  refine le_trans ?_ he
  calc
    _ ≤ ((2 : ℝ) ^ m) ^ (-p) := Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast h₁) (by linarith)
    _ = (2 : ℝ) ^ ((m : ℝ) * -p) := (Real.rpow_natCast_mul (by norm_num) m (-p)).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [mul_le_mul_of_nonneg_left hε'.le (Nat.cast_nonneg (α := ℝ) m)])

end CantorSpectrum
