module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Counting the preimages of an integer weighted sum on a finite binary grid.
Run 0 contains the least significant digits. Run lengths may be truncated. -/

@[expose] public section

open Finset

namespace CantorSpectrum.Blocks

abbrev Digits {u : ℕ} (l : Fin u → ℕ) := (i : Fin u) → Fin (2 ^ l i)

def value : {u : ℕ} → (l : Fin u → ℕ) → (Fin u → ℤ) → Digits l → ℤ
  | 0, _, _, _ => 0
  | _ + 1, l, a, x =>
    a 0 * (x 0).val + (↑(2 ^ l 0 : ℕ) : ℤ) *
      value (Fin.tail l) (Fin.tail a) (fun i => x i.succ)

/-- For a zero coefficient retain the whole run. Otherwise retain one quotient. -/
def code (a : ℤ) (d x : ℕ) : ℕ := if a = 0 then x else a.natAbs * x / d

def lost (a : ℤ) (k : ℕ) : ℕ := if a = 0 then k else 0

theorem code_lt {C : ℕ} (hC : 1 ≤ C) {a : ℤ} (ha : a.natAbs ≤ C)
    {k x : ℕ} (hx : x < 2 ^ k) : code a (2 ^ k) x < C * 2 ^ lost a k := by
  by_cases h : a = 0
  · simp only [code, lost, h, ↓reduceIte]
    exact hx.trans_le (Nat.le_mul_of_pos_left _ hC)
  · simp only [code, lost, h, ↓reduceIte, pow_zero, mul_one]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      ((Nat.mul_le_mul_right _ ha).trans_lt (Nat.mul_lt_mul_of_pos_left hx hC))

theorem recover {a p q : ℤ} {d x y : ℕ} (hd : 0 < d)
    (he : a * x + d * p = a * y + d * q) (hc : code a d x = code a d y) :
    x = y ∧ p = q := by
  have hxy : x = y := by
    by_cases h : a = 0
    · simpa [code, h] using hc
    simp only [code, h, ↓reduceIte] at hc
    have hr : (a.natAbs : ℤ) * x % d = (a.natAbs : ℤ) * y % d := by
      rw [Int.natCast_natAbs]
      rcases le_total 0 a with ha | ha
      · rw [abs_of_nonneg ha]
        simpa only [Int.add_mul_emod_self_left] using congrArg (fun z : ℤ => z % d) he
      · rw [abs_of_nonpos ha]
        have he' : -a * x + d * (-p) = -a * y + d * (-q) := by linarith
        simpa only [Int.add_mul_emod_self_left] using congrArg (fun z : ℤ => z % d) he'
    have hr' : a.natAbs * x % d = a.natAbs * y % d := by exact_mod_cast hr
    apply Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr h)
    calc
      _ = _ := (Nat.mod_add_div (a.natAbs * x) d).symm
      _ = _ := by rw [hc, hr', Nat.mod_add_div]
  subst y
  exact ⟨rfl, mul_left_cancel₀ (by positivity : (d : ℤ) ≠ 0) (add_left_cancel he)⟩

theorem recover_all {u : ℕ} {l : Fin u → ℕ} {a : Fin u → ℤ} {x y : Digits l}
    (he : value l a x = value l a y)
    (hc : ∀ i, code (a i) (2 ^ l i) (x i).val = code (a i) (2 ^ l i) (y i).val) :
    x = y := by
  induction u with
  | zero => exact funext fun i => Fin.elim0 i
  | succ u ih =>
    rw [value, value] at he
    obtain ⟨h₀, ht⟩ := recover (by positivity) he (hc 0)
    have htail := ih ht (fun i => hc i.succ)
    funext i
    exact Fin.cases (motive := fun i => x i = y i) (Fin.ext h₀) (fun j => congrFun htail j) i

variable {u : ℕ} (l : Fin u → ℕ) (a : Fin u → ℤ)

theorem card_digits : Fintype.card (Digits l) = 2 ^ ∑ i, l i := by
  simp only [Digits, Fintype.card_pi, Fintype.card_fin, prod_pow_eq_pow_sum]

/-- A point mass on the uniform grid has at most C^u 2^Z preimages.
Here Z counts all digits in runs whose coefficient is zero. -/
theorem fiber_bound {C : ℕ} (hC : 1 ≤ C) (ha : ∀ i, (a i).natAbs ≤ C) (b : ℤ) :
    Fintype.card {x : Digits l // value l a x = b} ≤ C ^ u * 2 ^ ∑ i, lost (a i) (l i) := by
  let f : {x : Digits l // value l a x = b} → ((i : Fin u) → Fin (C * 2 ^ lost (a i) (l i))) :=
    fun x i => ⟨code (a i) (2 ^ l i) (x.val i).val, code_lt hC (ha i) (x.val i).isLt⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (recover_all (x.property.trans y.property.symm)
      (fun i => congrArg Fin.val (congrFun h i)))
  apply (Fintype.card_le_of_injective f hf).trans
  simp only [Fintype.card_pi, Fintype.card_fin, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, prod_pow_eq_pow_sum, le_refl]

end CantorSpectrum.Blocks
