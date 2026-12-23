module

public import CantorSpectrum.CommonTranslation

/-! Coding rational approximations and recovering runs of nonzero coefficients. -/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal

namespace CantorSpectrum.Random

variable {A n F L m C : ℕ} {S : ℤ}

def box (R : ℕ) (x : ℝ) : Fin (2 * R + 1) :=
  ⟨min (2 * R) (⌊x⌋ + R).toNat, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem box_close {R : ℕ} {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R)
    (h : box R x = box R y) : |x-y| < 1 := by
  have hl (z : ℝ) (hz : |z| ≤ R) : -(R:ℤ) ≤ ⌊z⌋ ∧ ⌊z⌋ ≤ R := by
    exact ⟨Int.le_floor.mpr (by push_cast; exact (abs_le.mp hz).1),
      by exact_mod_cast ((Int.floor_le z).trans (abs_le.mp hz).2)⟩
  have he := congrArg Fin.val h
  simp only [box] at he
  have := hl x hx
  have := hl y hy
  exact Int.abs_sub_lt_one_of_floor_eq_floor (by omega)

theorem separate_rat {q q' : ℚ} (hq : q.den < 2^(m+1)) (hq' : q'.den < 2^(m+1))
    (h : |((q:ℝ) - q') * 2 ^ (2*m+2)| < 1) : q = q' := by
  have hq₀ : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hq₁ : 0 < (q'.den : ℝ) := by exact_mod_cast q'.den_pos
  have hle : (q.den : ℝ) * q'.den ≤ 2 ^ (2*m+2) := by
    rw [show 2*m+2 = (m+1)+(m+1) by omega, pow_add]
    exact_mod_cast Nat.mul_le_mul hq.le hq'.le
  have he : ((q:ℝ) - q') * ((q.den : ℝ)*q'.den) =
      ((q.num * (q'.den:ℤ) - q'.num * (q.den:ℤ) : ℤ) : ℝ) := by
    rw [Rat.cast_def,Rat.cast_def]
    push_cast
    field_simp
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(2*m+2))] at h
  have hs : |((q.num * (q'.den:ℤ) - q'.num * (q.den:ℤ) : ℤ) : ℝ)| < 1 := by
    rw [← he,abs_mul,abs_of_pos (by positivity : 0 < (q.den : ℝ)*q'.den)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (abs_nonneg _)) h
  have hz : q.num * (q'.den:ℤ) - q'.num * (q.den:ℤ) = 0 := by
    by_contra hn
    exact hs.not_ge (by exact_mod_cast Int.one_le_abs hn)
  rw [hz,Int.cast_zero] at he
  exact Rat.cast_injective (α := ℝ) (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity)))

theorem recover_run {b b' : Path} {d d' : ℕ → ℤ} (hS : S ≠ 0) (ha : A ≤ n)
    (h : ∀ j, A ≤ j → j < n → d j = S * bit b j)
    (h' : ∀ j, A ≤ j → j < n → d' j = S * bit b' j)
    (hb : takeBits A b = takeBits A b')
    (hz : prefixValue d A = prefixValue d' A)
    (hn : prefixValue d n = prefixValue d' n) :
    takeBits n b = takeBits n b' := by
  have step (a : Path) (f : ℕ → ℤ) (hf : ∀ j, A ≤ j → j < n → f j = S * bit a j) :
      prefixValue f n - prefixValue f A =
        S * (prefixValue (bit a) n - prefixValue (bit a) A) := by
    unfold prefixValue
    rw [← sum_range_add_sum_Ico _ ha, ← sum_range_add_sum_Ico (fun i => (bit a i:ℝ) / 2^(i+1)) ha,
      add_sub_cancel_left, add_sub_cancel_left,mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [hf j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2,Int.cast_mul,mul_div_assoc]
  have hA : prefixValue (bit b) A = prefixValue (bit b') A := by
    apply sum_congr rfl
    intro j hj
    have he : b j = b' j := congrFun hb ⟨j,mem_range.mp hj⟩
    simp [bit,he]
  have he := step b d h
  rw [hn,hz,hA,step b' d' h'] at he
  exact takeBits_of_eq (sub_left_inj.mp (mul_left_cancel₀
    (show (S:ℝ) ≠ 0 by exact_mod_cast hS) he.symm))

/-- At one denominator scale, all exceptional choices fit this three-run shape.
The middle coefficient may vanish and the last run may have length zero. -/
structure Test (A n F L m C : ℕ) (S : ℤ) where
  b : Path
  d : ℕ → ℤ
  q : ℚ
  a : ℤ
  den : q.den < 2^(m+1)
  middle : |a| ≤ C
  bound : ∀ i, |(d i:ℝ)| ≤ C
  err : |prefixValue d L - q| ≤ (C:ℝ) / 2 ^ L
  first : ∀ i, A ≤ i → i < n → d i = S * bit b i
  second : ∀ i, n ≤ i → i < F → d i = a * bit b i
  third : ∀ i, F ≤ i → i < L → d i = S * bit b i

namespace Test
variable (u v : Test A n F L m C S)

def z (j : ℕ) := prefixValue u.d j

theorem z_bound (j : ℕ) : |u.z j| ≤ C * (2:ℝ) := by
  have hb : |binary u.d| ≤ C := by simpa using binary_error u.bound 0
  have he : |binary u.d - u.z j| ≤ C := (binary_error u.bound j).trans
    (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
  rw [abs_sub_comm] at he
  linarith [abs_sub_abs_le_abs_sub (u.z j) (binary u.d)]

theorem residual_bound {j : ℕ} (hj : j ≤ L) :
    |u.z j - u.q| ≤ (3*C:ℝ) / 2 ^ j := by
  have he : |u.z j - binary u.d| ≤ (C:ℝ) / 2 ^ j := by
    rw [abs_sub_comm]; exact binary_error u.bound j
  have hb : |binary u.d - u.z L| ≤ (C:ℝ) / 2 ^ L := binary_error u.bound L
  have hu : (C:ℝ) / 2 ^ L ≤ C / 2 ^ j := by gcongr; norm_num
  have hm : |u.z L - u.q| ≤ (C:ℝ) / 2 ^ L := u.err
  exact (abs_sub_le _ (binary u.d) _).trans ((add_le_add he
    ((abs_sub_le _ (u.z L) _).trans (add_le_add (hb.trans hu) (hm.trans hu)))).trans_eq (by ring))

def res (j : ℕ) : Fin (2*(3*C)+1) := box (3*C) ((u.z j - u.q) * 2 ^ j)

theorem residual_eq {j : ℕ} (hj : j ≤ L) (hq : u.q = v.q) (he : u.res j = v.res j) :
    u.z j = v.z j := by
  have hb (w : Test A n F L m C S) :
      |(w.z j - w.q) * 2 ^ j| ≤ ((3*C : ℕ):ℝ) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^j)]
    push_cast
    exact (le_div_iff₀ (by positivity)).mp (w.residual_bound hj)
  have hh := box_close (hb u) (hb v) he
  rw [hq,← sub_mul, sub_sub_sub_cancel_right,sub_mul] at hh
  obtain ⟨p,hp⟩ := prefix_grid u.d j
  obtain ⟨q,hq⟩ := prefix_grid v.d j
  change u.z j * 2^j = p at hp
  change v.z j * 2^j = q at hq
  rw [hp,hq,← Int.cast_sub] at hh
  have hz : p - q = 0 := by
    by_contra hn
    exact hh.not_ge (by exact_mod_cast Int.one_le_abs hn)
  exact mul_right_cancel₀ (by positivity : (2:ℝ)^j ≠ 0) (hp.trans
    ((congrArg Int.cast (sub_eq_zero.mp hz)).trans hq.symm))

def ratCode (j : ℕ) : Fin (2*(3*C*2^(2*m+2-j))+1) :=
  box _ (((u.q:ℝ) - u.z j) * 2 ^ (2*m+2))

theorem ratCode_eq {j : ℕ} (hj : j ≤ L) (hz : u.z j = v.z j)
    (he : u.ratCode j = v.ratCode j) : u.q = v.q := by
  have hb (w : Test A n F L m C S) :
      |((w.q:ℝ) - w.z j) * 2 ^ (2*m+2)| ≤ ((3*C*2^(2*m+2-j) : ℕ):ℝ) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(2*m+2)), abs_sub_comm]
    push_cast
    apply (mul_le_mul_of_nonneg_right (w.residual_bound hj) (by positivity)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc (3 * (C:ℝ)),← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hh := box_close (hb u) (hb v) he
  rw [hz,← sub_mul,sub_sub_sub_cancel_right] at hh
  exact separate_rat u.den v.den hh

end Test
end CantorSpectrum.Random
