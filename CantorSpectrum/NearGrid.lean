module

public import CantorSpectrum.Recovery
public import CantorSpectrum.Determinant

/-! Recover a nearby rational and a dyadic prefix even when a zero run
reaches the digit cutoff. Exact equality is counted separately. -/

@[expose] public section
noncomputable section

open Filter Finset

namespace CantorSpectrum.Random

variable {A n F L m C : ℕ} {S : ℤ}

def slot (D q B b p : ℤ) : ℤ :=
  B * |q*b-D*p| - ((D.gcd q : ℤ)*b / D) - 1

private theorem slot_bounds {D q b p : ℤ} {B H : ℕ} (hD : 0 < D)
    (hb : 0 ≤ b ∧ b < B * D)
    (hr : 0 < |q*b-D*p| ∧ |q*b-D*p| ≤ H) :
    0 ≤ slot D q B b p ∧ slot D q B b p < B * (H:ℤ) := by
  let g : ℤ := D.gcd q
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left q hD.ne'
  have hd : g ∣ |q*b-D*p| := (dvd_abs _ _).mpr
    (dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_right D q) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left D q) _))
  have hlo := mul_le_mul_of_nonneg_left (Int.le_of_dvd hr.1 hd) (Nat.cast_nonneg B : (0:ℤ) ≤ B)
  have hhi := mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg B : (0:ℤ) ≤ B)
  have hk : g*b/D < B*g := (Int.ediv_lt_iff_lt_mul hD).mpr (by
    rw [mul_comm (B:ℤ) g, mul_assoc]
    exact mul_lt_mul_of_pos_left hb.2 hg)
  have hz := Int.ediv_nonneg (mul_nonneg hg.le hb.1) hD.le
  change 0 ≤ (B:ℤ) * |q*b-D*p| - g*b/D - 1 ∧ (B:ℤ) * |q*b-D*p| - g*b/D - 1 < B*H
  omega

private theorem slot_recover {D q b p b' p' : ℤ} {B : ℕ} (hD : 0 < D)
    (hb : 0 ≤ b ∧ b < B * D) (hb' : 0 ≤ b' ∧ b' < B * D)
    (hs : 0 < q*b-D*p ↔ 0 < q*b'-D*p')
    (he : slot D q B b p = slot D q B b' p') : b = b' ∧ p = p' := by
  let g : ℤ := D.gcd q
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left q hD.ne'
  have hd (z a : ℤ) : g ∣ |q*z-D*a| := (dvd_abs _ _).mpr
    (dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_right D q) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left D q) _))
  have hk (z : ℤ) (hz : 0 ≤ z ∧ z < B*D) : 0 ≤ g*z/D ∧ g*z/D < B*g :=
    ⟨Int.ediv_nonneg (mul_nonneg hg.le hz.1) hD.le, (Int.ediv_lt_iff_lt_mul hD).mpr (by
      rw [mul_comm (B:ℤ) g, mul_assoc]
      exact mul_lt_mul_of_pos_left hz.2 hg)⟩
  have hu (z a w c : ℤ) (h : |q*z-D*a| < |q*w-D*c|) :
      (B:ℤ)*|q*z-D*a| + B*g ≤ B*|q*w-D*c| := by
    have h' := mul_le_mul_of_nonneg_left (Int.le_of_dvd (sub_pos.mpr h)
      (dvd_sub (hd w c) (hd z a))) (Nat.cast_nonneg B : (0:ℤ) ≤ B)
    rw [mul_sub] at h'
    linarith
  have hx := hk b hb
  have hy := hk b' hb'
  change (B:ℤ)*|q*b-D*p| - g*b/D - 1 = B*|q*b'-D*p'| - g*b'/D - 1 at he
  have ha : |q*b-D*p| = |q*b'-D*p'| := by
    rcases lt_trichotomy |q*b-D*p| |q*b'-D*p'| with h|h|h
    · linarith [hu b p b' p' h]
    · exact h
    · linarith [hu b' p' b p h]
  have heq : q*b-D*p = q*b'-D*p' := by
    rcases abs_eq_abs.mp ha with h|h
    · exact h
    · omega
  have hk' : g*b/D = g*b'/D := by rw [ha] at he; omega
  have hmod : g*b % D = g*b' % D := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.dvd_iff_emod_eq_zero.mp
    refine ⟨D.gcdA q * (b-b') + D.gcdB q * (p-p'), ?_⟩
    dsimp [g]
    rw [Int.gcd_eq_gcd_ab]
    linear_combination D.gcdB q * heq
  have h₁ : b = b' := by
    apply mul_left_cancel₀ hg.ne'
    have h := Int.emod_add_mul_ediv (g*b) D
    rw [hmod,hk',Int.emod_add_mul_ediv] at h
    exact h.symm
  rw [h₁] at heq
  exact ⟨h₁,mul_left_cancel₀ hD.ne' (sub_right_inj.mp heq)⟩

namespace Test

variable (u v : Test A n F L m C S)

def num (j : ℕ) : ℤ := (prefix_grid u.d j).choose

theorem num_eq (j : ℕ) : u.z j * 2 ^ j = u.num j := (prefix_grid u.d j).choose_spec

theorem num_bound (j : ℕ) : |u.num j| ≤ (2*C:ℤ) * 2^j := by
  have he := mul_le_mul_of_nonneg_right (u.z_bound j) (by positivity : (0:ℝ) ≤ 2^j)
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^j), ← abs_mul, u.num_eq] at he
  rw [mul_comm (C:ℝ) 2, abs_of_pos (by positivity : (0:ℝ) < 2^j)] at he
  exact_mod_cast he

def gapSize (C n m F : ℕ) := (3*C * 2^(n+(m+1))) / 2^F

theorem zero_run (hn : n ≤ F) (ha : u.a = 0) : u.z n = u.z F := by
  apply sum_subset (range_mono hn)
  intro j hj hj'
  simp [u.second j (Nat.le_of_not_lt (mt mem_range.mpr hj')) (mem_range.mp hj),ha]

theorem det_bound (hn : n ≤ F) (hf : F ≤ L) (ha : u.a = 0) :
    |(u.q.den:ℤ)*u.num n - (2:ℤ)^n*u.q.num| ≤ gapSize C n m F := by
  have he := u.residual_bound hf
  rw [← u.zero_run hn ha] at he
  have hd : (u.q.den:ℝ) ≤ 2^(m+1) := by exact_mod_cast u.den.le
  have hnum : (u.q:ℝ) * u.q.den = u.q.num := by exact_mod_cast u.q.mul_den_eq_num
  have h : |(u.q.den:ℝ)*u.num n - 2^n*u.q.num| ≤ 3*C * 2^(n+(m+1)) / 2^F := by
    rw [← u.num_eq,← hnum,show (u.q.den:ℝ)*(u.z n * 2^n) - 2^n*(u.q*u.q.den) =
      (u.z n-u.q)*2^n*u.q.den by ring, abs_mul, abs_mul, Nat.abs_cast,
      abs_of_pos (by positivity : (0:ℝ) < 2^n)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity)) hd (by positivity)
      (by positivity)).trans
    rw [pow_add (2:ℝ) n (m+1)]
    apply le_of_eq; ring
  rw [le_div_iff₀ (by positivity)] at h
  let z := (u.q.den:ℤ)*u.num n - (2:ℤ)^n*u.q.num
  have ht : z.natAbs * 2^F ≤ 3*C*2^(n+(m+1)) := by
    have hu : (z.natAbs:ℝ) = |(u.q.den:ℝ)*u.num n - 2^n*u.q.num| := by
      simp [z]
    rw [← hu] at h
    exact_mod_cast h
  have hu := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^F)).mpr ht
  change |z| ≤ _
  rw [← Int.natCast_natAbs]
  exact_mod_cast hu

theorem dyadic_exact (he : (u.q.den:ℤ)*u.num n - (2:ℤ)^n*u.q.num = 0) :
    u.z n = u.q ∧ ∃ p : ℤ, (u.q:ℝ) * 2^(m+1) = p := by
  have hden : 0 < (u.q.den:ℝ) := by exact_mod_cast u.q.den_pos
  have he' : (u.q.den:ℝ)*u.num n = (2:ℝ)^n*u.q.num := by exact_mod_cast sub_eq_zero.mp he
  have hnum : (u.q:ℝ) * u.q.den = u.q.num := by exact_mod_cast u.q.mul_den_eq_num
  have hz : u.z n = u.q := by
    apply mul_right_cancel₀ (by positivity : 2^n*(u.q.den:ℝ) ≠ 0)
    rw [← mul_assoc, u.num_eq, mul_comm (u.num n:ℝ), he', ← hnum]; ring
  refine ⟨hz,?_⟩
  have hq : u.q = (u.num n:ℚ) / ((2^n:ℕ):ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [← hz,eq_div_iff (by positivity),u.num_eq]
  have hd : (u.q.den:ℤ) ∣ ((2^n:ℕ):ℤ) := by
    rw [hq]
    simpa [← Rat.intCast_div_eq_divInt] using Rat.den_dvd (u.num n) (2^n:ℕ)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show u.q.den ∣ 2^n by exact_mod_cast hd)
  have ht : k ≤ m+1 := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp
    (hk ▸ u.den) |>.le
  refine ⟨u.q.num * 2^(m+1-k),?_⟩
  rw [← Nat.add_sub_of_le ht, pow_add]
  rw [hk] at hnum
  push_cast at hnum ⊢
  rw [← mul_assoc,hnum]
  congr 2
  omega


abbrev MissKey (C n m F : ℕ) :=
  Fin (2^(m+1)) × Bool × Fin ((4*C+1)*gapSize C n m F)

def delta := (u.q.den:ℤ)*u.num n - (2:ℤ)^n*u.q.num
def shifted := u.num n + (2*C:ℤ) * 2^n
def shiftedNum := u.q.num + (2*C:ℤ) * u.q.den
def posSlot := slot (2^n) u.q.den (4*C+1) u.shifted u.shiftedNum

theorem shift_bounds : 0 ≤ u.shifted ∧ u.shifted < ((4*C+1 : ℕ):ℤ) * 2^n := by
  have h := abs_le.mp (u.num_bound n)
  unfold shifted
  push_cast
  constructor <;> linarith [show (0:ℤ) < 2^n by positivity]

theorem shift_eq : (u.q.den:ℤ) * u.shifted - 2^n * u.shiftedNum = u.delta := by
  unfold shifted shiftedNum delta
  ring

def miss (hn : n ≤ F) (hf : F ≤ L) (ha : u.a = 0) (hd : u.delta ≠ 0) : MissKey C n m F :=
  (⟨u.q.den,u.den⟩,decide (0 < u.delta),⟨u.posSlot.toNat,by
    have h := slot_bounds (by positivity : (0:ℤ)<2^n) u.shift_bounds
      (q := (u.q.den:ℤ)) (p := u.shiftedNum) (H := gapSize C n m F)
      (by rw [u.shift_eq]; exact ⟨abs_pos.mpr hd,u.det_bound hn hf ha⟩)
    push_cast at h
    apply (Int.toNat_lt (by exact h.1)).mpr
    push_cast
    exact h.2⟩)

theorem miss_recover (hn : n ≤ F) (hf : F ≤ L)
    {ha : u.a = 0} {ha' : v.a = 0} {hd : u.delta ≠ 0} {hd' : v.delta ≠ 0}
    (he : u.miss hn hf ha hd = v.miss hn hf ha' hd') : u.z n = v.z n ∧ u.q = v.q := by
  have hq : u.q.den = v.q.den := congrArg (fun a => a.1.val) he
  have hs : 0 < u.delta ↔ 0 < v.delta := by
    simpa [miss] using congrArg (fun a => a.2.1) he
  have hk : u.posSlot.toNat = v.posSlot.toNat := congrArg (fun a => a.2.2.val) he
  have hlo (w : Test A n F L m C S) (ha : w.a = 0) (hd : w.delta ≠ 0) : 0 ≤ w.posSlot := by
    have h := slot_bounds (by positivity : (0:ℤ)<2^n) w.shift_bounds
      (q := (w.q.den:ℤ)) (p := w.shiftedNum) (H := gapSize C n m F)
      (by rw [w.shift_eq]; exact ⟨abs_pos.mpr hd,w.det_bound hn hf ha⟩)
    simpa [posSlot] using h.1
  have heq : u.posSlot = v.posSlot := by
    have := hlo u ha hd
    have := hlo v ha' hd'
    omega
  unfold posSlot at heq
  rw [hq] at heq
  rw [← u.shift_eq, ← v.shift_eq,hq] at hs
  obtain ⟨hb,hp⟩ := slot_recover (by positivity : (0:ℤ) < 2^n)
    u.shift_bounds v.shift_bounds hs (by simpa using heq)
  unfold shifted at hb
  unfold shiftedNum at hp
  rw [hq] at hp
  have hn' := add_right_cancel hb
  have hn'' := add_right_cancel hp
  constructor
  · apply mul_right_cancel₀ (by positivity : (2:ℝ)^n ≠ 0)
    rw [u.num_eq,v.num_eq,hn']
  · exact (Rat.num_div_den _).symm.trans (by rw [hq,hn'',Rat.num_div_den])

end Test
end CantorSpectrum.Random
