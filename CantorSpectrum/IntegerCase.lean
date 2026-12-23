module

public import CantorSpectrum.FloorLower
public import CantorSpectrum.Subsequence
public import ReciprocalFloorSeries.IntegerExact
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Encodable
import ReciprocalFloorSeries.Stability

/-! The integer-base comparison in Section 6. The signs and the reduced-fraction
definition of the exponent are those of the Cantor construction itself. -/
@[expose] public section
noncomputable section
open Filter Finset
open scoped ENNReal

namespace CantorSpectrum

variable {b r : ℕ} {x : Fin r → Path} {c : Fin r → ℚ}

open Classical in
/-- Classification for a nonzero rational vector at an integer base. -/
def integerPrediction (d : ℕ) (c : Fin r → ℚ) : ℝ≥0∞ :=
  if (∑ i, c i) = 0 then ∞ else if ∃ i, 2*c i = ∑ j, c j then (d:ℝ≥0∞)^2 else d

private theorem finite_letters (e : Listing) (x : Fin r → Path) (c : Fin r → ℚ) :
    (Set.range (coeff e x c)).Finite :=
  (Set.finite_range (signed c)).subset (by
    rintro _ ⟨n, rfl⟩
    exact ⟨row e x n, rfl⟩)

private theorem as_integer_series (b : ℕ) (a : ℕ → ℚ) :
    series b a = ReciprocalFloorSeries.series b a := by
  change ReciprocalFloorSeries.series ((b:ℚ):ℝ) a = _
  rw [Rat.cast_natCast]

/-- One multiplier clears the rational vector. At each retained stage the
last denominator is a multiple of every earlier one and clears the partial sum. -/
theorem integer_partial_sum {d : ℕ} (hb : 1 < b) (hd : 1 ≤ d) (e : Listing)
    (hx : Function.Injective x) (hc : c ≠ 0) :
    let a := coeff e x c
    let j := retained a
    ∃ q : ℚ, q ≠ 0 ∧ (∀ i, ∃ z : ℤ, q * c i = z) ∧ ∀ ℓ : ℕ,
      (∀ i ≤ ℓ, b^(d^j i) ∣ b^(d^j ℓ)) ∧
      ∃ z : ℤ, (b:ℚ)^(d^j ℓ) * (∑ i ∈ range (ℓ+1),
        q*a (j i-1) / (b:ℚ)^(d^j i)) = z := by
  classical
  intro a j
  obtain ⟨q,hq,hz⟩ := clear_denominators (Set.finite_range c)
  refine ⟨q,hq,hz,?_⟩
  choose z hz' using hz
  let u (n : ℕ) : ℤ := ∑ i, if row e x n i then -z i else z i
  have hu (n : ℕ) : q*a n = u n := by
    unfold a coeff signed u
    rw [mul_sum,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp [hz']
  have hj : StrictMono j := fun _ _ hij ↦
    Nat.add_lt_add_right (Nat.nth_strictMono
      (Nat.frequently_atTop_iff_infinite.mp (coeff_frequent e hx hc)) hij) 1
  intro ℓ
  have hle : ∀ i ≤ ℓ, d^j i ≤ d^j ℓ :=
    fun i hi ↦ pow_le_pow_right₀ hd (hj.monotone hi)
  refine ⟨fun i hi ↦ pow_dvd_pow b (hle i hi),
    ∑ i ∈ range (ℓ+1), (b:ℤ)^(d^j ℓ - d^j i) * u (j i-1),?_⟩
  rw [mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  have hb₀ : (0:ℚ) < b := by exact_mod_cast zero_lt_one.trans hb
  rw [hu,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    pow_sub₀ _ hb₀.ne' (hle i (Nat.le_of_lt_succ (mem_range.mp hi)))]
  ring

/-- The gap formula for the genuine signed linear combination in the paper. -/
theorem integer_gap_formula (hb : 1 < b) (e : Listing) (hx : Function.Injective x)
    (hc : c ≠ 0) :
    exponent (∑ i, (c i:ℝ) * point b e (x i)) =
      limsup (fun k ↦ ENNReal.ofReal ((3:ℝ)^
        (retained (coeff e x c) (k+1) - retained (coeff e x c) k))) atTop := by
  rw [← series_coeff (show (1:ℚ) < b by exact_mod_cast hb), as_integer_series, exponent_eq]
  exact ReciprocalFloorSeries.integer_base_exact hb (finite_letters e x c)
    (coeff_frequent e hx hc)

/-- Arbitrary rational coefficients, including zero entries and total sum zero. -/
theorem integer_linear (hb : 1 < b) (e : Listing) (hx : Function.Injective x)
    (hc : c ≠ 0) :
    let z := ∑ i, (c i:ℝ) * point b e (x i)
    Irrational z ∧ exponent z = integerPrediction 3 c := by
  have hb' : (1:ℚ) < b := by exact_mod_cast hb
  refine ⟨(floor_linear_lower hb' e hx hc).1, ?_⟩
  rw [← series_coeff hb', as_integer_series, exponent_eq]
  have hf := finite_letters e x c
  have plain : ∀ n, n ∉ Set.range marker → coeff e x c n = ∑ i, c i :=
    fun _ hn ↦ signed_plain c (row_plain e x hn)
  unfold integerPrediction
  split
  next hs =>
    exact ReciprocalFloorSeries.integer_base_sparse hb hf (coeff_frequent e hx hc)
      (marker_sparse.mono fun n hn ↦ by
        by_contra h
        exact hn ((plain n h).trans hs))
  next hs =>
    split
    next h =>
      have hzero : Sparse (fun n ↦ coeff e x c n = 0) := marker_sparse.mono fun n hz ↦ by
        by_contra hn
        exact hs ((plain n hn).symm.trans hz)
      norm_num
      exact ReciprocalFloorSeries.integer_base_isolated hb hf hzero.next
        ((omitted_iff e hx hs).mpr h)
    next h =>
      exact ReciprocalFloorSeries.integer_base_full hb hf
        (not_frequently.mp (mt (omitted_iff e hx hs).mp h))

/-- The law holds simultaneously on the entire image of the prefix-sign map. -/
theorem integer_cantor (hb : 1 < b) (e : Listing) :
    let K := Set.range (point b e)
    Nonempty (Path ≃ₜ K) ∧
    ∀ {r : ℕ} (x : Fin r → K), Function.Injective x →
      ∀ c : Fin r → ℚ, c ≠ 0 →
        let z := ∑ i, (c i : ℝ) * (x i : ℝ)
        Irrational z ∧ exponent z = integerPrediction 3 c := by
  have hb' : (1:ℚ) < b := by exact_mod_cast hb
  let f := Equiv.ofInjective (point b e) (floor_point_injective hb' e)
  have he : ∀ y : Set.range (point b e), point b e (f.symm y) = y.val :=
    fun y ↦ congrArg Subtype.val (f.apply_symm_apply y)
  refine ⟨(floor_cantor_lower hb' e).1, ?_⟩
  intro r x hx c hc
  have h := integer_linear hb e (f.symm.injective.comp hx) hc
  simpa only [Function.comp_def, he] using h

theorem integer_point (hb : 1 < b) (e : Listing) (x : Path) :
    exponent (point b e x) = 3 := by
  have hi : Function.Injective (fun _ : Fin 1 ↦ x) := fun _ _ _ ↦ Subsingleton.elim _ _
  have h := (integer_linear hb e hi (c := fun _ ↦ 1)
    (by intro h; simpa using congrFun h 0)).2
  simpa [integerPrediction] using h

theorem integer_sum (hb : 1 < b) (e : Listing) {x y : Path} (hxy : x ≠ y) :
    exponent (point b e x + point b e y) = 9 := by
  have hi : Function.Injective ![x,y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy]
  have h := (integer_linear hb e hi (c := ![1,1])
    (by intro h; simpa using congrFun h 0)).2
  norm_num [integerPrediction, Fin.sum_univ_two, Fin.exists_fin_two] at h
  exact h

theorem integer_difference (hb : 1 < b) (e : Listing) {x y : Path} (hxy : x ≠ y) :
    exponent (point b e x - point b e y) = ∞ :=
  floor_difference (by exact_mod_cast hb) e hxy

/-! For d = 2 the ordinary truncation bound loses a power of the rational
denominator. We use short polynomial multiples chosen by their Hankel rows. -/

namespace DoublePower
variable {f c' : ℕ → ℤ} {L m n t D : ℕ}

/-- Digit t is attached to the power t+1. -/
private def lacunary (f : ℕ → ℤ) : Prop := ∀ t, f t ≠ 0 → ∃ k : ℕ, t+1 = 2^k

private def hankel (f : ℕ → ℤ) (m : ℕ) (c : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ i ∈ range m, c i * f (t+i)

private theorem off_pivot (hf : lacunary f) (hl : f (L-1) ≠ 0) (hL : 0 < L)
    (ht : L < 2*(t+1)) (ht' : t+1 < 2*L) (hne : t+1 ≠ L) : f t = 0 := by
  by_contra hz
  obtain ⟨i,hi⟩ := hf t hz
  obtain ⟨j,hj⟩ := hf _ hl
  rw [Nat.sub_add_cancel hL] at hj
  rcases lt_trichotomy i j with h|h|h
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j from h)
    rw [pow_succ] at h'
    omega
  · subst j; omega
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ i from h)
    rw [pow_succ] at h'
    omega

private theorem pivot (hf : lacunary f) (hl : f (L-1) ≠ 0) (hL : m ≤ L)
    {i : ℕ} (hi : i < m) (hz : 2*i < L ∨ ∀ j < i, c' j = 0) :
    hankel f m c' (L-1-i) = c' i * f (L-1) := by
  unfold hankel
  rw [sum_eq_single_of_mem i (mem_range.mpr hi), Nat.sub_add_cancel (by omega : i ≤ L-1)]
  intro j hj hji
  rw [mem_range] at hj
  rcases lt_or_gt_of_ne hji with h|h
  · rcases hz with h₁|h₁
    · rw [off_pivot hf hl (by omega) (by omega) (by omega) (by omega),mul_zero]
    · rw [h₁ j h,zero_mul]
  · rw [off_pivot hf hl (by omega) (by omega) (by omega) (by omega),mul_zero]

/-- For a nonzero polynomial of degree below L, some row before L survives. -/
private theorem survives (hf : lacunary f) (hl : f (L-1) ≠ 0) (hL : m ≤ L)
    (hc : ∃ i < m, c' i ≠ 0) : ∃ t < L, hankel f m c' t ≠ 0 := by
  obtain ⟨hi,hne⟩ := Nat.find_spec hc
  refine ⟨L-1-Nat.find hc,by omega,?_⟩
  rw [pivot hf hl hL hi (.inr fun j hj ↦
    by_contra fun h ↦ Nat.find_min hc hj ⟨by omega, h⟩)]
  exact mul_ne_zero hne hl

/-- Every leading Hankel minor is nonsingular when every power of two occurs.
The outer antidiagonal leaves a smaller leading square of size L-m. -/
private theorem full_rank (hf : lacunary f) (hall : ∀ i : ℕ, f (2^i-1) ≠ 0)
    (hz : ∀ t < m, hankel f m c' t = 0) : ∀ i < m, c' i = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm]
    have he : ∃ k : ℕ, m ≤ 2^k := ⟨m,Nat.lt_two_pow_self.le⟩
    let L := 2^Nat.find he
    have hmL : m ≤ L := Nat.find_spec he
    have hL : L < 2*m := by
      cases hk : Nat.find he with
      | zero => unfold L; rw [hk,pow_zero]; omega
      | succ k =>
        have h₁ := Nat.find_min he (show k < Nat.find he by omega)
        unfold L; rw [hk,pow_succ]; omega
    have hl : f (L-1) ≠ 0 := hall _
    let p := L-m
    have hp : p < m := by unfold p; omega
    have hmid (i : ℕ) (hi : i < m) (hip : p ≤ i) (hiL : 2*i < L) : c' i = 0 := by
      have h := hz (L-1-i) (by unfold p at hip; omega)
      rw [pivot hf hl hmL hi (.inl hiL)] at h
      exact (mul_eq_zero.mp h).resolve_right hl
    have hsmall : ∀ t < p, hankel f p c' t = 0 := by
      intro t ht
      rw [← hz t (ht.trans hp)]
      refine sum_subset (range_mono hp.le) fun j hj hj' ↦ ?_
      rw [mem_range] at hj hj'
      by_cases h : 2*j < L
      · rw [hmid j hj (by omega) h,zero_mul]
      · unfold p at ht
        rw [off_pivot hf hl (by omega) (by omega) (by omega) (by omega),mul_zero]
    have hp' := ih p hp hsmall
    by_contra! hc
    obtain ⟨hi,hne⟩ := Nat.find_spec hc
    have hip : p ≤ Nat.find hc := le_of_not_gt (fun h ↦ hne (hp' _ h))
    have h := hz (L-1-Nat.find hc) (by unfold p at hip; omega)
    rw [pivot hf hl hmL hi (.inr fun j hj ↦
      by_contra fun h ↦ Nat.find_min hc hj ⟨by omega,h⟩)] at h
    exact mul_ne_zero hne hl h

private theorem short_polynomial (f : ℕ → ℤ) (hm : 0 < m) :
    ∃ c : ℕ → ℤ, (∃ i < m, c i ≠ 0) ∧ ∀ t < m-1, hankel f m c t = 0 := by
  let v (i : Fin m) (t : Fin (m-1)) := f (t.val+i.val)
  have h : ¬ LinearIndependent ℤ v := by
    intro hi
    have h := hi.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at h
    omega
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,hc,i,hi⟩ := h
  refine ⟨fun j ↦ if hj : j < m then c ⟨j,hj⟩ else 0, ⟨i,i.isLt,by simpa⟩,?_⟩
  intro t ht
  have h' := congrFun hc (⟨t,ht⟩ : Fin (m-1))
  rw [hankel,← Fin.sum_univ_eq_sum_range]
  simpa [v,Finset.sum_apply] using h'

/-- A polynomial of degree below D whose first nonzero row has index t. -/
private def certificate (f : ℕ → ℤ) (m d : ℕ) :=
  ∃ (D t : ℕ) (c : ℕ → ℤ), m-1 ≤ t ∧ D+t ≤ d*m ∧
    (∀ j < t, hankel f D c j = 0) ∧ hankel f D c t ≠ 0

private theorem full_certificate (hf : lacunary f) (hall : ∀ i : ℕ, f (2^i-1) ≠ 0)
    (hm : 0 < m) : certificate f m 2 := by
  obtain ⟨c,⟨i,hi,hne⟩,hz⟩ := short_polynomial f hm
  refine ⟨m,m-1,c,le_rfl,by omega,hz,?_⟩
  intro he
  apply hne
  apply full_rank hf hall _ i hi
  intro j hj
  rcases lt_or_ge j (m-1) with h|h
  · exact hz j h
  · rwa [show j = m-1 by omega]

private theorem isolated_certificate (hf : lacunary f)
    (hiso : ∀ i : ℕ, f (2^i-1) = 0 → f (2^(i+1)-1) ≠ 0)
    (hm : 0 < m) : certificate f m 4 := by
  have he : ∃ k : ℕ, m ≤ 2^k := ⟨m,Nat.lt_two_pow_self.le⟩
  have hu : 2^Nat.find he < 2*m := by
    cases hk : Nat.find he with
    | zero => simp; omega
    | succ k =>
      have h₁ := Nat.find_min he (show k < Nat.find he by omega)
      rw [pow_succ]; omega
  have hmL : m ≤ 2^Nat.find he := Nat.find_spec he
  obtain ⟨L,hL,hL',hl⟩ : ∃ L, m ≤ L ∧ L ≤ 4*m ∧ f (L-1) ≠ 0 := by
    by_cases h : f (2^Nat.find he-1) = 0
    · refine ⟨2^(Nat.find he+1),?_,?_,hiso _ h⟩ <;> rw [pow_succ] <;> omega
    exact ⟨_,hmL,by omega,h⟩
  by_cases h : L ≤ 3*m
  · obtain ⟨c,hc,hz⟩ := short_polynomial f hm
    have hs := survives hf hl hL hc
    obtain ⟨ht,ht'⟩ := Nat.find_spec hs
    refine ⟨m,Nat.find hs,c,le_of_not_gt (fun h ↦ ht' (hz _ h)),by omega,?_,ht'⟩
    exact fun j hj ↦ by_contra fun hn ↦ Nat.find_min hs hj ⟨by omega,hn⟩
  let c (i : ℕ) : ℤ := if i = L-m then 1 else 0
  have hh (j : ℕ) : hankel f (L-m+1) c j = f (j+(L-m)) := by
    rw [hankel, sum_eq_single_of_mem (L-m) (by simp)]
    · simp [c]
    · intro i _ hi; simp [c,hi]
  refine ⟨L-m+1,m-1,c,le_rfl,by omega,?_,?_⟩
  · intro j hj
    rw [hh]
    exact off_pivot hf hl (by omega) (by omega) (by omega) (by omega)
  · rw [hh,show m-1+(L-m) = L-1 by omega]
    exact hl

/-- The stage Xₙ equals b to the power 2^(n+1). -/
def stage (b n : ℕ) : ℕ := b ^ (2^(n+1) : ℕ)

def value (b : ℕ) (a : ℕ → ℚ) : ℝ := ∑' n, (a n:ℝ) / stage b n

def digit (a : ℕ → ℤ) (n t : ℕ) : ℤ :=
  let i := Nat.log 2 (t+1)
  if 2^i = t+1 then a (n+i) else 0

private theorem digit_pow (a : ℕ → ℤ) (n i : ℕ) :
    digit a n (2^i-1) = a (n+i) := by
  simp [digit,Nat.sub_add_cancel (Nat.one_le_pow i 2 (by decide)),Nat.log_pow (by decide : 1 < 2)]

private theorem digit_support (a : ℕ → ℤ) (n : ℕ) : lacunary (digit a n) := by
  intro t ht
  unfold digit at ht
  dsimp only at ht
  split at ht
  · exact ⟨_,by symm; assumption⟩
  · contradiction

private theorem digit_bound {a : ℕ → ℤ} {C : ℝ}
    (hc : ∀ n, |(a n:ℝ)| ≤ C) (n t : ℕ) : |(digit a n t:ℝ)| ≤ C := by
  unfold digit; dsimp only; split
  · apply hc
  · simpa using (abs_nonneg _).trans (hc 0)

private theorem stage_top (hb : 1 < b) : Tendsto (stage b) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hb).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
      (tendsto_add_atTop_nat 1))

private theorem stage_bound (hb : 1 < b) (n) : (2:ℝ) ≤ stage b n := by
  exact_mod_cast (show 2 ≤ stage b n from
    le_trans hb (Nat.le_self_pow (by positivity : (2:ℕ)^(n+1) ≠ 0) b))

private theorem stage_shift (b n j : ℕ) : stage b (n+j) = stage b n ^ (2^j : ℕ) := by
  unfold stage
  rw [← pow_mul,← pow_add,show n+j+1=n+1+j by omega]

private theorem value_summable (hb : 1 < b) {a : ℕ → ℚ} {C : ℝ}
    (hc : ∀ n, |(a n:ℝ)| ≤ C) :
    Summable (fun n ↦ (a n:ℝ) / stage b n) := by
  have h : (1:ℝ) < b := by exact_mod_cast hb
  have h₀ := zero_lt_one.trans h
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h)).mul_left C) ?_
  intro n
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, inv_pow, ← div_eq_mul_inv, stage, Nat.cast_pow]
  have hC := (abs_nonneg _).trans (hc n)
  exact div_le_div₀ hC (hc n) (by positivity) (pow_le_pow_right₀ h.le
    ((Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))))

private def evalDigits (X : ℝ) (f : ℕ → ℤ) : ℝ := ∑' i, (f i:ℝ)/X^i
variable {a : ℕ → ℤ} {X C : ℝ}

private theorem eval_sum (hX : 2 ≤ X) (hc : ∀ i, |(f i:ℝ)| ≤ C) :
    Summable (fun i ↦ (f i:ℝ)/X^i) ∧ |evalDigits X f| ≤ 2*C := by
  have hx : 0 < X := by linarith
  have hC := (abs_nonneg _).trans (hc 0)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (1/2))
    (by norm_num : (1:ℝ)/2 < 1)).mul_left C
  have h (i : ℕ) : ‖(f i:ℝ)/X^i‖ ≤ C*(1/2)^i := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx _), div_pow, one_pow, ← mul_div_assoc,
      mul_one]
    exact div_le_div₀ hC (hc i) (by positivity) (pow_le_pow_left₀ (by norm_num) hX _)
  have hs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) h hg.summable
  refine ⟨Summable.of_norm_bounded hg.summable h,?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum h hg.summable).trans_eq
    (hg.tsum_eq.trans (by ring)))

private theorem eval_head (hX : 2 ≤ X) (hc : ∀ i, |(f i:ℝ)| ≤ C) :
    evalDigits X f = f 0 + evalDigits X (fun i ↦ f (i+1)) / X := by
  unfold evalDigits
  rw [(eval_sum hX hc).1.tsum_eq_zero_add, pow_zero, div_one, ← tsum_div_const]
  simp only [pow_succ,div_div]

private theorem leading (hX : 2 ≤ X) (hc : ∀ i, |(f i:ℝ)| ≤ C)
    (hx : 4*C ≤ X) (hz : ∀ j < t, f j = 0) (hne : f t ≠ 0) :
    1/(2*X^t) ≤ |evalDigits X f| ∧ |evalDigits X f| ≤ 2*C / X^t := by
  have hx₀ : 0 < X := by linarith
  let g (j : ℕ) := f (j+t)
  have he : evalDigits X f = evalDigits X g / X^t := by
    unfold evalDigits
    rw [← (eval_sum hX hc).1.sum_add_tsum_nat_add t,
      sum_eq_zero (fun j hj ↦ by rw [hz j (mem_range.mp hj)]; simp),
      zero_add,← tsum_div_const]
    exact tsum_congr fun j ↦ by rw [pow_add, div_div]
  have hcg (i) : |(g i:ℝ)| ≤ C := hc _
  have hg := (eval_sum hX hcg).2
  have h₁ : 1 ≤ |(g 0:ℝ)| := by simpa [g] using (show (1:ℝ) ≤ |(f t:ℝ)| by
    exact_mod_cast Int.one_le_abs hne)
  have h₂ : |evalDigits X (fun i ↦ g (i+1))/X| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hx₀, div_le_iff₀ hx₀]
    exact (eval_sum hX (fun i ↦ hcg (i+1))).2.trans (by linarith)
  have h₃ : 1/2 ≤ |evalDigits X g| := by
    rw [eval_head hX hcg]
    linarith [
      show |(g 0:ℝ)| ≤ |g 0 + evalDigits X (fun i ↦ g (i+1))/X| +
        |evalDigits X (fun i ↦ g (i+1))/X| by
        simpa using abs_sub (g 0 + evalDigits X (fun i ↦ g (i+1))/X)
          (evalDigits X (fun i ↦ g (i+1))/X)]
  rw [he,abs_div,abs_of_pos (pow_pos hx₀ _),← div_div]
  exact ⟨div_le_div_of_nonneg_right h₃ (by positivity),
    div_le_div_of_nonneg_right hg (by positivity)⟩

private def intValue (b : ℕ) (a : ℕ → ℤ) := value b (fun n ↦ (a n : ℚ))

private theorem encode_zero (hb : 1 < b) (hc : ∀ n, |(a n:ℝ)| ≤ C) (n : ℕ) :
    ∃ z : ℤ, (stage b n:ℝ)*intValue b a = z + evalDigits (stage b n) (digit a n) := by
  have hs : Summable (fun j ↦ (a j:ℝ)/(stage b j:ℝ)) := by
    simpa using value_summable hb (a := fun j ↦ (a j:ℚ)) (C := C) (by simpa)
  have he : intValue b a = ∑' j, (a j:ℝ)/(stage b j:ℝ) := by simp [intValue,value]
  rw [he,← hs.sum_add_tsum_nat_add n,mul_add,mul_sum,← tsum_mul_left]
  have hp (i : ℕ) (hi : i ∈ range n) :
      ∃ z : ℤ, (stage b n:ℝ)*((a i:ℝ)/stage b i) = z := by
    have hd : stage b i ∣ stage b n :=
      pow_dvd_pow _ (Nat.pow_le_pow_right (by decide) (by rw [mem_range] at hi; omega))
    obtain ⟨t,ht⟩ := hd
    have hbi : (0:ℝ) < stage b i := lt_of_lt_of_le (by norm_num) (stage_bound hb _)
    refine ⟨t*a i,?_⟩
    rw [ht]; push_cast; field_simp
  choose! z hz using hp
  refine ⟨∑ i ∈ range n, z i,?_⟩
  rw [sum_congr rfl hz,Int.cast_sum]
  congr 1
  let g (j : ℕ) := 2^j - 1
  have hg (j) : g j + 1 = 2^j := Nat.sub_add_cancel (Nat.one_le_pow j 2 (by decide))
  have hgi : Function.Injective g := by
    intro i j h
    exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective (by rw [← hg,← hg,h])
  have hsup : Function.support (fun j ↦ (digit a n j:ℝ)/(stage b n:ℝ)^j) ⊆ Set.range g := by
    intro j hj
    have hne : digit a n j ≠ 0 := fun h ↦ hj (by simp [h])
    obtain ⟨k,hk⟩ := digit_support a n _ hne
    exact ⟨k,by have := hg k; omega⟩
  rw [evalDigits,← hgi.tsum_eq hsup]
  refine tsum_congr fun j ↦ ?_
  have hbn : (0:ℝ) < stage b n := lt_of_lt_of_le (by norm_num) (stage_bound hb _)
  have hd : digit a n (g j) = a (n+j) := digit_pow _ _ _
  rw [add_comm j n,stage_shift,hd,Nat.cast_pow,← hg j,pow_succ]
  field_simp

private theorem encode (hb : 1 < b) (hc : ∀ n, |(a n:ℝ)| ≤ C) (n i : ℕ) :
    ∃ z : ℤ, (stage b n:ℝ)^(i+1)*intValue b a =
      z + evalDigits (stage b n) (fun t ↦ digit a n (t+i)) := by
  induction i with
  | zero => simpa using encode_zero hb hc n
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih
    let f (t) := digit a n (t+i)
    have hb' := stage_bound hb n
    have hp : (stage b n:ℝ) ≠ 0 := by linarith
    refine ⟨stage b n*(z+f 0),?_⟩
    rw [pow_succ' _ (i+1),mul_assoc,hz,
      eval_head hb' (fun t ↦ digit_bound hc n (t+i))]
    simp only [show ∀ t, t+1+i=t+(i+1) by intro t; omega]
    unfold f
    push_cast
    field_simp
    ring

private def poly (D : ℕ) (c : ℕ → ℤ) (X : ℕ) : ℤ := ∑ i ∈ range D, c i * (X:ℤ)^(i+1)
private def size (D : ℕ) (c : ℕ → ℤ) : ℝ := ∑ i ∈ range D, |(c i:ℝ)|

private theorem poly_encode (hb : 1 < b) (hc : ∀ n, |(a n:ℝ)| ≤ C)
    (n D : ℕ) (c : ℕ → ℤ) :
    ∃ z : ℤ, (poly D c (stage b n):ℝ)*intValue b a =
      z + evalDigits (stage b n) (hankel (digit a n) D c) := by
  choose z hz using encode hb hc n
  let F (i t : ℕ) := (c i:ℝ)*((digit a n (t+i):ℝ)/(stage b n:ℝ)^t)
  have hs (i) (_ : i ∈ range D) : Summable (F i) :=
    ((eval_sum (stage_bound hb n) (fun j ↦ digit_bound hc n (j+i))).1).mul_left _
  have hv : evalDigits (stage b n) (hankel (digit a n) D c) =
      ∑ i ∈ range D, ∑' t, F i t := by
    rw [← Summable.tsum_finsetSum hs]
    refine tsum_congr fun t ↦ ?_
    simp only [hankel,Int.cast_sum,Int.cast_mul,F,div_eq_mul_inv,sum_mul,mul_assoc]
  refine ⟨∑ i ∈ range D, c i*z i,?_⟩
  rw [poly,hv,Int.cast_sum,Int.cast_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_assoc,hz,mul_add,Int.cast_mul]
  simp only [F,evalDigits,tsum_mul_left]

private theorem hankel_bound (hc : ∀ i, |(f i:ℝ)| ≤ C) (D : ℕ) (c : ℕ → ℤ) (t : ℕ) :
    |(hankel f D c t:ℝ)| ≤ size D c * C := by
  rw [hankel,Int.cast_sum,size,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [Int.cast_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)

private theorem poly_bound {X : ℕ} (hx : 1 ≤ (X:ℝ)) (D : ℕ) (c : ℕ → ℤ) :
    |(poly D c X:ℝ)| ≤ size D c * (X:ℝ)^D := by
  rw [poly,Int.cast_sum,size,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [Int.cast_mul,abs_mul,Int.cast_pow,Int.cast_natCast,abs_pow,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (mem_range.mp hi)) (abs_nonneg _)

private theorem compare {P z p : ℤ} {q : ℕ} {W y H : ℝ} (hq : 0 < (q:ℝ))
    (hh : q ≤ H) (he : (P:ℝ)*y = z + W) (hl : 1/(2*H) ≤ |W|)
    (hu : |W| ≤ 1/(2*q)) :
    1/(2*H) ≤ |(P:ℝ)| * |y - (p:ℝ)/q| := by
  let u : ℤ := z*q-P*p
  have hv : (P:ℝ)*(y-(p:ℝ)/q) = W + (u:ℝ)/q := by
    rw [mul_sub,he]
    unfold u; push_cast; field_simp; ring
  rw [← abs_mul,hv]
  by_cases h : u = 0
  · simpa [h] using hl
  have ha : 1/(q:ℝ) ≤ |(u:ℝ)/q| := by
    rw [abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs h) hq.le
  have hsub := abs_sub (W+(u:ℝ)/q) W
  rw [add_sub_cancel_left] at hsub
  exact (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hh (by norm_num :
    (0:ℝ) ≤ 2))).trans (by rw [show 1/(q:ℝ) = 2*(1/(2*q)) by ring] at ha; linarith)

/-- A fixed nonzero row excludes all denominators in the indicated band. -/
private theorem exclude (hb : 1 < b) (hc : ∀ n, |(a n:ℝ)| ≤ C)
    {c : ℕ → ℤ} {ℓ : ℕ} {R s : ℝ} (hR : 0 < R)
    (ht : ℓ+2 ≤ t) (hs : ((D+t+1:ℕ):ℝ) ≤ ℓ*s)
    (hu : 4*(size D c*C) ≤ (stage b n:ℝ)) (hv : 2*size D c*R ≤ (stage b n:ℝ))
    (hz : ∀ j < t, hankel (digit a n) D c j = 0)
    (hne : hankel (digit a n) D c t ≠ 0)
    {q : ℕ} (hlo : (stage b n:ℝ)^ℓ ≤ q) (hhi : (q:ℝ) ≤ (stage b n:ℝ)^(ℓ+1))
    (p : ℤ) : R / (q:ℝ)^s ≤ |intValue b a - (p:ℝ)/q| := by
  let X := (stage b n:ℝ)
  have hx : 1 ≤ X := le_trans (by norm_num) (stage_bound hb n)
  have hx₀ := zero_lt_one.trans_le hx
  have hq := (pow_pos hx₀ _).trans_le hlo
  have hqX : (q:ℝ)*X ≤ X^t := by
    apply (mul_le_mul_of_nonneg_right hhi hx₀.le).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ hx ht
  obtain ⟨z,he⟩ := poly_encode hb hc n D c
  obtain ⟨hl,hr⟩ := leading (stage_bound hb n)
    (hankel_bound (digit_bound hc n) D c) hu hz hne
  have hh := compare (p:=p) hq ((le_mul_of_one_le_right hq.le hx).trans hqX) he hl
    (hr.trans (by
      rw [div_le_div_iff₀ (pow_pos hx₀ _) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hu hq.le]))
  have hs₀ : 0 ≤ s := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg ℓ) h.le
    exact (by positivity : (0:ℝ) < ↑(D+t+1:ℕ)).not_ge (hs.trans this)
  have hpow : X^(D+t+1) ≤ (q:ℝ)^s := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le hx hs).trans ?_
    rw [Real.rpow_natCast_mul hx₀.le]
    exact Real.rpow_le_rpow (by positivity) hlo hs₀
  have hm := hh.trans (mul_le_mul_of_nonneg_right
    (poly_bound hx D c) (abs_nonneg _))
  let E := |intValue b a - (p:ℝ)/q|
  have h₁ : 1 ≤ (size D c * X^D * E) * (2*X^t) :=
    (div_le_iff₀ (by positivity)).mp hm
  rw [div_le_iff₀ (by positivity)]
  calc
    R ≤ (size D c * X^D * E) * (2*X^t) * R := le_mul_of_one_le_left hR.le h₁
    _ = E * ((X^D * X^t) * (2*size D c*R)) := by ring
    _ ≤ E * X^(D+t+1) := by
      rw [pow_succ,pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

private theorem uniform_exclusion (hb : 1 < b) (hc : ∀ n, |(a n:ℝ)| ≤ C)
    (hf : (Set.range a).Finite) {d ℓ : ℕ} {R s : ℝ} (hR : 0 < R)
    (hs : ((d*(ℓ+3)+1:ℕ):ℝ) ≤ ℓ*s)
    (he : ∀ᶠ n in atTop, certificate (digit a n) (ℓ+3) d) :
    ∀ᶠ n in atTop, ∀ q : ℕ, (stage b n:ℝ)^ℓ ≤ q → (q:ℝ) ≤ (stage b n:ℝ)^(ℓ+1) →
      ∀ p : ℤ, R / (q:ℝ)^s ≤ |intValue b a - (p:ℝ)/q| := by
  let L := d*(ℓ+3)
  let w (n : ℕ) (i : Fin L) := digit a n i
  have hw : (Set.range w).Finite := by
    apply (Set.Finite.pi (fun _ : Fin L ↦ hf.insert 0)).subset
    rintro _ ⟨n,rfl⟩ i _
    unfold w digit
    dsimp only
    split
    · exact Set.mem_insert_of_mem _ (Set.mem_range_self _)
    · exact Set.mem_insert _ _
  have hu : ∀ᶠ n in atTop, ∀ v ∈ Set.range w, v = w n →
      ∀ q : ℕ, (stage b n:ℝ)^ℓ ≤ q → (q:ℝ) ≤ (stage b n:ℝ)^(ℓ+1) →
        ∀ p : ℤ, R / (q:ℝ)^s ≤ |intValue b a - (p:ℝ)/q| := by
    apply hw.eventually_all.mpr
    intro v _
    by_cases h : ∃ j, certificate (digit a j) (ℓ+3) d ∧ v = w j
    · obtain ⟨j,⟨D,t,c,ht,hd,hz,hne⟩,hv⟩ := h
      have htend := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (stage_top hb)
      filter_upwards [htend.eventually (eventually_ge_atTop (4*(size D c*C))),
        htend.eventually (eventually_ge_atTop (2*size D c*R))] with n hx hx' hn
      have heq (i) (hi : i ≤ t) :
          hankel (digit a n) D c i = hankel (digit a j) D c i := by
        refine sum_congr rfl fun k hk ↦ ?_
        rw [mem_range] at hk
        exact congrArg (fun z ↦ c k * z) (congrFun (hn.symm.trans hv)
          (⟨i+k,by unfold L; omega⟩ : Fin L))
      intro q hq hq' p
      exact exclude hb hc (D:=D) (c:=c) (t:=t) hR (by omega)
        ((Nat.cast_le.mpr (Nat.add_le_add_right hd 1)).trans hs) hx hx'
        (fun i hi ↦ (heq i hi.le).trans (hz i hi)) (by rw [heq t le_rfl]; exact hne)
        hq hq' p
    · exact he.mono fun n hn hv ↦ (h ⟨n,hn,hv⟩).elim
  exact hu.mono fun n hn ↦ hn _ (Set.mem_range_self n) rfl

private theorem locate_scale (hb : 1 < b) {M N q : ℕ} (hM : 0 < M)
    (hq : (stage b N:ℝ)^M ≤ q) :
    ∃ n ≥ N, ∃ ℓ ∈ Icc M (2*M),
      (stage b n:ℝ)^ℓ ≤ q ∧ (q:ℝ) ≤ (stage b n:ℝ)^(ℓ+1) := by
  have h : ∃ i, N ≤ i ∧ (q:ℝ) < (stage b i:ℝ)^M := by
    obtain ⟨i,hi,hq'⟩ := ((eventually_ge_atTop N).and
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (stage_top hb)).eventually
        (eventually_gt_atTop (q:ℝ)))).exists
    refine ⟨i,hi,lt_of_lt_of_le hq' ?_⟩
    simpa using pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans (stage_bound hb i))
      (show 1 ≤ M from hM)
  obtain ⟨hi,hi'⟩ := Nat.find_spec h
  have hne : Nat.find h ≠ N := fun he ↦ (he ▸ hi' : (q:ℝ) < (stage b N:ℝ)^M).not_ge hq
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h ≠ 0 by omega)
  have hn' : N ≤ n := by omega
  have h₁ : (stage b n:ℝ)^M ≤ q := le_of_not_gt fun hu ↦
    Nat.find_min h (show n < Nat.find h by omega) ⟨hn',hu⟩
  have h₂ : (q:ℝ) < (stage b n:ℝ)^(2*M) := by
    rw [hn,Nat.succ_eq_add_one,stage_shift,Nat.cast_pow,pow_one,← pow_mul] at hi'
    exact hi'
  have h' : ∃ i, M ≤ i ∧ (q:ℝ) < (stage b n:ℝ)^i := ⟨2*M,by omega,h₂⟩
  obtain ⟨hl,hl'⟩ := Nat.find_spec h'
  have hmax : Nat.find h' ≤ 2*M := Nat.find_min' h' ⟨by omega,h₂⟩
  have hne' : Nat.find h' ≠ M := fun he ↦ (he ▸ hl' : (q:ℝ) < (stage b n:ℝ)^M).not_ge h₁
  obtain ⟨ℓ,hℓ⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h' ≠ 0 by omega)
  rw [hℓ] at hl'
  exact ⟨n,hn',ℓ,mem_Icc.mpr (by omega), le_of_not_gt fun hlt ↦
    Nat.find_min h' (show ℓ < Nat.find h' by omega) ⟨by omega,hlt⟩,hl'.le⟩

private theorem upper (hb : 1 < b) (hf : (Set.range a).Finite)
    (hc : ∀ n, |(a n:ℝ)| ≤ C) {d : ℕ}
    (he : ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, certificate (digit a n) m d) :
    exponent (intValue b a) ≤ (d:ℝ≥0∞) := by
  rw [exponent_eq]
  refine iSup_le fun s ↦ iSup_le fun hs ↦ ?_
  rw [← ENNReal.ofReal_natCast d]
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  have hpos : 0 < s-d := sub_pos.mpr h
  obtain ⟨M,hM⟩ := exists_nat_gt ((3*d+1)/(s-d))
  have hM' : 0 < M := by
    have h' : (0:ℝ) < M := (by positivity : (0:ℝ) < (3*d+1)/(s-d)).trans hM
    exact_mod_cast h'
  obtain ⟨R,hR,hq⟩ := hs.exists_pos
  have hu : ∀ᶠ n in atTop, ∀ ℓ ∈ Icc M (2*M), ∀ q : ℕ, (stage b n:ℝ)^ℓ ≤ q →
      (q:ℝ) ≤ (stage b n:ℝ)^(ℓ+1) → ∀ p : ℤ, R/(q:ℝ)^s ≤ |intValue b a - (p:ℝ)/q| := by
    apply (Icc M (2*M)).finite_toSet.eventually_all.mpr
    intro ℓ hℓ
    have hl : M ≤ ℓ := (mem_Icc.mp hℓ).1
    exact uniform_exclusion hb hc hf hR (by
      have h' := (div_lt_iff₀ hpos).mp (hM.trans_le (Nat.cast_le.mpr hl))
      push_cast; linarith) (he (ℓ+3) (by omega))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  obtain ⟨q,⟨_,p,_,hp⟩,hlo⟩ := (hq.and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((stage b N:ℝ)^M)))).exists
  obtain ⟨n,hn,ℓ,hℓ,hl,hh⟩ := locate_scale hb hM' (q:=q) hlo
  exact hp.not_ge (hN n hn ℓ hℓ q hl hh p)

private def gapAt (a : ℕ → ℤ) (n g : ℕ) : Prop :=
  a (n+g) ≠ 0 ∧ ∀ j, 0 < j → j < g → a (n+j) = 0

private theorem lower (hb : 1 < b) (hc : ∀ n, |(a n:ℝ)| ≤ C) {g : ℕ} (hg : 0 < g)
    (hgap : ∃ᶠ n in atTop, gapAt a n g) :
    ENNReal.ofReal ((2:ℝ)^g) ≤ exponent (intValue b a) := by
  rw [exponent_eq]
  refine le_iSup₂_of_le ((2:ℝ)^g) ?_ le_rfl
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (stage_top hb)
  refine ⟨2*C+1,(stage_top hb).frequently
    ((hgap.and_eventually (ht.eventually (eventually_ge_atTop (4*C)))).mono ?_)⟩
  rintro n ⟨⟨hn,hz⟩,hx⟩
  let f (i) := digit a n (i+1)
  let t := 2^g-2
  have ht₂ : 2 ≤ 2^g := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ g from hg)
  have ht' : t+2 = 2^g := Nat.sub_add_cancel ht₂
  have hne : f t ≠ 0 := by
    unfold f
    rw [show t+1 = 2^g-1 by omega,digit_pow]
    exact hn
  have hsmall (i) (hi : i < t) : f i = 0 := by
    by_contra h
    obtain ⟨j,hj⟩ := digit_support a n _ h
    have hj₀ : 0 < j := by
      by_contra! h'
      obtain rfl : j = 0 := by omega
      simp at hj
    have hjg : j < g := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).lt_iff_lt.mp
      (by omega)
    unfold f at h
    rw [show i+1=2^j-1 by omega,digit_pow] at h
    exact h (hz j hj₀ hjg)
  let X := (stage b n:ℝ)
  have hX := stage_bound hb n
  have hX₀ : 0 < X := by unfold X; linarith
  obtain ⟨z,hz'⟩ := encode_zero hb hc n
  let p := z + digit a n 0
  have he : intValue b a - (p:ℝ)/X = evalDigits X f / X^2 := by
    change X * intValue b a = (z:ℝ) + evalDigits X (digit a n) at hz'
    rw [eval_head hX (digit_bound hc n)] at hz'
    unfold p
    rw [Int.cast_add]
    field_simp
    unfold f X at *
    field_simp at hz'
    linarith
  obtain ⟨hl,hu⟩ := leading hX (fun i ↦ digit_bound hc n (i+1)) hx hsmall hne
  refine ⟨p, sub_ne_zero.mp (he.trans_ne (div_ne_zero (abs_pos.mp
    ((by positivity : 0 < 1/(2*X^t)).trans_le hl)) (by positivity))), ?_⟩
  rw [he, abs_div, abs_of_pos (pow_pos hX₀ _)]
  refine (div_le_div_of_nonneg_right hu (sq_nonneg X)).trans_lt ?_
  rw [div_div,← pow_add,ht',← Real.rpow_natCast]
  push_cast
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private theorem clear (b : ℕ) {u : ℕ → ℚ} (hf : (Set.range u).Finite) :
    ∃ (a : ℕ → ℤ) (C : ℝ), (Set.range a).Finite ∧ (∀ i, |(a i:ℝ)| ≤ C) ∧
      (∀ i, a i = 0 ↔ u i = 0) ∧ exponent (value b u) = exponent (intValue b a) := by
  obtain ⟨d,hd,hz⟩ := clear_denominators hf
  choose a ha using hz
  have hfin : (Set.range a).Finite := by
    apply Set.Finite.of_finite_image (f := fun z : ℤ ↦ (z:ℚ)) _
      (Int.cast_injective (α:=ℚ)).injOn
    refine (hf.image (d * ·)).subset ?_
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨u i, Set.mem_range_self _,ha i⟩
  obtain ⟨C,hC⟩ := (hfin.image (fun z : ℤ ↦ |(z:ℝ)|)).bddAbove
  refine ⟨a,C,hfin,fun i ↦ hC ⟨_,Set.mem_range_self i,rfl⟩,?_,?_⟩
  · intro i
    have h : (a i:ℚ) = 0 ↔ u i = 0 := by rw [← ha]; simp [hd]
    simpa using h
  · have he : intValue b a = d * value b u := by
      unfold intValue value
      simp_rw [← ha,Rat.cast_mul,mul_div_assoc,tsum_mul_left]
    rw [he,exponent_rat_mul hd]

theorem full (hb : 1 < b) {u : ℕ → ℚ} (hf : (Set.range u).Finite)
    (hu : ∀ᶠ n in atTop, u n ≠ 0) : exponent (value b u) = 2 := by
  obtain ⟨a,C,hf',hc,ha,he⟩ := clear b hf
  have hu' : ∀ᶠ n in atTop, a n ≠ 0 :=
    hu.mono fun i hi ↦ fun hz ↦ hi ((ha i).mp hz)
  rw [he]
  apply le_antisymm
  · have h : exponent (intValue b a) ≤ ((2:ℕ):ℝ≥0∞) := by
      apply upper hb hf' hc
      intro m hm
      obtain ⟨N,hN⟩ := eventually_atTop.mp hu'
      filter_upwards [eventually_ge_atTop N] with n hn
      exact full_certificate (digit_support a n)
        (fun i ↦ by rw [digit_pow]; apply hN; omega) hm
    simpa using h
  · have hgap : ∃ᶠ n in atTop, gapAt a n 1 := by
      apply Eventually.frequently
      filter_upwards [(tendsto_add_atTop_nat 1).eventually hu'] with n hn
      exact ⟨hn,fun j h₁ h₂ ↦ by omega⟩
    simpa using lower hb hc (by decide) hgap

theorem isolated (hb : 1 < b) {u : ℕ → ℚ} (hf : (Set.range u).Finite)
    (hs : ∀ᶠ n in atTop, u n = 0 → u (n+1) ≠ 0)
    (hz : ∃ᶠ n in atTop, u n = 0) : exponent (value b u) = 4 := by
  obtain ⟨a,C,hf',hc,ha,he⟩ := clear b hf
  have h : ∀ᶠ n in atTop, a n = 0 → a (n+1) ≠ 0 :=
    hs.mono fun i hi ↦ fun h₁ h₂ ↦ hi ((ha i).mp h₁) ((ha _).mp h₂)
  rw [he]
  apply le_antisymm
  · have hx : exponent (intValue b a) ≤ ((4:ℕ):ℝ≥0∞) := by
      apply upper hb hf' hc
      intro m hm
      obtain ⟨N,hN⟩ := eventually_atTop.mp h
      filter_upwards [eventually_ge_atTop N] with n hn
      apply isolated_certificate (digit_support a n) _ hm
      intro i
      rw [digit_pow,digit_pow,← add_assoc]
      exact hN _ (by omega)
    simpa using hx
  · have hgap : ∃ᶠ n in atTop, gapAt a n 2 := by
      apply frequently_atTop.mpr
      intro N
      obtain ⟨i,⟨hi,hi'⟩,hN⟩ := ((hz.and_eventually h).and_eventually
        (eventually_gt_atTop N)).exists
      have h₁ := (ha i).mpr hi
      refine ⟨i-1,by omega,?_,?_⟩
      · rw [show i-1+2 = i+1 by omega]; exact hi' h₁
      · intro j hj hj'; rwa [show i-1+j=i by omega]
    have hl := lower hb hc (show 0 < 2 by decide) hgap
    norm_num at hl
    exact hl

theorem sparse (hb : 1 < b) {u : ℕ → ℚ} (hf : (Set.range u).Finite)
    (hs : Sparse (fun n ↦ u n ≠ 0)) (hu : ∃ᶠ n in atTop, u n ≠ 0) :
    exponent (value b u) = ∞ := by
  obtain ⟨a,C,_,hc,ha,he⟩ := clear b hf
  rw [he]
  by_contra h
  obtain ⟨s,_,hs',_⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr h)
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt s (by norm_num : (1:ℝ) < 2)
  have hgap : ∃ᶠ n in atTop, gapAt a n (g+1) := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨i,⟨hi,hi'⟩,hN⟩ := ((hu.and_eventually (hs (g+1))).and_eventually
      (eventually_ge_atTop (N+(g+1)))).exists
    refine ⟨i-(g+1),by omega,?_,?_⟩
    · rw [Nat.sub_add_cancel (by omega : g+1 ≤ i)]
      exact fun h₀ ↦ hi ((ha i).mp h₀)
    · intro j hj hj'
      exact (ha _).mpr (not_not.mp (hi' hi _ (by omega) (by omega)))
  exact hs'.not_ge ((ENNReal.ofReal_le_ofReal
    (hg.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ g)))).trans
      (lower hb hc (Nat.succ_pos g) hgap))

def point (b : ℕ) (e : Listing) (w : Path) : ℝ :=
  value b (fun n ↦ sign (Flip e n w))

private theorem sign_norm (b n : ℕ) (p : Prop) :
    ‖(sign p:ℝ) / stage b n‖ = (1:ℝ)/stage b n := by
  unfold sign
  split <;> simp

private theorem one_sum (hb : 1 < b) : Summable (fun n ↦ (1:ℝ) / stage b n) := by
  simpa using value_summable hb (a:=fun _ ↦ 1) (C:=1) (by simp)

theorem continuous_point (hb : 1 < b) (e : Listing) :
    Continuous (point b e) :=
  continuous_tsum (fun n ↦ (continuous_flip e n).div_const _) (one_sum hb)
    (fun n _ ↦ (sign_norm b n _).le)

theorem value_coeff (hb : 1 < b) (e : Listing) (x : Fin r → Path) (c : Fin r → ℚ) :
    value b (coeff e x c) = ∑ i, (c i:ℝ) * point b e (x i) := by
  let F := fun (i : Fin r) (n : ℕ) ↦ (c i : ℝ) * ((sign (Flip e n (x i)) : ℝ) / stage b n)
  have hf : ∀ i ∈ univ, Summable (F i) := by
    intro i _
    apply Summable.mul_left
    apply Summable.of_norm
    simp_rw [sign_norm]
    exact one_sum hb
  calc
    _ = ∑' n, ∑ i, F i n := by
      apply tsum_congr
      intro n
      rw [coeff, signed, Rat.cast_sum, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro i _
      unfold F row sign
      split <;> simp_all only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, mul_neg,
        div_eq_mul_inv]
    _ = _ := by rw [Summable.tsum_finsetSum hf]; simp only [F, tsum_mul_left, point, value]

/-- The integer-base law for the double-exponential series, with the exact
same listing, prefix tests and rational coefficients as for d = 3. -/
theorem linear (hb : 1 < b) (e : Listing) (hx : Function.Injective x)
    (hc : c ≠ 0) :
    let z := ∑ i, (c i:ℝ) * point b e (x i)
    Irrational z ∧ exponent z = prediction 4 c := by
  have hf := finite_letters e x c
  have plain : ∀ n, n ∉ Set.range marker → coeff e x c n = ∑ i, c i :=
    fun _ hn ↦ signed_plain c (row_plain e x hn)
  have he : exponent (value b (coeff e x c)) = prediction 4 c := by
    unfold prediction
    split
    next hs =>
      exact sparse hb hf (marker_sparse.mono fun n hn ↦ by
        by_contra h
        exact hn ((plain n h).trans hs)) (coeff_frequent e hx hc)
    next hs =>
      split
      next h =>
        have hzero : Sparse (fun n ↦ coeff e x c n = 0) := marker_sparse.mono fun n hz ↦ by
          by_contra hn
          exact hs ((plain n hn).symm.trans hz)
        exact isolated hb hf hzero.next ((omitted_iff e hx hs).mpr h)
      next h =>
        exact full hb hf (not_frequently.mp (mt (omitted_iff e hx hs).mp h))
  rw [value_coeff hb] at he
  refine ⟨ReciprocalFloorSeries.irrational_of_one_lt ?_,he⟩
  rw [ReciprocalFloorSeries.exponent,← exponent_eq,he,prediction]
  split
  · simp
  · split <;> norm_num

theorem injective_point (hb : 1 < b) (e : Listing) :
    Function.Injective (point b e) := by
  intro x y he
  by_contra h
  have hi : Function.Injective ![x,y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]
  have hz := (linear hb e hi (c := ![1,-1]) (by intro h; simpa using congrFun h 0)).1
  have hn := hz.ne_rat 0
  norm_num [Fin.sum_univ_two, he] at hn

theorem cantor (hb : 1 < b) (e : Listing) :
    let K := Set.range (point b e)
    Nonempty (Path ≃ₜ K) ∧
    ∀ {r : ℕ} (x : Fin r → K), Function.Injective x →
      ∀ c : Fin r → ℚ, c ≠ 0 →
        let z := ∑ i, (c i : ℝ) * (x i : ℝ)
        Irrational z ∧ exponent z = prediction 4 c := by
  have hi := injective_point hb e
  let f := Equiv.ofInjective (point b e) hi
  have he : ∀ y : Set.range (point b e), point b e (f.symm y) = y.val :=
    fun y ↦ congrArg Subtype.val (f.apply_symm_apply y)
  refine ⟨⟨((continuous_point hb e).isClosedEmbedding hi).isEmbedding.toHomeomorph⟩, ?_⟩
  intro r x hx c hc
  have h := linear hb e (f.symm.injective.comp hx) hc
  simpa only [Function.comp_def, he] using h

/-- The retained indices are independent of the chosen integer base and of d.
A finite limsup for powers of three bounds the gaps eventually, and this bound
must recur infinitely often. -/
private theorem rebase {u : ℕ → ℕ} {g : ℕ}
    (h : limsup (fun k ↦ ENNReal.ofReal ((3:ℝ)^u k)) atTop =
      ENNReal.ofReal ((3:ℝ)^(g+1))) :
    limsup (fun k ↦ ENNReal.ofReal ((2:ℝ)^u k)) atTop =
      ENNReal.ofReal ((2:ℝ)^(g+1)) := by
  apply le_antisymm
  · have ht := h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity :
      0 < (3:ℝ)^(g+2))).mpr (pow_lt_pow_right₀ (by norm_num) (by omega)))
    refine limsup_le_of_le (h:=?_)
    filter_upwards [eventually_lt_of_limsup_lt ht] with k hk
    have hg : u k < g+2 :=
      (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 3)).mp
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hk)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by norm_num) (by omega))
  · have ht : ENNReal.ofReal ((3:ℝ)^g) < _ := lt_of_lt_of_eq
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (3:ℝ)^(g+1))).mpr
        (pow_lt_pow_right₀ (by norm_num) (by omega))) h.symm
    refine le_limsup_of_frequently_le ?_
    apply (frequently_lt_of_lt_limsup (h:=ht)).mono
    intro k hk
    have hg : g < u k :=
      (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 3)).mp
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hk)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem rebase_top {u : ℕ → ℕ}
    (h : limsup (fun k ↦ ENNReal.ofReal ((3:ℝ)^u k)) atTop = ∞) :
    limsup (fun k ↦ ENNReal.ofReal ((2:ℝ)^u k)) atTop = ∞ := by
  by_contra hx
  obtain ⟨s,_,hs,_⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hx)
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt s (by norm_num : (1:ℝ) < 2)
  apply hs.not_ge
  refine le_limsup_of_frequently_le ?_
  have ht := (ENNReal.ofReal_lt_top (r:=(3:ℝ)^g)).trans_eq h.symm
  apply (frequently_lt_of_lt_limsup (h:=ht)).mono
  intro k hk
  have he : g < u k := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 3)).mp
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hk)
  exact ENNReal.ofReal_le_ofReal (hg.le.trans (pow_le_pow_right₀ (by norm_num) he.le))

/-- The limsup formula at d = 2 for the coefficients in Section 6. -/
theorem gap_formula (hb : 1 < b) (e : Listing) (hx : Function.Injective x)
    (hc : c ≠ 0) :
    exponent (∑ i, (c i:ℝ) * point b e (x i)) =
      limsup (fun k ↦ ENNReal.ofReal ((2:ℝ)^
        (retained (coeff e x c) (k+1) - retained (coeff e x c) k))) atTop := by
  let u := fun k ↦ retained (coeff e x c) (k+1) - retained (coeff e x c) k
  have h := (integer_gap_formula hb e hx hc).symm.trans (integer_linear hb e hx hc).2
  rw [(linear hb e hx hc).2]
  unfold prediction
  unfold integerPrediction at h
  symm
  split
  next hs =>
    rw [ite_eq_left hs] at h
    exact rebase_top (u:=u) h
  next hs =>
    rw [ite_eq_right hs] at h
    split
    next hj =>
      rw [ite_eq_left hj] at h
      have he := rebase (u:=u) (g:=1) (h.trans (by norm_num))
      exact he.trans (by norm_num)
    next hj =>
      rw [ite_eq_right hj] at h
      have he := rebase (u:=u) (g:=0) (h.trans (by norm_num))
      exact he.trans (by norm_num)

end DoublePower

namespace Selection
open MvPolynomial

/-- Coding a continuous endomorphism of the path space by its bit maps.
The discrete topology on bit maps makes any finite list of outputs locally fixed. -/
@[ext] private structure Bit where
  val : Path → Bool
  cont : Continuous val

private instance : TopologicalSpace Bit := ⊥
private instance : DiscreteTopology Bit := ⟨rfl⟩
private instance : Nonempty Bit := ⟨⟨fun _ ↦ false, continuous_const⟩⟩

private def act (g : ℕ → Bit) (x : Path) : Path := fun i ↦ (g i).val x

private theorem act_cont : Continuous (fun z : (ℕ → Bit) × Path ↦ act z.1 z.2) := by
  have h : Continuous (fun z : Bit × Path ↦ z.1.val z.2) :=
    continuous_prod_of_discrete_left.mpr fun i ↦ i.cont
  apply continuous_pi
  intro i
  have he : Continuous (fun z : (ℕ → Bit) × Path ↦ (z.1 i,z.2)) :=
    ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
  exact h.comp he

private def avoid (f : Path → ℝ) (n : ℕ) (p : MvPolynomial (Fin r) ℚ) : Set (ℕ → Bit) :=
  {g | ∀ y : Fin r → Path, Function.Injective (fun i ↦ initial (y i) n) →
    aeval (fun i ↦ f (act g (y i))) p ≠ 0}

private theorem open_avoid {f : Path → ℝ} (hf : Continuous f) (n : ℕ) (p : MvPolynomial (Fin r) ℚ) :
    IsOpen (avoid f n p) := by
  let Z := (ℕ → Bit) × (Fin r → Path)
  let T := {z : Z | Function.Injective (fun i ↦ initial (z.2 i) n)}
  let F : Z → Fin r → ℝ := fun z i ↦ f (act z.1 (z.2 i))
  have ht : IsClosed T := by
    have h : Continuous (fun z : Z ↦ fun i ↦ initial (z.2 i) n) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply j.val).comp ((continuous_apply i).comp continuous_snd)
    exact (isClosed_discrete {w : Fin r → Fin (n+1) → Bool | Function.Injective w}).preimage h
  have he : Continuous F := continuous_pi fun i ↦ hf.comp
    (act_cont.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  have hp : Continuous (fun z : Z ↦ aeval (F z) p) := by
    simp_rw [aeval_def, ← eval_map]
    exact (continuous_eval _).comp he
  have hh := isClosedMap_fst_of_compactSpace _ (ht.inter (isClosed_eq hp continuous_const
    (g := fun _ ↦ (0:ℝ))))
  rw [← isClosed_compl_iff]
  convert hh using 1
  ext g
  simp [avoid,T,F,Set.mem_image]
  rfl

private theorem cylinders {f : Path → ℝ} (hi : Function.Injective f) (s : Finset ℕ) (a : s → Bool) :
    (f '' {w : Path | ∀ i : s, w i = a i}).Infinite := by
  let B := s.sup id + 1
  let v (k j : ℕ) : Bool := if h : j ∈ s then a ⟨j,h⟩ else decide (j = B+k)
  have he : Function.Injective v := by
    intro k l h
    have hn : B+k ∉ s := by
      intro h'
      have hx : B+k ≤ s.sup id := le_sup (f:=id) h'
      unfold B at hx
      omega
    simpa [v,hn] using congrFun h (B+k)
  apply (Set.infinite_image_iff hi.injOn).mpr
  apply (Set.infinite_range_of_injective he).mono
  rintro _ ⟨k,rfl⟩ i
  simp [v,i.property]

private theorem grid {ι : Type} [Fintype ι] (U : ι → Set ℝ) (hu : ∀ i, (U i).Infinite)
    {p : MvPolynomial (Fin r) ℚ} (hp : p ≠ 0) :
    ∃ y : ι → ℝ, (∀ i, y i ∈ U i) ∧ ∀ j : Fin r ↪ ι, aeval (y ∘ j) p ≠ 0 := by
  classical
  let q := MvPolynomial.map (algebraMap ℚ ℝ) p
  have hq : q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (FaithfulSMul.algebraMap_injective ℚ ℝ))).mpr hp
  let P := ∏ j : Fin r ↪ ι, rename j q
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦
    (map_ne_zero_iff _ (rename_injective _ j.injective)).mpr hq
  by_contra! hn
  apply hP
  apply MvPolynomial.funext_set U hu
  intro y hy
  obtain ⟨j,hj⟩ := hn y (fun i ↦ hy i (Set.mem_univ i))
  rw [map_zero]
  unfold P
  rw [map_prod]
  apply prod_eq_zero (mem_univ j)
  rw [eval_rename, show q = _ from rfl, eval_map, ← aeval_def]
  exact hj

private theorem dense_avoid {f : Path → ℝ} (hi : Function.Injective f) (n : ℕ)
    {p : MvPolynomial (Fin r) ℚ} (hp : p ≠ 0) : Dense (avoid f n p) := by
  classical
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨g,hg⟩
  obtain ⟨s,V,hV,hsub⟩ := isOpen_pi_iff.mp hU g hg
  let ι := (Fin (n+1) → Bool) × (s → Bool)
  let colour : Path → ι := fun w ↦ (initial w n, fun i ↦ (g i).val w)
  have hc : Continuous colour := (continuous_pi fun j ↦ continuous_apply j.val).prodMk
    (continuous_pi fun i ↦ (g i).cont)
  obtain ⟨y,hy,hny⟩ := grid (fun i : ι ↦ f '' {w : Path | ∀ j : s, w j = i.2 j})
    (fun i ↦ cylinders hi s i.2) hp
  choose w hw he using hy
  let k : ℕ → Bit := fun i ↦ ⟨fun a ↦ w (colour a) i,
    (continuous_of_discreteTopology (f:=fun t : ι ↦ w t i)).comp hc⟩
  refine ⟨k,hsub ?_,?_⟩
  · intro j hj
    have h : k j = g j := Bit.ext (funext fun a ↦ hw (colour a) ⟨j,hj⟩)
    rw [h]
    exact (hV j hj).2
  · intro z hz
    let j : Fin r ↪ ι := ⟨colour ∘ z, fun _ _ h ↦ hz (congrArg Prod.fst h)⟩
    have heq : (fun i ↦ f (act k (z i))) = y ∘ j := funext fun i ↦ he (j i)
    rw [heq]
    exact hny j

/-- A continuous injection into the reals has an algebraically independent
Cantor subimage. Countably many open dense conditions suffice since each
finite tuple of distinct paths is distinguished at some finite level. -/
theorem independent {f : Path → ℝ} (hf : Continuous f) (hi : Function.Injective f) :
    ∃ h : Path → Path, Continuous h ∧
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun w ↦ (f (h w) : ℂ)) := by
  have (s : ℕ) : Countable (MvPolynomial (Fin s) ℚ) := AddMonoidAlgebra.coeff_injective.countable
  let T := Σ s : ℕ, ℕ × {p : MvPolynomial (Fin s) ℚ // p ≠ 0}
  let E : T → Set (ℕ → Bit) := fun i ↦ avoid f i.2.1 i.2.2.val
  obtain ⟨g,hg⟩ := (dense_iInter_of_isOpen (f:=E)
    (fun i ↦ open_avoid hf i.2.1 i.2.2.val)
    (fun i ↦ dense_avoid hi i.2.1 i.2.2.property)).nonempty
  have hfin {s : ℕ} (y : Fin s → Path) (hy : Function.Injective y) :
      AlgebraicIndependent ℚ (f ∘ act g ∘ y) := by
    rw [algebraicIndependent_iff]
    intro p he
    by_contra hp
    obtain ⟨n,hn⟩ := (prefixSeparation hy).exists
    have hh : g ∈ avoid f n p := Set.mem_iInter.mp hg (⟨s,n,p,hp⟩ : T)
    exact hh y hn he
  have hall : AlgebraicIndependent ℚ (f ∘ act g) := by
    apply algebraicIndependent_of_finite_type
    intro s hs
    let := hs.fintype
    let e := Fintype.equivFin s
    have hh := hfin (fun i ↦ (e.symm i).val) (Subtype.val_injective.comp e.symm.injective)
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using hh.comp e e.injective
  refine ⟨act g, continuous_pi fun i ↦ (g i).cont, ?_⟩
  exact (hall.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) (FaithfulSMul.algebraMap_injective ℝ ℂ)
    ).extendScalars (algebraicClosure ℚ ℂ)

end Selection

/-- The independent Cantor subset at τ = 4 is contained in the prescribed
integer-base image, for every listing and every integer base ≥ 2. -/
theorem DoublePower.spectrum_subset (hb : 1 < b) (e : Listing) :
    ∃ K ⊆ Set.range (DoublePower.point b e), Spectrum 4 K := by
  obtain ⟨h,hc,hi⟩ := Selection.independent (DoublePower.continuous_point hb e)
    (DoublePower.injective_point hb e)
  have hinj : Function.Injective h := fun _ _ he ↦ hi.injective (by rw [he])
  refine ⟨Set.range (DoublePower.point b e ∘ h), Set.range_comp_subset_range _ _,
    spectrum_of_paths ((DoublePower.continuous_point hb e).comp hc) hi ?_⟩
  intro s y hy c hc
  exact (DoublePower.linear hb e (hinj.comp hy) hc).2

end CantorSpectrum
