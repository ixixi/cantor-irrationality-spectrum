module

public import CantorSpectrum.Series
public import CantorSpectrum.Subsequence
import ReciprocalFloorSeries.IntegerExact

/-! The integer-base gap formula for every integer ratio d ≥ 3.
This extends the d = 3 proof in ReciprocalFloorSeries.IntegerExact.
Both the denominator identity and the cutoff use d ≤ 2(d−1). -/
@[expose] public noncomputable section
open Filter Finset
open scoped ENNReal

namespace CantorSpectrum.PowerGap
variable {b d : ℕ} {a : ℕ → ℚ}

private def height (d : ℕ) (A : ℝ) (n : ℕ) := A ^ (d^(n+1) : ℕ)

private def truncation (d : ℕ) (A : ℝ) (a : ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ range n, (a i : ℝ) * (height d A i)⁻¹

private def value (d b : ℕ) (a : ℕ → ℚ) :=
  ∑' i, (a i : ℝ) * (height d b i)⁻¹

private def retainedGap (a : ℕ → ℚ) (k : ℕ) := retained a (k+1) - retained a k

private def growth (d : ℕ) (a : ℕ → ℚ) : ℝ≥0∞ :=
  limsup (fun k ↦ ENNReal.ofReal ((d:ℝ)^retainedGap a k)) atTop

private theorem height_add (d : ℕ) (A : ℝ) (n k : ℕ) :
    height d A (n+k) = height d A n ^ (d^k : ℕ) := by
  simp only [height, ← pow_mul, ← pow_add, show n+k+1=n+1+k by omega]

private theorem height_one {A : ℝ} (hb : 1 < A) (n : ℕ) : 1 ≤ height d A n :=
  one_le_pow₀ hb.le

private theorem height_tendsto (hd : 3 ≤ d) {A : ℝ} (hb : 1 < A) :
    Tendsto (height d A) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hb).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < d by omega)).comp (tendsto_add_atTop_nat 1))

theorem summable {A : ℝ} (hd : 1 < d) (hA : 1 < A) :
    Summable (fun i => (A ^ (d^(i+1) : ℕ))⁻¹) := by
  have hp : (0:ℝ) < A := by linarith
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hA))
  intro i
  rw [inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hA.le
    ((Nat.le_succ i).trans (Nat.lt_pow_self hd).le))

private theorem error_bound (hd : 3 ≤ d) (hA : (1:ℝ) < b) {C : ℝ} (hC : 0 < C)
    (ha : ∀ i, |(a i : ℝ)| ≤ C) (n : ℕ) :
    |value d b a - truncation d b a n| ≤ (C * (1 - (b:ℝ)⁻¹)⁻¹) / height d b n := by
  have hp : (0:ℝ) < b := by linarith
  let f i := (a i : ℝ) * (height d b i)⁻¹
  have hf : Summable f := by
    apply Summable.of_norm_bounded ((summable (d:=d) (by omega) hA).mul_left C)
    intro i
    have hw : 0 ≤ (height d b i)⁻¹ := by unfold height; positivity
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (ha i) hw
  have he : value d b a = truncation d b a n + ∑' i, f (i+n) :=
    (hf.sum_add_tsum_nat_add n).symm
  rw [he, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hgeo := (hasSum_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hA)).mul_left (C / height d b n)
  have hm (i : ℕ) : ‖f (i+n)‖ ≤ C / height d b n * (b:ℝ)⁻¹ ^ i := by
    have hle : d ^ (n+1) + i ≤ d ^ (i+n+1) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := Nat.pow_lt_pow_right (show 1 < d by omega) (show i+n+1 < i+1+n+1 by omega)
        omega
    have hx : height d b n * (b : ℝ)^i ≤ height d b (i+n) := by
      unfold height
      rw [← pow_add]
      exact pow_le_pow_right₀ hA.le hle
    have hw : 0 ≤ (height d b (i+n))⁻¹ := by unfold height; positivity
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, inv_pow, ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_div]
    have hp' := mul_pos (lt_of_lt_of_le zero_lt_one (height_one (d:=d) hA n)) (pow_pos hp i)
    exact (div_le_div_of_nonneg_right (ha _) (hp'.le.trans hx)).trans
      (div_le_div_of_nonneg_left hC.le hp' hx)
  have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hm hgeo.summable
  exact (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum hm hgeo.summable).trans_eq (hgeo.tsum_eq.trans (by ring)))

private def idx (a : ℕ → ℚ) := Nat.nth (fun n ↦ a n ≠ 0)

private theorem increasing (ha : ∃ᶠ n in atTop, a n ≠ 0) : StrictMono (idx a) :=
  Nat.nth_strictMono (Nat.frequently_atTop_iff_infinite.mp ha)

private theorem nonzero (ha : ∃ᶠ n in atTop, a n ≠ 0) (k : ℕ) : a (idx a k) ≠ 0 :=
  Nat.nth_mem_of_infinite (Nat.frequently_atTop_iff_infinite.mp ha) k

private theorem height_gap (ha : ∃ᶠ n in atTop, a n ≠ 0) (A : ℝ) (k : ℕ) :
    height d A (idx a (k+1)) = height d A (idx a k) ^ ((d:ℝ)^retainedGap a k) := by
  have h : idx a k < idx a (k+1) := increasing ha (Nat.lt_succ_self k)
  have he : idx a k + retainedGap a k = idx a (k+1) := by
    change idx a k + (idx a (k+1)+1 - (idx a k+1)) = _
    omega
  have hh := height_add d A (idx a k) (retainedGap a k)
  rw [he, ← Real.rpow_natCast] at hh
  push_cast at hh
  exact hh

private theorem between (ha : ∃ᶠ n in atTop, a n ≠ 0) {k n : ℕ}
    (h₁ : idx a k < n) (h₂ : n ≤ idx a (k+1)) (A : ℝ) :
    truncation d A a n = truncation d A a (idx a k+1) := by
  induction n, h₁ using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hz : a n = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, idx a i = n :=
        Nat.subset_range_nth (p := fun j ↦ a j ≠ 0) hne
      have hki : k < i := (increasing ha).lt_iff_lt.mp (by omega)
      have hik : i < k+1 := (increasing ha).lt_iff_lt.mp (by omega)
      omega
    have he : truncation d A a (n+1) = truncation d A a n + (a n:ℝ)*(height d A n)⁻¹ :=
      sum_range_succ _ _
    rw [he, hz, Rat.cast_zero, zero_mul, add_zero]
    exact ih (by omega)

private theorem prefix_fraction (hd : 3 ≤ d) (hb : 1 < b) (hz : ∀ i, ∃ z : ℤ, a i = z) (n : ℕ) :
    ∃ p : ℤ, truncation d b a n = (p:ℝ) / (b:ℝ) ^ (d^n : ℕ) := by
  have hb₀ : (0:ℝ) < b := by exact_mod_cast zero_lt_one.trans hb
  induction n with
  | zero => exact ⟨0, by simp [truncation]⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨z,he⟩ := hz n
    refine ⟨p*((b:ℤ)^(d^n : ℕ))^(d-1) + z, ?_⟩
    have ht : truncation d b a (n+1) = truncation d b a n + (a n:ℝ)*(height d b n)⁻¹ :=
      sum_range_succ _ _
    rw [ht,hp,he,height,pow_succ d n,pow_mul]
    push_cast
    have hh : ((b:ℝ)^(d^n : ℕ))^d = ((b:ℝ)^(d^n : ℕ))^(d-1) * ((b:ℝ)^(d^n : ℕ)) := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]
    rw [hh]
    field_simp

/-- A nonzero last letter z forces R^d to divide q z² even for composite b. -/
private theorem exact_denominator (hd : 3 ≤ d) {R u z p : ℤ} {q : ℕ}
    (hR : 0 < (R:ℝ)) (hq : 0 < (q:ℝ)) (hz : z ≠ 0)
    (he : (u:ℝ)/R + z * ((R:ℝ)^d)⁻¹ = (p:ℝ)/q) :
    (R:ℝ)^d ≤ q * |(z:ℝ)|^2 := by
  let m : ℤ := p * (z-u*R^(d-1)) + q*u^2*R^(d-2)
  have h : (m:ℝ) * (R:ℝ)^d = q * (z:ℝ)^2 := by
    have hh : (p:ℝ)*R^d = ((u:ℝ)*R^(d-1) + z)*q := by
      rw [← div_eq_div_iff hq.ne' (pow_pos hR _).ne', ← he]
      rw [show (R:ℝ)^d = (R:ℝ)^(d-1)*R by
        rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]]
      field_simp
    have hpow : (R:ℝ)^(d-2)*R^d = ((R:ℝ)^(d-1))^2 := by
      rw [← pow_add,← pow_mul, show d-2+d=(d-1)*2 by omega]
    unfold m
    push_cast
    calc
      _ = (p:ℝ)*R^d * (z-u*(R:ℝ)^(d-1)) + q*(u:ℝ)^2 * ((R:ℝ)^(d-2)*R^d) := by ring
      _ = _ := by rw [hh,hpow]; ring
  have hm : m ≠ 0 := by
    intro h₀
    rw [h₀,Int.cast_zero,zero_mul] at h
    have hz' : (z:ℝ) ≠ 0 := by exact_mod_cast hz
    exact (by positivity : 0 < (q:ℝ) * (z:ℝ)^2).ne h
  have habs := congrArg abs h
  rw [abs_mul,abs_of_pos (pow_pos hR _),abs_of_nonneg (mul_nonneg hq.le (sq_nonneg _))] at habs
  rw [sq_abs,← habs]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs hm)

private theorem last_bound (hd : 3 ≤ d) (hb : 1 < b) (hz : ∀ i, ∃ z : ℤ, a i = z)
    {p : ℤ} {q n : ℕ} (hq : 0 < (q:ℝ)) (hn : a n ≠ 0)
    (he : truncation d b a (n+1) = (p:ℝ)/q) :
    height d b n ≤ q * |(a n:ℝ)|^2 := by
  obtain ⟨u,hu⟩ := prefix_fraction hd hb hz n
  obtain ⟨z,hz'⟩ := hz n
  have hz₀ : z ≠ 0 := fun h ↦ hn (by simp [hz', h])
  have ht : truncation d b a (n+1) = truncation d b a n + (a n:ℝ)*(height d b n)⁻¹ :=
    sum_range_succ _ _
  have hb₀ : (0:ℝ) < b := by exact_mod_cast zero_lt_one.trans hb
  rw [ht,hu,height,hz',pow_succ d n,pow_mul] at he
  rw [height,hz',pow_succ d n,pow_mul]
  push_cast at he ⊢
  have hh := exact_denominator hd (R := (b:ℤ)^(d^n : ℕ)) (u := u) (p := p)
    (by push_cast; positivity) hq hz₀ (by push_cast; exact he)
  push_cast at hh
  exact hh

private theorem fraction_spread {q : ℕ} {p r u : ℤ} (hr : 0 < (r:ℝ)) (hq : 0 < (q:ℝ))
    (hne : (u:ℝ)/r ≠ (p:ℝ)/q) :
    1 / (q * (r:ℝ)) ≤ |(u:ℝ)/r - (p:ℝ)/q| := by
  have h : u*(q:ℤ) - p*r ≠ 0 := by
    intro he
    apply hne
    rw [div_eq_div_iff hr.ne' hq.ne']
    exact_mod_cast sub_eq_zero.mp he
  have h' : 1 ≤ |(u:ℝ)*q - p*r| := by exact_mod_cast Int.one_le_abs h
  rw [div_sub_div _ _ hr.ne' hq.ne', abs_div, abs_of_pos (mul_pos hr hq),
    mul_comm (q:ℝ), mul_comm (r:ℝ) (p:ℝ)]
  exact div_le_div_of_nonneg_right h' (by positivity)

private theorem bounded (hf : (Set.range a).Finite) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, |(a n : ℝ)| ≤ C := by
  obtain ⟨M,hM⟩ := (hf.image (fun q : ℚ ↦ |(q : ℝ)|)).bddAbove
  exact ⟨|M|+1,by positivity,fun n ↦
    (hM (Set.mem_image_of_mem (fun q : ℚ ↦ |(q : ℝ)|) (Set.mem_range_self n))).trans
      ((le_abs_self M).trans (by linarith))⟩


/-- A cutoff making the omitted tail smaller than half the separation
between different rational numbers with the relevant denominators. -/
private theorem cutoff (hd : 3 ≤ d) (hb : (1:ℝ) < b) {N : ℕ} {y : ℝ}
    (hy : height d b N ^ (d-1) ≤ y) :
    ∃ n ≥ N, y ≤ height d b n ^ (d-1) ∧ height d b n ≤ y ^ 2 := by
  have hi : ∃ n, N ≤ n ∧ y < height d b n ^ (d-1) := by
    obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
      ((height_tendsto hd hb).eventually (eventually_gt_atTop y))).exists
    refine ⟨n,hn,hn'.trans_le ?_⟩
    simpa using pow_le_pow_right₀ (height_one (d:=d) hb n) (show 1 ≤ d-1 by omega)
  obtain ⟨hn,hl⟩ := Nat.find_spec hi
  have hN : N < Nat.find hi := lt_of_le_of_ne hn (fun h => (h ▸ hy).not_gt hl)
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hi ≠ 0 by omega)
  rw [he] at hN hl
  have hle : height d b n ^ (d-1) ≤ y :=
    le_of_not_gt fun hx => Nat.find_min hi (show n < Nat.find hi by omega) ⟨by omega,hx⟩
  refine ⟨n+1,hN.le,hl.le,?_⟩
  rw [height_add,pow_one]
  apply le_trans _ (pow_le_pow_left₀ (by unfold height; positivity) hle 2)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (height_one (d:=d) hb n) (by omega)

private theorem locate (ha : ∃ᶠ n in atTop, a n ≠ 0) {n K : ℕ} (hn : idx a K ≤ n) :
    ∃ k ≥ K, idx a k ≤ n ∧ n < idx a (k+1) := by
  have h : ∃ k, n < idx a k := ((increasing ha).tendsto_atTop.eventually
    (eventually_gt_atTop n)).exists
  have h₁ := Nat.find_spec h
  have h₂ : K < Nat.find h := (increasing ha).lt_iff_lt.mp (hn.trans_lt h₁)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h ≠ 0 by omega)
  rw [hk] at h₁ h₂
  exact ⟨k, by omega, le_of_not_gt (Nat.find_min h (show k < Nat.find h by omega)), h₁⟩

private theorem half_gap {x y z T Y W : ℝ} (hy : 0 < Y) (hw : 0 < W)
    (h : 2*T*Y ≤ W) (h₁ : 1/Y ≤ |x-y|) (h₂ : |x-z| ≤ T/W) :
    1/(2*Y) ≤ |z-y| := by
  have hu := h₂.trans ((div_le_div_iff₀ hw (by positivity : 0 < 2*Y)).mpr
    (by linarith : T*(2*Y) ≤ 1*W))
  have hv := h₁.trans (abs_sub_le x z y)
  rw [show 1/Y = 2*(1/(2*Y)) by ring] at hv
  linarith

private theorem tail_lower (hd : 3 ≤ d) (hb : (1:ℝ) < b) (hz : ∀ i, ∃ z : ℤ, a i = z)
    {C : ℝ} (hC : 0 < C) (hc : ∀ i, |(a i:ℝ)| ≤ C) :
    ∀ᶠ i in atTop, a i ≠ 0 →
      1/(2*height d b i) ≤ |value d b a - truncation d b a i| := by
  let T := C*(1-(b:ℝ)⁻¹)⁻¹
  filter_upwards [(height_tendsto hd hb).eventually (eventually_ge_atTop (2*T))]
    with i hi
  intro hne
  have hh := height_one (d:=d) hb i
  have hp := zero_lt_one.trans_le hh
  have h₁ : 2*T*height d b i ≤ height d b (i+1) := by
    rw [height_add, pow_one, show height d b i ^ d = height d b i ^ (d-1) * height d b i by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]]
    exact mul_le_mul_of_nonneg_right (hi.trans (by simpa using pow_le_pow_right₀ hh (show 1 ≤ d-1 by omega))) hp.le
  have h₂ : 1/height d b i ≤ |truncation d b a (i+1) - truncation d b a i| := by
    obtain ⟨z,he⟩ := hz i
    have hz₀ : z ≠ 0 := fun h ↦ hne (by simp [he,h])
    have ht : truncation d b a (i+1) = truncation d b a i + (a i:ℝ)*(height d b i)⁻¹ :=
      sum_range_succ _ _
    rw [ht, add_sub_cancel_left, abs_mul, he]
    rw [one_div]
    exact (le_abs_self _).trans
      (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hz₀))
  apply half_gap hp (zero_lt_one.trans_le (height_one (d:=d) hb _)) h₁ h₂
  rw [abs_sub_comm]
  exact error_bound hd hb hC hc (i+1)

private theorem lower (hd : 3 ≤ d) (hb : 1 < b) (hz : ∀ i, ∃ z : ℤ, a i = z)
    (hf : (Set.range a).Finite) (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    growth d a ≤ exponent (value d b a) := by
  rw [exponent_eq]
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  obtain ⟨C,hC,hc⟩ := bounded hf
  by_contra! h
  obtain ⟨s,hs,hx,hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hg : ∃ᶠ k in atTop, s < (d:ℝ)^retainedGap a k := by
    unfold growth at hr
    exact (frequently_lt_of_lt_limsup (h := hr)).mono fun _ hn ↦
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hn
  let q (k : ℕ) := b ^ (d^(idx a k + 1) : ℕ)
  have hq : Tendsto q atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < d by omega)).comp
        ((tendsto_add_atTop_nat 1).comp (increasing ha).tendsto_atTop))
  apply hx.not_ge
  refine le_iSup₂_of_le s ?_ le_rfl
  have htail := ((increasing ha).tendsto_atTop.comp (tendsto_add_atTop_nat 1)).eventually
    (tail_lower hd hb' hz hC hc)
  refine ⟨C*(1-(b:ℝ)⁻¹)⁻¹+1,hq.frequently ((hg.and_eventually htail).mono ?_)⟩
  rintro k ⟨hk,htail'⟩
  obtain ⟨p,hp⟩ := prefix_fraction hd hb hz (idx a k+1)

  have he := between (d:=d) ha (k := k) (n := idx a (k+1)) (increasing ha (Nat.lt_succ_self k)) le_rfl b
  change truncation d b a (idx a k+1) = (p:ℝ) / height d b (idx a k) at hp
  refine ⟨p,?_,?_⟩
  · rw [show (q k:ℝ) = height d b (idx a k) by simp [q,height], ← hp, ← he]
    exact sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (by unfold height; positivity) (htail' (nonzero ha _))))
  rw [show (q k:ℝ) = height d b (idx a k) by simp [q,height], ← hp, ← he]
  have ht := error_bound hd hb' hC hc (idx a (k+1))
  rw [height_gap ha] at ht
  have hv := height_one (d:=d) hb' (idx a k)
  have hpos : 0 < 1-(b:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb')
  have hd : 0 < height d b (idx a k) ^ s := Real.rpow_pos_of_pos (zero_lt_one.trans_le hv) _
  exact ht.trans_lt ((div_le_div_of_nonneg_left (by positivity) hd
    (Real.rpow_le_rpow_of_exponent_le hv hk.le)).trans_lt
      (div_lt_div_of_pos_right (by linarith) hd))

private theorem three_le_gap (hd : 3 ≤ d) (ha : ∃ᶠ n in atTop, a n ≠ 0) (k : ℕ) :
    3 ≤ (d:ℝ)^retainedGap a k := by
  have h : idx a k < idx a (k+1) := increasing ha (Nat.lt_succ_self k)
  have h' : 1 ≤ retainedGap a k := by
    change 1 ≤ idx a (k+1)+1 - (idx a k+1)
    omega
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  exact hd'.trans (by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ d by linarith) h')

private theorem upper (hd : 3 ≤ d) (hb : 1 < b) (hz : ∀ i, ∃ z : ℤ, a i = z)
    (hf : (Set.range a).Finite) (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    exponent (value d b a) ≤ growth d a := by
  rw [exponent_eq]
  refine iSup_le fun s ↦ iSup_le fun hs ↦ le_of_not_gt fun h ↦ ?_
  obtain ⟨r,hr₀,hr,hrs⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hrs' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr₀).mp hrs
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  obtain ⟨C,hC,hc⟩ := bounded hf
  let T := C*(1-(b:ℝ)⁻¹)⁻¹
  let M := 2*T+1
  have hT : 0 < T := by
    have := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb')
    unfold T; positivity
  have hM : 1 ≤ M := by unfold M; linarith
  have hM₀ := zero_lt_one.trans_le hM
  have hg : ∀ᶠ k in atTop, (d:ℝ)^retainedGap a k < r := by
    unfold growth at hr
    exact (eventually_lt_of_limsup_lt hr).mono fun _ hk ↦
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hk
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hg.and
    ((increasing ha).tendsto_atTop.eventually (tail_lower hd hb' hz hC hc)))
  have hr₃ := (three_le_gap hd ha K).trans (hK K le_rfl).1.le
  let D := max (M^2) ((C^2)^r)
  obtain ⟨R,hR,hq⟩ := hs.exists_pos
  obtain ⟨q,⟨hq₁,p,_,hp⟩,hq₂,hq₃⟩ := (hq.and_eventually
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (height d b (idx a K)^(d-1)))).and
      (((tendsto_rpow_atTop (sub_pos.mpr hrs')).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (2*R*D))))).exists
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq₁
  have hq₀ := zero_lt_one.trans_le hq'
  have hbad (Y : ℝ) (hy : 0 < Y) (hy' : Y ≤ D * (q:ℝ)^r)
      (hl : 1/(2*Y) ≤ |value d b a - (p:ℝ)/q|) : False := by
    apply (hl.trans_lt hp).not_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    change 2*R*D ≤ (q:ℝ)^(s-r) at hq₃
    rw [Real.rpow_sub hq₀] at hq₃
    exact (by linarith [mul_le_mul_of_nonneg_left hy' hR.le] :
      R*(2*Y) ≤ 2*R*D*(q:ℝ)^r).trans ((le_div_iff₀ (by positivity)).mp hq₃)
  obtain ⟨n,hn,hlo,hhi⟩ := cutoff hd hb' (N := idx a K)
    (y := M*q) (le_trans hq₂ (le_mul_of_one_le_left hq₀.le hM))
  have hx := zero_lt_one.trans_le (height_one (d:=d) hb' n)
  by_cases he : truncation d b a (n+1) = (p:ℝ)/q
  · obtain ⟨k,hk,hkn,hnk⟩ := locate ha hn
    have hgk := (hK k hk).1.le
    have ht := (hK (k+1) (by omega)).2 (nonzero ha _)
    have he' := (between (d:=d) ha (Nat.lt_succ_of_le hkn) hnk b).symm.trans he
    have he'' := (between (d:=d) ha (k := k) (increasing ha (Nat.lt_succ_self k)) le_rfl b).trans he'
    rw [he''] at ht
    have hbnd := last_bound hd hb hz hq₀ (nonzero ha k) he'
    apply hbad _ (zero_lt_one.trans_le (height_one (d:=d) hb' _)) _ ht
    calc
      _ = height d b (idx a k) ^ ((d:ℝ)^retainedGap a k) := height_gap ha _ _
      _ ≤ height d b (idx a k) ^ r := Real.rpow_le_rpow_of_exponent_le (height_one (d:=d) hb' _) hgk
      _ ≤ (C^2*(q:ℝ))^r := by
        apply Real.rpow_le_rpow (zero_le_one.trans (height_one (d:=d) hb' _)) _ hr₀
        exact hbnd.trans (by rw [mul_comm (C^2)]; gcongr; apply hc)
      _ ≤ _ := by
        rw [Real.mul_rpow (by positivity) hq₀.le]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hlow : 1/((q:ℝ)*height d b n) ≤ |truncation d b a (n+1) - (p:ℝ)/q| := by
      obtain ⟨u,hu⟩ := prefix_fraction hd hb hz (n+1)
      rw [hu] at he ⊢
      have hh := fraction_spread (r := (b:ℤ)^(d^(n+1) : ℕ)) (u := u) (p := p)
        (by push_cast; exact hx) hq₀ (by push_cast; exact he)
      push_cast at hh
      exact hh
    have htail : 2*T*((q:ℝ)*height d b n) ≤ height d b (n+1) := by
      rw [height_add, pow_one, show height d b n ^ d = height d b n ^ (d-1) * height d b n by
        rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)], ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hx.le
      exact (mul_le_mul_of_nonneg_right (show 2*T ≤ M by unfold M; linarith) hq₀.le).trans hlo
    refine hbad _ (mul_pos hq₀ hx) ?_ (half_gap (mul_pos hq₀ hx)
      (zero_lt_one.trans_le (height_one (d:=d) hb' _)) htail hlow ?_)
    · calc
        _ ≤ (q:ℝ) * (M*q)^2 := mul_le_mul_of_nonneg_left hhi hq₀.le
        _ = M^2 * (q:ℝ)^(3:ℝ) := by rw [Real.rpow_ofNat]; ring
        _ ≤ D * (q:ℝ)^r := mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow_of_exponent_le hq' hr₃) (by positivity)
          ((sq_nonneg _).trans (le_max_left _ _))
    · rw [abs_sub_comm]
      exact error_bound hd hb' hC hc _

/-- For d ≥ 3, arbitrary omissions and finite rational coefficient alphabets
are allowed as long as the support remains infinite. -/
theorem exact_formula (hd : 3 ≤ d) (hb : 1 < b) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    exponent (∑' i, (a i : ℝ) / (b:ℝ)^(d^(i+1) : ℕ)) =
      limsup (fun k ↦ ENNReal.ofReal ((d:ℝ)^(retained a (k+1) - retained a k))) atTop := by
  obtain ⟨u,hu,hz⟩ := clear_denominators hf
  have hf' : (Set.range fun n ↦ u * a n).Finite :=
    (hf.image (u * ·)).subset (by rintro _ ⟨n,rfl⟩; exact ⟨a n,⟨n,rfl⟩,rfl⟩)
  have ha' := ha.mono fun _ hn ↦ mul_ne_zero hu hn
  have he := le_antisymm (upper hd hb hz hf' ha') (lower hd hb hz hf' ha')
  have hg : growth d (fun n ↦ u*a n) = growth d a := by
    have heq : (fun n ↦ u*a n ≠ 0) = (fun n ↦ a n ≠ 0) := by
      funext n
      simp [hu]
    simp only [growth,retainedGap,retained,heq]
  rw [hg] at he
  simpa only [value,height,div_eq_mul_inv,Rat.cast_mul,mul_assoc,tsum_mul_left,
    exponent_rat_mul hu,growth,retainedGap] using he

end CantorSpectrum.PowerGap
