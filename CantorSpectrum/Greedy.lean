module

public import CantorSpectrum.FairBits

/-! A deterministic sequence avoiding countably many families of finite tests.
All decisions use finite sets, rational arithmetic and comparisons. -/

@[expose] public section
open Filter Finset

namespace CantorSpectrum.Random.Greedy

/-- Forbidden prefixes of one fixed length. -/
structure Screen where
  len : ℕ
  bad : Finset (Fin len → Bool)

def Screen.hit (E : Screen) (b : Path) : Prop := takeBits E.len b ∈ E.bad

def Screen.mass (E : Screen) : ℚ := E.bad.card / (2:ℚ)^E.len

/-- Set the next bit, leaving all the others unchanged. -/
def insertBit (p : Path) (n : ℕ) (x : Bool) : Path :=
  fun i => if i = n then x else p i

variable {L n : ℕ}

def agrees (w : Fin L → Bool) (p : Path) (n : ℕ) : Prop :=
  ∀ i : Fin L, i.val < n → w i = p i.val

instance (w : Fin L → Bool) (p : Path) (n : ℕ) : Decidable (agrees w p n) := by
  unfold agrees
  infer_instance

def fee (w : Fin L → Bool) (p : Path) (n : ℕ) : ℚ :=
  if agrees w p n then 1 / (2:ℚ)^(L-n) else 0

private theorem fee_nonneg (w : Fin L → Bool) (p : Path) (n : ℕ) :
    0 ≤ fee w p n := by
  unfold fee
  split <;> positivity

private theorem fee_max (w : Fin L → Bool) (p : Path) (n : ℕ) :
    fee w p n ≤ 2^n / (2:ℚ)^L := by
  unfold fee
  split
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · positivity

private theorem agrees_succ (w : Fin L → Bool) (p : Path) (n : ℕ) (x : Bool) :
    agrees w (insertBit p n x) (n+1) ↔
    agrees w p n ∧ ∀ h : n < L, w ⟨n,h⟩ = x := by
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [insertBit,hi.ne] using h i (by omega),
      fun hn => by simpa [insertBit] using h ⟨n,hn⟩ (by simp)⟩
  · rintro ⟨ha,hb⟩ i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · have hn : n < L := e ▸ i.isLt
      have he : i = ⟨n,hn⟩ := Fin.ext e
      rw [he]
      simpa [insertBit] using hb hn
    · simpa [insertBit,e.ne] using ha i e

private theorem fee_split (w : Fin L → Bool) (p : Path) (n : ℕ) :
    fee w (insertBit p n false) (n+1) + fee w (insertBit p n true) (n+1) =
      2 * fee w p n := by
  simp only [fee, agrees_succ]
  by_cases ha : agrees w p n
  · by_cases hn : n < L
    · cases hb : w ⟨n,hn⟩ <;>
        simp [ha,hn,hb,show L-n = L-(n+1)+1 by omega,pow_succ]
    · norm_num [ha,hn,show L-n = 0 by omega,show L-(n+1) = 0 by omega]
  · simp [ha]

def Screen.score (E : Screen) (p : Path) (n : ℕ) : ℚ :=
  ∑ w ∈ E.bad, fee w p n

theorem Screen.score_nonneg (E : Screen) (p : Path) (n : ℕ) :
    0 ≤ E.score p n := sum_nonneg (fun _ _ => fee_nonneg _ _ _)

theorem Screen.score_max (E : Screen) (p : Path) (n : ℕ) :
    E.score p n ≤ 2^n * E.mass := by
  apply (sum_le_card_nsmul _ _ _ (fun w _ => fee_max w p n)).trans
  unfold mass
  rw [nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem Screen.score_split (E : Screen) (p : Path) (n : ℕ) :
    E.score (insertBit p n false) (n+1) + E.score (insertBit p n true) (n+1) =
      2 * E.score p n := by
  unfold score
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl (fun _ _ => fee_split _ _ _)

theorem Screen.hit_score {E : Screen} {b p : Path} (h : E.hit b)
    (hn : E.len ≤ n) (hs : ∀ i < n, p i = b i) : 1 ≤ E.score p n := by
  have ha : agrees (takeBits E.len b) p n := fun i hi => (hs i.val hi).symm
  apply le_trans _ (single_le_sum (f := fun w => fee w p n) (fun _ _ => fee_nonneg _ _ _) h)
  simp [fee,ha,Nat.sub_eq_zero_of_le hn]

/-- At time n we include the first n+1 families. Discard an individual
test if its probability exceeds the prescribed budget. -/
def admitted (E : Screen) (n : ℕ) : Prop := E.mass ≤ 1 / (2:ℚ)^(3*n+1)

instance (E : Screen) (n : ℕ) : Decidable (admitted E n) := by
  unfold admitted
  infer_instance

abbrev Family := ℕ → ℕ → Screen

variable (G : Family)

def row (j : ℕ) (p : Path) (n : ℕ) : ℚ :=
  ∑ i ∈ range (j+1), if admitted (G j i) j then (G j i).score p n else 0

theorem row_nonneg (j : ℕ) (p : Path) (n : ℕ) : 0 ≤ row G j p n := by
  apply sum_nonneg
  intro i _
  split
  · exact Screen.score_nonneg _ _ _
  · exact le_rfl

theorem row_max (p : Path) (n : ℕ) :
    row G n p n ≤ 1 / (2:ℚ)^(n+1) := by
  have h (i : ℕ) (hi : i ∈ range (n+1)) :
      (if admitted (G n i) n then (G n i).score p n else 0) ≤
        (2:ℚ)^n * (1 / (2:ℚ)^(3*n+1)) := by
    split
    · rename_i hh
      exact (Screen.score_max _ _ _).trans (mul_le_mul_of_nonneg_left hh (by positivity))
    · positivity
  apply (sum_le_card_nsmul _ _ _ h).trans
  rw [card_range,nsmul_eq_mul]
  have hn : ((n+1:ℕ):ℚ) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self
  calc
    _ ≤ (2:ℚ)^n * (2^n * (1 / (2:ℚ)^(3*n+1))) := by gcongr
    _ = _ := by rw [show 3*n+1 = n+(n+(n+1)) by omega, pow_add,pow_add]; field_simp

def total (j : ℕ) (p : Path) (n : ℕ) : ℚ :=
  ∑ i ∈ range j, row G i p n

theorem total_split (j : ℕ) (p : Path) (n : ℕ) :
    total G j (insertBit p n false) (n+1) + total G j (insertBit p n true) (n+1) =
      2 * total G j p n := by
  unfold total row
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : admitted (G a i) a
  · simpa only [ite_eq_left h] using Screen.score_split (G a i) p n
  · simp [h]

def nextBit (p : Path) (n : ℕ) : Bool :=
  decide (total G (n+1) (insertBit p n true) (n+1) <
    total G (n+1) (insertBit p n false) (n+1))

def prefixPath : ℕ → Path
  | 0 => fun _ => false
  | n+1 => insertBit (prefixPath n) n (nextBit G (prefixPath n) n)

/-- Output the bit at position n after n+1 finite stages. -/
def bits (n : ℕ) : Bool := prefixPath G (n+1) n

theorem invariant (n : ℕ) :
    total G n (prefixPath G n) n ≤ 1 - 1 / (2:ℚ)^n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    let p := prefixPath G n
    have h : total G (n+1) p n ≤ 1 - 1 / (2:ℚ)^(n+1) := by
      have he : (1:ℚ) / 2^n = 2 * (1 / (2:ℚ)^(n+1)) := by rw [pow_succ]; field_simp
      unfold total at *
      rw [sum_range_succ]
      unfold p
      linarith only [row_max G (prefixPath G n) n,ih,he]
    have hsplit := total_split G (n+1) p n
    rw [prefixPath]
    change total G (n+1) (insertBit p n (nextBit G p n)) (n+1) ≤ _
    unfold nextBit
    by_cases hlt : total G (n+1) (insertBit p n true) (n+1) < total G (n+1) (insertBit p n false) (n+1)
    · rw [decide_eq_true hlt]; linarith only [h,hsplit,hlt]
    · rw [decide_eq_false hlt]; linarith only [h,hsplit,hlt]

theorem prefix_stable {i : ℕ} (hi : i < n) : prefixPath G n i = bits G i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst i; rfl
    · rw [prefixPath]
      simpa [insertBit, e.ne] using ih e

theorem avoids {i j : ℕ} (hi : i ≤ j) (ha : admitted (G j i) j) :
    ¬(G j i).hit (bits G) := by
  intro he
  let n := j + 1 + (G j i).len
  have hh := Screen.hit_score (n := n) he (by unfold n; omega)
    (fun _ h => prefix_stable G h)
  have hr : 1 ≤ row G j (prefixPath G n) n := by
    have hnonneg (k : ℕ) (_ : k ∈ range (j+1)) :
        0 ≤ (if admitted (G j k) j then (G j k).score (prefixPath G n) n else 0) := by
      split
      · exact Screen.score_nonneg _ _ _
      · exact le_rfl
    apply le_trans _ (single_le_sum hnonneg (mem_range.mpr (Nat.lt_succ_of_le hi)))
    rwa [ite_eq_left ha]
  have ht : 1 ≤ total G n (prefixPath G n) n :=
    hr.trans (single_le_sum (fun _ _ => row_nonneg G _ _ _) (mem_range.mpr (by unfold n;omega)))
  have hp : 0 < 1 / (2:ℚ)^n := by positivity
  linarith only [ht,invariant G n,hp]

/-- A fixed polynomial prefactor is harmless. Four successive test levels
are examined per stage, so every sufficiently large level is covered. -/
theorem eventually_admitted (S : ℕ → Screen) (k δ : ℕ)
    (hk : ∀ᶠ d in atTop, (S d).mass * (2:ℚ)^d ≤ k * (d:ℚ)^5) :
    ∀ᶠ n in atTop, admitted (S (4*n+δ)) n := by
  have hg := (summable_pow_mul_geometric_of_norm_lt_one 5
    (by norm_num : ‖(2⁻¹:ℝ)‖ < 1)).tendsto_atTop_zero
  have hh := (hg.const_mul ((2:ℝ) * k * ((4:ℝ)+δ)^5))
  rw [mul_zero] at hh
  have hd : Tendsto (fun n : ℕ => 4*n+δ) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop a).mono fun n hn => by omega
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    hd.eventually hk,eventually_ge_atTop 1] with n hn hcost hn₁
  have he : 2*k*((4:ℚ)+δ)^5 * (n:ℚ)^5 ≤ 2^n := by
    change (2:ℝ) * k * ((4:ℝ)+δ)^5 * ((n:ℝ)^5 * (2⁻¹:ℝ)^n) < 1 at hn
    rw [inv_pow, ← mul_assoc, ← div_eq_mul_inv,div_lt_one (by positivity)] at hn
    exact_mod_cast hn.le
  have hd' : (4*(n:ℚ)+δ) ≤ (4+(δ:ℚ))*n := by
    have hh' : (1:ℚ) ≤ n := by exact_mod_cast hn₁
    nlinarith
  have hle : (2:ℚ) * (k * ((4*n+δ:ℕ):ℚ)^5) ≤ 2^n := by
    push_cast
    refine le_trans ?_ he
    rw [mul_assoc (2:ℚ) (k:ℚ), mul_assoc, mul_assoc (k:ℚ), ← mul_pow]
    gcongr
  apply (le_div_iff₀ (by positivity : 0 < (2:ℚ)^(3*n+1))).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℚ)^n)
  rw [one_mul,mul_assoc, ← pow_add,show 3*n+1+n = 4*n+1 by omega,pow_succ,← mul_assoc]
  calc
    _ ≤ (S (4*n+δ)).mass * (2:ℚ)^(4*n+δ) * 2 := by
      have hnn : 0 ≤ (S (4*n+δ)).mass := by unfold Screen.mass; positivity
      gcongr <;> norm_num
    _ ≤ (k * ((4*n+δ:ℕ):ℚ)^5) * 2 := mul_le_mul_of_nonneg_right hcost (by norm_num)
    _ ≤ _ := by rwa [mul_comm]

/-- The index i can encode an arbitrary fixed list of integer parameters. -/
theorem eventually_avoids (S : ℕ → Screen) (k : ℕ)
    (hk : ∀ᶠ d in atTop, (S d).mass * (2:ℚ)^d ≤ k * (d:ℚ)^5)
    (hG : ∀ δ : Fin 4, ∃ i, ∀ n, G n i = S (4*n+δ.val)) :
    ∀ᶠ d in atTop, ¬(S d).hit (bits G) := by
  have h (δ : Fin 4) : ∀ᶠ n in atTop, ¬(S (4*n+δ.val)).hit (bits G) := by
    obtain ⟨i,hi⟩ := hG δ
    filter_upwards [eventually_ge_atTop i,eventually_admitted S k δ.val hk] with n hn ha
    rw [← hi n] at ha ⊢
    exact avoids G hn ha
  have ht : Tendsto (fun d : ℕ => d/4) atTop atTop :=
    tendsto_atTop.2 fun l => (eventually_ge_atTop (l*4)).mono fun n hn => by omega
  filter_upwards [ht.eventually (eventually_all.mpr h)] with d hd
  simpa only [Nat.div_add_mod] using hd ⟨d%4, Nat.mod_lt _ (by decide)⟩

def fill (w : Fin L → Bool) : Path := fun j => if h : j < L then w ⟨j,h⟩ else false

@[simp] theorem take_fill (w : Fin L → Bool) : takeBits L (fill w) = w := by
  funext i
  simp [takeBits,fill]

theorem Screen.mass_poly (E : Screen) {d k : ℕ}
    (h : E.bad.card * 2^d ≤ k * d^5 * 2^E.len) :
    E.mass * (2:ℚ)^d ≤ k * (d:ℚ)^5 := by
  unfold mass
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast h

end CantorSpectrum.Random.Greedy
