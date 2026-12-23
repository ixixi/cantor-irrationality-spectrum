module

public import CantorSpectrum.Greedy
public import CantorSpectrum.Universal

/-! Replacing the unrestricted witnesses in the obstruction events by
bounded integer data and rational comparisons. -/
@[expose] public section

open Filter Finset MeasureTheory
open scoped ENNReal
namespace CantorSpectrum.Random.Greedy

noncomputable section
theorem Screen.prob (E : Screen) :
    fairBits {b | E.hit b} = E.bad.card * ((2:ℝ≥0∞)^E.len)⁻¹ := by
  have hs : takeBits E.len '' {b | E.hit b} = (↑E.bad : Set (Fin E.len → Bool)) := by
    ext w
    exact ⟨by rintro ⟨b,hb,rfl⟩; exact hb, fun hw =>
      ⟨fill w, by simpa [Screen.hit] using hw, take_fill w⟩⟩
  rw [fairBits_count (L := E.len)
    (by intro b b' hb; simp [Screen.hit,hb]),hs,Set.ncard_coe_finset]

theorem Screen.bound {E : Screen} {k d : ℕ}
    (h : fairBits {b | E.hit b} ≤ (k:ℝ≥0∞) * (2⁻¹:ℝ≥0∞)^d) :
    E.bad.card * 2^d ≤ k * 2^E.len := by
  rw [E.prob, ← ENNReal.inv_pow, ← div_eq_mul_inv (k:ℝ≥0∞),
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)),
    mul_right_comm, ENNReal.mul_inv_le_iff (by positivity) (by finiteness)] at h
  exact_mod_cast h

end

abbrev Box (B : ℕ) := Fin (2*B+1)

def readInt {B : ℕ} (i : Box B) : ℤ := (i.val:ℤ) - B

theorem readInt_bound {B : ℕ} (i : Box B) : |readInt i| ≤ B := by
  unfold readInt
  have := i.isLt
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem readInt_surj {z : ℤ} {B : ℕ} (hz : |z| ≤ B) : ∃ i : Box B, readInt i = z := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  refine ⟨⟨(z+B).toNat,by omega⟩,?_⟩
  change ((z+B).toNat:ℤ) - B = z
  omega

variable {A n F L m C d : ℕ} {S : ℤ}

def digits (v : Fin L → Box C) (i : ℕ) : ℤ :=
  if h : i < L then readInt (v ⟨i,h⟩) else 0

def dyadic (g : ℕ → ℤ) (n : ℕ) : ℚ := ∑ i ∈ range n, (g i : ℚ) / 2^(i+1)

theorem dyadic_cast (g : ℕ → ℤ) (n : ℕ) : (dyadic g n : ℝ) = prefixValue g n := by
  simp [dyadic,prefixValue]

theorem prefix_congr {f g : ℕ → ℤ} (h : ∀ i < L, f i = g i) :
    prefixValue f L = prefixValue g L := by
  exact sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

def runTest (A n F L m C d : ℕ) (S : ℤ) (b : Path) (v : Fin L → Box C) (q : ℚ) (a : ℤ) :
    Prop :=
  q.den < 2^(m+1) ∧ |dyadic (digits v) L - q| ≤ (C:ℚ) / 2^L ∧
  (∀ i : Fin L, A ≤ i.val → i.val < n → readInt (v i) = S * bit b i.val) ∧
  (∀ i : Fin L, n ≤ i.val → i.val < F → readInt (v i) = a * bit b i.val) ∧
  (∀ i : Fin L, F ≤ i.val → readInt (v i) = S * bit b i.val) ∧
  (a ≠ 0 ∨ F+A+d ≤ L ∨ (m+1+A+d ≤ n ∧ 2*m+2+A+d ≤ F))

instance (b : Path) (v : Fin L → Box C) (q : ℚ) (a : ℤ) :
    Decidable (runTest A n F L m C d S b v q a) := by
  unfold runTest
  infer_instance

def finiteCut (A n F L m C d : ℕ) (S : ℤ) (b : Path) : Prop :=
  A ≤ n ∧ n ≤ F ∧ F ≤ L ∧ 2*m+2+A+d ≤ L ∧
    ∃ (v : Fin L → Box C) (a : Box C) (p : Box (3*C*2^(m+1))) (t : Fin (2^(m+1))),
      runTest A n F L m C d S b v ((readInt p:ℚ) / t.val) (readInt a)

instance (b : Path) : Decidable (finiteCut A n F L m C d S b) := by
  unfold finiteCut
  infer_instance

private theorem num_small (u : Test A n F L m C S) :
    |u.q.num| ≤ ((3*C*2^(m+1) : ℕ):ℤ) := by
  have hz : u.z 0 = 0 := by simp [Test.z,prefixValue]
  have h := u.residual_bound (Nat.zero_le L)
  rw [hz, zero_sub,abs_neg,pow_zero,div_one,Rat.cast_def,abs_div,
    abs_of_pos (by exact_mod_cast u.q.den_pos : 0 < (u.q.den:ℝ))] at h
  have hb := (div_le_iff₀ (show 0 < (u.q.den:ℝ) by exact_mod_cast u.q.den_pos)).mp h
  have hl : (u.q.den:ℝ) ≤ 2^(m+1) := by exact_mod_cast u.den.le
  exact_mod_cast hb.trans (mul_le_mul_of_nonneg_left hl (by positivity))

private theorem valid_cut (b : Path) (h : finiteCut A n F L m C d S b) :
    b ∈ obstruction A n F L m C d S := by
  obtain ⟨ha,hn,hf,hl,v,a,p,t,hq,he,h₁,h₂,h₃,hor⟩ := h
  let q : ℚ := (readInt p:ℚ) / t.val
  have err : |prefixValue (digits v) L - q| ≤ (C:ℝ) / 2^L := by
    rw [← dyadic_cast]
    change |dyadic (digits v) L - q| ≤ (C:ℚ) / 2^L at he
    simpa [Rat.cast_abs] using (Rat.cast_le (K := ℝ)).mpr he
  refine ⟨ha,hn,hf,hl,⟨b,digits v,q,readInt a,hq,readInt_bound a,?_,err,?_,?_,?_⟩,rfl,hor⟩
  · intro i
    unfold digits
    split
    · rename_i hi
      exact_mod_cast readInt_bound (v ⟨i,hi⟩)
    · simp
  · intro i hi hi'
    have hiL : i < L := by omega
    simpa [digits,hiL] using h₁ ⟨i,hiL⟩ hi hi'
  · intro i hi hi'
    have hiL : i < L := by omega
    simpa [digits,hiL] using h₂ ⟨i,hiL⟩ hi hi'
  · intro i hi hi'
    simpa [digits,hi'] using h₃ ⟨i,hi'⟩ hi

private theorem covers_cut {b b' : Path} (h : b ∈ obstruction A n F L m C d S)
    (hb : ∀ i < L, b i = b' i) : finiteCut A n F L m C d S b' := by
  obtain ⟨ha,hn,hf,hl,u,rfl,hor⟩ := h
  have hd (i : Fin L) : ∃ x : Box C, readInt x = u.d i.val :=
    readInt_surj (by exact_mod_cast u.bound i.val)
  choose v hv using hd
  obtain ⟨a,ha'⟩ := readInt_surj u.middle
  obtain ⟨p,hp⟩ := readInt_surj (num_small u)
  have hq : (readInt p:ℚ) / u.q.den = u.q := by
    rw [hp]
    exact Rat.num_div_den _
  refine ⟨ha,hn,hf,hl,v,a,p,⟨u.q.den,u.den⟩,?_⟩
  simp only [hq,ha',runTest,hv]
  refine ⟨u.den,?_,?_,?_,?_,hor⟩
  · have he := u.err
    have hprefix : prefixValue (digits v) L = prefixValue u.d L := by
      refine prefix_congr fun i hi => ?_
      simpa [digits,hi] using hv ⟨i,hi⟩
    rw [← hprefix,← dyadic_cast] at he
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [Rat.cast_abs] using he
  · intro i hi hi'
    simpa [bit,hb i.val i.isLt] using u.first _ hi hi'
  · intro i hi hi'
    simpa [bit,hb i.val i.isLt] using u.second _ hi hi'
  · intro i hi
    simpa [bit,hb i.val i.isLt] using u.third _ hi i.isLt

def finiteAny (C R d : ℕ) (S : ℤ) (w : Fin (R*d) → Bool) : Prop :=
  ∃ a : Cuts (R*d),
    finiteCut a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 C d S (fill w)

instance (C R d : ℕ) (S : ℤ) (w : Fin (R*d) → Bool) : Decidable (finiteAny C R d S w) := by
  unfold finiteAny
  infer_instance

def cutScreen (C R d : ℕ) (S : ℤ) : Screen := ⟨R*d, univ.filter (finiteAny C R d S)⟩

theorem cut_iff (C R d : ℕ) (S : ℤ) (b : Path) :
    (cutScreen C R d S).hit b ↔ b ∈ possible C R d S := by
  change takeBits (R*d) b ∈ univ.filter (finiteAny C R d S) ↔ _
  rw [mem_filter, and_iff_right (mem_univ _),possible,Set.mem_iUnion]
  unfold finiteAny
  have hs (L : Fin (R*d)) (i : ℕ) (hi : i < L.val) :
      fill (takeBits (R*d) b) i = b i := by
    simp [fill,hi.trans L.isLt,takeBits]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,valid_cut b (covers_cut (valid_cut _ ha) (hs a.2.2.2.1))⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,covers_cut ha (fun i hi => (hs _ i hi).symm)⟩

theorem cut_cost (C R d : ℕ) (hS : S ≠ 0) :
    (cutScreen C R d S).mass * (2:ℚ)^d ≤ ((Test.cost C * R^5 : ℕ):ℚ) * (d:ℚ)^5 := by
  apply Screen.mass_poly
  apply Screen.bound
  simp only [cut_iff, Set.ofPred_mem_eq, possible]
  have hprob (A n F L m : ℕ) :
      fairBits (obstruction A n F L m C d S) ≤ (Test.cost C : ℝ≥0∞) * (2⁻¹:ℝ≥0∞)^d := by
    apply (prefix_measure_le fairBits L _ (fairBits_prefix _)).trans
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv (Test.cost C : ℝ≥0∞),
      ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)),
      mul_right_comm, ENNReal.mul_inv_le_iff (by positivity) (by finiteness)]
    exact_mod_cast obstruction_count A n F L m C d hS
  apply (measure_iUnion_fintype_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun _ _ => hprob _ _ _ _ _)).trans
  rw [card_univ,nsmul_eq_mul]
  simp only [Cuts,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  exact le_of_eq (by ring)

/-- Exclude an empty window throughout [d,2d). -/
def allBlank (d : ℕ) (w : Fin (2*d) → Bool) : Prop := ∀ i : Fin (2*d), d ≤ i.val → w i = false

instance (d : ℕ) (w : Fin (2*d) → Bool) : Decidable (allBlank d w) := by
  unfold allBlank
  infer_instance

def blank (d : ℕ) : Screen := ⟨2*d,univ.filter (allBlank d)⟩

theorem blank_cost (d : ℕ) (hd : 1 ≤ d) :
    (blank d).mass * (2:ℚ)^d ≤ (1:ℚ) * (d:ℚ)^5 := by
  have hh : (blank d).bad.card ≤ 2^d := by
    have h := card_le_card_of_injOn (s := univ.filter (allBlank d))
      (t := (univ : Finset (Fin d → Bool))) (fun w => takeBits d (fill w))
      (fun _ _ => mem_univ _) (by
        intro x hx y hy e
        change (Fin (2*d) → Bool) at x y
        have hx' := (mem_filter.mp hx).2
        have hy' := (mem_filter.mp hy).2
        funext i
        by_cases hi : d ≤ i.val
        · exact (hx' i hi).trans (hy' i hi).symm
        have he := congrFun e ⟨i.val,by omega⟩
        simpa [takeBits,fill,i.isLt] using he)
    simpa [Fintype.card_fun,blank] using h
  rw [← Nat.cast_one (R := ℚ)]
  apply Screen.mass_poly
  change (blank d).bad.card * 2^d ≤ 1*d^5 * 2^(2*d)
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [← pow_add, ← two_mul,one_mul]
  exact Nat.le_mul_of_pos_left _ (by positivity)

open Windows in
theorem hits_increment {b : Path} (hb : ∀ᶠ d in atTop, ¬(blank d).hit b)
    {τ : ℝ} {N : ℕ} (hτ : 2 ≤ τ) (hN : τ+2 < N) :
    ∀ᶠ t in atTop, 0 < increment τ N b t := by
  have hn : 1 < N := by exact_mod_cast (show (1:ℝ) < N by linarith)
  filter_upwards [(increasing hn).tendsto_atTop.eventually hb] with t ht
  change takeBits (2*start N t) b ∉ univ.filter (allBlank (start N t)) at ht
  rw [mem_filter,and_iff_right (mem_univ _)] at ht
  unfold allBlank takeBits at ht
  push Not at ht
  obtain ⟨i,hi,hb'⟩ := ht
  have h₂ : 2 * start N t ≤ stop τ N t := by
    apply Nat.le_floor
    push_cast
    gcongr
  apply sum_pos'
  · intro j _
    split <;> positivity
  · exact ⟨i.val,mem_Ico.mpr ⟨hi,i.isLt.trans_le h₂⟩,by simp [hb']⟩

end CantorSpectrum.Random.Greedy
