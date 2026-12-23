module

public import CantorSpectrum.NearGrid

/-! Uniform prefix counts using only the most recent block. -/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal

namespace CantorSpectrum.Random.Test

variable {A n F L m C d : ℕ} {S : ℤ}

def words (P : Test A n F L m C S → Prop) : Set (Fin L → Bool) :=
  {v | ∃ u, P u ∧ takeBits L u.b = v}

private theorem encode {P : Test A n F L m C S → Prop} {β : Type} [Fintype β]
    (f : {u // P u} → β)
    (h : ∀ u v, f u = f v → takeBits L u.val.b = takeBits L v.val.b) :
    (words P).ncard ≤ Fintype.card β := by
  classical
  have h' (v : words P) : ∃ u : {u // P u}, takeBits L u.val.b = v.val := by
    obtain ⟨u,hu,he⟩ := v.property
    exact ⟨⟨u,hu⟩,he⟩
  choose u hu using h'
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  apply Fintype.card_le_of_injective (f ∘ u)
  intro v w he
  exact Subtype.ext ((hu v).symm.trans ((h _ _ he).trans (hu w)))

private theorem box_int {R : ℕ} {x y : ℝ}
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hx' : ∃ p : ℤ, x = p) (hy' : ∃ q : ℤ, y = q)
    (h : box R x = box R y) : x = y := by
  have he := box_close hx hy h
  obtain ⟨p,rfl⟩ := hx'
  obtain ⟨q,rfl⟩ := hy'
  rw [← Int.cast_sub] at he
  by_contra hn
  have hne : p-q ≠ 0 := sub_ne_zero.mpr fun e => hn (by rw [e])
  exact he.not_ge (by exact_mod_cast Int.one_le_abs hne)

def mainCost (C : ℕ) := (2*C+1)*(2*(3*C)+1)^5
def shortCost (C : ℕ) := (2*(2*C)+1)*(2*(3*C)+1)^2
def exactCost (C : ℕ) := (2*(2*C)+1)*(2*(3*C)+1)
def missCost (C : ℕ) := 2*(4*C+1)*(2*(3*C)+1)*(3*C)
def cost (C : ℕ) := mainCost C + shortCost C + exactCost C + missCost C

private theorem round_cost (a k : ℕ) : 2*(a*2^k)+1 ≤ (2*a+1)*2^k := by
  have h : 1 ≤ 2^k := by exact Nat.one_le_pow _ _ (by decide)
  linarith

private theorem full_count (hA : A ≤ n) (hn : n ≤ F) (hf : F ≤ L) (hS : S ≠ 0)
    (hL : 2*m+2+A+d ≤ L) :
    (words (fun u : Test A n F L m C S => u.a ≠ 0)).ncard * 2^d ≤ mainCost C * 2^L := by
  let f (u : {u : Test A n F L m C S // u.a ≠ 0}) :=
    (takeBits A u.val.b,box C u.val.a,u.val.ratCode 0,u.val.res A,u.val.res n,u.val.res F,u.val.res L)
  have hc := encode f (by
    rintro ⟨u,hu⟩ ⟨v,_⟩ he
    simp only [f,Prod.mk.injEq] at he
    obtain ⟨hb,ha,hq,he₁,he₂,he₃,he₄⟩ := he
    have ha' : u.a = v.a := by
      have := box_int (by exact_mod_cast u.middle : |(u.a:ℝ)| ≤ C)
        (by exact_mod_cast v.middle : |(v.a:ℝ)| ≤ C) ⟨u.a,rfl⟩ ⟨v.a,rfl⟩ ha
      exact_mod_cast this
    have hq' := u.ratCode_eq v (Nat.zero_le L) (by simp [z,prefixValue]) hq
    have h₁ := u.residual_eq v (by omega : A ≤ L) hq' he₁
    have h₂ := u.residual_eq v (by omega : n ≤ L) hq' he₂
    have h₃ := u.residual_eq v hf hq' he₃
    have h₄ := u.residual_eq v le_rfl hq' he₄
    have hb' := recover_run hS hA u.first v.first hb h₁ h₂
    have hb'' := recover_run hu hn u.second (by rw [ha']; exact v.second) hb' h₂ h₃
    exact recover_run hS hf u.third v.third hb'' h₃ h₄)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.sub_zero] at hc
  apply (Nat.mul_le_mul_right _ hc).trans
  calc
    _ ≤ 2^A * ((2*C+1) * (((2*(3*C)+1)*2^(2*m+2)) *
        ((2*(3*C)+1)*((2*(3*C)+1)*((2*(3*C)+1)*(2*(3*C)+1)))))) * 2^d := by
      gcongr
      exact round_cost _ _
    _ = mainCost C * 2^(2*m+2+A+d) := by unfold mainCost; simp only [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hL)

private theorem scaled_bound (u : Test A n F L m C S) (i j : ℕ) :
    |u.z i * 2^j| ≤ ((2*C*2^j:ℕ):ℝ) := by
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^j)]
  push_cast
  rw [mul_comm (2:ℝ) C]
  exact mul_le_mul_of_nonneg_right (u.z_bound i) (by positivity)

private theorem short_count (hA : A ≤ n) (hn : n ≤ F) (hf : F ≤ L) (hS : S ≠ 0)
    (hL : 2*m+2+A+d ≤ L) (hF : F+A+d ≤ L) :
    (words (fun u : Test A n F L m C S => u.a = 0)).ncard * 2^d ≤ shortCost C * 2^L := by
  let f (u : {u : Test A n F L m C S // u.a = 0}) :=
    (takeBits F u.val.b,box (2*C*2^A) (u.val.z A * 2^A),u.val.ratCode F,u.val.res L)
  have hc := encode f (by
    rintro ⟨u,hu⟩ ⟨v,hv⟩ he
    simp only [f,Prod.mk.injEq] at he
    obtain ⟨hb,hz,hq,hr⟩ := he
    have he₀ := box_int (scaled_bound u A A) (scaled_bound v A A)
      ⟨_,u.num_eq A⟩ ⟨_,v.num_eq A⟩ hz
    have he₁ : u.z A = v.z A := mul_right_cancel₀ (by positivity : (2:ℝ)^A ≠ 0) he₀
    have he₂ : u.z F = v.z F := by
      rw [← u.zero_run hn hu,← v.zero_run hn hv]
      unfold z prefixValue
      rw [← sum_range_add_sum_Ico _ hA, ← sum_range_add_sum_Ico (fun j => (v.d j:ℝ) / 2^(j+1)) hA]
      apply congrArg₂ (· + ·) he₁
      apply sum_congr rfl
      intro j hj
      have hh : u.b j = v.b j := congrFun hb ⟨j, (mem_Ico.mp hj).2.trans_le hn⟩
      rw [u.first j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2,
        v.first j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2]
      simp [bit,hh]
    have hq' := u.ratCode_eq v hf he₂ hq
    exact recover_run hS hf u.third v.third hb he₂ (u.residual_eq v le_rfl hq' hr))
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hc
  apply (Nat.mul_le_mul_right _ hc).trans
  calc
    _ ≤ 2^F * (((2*(2*C)+1)*2^A) * (((2*(3*C)+1)*2^(2*m+2-F)) * (2*(3*C)+1))) * 2^d := by
      gcongr <;> exact round_cost _ _
    _ = shortCost C * 2^(F+A+(2*m+2-F)+d) := by unfold shortCost; simp only [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))


def suffix (u : Test A n F L m C S) (i : Fin (L-n)) : Bool := u.b (n+i.val)

private theorem suffix_recover (u v : Test A n F L m C S)
    (hA : A ≤ n) (hn : n ≤ L) (hS : S ≠ 0)
    (hb : takeBits A u.b = takeBits A v.b) (ht : u.suffix = v.suffix)
    (hr : u.res A = v.res A) (hz : u.z n = v.z n) (hq : u.q = v.q) :
    takeBits L u.b = takeBits L v.b := by
  have he := u.residual_eq v (hA.trans hn) hq hr
  have hpre := recover_run hS hA u.first v.first hb he hz
  funext i
  by_cases hi : i.val < n
  · exact congrFun hpre ⟨i.val,hi⟩
  · have h := congrFun ht ⟨i.val-n,by omega⟩
    simpa [suffix,takeBits,Nat.add_sub_of_le (le_of_not_gt hi)] using h

private theorem exact_count (hA : A ≤ n) (hn : n ≤ L) (hS : S ≠ 0)
    (hL : m+1+A+d ≤ n) :
    (words (fun u : Test A n F L m C S => u.delta = 0)).ncard * 2^d ≤ exactCost C * 2^L := by
  let f (u : {u : Test A n F L m C S // u.delta = 0}) :=
    (takeBits A u.val.b,u.val.suffix,u.val.res A,
      box (2*C*2^(m+1)) (u.val.z n * 2^(m+1)))
  have hc := encode f (by
    rintro ⟨u,hu⟩ ⟨v,hv⟩ he
    simp only [f,Prod.mk.injEq] at he
    obtain ⟨hb,ht,hr,hz⟩ := he
    obtain ⟨h₁,h₁'⟩ := u.dyadic_exact hu
    obtain ⟨h₂,h₂'⟩ := v.dyadic_exact hv
    have hz' := box_int (scaled_bound u n (m+1)) (scaled_bound v n (m+1))
      (by rw [h₁]; exact h₁') (by rw [h₂]; exact h₂') hz
    have hz'' : u.z n = v.z n := mul_right_cancel₀ (by positivity : (2:ℝ)^(m+1) ≠ 0) hz'
    exact suffix_recover u v hA hn hS hb ht hr hz''
      (Rat.cast_injective (α := ℝ) (h₁.symm.trans (hz''.trans h₂))))
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hc
  apply (Nat.mul_le_mul_right _ hc).trans
  calc
    _ ≤ 2^A * (2^(L-n) * ((2*(3*C)+1) * ((2*(2*C)+1)*2^(m+1)))) * 2^d := by
      gcongr; exact round_cost _ _
    _ = exactCost C * 2^(A+(L-n)+(m+1)+d) := by unfold exactCost; simp only [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem miss_count (hA : A ≤ n) (hn : n ≤ F) (hf : F ≤ L) (hS : S ≠ 0)
    (hF : 2*m+2+A+d ≤ F) :
    (words (fun u : Test A n F L m C S => u.a = 0 ∧ u.delta ≠ 0)).ncard * 2^d ≤ missCost C * 2^L := by
  let f (u : {u : Test A n F L m C S // u.a = 0 ∧ u.delta ≠ 0}) :=
    (takeBits A u.val.b,u.val.suffix,u.val.res A,u.val.miss hn hf u.property.1 u.property.2)
  have hc := encode f (by
    rintro ⟨u,hu⟩ ⟨v,hv⟩ he
    simp only [f,Prod.mk.injEq] at he
    obtain ⟨hb,ht,hr,hm⟩ := he
    obtain ⟨hz,hq⟩ := u.miss_recover v hn hf hm
    exact suffix_recover u v hA (hn.trans hf) hS hb ht hr hz hq)
  simp only [MissKey,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hc
  apply (Nat.mul_le_mul_right _ hc).trans
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℕ) < 2^F)
  have hg : gapSize C n m F * 2^F ≤ 3*C * 2^(n+(m+1)) := Nat.div_mul_le_self _ _
  calc
    _ = (2*(4*C+1)*(2*(3*C)+1)) * 2^(A+(L-n)+(m+1)+d) * (gapSize C n m F * 2^F) := by
      simp only [pow_add]; ring
    _ ≤ (2*(4*C+1)*(2*(3*C)+1)) * 2^(A+(L-n)+(m+1)+d) * (3*C * 2^(n+(m+1))) :=
      Nat.mul_le_mul_left _ hg
    _ = missCost C * 2^((A+(L-n)+(m+1)+d)+(n+(m+1))) := by
      unfold missCost; simp only [pow_add]; ring
    _ ≤ _ := by
      rw [mul_assoc (missCost C), ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Loss of A initial bits is harmless when the excess precision covers A+d.
The last two alternatives allow a zero block ending early or beginning late. -/
theorem count {E : Set Path} (hA : A ≤ n) (hn : n ≤ F) (hf : F ≤ L) (hS : S ≠ 0)
    (hL : 2*m+2+A+d ≤ L)
    (h : ∀ b ∈ E, ∃ u : Test A n F L m C S, u.b = b ∧
      (u.a ≠ 0 ∨ F+A+d ≤ L ∨ (m+1+A+d ≤ n ∧ 2*m+2+A+d ≤ F))) :
    (takeBits L '' E).ncard * 2^d ≤ cost C * 2^L := by
  let full := words (fun u : Test A n F L m C S => u.a ≠ 0)
  have hc : full.ncard * 2^d ≤ mainCost C * 2^L := full_count hA hn hf hS hL
  unfold cost
  rw [add_mul,add_mul,add_mul]
  by_cases hF : F+A+d ≤ L
  · let short := words (fun u : Test A n F L m C S => u.a = 0)
    have hh : takeBits L '' E ⊆ full ∪ short := by
      rintro _ ⟨b,hb,rfl⟩
      obtain ⟨u,rfl,_⟩ := h b hb
      by_cases hu : u.a = 0
      · exact Or.inr ⟨u,hu,rfl⟩
      · exact Or.inl ⟨u,hu,rfl⟩
    have ht : short.ncard * 2^d ≤ shortCost C * 2^L := short_count hA hn hf hS hL hF
    have hle := Nat.mul_le_mul_right (2^d) ((Set.ncard_le_ncard hh).trans (Set.ncard_union_le _ _))
    rw [add_mul] at hle
    omega
  by_cases hlate : m+1+A+d ≤ n ∧ 2*m+2+A+d ≤ F
  · let ex := words (fun u : Test A n F L m C S => u.delta = 0)
    let near := words (fun u : Test A n F L m C S => u.a = 0 ∧ u.delta ≠ 0)
    have hh : takeBits L '' E ⊆ full ∪ (ex ∪ near) := by
      rintro _ ⟨b,hb,rfl⟩
      obtain ⟨u,rfl,_⟩ := h b hb
      by_cases hu : u.a = 0
      · by_cases he : u.delta = 0
        · exact Or.inr (Or.inl ⟨u,he,rfl⟩)
        · exact Or.inr (Or.inr ⟨u,⟨hu,he⟩,rfl⟩)
      · exact Or.inl ⟨u,hu,rfl⟩
    have ht : ex.ncard * 2^d ≤ exactCost C * 2^L := exact_count hA (hn.trans hf) hS hlate.1
    have hu : near.ncard * 2^d ≤ missCost C * 2^L := miss_count hA hn hf hS hlate.2
    have hle := Nat.mul_le_mul_right (2^d) ((Set.ncard_le_ncard hh).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le ex near) _)))
    rw [add_mul,add_mul] at hle
    omega
  have hh : takeBits L '' E ⊆ full := by
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨u,rfl,hu⟩ := h b hb
    exact ⟨u,hu.resolve_right (not_or.mpr ⟨hF,hlate⟩),rfl⟩
  have := Nat.mul_le_mul_right (2^d) (Set.ncard_le_ncard hh)
  omega

end CantorSpectrum.Random.Test
