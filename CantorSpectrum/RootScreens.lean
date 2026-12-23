module

public import CantorSpectrum.CutScreens
public import Mathlib.Data.Rat.Encodable

/-! Recognizing isolated approximate polynomial roots by finite comparisons.
A word is marked only if it is the unique candidate with its recorded
outer bits and correction prefixes. -/
@[expose] public section

open Filter Finset MvPolynomial
namespace CantorSpectrum.Random.Greedy

variable {r J L k l : ℕ}

/-- Each rational term is a coefficient and a list of variable indices,
with repeated indices representing powers. -/
abbrev Code := List (ℚ × List ℕ)

def valQ (x : Fin r → ℚ) (term : ℚ × List ℕ) : ℚ :=
  term.1 * (term.2.map (fun i => if h : i < r then x ⟨i,h⟩ else 0)).prod

def evalQ (c : Code) (x : Fin r → ℚ) : ℚ := (c.map (valQ x)).sum

theorem code_exists (P : MvPolynomial (Fin r) ℚ) :
    ∃ c : Code, ∀ x : Fin r → ℚ, (evalQ c x : ℝ) = aeval (fun i => (x i:ℝ)) P := by
  induction P using MvPolynomial.induction_on with
  | C d =>
    exact ⟨[(d,[])], fun x => by simp [evalQ,valQ]⟩
  | add P Q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a++b, fun x => by
      rw [map_add,← ha,← hb,evalQ,List.map_append,List.sum_append,Rat.cast_add]; rfl⟩
  | mul_X P i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a.map (fun t => (t.1,t.2 ++ [i.val])),fun x => ?_⟩
    have he (t : ℚ × List ℕ) :
        valQ x (t.1,t.2 ++ [i.val]) = valQ x t * x i := by
      simp [valQ,i.isLt,mul_assoc]
    rw [map_mul,aeval_X,← ha,← Rat.cast_mul]
    unfold evalQ
    rw [List.map_map,← List.sum_map_mul_right]
    simp only [Function.comp_def,he]

abbrev Block (n : ℕ) := Fin n → Bool
abbrev Corrections (r J : ℕ) := Fin r → Block J

def value (w : Block L) : ℚ := dyadic (bit (fill w)) L

def shift (a : Corrections r J) (w : Block L) (i : Fin r) : ℚ :=
  value w + dyadic (fun j => -2 * bit (fill (a i)) j) J

def outer (l k : ℕ) (w : Block L) : Block l × Block (L-k) :=
  (takeBits l (fill w), fun i => fill w (k+i.val))

def near (c : Code) (M : ℕ) (a : Corrections r J) (w : Block L) : Prop :=
  |evalQ c (shift a w)| ≤ (M:ℚ) / 2^L

instance (c : Code) (M : ℕ) (a : Corrections r J) (w : Block L) :
    Decidable (near c M a w) := by
  unfold near
  infer_instance

def isolated (c : Code) (M l k : ℕ) (a : Corrections r J) (w : Block L) : Prop :=
  near c M a w ∧ ∀ v : Block L, outer l k v = outer l k w → near c M a v → v = w

instance (c : Code) (M l k : ℕ) (a : Corrections r J) (w : Block L) :
    Decidable (isolated c M l k a w) := by
  unfold isolated
  infer_instance

def marked (c : Code) (r J M l k : ℕ) (w : Block L) : Prop :=
  ∃ a : Corrections r J, isolated c M l k a w

instance (c : Code) (r J M l k : ℕ) (w : Block L) :
    Decidable (marked c r J M l k w) := by
  unfold marked
  infer_instance

private theorem marked_count (c : Code) (r J M l k L : ℕ) :
    (univ.filter (marked (L := L) c r J M l k)).card ≤ 2^(J*r + l + (L-k)) := by
  let s := univ.filter (marked (L := L) c r J M l k)
  have h (w : s) : ∃ a : Corrections r J, isolated c M l k a w.val :=
    (mem_filter.mp w.property).2
  choose a ha using h
  let f (w : s) := (a w, outer l k w.val)
  have hinj : Function.Injective f := by
    intro v w he
    obtain ⟨ea,eo⟩ := Prod.mk.inj he
    have hv := (ha v).1
    rw [ea] at hv
    exact Subtype.ext ((ha w).2 _ eo hv)
  change s.card ≤ _
  rw [← Fintype.card_coe]
  apply (Fintype.card_le_of_injective f hinj).trans
  simp only [Corrections,Block,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool]
  rw [← pow_mul, pow_add, pow_add, mul_assoc]

def depth (r D J : ℕ) := J * ((r+1)*D + 1)

theorem depth_eq (r D J : ℕ) : depth r D J = (J*r+J)*D + J := by
  unfold depth
  ring

def rootScreen (c : Code) (r D M l J : ℕ) : Screen :=
  ⟨depth r D J, univ.filter (marked c r J M l (J*r+J))⟩

theorem root_cost (c : Code) (r D M l J : ℕ) (hD : 1 ≤ D) (hJ : 1 ≤ J) :
    (rootScreen c r D M l J).mass * (2:ℚ)^J ≤ ((2^l:ℕ):ℚ) * (J:ℚ)^5 := by
  apply Screen.mass_poly
  have hk : J*r+J ≤ depth r D J := by
    rw [depth_eq]
    exact (Nat.le_mul_of_pos_right _ hD).trans (Nat.le_add_right _ _)
  have h := marked_count c r J M l (J*r+J) (depth r D J)
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← pow_add,show J*r+l+(depth r D J-(J*r+J))+J = l+depth r D J by omega,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))

theorem value_cast (w : Block L) : (value w : ℝ) = prefixValue (bit (fill w)) L :=
  dyadic_cast _ _

theorem value_eq (b : Path) (L : ℕ) :
    (value (takeBits L b) : ℝ) = prefixValue (bit b) L := by
  rw [value_cast]
  exact prefix_congr fun i hi => by simp [bit,fill,takeBits,hi]

private theorem value_binary (w : Block L) :
    (value w : ℝ) = binary (bit (fill w)) := by
  rw [value_cast]
  symm
  exact tsum_eq_sum (s := range L) (fun i hi => by
    simp [bit,fill,show ¬i < L from fun h => hi (mem_range.mpr h)])

theorem outer_close {v w : Block L} (h : outer l k v = outer l k w) :
    |(value v:ℝ) - value w| ≤ 2 / 2^l := by
  have hpre : prefixValue (bit (fill v)) l = prefixValue (bit (fill w)) l := by
    rw [← value_eq, ← value_eq, show takeBits l (fill v) = takeBits l (fill w) from
      congrArg Prod.fst h]
  rw [value_binary,value_binary]
  have hv := binary_error (bit_bound (fill v)) l
  have hw := binary_error (bit_bound (fill w)) l
  rw [abs_sub_comm] at hw
  change |prefixValue (bit (fill w)) l - binary (bit (fill w))| ≤ _ at hw
  rw [← hpre] at hw
  exact (abs_sub_le _ _ _).trans ((add_le_add hv hw).trans_eq (by ring))

/-- Holding the suffix fixed leaves a dyadic grid at precision k. -/
theorem outer_separate {v w : Block L} (hk : k ≤ L) (h : outer l k v = outer l k w)
    (hd : |(value v:ℝ) - value w| < 1 / 2^k) : v = w := by
  have hs (i : ℕ) (hi : k ≤ i) (hi' : i < L) : fill v i = fill w i := by
    have he := congrFun (congrArg Prod.snd h) ⟨i-k,by omega⟩
    simpa [outer,Nat.add_sub_of_le hi] using he
  have he : (value v:ℝ) - value w =
      prefixValue (bit (fill v)) k - prefixValue (bit (fill w)) k := by
    rw [value_cast,value_cast]
    unfold prefixValue
    rw [← sum_range_add_sum_Ico _ hk,← sum_range_add_sum_Ico
      (fun i => (bit (fill w) i : ℝ) / 2^(i+1)) hk]
    have ht : (∑ i ∈ Ico k L, (bit (fill v) i:ℝ) / 2^(i+1)) =
        ∑ i ∈ Ico k L, (bit (fill w) i:ℝ) / 2^(i+1) := by
      exact sum_congr rfl fun i hi => by
        simp [bit,hs i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]
    rw [ht,add_sub_add_right_eq_sub]
  obtain ⟨p,hp⟩ := prefix_grid (bit (fill v)) k
  obtain ⟨q,hq⟩ := prefix_grid (bit (fill w)) k
  rw [he,lt_div_iff₀ (by positivity),← abs_of_pos (by positivity : (0:ℝ) < 2^k),
    ← abs_mul,sub_mul,hp,hq,← Int.cast_sub] at hd
  have hz : p-q = 0 := by
    by_contra hn
    exact hd.not_ge (by exact_mod_cast Int.one_le_abs hn)
  have heq := takeBits_of_eq (mul_right_cancel₀ (by positivity : (2:ℝ)^k ≠ 0)
    (hp.trans ((congrArg Int.cast (sub_eq_zero.mp hz)).trans hq.symm)))
  funext i
  have ha : fill v i.val = fill w i.val := by
    rcases lt_or_ge i.val k with hi | hi
    · exact congrFun heq ⟨i.val,hi⟩
    · exact hs _ hi i.isLt
  simpa [fill,i.isLt] using ha

end CantorSpectrum.Random.Greedy
