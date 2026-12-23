module

public import FloorAdelic.Realization

/-! A different reversed Cantor word in each square block. The estimates for
the two halves adapt the single-target argument in FloorAdelic.Realization. -/

@[expose] public section
noncomputable section
namespace CantorSpectrum.Joint
open FloorAdelic ReciprocalFloorSeries Filter Function
open scoped Topology ENNReal Classical

variable {t : ℝ} {a : ℕ → ℚ} {k : ℕ}

def rate (t : ℝ) : ℝ≥0∞ := 2 / ENNReal.ofReal t

theorem rate_zero : rate 0 = ⊤ := by simp [rate, div_eq_mul_inv, ENNReal.mul_top]

theorem rate_one : rate 1 = 2 := by simp [rate]

theorem rate_pos (ht : 0 < t) : rate t = ENNReal.ofReal (2/t) := by
  rw [ENNReal.ofReal_div_of_pos ht]
  norm_num [rate]

theorem rate_anti : Antitone rate :=
  fun _ _ h => ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal h) _

def Front (a : ℕ → ℚ) := ∀ k i : ℕ, i ≤ k → a (k^2+i) ≠ 0

def Back (a : ℕ → ℚ) (k : ℕ) (t : ℝ) :=
  ∀ j < k, a (cut k+j) = 0 → omitAt t (cut k+j)

theorem Front.square (h : Front a) (k : ℕ) : a (k^2) ≠ 0 := h k 0 (Nat.zero_le k)

theorem Front.infinite (h : Front a) : ∃ᶠ n in atTop, a n ≠ 0 :=
  frequently_atTop.mpr fun N => ⟨N^2,by nlinarith,h.square N⟩

private theorem past_front (h : Front a) (i : ℕ) (hi : i ≤ k+1) :
    past a (k^2) ≤ past a (k^2+i) ∧ 1 - (3^i:ℝ)⁻¹ ≤ past a (k^2+i) := by
  induction i with
  | zero => simpa using (cantorSet_subset_unitInterval (past_mem a (k^2))).1
  | succ i ih =>
    have hn : a (k^2+i) ≠ 0 :=
      h k i (by omega)
    rw [← Nat.add_assoc,past_succ,ite_eq_right hn,pow_succ (3:ℝ) i,mul_inv]
    obtain ⟨hl,hr⟩ := ih (by omega)
    have h1 := (cantorSet_subset_unitInterval (past_mem a (k^2+i))).2
    constructor <;> linarith

private theorem digit_equation {x : ℝ} (hx : x ∈ cantorSet) :
    ((if x ≤ 1/3 then (0:ℝ) else 2) + shift3 x)/3 = x := by
  rw [cantorSet_eq_union_halves] at hx
  rcases hx with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
  · rw [ite_eq_left (by linarith [(cantorSet_subset_unitInterval hz).2]),shift3_zero hz]
    ring
  · rw [ite_eq_right (by linarith [(cantorSet_subset_unitInterval hz).1]),shift3_two hz]

private theorem past_back (ht : t ∈ cantorSet) (h : Front a)
    (hback : Back a k t)
    (i : ℕ) (hi : i ≤ k) :
    shift3^[k-i] t - (3^k:ℝ)⁻¹ ≤ past a (cut k+i) ∧
    ((∀ j < i, omitAt t (cut k+j) → a (cut k+j) = 0) →
      past a (cut k+i) ≤ shift3^[k-i] t + (3^i:ℝ)⁻¹) := by
  induction i with
  | zero =>
    rw [Nat.sub_zero,Nat.add_zero,pow_zero,inv_one]
    have h1 := (cantorSet_subset_unitInterval (shift3_mem ht k))
    constructor
    · have hb := (past_front (k := k) h (k+1) le_rfl).2
      have hinv := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 3^k)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.le_succ k))
      rw [one_div,one_div] at hinv
      change (3 ^ (k+1):ℝ)⁻¹ ≤ (3 ^ k:ℝ)⁻¹ at hinv
      unfold cut
      linarith [h1.2]
    · intro _
      linarith [h1.1,(cantorSet_subset_unitInterval (past_mem a (cut k))).2]
  | succ i ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    let x := shift3^[k-(i+1)] t
    have hd := digit_equation (show x ∈ cantorSet from shift3_mem ht _)
    have he : shift3^[k-i] t = shift3 x := by
      rw [show k-i = k-(i+1)+1 by omega,iterate_succ_apply']
    rw [he] at hl hu
    rw [← Nat.add_assoc,past_succ,pow_succ (3:ℝ) i,mul_inv]
    have ho : omitAt t (cut k+i) ↔ x ≤ 1/3 := omit_back t hi
    constructor
    · have hb : (if x ≤ 1/3 then (0:ℝ) else 2) ≤ (if a (cut k+i) = 0 then 0 else 2) := by
        split_ifs with hx hz hz
        · exact le_rfl
        · norm_num
        · exact (hx (ho.mp (hback i hi hz))).elim
        · exact le_rfl
      change x - _ ≤ _
      linarith only [hb,hd,hl,show (0:ℝ) ≤ (3^k:ℝ)⁻¹ by positivity]
    · intro hh
      have hb : a (cut k+i) = 0 ↔ x ≤ 1/3 := ⟨fun hz ↦ ho.mp (hback i hi hz),
        fun hx ↦ hh i (by omega) (ho.mpr hx)⟩
      simp only [hb]
      change _ ≤ x + _
      linarith only [hu (fun j hj ↦ hh j (by omega)),hd]



/-- A common lower bound on all shifts and a recurring sharp block
determine the whole exponent, even at parameter zero. -/
theorem varying_blocks (h : Front a) (ht : t ∈ cantorSet)
    (hlate : ∀ᶠ k in atTop, ∃ v ∈ cantorSet, (∀ j : ℕ, t ≤ shift3^[j] v) ∧ Back a k v)
    (he : ∃ᶠ k in atTop, ∀ j < k, a (cut k+j) = 0 ↔ omitAt t (cut k+j)) :
    growth a = rate t := by
  obtain ht0|ht0 := (cantorSet_subset_unitInterval ht).1.eq_or_lt
  · subst t
    rw [rate_zero]
    by_contra hfin
    obtain ⟨m,hm⟩ := (growth_finite_iff h.infinite).mp hfin
    obtain ⟨N,hN⟩ := eventually_atTop.mp hm
    obtain ⟨k,hk,hb⟩ := frequently_atTop.mp he (N+m)
    obtain ⟨i,hi,hj,hn⟩ := hN (cut k) (by unfold cut;omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    have hd : j < k := by omega
    apply hn
    rw [hb j hd, omit_back 0 hd, iterate_fixed (show shift3 0 = 0 by norm_num [shift3])]
    norm_num
  have hzero : Tendsto (fun i : ℕ ↦ (3^i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  choose b hb hb' using frequently_atTop.mp he
  have hbtop : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  have hf : Tendsto (fun i ↦ (b i+1)^2) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ by nlinarith : ∀ i, b i ≤ (b i+1)^2) hbtop
  rw [rate_pos ht0]
  apply growth_of_past ht0 _ _ hf (fun i ↦ h.square _)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (hzero.comp hbtop)
    obtain ⟨hl,hr⟩ := past_back (k := b i) ht h (fun j hj ↦ (hb' i j hj).mp) _ le_rfl
    specialize hr (fun j hj ↦ (hb' i j hj).mpr)
    rw [Nat.sub_self,iterate_zero_apply,cut_add] at hl hr
    simp only [comp_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  · intro c hc
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hzero.eventually (gt_mem_nhds (sub_pos.mpr hc)))
    obtain ⟨K,hK⟩ := eventually_atTop.mp hlate
    filter_upwards [eventually_ge_atTop ((N+K+1)^2)] with n hn
    let k := n.sqrt
    have hk : N+K+1 ≤ k := Nat.le_sqrt'.mpr hn
    have h1 : k^2 ≤ n := Nat.sqrt_le' n
    have h2 : n < cut k + k := (cut_add k).symm ▸ Nat.lt_succ_sqrt' n
    by_cases hc' : cut k ≤ n
    · obtain ⟨i,heq⟩ := Nat.exists_eq_add_of_le hc'
      rw [heq]
      have hb0 : (3^k:ℝ)⁻¹ < t-c := hN k (by omega)
      obtain ⟨v,hv,hm,hbck⟩ := hK k (by omega)
      have hh := (past_back (k := k) hv h hbck i (by omega)).1
      exact le_trans (by linarith [hm (k-i)]) hh
    · obtain ⟨i,heq⟩ := Nat.exists_eq_add_of_le h1
      have hi : i ≤ k+1 := by unfold cut at hc'; omega
      rw [heq]
      apply le_trans _ (past_front h i hi).1
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      have hb0 : (3^j:ℝ)⁻¹ < t-c := hN j (by omega)
      obtain ⟨v,hv,hm,hbck⟩ := hK j (by omega)
      have hh := (past_back (k := j) hv h hbck j le_rfl).1
      rw [Nat.sub_self,iterate_zero_apply,cut_add,← hj] at hh
      linarith [hm 0,show shift3^[0] v = v from rfl]

end CantorSpectrum.Joint
