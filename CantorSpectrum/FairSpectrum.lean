module

public import CantorSpectrum.PrefixCount

/-! Summability of the common-bit tests for every finite real exponent.
Cubic spacing makes every sufficiently late test a three-run test after
an initial segment whose length is negligible on the denominator scale. -/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal

namespace CantorSpectrum.Random

open Windows

variable {τ : ℝ} {N r : ℕ} {e : Listing} {c : Fin r → ℤ}

def amplitude (c : Fin r → ℤ) : ℕ := (∑ j, (c j).natAbs) + 2

theorem amplitude_eq (c : Fin r → ℤ) :
    (amplitude c : ℝ) = (∑ j, |(c j:ℝ)|) + 2 := by
  simp [amplitude]

open Classical in
def middleCoeff (e : Listing) (x : Fin r → Path) (c : Fin r → ℤ) (t : ℕ) : ℤ :=
  ∑ j, if Hits e x t j then -c j else c j

private theorem three_runs (hτ : 2 ≤ τ) (hN : τ+2 < N) (e : Listing)
    (x : Fin r → Path) (b : Path) (c : Fin r → ℤ) (q : ℚ)
    {m L t : ℕ} (hq : q.den < 2^(m+1))
    (he : |prefixValue (combined e b x c τ N) L - q| ≤ ((∑ i, |(c i:ℝ)|)+2) / 2^L)
    (hl : L ≤ start N (t+1+1)) :
    ∃ u : Test (stop τ N t) (start N (t+1)) (min (stop τ N (t+1)) L)
        L m (amplitude c) (∑ i, c i),
      u.b = b ∧ (u.a : ℚ) = signed (fun i => (c i : ℚ)) (Hits e x (t+1)) := by
  classical
  have outside (s i : ℕ) (hi : stop τ N s ≤ i) (hi' : i < start N (s+1)) :
      combined e b x c τ N i = (∑ j, c j) * bit b i := by
    have hg (j) : ¬NegAt τ N e i (x j) :=
      fun ⟨u,hu,_⟩ => between hτ hN hi hi' u hu
    cases hb : b i <;> simp [combined,digit,bit,hg,hb]
  refine ⟨⟨b,combined e b x c τ N,q,middleCoeff e x c (t+1),hq,?_,?_,?_,outside t,?_,?_⟩,rfl,?_⟩
  · unfold middleCoeff
    apply (abs_sum_le_sum_abs _ _).trans
    rw [amplitude,Nat.cast_add,Nat.cast_sum]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply sum_le_sum
    intro j _
    split <;> simp
  · intro i
    rw [amplitude_eq]
    exact (combined_bound e b x c τ N i).trans (le_add_of_nonneg_right (by norm_num))
  · rw [amplitude_eq]
    exact he
  · intro i hi hi'
    have hn (j) := neg_iff e hτ hN (t := t+1) (i := i) ⟨hi,lt_of_lt_of_le hi' (min_le_left _ _)⟩ (x j)
    cases hb : b i <;> simp [combined,digit,bit,hb,hn,middleCoeff,Hits,mul_ite]
    apply sum_congr rfl
    intro j _
    by_cases h : Matches (e (t+1)) (x j) <;> simp [h]
  · intro i hi hi'
    apply outside (t+1) i _ (hi'.trans_le hl)
    omega
  · simp [middleCoeff,signed,apply_ite]

private theorem last_window (hτ : 2 ≤ τ) (hN : τ+2 < N) {α : ℝ} (hα : 2 ≤ α)
    (k J : ℕ) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∃ t : ℕ, J ≤ t ∧ stop τ N t ≤ m/k ∧
      start N (t+1) < ⌈α*m⌉₊ ∧ ⌈α*m⌉₊ ≤ start N (t+1+1) := by
  have hn : 1 < N := by exact_mod_cast (show (1:ℝ) < N by linarith)
  let B := ⌈α⌉₊
  have hB : 0 < B := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (long_gaps hτ hN (k*B))
  filter_upwards [eventually_gt_atTop (start N (max J M+1))] with m hm
  let L := ⌈α*m⌉₊
  have hL : m ≤ L := by
    exact_mod_cast ((le_mul_of_one_le_left (Nat.cast_nonneg m) (by linarith : 1 ≤ α)).trans
      (Nat.le_ceil _))
  have hu : L ≤ m*B := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hex : ∃ i, L ≤ start N (i+1+1) :=
    ⟨L, (show L ≤ L+1+1 by omega).trans ((increasing hn).id_le _)⟩
  let t := Nat.find hex
  have ht : L ≤ start N (t+1+1) := Nat.find_spec hex
  have hj : max J M ≤ t := by
    by_contra! h
    have := (increasing hn).monotone (show t+1+1 ≤ max J M+1 by omega)
    omega
  have hs : start N (t+1) < L := by
    by_cases hz : t = 0
    · rw [hz]
      exact ((increasing hn).monotone (by omega : 0+1 ≤ max J M+1)).trans_lt (hm.trans_le hL)
    have he : ¬L ≤ start N (t-1+1+1) := Nat.find_min hex (show t-1 < t by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ t),not_le] at he
  refine ⟨t,by omega, (Nat.le_div_iff_mul_le hk).mpr ?_,hs,ht⟩
  apply le_of_mul_le_mul_right _ hB
  rw [mul_assoc]
  exact (hM t (by omega)).trans (hs.le.trans hu)


/-- A finite obstruction depending on integer data alone. -/
def obstruction (A n F L m C d : ℕ) (S : ℤ) : Set Path :=
  {b | A ≤ n ∧ n ≤ F ∧ F ≤ L ∧ 2*m+2+A+d ≤ L ∧
    ∃ u : Test A n F L m C S, u.b = b ∧
      (u.a ≠ 0 ∨ F+A+d ≤ L ∨ (m+1+A+d ≤ n ∧ 2*m+2+A+d ≤ F))}

theorem obstruction_count (A n F L m C d : ℕ) {S : ℤ} (hS : S ≠ 0) :
    (takeBits L '' obstruction A n F L m C d S).ncard * 2^d ≤ Test.cost C * 2^L := by
  rcases (obstruction A n F L m C d S).eq_empty_or_nonempty with he|⟨_,ha,hn,hf,hl,_⟩
  · simp [he]
  exact Test.count ha hn hf hS hl (fun _ h => h.2.2.2.2)

theorem prefix_obstruction (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing)
    (c : Fin r → ℤ) (cut : Option ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∃ k R : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop,
      let L := ⌈(target τ cut + ε) * m⌉₊
      ∃ A n F : ℕ, A ≤ n ∧ n ≤ F ∧ F ≤ L ∧ m ≤ L ∧ L < R*(m/k) ∧
        badPrefix τ N e c cut ε m ⊆ obstruction A n F L m (amplitude c) (m/k) (∑ i, c i) := by
  have he : (0:ℝ) < ε := by exact_mod_cast hε
  obtain ⟨k,hk⟩ := exists_nat_gt ((6+3*τ) / (ε:ℝ))
  have hk' := (div_lt_iff₀ he).mp hk
  have hk₀ : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega] at hk'
    norm_num at hk'
    linarith
  have hα : 2 ≤ target τ cut := by cases cut <;> simp [target,hτ]
  let B := ⌈target τ cut + ε⌉₊
  refine ⟨k,B*(2*k)+1,hk₀,?_⟩
  filter_upwards [eventually_ge_atTop k, last_window hτ hN
    (by linarith : 2 ≤ target τ cut + ε) k (cut.getD 0) hk₀] with m hm hw
  obtain ⟨t,hJ,hA,hn,hl⟩ := hw
  let d := m/k
  let L := ⌈(target τ cut + ε)*m⌉₊
  let A := stop τ N t
  let n := start N (t+1)
  let F := min (stop τ N (t+1)) L
  have hd : 1 ≤ d := (Nat.le_div_iff_mul_le hk₀).mpr (by simpa)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hA' : A ≤ d := hA
  have hL : target τ cut * m + (6+3*τ)*d ≤ (L:ℝ) := by
    have h₁ : (d:ℝ) * k ≤ m := by exact_mod_cast Nat.div_mul_le_self m k
    apply le_trans _ (Nat.le_ceil _)
    nlinarith [mul_le_mul_of_nonneg_left h₁ he.le,
      mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg d)]
  have hlen : 2*m+2+4*d ≤ L := by
    have h : 2*(m:ℝ)+2+4*(d:ℝ) ≤ L := by
      nlinarith [mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg m)]
    exact_mod_cast h
  have hf : F ≤ L := min_le_right _ _
  have hnf : n ≤ F := le_min (start_le_stop hτ N (t+1)) hn.le
  have hsize : L < (B*(2*k)+1)*d := by
    have hl' : L ≤ B*m := by
      apply Nat.ceil_le.mpr
      push_cast
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    have hm' : m < (d+1)*k := (Nat.div_lt_iff_lt_mul hk₀).mp (Nat.lt_succ_self d)
    have hd'' : m ≤ 2*k*d := by
      rw [mul_right_comm]
      exact hm'.le.trans (Nat.mul_le_mul_right k (by omega))
    rw [add_mul, one_mul, mul_assoc]
    exact (hl'.trans (Nat.mul_le_mul_left _ hd'')).trans_lt (by omega)
  refine ⟨A,n,F,(stop_lt hτ hN t).le,hnf,hf,by change m ≤ L; omega,hsize,?_⟩
  rintro b ⟨x,q,_,hq,hcut,hclose⟩
  refine ⟨(stop_lt hτ hN t).le,hnf,hf,by change 2*m+2+A+d ≤ L; omega,?_⟩
  obtain ⟨u,hub,hua⟩ := three_runs hτ hN e x b c q hq hclose hl
  refine ⟨u,hub,?_⟩
  by_cases ha : u.a ≠ 0
  · exact Or.inl ha
  right
  by_cases hs : F+A+d ≤ L
  · exact Or.inl hs
  have hcut' : cut = none := by
    cases cut with
    | none => rfl
    | some j =>
      change j ≤ t at hJ
      exact (hcut j rfl (t+1) (by omega) hn
        (hua.symm.trans (by rw [not_not.mp ha,Int.cast_zero]))).elim
  have hlt : (L:ℝ) < F + (A:ℝ) + d := by exact_mod_cast lt_of_not_ge hs
  have hsmall : (A:ℝ) ≤ d := by exact_mod_cast hA'
  have hgap : (F:ℝ) ≤ τ * n := by
    have hh : (F:ℝ) ≤ stop τ N (t+1) := by exact_mod_cast min_le_left _ _
    exact hh.trans (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n)))
  rw [show target τ cut = τ by rw [hcut']; rfl] at hL
  have hn' : m+1+A+d ≤ n := by
    have hu : (m:ℝ)+1+A+d ≤ n := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < τ)
      nlinarith [mul_le_mul_of_nonneg_left hsmall (by linarith : 0 ≤ τ)]
    exact_mod_cast hu
  exact Or.inr ⟨hn',by change 2*m+2+A+d ≤ F; omega⟩


/-- An arbitrary path tuple at the observation length determines one Test.
The bounds do not require an enumeration of tuples or of earlier patterns. -/
theorem prefix_estimate (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing)
    (hc : (∑ i, c i) ≠ 0) (cut : Option ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop,
      let L := ⌈(target τ cut + ε) * m⌉₊
      (takeBits L '' badPrefix τ N e c cut ε m).ncard * 2^(m/k) ≤ Test.cost (amplitude c) * 2^L := by
  obtain ⟨k,_,hk,ht⟩ := prefix_obstruction hτ hN e c cut hε
  refine ⟨k,hk,?_⟩
  filter_upwards [ht] with m hm
  obtain ⟨A,n,F,_,_,_,_,_,hs⟩ := hm
  apply le_trans _ (obstruction_count A n F _ m (amplitude c) (m/k) hc)
  exact Nat.mul_le_mul_right _ (Set.ncard_le_ncard (Set.image_mono hs))

private theorem geometric_div {k : ℕ} (hk : 0 < k) :
    ∑' m : ℕ, (2⁻¹:ℝ≥0∞)^(m/k) ≠ ∞ := by
  let f (m : ℕ) : ℕ × Fin k := (m/k,⟨m%k,Nat.mod_lt m hk⟩)
  have hi : Function.Injective f := by
    intro m n h
    have hu : m/k = n/k := congrArg Prod.fst h
    have hv : m%k = n%k := congrArg (fun a => a.2.val) h
    exact (Nat.div_add_mod m k).symm.trans (by rw [hu,hv,Nat.div_add_mod])
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_comp_le_tsum_of_injective hi
    (fun p => (2⁻¹:ℝ≥0∞)^p.1))
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  finiteness

/-- The simultaneous finite-prefix tests are summable for the fair product measure. -/
theorem fair_summable (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing) :
    SummableTests fairBits τ N e := by
  intro r c hc cut ε hε
  obtain ⟨k,hk,ht⟩ := prefix_estimate hτ hN e hc cut hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp ht
  let B := Test.cost (amplitude c) + 2^M
  have hbound (m : ℕ) : fairBits (badPrefix τ N e c cut ε m) ≤
      (B:ℝ≥0∞) * (2⁻¹:ℝ≥0∞)^(m/k) := by
    rw [← ENNReal.inv_pow,← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))]
    by_cases hm : M ≤ m
    · let L := ⌈(target τ cut + ε)*m⌉₊
      have he : (takeBits L '' badPrefix τ N e c cut ε m).ncard * 2^(m/k) ≤ B*2^L :=
        (hM m hm).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      rw [badPrefix_probability,mul_right_comm, ENNReal.mul_inv_le_iff
        (by positivity) (by finiteness)]
      exact_mod_cast he
    · apply (mul_le_mul_of_nonneg_right prob_le_one (by positivity)).trans
      rw [one_mul]
      have hh : 2^(m/k) ≤ B := (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
        ((Nat.div_le_self m k).trans (by omega : m ≤ M))).trans (Nat.le_add_left _ _)
      exact_mod_cast hh
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by finiteness) (geometric_div hk)

/-- For every listing, almost every shared sequence works for all arities,
path tuples and rational coefficient vectors simultaneously. -/
theorem ae_spectrum (hτ : 2 ≤ τ) (hN : τ+2 < N) (e : Listing) :
    ∀ᵐ b ∂fairBits, Spectrum (ENNReal.ofReal τ) (Set.range (point τ N e b)) := by
  filter_upwards [ae_independent hτ hN e, ae_upper hτ (fair_summable hτ hN e)] with b hi hu
  exact spectrum hτ hN e b hi hu

end CantorSpectrum.Random

namespace CantorSpectrum

/-- The full irrationality spectrum for each real parameter, including τ = 2. -/
theorem spectrum_exists {τ : ℝ} (hτ : 2 ≤ τ) :
    ∃ K : Set ℝ, Spectrum (ENNReal.ofReal τ) K := by
  obtain ⟨N,hN⟩ := exists_nat_gt (τ+2)
  obtain ⟨e⟩ := listing_exists
  obtain ⟨b,hb⟩ := (Random.ae_spectrum hτ hN e).exists
  exact ⟨_,hb⟩

end CantorSpectrum
