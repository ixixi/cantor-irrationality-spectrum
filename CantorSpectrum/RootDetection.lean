module

public import CantorSpectrum.RootScreens

/-! Every true algebraic relation is detected by the finite screens.
The test constants may depend on the relation, but no such constants
are needed as inputs to the algorithm. -/

@[expose] public noncomputable section
open Filter Finset MvPolynomial
namespace CantorSpectrum.Random.Greedy
open Windows

variable {r J L D M K l : ℕ} {τ : ℝ} {N : ℕ}

private theorem bound_point (τ : ℝ) (N : ℕ) (e : Listing) (b w : Path) :
    |point τ N e b w| ≤ 1 := by
  simpa [point] using binary_error (digit_bound e b τ N w) 0

def corrections (τ : ℝ) (N : ℕ) (e : Listing) (b : Path) (x : Fin r → Path) (J : ℕ) :
    Corrections r J := fun i => takeBits J (activeBits τ N e b (x i))

private theorem approx_point (hτ : 2 ≤ τ) (hN : τ+2 < N) (e : Listing) (b : Path)
    (x : Fin r → Path) (t : ℕ) (hL : L ≤ start N (t+1)) (i : Fin r) :
    |point τ N e b (x i) -
      (shift (corrections τ N e b x (stop τ N t)) (takeBits L b) i : ℝ)| ≤ 3 / 2^L := by
  have he : prefixValue (fun j => -2 * bit
      (fill (corrections τ N e b x (stop τ N t) i)) j) (stop τ N t) =
        prefixValue (corrDigit τ N e b (x i)) (stop τ N t) := by
    apply prefix_congr
    intro j hj
    simp [corrDigit,bit,fill,corrections,takeBits,hj]
  rw [point_eq,shift,Rat.cast_add,value_eq,dyadic_cast,he,add_sub_add_comm]
  have hu : |binary (bit b) - prefixValue (bit b) L| ≤ 1 / 2^L :=
    binary_error (bit_bound b) L
  have hf := corr_gap hτ hN e b (x i) t
  have hg : (2:ℝ) / 2^start N (t+1) ≤ 2 / 2^L := by gcongr; norm_num
  exact (abs_add_le _ _).trans ((add_le_add hu (hf.trans hg)).trans_eq (by ring))

private theorem shift_change (a : Corrections r J) (w v : Block L) (i : Fin r) :
    (shift a v i : ℝ) = shift a w i + ((value v:ℝ) - value w) := by
  unfold shift
  rw [Rat.cast_add,Rat.cast_add]
  ring

private theorem near_iff {c : Code} {P : MvPolynomial (Fin r) ℚ}
    (hc : ∀ x : Fin r → ℚ, (evalQ c x : ℝ) = aeval (fun i => (x i:ℝ)) P)
    (a : Corrections r J) (w : Block L) :
    near c M a w ↔ |aeval (fun i => (shift a w i : ℝ)) P| ≤ (M:ℝ) / 2^L := by
  unfold near
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, hc]
  push_cast
  rfl

private theorem chart_separation {s : ℝ} {k : ℕ} (hL : L = k*D+J)
    (hJ : (K:ℝ)*(M+M) < 2^J)
    (h : |s|^D ≤ (K:ℝ)*(M/2^L+M/2^L)) :
    |s| < 1 / (2:ℝ)^k := by
  apply lt_of_pow_lt_pow_left₀ D (by positivity)
  apply h.trans_lt
  rw [← add_div, ← mul_div_assoc, hL, pow_add, div_pow,one_pow,← pow_mul,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul,mul_comm (2^(_*_):ℝ)]
  exact mul_lt_mul_of_pos_right hJ (by positivity)

private theorem chart_mark {P : MvPolynomial (Fin r) ℚ} {y : Fin r → ℝ}
    {c : Code} {a : Corrections r J} {w : Block L}
    (hc : ∀ x : Fin r → ℚ, (evalQ c x : ℝ) = aeval (fun i => (x i:ℝ)) P)
    (hchart : Chart P D K l y) (hD : 1 ≤ D)
    (hL : L = depth r D J) (hJ : (K:ℝ)*(M+M) < 2^J)
    (happrox : ∀ v : Block L, outer l (J*r+J) v = outer l (J*r+J) w →
      |aeval (fun i => y i + ((value v:ℝ)-value w)) P -
        aeval (fun i => (shift a v i : ℝ)) P| ≤ (M:ℝ)/2^L) :
    marked c r J M l (J*r+J) w := by
  refine ⟨a, (near_iff hc a w).mpr ?_, ?_⟩
  · simpa [hchart.1] using happrox w rfl
  · intro v he hv
    have hk : J*r+J ≤ L := by
      rw [hL, depth_eq]
      exact (Nat.le_mul_of_pos_right _ hD).trans (Nat.le_add_right _ _)
    apply outer_separate hk he
    apply chart_separation (hL.trans (depth_eq r D J)) hJ
    apply (hchart.2 _ (outer_close he)).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hb := (near_iff hc a v).mp hv
    have ha := happrox v he
    have hs := abs_sub_abs_le_abs_sub (aeval (fun i => y i + ((value v:ℝ)-value w)) P)
      (aeval (fun i => (shift a v i : ℝ)) P)
    linarith only [ha,hb,hs]

private theorem chart_pos {P : MvPolynomial (Fin r) ℚ} {y : Fin r → ℝ}
    (h : Chart P D K l y) : 1 ≤ D := by
  by_contra! hz
  have he := h.2 0 (by rw [abs_zero]; positivity)
  norm_num [show D = 0 by omega,h.1] at he

private theorem chart_hit {P : MvPolynomial (Fin r) ℚ} {x : Fin r → Path} {b : Path}
    (hτ : 2 ≤ τ) (hN : τ+2 < N) (e : Listing)
    (hchart : Chart P D K l (point τ N e b ∘ x)) :
    ∃ (c : Code) (M : ℕ), ∀ᶠ t in atTop, (rootScreen c r D M l (stop τ N t)).hit b := by
  obtain ⟨c,hc⟩ := code_exists P
  obtain ⟨B,hB,_,hlip⟩ := polynomial_lip P 6 (by norm_num)
  obtain ⟨M,hM⟩ := exists_nat_gt (B*3)
  have hD := chart_pos hchart
  refine ⟨c,M,?_⟩
  have hg := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp (stop_top hτ hN)
  filter_upwards [long_gaps hτ hN ((r+1)*D+1),
    hg.eventually (eventually_gt_atTop ((K:ℝ)*(M+M)))] with t hL hJ
  let J := stop τ N t
  let L := depth r D J
  let w := takeBits L b
  let a := corrections τ N e b x J
  let y := point τ N e b ∘ x
  change w ∈ univ.filter (marked c r J M l (J*r+J))
  refine mem_filter.mpr ⟨mem_univ _, chart_mark (a := a) hc hchart hD rfl hJ ?_⟩
  intro v hv
  let s : ℝ := (value v:ℝ) - value w
  have hs : |s| ≤ 2 := (outer_close hv).trans
    (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have h₁ (i : Fin r) : |y i + s| ≤ 3 :=
    (abs_add_le _ _).trans ((add_le_add (bound_point _ _ _ _ _) hs).trans_eq (by norm_num))
  have h₂ (i : Fin r) : |y i + s - (shift a v i : ℝ)| ≤ 3 / 2^L := by
    rw [shift_change a w v,add_sub_add_right_eq_sub]
    exact approx_point hτ hN e b x t hL i
  have h₃ (i : Fin r) : |(shift a v i : ℝ)| ≤ 6 := by
    have h := abs_sub_abs_le_abs_sub (shift a v i : ℝ) (y i+s)
    rw [abs_sub_comm] at h
    have hdiv : (3:ℝ)/2^L ≤ 3 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    linarith only [h, h₁ i,h₂ i,hdiv]
  apply (hlip (fun i => y i + s) (fun i => (shift a v i:ℝ)) (3 / 2^L)
    (by positivity) (fun i => (h₁ i).trans (by norm_num)) h₃ h₂).trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hM.le (by positivity)

/-- Each chart is eventually excluded using its own fixed code. -/
def AvoidsRoots (b : Path) : Prop :=
  ∀ c : Code, ∀ r D M l : ℕ, 1 ≤ D → ∀ᶠ J in atTop, ¬(rootScreen c r D M l J).hit b

theorem independent {b : Path} (hb : AvoidsRoots b)
    (hw : ∀ᶠ d in atTop, ¬(blank d).hit b)
    (hτ : 2 ≤ τ) (hN : τ + 2 < N) (e : Listing) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun w => (point τ N e b w : ℂ)) := by
  have hinc := hits_increment hw hτ hN
  have hfin (r : ℕ) (x : Fin r → Path) (hx : Function.Injective x) :
      AlgebraicIndependent ℚ (point τ N e b ∘ x) := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hn
    have hu : aeval (corr τ N e b ∘ x) P ≠ 0 :=
      fun h => hn ((algebraicIndependent_iff.mp (corr_independent hτ hN e hinc hx)) P h)
    have he : ∃ t : ℝ, aeval (fun i => (point τ N e b ∘ x) i + t) P ≠ 0 := by
      refine ⟨-binary (bit b),?_⟩
      simpa [Function.comp_def,point_eq,add_right_comm] using hu
    obtain ⟨d,K,l,hchart⟩ := chart_of_root P _ hP he
    obtain ⟨c,M,hhit⟩ := chart_hit hτ hN e hchart
    obtain ⟨t,ht,ha⟩ := (hhit.and
      ((stop_top hτ hN).eventually (hb c r d M l (chart_pos hchart)))).exists
    exact ha ht
  have hi : AlgebraicIndependent ℚ (point τ N e b) := by
    apply algebraicIndependent_of_finite_type
    intro s hs
    let := hs.fintype
    let f := Fintype.equivFin s
    have hh := hfin _ (fun i => (f.symm i).val) (Subtype.val_injective.comp f.symm.injective)
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using hh.comp f f.injective
  exact (hi.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) (FaithfulSMul.algebraMap_injective ℝ ℂ)
    ).extendScalars (algebraicClosure ℚ ℂ)

end CantorSpectrum.Random.Greedy
