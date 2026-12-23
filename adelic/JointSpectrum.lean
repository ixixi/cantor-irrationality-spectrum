module

public import JointTopology
public import JointRateLaw

/-! A product parametrization of algebraically independent floor series.
The first factor records the exponents at the prescribed ratios. -/

@[expose] public section
noncomputable section

namespace CantorSpectrum.Joint
open Filter Finset FloorAdelic
open scoped Classical ENNReal

variable {R : Type} {r : ℕ} {A : ℚ}

/-- The finite-coefficient spectrum, with infinity included. -/
def E (A : Base) : Set ℝ≥0∞ :=
  {τ | τ = ⊤ ∨ ∃ a : ℕ → ℚ, (Set.range a).Finite ∧ (∃ᶠ n in atTop, a n ≠ 0) ∧
    ReciprocalFloorSeries.exponent (ReciprocalFloorSeries.series A.val a) = τ}

/-- The punctured product of the extended spectra. -/
abbrev Outputs (A : Base) (R : Type) :=
  {τ : R → ℝ≥0∞ // (∀ ρ, τ ρ ∈ E A) ∧ ∃ ρ, τ ρ ≠ 2}

theorem continuous_rate : Continuous rate :=
  (ENNReal.continuous_const_mul (a := 2) (by norm_num)).comp ENNReal.continuous_ofReal.fun_inv

theorem recover_rate {t : ℝ} (ht : 0 ≤ t) :
    ((2 : ℝ≥0∞) / rate t).toReal = t := by
  rw [rate, ENNReal.div_div_cancel (by norm_num) (by norm_num), ENNReal.toReal_ofReal ht]

theorem rate_ne_two {t : ℝ} (h : 0 ≤ t) (ht : t ≤ 1/3) : rate t ≠ 2 := by
  intro he
  have hr := recover_rate h
  rw [he] at hr
  norm_num at hr
  linarith

theorem rate_mem (A : Base) (t : P) : rate t.val ∈ E A := by
  rcases (cantorSet_subset_unitInterval t.property.1).1.eq_or_lt with h | h
  · exact Or.inl (by rw [← h, rate_zero])
  right
  rw [rate_pos h]
  exact (spectrum_iff A.property.1 A.property.2 h).mpr t.property

theorem exists_rate (A : Base) {τ : ℝ≥0∞} (h : τ ∈ E A) : ∃ t : P, rate t.val = τ := by
  by_cases ht : τ = ⊤
  · refine ⟨⟨0, zero_mem_cantorSet, ?_⟩, rate_zero.trans ht.symm⟩
    exact fun k => (cantorSet_subset_unitInterval (shift3_mem zero_mem_cantorSet k)).1
  obtain ⟨a, hf, ha, he⟩ := h.resolve_left ht
  have hg := he
  rw [FloorAdelic.exponent_eq A.property.1 A.property.2 hf ha,
      ← ReciprocalFloorSeries.growth_eq_subsequence ha] at hg
  have hτ : 0 < τ.toReal := ENNReal.toReal_pos
    (ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 2).trans_le
      ((ReciprocalFloorSeries.two_le_growth ha).trans hg.le))) ht
  have hp : 0 < 2 / τ.toReal := by positivity
  have hx : ENNReal.ofReal (2 / (2 / τ.toReal)) = τ := by
    rw [div_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_toReal ht]
  refine ⟨⟨2 / τ.toReal, (spectrum_iff A.property.1 A.property.2 hp).mp ?_⟩, (rate_pos hp).trans hx⟩
  exact ⟨a, hf, ha, he.trans hx.symm⟩

/-- The ordinary extended-real topology works also at the infinite exponent. -/
def rateHomeo (A : Base) : P ≃ₜ E A := by
  let f : P → E A := fun t => ⟨rate t.val, rate_mem A t⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hr : rate x.val = rate y.val := congrArg Subtype.val h
      apply Subtype.ext
      rw [← recover_rate (cantorSet_subset_unitInterval x.property.1).1, hr,
        recover_rate (cantorSet_subset_unitInterval y.property.1).1]
    · intro τ
      obtain ⟨t,ht⟩ := exists_rate A τ.property
      exact ⟨t,Subtype.ext ht⟩
  have hc : Continuous f := (continuous_rate.comp continuous_subtype_val).subtype_mk _
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hc

theorem one_mem : (1 : ℝ) ∈ cantorSet ∧ ∀ k : ℕ, (1 : ℝ) ≤ shift3^[k] 1 := by
  have hs (n : ℕ) : 1 ∈ preCantorSet n := by
    induction n with
    | zero => simp
    | succ n ih => exact Or.inr ⟨1,ih,by norm_num⟩
  have h (k : ℕ) : shift3^[k] 1 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; norm_num [shift3]
  exact ⟨Set.mem_iInter.mpr hs, fun k => (h k).ge⟩

theorem one_isolated : IsOpen ({⟨1, one_mem⟩} : Set P) := by
  have he : ({⟨1, one_mem⟩} : Set P) = {t : P | 1/2 < t.val} := by
    ext t
    constructor
    · rintro rfl
      change (1 : ℝ) / 2 < 1
      norm_num
    · intro ht
      change (1 : ℝ) / 2 < t.val at ht
      exact Subtype.ext ((first_digit t).resolve_left (by linarith))
  rw [he]
  exact isOpen_lt continuous_const continuous_subtype_val

theorem two_mem (A : Base) : 2 ∈ E A := by
  rw [← rate_one]
  exact rate_mem A ⟨1,one_mem⟩

def profile (A : Base) (t : Targets R) : Outputs A R :=
  ⟨fun ρ => rate (t.val ρ).val, fun ρ => rate_mem A (t.val ρ), by
    obtain ⟨ρ, hρ⟩ := t.property
    exact ⟨ρ, rate_ne_two (cantorSet_subset_unitInterval (t.val ρ).property.1).1 hρ⟩⟩

theorem bijective_profile (A : Base) : Function.Bijective (profile (R := R) A) := by
  constructor
  · intro x y h
    refine Subtype.ext (funext fun ρ => (rateHomeo A).injective (Subtype.ext ?_))
    exact congrFun (congrArg Subtype.val h) ρ
  · intro τ
    choose t ht using fun ρ => exists_rate A (τ.property.1 ρ)
    obtain ⟨ρ,hρ⟩ := τ.property.2
    have hsmall : (t ρ).val ≤ 1/3 :=
      (first_digit (t ρ)).resolve_right fun he => hρ ((ht ρ).symm.trans (by rw [he, rate_one]))
    exact ⟨⟨t, ρ, hsmall⟩, Subtype.ext (funext ht)⟩

variable [Fintype R]

def profileHomeo (A : Base) : Targets R ≃ₜ Outputs A R := by
  have hc : Continuous fun t : Targets R => fun ρ => rate (t.val ρ).val :=
    continuous_pi fun ρ => continuous_rate.comp (continuous_subtype_val.comp
      ((continuous_apply ρ).comp continuous_subtype_val))
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_profile A))
    (hc.subtype_mk (fun t => (profile A t).property))

omit [Fintype R] in
theorem clopen_omit (ρ : R) (n : ℕ) : IsClopen {w : Ω R | omitAt (target w ρ) n} := by
  by_cases h : cut n.sqrt ≤ n
  · let k := (n.sqrt + 1)^2 - (n+1)
    let f (w : Ω R) := shift3^[k] (target w ρ)
    have hc : Continuous f := (continuous_shift3.iterate k).comp (continuous_target ρ)
    have he : {w : Ω R | f w ≤ 1/3} = {w | f w < 1/2} := by
      ext w
      have hm : f w ∈ cantorSet := shift3_mem (target_spec w ρ).1 k
      replace hm := (congrArg (fun s : Set ℝ => f w ∈ s) cantorSet_eq_union_halves).mp hm
      change f w ≤ 1/3 ↔ f w < 1/2
      rcases hm with ⟨z,hz,he⟩|⟨z,hz,he⟩
      · constructor <;> intro <;> linarith [(cantorSet_subset_unitInterval hz).2]
      · constructor <;> intro <;> linarith [(cantorSet_subset_unitInterval hz).1]
    simp only [omitAt, h, true_and]
    change IsClopen {w : Ω R | f w ≤ 1/3}
    refine ⟨isClosed_le hc continuous_const, ?_⟩
    rw [he]
    exact isOpen_lt hc continuous_const
  · simp [omitAt, h, isClopen_empty]

theorem clopen_hit (e : Labels R) (k : ℕ) : IsClopen {w : Ω R | hit e k w} := by
  have hc : Continuous fun w : Ω R => initial (code w) (e k).2.1 :=
    continuous_pi fun i => (continuous_apply i.val).comp continuous_code
  exact (isClopen_discrete {(e k).2.2}).preimage hc

theorem continuous_digit (u v : R → ℚ) (e : Labels R) (n : ℕ) :
    Continuous fun w => (digit u v e n w : ℝ) := by
  have h : IsClopen {w : Ω R | hit e n.sqrt w ∧ omitAt (target w (e n.sqrt).1) n} :=
    (clopen_hit e _).inter (clopen_omit _ _)
  simp only [digit, apply_ite Rat.cast]
  exact Continuous.if (by rw [h.frontier_eq]; simp) continuous_const continuous_const

def value (A : ℚ) (u v : R → ℚ) (e : Labels R) (w : Ω R) : ℝ :=
  series A fun n => digit u v e n w

private theorem uniform_bound (u v : R → ℚ) :
    ∃ C : ℝ, ∀ (e : Labels R) n w, ‖(digit u v e n w : ℝ)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun ρ => max ‖(u ρ : ℝ)‖ ‖(v ρ : ℝ)‖).bddAbove
  refine ⟨C, fun e n w => ?_⟩
  have h := hC (Set.mem_range_self (f := fun ρ => max ‖(u ρ : ℝ)‖ ‖(v ρ : ℝ)‖) (e n.sqrt).1)
  unfold digit
  split
  · exact (le_max_left _ _).trans h
  · exact (le_max_right _ _).trans h

private theorem norm_bound (A : ℚ) (a : ℚ) (n : ℕ) {C : ℝ} (h : ‖(a : ℝ)‖ ≤ C) :
    ‖(a : ℝ) * weight A n‖ ≤ C * weight A n := by
  have hw : 0 ≤ weight A n := by unfold weight; positivity
  rw [norm_mul, Real.norm_eq_abs (weight A n), abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right h hw

theorem continuous_value (hA : 1 < A) (u v : R → ℚ) (e : Labels R) :
    Continuous (value A u v e) := by
  obtain ⟨C,hC⟩ := uniform_bound u v
  exact continuous_tsum (fun n => (continuous_digit u v e n).mul continuous_const)
    ((weight_summable hA).mul_left C) (fun n w => norm_bound A _ n (hC e n w))

theorem series_letters (hA : 1 < A) (u v : R → ℚ) (e : Labels R) (x : Fin r → Ω R)
    (c : Fin r → ℚ) :
    series A (letters u v e x c) = ∑ i, (c i : ℝ) * value A u v e (x i) := by
  let f := fun (i : Fin r) (n : ℕ) => (c i : ℝ) * ((digit u v e n (x i) : ℝ) * weight A n)
  have hf : ∀ i ∈ univ, Summable (f i) := by
    obtain ⟨C,hC⟩ := uniform_bound u v
    intro i _
    apply Summable.mul_left
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_bound A _ n (hC e n (x i)))
      ((weight_summable hA).mul_left C)
  calc
    _ = ∑' n, ∑ i, f i n := by
      apply tsum_congr
      intro n
      simp only [letters, Rat.cast_sum, Rat.cast_mul, sum_mul, mul_assoc, f]
    _ = _ := by rw [Summable.tsum_finsetSum hf]; simp only [f, tsum_mul_left, value, series]

theorem finite_rows (u v : R → ℚ) (e : Labels R) (x : Fin r → Ω R) :
    (Set.range fun n i => digit u v e n (x i)).Finite := by
  let f (p : R × (Fin r → Prop)) (i : Fin r) := if p.2 i then u p.1 else v p.1
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨(e n.sqrt).1, fun i => hit e n.sqrt (x i) ∧
    omitAt (target (x i) (e n.sqrt).1) n⟩, by funext i; simp only [f, digit]⟩

theorem finite_letters (u v : R → ℚ) (e : Labels R) (x : Fin r → Ω R) (c : Fin r → ℚ) :
    (Set.range (letters u v e x c)).Finite := by
  refine ((finite_rows u v e x).image (fun a => ∑ i, c i * a i)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨n,rfl⟩, rfl⟩

theorem independent (A : Base) (u v : R → ℚ) (hu : ∀ ρ, v ρ < u ρ) (hv : ∀ ρ, 0 < v ρ)
    (e : Labels R) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun w => (value A.val u v e w : ℂ)) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  let := hs.fintype
  let f := Fintype.equivFin s
  let x : Fin (Fintype.card s) → Ω R := fun i => (f.symm i).val
  have hx : Function.Injective x := Subtype.val_injective.comp f.symm.injective
  have hi := ReciprocalFloorSeries.Family.independent_of_prefix
    (by exact_mod_cast A.property.1 : (1:ℝ) < A.val)
    (prefix_estimate_rat A.property.1 A.property.2) (finite_rows u v e x)
    (fun _ hc => frequent u v hu hv e hx hc)
  change AlgebraicIndependent _ (fun i => (value A.val u v e (x i) : ℂ)) at hi
  simpa only [Function.comp_def, x, Equiv.symm_apply_apply] using hi.comp f f.injective

theorem exponent_law (A : Base) (u v : R → ℚ) (hu : ∀ ρ, v ρ < u ρ) (hv : ∀ ρ, 0 < v ρ)
    (e : Labels R) {x : Fin r → Ω R} (hx : Function.Injective x) {c : Fin r → ℚ} (hc : c ≠ 0) :
    exponent (∑ i, (c i : ℝ) * value A.val u v e (x i)) = law u v x c := by
  have ha := frequent u v hu hv e hx hc
  rw [← series_letters A.property.1, CantorSpectrum.exponent_eq]
  exact (FloorAdelic.exponent_eq A.property.1 A.property.2 (finite_letters u v e x c) ha).trans <|
    (ReciprocalFloorSeries.growth_eq_subsequence ha).symm.trans (growth_law u v hu hv e hx hc)

/-- The exponent formula expressed solely in terms of the outputs. -/
def combine (u v : R → ℚ) (y : Fin r → R → ℝ≥0∞) (c : Fin r → ℚ) : ℝ≥0∞ :=
  if (∑ i, c i) = 0 then ⊤ else
  ⨆ i : Fin r, ⨆ ρ : R, if v ρ * (∑ j, c j) + (u ρ - v ρ) * c i = 0 then y i ρ else 2

structure Family (A : Base) (u v : R → ℚ) (K : Set ℝ) (F : K → Outputs A R) : Prop where
  cantor : Nonempty (Path ≃ₜ K)
  independent : AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun x : K => ((x : ℝ) : ℂ))
  expansion : ∀ x : K, ∃ a : ℕ → ℚ, series A.val a = x.val ∧
    ∀ n, ∃ ρ, a n = u ρ ∨ a n = v ρ
  product : ∃ b : K ≃ₜ Outputs A R × Path, ∀ x, (b x).1 = F x
  classify : ∀ {r : ℕ} (x : Fin r → K), Function.Injective x → ∀ c : Fin r → ℚ, c ≠ 0 →
    exponent (∑ i, (c i : ℝ) * (x i).val) = combine u v (fun i => (F (x i)).val) c

/-- The same compact set works for all arities and all nonzero rational vectors. -/
theorem explicit [Nonempty R] (A : Base) (u v : R → ℚ) (hu : ∀ ρ, v ρ < u ρ)
    (hv : ∀ ρ, 0 < v ρ) (e : Labels R) :
    ∃ F, Family A u v (Set.range (value A.val u v e)) F := by
  let f := value A.val u v e
  have hi := independent A u v hu hv e
  have hinj : Function.Injective f := fun _ _ he => hi.injective (congrArg Complex.ofReal he)
  let b : Ω R ≃ₜ Set.range f :=
    ((continuous_value A.property.1 u v e).isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have hb (x : Set.range f) : value A.val u v e (b.symm x) = x.val :=
    congrArg Subtype.val (b.apply_symm_apply x)
  obtain ⟨g⟩ := omega_cantor (R := R)
  refine ⟨fun x => profile A (b.symm x).1, ⟨g.trans b⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, hb] using hi.comp b.symm b.symm.injective
  · intro x
    refine ⟨fun n => digit u v e n (b.symm x), hb x, fun n => ⟨(e n.sqrt).1, ?_⟩⟩
    dsimp only [digit]
    split <;> simp
  · exact ⟨b.symm.trans ((profileHomeo A).prodCongr (Homeomorph.refl Path)), fun _ => rfl⟩
  · intro r x hx c hc
    have ht := exponent_law A u v hu hv e (b.symm.injective.comp hx) hc
    simp only [Function.comp_def, hb] at ht
    exact ht

theorem family_exists [Nonempty R] (A : Base) (u v : R → ℚ) (hu : ∀ ρ, v ρ < u ρ)
    (hv : ∀ ρ, 0 < v ρ) : ∃ K F, Family A u v K F := by
  obtain ⟨e⟩ := labels_exist (R := R)
  exact ⟨_, explicit A u v hu hv e⟩

end CantorSpectrum.Joint
