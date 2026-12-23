module

public import JointSpectrum

/-! All reduced ratios of a positive integer alphabet, on one Cantor set. -/

@[expose] public section
noncomputable section

namespace CantorSpectrum.Joint
open Filter Finset
open scoped Classical ENNReal

abbrev Ratios (m : ℕ) := {p : Fin (m+1) × Fin (m+1) //
  0 < p.2.val ∧ p.2.val < p.1.val ∧ Nat.Coprime p.1.val p.2.val}

variable {m : ℕ}

def upper (ρ : Ratios m) : ℚ := ρ.val.1.val

def lower (ρ : Ratios m) : ℚ := ρ.val.2.val

theorem lower_pos (ρ : Ratios m) : 0 < lower ρ := by
  unfold lower
  exact_mod_cast ρ.property.1

theorem lower_lt_upper (ρ : Ratios m) : lower ρ < upper ρ := by
  unfold lower upper
  exact_mod_cast ρ.property.2.1

def ratio21 (hm : 2 ≤ m) : Ratios m :=
  ⟨(⟨2,by omega⟩, ⟨1,by omega⟩), by simp⟩

private theorem component_dvd (ρ σ : Ratios m) (h : lower ρ * upper σ = upper ρ * lower σ) :
    ρ.val.1.val ∣ σ.val.1.val := by
  have he : ρ.val.2.val * σ.val.1.val = ρ.val.1.val * σ.val.2.val := by
    unfold upper lower at h
    exact_mod_cast h
  exact ρ.property.2.2.dvd_of_dvd_mul_left ⟨_,he⟩

theorem ratio_injective (ρ σ : Ratios m) (h : lower ρ * upper σ = upper ρ * lower σ) : ρ = σ := by
  have hu := Nat.dvd_antisymm (component_dvd ρ σ h) (component_dvd σ ρ (by linarith))
  have hv : lower ρ = lower σ := by
    have he : upper ρ = upper σ := by unfold upper; exact_mod_cast hu
    rw [← he, mul_comm] at h
    exact mul_left_cancel₀ ((lower_pos ρ).trans (lower_lt_upper ρ)).ne' h
  refine Subtype.ext (Prod.ext (Fin.ext hu) (Fin.ext ?_))
  unfold lower at hv
  exact_mod_cast hv

section Projection
variable {R : Type} {A : Base} {K : Set ℝ} {u v : R → ℚ} {F : K → Outputs A R}

theorem Family.continuous (h : Family A u v K F) : Continuous F := by
  obtain ⟨b,hb⟩ := h.product
  exact (continuous_fst.comp b.continuous).congr (fun x => hb x)

theorem Family.surjective (h : Family A u v K F) : Function.Surjective F := by
  obtain ⟨b,hb⟩ := h.product
  intro τ
  exact ⟨b.symm (τ, fun _ => false), by rw [← hb, b.apply_symm_apply]⟩

theorem Family.fiber (h : Family A u v K F) (τ : Outputs A R) :
    Nonempty (Path ≃ₜ {x : K // F x = τ}) := by
  obtain ⟨b,hb⟩ := h.product
  let f (p : Path) : {x : K // F x = τ} :=
    ⟨b.symm (τ, p), by rw [← hb, b.apply_symm_apply]⟩
  have hi : Function.Bijective f := by
    constructor
    · intro p q he
      exact congrArg Prod.snd (b.symm.injective (congrArg Subtype.val he))
    · intro x
      refine ⟨(b x.val).2, Subtype.ext (b.symm_apply_eq.mpr ?_)⟩
      exact Prod.ext ((hb x.val).trans x.property).symm rfl
  have hc : Continuous f :=
    (b.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hi) hc⟩

/-- A Cantor copy in the prescribed fiber avoiding any one specified point. -/
theorem Family.avoid (h : Family A u v K F) (τ : Outputs A R) (x : K) :
    ∃ g : Path → K, Continuous g ∧ Function.Injective g ∧ ∀ p, g p ≠ x ∧ F (g p) = τ := by
  obtain ⟨b,hb⟩ := h.product
  let bit := !((b x).2 0)
  let tail (p : Path) : Path := fun n => Nat.casesOn (motive := fun _ => Bool) n bit p
  have hc : Continuous tail := by
    refine continuous_pi fun n => ?_
    cases n with
    | zero => exact continuous_const
    | succ i => exact continuous_apply i
  refine ⟨fun p => b.symm (τ, tail p), b.symm.continuous.comp (continuous_const.prodMk hc), ?_, ?_⟩
  · intro p q he
    exact funext fun i => congrFun (congrArg Prod.snd (b.symm.injective he)) (i+1)
  · intro p
    refine ⟨fun he => ?_, by rw [← hb, b.apply_symm_apply]⟩
    have he' := congrFun (congrArg Prod.snd (b.symm_apply_eq.mp he)) 0
    simp [tail, bit] at he'

theorem two_le_output (τ : Outputs A R) (ρ : R) : 2 ≤ τ.val ρ := by
  obtain ⟨t, ht⟩ := exists_rate A (τ.property.1 ρ)
  rw [← ht, ← rate_one]
  exact rate_anti (cantorSet_subset_unitInterval t.property.1).2

end Projection

section Specialization

variable {A : Base} {K : Set ℝ} {F : K → Outputs A (Ratios m)}

abbrev IntegerFamily (A : Base) (m : ℕ) (K : Set ℝ) (F : K → Outputs A (Ratios m)) :=
  Family A upper lower K F

theorem IntegerFamily.expansion_nat (h : IntegerFamily A m K F) (x : K) :
    ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n ∧ a n ≤ m) ∧ series A.val (fun n => a n) = x.val := by
  obtain ⟨d,hd,hv⟩ := h.expansion x
  have hex (n : ℕ) : ∃ z : ℕ, (1 ≤ z ∧ z ≤ m) ∧ (z : ℚ) = d n := by
    obtain ⟨ρ,hρ⟩ := hv n
    obtain ⟨hle,hlt,_⟩ := ρ.property
    rcases hρ with hρ|hρ
    · exact ⟨ρ.val.1.val, by omega, hρ.symm⟩
    · exact ⟨ρ.val.2.val, by omega, hρ.symm⟩
  choose a ha using hex
  exact ⟨a, fun n => (ha n).1, by rw [funext (fun n => (ha n).2)]; exact hd⟩

private theorem pair_injective {x y : K} (hxy : x ≠ y) : Function.Injective ![x,y] := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy]

theorem IntegerFamily.single (h : IntegerFamily A m K F) (x : K) : exponent x.val = 2 := by
  have : Nonempty (Ratios m) := ⟨(F x).property.2.choose⟩
  have he := h.classify (fun _ : Fin 1 => x) (Function.injective_of_subsingleton _)
    (fun _ => 1) (by intro he; simpa using congrFun he 0)
  have hn (ρ : Ratios m) : lower ρ + (upper ρ - lower ρ) ≠ 0 :=
    by linarith [lower_pos ρ, lower_lt_upper ρ]
  simpa [combine, hn, ((lower_pos _).trans (lower_lt_upper _)).ne'] using he

theorem IntegerFamily.sum (h : IntegerFamily A m K F) {x y : K} (hxy : x ≠ y) :
    exponent (x.val + y.val) = 2 := by
  have : Nonempty (Ratios m) := ⟨(F x).property.2.choose⟩
  have he := h.classify ![x,y] (pair_injective hxy) (fun _ => 1)
    (by intro he; simpa using congrFun he 0)
  have hn (ρ : Ratios m) : lower ρ * 2 + (upper ρ - lower ρ) ≠ 0 :=
    by linarith [lower_pos ρ, lower_lt_upper ρ]
  norm_num [combine, Fin.sum_univ_two, hn] at he
  exact he

theorem IntegerFamily.difference (h : IntegerFamily A m K F) {x y : K} (hxy : x ≠ y) :
    exponent (x.val - y.val) = ⊤ := by
  have he := h.classify ![x,y] (pair_injective hxy) ![1,-1]
    (by intro he; simpa using congrFun he 0)
  norm_num [combine, Fin.sum_univ_two, sub_eq_add_neg] at he
  simpa [sub_eq_add_neg] using he

theorem IntegerFamily.ratio (h : IntegerFamily A m K F) {x y : K} (hxy : x ≠ y)
    (σ : Ratios m) :
    exponent ((upper σ : ℝ) * x.val - (lower σ : ℝ) * y.val) = (F y).val σ := by
  have he := h.classify ![x,y] (pair_injective hxy) ![upper σ,-lower σ]
    (by intro he; exact ((lower_pos σ).trans (lower_lt_upper σ)).ne' (congrFun he 0))
  have hs : upper σ - lower σ ≠ 0 := by linarith [lower_lt_upper σ]
  simp only [combine, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ite_eq_right hs, Rat.cast_neg, neg_mul, ← sub_eq_add_neg] at he
  rw [he]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun ρ => ?_
    split
    next hzero =>
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at hzero
        have hp := mul_pos (lower_pos ρ) (sub_pos.mpr (lower_lt_upper σ))
        have hq := mul_pos (sub_pos.mpr (lower_lt_upper ρ)) ((lower_pos σ).trans (lower_lt_upper σ))
        linarith
      · change lower ρ * (upper σ - lower σ) + (upper ρ - lower ρ) * -lower σ = 0 at hzero
        have heq : ρ = σ := ratio_injective ρ σ (by linarith)
        subst ρ
        exact le_rfl
    · exact two_le_output (F y) σ
  · refine le_iSup_of_le (1 : Fin 2) ?_
    refine le_iSup_of_le σ ?_
    change (F y).val σ ≤ if lower σ * (upper σ - lower σ) + (upper σ - lower σ) * -lower σ = 0 then (F y).val σ else 2
    rw [ite_eq_left (by ring)]

end Specialization

theorem integer_family (A : Base) {m : ℕ} (hm : 2 ≤ m) :
    ∃ K F, IntegerFamily A m K F := by
  have : Nonempty (Ratios m) := ⟨ratio21 hm⟩
  exact family_exists A upper lower lower_lt_upper lower_pos

/-- A single algebraically independent set for every reduced ratio in
the alphabet. Every rational linear form has the displayed exponent. -/
theorem joint_spectrum (A : Base) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (K : Set ℝ) (F : K → Outputs A (Ratios m)),
      Nonempty (Path ≃ₜ K) ∧
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun x : K => (x.val : ℂ)) ∧
      (∀ x : K, ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n ∧ a n ≤ m) ∧
        series A.val (fun n => a n) = x.val) ∧
      Continuous F ∧ Function.Surjective F ∧
      (∀ τ, Nonempty (Path ≃ₜ {x : K // F x = τ})) ∧
      (∃ b : K ≃ₜ Outputs A (Ratios m) × Path, ∀ x, (b x).1 = F x) ∧
      (∀ x : K, exponent x.val = 2) ∧
      (∀ x y : K, x ≠ y → exponent (x.val + y.val) = 2 ∧ exponent (x.val - y.val) = ⊤ ∧
        ∀ ρ, exponent ((upper ρ : ℝ) * x.val - (lower ρ : ℝ) * y.val) = (F y).val ρ) ∧
      (∀ {r : ℕ} (x : Fin r → K), Function.Injective x → ∀ c : Fin r → ℚ, c ≠ 0 →
        exponent (∑ i, (c i : ℝ) * (x i).val) = combine upper lower (fun i => (F (x i)).val) c) := by
  obtain ⟨K,F,h⟩ := integer_family A hm
  exact ⟨K,F,h.cantor,h.independent,h.expansion_nat,h.continuous,h.surjective,h.fiber,h.product,
    h.single,fun _ _ hxy => ⟨h.sum hxy,h.difference hxy,h.ratio hxy⟩,h.classify⟩

def ratio31 : Ratios 3 := ⟨(3,1), by decide⟩

def ratio32 : Ratios 3 := ⟨(3,2), by decide⟩

theorem three_ratios : ∀ ρ : Ratios 3, ρ = ratio21 (by decide) ∨ ρ = ratio31 ∨ ρ = ratio32 := by
  decide

abbrev Triple (A : Base) :=
  {t : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ // t.1 ∈ E A ∧ t.2.1 ∈ E A ∧ t.2.2 ∈ E A ∧
    (t.1 ≠ 2 ∨ t.2.1 ≠ 2 ∨ t.2.2 ≠ 2)}

def triple {A : Base} (τ : Outputs A (Ratios 3)) : Triple A :=
  ⟨(τ.val (ratio21 (by decide)), τ.val ratio31, τ.val ratio32),
    τ.property.1 _, τ.property.1 _, τ.property.1 _, by
      obtain ⟨ρ, hρ⟩ := τ.property.2
      rcases three_ratios ρ with rfl|rfl|rfl
      · exact .inl hρ
      · exact .inr (.inl hρ)
      · exact .inr (.inr hρ)⟩

theorem triple_bijective (A : Base) : Function.Bijective (triple (A := A)) := by
  constructor
  · intro τ υ he
    refine Subtype.ext (funext fun ρ => ?_)
    rcases three_ratios ρ with rfl|rfl|rfl
    · exact congrArg (fun t : Triple A => t.val.1) he
    · exact congrArg (fun t : Triple A => t.val.2.1) he
    · exact congrArg (fun t : Triple A => t.val.2.2) he
  · intro t
    let τ (ρ : Ratios 3) := if ρ = ratio21 (by decide) then t.val.1
      else if ρ = ratio31 then t.val.2.1 else t.val.2.2
    have h21 : τ (ratio21 (by decide)) = t.val.1 := by simp [τ]
    have h31 : τ ratio31 = t.val.2.1 := by simp [τ, show ratio31 ≠ ratio21 (by decide) by decide]
    have h32 : τ ratio32 = t.val.2.2 := by
      simp [τ, show ratio32 ≠ ratio21 (by decide) by decide, show ratio32 ≠ ratio31 by decide]
    obtain ⟨ha,hb,hc,hd⟩ := t.property
    have hm (ρ : Ratios 3) : τ ρ ∈ E A := by
      unfold τ
      split
      · exact ha
      split
      · exact hb
      · exact hc
    have hw : ∃ ρ, τ ρ ≠ 2 := by
      rcases hd with h|h|h
      · exact ⟨ratio21 (by decide), by rwa [h21]⟩
      · exact ⟨ratio31, by rwa [h31]⟩
      · exact ⟨ratio32, by rwa [h32]⟩
    exact ⟨⟨τ,hm,hw⟩, Subtype.ext (Prod.ext h21 (Prod.ext h31 h32))⟩

def tripleHomeo (A : Base) : Outputs A (Ratios 3) ≃ₜ Triple A := by
  have : CompactSpace (Outputs A (Ratios 3)) := (profileHomeo A).compactSpace
  have hc (ρ : Ratios 3) : Continuous fun τ : Outputs A (Ratios 3) => τ.val ρ :=
    (continuous_apply ρ).comp continuous_subtype_val
  have ht : Continuous (triple (A := A)) :=
    ((hc _).prodMk ((hc _).prodMk (hc _))).subtype_mk fun τ => (triple τ).property
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective triple (triple_bijective A)) ht

theorem IntegerFamily.triple_law {A : Base} {K : Set ℝ} {F : K → Outputs A (Ratios 3)}
    (h : IntegerFamily A 3 K F) {x y : K} (hxy : x ≠ y) :
    (exponent (2*x.val - y.val), exponent (3*x.val - y.val), exponent (3*x.val - 2*y.val)) =
      (triple (F y)).val := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have he := h.ratio hxy (ratio21 (by decide))
    rw [show upper (ratio21 (m := 3) (by decide)) = 2 by rfl,
      show lower (ratio21 (m := 3) (by decide)) = 1 by rfl] at he
    norm_num at he
    exact he
  · have he := h.ratio hxy ratio31
    rw [show upper ratio31 = 3 by rfl, show lower ratio31 = 1 by rfl] at he
    norm_num at he
    exact he
  · have he := h.ratio hxy ratio32
    rw [show upper ratio32 = 3 by rfl, show lower ratio32 = 2 by rfl] at he
    norm_num at he
    exact he

/-- For three letters the three coordinates are precisely the listed
linear forms. Prescribing the first two permits a Cantor copy avoiding
any chosen point, even when both prescribed exponents are two. -/
theorem three_letters (A : Base) :
    ∃ (K : Set ℝ) (G : K → Triple A),
      Nonempty (Path ≃ₜ K) ∧
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun x : K => (x.val : ℂ)) ∧
      (∀ x : K, ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n ∧ a n ≤ 3) ∧
        series A.val (fun n => a n) = x.val) ∧
      Continuous G ∧ Function.Surjective G ∧
      (∀ t, Nonempty (Path ≃ₜ {x : K // G x = t})) ∧
      (∀ x : K, exponent x.val = 2) ∧
      (∀ x y : K, x ≠ y → exponent (x.val + y.val) = 2 ∧ exponent (x.val - y.val) = ⊤ ∧
        (exponent (2*x.val - y.val), exponent (3*x.val - y.val), exponent (3*x.val - 2*y.val)) =
          (G y).val) ∧
      (∀ x : K, ∀ a ∈ E A, ∀ b ∈ E A, ∃ g : Path → K, Continuous g ∧ Function.Injective g ∧
        ∀ p, g p ≠ x ∧ exponent (2*x.val - (g p).val) = a ∧ exponent (3*x.val - (g p).val) = b) := by
  obtain ⟨K,F,h⟩ := integer_family A (by decide : 2 ≤ 3)
  let e := tripleHomeo A
  refine ⟨K,e ∘ F,h.cantor,h.independent,h.expansion_nat,e.continuous.comp h.continuous,
    e.surjective.comp h.surjective,?_,h.single,fun _ _ hxy =>
      ⟨h.sum hxy,h.difference hxy,h.triple_law hxy⟩,?_⟩
  · intro t
    obtain ⟨g⟩ := h.fiber (e.symm t)
    exact ⟨g.trans ((Homeomorph.refl K).subtype (fun x => by
      change F x = e.symm t ↔ e (F x) = t
      exact e.eq_symm_apply))⟩
  · intro x a ha b hb
    let t : Triple A := ⟨(a,b,⊤), ha, hb, Or.inl rfl, Or.inr (Or.inr ENNReal.top_ne_ofNat)⟩
    obtain ⟨g,hc,hi,hg⟩ := h.avoid (e.symm t) x
    refine ⟨g,hc,hi,fun p => ⟨(hg p).1, ?_⟩⟩
    have ht := h.triple_law (hg p).1.symm
    have he : triple (F (g p)) = t := (congrArg e (hg p).2).trans (e.apply_symm_apply t)
    rw [he] at ht
    exact ⟨congrArg Prod.fst ht, congrArg (fun q => q.2.1) ht⟩

end CantorSpectrum.Joint
