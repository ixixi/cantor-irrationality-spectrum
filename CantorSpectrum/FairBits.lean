module

public import CantorSpectrum.Metric
public import Mathlib.Probability.ProductMeasure

/-! Fair bits, the exact cost of a finite prefix test and nonempty windows. -/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ENNReal

namespace CantorSpectrum.Random

open Windows

noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure coin := by
  constructor
  simpa [coin, div_eq_mul_inv] using ENNReal.add_halves 1

theorem coin_bit (v : Bool) : coin {v} = (2 : ℝ≥0∞)⁻¹ := by
  cases v <;> simp [coin]

noncomputable def fairBits : Measure Path :=
  Measure.infinitePi fun _ : ℕ => coin

instance : IsProbabilityMeasure fairBits := by
  unfold fairBits
  infer_instance

/-- Required digits at arbitrary distinct places, including intervals inside a block. -/
theorem fairBits_on (s : Finset ℕ) (v : Path) :
    fairBits {b | ∀ i ∈ s, b i = v i} = ((2 : ℝ≥0∞)^s.card)⁻¹ := by
  change fairBits (Set.pi (s : Set ℕ) (fun i => {v i})) = _
  rw [fairBits, Measure.infinitePi_pi _ (by intros; exact measurableSet_singleton _)]
  simp [coin_bit, ENNReal.inv_pow]

def takeBits (L : ℕ) (b : Path) (i : Fin L) : Bool := b i.val

theorem fairBits_prefix (L : ℕ) (v : Fin L → Bool) :
    fairBits {b | takeBits L b = v} = ((2 : ℝ≥0∞)^L)⁻¹ := by
  let w : Path := fun i => if h : i < L then v ⟨i,h⟩ else false
  have he : {b | takeBits L b = v} = {b : Path | ∀ i ∈ range L, b i = w i} := by
    ext b
    simp only [Set.mem_ofPred_eq, mem_range, funext_iff]
    constructor
    · intro h i hi
      simpa [w, hi, takeBits] using h ⟨i,hi⟩
    · intro h i
      simpa [w, takeBits] using h i.val i.isLt
  rw [he, fairBits_on, card_range]

/-- An event determined by its first L bits is a disjoint union of cylinders. -/
theorem fairBits_count {L : ℕ} {E : Set Path}
    (h : ∀ b b', takeBits L b = takeBits L b' → (b ∈ E ↔ b' ∈ E)) :
    fairBits E = (takeBits L '' E).ncard * ((2 : ℝ≥0∞)^L)⁻¹ := by
  classical
  let s := (Set.toFinite (takeBits L '' E)).toFinset
  have he : E = ⋃ v ∈ s, (takeBits L) ⁻¹' {v} := by
    ext b
    rw [Set.mem_iUnion₂]
    constructor
    · intro hb
      exact ⟨takeBits L b, (Set.toFinite _).mem_toFinset.mpr ⟨b,hb,rfl⟩, rfl⟩
    · rintro ⟨v,hv,heq⟩
      obtain ⟨b',hb',he'⟩ := (Set.toFinite _).mem_toFinset.mp hv
      exact (h b' b (he'.trans (Eq.symm heq))).mp hb'
  have hm : Measurable (takeBits L) := Measurable.of_eval fun i : Fin L => measurable_pi_apply i.val
  calc
    _ = ∑ v ∈ s, fairBits ((takeBits L) ⁻¹' {v}) := by
      rw [he, measure_biUnion_finset (Set.pairwiseDisjoint_fiber _ _)
        (fun v _ => hm (measurableSet_singleton v))]
    _ = _ := by
      change (∑ v ∈ s, fairBits {b | takeBits L b = v}) = _
      simp only [fairBits_prefix, sum_const, nsmul_eq_mul]
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

variable {τ : ℝ} {N r : ℕ} {e : Listing}

theorem badPrefix_probability (c : Fin r → ℤ) (cut : Option ℕ) (ε : ℚ) (m : ℕ) :
    let L := ⌈(target τ cut + ε) * m⌉₊
    fairBits (badPrefix τ N e c cut ε m) =
      (takeBits L '' badPrefix τ N e c cut ε m).ncard * ((2 : ℝ≥0∞)^L)⁻¹ := by
  intro L
  apply fairBits_count
  intro b b' h
  exact badPrefix_congr fun i hi => congrFun h ⟨i, hi⟩

/-- Almost surely, every sufficiently late window contains a one. This is the
nonvanishing of the block increment used to take differences in Proposition 3.1. -/
theorem ae_window_hit (hτ : 2 ≤ τ) (hN : τ + 2 < N) :
    ∀ᵐ b ∂fairBits, ∀ᶠ t in atTop, ∃ i, Active τ N t i ∧ b i = true := by
  let s := fun t => Ico (start N t) (stop τ N t)
  let E := fun t => {b : Path | ∀ i ∈ s t, b i = false}
  have hm (t : ℕ) : fairBits (E t) ≤ (2⁻¹ : ℝ≥0∞)^t := by
    have hn : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
    have hl : 2 * start N t ≤ stop τ N t := by
      apply Nat.le_floor
      push_cast
      exact mul_le_mul_of_nonneg_right hτ (by positivity)
    have ht : t ≤ start N t := (increasing hn).id_le t
    rw [show fairBits (E t) = _ from fairBits_on (s t) (fun _ => false), ENNReal.inv_pow]
    apply pow_le_pow_of_le_one (by positivity) (by norm_num)
    simp only [s, Nat.card_Ico]
    omega
  have hs : ∑' t, fairBits (E t) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num) (ENNReal.tsum_le_tsum hm)
  filter_upwards [ae_eventually_notMem hs] with b hb
  filter_upwards [hb] with t ht
  by_contra! h
  apply ht
  intro i hi
  simpa using h i (mem_Ico.mp hi)

noncomputable def increment (τ : ℝ) (N : ℕ) (b : Path) (t : ℕ) : ℝ :=
  ∑ i ∈ Ico (start N t) (stop τ N t), if b i then (1 : ℝ) / 2 ^ (i + 1) else 0

theorem ae_increment_pos (hτ : 2 ≤ τ) (hN : τ + 2 < N) :
    ∀ᵐ b ∂fairBits, ∀ᶠ t in atTop, 0 < increment τ N b t := by
  filter_upwards [ae_window_hit hτ hN] with b hb
  filter_upwards [hb] with t ht
  obtain ⟨i,hi,he⟩ := ht
  apply sum_pos'
  · intro j _
    split <;> positivity
  · exact ⟨i, mem_Ico.mpr hi, by rw [ite_eq_left he]; positivity⟩

/-- Summability of probabilities is equivalent to summability of the finite proportions. -/
theorem summableTests_iff :
    SummableTests fairBits τ N e ↔
      ∀ (r : ℕ) (c : Fin r → ℤ), (∑ i, c i) ≠ 0 → ∀ (cut : Option ℕ) (ε : ℚ), 0 < ε →
        (∑' m : ℕ, let L := ⌈(target τ cut + ε) * m⌉₊
                   (takeBits L '' badPrefix τ N e c cut ε m).ncard * ((2 : ℝ≥0∞)^L)⁻¹) ≠ ∞ := by
  simp only [SummableTests, badPrefix_probability]

end CantorSpectrum.Random
