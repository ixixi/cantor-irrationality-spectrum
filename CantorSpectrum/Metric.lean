module

public import CantorSpectrum.Assembly
public import CantorSpectrum.Uniform
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Filter

/-! A reduction of the random construction to two estimates. Each exceptional event
uses a single finite prefix of the bits, uniformly over all tuples of paths. -/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ENNReal

namespace CantorSpectrum.Random

variable {τ : ℝ} {N r : ℕ} {e : Listing}

private theorem round_bound {v : ℝ} (hv : 0 ≤ v) :
    (2 : ℝ) ^ (-v) ≤ 2 / (2 : ℝ) ^ ⌈v⌉₊ := by
  rw [Real.rpow_neg (by norm_num), ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.ceil_lt_add_one hv).le
  rw [Real.rpow_natCast, Real.rpow_add_one (by norm_num)] at h
  linarith

/-- With no cutoff test at τ. With a cutoff J test at 2, restricting
to patterns with no zero blocks from block J through the observed digits. -/
def target (τ : ℝ) : Option ℕ → ℝ
  | none => τ
  | some _ => 2

def badPrefix (τ : ℝ) (N : ℕ) (e : Listing) (c : Fin r → ℤ) (cut : Option ℕ)
    (ε : ℚ) (m : ℕ) : Set Path :=
  let L := ⌈(target τ cut + ε) * m⌉₊
  {b | ∃ (x : Fin r → Path) (q : ℚ), 2 ^ m ≤ q.den ∧ q.den < 2 ^ (m+1) ∧
    (∀ J, cut = some J → ∀ t ≥ J, Windows.start N t < L →
      signed (fun i => (c i : ℚ)) (Hits e x t) ≠ 0) ∧
    |(∑ i ∈ range L, (combined e b x c τ N i : ℝ) / 2 ^ (i+1)) - q| ≤
      ((∑ j, |(c j : ℝ)|) + 2) / 2 ^ L}

/-- A last, possibly incomplete block never calls for bits beyond the cutoff. -/
theorem badPrefix_congr {c : Fin r → ℤ} {cut : Option ℕ} {ε : ℚ} {m : ℕ} {b b' : Path}
    (h : ∀ i < ⌈(target τ cut + ε) * m⌉₊, b i = b' i) :
    b ∈ badPrefix τ N e c cut ε m ↔ b' ∈ badPrefix τ N e c cut ε m := by
  have he (x : Fin r → Path) :
      (∑ i ∈ range ⌈(target τ cut + ε) * m⌉₊, (combined e b x c τ N i : ℝ) / 2 ^ (i+1)) =
      ∑ i ∈ range ⌈(target τ cut + ε) * m⌉₊, (combined e b' x c τ N i : ℝ) / 2 ^ (i+1) := by
    apply sum_congr rfl
    intro i hi
    simp only [combined, digit, h i (mem_range.mp hi)]
  simp only [badPrefix, Set.mem_ofPred_eq, he]

/-- A union bound over the finite set of excluded bit strings.
Outer measure suffices even when membership was defined using all paths. -/
theorem prefix_measure_le (μ : Measure Path) (L : ℕ) (E : Set Path)
    (fair : ∀ v : Fin L → Bool, μ {b : Path | (fun i : Fin L => b i.val) = v} =
      ((2 : ℝ≥0∞)^L)⁻¹) :
    μ E ≤ ((fun b : Path => fun i : Fin L => b i.val) '' E).ncard * ((2 : ℝ≥0∞)^L)⁻¹ := by
  classical
  let f := fun b : Path => fun i : Fin L => b i.val
  let s := (Set.toFinite (f '' E)).toFinset
  have h : E ⊆ ⋃ v ∈ s, {b : Path | f b = v} := by
    intro b hb
    exact Set.mem_iUnion₂.mpr ⟨f b, (Set.toFinite _).mem_toFinset.mpr ⟨b, hb, rfl⟩, rfl⟩
  refine (measure_mono h).trans ((measure_biUnion_finset_le _ _).trans ?_)
  change (∑ v ∈ s, μ {b : Path | (fun i : Fin L => b i.val) = v}) ≤ _
  simp only [fair, sum_const, nsmul_eq_mul]
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

theorem avoid_of_prefixes (hτ : 2 ≤ τ) {b : Path} {c : Fin r → ℤ} {cut : Option ℕ}
    (h : ∀ ε : ℚ, 0 < ε → ∀ᶠ m in atTop, b ∉ badPrefix τ N e c cut ε m)
    (x : Fin r → Path)
    (hc : ∀ J, cut = some J → ∀ t ≥ J, signed (fun i => (c i : ℚ)) (Hits e x t) ≠ 0) :
    Avoid (target τ cut) (∑ i, (c i : ℝ) * point τ N e b (x i)) := by
  rw [← combined_eq]
  intro ε hε
  filter_upwards [h ε hε] with m hm q hq hq'
  by_contra! he
  apply hm
  refine ⟨x, q, hq, hq', fun J hJ t ht _ => hc J hJ t ht, ?_⟩
  have hs : 0 ≤ target τ cut := by cases cut <;> simp [target]; linarith
  have hv : 0 ≤ (target τ cut + ε) * m := by positivity
  have hb := binary_error (combined_bound e b x c τ N) ⌈(target τ cut + ε) * m⌉₊
  rw [abs_sub_comm] at hb
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add hb (he.le.trans (round_bound hv)))

/-- A summability test on the finite prefix events, indexed by countable data only. -/
def SummableTests (μ : Measure Path) (τ : ℝ) (N : ℕ) (e : Listing) : Prop :=
  ∀ (r : ℕ) (c : Fin r → ℤ), (∑ i, c i) ≠ 0 → ∀ (cut : Option ℕ) (ε : ℚ), 0 < ε →
    ∑' m, μ (badPrefix τ N e c cut ε m) ≠ ∞

/-- For fair bits the analytic test reduces to the cardinalities of finite sets. -/
theorem SummableTests.of_counts {μ : Measure Path}
    (fair : ∀ L (v : Fin L → Bool), μ {b : Path | (fun i : Fin L => b i.val) = v} =
      ((2 : ℝ≥0∞)^L)⁻¹)
    (hs : ∀ (r : ℕ) (c : Fin r → ℤ), (∑ i, c i) ≠ 0 → ∀ (cut : Option ℕ) (ε : ℚ), 0 < ε →
      (∑' m : ℕ, let L := ⌈(target τ cut + ε) * m⌉₊
                 ((fun b : Path => fun i : Fin L => b i.val) '' badPrefix τ N e c cut ε m).ncard *
                   ((2 : ℝ≥0∞)^L)⁻¹) ≠ ∞) :
    SummableTests μ τ N e := by
  intro r c hc cut ε hε
  refine ne_top_of_le_ne_top (hs r c hc cut ε hε) (ENNReal.tsum_le_tsum fun m => ?_)
  exact prefix_measure_le μ _ _ (fair _)

theorem ae_upper {μ : Measure Path} (hτ : 2 ≤ τ) (hs : SummableTests μ τ N e) :
    ∀ᵐ b ∂μ, UpperEstimates τ e (point τ N e b) := by
  have h : ∀ᵐ b ∂μ, ∀ (r : ℕ) (c : Fin r → ℤ), (∑ i, c i) ≠ 0 →
      ∀ (cut : Option ℕ) (ε : ℚ), 0 < ε → ∀ᶠ m in atTop, b ∉ badPrefix τ N e c cut ε m := by
    refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr fun hc =>
      ae_all_iff.mpr fun cut => ae_all_iff.mpr fun ε => ae_all_iff.mpr fun hε => ?_
    exact ae_eventually_notMem (hs r c hc cut ε hε)
  filter_upwards [h] with b hb r x c hc
  constructor
  · exact avoid_of_prefixes hτ (hb r c hc none) x (by simp)
  · intro hf
    obtain ⟨J, hJ⟩ := eventually_atTop.mp hf
    exact avoid_of_prefixes hτ (hb r c hc (some J)) x (by simpa using hJ)

theorem exists_of_estimates (hτ : 2 ≤ τ) (hN : τ + 2 < N) {μ : Measure Path} [NeZero μ]
    (hi : ∀ᵐ b ∂μ, AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun w => (point τ N e b w : ℂ)))
    (hs : SummableTests μ τ N e) : ∃ K : Set ℝ, Spectrum (ENNReal.ofReal τ) K := by
  obtain ⟨b, hb, hu⟩ := (hi.and (ae_upper hτ hs)).exists
  exact ⟨_, spectrum hτ hN e b hb hu⟩

end CantorSpectrum.Random
