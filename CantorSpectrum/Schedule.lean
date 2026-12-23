module

public import CantorSpectrum.Prefix
public import CantorSpectrum.Ratios

/-! Sparse sign changes and the complete trichotomy for the weight ratios. -/

@[expose] public section

open Filter Finset
open scoped ENNReal

namespace CantorSpectrum

/-- Stage n in Lean is j = n + 1 in the floor series. -/
def marker (t : ℕ) : ℕ := 2 ^ (t + 1) - 1

theorem marker_succ (t : ℕ) : marker t + 1 = 2 ^ (t + 1) :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

theorem marker_strict : StrictMono marker := by
  intro s t h
  have h' : (2 : ℕ) ^ (s+1) < 2 ^ (t+1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [← marker_succ, ← marker_succ] at h'
  omega

theorem marker_sparse : Sparse (fun n => n ∈ Set.range marker) := by
  intro k
  filter_upwards [eventually_gt_atTop (2 * k)] with n hn h i hi hik h'
  obtain ⟨t, rfl⟩ := h
  obtain ⟨s, rfl⟩ := h'
  have hst : s < t := marker_strict.lt_iff_lt.mp hi
  have hle := marker_strict.monotone (show s + 1 ≤ t from hst)
  have he : marker (s + 1) + 1 = (marker s + 1) * 2 := by
    rw [marker_succ, marker_succ, pow_succ]
  omega

def Flip (e : Listing) (n : ℕ) (w : Path) : Prop :=
  ∃ t, marker t = n ∧ Matches (e t) w

variable {r : ℕ} {x : Fin r → Path} {c : Fin r → ℚ}

def row (e : Listing) (x : Fin r → Path) (n : ℕ) (i : Fin r) : Prop :=
  Flip e n (x i)

theorem row_marker (e : Listing) (x : Fin r → Path) (t : ℕ) :
    row e x (marker t) = Hits e x t := by
  funext i
  simp [row, Flip, marker_strict.injective.eq_iff, Hits]

theorem row_plain (e : Listing) (x : Fin r → Path) {n : ℕ} (hn : n ∉ Set.range marker) :
    ∀ i, ¬row e x n i := by
  rintro i ⟨t, ht, _⟩
  exact hn ⟨t, ht⟩

theorem plain_frequent (e : Listing) (x : Fin r → Path) :
    ∃ᶠ n in atTop, ∀ i, ¬row e x n i := by
  apply frequently_atTop.mpr
  intro m
  obtain ⟨t, hmt, ht⟩ := ((marker_strict.tendsto_atTop.eventually
    ((eventually_ge_atTop m).and marker_sparse.next))).exists
  exact ⟨marker t + 1, by omega, row_plain e x (ht ⟨t, rfl⟩)⟩

theorem flip_frequent (e : Listing) (hx : Function.Injective x) (i : Fin r) :
    ∃ᶠ n in atTop, ∀ j, row e x n j ↔ j = i :=
  marker_strict.tendsto_atTop.frequently ((single_hits e hx i).mono fun t ht => by
    rw [row_marker]; exact ht)

theorem row_dichotomy (e : Listing) (hx : Function.Injective x) :
    ∀ᶠ n in atTop, (∀ i, ¬row e x n i) ∨ ∃ i, ∀ j, row e x n j ↔ j = i := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_unique e hx)
  filter_upwards [eventually_ge_atTop (marker m)] with n hn
  by_cases hp : n ∈ Set.range marker
  · obtain ⟨t, rfl⟩ := hp
    rw [row_marker]
    by_cases h : ∃ i, Hits e x t i
    · obtain ⟨i, hi⟩ := h
      exact .inr ⟨i, fun j => ⟨fun hj => hm t (marker_strict.le_iff_le.mp hn) j i hj hi,
        fun h => h.symm ▸ hi⟩⟩
    · exact .inl (not_exists.mp h)
  · exact .inl (row_plain e x hp)

noncomputable def coeff (e : Listing) (x : Fin r → Path) (c : Fin r → ℚ) (n : ℕ) : ℚ :=
  signed c (row e x n)

/-- No nonzero rational vector annihilates the recurrent sign rows. -/
theorem coeff_frequent (e : Listing) (hx : Function.Injective x) (hc : c ≠ 0) :
    ∃ᶠ n in atTop, coeff e x c n ≠ 0 := by
  by_cases hs : (∑ i, c i) = 0
  · obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    exact (flip_frequent e hx i).mono fun n hn => by
      rw [coeff, signed_single c hn, hs]
      simpa using hi
  · exact (plain_frequent e x).mono fun n hn => by rw [coeff, signed_plain c hn]; exact hs

theorem omitted_iff (e : Listing) (hx : Function.Injective x) (hs : (∑ i, c i) ≠ 0) :
    (∃ᶠ n in atTop, coeff e x c n = 0) ↔ ∃ i, 2 * c i = ∑ j, c j := by
  constructor
  · intro h
    obtain ⟨n, hr, hn⟩ := ((row_dichotomy e hx).and_frequently h).exists
    unfold coeff at hn
    rcases hr with hr | ⟨i, hr⟩
    · exact (hs ((signed_plain c hr).symm.trans hn)).elim
    · exact ⟨i, (sub_eq_zero.mp ((signed_single c hr).symm.trans hn)).symm⟩
  · rintro ⟨i, hi⟩
    exact (flip_frequent e hx i).mono fun _ h => (signed_single c h).trans (sub_eq_zero.mpr hi.symm)

open Classical in
noncomputable def prediction (τ : ℝ≥0∞) (c : Fin r → ℚ) : ℝ≥0∞ :=
  if (∑ j, c j) = 0 then ∞ else if ∃ i, 2 * c i = ∑ j, c j then τ else 2

/-- A computation independent of any Diophantine input. -/
theorem growth_coeff (e : Listing) (hx : Function.Injective x) (hc : c ≠ 0) :
    growth (coeff e x c) = prediction 6 c := by
  have plain : ∀ n, n ∉ Set.range marker → coeff e x c n = ∑ i, c i :=
    fun _ hn => signed_plain c (row_plain e x hn)
  unfold prediction
  split
  · next hs =>
    exact growth_sparse (marker_sparse.mono fun n h => by
      by_contra hn
      exact h ((plain n hn).trans hs)) (coeff_frequent e hx hc)
  · next hs =>
    split
    · next h =>
      exact growth_isolated (marker_sparse.mono fun n hz => by
        by_contra hn
        exact hs ((plain n hn).symm.trans hz)) ((omitted_iff e hx hs).mpr h)
    · next h => exact growth_full (not_frequently.mp (mt (omitted_iff e hx hs).mp h))

end CantorSpectrum
