module

public import CantorSpectrum.FloorLower
public import ReciprocalFloorSeries.Sparse

/-! Algebraic independence of differences with a fixed base point. The
general conclusions for the original points have separate finite inputs. -/

@[expose] public section
noncomputable section

open Filter Finset
open ReciprocalFloorSeries.Family (Detects PrefixEstimate)
open ReciprocalFloorSeries.Window (Separation)

namespace CantorSpectrum

variable {A : ℚ} {r : ℕ}

private theorem subtract_series (hA : 1 < A) (e : Listing) (w y : Path) :
    series A (fun n => sign (Flip e n w) - sign (Flip e n y)) =
      point A e w - point A e y := by
  have h (z : Path) : Summable fun n => (sign (Flip e n z) : ℝ) * weight A n := by
    apply Summable.of_norm
    simp_rw [term_norm]
    exact weight_summable hA
  simp only [point, series, Rat.cast_sub, sub_mul]
  exact (h w).tsum_sub (h y)

/-- The common sign cancels away from the markers. A flip of one of
the selected paths, leaving the reference path alone, detects its coordinate. -/
theorem floor_differences_finite (hA : 1 < A) (e : Listing) {x : Fin r → Path}
    (hx : Function.Injective x) {y : Path} (hy : y ∉ Set.range x) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => ((point A e (x i) - point A e y : ℝ) : ℂ)) := by
  let u : Fin (r+1) → Path := Fin.cons y x
  have hu : Function.Injective u := Fin.cons_injective_iff.mpr ⟨hy,hx⟩
  let f (p : Fin (r+1) → Prop) (i : Fin r) := sign (p i.succ) - sign (p 0)
  let a (n : ℕ) := f (row e u n)
  have hf : (Set.range a).Finite :=
    (Set.finite_range f).subset (by rintro _ ⟨n,rfl⟩; exact ⟨row e u n,rfl⟩)
  have hd : Detects a := by
    intro c hc
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    refine (flip_frequent e hu i.succ).mono fun n hn => ?_
    rw [sum_eq_single i]
    · norm_num [a, f, sign, hn, (Fin.succ_ne_zero i).symm, show c i ≠ 0 from hi]
    · intro j _ hj
      simp [a, f, sign, hn, (Fin.succ_ne_zero i).symm, hj]
    · simp
  have hs : ReciprocalFloorSeries.Family.Sparse a := by
    have hm (n : ℕ) (hn : a n ≠ 0) : n ∈ Set.range marker := by
      by_contra h
      apply hn
      funext i
      simp [a, f, sign, row_plain e u h]
    intro L
    obtain ⟨N,hN⟩ := eventually_atTop.mp (marker_sparse L)
    filter_upwards [eventually_ge_atTop N] with n hn hne j hj
    by_contra h
    exact hN _ (by omega : N ≤ n+1+j) (hm _ h) n (by omega) (by omega) (hm n hne)
  have hi := ReciprocalFloorSeries.Family.independent_sparse
    (by exact_mod_cast hA : (1:ℝ) < A) hf hd hs
  have he (i : Fin r) : ReciprocalFloorSeries.Family.sums (A : ℝ) a i =
      point A e (x i) - point A e y := by
    change series A (fun n => sign (Flip e n (u i.succ)) - sign (Flip e n (u 0))) = _
    simp only [u, Fin.cons_succ, Fin.cons_zero, subtract_series hA]
  simpa only [he] using hi

/-- Fixing any path gives an algebraically independent family of differences
indexed by all the other paths. This also holds at integer bases. -/
theorem floor_differences_independent (hA : 1 < A) (e : Listing) (y : Path) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun w : {w : Path // w ≠ y} => ((point A e w.val - point A e y : ℝ) : ℂ)) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  let := hs.fintype
  let f := Fintype.equivFin s
  let x : Fin (Fintype.card s) → Path := fun i => (f.symm i).val.val
  have hx : Function.Injective x :=
    Subtype.val_injective.comp (Subtype.val_injective.comp f.symm.injective)
  have hy : y ∉ Set.range x := by
    rintro ⟨i,hi⟩
    exact (f.symm i).val.property hi
  have hi := floor_differences_finite hA e hx hy
  simpa only [Function.comp_def, x, Equiv.symm_apply_apply] using hi.comp f f.injective

theorem B6_of_separation (hA : 1 < A) (hw : Separation A) : B6 A := by
  intro a hf _ ha
  rw [exponent_eq]
  exact (ReciprocalFloorSeries.exponent_eq_of_separation
    (by exact_mod_cast hA : (1:ℝ) < A) hw hf ha).trans
      (ReciprocalFloorSeries.growth_eq_subsequence ha).symm

theorem B2_of_prefix_estimate (hA : 1 < A) (hp : PrefixEstimate A) : B2 A := by
  intro r p hc
  let f (v : Fin r → Prop) (i : Fin r) := sign (v i)
  let a (n : ℕ) := f (p n)
  have hf : (Set.range a).Finite :=
    (Set.finite_range f).subset (by rintro _ ⟨n,rfl⟩; exact ⟨p n,rfl⟩)
  have hd : Detects a := by
    intro c h
    refine (hc c h).mono fun n hn => ?_
    have he : ∑ i, c i * a n i = signed c (p n) := by
      apply sum_congr rfl
      intro i _
      simp [a, f, sign, mul_ite]
    rwa [he]
  exact ReciprocalFloorSeries.Family.independent_of_prefix
    (by exact_mod_cast hA : (1:ℝ) < A) hp hf hd

theorem explicit_of_finite_estimates (A : Base) (e : Listing)
    (hw : Separation A.val) (hp : PrefixEstimate A.val) :
    Spectrum 6 (Set.range (point A.val e)) :=
  explicit_cantor A e (B2_of_prefix_estimate A.property.1 hp) (B6_of_separation A.property.1 hw)

end CantorSpectrum
