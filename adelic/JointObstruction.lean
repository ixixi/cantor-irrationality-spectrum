module

public import JointRatios
public import FloorAdelic.Criterion

/-! A positive integer alphabet forces at least one large exponent on
each independent pair, allowing either orientation. -/

@[expose] public section
noncomputable section

namespace CantorSpectrum.Joint
open Filter
open scoped ENNReal Classical

variable {m : ℕ} {A : ℚ} {a b : ℕ → ℕ} {x y : ℝ}

private theorem finite_pairs {α : Type} (ha : ∀ n, 1 ≤ a n ∧ a n ≤ m)
    (hb : ∀ n, 1 ≤ b n ∧ b n ≤ m) (f : ℕ → ℕ → α) :
    (Set.range fun n => f (a n) (b n)).Finite := by
  refine (Set.finite_range (fun p : Fin (m+1) × Fin (m+1) => f p.1.val p.2.val)).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨(⟨_, Nat.lt_succ_of_le (ha n).2⟩, ⟨_, Nat.lt_succ_of_le (hb n).2⟩),rfl⟩

private theorem pair_detects (hA : 1 < A) (ha : ∀ n, 1 ≤ a n ∧ a n ≤ m)
    (hb : ∀ n, 1 ≤ b n ∧ b n ≤ m)
    (hx : series A (fun n => a n) = x) (hy : series A (fun n => b n) = y)
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) ![(x:ℂ), (y:ℂ)])
    (u v : ℚ) (hu : u ≠ 0) :
    ∃ᶠ n in atTop, u * a n - v * b n ≠ 0 := by
  let d (n : ℕ) : Fin 2 → ℚ := ![a n, b n]
  have hf : (Set.range d).Finite := finite_pairs ha hb (fun i j => ![(i:ℚ), (j:ℚ)])
  have he : (fun i => (ReciprocalFloorSeries.Family.sums A d i : ℂ)) = ![(x:ℂ), (y:ℂ)] := by
    funext i
    fin_cases i
    · exact congrArg Complex.ofReal hx
    · exact congrArg Complex.ofReal hy
  have hd := FloorAdelic.detects_of_independent (by exact_mod_cast hA : (1:ℝ) < A) hf
    (by rw [he]; exact hi)
  have hc : (![u,-v] : Fin 2 → ℚ) ≠ 0 := by intro h; exact hu (congrFun h 0)
  simpa only [Fin.sum_univ_two,d,Matrix.cons_val_zero,Matrix.cons_val_one,
    neg_mul,sub_eq_add_neg] using hd ![u,-v] hc

private theorem summable_letters (hA : 1 < A) (ha : ∀ n, 1 ≤ a n ∧ a n ≤ m) :
    Summable fun n => ((a n : ℚ) : ℝ) * weight A n := by
  apply Summable.of_norm_bounded ((weight_summable hA).mul_left (m:ℝ))
  intro n
  have hw : 0 ≤ weight A n := by unfold weight; positivity
  rw [Real.norm_eq_abs, Rat.cast_natCast, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ha n).2) hw

private theorem six_of_cancellation (hA : 1 < A) (ha : ∀ n, 1 ≤ a n ∧ a n ≤ m)
    (hb : ∀ n, 1 ≤ b n ∧ b n ≤ m)
    (hx : series A (fun n => a n) = x) (hy : series A (fun n => b n) = y)
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) ![(x:ℂ), (y:ℂ)])
    (u v : ℚ) (hu : u ≠ 0) (hz : ∃ᶠ n in atTop, u * a n - v * b n = 0) :
    6 ≤ exponent ((u:ℝ) * x - (v:ℝ) * y) := by
  let c := fun n => u * a n - v * b n
  have hf : (Set.range c).Finite := finite_pairs ha hb (fun i j => u * i - v * j)
  have hn := pair_detects hA ha hb hx hy hi u v hu
  have hnc : ¬ FloorAdelic.Covered c 1 := by
    intro hc
    obtain ⟨n,hz',j,hj,hj',hne⟩ := (hz.and_eventually hc).exists
    exact hne (by rw [show j = n by omega]; exact hz')
  have h6 : 6 ≤ growth c := by
    have hg := FloorAdelic.growth_ge_of_not_covered hn hnc
    norm_num at hg
    exact hg
  have hs : series A c = (u:ℝ) * x - (v:ℝ) * y := by
    rw [← hx,← hy]
    simp only [series,c,Rat.cast_sub,Rat.cast_mul,sub_mul,mul_assoc]
    rw [Summable.tsum_sub ((summable_letters hA ha).mul_left _)
      ((summable_letters hA hb).mul_left _),tsum_mul_left,tsum_mul_left]
  rw [← hs]
  exact h6.trans (floor_series_lower hA hf hn).2

private theorem reduced_pair {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ m) :
    ∃ ρ : Ratios m, upper ρ * i = lower ρ * j := by
  obtain ⟨g,u,v,hg,hcop,rfl,rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_right j hi)
  have hv : 0 < v := Nat.pos_of_mul_pos_right hi
  have hvu := Nat.lt_of_mul_lt_mul_right hij
  have hu : u ≤ m := (Nat.le_mul_of_pos_right u hg).trans hj
  let ρ : Ratios m := ⟨(⟨u, by omega⟩, ⟨v, by omega⟩), hv, hvu, hcop⟩
  refine ⟨ρ, ?_⟩
  change (u : ℚ) * ↑(v*g) = (v : ℚ) * ↑(u*g)
  push_cast
  ring

/-- Two independent points with positive digits at most m force an
exponent at least six at one reduced ratio, in one of the two orders. -/
theorem ratio_obstruction (hA : 1 < A) (ha : ∀ n, 1 ≤ a n ∧ a n ≤ m)
    (hb : ∀ n, 1 ≤ b n ∧ b n ≤ m)
    (hx : series A (fun n => a n) = x) (hy : series A (fun n => b n) = y)
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) ![(x:ℂ), (y:ℂ)]) :
    ∃ ρ : Ratios m,
      6 ≤ exponent ((upper ρ : ℝ) * x - (lower ρ : ℝ) * y) ∨
      6 ≤ exponent ((upper ρ : ℝ) * y - (lower ρ : ℝ) * x) := by
  have hn := pair_detects hA ha hb hx hy hi 1 1 one_ne_zero
  have hp : ∃ᶠ n in atTop, ∃ ρ : Ratios m,
      upper ρ * a n = lower ρ * b n ∨ upper ρ * b n = lower ρ * a n := by
    refine hn.mono fun n h => ?_
    have hne : a n ≠ b n := by intro he; apply h; rw [he, sub_self]
    rcases hne.lt_or_gt with hlt | hgt
    · obtain ⟨ρ,hρ⟩ := reduced_pair (ha n).1 hlt (hb n).2
      exact ⟨ρ,Or.inl hρ⟩
    · obtain ⟨ρ,hρ⟩ := reduced_pair (hb n).1 hgt (ha n).2
      exact ⟨ρ,Or.inr hρ⟩
  obtain ⟨ρ,hρ⟩ := frequently_exists.mp hp
  refine ⟨ρ, ?_⟩
  rcases frequently_or_distrib.mp hρ with h | h
  · exact Or.inl (six_of_cancellation hA ha hb hx hy hi _ _
      ((lower_pos ρ).trans (lower_lt_upper ρ)).ne' (h.mono fun _ he => sub_eq_zero.mpr he))
  · right
    have hs := six_of_cancellation hA ha hb hx hy hi (-lower ρ) (-upper ρ)
      (neg_ne_zero.mpr (lower_pos ρ).ne') (h.mono fun n he => by rw [neg_mul,neg_mul,he,sub_self])
    rw [Rat.cast_neg,Rat.cast_neg,neg_mul,neg_mul,neg_sub_neg] at hs
    exact hs

/-- If each ratio exponent depends only on the second point, the fiber
over the constant vector 2 has at most one member. -/
theorem all_two_fiber_subsingleton (hA : 1 < A) {K : Set ℝ}
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun x : K => ((x:ℝ) : ℂ)))
    (hexp : ∀ x : K, ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n ∧ a n ≤ m) ∧
      series A (fun n => a n) = x.val)
    (F : K → Ratios m → ℝ≥0∞)
    (hF : ∀ x y : K, x ≠ y → ∀ ρ : Ratios m,
      exponent ((upper ρ : ℝ) * x.val - (lower ρ : ℝ) * y.val) = F y ρ) :
    Set.Subsingleton {y : K | F y = fun _ => 2} := by
  intro x hx y hy
  change F x = fun _ => 2 at hx
  change F y = fun _ => 2 at hy
  by_contra hxy
  have hinj : Function.Injective ![x,y] := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hxy]
  have hpair : AlgebraicIndependent (algebraicClosure ℚ ℂ) ![(x.val:ℂ), (y.val:ℂ)] := by
    have he : (fun z : K => ((z:ℝ) : ℂ)) ∘ ![x,y] = ![(x.val:ℂ), (y.val:ℂ)] := by
      funext i
      fin_cases i <;> rfl
    rw [← he]
    exact hi.comp _ hinj
  obtain ⟨a,ha,hx'⟩ := hexp x
  obtain ⟨b,hb,hy'⟩ := hexp y
  obtain ⟨ρ,hρ⟩ := ratio_obstruction hA ha hb hx' hy' hpair
  rw [hF x y hxy, hF y x (Ne.symm hxy), hx, hy] at hρ
  norm_num at hρ

end CantorSpectrum.Joint
