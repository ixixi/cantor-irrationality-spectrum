module

public import JointObstruction
public import ExplicitSix

public section
open Classical
open scoped ENNReal
namespace CantorCertificate

/-- The explicit image at six for every nonintegral rational base above one. -/
theorem explicit_six (A : ℚ) (hA : 1 < A) (hn : A.den ≠ 1)
    (e : ℕ ≃ (Σ k : ℕ, Fin (k + 1) → Bool)) :
    let flip := fun (n : ℕ) (w : ℕ → Bool) => ∃ t : ℕ, 2 ^ (t + 1) - 1 = n ∧
      (fun k : Fin ((e t).1 + 1) => w k.val) = (e t).2
    let K := Set.range (fun w : ℕ → Bool =>
      ∑' n : ℕ, (if flip n w then (-1:ℝ) else 1) / (⌊(A:ℝ)^(3^(n+1) : ℕ)⌋₊ : ℝ))
    Nonempty ((ℕ → Bool) ≃ₜ K) ∧
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun x : K => ((x : ℝ) : ℂ)) ∧
      ∀ {r : ℕ} (x : Fin r → K), Function.Injective x →
        ∀ c : Fin r → ℚ, c ≠ 0 →
          let z := ∑ i, (c i : ℝ) * (x i : ℝ)
          (⨆ p : ℝ, ⨆ _ : {q : ℚ | 0 < |z - q| ∧ |z - q| < (q.den : ℝ) ^ (-p)}.Infinite,
            ENNReal.ofReal p) =
          if (∑ i, c i) = 0 then ∞ else
            if ∃ i, 2 * c i = ∑ j, c j then 6 else 2 :=
  by
    intro flip K
    have he : K = Set.range (CantorSpectrum.point A e) := by
      apply congrArg Set.range
      funext w
      apply tsum_congr
      intro n
      change (if CantorSpectrum.Flip e n w then (-1:ℝ) else 1) / _ =
        (CantorSpectrum.sign (CantorSpectrum.Flip e n w) : ℝ) * CantorSpectrum.weight A n
      by_cases h : CantorSpectrum.Flip e n w <;> simp [h, CantorSpectrum.sign, CantorSpectrum.weight, div_eq_mul_inv]
    rw [he]
    have h := CantorSpectrum.explicit_six ⟨A,hA,hn⟩ e
    exact ⟨h.cantor,h.independent,fun x hx c hc => h.classify x hx c hc⟩

/-- The whole punctured product of exponents for the integer alphabet 1,...,m. -/
theorem joint (A : ℚ) (hA : 1 < A) (hn : A.den ≠ 1) {m : ℕ} (hm : 2 ≤ m) :
    let R := {p : Fin (m+1) × Fin (m+1) //
      0 < p.2.val ∧ p.2.val < p.1.val ∧ Nat.Coprime p.1.val p.2.val}
    let u := fun ρ : R => (ρ.val.1.val : ℚ)
    let v := fun ρ : R => (ρ.val.2.val : ℚ)
    let X := fun a : ℕ → ℚ => ∑' n, (a n : ℝ) * (⌊(A:ℝ)^(3^(n+1) : ℕ)⌋₊ : ℝ)⁻¹
    let μ := fun z : ℝ => ⨆ p : ℝ, ⨆ _ :
      {q : ℚ | 0 < |z - q| ∧ |z - q| < (q.den : ℝ) ^ (-p)}.Infinite, ENNReal.ofReal p
    let E := {τ : ℝ≥0∞ | τ = ∞ ∨ ∃ a : ℕ → ℚ, (Set.range a).Finite ∧
      (∃ᶠ n in Filter.atTop, a n ≠ 0) ∧ μ (X a) = τ}
    let T := {τ : R → ℝ≥0∞ // (∀ ρ, τ ρ ∈ E) ∧ ∃ ρ, τ ρ ≠ 2}
    ∃ (K : Set ℝ) (F : K → T),
      Nonempty ((ℕ → Bool) ≃ₜ K) ∧
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun x : K => (x.val : ℂ)) ∧
      (∀ x : K, ∃ a : ℕ → ℕ, (∀ n, 1 ≤ a n ∧ a n ≤ m) ∧ X (fun n => a n) = x.val) ∧
      Continuous F ∧ Function.Surjective F ∧
      (∀ τ, Nonempty ((ℕ → Bool) ≃ₜ {x : K // F x = τ})) ∧
      (∃ b : K ≃ₜ T × (ℕ → Bool), ∀ x, (b x).1 = F x) ∧
      (∀ x : K, μ x.val = 2) ∧
      (∀ x y : K, x ≠ y → μ (x.val + y.val) = 2 ∧ μ (x.val - y.val) = ∞ ∧
        ∀ ρ, μ ((u ρ : ℝ) * x.val - (v ρ : ℝ) * y.val) = (F y).val ρ) ∧
      (∀ {r : ℕ} (x : Fin r → K), Function.Injective x → ∀ c : Fin r → ℚ, c ≠ 0 →
        μ (∑ i, (c i : ℝ) * (x i).val) =
          if (∑ i, c i) = 0 then ∞ else
            ⨆ i, ⨆ ρ, if v ρ * (∑ j, c j) + (u ρ - v ρ) * c i = 0
              then (F (x i)).val ρ else 2) :=
  by
    intro R u v X μ
    have hE : {τ : ℝ≥0∞ | τ = ∞ ∨ ∃ a : ℕ → ℚ, (Set.range a).Finite ∧
        (∃ᶠ n in Filter.atTop, a n ≠ 0) ∧ μ (X a) = τ} =
        CantorSpectrum.Joint.E ⟨A,hA,hn⟩ := by
      have he : μ = ReciprocalFloorSeries.exponent := funext CantorSpectrum.exponent_eq
      rw [he]
      rfl
    rw [hE]
    exact CantorSpectrum.Joint.joint_spectrum ⟨A,hA,hn⟩ hm

end CantorCertificate
