module

public import CantorSpectrum.Subsequence

/-! Standalone statement of the unconditional subsequence calculation. -/

public section

open Filter Finset Classical
open scoped ENNReal

namespace CantorCertificate

/-- For any enumeration of nonempty binary words, retain exactly the nonzero
dot products. The limsup is over the increasing positive retained indices. -/
theorem prefix_spectrum {r : ℕ}
    (e : ℕ ≃ (Σ k : ℕ, Fin (k + 1) → Bool))
    (x : Fin r → ℕ → Bool) (hx : Function.Injective x) (c : Fin r → ℚ) (hc : c ≠ 0) :
    let flip := fun (n : ℕ) i => ∃ t : ℕ, 2 ^ (t + 1) - 1 = n ∧
      (fun k : Fin ((e t).1 + 1) => x i k.val) = (e t).2
    let keep := fun n => (∑ i, if flip n i then -c i else c i) ≠ 0
    let j := fun k => Nat.nth keep k + 1
    let S := ∑ i, c i
    {n | keep n}.Infinite ∧
      limsup (fun k : ℕ => ENNReal.ofReal
        (3 ^ j (k + 1) / ∑ i ∈ range (k + 1), (3 : ℝ) ^ j i)) atTop =
        if S = 0 then ∞ else if ∃ i, 2 * c i = S then 6 else 2 :=
  ⟨Nat.frequently_atTop_iff_infinite.mp (CantorSpectrum.coeff_frequent e hx hc),
   CantorSpectrum.subsequence_trichotomy e hx hc⟩

end CantorCertificate
