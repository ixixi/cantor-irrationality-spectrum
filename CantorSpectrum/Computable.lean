module

public import CantorSpectrum.RootDetection

/-! A computable sequence shared by all exponents and all listings. -/

@[expose] public section
open Filter
open scoped ENNReal

namespace CantorSpectrum.Random
namespace Greedy

abbrev Data := (ℕ × ℕ × ℤ) ⊕ (Code × ℕ × ℕ × ℕ × ℕ)

/-- The index selects a residue modulo four and a finite tuple of data.
Missing codes run the empty-window test. -/
def run (d : ℕ) (a : Option Data) : Screen :=
  match a with
  | none => blank d
  | some (.inl (C,R,S)) => cutScreen C R d S
  | some (.inr (c,r,D,M,l)) => rootScreen c r D M l d

def tests (n i : ℕ) : Screen :=
  match (Encodable.decode i : Option (Fin 4 × Option Data)) with
  | none => blank (4*n)
  | some (δ,a) => run (4*n+δ.val) a

theorem scheduled (a : Option Data) (δ : Fin 4) :
    ∃ i, ∀ n, tests n i = run (4*n+δ.val) a :=
  ⟨Encodable.encode (δ,a),fun n => by simp [tests]⟩

theorem avoids_blanks : ∀ᶠ d in atTop, ¬(blank d).hit (bits tests) := by
  apply eventually_avoids tests blank 1 _ (scheduled none)
  filter_upwards [eventually_ge_atTop 1] with d hd
  simpa using blank_cost d hd

theorem avoids_cuts : AvoidsCuts (bits tests) := by
  intro C R S hS
  have h := eventually_avoids tests (fun d => cutScreen C R d S) (Test.cost C * R^5)
    (Eventually.of_forall fun d => cut_cost C R d hS) (scheduled (some (.inl (C,R,S))))
  simpa only [cut_iff] using h

theorem avoids_roots : AvoidsRoots (bits tests) := by
  intro c r D M l hD
  apply eventually_avoids tests (rootScreen c r D M l) (2^l) _
    (scheduled (some (.inr (c,r,D,M,l))))
  filter_upwards [eventually_ge_atTop 1] with J hJ
  exact root_cost c r D M l J hD hJ

end Greedy

/-- The bit at index n is determined by n+1 finite, rational decisions. -/
def universalBits : Path := Greedy.bits Greedy.tests

/-- The same computable bit sequence works for every admissible choice of
the three parameters, including noncomputable real exponents. -/
theorem computable_universal (τ : ℝ) (hτ : 2 ≤ τ) (N : ℕ) (hN : τ+2 < N) (e : Listing) :
    Spectrum (ENNReal.ofReal τ) (Set.range (point τ N e universalBits)) :=
  spectrum hτ hN e universalBits
    (Greedy.independent Greedy.avoids_roots Greedy.avoids_blanks hτ hN e)
    (Greedy.avoids_cuts.upper hτ hN e)

end CantorSpectrum.Random
