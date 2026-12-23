module

public import CantorSpectrum.FloorFamily
public import OrbitSpectrum
public import FloorAdelic.Separation
public import FloorAdelic.Prefix

/-! The explicit spectrum at six for every nonintegral rational base above one. -/

@[expose] public section

namespace CantorSpectrum

/-- The two finite estimates hold at the same base, for all coefficient patterns. -/
theorem explicit_six (A : Base) (e : Listing) :
    Spectrum 6 (Set.range (point A.val e)) :=
  explicit_of_finite_estimates A e
    (FloorAdelic.separation_rat A.property.1 A.property.2)
    (FloorAdelic.prefix_estimate_rat A.property.1 A.property.2)

/-- One can take the base to be 3/2. -/
theorem spectrum_six : ∃ K : Set ℝ, Spectrum 6 K := by
  obtain ⟨e⟩ := listing_exists
  exact ⟨_, explicit_six ⟨3/2, by norm_num, by norm_num⟩ e⟩

end CantorSpectrum
