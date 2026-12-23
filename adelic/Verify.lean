module

import SixReview.Solution

open CantorSpectrum
open scoped ENNReal

#check explicit_six
#check spectrum_six
#print axioms CantorSpectrum.explicit_six
#print axioms CantorSpectrum.spectrum_six

example (e : Listing) (x y : Set.range (point (3/2) e)) (h : x ≠ y) :
    exponent x = 2 ∧ exponent ((x : ℝ) + y) = 6 ∧ exponent ((x : ℝ) - y) = ∞ := by
  have hs := explicit_six ⟨3/2, by norm_num, by norm_num⟩ e
  exact ⟨hs.single x, hs.pair h⟩

#check Orbit.explicit
#check Orbit.attainable
#check Orbit.eight
#check Orbit.powers
#print axioms CantorSpectrum.Orbit.explicit
#print axioms CantorSpectrum.Orbit.attainable
#print axioms CantorSpectrum.Orbit.eight
#print axioms CantorSpectrum.Orbit.powers

example (e : Listing) (x y : Set.range (Orbit.value (1/4) (3/2) e)) (h : x ≠ y) :
    exponent x = 2 ∧ exponent ((x : ℝ) + y) = 8 ∧ exponent ((x : ℝ) - y) = ∞ := by
  have hs := Orbit.eight ⟨3/2, by norm_num, by norm_num⟩ e
  exact ⟨hs.single x, hs.pair h⟩

#check CantorCertificate.explicit_six
#print axioms CantorCertificate.explicit_six
