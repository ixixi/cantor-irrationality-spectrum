module

import CantorSpectrum

open CantorSpectrum
open scoped ENNReal

set_option pp.funBinderTypes true

#check CantorCertificate.prefix_spectrum
#check subsequence_trichotomy
#check growth_eq_subsequence
#check unbounded_den_iff
#check exponent_eq
#check exponent_rat_mul
#check two_le_exponent
#check prefixSeparation
#check single_hits
#check zero_blocks_iff
#check pattern_count
#check Blocks.fiber_bound
#check determinant_count
#check uniform_avoidance
#check binary_gap
#check zero_block_lower
#check long_gap_exponent
#check dyadic_upper
#check Random.continuous_point
#check Random.lower
#check irrational_linear
#check integer_to_rational
#check Random.spectrum
#check Random.avoid_of_prefixes
#check Random.badPrefix_congr
#check Random.prefix_measure_le
#check Random.SummableTests.of_counts
#check Random.fairBits_on
#check Random.fairBits_prefix
#check Random.fairBits_count
#check Random.badPrefix_probability
#check Random.summableTests_iff
#check Random.ae_window_hit
#check Random.ae_increment_pos
#check Random.corr_independent
#check Random.ae_independent
#check Random.exists_of_counts
#check Windows.observed_bound
#check Windows.prior_length
#check Windows.signs_bound
#check Random.corr_independent_all
#check Random.stable_corr
#check Random.rare_null
#check Random.recover_run
#check Random.Test.dyadic_exact
#check Random.Test.miss_recover
#check Random.Test.count
#check Random.prefix_estimate
#check Random.fair_summable
#check Random.ae_spectrum
#check spectrum_exists
#check Random.ae_independent_upto
#check Random.obstruction_count
#check Random.prefix_obstruction
#check Random.possible_summable
#check Random.ae_avoids_cuts
#check Random.ae_universal
#check Random.universal
#check Random.ae_upper
#check Random.exists_of_estimates
#check floor_series_lower
#check floor_linear_lower
#check floor_point_injective
#check floor_cantor_lower
#check floor_sum
#check floor_difference
#check B6.classify
#check explicit_cantor
#check explicit_exists
#check Spectrum.single
#check Spectrum.pair

#print Random.coin
#print Random.fairBits
#print Random.increment
#print Random.corr
#print Random.corrDigit
#print Random.activeBits
#print Random.point
#print Random.digit
#print Random.SummableTests
#print Random.obstruction
#print Random.possible
#print Random.badPrefix
#print Base
#print B2
#print B6
#print Spectrum
#print prediction
#print exponent
#print approximants
#print point
#print weight
#print growth

#print axioms CantorCertificate.prefix_spectrum
#print axioms prefixSeparation
#print axioms single_hits
#print axioms zero_blocks_iff
#print axioms coeff_frequent
#print axioms growth_full
#print axioms growth_isolated
#print axioms growth_sparse
#print axioms growth_eq_subsequence
#print axioms subsequence_trichotomy
#print axioms unbounded_den_iff
#print axioms exponent_eq
#print axioms exponent_rat_mul
#print axioms two_le_exponent
#print axioms pattern_count
#print axioms Blocks.card_digits
#print axioms Blocks.fiber_bound
#print axioms determinant_count
#print axioms uniform_avoidance
#print axioms continuous_point
#print axioms binary_gap
#print axioms zero_block_lower
#print axioms long_gap_exponent
#print axioms dyadic_upper
#print axioms Random.continuous_point
#print axioms Random.lower
#print axioms irrational_linear
#print axioms integer_to_rational
#print axioms Random.spectrum
#print axioms Random.avoid_of_prefixes
#print axioms Random.badPrefix_congr
#print axioms Random.prefix_measure_le
#print axioms Random.SummableTests.of_counts
#print axioms Random.fairBits_on
#print axioms Random.fairBits_prefix
#print axioms Random.fairBits_count
#print axioms Random.badPrefix_probability
#print axioms Random.summableTests_iff
#print axioms Random.ae_window_hit
#print axioms Random.ae_increment_pos
#print axioms Random.corr_independent
#print axioms Random.ae_independent
#print axioms Random.exists_of_counts
#print axioms Windows.observed_bound
#print axioms Windows.prior_length
#print axioms Windows.signs_bound
#print axioms Random.corr_independent_all
#print axioms Random.stable_corr
#print axioms Random.rare_null
#print axioms Random.recover_run
#print axioms Random.Test.dyadic_exact
#print axioms Random.Test.miss_recover
#print axioms Random.Test.count
#print axioms Random.prefix_estimate
#print axioms Random.fair_summable
#print axioms Random.ae_spectrum
#print axioms spectrum_exists
#print axioms Random.ae_independent_upto
#print axioms Random.obstruction_count
#print axioms Random.prefix_obstruction
#print axioms Random.possible_summable
#print axioms Random.ae_avoids_cuts
#print axioms Random.ae_universal
#print axioms Random.universal
#print axioms Random.ae_upper
#print axioms Random.exists_of_estimates
#print axioms floor_series_lower
#print axioms floor_linear_lower
#print axioms floor_point_injective
#print axioms floor_cantor_lower
#print axioms floor_sum
#print axioms floor_difference
#print axioms B6.classify
#print axioms B2.independent
#print axioms explicit_cantor
#print axioms explicit_exists
#print axioms Spectrum.single
#print axioms Spectrum.pair

#print ReciprocalFloorSeries.Family.PrefixEstimate
#print ReciprocalFloorSeries.Window.Separation
#check floor_differences_finite
#check floor_differences_independent
#check B6_of_separation
#check B2_of_prefix_estimate
#check explicit_of_finite_estimates

#print axioms floor_differences_finite
#print axioms floor_differences_independent
#print axioms B6_of_separation
#print axioms B2_of_prefix_estimate
#print axioms explicit_of_finite_estimates

#check dimension_liouville
#print axioms dimension_liouville
#check dimension_zero_of_differences
#print axioms dimension_zero_of_differences

#check Random.universalBits
#check Random.computable_universal
#print axioms Random.computable_universal
#print axioms Random.Greedy.avoids_blanks
#print axioms Random.Greedy.avoids_cuts
#print axioms Random.Greedy.avoids_roots
