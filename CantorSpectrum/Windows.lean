module

public import CantorSpectrum.Binary
public import CantorSpectrum.Schedule

/-! The cubic schedule. Lean's half-open window [n,L) codes places n+1 through L. -/

@[expose] public section

open Filter

namespace CantorSpectrum.Windows

variable {τ : ℝ} {N : ℕ}

def start (N t : ℕ) : ℕ := N ^ (3 ^ t : ℕ)

noncomputable def stop (τ : ℝ) (N t : ℕ) : ℕ := ⌊τ * start N t⌋₊

theorem cube (N t : ℕ) : start N (t+1) = start N t ^ 3 := by
  rw [start, start, pow_succ, pow_mul]

theorem increasing (hN : 1 < N) : StrictMono (start N) :=
  fun _ _ h => pow_lt_pow_right₀ hN (pow_lt_pow_right₀ (by norm_num) h)

theorem start_le_stop (hτ : 2 ≤ τ) (N t : ℕ) : start N t ≤ stop τ N t := by
  apply Nat.le_floor
  exact le_mul_of_one_le_left (by positivity) (by linarith)

theorem stop_lt (hτ : 2 ≤ τ) (hN : τ + 2 < N) (t : ℕ) : stop τ N t < start N (t+1) := by
  have h : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  have h' : N ≤ start N t := by simpa [start] using (increasing h).monotone (Nat.zero_le t)
  have he : (N : ℝ) ≤ start N t := by exact_mod_cast h'
  have ht : 1 < (start N t : ℝ) := by linarith
  have ht' : τ < (start N t : ℝ)^2 := by nlinarith
  have hu : 0 ≤ τ * start N t := mul_nonneg (by linarith) (by positivity)
  rw [cube]
  have hs : (stop τ N t : ℝ) ≤ τ * start N t := Nat.floor_le hu
  exact_mod_cast (show (stop τ N t : ℝ) < (start N t : ℝ)^3 by
    nlinarith [mul_lt_mul_of_pos_right ht' (by linarith : 0 < (start N t : ℝ))])

theorem long_gaps (hτ : 2 ≤ τ) (hN : τ + 2 < N) (k : ℕ) :
    ∀ᶠ t in atTop, stop τ N t * k ≤ start N (t+1) := by
  have h : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (increasing h).tendsto_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (τ * k)), ht.eventually
    (eventually_ge_atTop 1)] with t hk ht'
  change τ * k ≤ (start N t : ℝ) at hk
  change 1 ≤ (start N t : ℝ) at ht'
  have hs : (stop τ N t : ℝ) ≤ τ * start N t :=
    Nat.floor_le (mul_nonneg (by linarith) (by positivity))
  rw [cube]
  have hu : τ * k ≤ (start N t : ℝ)^2 := by nlinarith
  exact_mod_cast (show (stop τ N t : ℝ) * k ≤ (start N t : ℝ)^3 by
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (start N t)),
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k)])

def Active (τ : ℝ) (N t i : ℕ) : Prop := start N t ≤ i ∧ i < stop τ N t

theorem before (hτ : 2 ≤ τ) (hN : τ + 2 < N) {s t : ℕ} (hst : s < t) :
    stop τ N s < start N t := by
  have h : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  exact (stop_lt hτ hN s).trans_le ((increasing h).monotone hst)

theorem unique (hτ : 2 ≤ τ) (hN : τ + 2 < N) {s t i : ℕ}
    (hs : Active τ N s i) (ht : Active τ N t i) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact (hs.2.not_ge ((before hτ hN h).le.trans ht.1)).elim
  · exact h
  · exact (ht.2.not_ge ((before hτ hN h).le.trans hs.1)).elim

theorem between (hτ : 2 ≤ τ) (hN : τ + 2 < N) {t i : ℕ}
    (hi : stop τ N t ≤ i) (hi' : i < start N (t+1)) : ∀ s, ¬ Active τ N s i := by
  intro s hs
  have h : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  rcases lt_trichotomy s t with hst | hst | hst
  · exact hs.2.not_ge ((before hτ hN hst).le.trans ((start_le_stop hτ _ _).trans hi))
  · exact hs.2.not_ge (hst.symm ▸ hi)
  · exact hi'.not_ge (((increasing h).monotone hst).trans hs.1)

end CantorSpectrum.Windows
