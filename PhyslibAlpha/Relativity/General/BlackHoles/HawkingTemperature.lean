/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# Hawking temperature and evaporation time of a Schwarzschild black hole

The first law `dM = T dS` with `S = 4πM²` gives the Hawking temperature `T = 1/(8πM)`, and
a mass loss rate `dM/dt = -K/M²` gives the evaporation time `M₀³/(3K)`.

## i. Overview

In Planck units a Schwarzschild black hole of mass `M` has Bekenstein-Hawking entropy
`S = 4πM²`. The first law of black hole mechanics, `dM = T dS`, gives the temperature
`T = (dS/dM)⁻¹ = 1/(8πM)`: smaller black holes are hotter. Radiating as a black body over
its horizon area `16πM²`, the black hole emits power proportional to `A T⁴ = 1/(256π³M²)`,
so its mass obeys `dM/dt = -K/M²` for a constant `K > 0` that collects the greybody and
species factors. Then `M³` decreases linearly, `M(t)³ = M₀³ - 3Kt`, and the black hole
evaporates after the time `M₀³/(3K)`, which scales as the cube of the initial mass.

## ii. Key results

- `HawkingTemperature.hasDerivAt_entropy` : `dS/dM = 8πM`.
- `HawkingTemperature.temperature_eq` : the first law gives `T = 1/(8πM)`.
- `HawkingTemperature.area_mul_temperature_pow_four` : `A T⁴ = 1/(256π³M²)`.
- `HawkingTemperature.mass_cube_of_rate` : `M(t)³ = M₀³ - 3Kt`.
- `HawkingTemperature.not_forever` : the black hole evaporates by `t = M₀³/(3K)`.

## iii. Table of contents

- A. Temperature from the first law
- B. Evaporation

## iv. References

- S. W. Hawking, *Particle creation by black holes*, Commun. Math. Phys. 43 (1975) 199.
- D. N. Page, *Particle emission rates from a black hole: massless particles from an
  uncharged, nonrotating hole*, Phys. Rev. D 13 (1976) 198.

-/

@[expose] public section

namespace HawkingTemperature

open Real

/-!

## A. Temperature from the first law

-/

/-- The Bekenstein-Hawking entropy `4πM²` of a Schwarzschild black hole of mass `M`. -/
noncomputable def entropy (M : ℝ) : ℝ := 4 * π * M ^ 2

/-- The Hawking temperature `1/(8πM)`. -/
noncomputable def temperature (M : ℝ) : ℝ := 1 / (8 * π * M)

/-- The entropy grows with the mass at the rate `dS/dM = 8πM`. -/
lemma hasDerivAt_entropy (M : ℝ) : HasDerivAt entropy (8 * π * M) M := by
  have := (hasDerivAt_pow 2 M).const_mul (4 * π)
  unfold entropy
  convert this using 1; push_cast; ring

/-- The first law `dM = T dS`, that is `T · dS/dM = 1`, fixes `T = 1/(8πM)`. -/
lemma temperature_eq (M T : ℝ) (hM : M ≠ 0) (h : T * (8 * π * M) = 1) :
    T = temperature M := by
  have : 8 * π * M ≠ 0 := by positivity
  unfold temperature; field_simp; linarith

/-- The black body factor `A T⁴` for area `16πM²` and temperature `1/(8πM)` is
  `1/(256π³M²)`. -/
lemma area_mul_temperature_pow_four (M : ℝ) (hM : M ≠ 0) :
    16 * π * M ^ 2 * temperature M ^ 4 = 1 / (256 * π ^ 3 * M ^ 2) := by
  have := pi_pos.ne'
  unfold temperature; field_simp; ring

/-!

## B. Evaporation

-/

/-- If the mass obeys `dM/dt = -K/M²` while positive, then `M³` decreases linearly:
  `M(t)³ = M(0)³ - 3Kt`. -/
lemma mass_cube_of_rate (M : ℝ → ℝ) (K : ℝ) (hpos : ∀ t, M t ≠ 0)
    (hM : ∀ t, HasDerivAt M (-K / M t ^ 2) t) (t : ℝ) :
    M t ^ 3 = M 0 ^ 3 - 3 * K * t := by
  have hd : ∀ s, HasDerivAt (fun s => M s ^ 3 + 3 * K * s) 0 s := by
    intro s
    have h1 := (hM s).pow 3
    have h2 := ((hasDerivAt_id s).const_mul (3 * K))
    convert h1.add h2 using 1
    · funext x; simp
    · have := hpos s
      field_simp; push_cast; ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  simp at hc; linarith

/-- A black hole losing mass at the rate `-K/M²` with `K > 0` cannot stay nonzero for all
  time: at `t = M(0)³/(3K)` its mass cube would vanish. So it evaporates within that time,
  which scales as the cube of the initial mass. -/
lemma not_forever (M : ℝ → ℝ) (K : ℝ) (hK : 0 < K) (hM : ∀ t, HasDerivAt M (-K / M t ^ 2) t) :
    ¬ ∀ t, M t ≠ 0 := by
  intro hpos
  have h := mass_cube_of_rate M K hpos hM (M 0 ^ 3 / (3 * K))
  have h0 : M (M 0 ^ 3 / (3 * K)) ^ 3 = 0 := by rw [h]; field_simp; ring
  exact hpos _ (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h0)

end HawkingTemperature
