/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-!
# Tree-level electroweak gauge boson masses

After electroweak symmetry breaking the photon is massless, and the W and Z masses satisfy
`m_W = m_Z cos θ_W`.

## i. Overview

With `SU(2)` coupling `g`, hypercharge coupling `g'` and Higgs vacuum value `v`, the neutral
gauge fields `(W³, B)` get the mass-squared matrix `(v²/4) [[g², -g g'], [-g g', g'²]]`. This
matrix kills `(g', g)`, the photon, and multiplies `(g, -g')`, the Z boson, by
`m_Z² = (g² + g'²) v²/4`. The charged W bosons have `m_W² = g² v²/4`. With the weak mixing
angle `cos θ_W = g/√(g² + g'²)` this gives `m_W² = m_Z² cos² θ_W`, so the ρ parameter is 1
at tree level, and the photon couples with `e = g g'/√(g² + g'²)`.

## ii. Key results

- `ElectroweakMasses.neutralMass_mulVec_photon` : the photon direction is massless.
- `ElectroweakMasses.neutralMass_mulVec_z` : the Z direction has mass squared `m_Z²`.
- `ElectroweakMasses.det_neutralMass` : the neutral mass matrix is singular.
- `ElectroweakMasses.massW_sq_eq` : `m_W² = m_Z² cos² θ_W`.
- `ElectroweakMasses.charge_eq` : `e = g sin θ_W = g' cos θ_W`.

## iii. Table of contents

- A. The neutral mass matrix
- B. The weak mixing angle

## iv. References

- S. Weinberg, *A model of leptons*, Phys. Rev. Lett. 19 (1967) 1264.
- M. D. Schwartz, *Quantum Field Theory and the Standard Model*, Cambridge University Press
  (2014).

-/

@[expose] public section

namespace ElectroweakMasses

open Matrix

/-!

## A. The neutral mass matrix

-/

/-- The mass-squared matrix of the neutral gauge fields `(W³, B)` after the Higgs takes the
  vacuum value `v`. -/
noncomputable def neutralMass (g g' v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (v ^ 2 / 4) • !![g ^ 2, -(g * g'); -(g * g'), g' ^ 2]

/-- The squared Z mass `(g² + g'²) v²/4`. -/
noncomputable def massZSq (g g' v : ℝ) : ℝ := (g ^ 2 + g' ^ 2) * v ^ 2 / 4

/-- The squared W mass `g² v²/4`. -/
noncomputable def massWSq (g v : ℝ) : ℝ := g ^ 2 * v ^ 2 / 4

/-- The photon direction `(g', g)` has zero mass. -/
lemma neutralMass_mulVec_photon (g g' v : ℝ) : neutralMass g g' v *ᵥ ![g', g] = 0 := by
  ext i; fin_cases i <;> simp [neutralMass, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The Z direction `(g, -g')` has mass squared `m_Z²`. -/
lemma neutralMass_mulVec_z (g g' v : ℝ) :
    neutralMass g g' v *ᵥ ![g, -g'] = massZSq g g' v • ![g, -g'] := by
  ext i; fin_cases i <;> simp [neutralMass, massZSq, mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- The neutral mass matrix is singular, so one neutral boson stays massless. -/
lemma det_neutralMass (g g' v : ℝ) : Matrix.det (neutralMass g g' v) = 0 := by
  simp [neutralMass, Matrix.det_fin_two]; ring

/-- The trace of the neutral mass matrix is `m_Z²`, the sum of the photon and Z masses. -/
lemma trace_neutralMass (g g' v : ℝ) : Matrix.trace (neutralMass g g' v) = massZSq g g' v := by
  simp [neutralMass, massZSq, trace_fin_two]; ring

/-!

## B. The weak mixing angle

-/

/-- The cosine of the weak mixing angle, `g/√(g² + g'²)`. -/
noncomputable def cosWeak (g g' : ℝ) : ℝ := g / Real.sqrt (g ^ 2 + g' ^ 2)

/-- The sine of the weak mixing angle, `g'/√(g² + g'²)`. -/
noncomputable def sinWeak (g g' : ℝ) : ℝ := g' / Real.sqrt (g ^ 2 + g' ^ 2)

/-- The mixing angle is an angle: `cos² θ_W + sin² θ_W = 1`. -/
lemma cosWeak_sq_add_sinWeak_sq (g g' : ℝ) (h : 0 < g ^ 2 + g' ^ 2) :
    cosWeak g g' ^ 2 + sinWeak g g' ^ 2 = 1 := by
  have hs := Real.sq_sqrt h.le
  have hne : Real.sqrt (g ^ 2 + g' ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  simp only [cosWeak, sinWeak, div_pow, hs]; field_simp

/-- At tree level `m_W² = m_Z² cos² θ_W`, so the ρ parameter is 1. -/
lemma massW_sq_eq (g g' v : ℝ) (h : 0 < g ^ 2 + g' ^ 2) :
    massWSq g v = massZSq g g' v * cosWeak g g' ^ 2 := by
  have hs := Real.sq_sqrt h.le
  simp only [massWSq, massZSq, cosWeak, div_pow, hs]; field_simp

/-- The electric charge `e = g g'/√(g² + g'²)` equals both `g sin θ_W` and `g' cos θ_W`. -/
lemma charge_eq (g g' : ℝ) :
    g * sinWeak g g' = g * g' / Real.sqrt (g ^ 2 + g' ^ 2) ∧
      g' * cosWeak g g' = g * g' / Real.sqrt (g ^ 2 + g' ^ 2) := by
  constructor <;> simp only [sinWeak, cosWeak] <;> ring

end ElectroweakMasses
