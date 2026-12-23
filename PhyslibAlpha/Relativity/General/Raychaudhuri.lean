/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
/-!
# The Raychaudhuri equation from geodesic deviation

The matrix Riccati equation for the expansion tensor of a congruence, and its trace, the
Raychaudhuri equation, follow from the deviation equation by matrix algebra.

## i. Overview

Neighbouring geodesics of a congruence separate by deviation vectors `ξ` obeying
`ξ'' = -R ξ`, with `R` the tidal matrix `R^a_{bcd} kᵇ kᵈ`. Collecting a basis of deviation
vectors as the columns of a matrix `J`, and writing `J' = B J` for the expansion tensor `B`,
the product rule `J'' = B' J + B J'` and invertibility of `J` force the matrix Riccati
equation `B' = -R - B²`. Its trace is the Raychaudhuri equation
`θ' = -tr(B²) - tr R`; for a two-dimensional transverse space `tr(B²)` splits as
`θ²/2 + σ² - ω²` into expansion, shear and rotation.

Derivatives are treated as given matrices `B₁ = B'`, `J₁ = J'`, `J₂ = J''`, so the content
is the algebra that turns the deviation equation into the Raychaudhuri equation.

## ii. Key results

- `Raychaudhuri.riccati_of_deviation` : the matrix Riccati equation.
- `Raychaudhuri.trace_riccati` : the Raychaudhuri equation for the expansion.
- `Raychaudhuri.trace_sq_fin_two` : `tr(B²) = θ²/2 + σ² - ω²` in two dimensions.

## iii. Table of contents

- A. The matrix Riccati equation
- B. Expansion, shear and rotation

## iv. References

- A. Raychaudhuri, *Relativistic cosmology. 1.*, Phys. Rev. 98 (1955) 1123.
- R. M. Wald, *General Relativity*, University of Chicago Press (1984), chapter 9.

-/

@[expose] public section

namespace Raychaudhuri

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-!

## A. The matrix Riccati equation

-/

/-- If the deviation matrix `J` is invertible, `J₁ = B J` and `J₂ = B₁ J + B J₁` (the product
  rule) together with the deviation equation `J₂ = -R J` force `B₁ = -R - B²`. -/
lemma riccati_of_deviation (J J₁ J₂ B B₁ R : Matrix n n ℝ) (hJ : IsUnit J.det)
    (h1 : J₁ = B * J) (hprod : J₂ = B₁ * J + B * J₁) (hdev : J₂ = -R * J) :
    B₁ = -R - B * B := by
  have h : (B₁ + B * B + R) * J = 0 := by
    have := hprod.symm.trans hdev
    rw [h1] at this
    calc (B₁ + B * B + R) * J = B₁ * J + B * (B * J) + R * J := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [this]; simp
  have hJ' : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ
  have h0 : B₁ + B * B + R = 0 := by
    calc B₁ + B * B + R = (B₁ + B * B + R) * J * J⁻¹ := by
          rw [Matrix.mul_assoc, hJ', Matrix.mul_one]
      _ = 0 := by rw [h]; simp
  calc B₁ = (B₁ + B * B + R) - B * B - R := by abel
    _ = -R - B * B := by rw [h0]; abel

omit [DecidableEq n] in
/-- The Raychaudhuri equation: the expansion `θ = tr B` obeys `θ' = -tr(B²) - tr R`. -/
lemma trace_riccati (B B₁ R : Matrix n n ℝ) (h : B₁ = -R - B * B) :
    trace B₁ = -trace (B * B) - trace R := by
  rw [h, trace_sub, trace_neg]; ring

omit [DecidableEq n] in
/-- For a congruence that is momentarily free of expansion, shear and rotation (`B = 0`), as
  for the generators of a stationary horizon, the expansion changes at the rate `-tr R`. -/
lemma trace_riccati_of_eq_zero (B B₁ R : Matrix n n ℝ) (h : B₁ = -R - B * B) (h0 : B = 0) :
    trace B₁ = -trace R := by
  rw [trace_riccati B B₁ R h, h0]; simp

/-!

## B. Expansion, shear and rotation

-/

/-- For a 2 × 2 expansion tensor with entries `a, b, c, d`, write the expansion
  `θ = a + d`, the shear `σ₁ = (a - d)/2`, `σ₂ = (b + c)/2` and the rotation
  `ω = (b - c)/2`. Then `tr(B²) = θ²/2 + 2(σ₁² + σ₂²) - 2ω²`. -/
lemma trace_sq_fin_two (a b c d : ℝ) :
    trace (!![a, b; c, d] * !![a, b; c, d]) =
      (a + d) ^ 2 / 2 + 2 * (((a - d) / 2) ^ 2 + ((b + c) / 2) ^ 2) - 2 * ((b - c) / 2) ^ 2 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp; ring

end Raychaudhuri
