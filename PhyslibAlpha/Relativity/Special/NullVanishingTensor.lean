/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
# Symmetric tensors that vanish on null vectors

In four-dimensional Minkowski space, a symmetric tensor `S` with `S(k, k) = 0` for every
null vector `k` is a multiple of the metric.

## i. Overview

This algebraic fact is the last step of Jacobson's derivation of the Einstein equation from
horizon thermodynamics: the Clausius relation on every local Rindler horizon gives
`(T_ab - R_ab/8πG) kᵃ kᵇ = 0` for all null `k`, so `T_ab - R_ab/8πG` is a multiple of the
metric `η_ab`. With the conservation of `T_ab` and the contracted Bianchi identity this gives
the Einstein equation with a cosmological constant.

The proof evaluates `S` on nine null vectors: `(1, ±1, 0, 0)` and its permutations give
`S₀ᵢ = 0` and `Sᵢᵢ = -S₀₀`, and `(√2, 1, 1, 0)` and its permutations give `Sᵢⱼ = 0` for
`i ≠ j`. The metric has signature `(-, +, +, +)`.

## ii. Key results

- `NullVanishingTensor.eq_smul_eta` : a symmetric tensor vanishing on null vectors is
  `-S₀₀ η`.
- `NullVanishingTensor.quadForm_eta_smul` : conversely, multiples of `η` vanish on null
  vectors.

## iii. Table of contents

- A. The metric and quadratic forms
- B. Vanishing on null vectors

## iv. References

- T. Jacobson, *Thermodynamics of space-time: the Einstein equation of state*,
  Phys. Rev. Lett. 75 (1995) 1260.

-/

@[expose] public section

namespace NullVanishingTensor

/-!

## A. The metric and quadratic forms

-/

/-- The Minkowski metric in four dimensions, signature `(-, +, +, +)`. -/
def eta (i j : Fin 4) : ℝ := if i = j then (if i = 0 then -1 else 1) else 0

/-- The quadratic form `S(k, k) = ∑ Sᵢⱼ kⁱ kʲ` of a tensor `S`. -/
def quadForm (S : Fin 4 → Fin 4 → ℝ) (k : Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, S i j * k i * k j

/-- Multiples of the metric vanish on null vectors. -/
lemma quadForm_eta_smul (c : ℝ) (k : Fin 4 → ℝ) (hk : quadForm eta k = 0) :
    quadForm (fun i j => c * eta i j) k = 0 := by
  have : quadForm (fun i j => c * eta i j) k = c * quadForm eta k := by
    simp only [quadForm, Finset.mul_sum]; congr 1; ext i; congr 1; ext j; ring
  rw [this, hk, mul_zero]

/-!

## B. Vanishing on null vectors

-/

/-- The quadratic form written out on `k = (a, b, c, d)`. -/
lemma quadForm_vec (S : Fin 4 → Fin 4 → ℝ) (a b c d : ℝ) : quadForm S ![a, b, c, d] =
    S 0 0*a*a + S 0 1*a*b + S 0 2*a*c + S 0 3*a*d + S 1 0*b*a + S 1 1*b*b + S 1 2*b*c +
    S 1 3*b*d + S 2 0*c*a + S 2 1*c*b + S 2 2*c*c + S 2 3*c*d + S 3 0*d*a + S 3 1*d*b +
    S 3 2*d*c + S 3 3*d*d := by
  simp [quadForm, Fin.sum_univ_four]; ring

/-- A symmetric tensor that vanishes on every null vector is `-S₀₀` times the metric. -/
lemma eq_smul_eta (S : Fin 4 → Fin 4 → ℝ) (hS : ∀ i j, S i j = S j i)
    (h : ∀ k : Fin 4 → ℝ, quadForm eta k = 0 → quadForm S k = 0) :
    ∀ i j, S i j = -S 0 0 * eta i j := by
  have ev : ∀ a b c d : ℝ, -a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 →
      quadForm S ![a, b, c, d] = 0 := fun a b c d hk => h _ (by
        simp [quadForm, eta, Fin.sum_univ_four]; linarith)
  have r2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- the null vectors (1, ±1, 0, 0) and permutations, then (√2, 1, 1, 0) and permutations
  have e1p := ev 1 1 0 0 (by norm_num); have e1m := ev 1 (-1) 0 0 (by norm_num)
  have e2p := ev 1 0 1 0 (by norm_num); have e2m := ev 1 0 (-1) 0 (by norm_num)
  have e3p := ev 1 0 0 1 (by norm_num); have e3m := ev 1 0 0 (-1) (by norm_num)
  have e12 := ev (Real.sqrt 2) 1 1 0 (by nlinarith)
  have e13 := ev (Real.sqrt 2) 1 0 1 (by nlinarith)
  have e23 := ev (Real.sqrt 2) 0 1 1 (by nlinarith)
  rw [quadForm_vec] at e1p e1m e2p e2m e3p e3m e12 e13 e23
  norm_num at e1p e1m e2p e2m e3p e3m
  simp only [hS 1 0, hS 2 0, hS 3 0, hS 2 1, hS 3 1, hS 3 2] at e1p e1m e2p e2m e3p e3m
  simp only [hS 1 0, hS 2 0, hS 3 0, hS 2 1, hS 3 1, hS 3 2] at e12 e13 e23
  have a01 : S 0 1 = 0 := by linarith
  have a02 : S 0 2 = 0 := by linarith
  have a03 : S 0 3 = 0 := by linarith
  have d1 : S 1 1 = -S 0 0 := by linarith
  have d2 : S 2 2 = -S 0 0 := by linarith
  have d3 : S 3 3 = -S 0 0 := by linarith
  simp only [a01, a02, a03, d1, d2, d3] at e12 e13 e23
  ring_nf at e12 e13 e23
  simp only [r2] at e12 e13 e23
  have a12 : S 1 2 = 0 := by linarith
  have a13 : S 1 3 = 0 := by linarith
  have a23 : S 2 3 = 0 := by linarith
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [eta, a01, a02, a03, d1, d2, d3, a12, a13, a23, hS 1 0, hS 2 0, hS 3 0, hS 2 1,
      hS 3 1, hS 3 2]

end NullVanishingTensor
