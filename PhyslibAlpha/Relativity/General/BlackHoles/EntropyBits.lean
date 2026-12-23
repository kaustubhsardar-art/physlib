/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
/-!
# Black hole entropy counted in bits

The Bekenstein-Hawking entropy `S = A/4` of a horizon, counted as `n` bits, assigns area
`4 log 2` to each bit.

## i. Overview

In Planck units (`G = ħ = c = k_B = 1`) the Bekenstein-Hawking entropy of a horizon of area
`A` is `S = A/4`. A system of `n` two-state degrees of freedom has `2ⁿ` states and
Boltzmann entropy `log 2ⁿ = n log 2`. Matching the two gives `A = 4 n log 2`: each bit
occupies area `4 log 2`, about `2.77` Planck areas, and every added bit adds that much
area. For a Schwarzschild black hole of mass `M` the horizon area is `16πM²`, so its
entropy is `4πM²`.

## ii. Key results

- `EntropyBits.card_bits` : `n` bits have `2ⁿ` states.
- `EntropyBits.entropy_bits` : their Boltzmann entropy is `n log 2`.
- `EntropyBits.area_of_bits` : a horizon of `n` bits has area `4 n log 2`.
- `EntropyBits.area_succ` : each added bit adds area `4 log 2`.
- `EntropyBits.entropy_schwarzschild` : a Schwarzschild horizon has entropy `4πM²`.

## iii. Table of contents

- A. Counting states
- B. Area per bit

## iv. References

- J. D. Bekenstein, *Black holes and entropy*, Phys. Rev. D 7 (1973) 2333.
- S. W. Hawking, *Particle creation by black holes*, Commun. Math. Phys. 43 (1975) 199.

-/

@[expose] public section

namespace EntropyBits

open Real

/-!

## A. Counting states

-/

/-- `n` two-state degrees of freedom have `2ⁿ` joint states. -/
lemma card_bits (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- The Boltzmann entropy `log (number of states)` of `n` bits is `n log 2`. -/
lemma entropy_bits (n : ℕ) : log (Fintype.card (Fin n → Bool)) = n * log 2 := by
  rw [card_bits]; push_cast; rw [log_pow]

/-!

## B. Area per bit

-/

/-- The Bekenstein-Hawking entropy `A/4` of a horizon of area `A`, in Planck units. -/
noncomputable def bekensteinHawking (A : ℝ) : ℝ := A / 4

/-- If a horizon of area `A` holds exactly `n` bits, its area is `4 n log 2`. -/
lemma area_of_bits (A : ℝ) (n : ℕ)
    (h : bekensteinHawking A = log (Fintype.card (Fin n → Bool))) : A = 4 * (n * log 2) := by
  rw [entropy_bits, bekensteinHawking] at h; linarith

/-- Each added bit adds area `4 log 2`. -/
lemma area_succ (A A' : ℝ) (n : ℕ)
    (h : bekensteinHawking A = log (Fintype.card (Fin n → Bool)))
    (h' : bekensteinHawking A' = log (Fintype.card (Fin (n + 1) → Bool))) :
    A' - A = 4 * log 2 := by
  rw [area_of_bits A n h, area_of_bits A' (n + 1) h']; push_cast; ring

/-- The area per bit, `4 log 2`, is between 2 and 3 Planck areas. -/
lemma area_per_bit_bounds : 2 < 4 * log 2 ∧ 4 * log 2 < 3 := by
  have h1 := log_two_gt_d9
  have h2 := log_two_lt_d9
  constructor <;> linarith

/-- A Schwarzschild black hole of mass `M` has horizon area `16πM²` and entropy `4πM²`. -/
lemma entropy_schwarzschild (M : ℝ) : bekensteinHawking (16 * π * M ^ 2) = 4 * π * M ^ 2 := by
  unfold bekensteinHawking; ring

end EntropyBits
