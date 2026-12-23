/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.GroupTheory.Perm.Basic
/-!
# The Myrheim-Meyer ordering fraction

The fraction of causally related pairs among points sprinkled into a Minkowski interval
measures the dimension: it is `1/2` in two dimensions, `8/35` in three and `1/10` in four.

## i. Overview

For points sprinkled at random into a causal diamond of `d`-dimensional Minkowski space, the
expected fraction of pairs that are causally related is the Myrheim-Meyer function
`f(d) = Γ(d + 1) Γ(d/2) / (2 Γ(3d/2))`. Counting related pairs in a causal set therefore
estimates its dimension.

In two dimensions the answer can be checked directly. Light-cone coordinates turn the
causal order of `n` points into a random permutation, two points being related in a given
direction when the permutation preserves their order. Composing with the transposition of
the two points is a bijection between the permutations ordering them one way and the other
way, so exactly half of all permutations relate them in a given direction, matching
`f(2) = 1/2`.

## ii. Key results

- `OrderingFraction.two_mul_card_lt` : half of all permutations order two given points.
- `OrderingFraction.myrheimMeyer` : the ordering fraction as a function of dimension.
- `OrderingFraction.myrheimMeyer_two`, `OrderingFraction.myrheimMeyer_three`,
  `OrderingFraction.myrheimMeyer_four` : the values `1/2`, `8/35` and `1/10`.

## iii. Table of contents

- A. Two dimensions from permutations
- B. The Myrheim-Meyer function

## iv. References

- L. Bombelli, J. Lee, D. Meyer and R. D. Sorkin, *Space-time as a causal set*,
  Phys. Rev. Lett. 59 (1987) 521.
- J. Myrheim, *Statistical geometry*, CERN preprint TH-2538 (1978).

-/

@[expose] public section

namespace OrderingFraction

/-!

## A. Two dimensions from permutations

-/

/-- For two distinct points, exactly half of all permutations put the first before the
  second. -/
lemma two_mul_card_lt {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    2 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i < σ j)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  set A := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i < σ j)
  set B := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j < σ i)
  -- composing with the transposition of `i` and `j` swaps the two orders
  have hAB : A.card = B.card := by
    apply Finset.card_bij (fun σ _ => σ * Equiv.swap i j)
    · intro σ hσ; simp [A, B] at hσ ⊢
      simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hσ
    · intro a _ b _ h; simpa using h
    · intro τ hτ; refine ⟨τ * Equiv.swap i j, ?_, ?_⟩
      · simp [A, B] at hτ ⊢; simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hτ
      · simp [mul_assoc]
  have hU : A ∪ B = Finset.univ := by
    ext σ
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have : σ i ≠ σ j := fun h => hij (σ.injective h)
    omega
  have hD : Disjoint A B := by
    rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
  rw [← Finset.card_univ, ← hU, Finset.card_union_of_disjoint hD, ← hAB]; ring

/-!

## B. The Myrheim-Meyer function

-/

/-- The Myrheim-Meyer ordering fraction `Γ(d + 1) Γ(d/2) / (2 Γ(3d/2))` of a
  `d`-dimensional Minkowski interval. -/
noncomputable def myrheimMeyer (d : ℝ) : ℝ :=
  Real.Gamma (d + 1) * Real.Gamma (d / 2) / (2 * Real.Gamma (3 * d / 2))

/-- `Γ(n + 1) = n!` at a real argument. -/
lemma gamma_nat_add_one (n : ℕ) (x : ℝ) (hx : x = n + 1) : Real.Gamma x = n.factorial := by
  rw [hx, Real.Gamma_nat_eq_factorial]

/-- In two dimensions the fraction is `1/2`, matching `two_mul_card_lt`. -/
lemma myrheimMeyer_two : myrheimMeyer 2 = 1 / 2 := by
  unfold myrheimMeyer
  rw [gamma_nat_add_one 2 _ (by norm_num), gamma_nat_add_one 0 _ (by norm_num),
    gamma_nat_add_one 2 _ (by norm_num)]
  norm_num [Nat.factorial]

/-- In three dimensions the fraction is `8/35`, using `Γ(3/2) = √π/2` and
  `Γ(9/2) = 105√π/16`. -/
lemma myrheimMeyer_three : myrheimMeyer 3 = 8 / 35 := by
  have h12 : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have step : ∀ x : ℝ, 0 < x → Real.Gamma (x + 1) = x * Real.Gamma x :=
    fun x hx => Real.Gamma_add_one hx.ne'
  have g32 : Real.Gamma (3 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, step _ (by norm_num), h12]
  have g52 : Real.Gamma (5 / 2) = 3 / 2 * Real.Gamma (3 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, step _ (by norm_num)]
  have g72 : Real.Gamma (7 / 2) = 5 / 2 * Real.Gamma (5 / 2) := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, step _ (by norm_num)]
  have g92 : Real.Gamma (9 / 2) = 7 / 2 * Real.Gamma (7 / 2) := by
    rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, step _ (by norm_num)]
  unfold myrheimMeyer
  rw [gamma_nat_add_one 3 _ (by norm_num), show (3 : ℝ) / 2 = 3 / 2 from rfl,
    show (3 * 3 / 2 : ℝ) = 9 / 2 by norm_num, g92, g72, g52, g32]
  field_simp
  norm_num [Nat.factorial]

/-- In four dimensions the fraction is `1/10`, so counting related pairs tells two
  dimensions from four. -/
lemma myrheimMeyer_four : myrheimMeyer 4 = 1 / 10 := by
  unfold myrheimMeyer
  rw [gamma_nat_add_one 4 _ (by norm_num), gamma_nat_add_one 1 _ (by norm_num),
    gamma_nat_add_one 5 _ (by norm_num)]
  norm_num [Nat.factorial]

end OrderingFraction
