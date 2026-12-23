/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
/-!
# The Witten SU(2) anomaly index

An `SU(2)` gauge theory with left-handed Weyl fermions is consistent only if the sum of
`2T(R)` over the fermions is even; this sum is odd exactly for isospins `1/2, 5/2, 9/2, …`.

## i. Overview

Witten showed that an `SU(2)` gauge theory with an odd number of left-handed fermion
doublets is inconsistent, because `π₄(SU(2)) = ℤ/2`. For a general representation the
anomaly is the parity of `2T(R)`, twice the Dynkin index normalized by `T(1/2) = 1/2`. For
isospin `j = n/2` the index is `T = j(j + 1)(2j + 1)/3`, so `2T = n(n + 1)(n + 2)/6`.

This file proves that `2T` is odd exactly when `n ≡ 1 (mod 4)`, that is for isospins
`1/2, 5/2, 9/2, …`. In particular the adjoint (isospin 1) and isospin `3/2` do not contribute.
One Standard Model generation has total index 4, three colours of the quark doublet and one
lepton doublet, so it is free of the Witten anomaly.

The statement that the parity of the total index is the anomaly is cited, not proved.

## ii. Key results

- `WittenSU2.twoIndex` : `2T` for isospin `n/2`.
- `WittenSU2.twoIndex_add_twelve` : the index changes by an even number when `n` grows by 12.
- `WittenSU2.twoIndex_odd_iff` : `2T` is odd exactly when `n ≡ 1 (mod 4)`.
- `WittenSU2.standardModel_even` : one Standard Model generation is anomaly free.

## iii. Table of contents

- A. The index of an isospin representation
- B. Which representations contribute
- C. The Standard Model

## iv. References

- E. Witten, *An SU(2) anomaly*, Phys. Lett. B 117 (1982) 324.

-/

@[expose] public section

namespace WittenSU2

/-!

## A. The index of an isospin representation

-/

/-- Twice the Dynkin index of the isospin `n/2` representation, `n(n + 1)(n + 2)/6`,
  normalized so that the doublet has `2T = 1`. -/
def twoIndex (n : ℕ) : ℕ := n * (n + 1) * (n + 2) / 6

lemma twoIndex_doublet : twoIndex 1 = 1 := rfl

lemma twoIndex_adjoint : twoIndex 2 = 4 := rfl

/-- Raising `n` by 12 adds the even number `2 (3n² + 42n + 182)` to the index. -/
lemma twoIndex_add_twelve (n : ℕ) :
    twoIndex (n + 12) = twoIndex n + 2 * (3 * n ^ 2 + 42 * n + 182) := by
  unfold twoIndex
  have h : (n + 12) * (n + 12 + 1) * (n + 12 + 2) =
      n * (n + 1) * (n + 2) + 6 * (2 * (3 * n ^ 2 + 42 * n + 182)) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

/-!

## B. Which representations contribute

-/

/-- The index `2T` of isospin `n/2` is odd exactly when `n ≡ 1 (mod 4)`. -/
lemma twoIndex_odd_iff (n : ℕ) : twoIndex n % 2 = 1 ↔ n % 4 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 12 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      have := ih m (by omega)
      rw [twoIndex_add_twelve]
      omega

/-- Isospin `3/2` does not contribute to the Witten anomaly. -/
lemma twoIndex_three_halves : twoIndex 3 % 2 = 0 := rfl

/-!

## C. The Standard Model

-/

/-- The total index of a list of fermions, each given by its multiplicity (colours) and
  `n = 2j`. -/
def totalIndex (l : List (ℕ × ℕ)) : ℕ := (l.map fun p => p.1 * twoIndex p.2).sum

/-- One Standard Model generation, `Q, uᶜ, dᶜ, L, eᶜ`, with colour multiplicities and
  isospins, has total index 4, which is even. -/
lemma standardModel_even :
    totalIndex [(3, 1), (3, 0), (3, 0), (1, 1), (1, 0)] = 4 ∧ 4 % 2 = 0 := by
  decide

/-- A single extra lepton doublet would make the theory anomalous. -/
lemma standardModel_extra_doublet_odd :
    totalIndex [(3, 1), (3, 0), (3, 0), (1, 1), (1, 0), (1, 1)] % 2 = 1 := by decide

end WittenSU2
