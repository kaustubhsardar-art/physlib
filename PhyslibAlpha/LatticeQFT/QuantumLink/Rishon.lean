/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
/-!
# Rishon links of SU(N) quantum link models

A non-abelian quantum link built from fermionic rishons is a finite quantum system: the
link operators conserve the rishon number, and with `k` rishons on the `2N` modes the link
space has dimension `C(2N, k)`.

## i. Overview

In a quantum link model of an `SU(N)` gauge theory, each link carries `N` fermionic modes at
its left end and `N` at its right end, the rishons. The link operator `U^{ab} = c_a c_b†`
moves a rishon of colour `b` from the right end to colour `a` at the left end, so it
conserves the total number of rishons on the link. Fixing that number to `k` leaves a link
space spanned by the `k`-element subsets of the `2N` modes, of dimension `C(2N, k)`. With
`k = N`, the usual choice, an `SU(2)` link has 6 states and an `SU(3)` link 20.

## ii. Key results

- `Rishon.card_apply` : the link operator conserves the rishon number.
- `Rishon.card_linkSpace` : the link space with `k` rishons has `C(2N, k)` states.
- `Rishon.card_linkSpace_su2`, `Rishon.card_linkSpace_su3` : 6 and 20 states at half
  filling.

## iii. Table of contents

- A. Rishon configurations and the link operator
- B. The link space

## iv. References

- R. Brower, S. Chandrasekharan and U.-J. Wiese, *QCD as a quantum link model*,
  Phys. Rev. D 60 (1999) 094502.

-/

@[expose] public section

namespace Rishon

/-!

## A. Rishon configurations and the link operator

-/

/-- The occupied rishon modes on an `SU(N)` link: colours at the left end and at the right
  end. -/
structure Link (N : ℕ) where
  /-- Occupied colours at the left end. -/
  left : Finset (Fin N)
  /-- Occupied colours at the right end. -/
  right : Finset (Fin N)

/-- The number of rishons on a link. -/
def Link.count {N : ℕ} (l : Link N) : ℕ := l.left.card + l.right.card

/-- The link operator `U^{ab} = c_a c_b†` acting on a configuration where colour `b` is
  occupied on the right and colour `a` is empty on the left. -/
def apply {N : ℕ} (l : Link N) (a b : Fin N) : Link N :=
  ⟨insert a l.left, l.right.erase b⟩

/-- The link operator conserves the number of rishons. -/
lemma card_apply {N : ℕ} (l : Link N) (a b : Fin N) (hb : b ∈ l.right) (ha : a ∉ l.left) :
    (apply l a b).count = l.count := by
  simp only [apply, Link.count]
  rw [Finset.card_insert_of_notMem ha, Finset.card_erase_of_mem hb]
  have := Finset.card_pos.mpr ⟨b, hb⟩
  omega

/-!

## B. The link space

-/

/-- The basis of the link space with `k` rishons: the `k`-element sets of modes, a mode
  being a left colour (`Sum.inl`) or a right colour (`Sum.inr`). -/
def linkSpace (N k : ℕ) : Finset (Finset (Fin N ⊕ Fin N)) :=
  Finset.powersetCard k Finset.univ

/-- The link space with `k` rishons has `C(2N, k)` states. -/
lemma card_linkSpace (N k : ℕ) : (linkSpace N k).card = Nat.choose (2 * N) k := by
  simp only [linkSpace, Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin]
  congr 1; omega

/-- At half filling an `SU(2)` link has 6 states, about 2.6 qubits. -/
lemma card_linkSpace_su2 : (linkSpace 2 2).card = 6 := by
  rw [card_linkSpace]; decide

/-- At half filling an `SU(3)` link has 20 states, about 4.3 qubits. -/
lemma card_linkSpace_su3 : (linkSpace 3 3).card = 20 := by
  rw [card_linkSpace]; decide

end Rishon
