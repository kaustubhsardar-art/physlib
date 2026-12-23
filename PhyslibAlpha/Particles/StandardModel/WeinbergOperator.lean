/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.String.Basic
/-!
# The Weinberg operator is the unique dimension five operator of the Standard Model

Among gauge invariant operators built from two Standard Model fermions and two Higgs fields,
only `L L H H` survives, which gives neutrinos a Majorana mass.

## i. Overview

A dimension five operator `ψ_a ψ_b H H`, `ψ_a ψ_b H H†` or `ψ_a ψ_b H† H†` with two
left-handed Weyl fermions is a Lorentz scalar, so gauge invariance decides which are
allowed. Each fermion of one generation, written as a left-handed field, carries an
`SU(3)` representation (singlet, triplet or antitriplet), an `SU(2)` representation
(singlet or doublet) and a hypercharge. The pair must be an `SU(3)` singlet, so either both
fermions are colour singlets or one is a triplet and the other an antitriplet. Together
with the Higgs doublets it must contain an even number of `SU(2)` doublets. Its
hypercharge `6Y` must be `-6`, `0` or `6`, cancelled by `H† H†`, `H H†` or `H H`.

Checking all 15 unordered pairs of the five fermion fields shows that only the lepton
doublet pair `L L` passes. The check fixes which field content is allowed; the explicit
`SU(2)` contraction `(L ε H)(L ε H)` is then the standard Weinberg operator.

## ii. Key results

- `WeinbergOperator.fermions` : one generation of left-handed fermions.
- `WeinbergOperator.allowed` : the gauge invariance test for a pair.
- `WeinbergOperator.allowed_pairs` : only `L L` is allowed.
- `WeinbergOperator.not_allowed_without_higgs` : no pair is allowed without Higgs fields,
  so a bare Majorana mass for the neutrino is forbidden.

## iii. Table of contents

- A. The fermion content
- B. The gauge invariance test

## iv. References

- S. Weinberg, *Baryon and lepton nonconserving processes*, Phys. Rev. Lett. 43 (1979)
  1566.

-/

@[expose] public section

namespace WeinbergOperator

/-!

## A. The fermion content

-/

/-- A left-handed fermion of the Standard Model: its name, its colour representation
  (`1` triplet, `-1` antitriplet, `0` singlet), its `SU(2)` dimension and its hypercharge
  `6Y`. -/
structure Fermion where
  /-- The name of the field. -/
  name : String
  /-- The colour representation: `1` triplet, `-1` antitriplet, `0` singlet. -/
  colour : ℤ
  /-- The `SU(2)` dimension, `1` or `2`. -/
  isospin : ℕ
  /-- Six times the hypercharge. -/
  hyper : ℤ
deriving DecidableEq

/-- One generation: the quark doublet `Q`, the antiquarks `uᶜ` and `dᶜ`, the lepton doublet
  `L` and the antilepton `eᶜ`. -/
def fermions : List Fermion :=
  [⟨"Q", 1, 2, 1⟩, ⟨"uc", -1, 1, -4⟩, ⟨"dc", -1, 1, 2⟩, ⟨"L", 0, 2, -3⟩, ⟨"ec", 0, 1, 6⟩]

/-- The unordered pairs of a list, an element paired with itself included. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => (a, a) :: l.map (fun b => (a, b)) ++ pairs l

/-- All 15 unordered pairs of fermion fields. -/
def allPairs : List (Fermion × Fermion) := pairs fermions

lemma allPairs_length : allPairs.length = 15 := by decide +kernel

/-!

## B. The gauge invariance test

-/

/-- A pair is a colour singlet: both colour singlets, or a triplet with an antitriplet. -/
def colourSinglet (a b : Fermion) : Bool :=
  (a.colour == 0 && b.colour == 0) || (a.colour + b.colour == 0 && a.colour != 0)

/-- The `SU(2)` test: with `h` Higgs doublets the total number of doublets is even. -/
def su2Even (a b : Fermion) (h : ℕ) : Bool :=
  ((if a.isospin = 2 then 1 else 0) + (if b.isospin = 2 then 1 else 0) + h) % 2 == 0

/-- A pair with two Higgs fields is gauge invariant: colour singlet, even number of
  doublets, and `6Y ∈ {-6, 0, 6}` so that `H H`, `H H†` or `H† H†` cancels it. -/
def allowed (a b : Fermion) : Bool :=
  colourSinglet a b && su2Even a b 2 &&
    (a.hyper + b.hyper == -6 || a.hyper + b.hyper == 0 || a.hyper + b.hyper == 6)

/-- Only the lepton doublet pair `L L` passes: the Weinberg operator is the unique
  dimension five operator. -/
lemma allowed_pairs :
    (allPairs.filter fun p => allowed p.1 p.2).map (fun p => (p.1.name, p.2.name)) =
      [("L", "L")] := by decide +kernel

/-- Without Higgs fields no pair is gauge invariant, so a bare Majorana mass `ν ν` is
  forbidden and the neutrino mass must come through the Higgs. -/
lemma not_allowed_without_higgs :
    allPairs.all (fun p => !(colourSinglet p.1 p.2 && su2Even p.1 p.2 0 &&
      p.1.hyper + p.2.hyper == 0)) = true := by decide +kernel

end WeinbergOperator
