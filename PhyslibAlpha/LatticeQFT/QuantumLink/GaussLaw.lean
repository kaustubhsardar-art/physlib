/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Tactic.Ring
/-!
# Gauss's law in the U(1) quantum link model on any graph

Matter hopping along a link of a finite directed graph preserves Gauss's law at every
vertex and conserves the total charge.

## i. Overview

In a U(1) lattice gauge theory on a finite directed graph, each edge (link) carries an
integer electric flux `E` and each vertex a charge `Q`. Gauss's law at a vertex says that
the flux out minus the flux in equals the charge. The gauge invariant hopping term
`ψ†_{src} U ψ_{dst}` moves one unit of charge from the target vertex of a link to its source
and raises the flux on the link by one; its inverse does the opposite. Both preserve the
Gauss law divergence at every vertex, and both conserve the total charge. This holds on any
finite graph, not only on a regular lattice, which is the setting of quantum link models
where the flux on a link is a finite quantum system.

## ii. Key results

- `QuantumLinkU1.divergence_hop` : hopping preserves the Gauss law divergence.
- `QuantumLinkU1.divergence_unhop` : so does the inverse hop.
- `QuantumLinkU1.unhop_hop` : the inverse hop undoes the hop.
- `QuantumLinkU1.sum_charge_hop` : hopping conserves the total charge.

## iii. Table of contents

- A. Graphs, fluxes and charges
- B. Hopping preserves Gauss's law

## iv. References

- S. Chandrasekharan and U.-J. Wiese, *Quantum link models: a discrete approach to gauge
  theories*, Nucl. Phys. B 492 (1997) 455.

-/

@[expose] public section

namespace QuantumLinkU1

/-!

## A. Graphs, fluxes and charges

-/

/-- A finite directed graph: each edge has a source and a target vertex. -/
structure DiGraph (V Ed : Type*) where
  /-- The source vertex of an edge. -/
  src : Ed → V
  /-- The target vertex of an edge. -/
  dst : Ed → V

/-- A configuration: an integer flux on every edge and an integer charge on every vertex. -/
structure Config (V Ed : Type*) where
  /-- The electric flux on each edge. -/
  flux : Ed → ℤ
  /-- The charge on each vertex. -/
  charge : V → ℤ

variable {V Ed : Type*} [Fintype Ed] [DecidableEq V] [DecidableEq Ed]

/-- The Gauss law divergence at a vertex: flux out, minus flux in, minus charge. -/
def divergence (G : DiGraph V Ed) (s : Config V Ed) (v : V) : ℤ :=
  (∑ e, if G.src e = v then s.flux e else 0) - (∑ e, if G.dst e = v then s.flux e else 0) -
    s.charge v

/-- Hopping along `e₀` by `n` units (`n = 1` the hop, `n = -1` its inverse): the flux on
  `e₀` changes by `n`, and `n` units of charge move from its target to its source. -/
def hopBy (G : DiGraph V Ed) (s : Config V Ed) (e₀ : Ed) (n : ℤ) : Config V Ed where
  flux := fun e => s.flux e + if e = e₀ then n else 0
  charge := fun v => s.charge v + (if G.src e₀ = v then n else 0) - (if G.dst e₀ = v then n else 0)

/-- The hop `ψ†_{src} U ψ_{dst}` along `e₀`. -/
def hop (G : DiGraph V Ed) (s : Config V Ed) (e₀ : Ed) : Config V Ed := hopBy G s e₀ 1

/-- The inverse hop `ψ†_{dst} U† ψ_{src}` along `e₀`. -/
def unhop (G : DiGraph V Ed) (s : Config V Ed) (e₀ : Ed) : Config V Ed := hopBy G s e₀ (-1)

omit [DecidableEq V] in
/-- Changing the flux on one edge by `n` changes a restricted sum over edges by `n` times
  whether that edge is included. -/
lemma sum_ite_add_single (f : Ed → ℤ) (e₀ : Ed) (n : ℤ) (P : Ed → Prop) [DecidablePred P] :
    (∑ e, if P e then f e + (if e = e₀ then n else 0) else 0) =
      (∑ e, if P e then f e else 0) + (if P e₀ then n else 0) := by
  rw [show (if P e₀ then n else 0) = ∑ e, if e = e₀ then (if P e then n else 0) else 0 by simp]
  rw [← Finset.sum_add_distrib]; congr 1; funext e
  by_cases he : e = e₀
  · subst he; by_cases h : P e <;> simp [h]
  · simp [he]

/-!

## B. Hopping preserves Gauss's law

-/

/-- Hopping by any amount preserves the Gauss law divergence at every vertex. -/
lemma divergence_hopBy (G : DiGraph V Ed) (s : Config V Ed) (e₀ : Ed) (n : ℤ) (v : V) :
    divergence G (hopBy G s e₀ n) v = divergence G s v := by
  simp only [divergence, hopBy]
  rw [sum_ite_add_single s.flux e₀ n (fun e => G.src e = v),
    sum_ite_add_single s.flux e₀ n (fun e => G.dst e = v)]
  by_cases a : G.src e₀ = v <;> by_cases b : G.dst e₀ = v <;> simp [a, b] <;> ring

/-- The hop preserves Gauss's law. -/
lemma divergence_hop (G : DiGraph V Ed) (s : Config V Ed) (e₀ : Ed) (v : V) :
    divergence G (hop G s e₀) v = divergence G s v := divergence_hopBy G s e₀ 1 v

/-- The inverse hop preserves Gauss's law. -/
lemma divergence_unhop (G : DiGraph V Ed) (s : Config V Ed) (e₀ : Ed) (v : V) :
    divergence G (unhop G s e₀) v = divergence G s v := divergence_hopBy G s e₀ (-1) v

omit [Fintype Ed] in
/-- The inverse hop undoes the hop. -/
lemma unhop_hop (G : DiGraph V Ed) (s : Config V Ed) (e₀ : Ed) :
    unhop G (hop G s e₀) e₀ = s := by
  cases s
  simp only [unhop, hop, hopBy, Config.mk.injEq]
  constructor <;> funext x <;> split_ifs <;> ring

omit [Fintype Ed] in
/-- Hopping conserves the total charge. -/
lemma sum_charge_hop [Fintype V] (G : DiGraph V Ed) (s : Config V Ed) (e₀ : Ed) (n : ℤ) :
    ∑ v, (hopBy G s e₀ n).charge v = ∑ v, s.charge v := by
  simp only [hopBy]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

end QuantumLinkU1
