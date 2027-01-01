import EarthMoon.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Classical Finite SimpleGraph Helpers

DecidableRel-free wrappers for degrees, neighborhoods, induced edge counts, and cut counts
on finite `SimpleGraph`s so downstream theorem signatures avoid `DecidableRel` diamonds.
-/

namespace EarthMoon

open SimpleGraph

/-- Degree of vertex `v` in `G` (without requiring a `[DecidableRel G.Adj]` argument). -/
noncomputable def deg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.neighborSet v)

/-- Number of undirected edges of `G`. -/
noncomputable def numEdges {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.card G.edgeSet

/-- Neighborhood of `v` in `G` as a `Finset V`. -/
noncomputable def NFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact G.neighborFinset v

/-- Number of neighbors of `v` inside `S : Finset V`. -/
noncomputable def degIn {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  Nat.card { u : V // u ∈ S ∧ G.Adj v u }

/-- Number of edges of `G` with both endpoints in `S : Finset V`. -/
noncomputable def inducedEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (G.induce (S : Set V)).edgeSet

/-- Number of edges of `G` between `A` and `B` (for disjoint `A, B : Finset V`). -/
noncomputable def cutEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  Nat.card { p : V × V // p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 }

/-- Hereditary subset excess cap `K(m) = min(4m, 11)`. -/
def excessCapK (m : ℕ) : ℕ :=
  min (4 * m) 11

/-- Two vertex subsets `A` and `B` are anticomplete in `G` if no edge joins `A` to `B`. -/
def IsAnticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → ¬ G.Adj a b

/-- Vertex set `A` is complete to `B` in `G` if every `a ∈ A` and `b ∈ B` (`a ≠ b`) are adjacent. -/
def IsCompleteBetween {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃b : V⦄, b ∈ B → a ≠ b → G.Adj a b

/-- An ordered list `[v₁, ..., v_k]` of pairwise distinct vertices induces a chordless path in `G`. -/
def IsInducedPath {V : Type*} (G : SimpleGraph V) (vs : List V) : Prop :=
  vs.Nodup ∧
    ∀ (i j : Fin vs.length),
      G.Adj (vs.get i) (vs.get j) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)

/-- Canonical restriction of an edge orientation `ω` of `G` to an induced subgraph `G.induce S`. -/
noncomputable def induceOrientation {V : Type*} (G : SimpleGraph V)
    (ω : EdgeOrientation G) (S : Set V) : EdgeOrientation (G.induce S) where
  chooseDart e := by
    classical
    rcases e with ⟨e₀, he₀⟩
    have hmap : Sym2.map (Subtype.val : S → V) e₀ ∈ G.edgeSet := by
      induction e₀ using Sym2.ind with
      | _ u w => exact he₀
    let d := ω.chooseDart ⟨Sym2.map Subtype.val e₀, hmap⟩
    have hd : d.edge = Sym2.map Subtype.val e₀ := ω.edge_eq ⟨_, hmap⟩
    have hmem : d.fst ∈ S ∧ d.snd ∈ S := by
      induction e₀ using Sym2.ind with
      | _ u w =>
        have hpair : s(d.fst, d.snd) = s(u.1, w.1) := hd
        rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ u.2, h2 ▸ w.2⟩
        · exact ⟨h1 ▸ w.2, h2 ▸ u.2⟩
    exact ⟨(⟨d.fst, hmem.1⟩, ⟨d.snd, hmem.2⟩), d.adj⟩
  edge_eq e := by
    classical
    rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ u w =>
      have hmap : s(u.1, w.1) ∈ G.edgeSet := he₀
      have hd : (ω.chooseDart ⟨s(u.1, w.1), hmap⟩).edge = s(u.1, w.1) :=
        ω.edge_eq ⟨s(u.1, w.1), hmap⟩
      rcases Sym2.eq_iff.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · apply Sym2.eq_iff.mpr; left
        exact ⟨Subtype.ext h1, Subtype.ext h2⟩
      · apply Sym2.eq_iff.mpr; right
        exact ⟨Subtype.ext h1, Subtype.ext h2⟩

end EarthMoon
