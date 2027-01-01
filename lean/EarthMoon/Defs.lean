import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ambient Definitions for the Earth–Moon $M \le 11$ Formalization

This file defines the public mathematical concepts shared with `Challenge.lean`:

1. **`PlanarMap`, `IsPlanar`, `IsBiplanar`:** Combinatorial genus-$0$ (Edmonds–Heffter)
   dart rotation systems on finite simple graphs, with componentwise Euler sphere identity,
   and disjoint two-layer planar edge partitions.
2. **`SphereTriangulation`:** Connected simple graphs on $|V| \ge 4$ equipped with a
   genus-$0$ planar map whose directed facial walks all have period $3$.
3. **`EdgeOrientation`, `graphPolynomial`, `CapFails`:** Arbitrary per-edge subtraction
   orders on a simple graph, the signed edge-difference polynomial
   $P_G(x) = \prod_{uv \in E(G)} (x_u - x_v) \in \mathbb{Q}[x_V]$ on shared vertex
   variables, and cap-$a$ vanishing.
4. **`IsChoosable`:** Graph $k$-choosability (list colorability from arbitrary lists of
   size at least $k$, alongside Mathlib's `SimpleGraph.Colorable`).
-/

namespace EarthMoon

open SimpleGraph

/-- The fixed-point-free edge-reversal permutation `(u → v) ↦ (v → u)` on darts of `H`. -/
def dartSymmEquiv {V : Type*} (H : SimpleGraph V) : Equiv.Perm H.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv d := d.symm_symm
  right_inv d := d.symm_symm

/-- Equivalence relation grouping darts of `H` into directed facial walks (orbits of `facePerm`). -/
def FaceSetoid {V : Type*} (H : SimpleGraph V) (facePerm : Equiv.Perm H.Dart) :
    Setoid H.Dart where
  r d₁ d₂ := facePerm.SameCycle d₁ d₂
  iseqv :=
    { refl := fun d => Equiv.Perm.SameCycle.refl facePerm d
      symm := fun h => Equiv.Perm.SameCycle.symm h
      trans := fun h₁ h₂ => Equiv.Perm.SameCycle.trans h₁ h₂ }

/-- An Edmonds–Heffter genus-$0$ combinatorial rotation system on a finite simple graph `H`.
    Every non-isolated connected component satisfies $V_C - E_C + F_C = 2$ (and every isolated
    vertex contributes $1$ to $V$ and $0$ to $E, F$). Since every connected orientable map has
    $V_C - E_C + F_C \le 2$, the global sum identity holds iff every component has genus $0$. -/
structure PlanarMap {V : Type*} [Fintype V] (H : SimpleGraph V) where
  /-- Cyclic permutation of darts around each source vertex. -/
  rot : Equiv.Perm H.Dart
  /-- `rot` preserves the source vertex of every dart. -/
  rot_fst : ∀ d : H.Dart, (rot d).fst = d.fst
  /-- `rot` acts as a single cycle on all darts sharing a source vertex. -/
  rot_single_cycle : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂
  /-- Componentwise Euler genus-$0$ identity across isolated and non-isolated components. -/
  euler_genus_zero :
    let facePerm := (dartSymmEquiv H).trans rot
    let numFaces := Nat.card (Quotient (FaceSetoid H facePerm))
    let cIso := Nat.card { v : V // ∀ w : V, ¬ H.Adj v w }
    let cNonIso := Nat.card H.ConnectedComponent - cIso
    Nat.card V + numFaces = Nat.card H.edgeSet + 2 * cNonIso + cIso

/-- A finite simple graph `H` is planar if it admits a genus-$0$ combinatorial rotation map. -/
def IsPlanar {V : Type*} [Fintype V] (H : SimpleGraph V) : Prop :=
  Nonempty (PlanarMap H)

/-- A finite simple graph `G` is biplanar (thickness at most two) if its edge set partitions
    disjointly into two planar spanning subgraphs `G₁` and `G₂`. -/
def IsBiplanar {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ G₁ G₂ : SimpleGraph V, IsPlanar G₁ ∧ IsPlanar G₂ ∧ Disjoint G₁ G₂ ∧ G₁ ⊔ G₂ = G

/-- A simple combinatorial sphere triangulation on `V` (`|V| ≥ 4`): a connected simple graph
    with a genus-$0$ planar map whose every directed facial walk has period $3$. -/
structure SphereTriangulation (V : Type*) [Fintype V] where
  card_ge_four : 4 ≤ Fintype.card V
  graph : SimpleGraph V
  connected : graph.Connected
  map : PlanarMap graph
  facePerm_cubed : ∀ d : graph.Dart, (((dartSymmEquiv graph).trans map.rot)^[3]) d = d

/-- A choice of subtraction order (directed edge orientation) for each undirected edge of `G`. -/
structure EdgeOrientation {V : Type*} (G : SimpleGraph V) where
  chooseDart : G.edgeSet → G.Dart
  edge_eq : ∀ e : G.edgeSet, (chooseDart e).edge = e.1

/-- The rational signed edge-difference polynomial $P_G(x) = \prod_{e \in E(G)} (x_u - x_v)$
    on one shared variable per vertex across the whole graph `G`. -/
noncomputable def graphPolynomial {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ω : EdgeOrientation G) : MvPolynomial V ℚ := by
  classical
  exact ∏ e : G.edgeSet,
    (MvPolynomial.X (ω.chooseDart e).fst - MvPolynomial.X (ω.chooseDart e).snd)

/-- A multivariate polynomial `P` fails cap `a : V → ℕ` when every collected monomial coefficient
    within the box `0 ≤ α_v ≤ a_v` vanishes (equivalently, `P` lies in `⟨x_v^(a_v + 1)⟩`). -/
def CapFails {V : Type*} (a : V → ℕ) (P : MvPolynomial V ℚ) : Prop :=
  ∀ α : V →₀ ℕ, (∀ v : V, α v ≤ a v) → P.coeff α = 0

/-- A graph `G` is `k`-choosable ($\chi_\ell(G) \le k$) if for every assignment of finite color
    lists `L v` of size at least `k`, there exists a proper list coloring `c v ∈ L v`. -/
def IsChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ {α : Type} (L : V → Finset α), (∀ v : V, k ≤ (L v).card) →
    ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

end EarthMoon
