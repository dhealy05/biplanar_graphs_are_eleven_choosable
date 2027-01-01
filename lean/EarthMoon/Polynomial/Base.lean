import EarthMoon.Planar.NoBiplanarK9
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Capped Polynomial Ideals, Loaded Minima, and Charged Restrictions

Main declarations:
- `EarthMoon.LoadedMinFailure`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

/-- The capped monomial ideal `I_a = ⟨x_v^(a_v + 1) : v ∈ V⟩ ⊆ ℚ[x_V]` for `a : V → ℕ`. -/
noncomputable def cappedIdeal {V : Type*} (a : V → ℕ) : Ideal (MvPolynomial V ℚ) :=
  Ideal.span (Set.range fun v : V => (MvPolynomial.X v : MvPolynomial V ℚ) ^ (a v + 1))

/-- Integer-cap failure `F ∈ I_a` (equal to `⊤` whenever `a v < 0` for some `v`). -/
def CapFailsInt {V : Type*} (a : V → ℤ) (F : MvPolynomial V ℚ) : Prop :=
  (∃ v : V, a v < 0) ∨
    (∀ α : V →₀ ℕ, (∀ v : V, (α v : ℤ) ≤ a v) → F.coeff α = 0)

/-- Simple graph `G` fails at integer caps `a : V → ℤ` for all edge orientations. -/
def GraphCapFailsInt {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V → ℤ) : Prop :=
  ∀ ω : EdgeOrientation G, CapFailsInt a (graphPolynomial G ω)

/-- Simple graph `G` fails at nonnegative caps `a : V → ℕ` for all edge orientations. -/
def GraphCapFails {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V → ℕ) : Prop :=
  ∀ ω : EdgeOrientation G, CapFails a (graphPolynomial G ω)

/-- Simple graph `G` survives at integer caps `a : V → ℤ` (for every orientation `ω`,
    some collected coefficient within `0 ≤ α_v ≤ a_v` is nonzero). -/
def GraphCapSurvivesInt {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V → ℤ) : Prop :=
  (∀ v : V, 0 ≤ a v) ∧
    ∀ ω : EdgeOrientation G, ∃ α : V →₀ ℕ,
      (∀ v : V, (α v : ℤ) ≤ a v) ∧ (graphPolynomial G ω).coeff α ≠ 0

/-- Subset `U` of `G` pays integer demand vector `c : V → ℤ` if `U` is nonempty and `P_{G[U]}`
    has a nonzero collected coefficient `θ` with `θ_u ≥ c_u` for all `u ∈ U`. -/
def PaysDemands {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (c : V → ℤ) : Prop :=
  U.Nonempty ∧
    ∀ ω : EdgeOrientation (G.induce (U : Set V)),
      ∃ θ : { u : V // u ∈ U } →₀ ℕ,
        (graphPolynomial (G.induce (U : Set V)) ω).coeff θ ≠ 0 ∧
          ∀ u : { u : V // u ∈ U }, c u.1 ≤ (θ u : ℤ)

/-- Subset `U` of `G` admits a row `θ` of `P_{G[U]}` that has shortfall `k` solely at `i ∈ U`. -/
def HasShortRow {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (i : { u : V // u ∈ U }) (k : ℕ) (c : V → ℤ) : Prop :=
  ∀ ω : EdgeOrientation (G.induce (U : Set V)),
    ∃ θ : { u : V // u ∈ U } →₀ ℕ,
      (graphPolynomial (G.induce (U : Set V)) ω).coeff θ ≠ 0 ∧
        (θ i : ℤ) = c i.1 - (k : ℤ) ∧
        ∀ j : { u : V // u ∈ U }, j ≠ i → c j.1 ≤ (θ j : ℤ)

/-- A finite loopless multigraph on `V`, represented by symmetric edge multiplicities `μ(u, w)`. -/
structure MultiGraph (V : Type*) where
  mult : V → V → ℕ
  symm : ∀ u v : V, mult u v = mult v u
  loopless : ∀ v : V, mult v v = 0

/-- Unsigned canonical multigraph polynomial (up to global sign, selecting unordered pairs via a
    chosen linear order on `V`) for cap-failure testing on `MultiGraph V`. -/
noncomputable def multiGraphCapFails {V : Type*} [Fintype V]
    (G : MultiGraph V) (a : V → ℤ) : Prop :=
  ∀ (r : V → V → Prop),
    (∀ u v : V, u ≠ v → (r u v ↔ ¬ r v u)) →
    CapFailsInt a
      (∏ p : { q : V × V // q.1 ≠ q.2 ∧ r q.1 q.2 },
        (MvPolynomial.X p.1.1 - MvPolynomial.X p.1.2) ^ G.mult p.1.1 p.1.2)

/-- An admissible degree-loss loaded failure `(Y, p)` inside a simple graph `D`. -/
structure AdmissibleLoadedFailure {V : Type*} [Fintype V] (D : SimpleGraph V) where
  verts : Finset V
  load : { v : V // v ∈ verts } → ℕ
  load_le_ten : ∀ v : { v : V // v ∈ verts }, load v ≤ 10
  load_le_deg_loss :
    ∀ v : { v : V // v ∈ verts },
      load v + deg (D.induce (verts : Set V)) v ≤ deg D v.1
  subset_budget :
    ∀ Z : Finset { v : V // v ∈ verts },
      inducedEdges (D.induce (verts : Set V)) Z + (∑ u ∈ Z, load u) ≤
        6 * Z.card + excessCapK Z.card
  fails_loaded_caps :
    GraphCapFails (D.induce (verts : Set V)) (fun v => 10 - load v)

/-- **Definition: Least-Order Loaded Failure `(Y, p)` Inside `D`.**
    Bundles a biplanar cap-10 failure `D` together with an `AdmissibleLoadedFailure D` minimizing
    `|V(Y)|` over all admissible loaded failures in `D`. -/
structure LoadedMinFailure {V : Type*} [Fintype V] (D : SimpleGraph V)
    extends AdmissibleLoadedFailure D where
  isBiplanar_D : IsBiplanar D
  capTenFail_D : GraphCapFails D (fun _ => 10)
  least_order : ∀ F' : AdmissibleLoadedFailure D, verts.card ≤ F'.verts.card

namespace LoadedMinFailure

variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

/-- Vertex type `V(Y)` of the least-order loaded failure `M`. -/
abbrev Vert : Type _ := { v : V // v ∈ M.verts }

/-- Induced simple graph `Y = D[V(Y)]`. -/
def Y : SimpleGraph M.Vert := D.induce (M.verts : Set V)

/-- Loaded vertex cap `a_v = 10 - p_v`. -/
def cap (v : M.Vert) : ℕ := 10 - M.load v

/-- Vertex demand `b_v = d_Y(v) + p_v - 10`. -/
noncomputable def demand (v : M.Vert) : ℤ :=
  (deg M.Y v : ℤ) + (M.load v : ℤ) - 10

/-- Subset potential `Δ(X) = 4|X| + b(X) - e_Y(X)`. -/
noncomputable def potential (X : Finset M.Vert) : ℤ :=
  4 * (X.card : ℤ) + (∑ v ∈ X, M.demand v) - (inducedEdges M.Y X : ℤ)

/-- Global excess `h = Δ(Y) = e(Y) + p(Y) - 6|Y|`. -/
noncomputable def excess : ℤ :=
  (numEdges M.Y : ℤ) + (∑ v : M.Vert, (M.load v : ℤ)) - 6 * (M.verts.card : ℤ)

/-- Predicate for unit vertices `L = {v ∈ V(Y) : b_v = 1}`. -/
def IsUnitVert (v : M.Vert) : Prop := M.demand v = 1

/-- Predicate for double vertices `W = {v ∈ V(Y) : b_v = 2}`. -/
def IsDoubleVert (v : M.Vert) : Prop := M.demand v = 2

/-- Predicate for active center vertices `T = {v ∈ V(Y) : b_v ≥ 3}`. -/
def IsCenterVert (v : M.Vert) : Prop := 3 ≤ M.demand v

/-- Predicate for low centers `T₃ = {v ∈ V(Y) : b_v = 3}`. -/
def IsLowCenter (v : M.Vert) : Prop := M.demand v = 3

/-- Predicate for high centers `T_{≥4} = {v ∈ V(Y) : b_v ≥ 4}`. -/
def IsHighCenter (v : M.Vert) : Prop := 4 ≤ M.demand v

/-- Finite set `L` of unit vertices. -/
noncomputable def units : Finset M.Vert := by
  classical exact Finset.univ.filter M.IsUnitVert

/-- Finite set `W` of double vertices. -/
noncomputable def doubles : Finset M.Vert := by
  classical exact Finset.univ.filter M.IsDoubleVert

/-- Finite set `T` of active center vertices. -/
noncomputable def centers : Finset M.Vert := by
  classical exact Finset.univ.filter M.IsCenterVert

/-- Finite set `T₃` of low center vertices. -/
noncomputable def lowCenters : Finset M.Vert := by
  classical exact Finset.univ.filter M.IsLowCenter

/-- Finite set `T_{≥4}` of high center vertices. -/
noncomputable def highCenters : Finset M.Vert := by
  classical exact Finset.univ.filter M.IsHighCenter

/-- Unit `x ∈ L` is isolated in `Y[L]` (`N_Y(x) ∩ L = ∅`). -/
def IsIsolatedUnit (x : M.Vert) : Prop :=
  M.IsUnitVert x ∧ ∀ y : M.Vert, M.IsUnitVert y → ¬ M.Y.Adj x y

/-- Unit `x ∈ L` has a unit mate `y ∈ N_Y(x) ∩ L`. -/
def IsMatedUnit (x : M.Vert) : Prop :=
  M.IsUnitVert x ∧ ∃ y : M.Vert, M.IsUnitVert y ∧ M.Y.Adj x y

/-- Vertex `w` is private to unit `x` among all units in `L` (`N_Y(w) ∩ L = {x}`). -/
def IsPrivateTo (w x : M.Vert) : Prop :=
  ∀ u : M.Vert, M.IsUnitVert u → (M.Y.Adj w u ↔ u = x)

/-- Vertex `w` is exclusive to unit `x` among unit neighbors of `z` (`N_Y(w) ∩ N_Y(z) ∩ L = {x}`). -/
def IsExclusiveAt (z w x : M.Vert) : Prop :=
  ∀ u : M.Vert, M.IsUnitVert u → M.Y.Adj z u → (M.Y.Adj w u ↔ u = x)

/-- Number `l_z = |N_Y(z) ∩ L|` of unit neighbors of `z`. -/
noncomputable def unitDeg (z : M.Vert) : ℕ := by
  classical exact (NFinset M.Y z ∩ M.units).card

/-- Number `π_z = |N_Y(z) ∩ T|` of active center neighbors of `z`. -/
noncomputable def centerDeg (z : M.Vert) : ℕ := by
  classical exact (NFinset M.Y z ∩ M.centers).card

end LoadedMinFailure

/-- A proper nonpaying charged induced restriction `(F, Q, c)` of `M : LoadedMinFailure D`. -/
structure ProperChargedRestriction {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) where
  fVerts : Finset M.Vert
  proper : fVerts.card < M.verts.card
  charge : { v : M.Vert // v ∈ fVerts } → ℕ
  charge_le_ten : ∀ v : { v : M.Vert // v ∈ fVerts }, charge v ≤ 10
  charge_le_deg_loss :
    ∀ v : { v : M.Vert // v ∈ fVerts },
      charge v + deg (M.Y.induce (fVerts : Set M.Vert)) v ≤ deg D v.1.1
  pos_demands :
    ∀ v : { v : M.Vert // v ∈ fVerts },
      1 ≤ (deg (M.Y.induce (fVerts : Set M.Vert)) v : ℤ) + (charge v : ℤ) - 10
  nonpaying :
    ∀ U : Finset { v : M.Vert // v ∈ fVerts },
      ¬ PaysDemands (M.Y.induce (fVerts : Set M.Vert)) U
          (fun v => (deg (M.Y.induce (fVerts : Set M.Vert)) v : ℤ) + (charge v : ℤ) - 10)

namespace ProperChargedRestriction

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (R : ProperChargedRestriction M)

/-- Vertex type `V(F)` of the charged restriction `R`. -/
abbrev FVert : Type _ := { v : M.Vert // v ∈ R.fVerts }

/-- Induced simple graph `F = Y[V(F)]`. -/
def F : SimpleGraph R.FVert := M.Y.induce (R.fVerts : Set M.Vert)

/-- Residual demand `c_v = d_F(v) + Q_v - 10 ≥ 1`. -/
noncomputable def cDemand (v : R.FVert) : ℤ :=
  (deg R.F v : ℤ) + (R.charge v : ℤ) - 10

/-- Residual potential `Π_F(S) = 4|S| + c(S) - e_F(S)`. -/
noncomputable def piPot (S : Finset R.FVert) : ℤ :=
  4 * (S.card : ℤ) + (∑ v ∈ S, R.cDemand v) - (inducedEdges R.F S : ℤ)

/-- Residual global excess `H = Π_F(F) = e(F) + Q(F) - 6|F|`. -/
noncomputable def H : ℤ :=
  (numEdges R.F : ℤ) + (∑ v : R.FVert, (R.charge v : ℤ)) - 6 * (R.fVerts.card : ℤ)

/-- Predicate for residual `c`-units (`c_v = 1`). -/
def IsCUnit (v : R.FVert) : Prop := R.cDemand v = 1

/-- Predicate for residual `c`-doubles (`c_v = 2`). -/
def IsCDouble (v : R.FVert) : Prop := R.cDemand v = 2

/-- Finite set of `c`-units in `R`. -/
noncomputable def cUnits : Finset R.FVert := by
  classical exact Finset.univ.filter R.IsCUnit

/-- Finite set of `c`-doubles in `R`. -/
noncomputable def cDoubles : Finset R.FVert := by
  classical exact Finset.univ.filter R.IsCDouble

end ProperChargedRestriction

end EarthMoon
