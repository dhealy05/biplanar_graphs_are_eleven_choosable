import EarthMoon.Planar.Heredity
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Perm.ViaEmbedding
import EarthMoon.Polynomial.Base
import EarthMoon.Polynomial.CappedRing
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum

/-!
# Residual Unit Components and Clique Exclusions at Excess Twelve and Thirteen

We work with subsets of a single charged restriction. The charge on a subset
absorbs the edges leaving it, so the residual demands stay fixed. A failed
deletion yields a budget violation and a set closed under release. This lets
us test one or two marked neighbors without iterating through nested subtypes.

The private planar argument in `Rim` proves the clique bound using edge
augmentation and the wheel obstruction. The final section of `Residual` uses
this bound to classify tight triples, exclude both eight-clique patterns
and rule out connected four-vertex sets of units.

Main declarations:
- `EarthMoon.excess_twelve_unit_cliques_and_double_indep`
- `EarthMoon.tight_unit_triangle_zero_charge_distance_two`
- `EarthMoon.excess_thirteen_no_unit_k8_and_edge_charge`
- `EarthMoon.excess_thirteen_unit_component_le_three`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

namespace Residual
open Finset

-- Isomorphisms keep the cap and payment tests independent of nesting of subtypes.
section
variable {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph A} {J : SimpleGraph B}

private noncomputable def orient (G : SimpleGraph A) : EdgeOrientation G := by
  have h : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y), he⟩, rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

private theorem survives_of_not_fails {a : A → ℕ} (h : ¬ GraphCapFails G a) :
    GraphCapSurvivesInt G (fun i => a i) := by
  refine ⟨fun i => Int.natCast_nonneg _, fun ω => ?_⟩
  unfold GraphCapFails CapFails at h
  push Not at h
  obtain ⟨ω', t, ht, hn⟩ := h
  obtain ⟨ε, _, he⟩ := capFails_iff_coeff_zero.1 G ω ω'
  refine ⟨t, fun i => Int.ofNat_le.mpr (ht i), fun hz => hn ?_⟩
  simp [he, hz]

private theorem incompatible {a : A → ℕ} (h : GraphCapFails G a)
    (hs : GraphCapSurvivesInt G (fun i => a i)) : False := by
  obtain ⟨t, ht, hn⟩ := hs.2 (orient G)
  exact hn (h _ _ fun i => Int.ofNat_le.mp (ht i))

private theorem rename_orientation (e : G ≃g J) (ω : EdgeOrientation J) :
    ∃ ω' : EdgeOrientation G,
      MvPolynomial.rename e (graphPolynomial G ω') = graphPolynomial J ω := by
  classical
  let ω' : EdgeOrientation G :=
    { chooseDart := fun d => e.symm.toHom.mapDart (ω.chooseDart (e.mapEdgeSet d))
      edge_eq := by
        intro d
        change Sym2.map e.symm (ω.chooseDart (e.mapEdgeSet d)).edge = _
        rw [ω.edge_eq]
        exact congrArg Subtype.val (e.mapEdgeSet.symm_apply_apply d) }
  have hp : MvPolynomial.rename e (graphPolynomial G ω') = graphPolynomial J ω := by
    unfold graphPolynomial
    rw [map_prod]
    apply Fintype.prod_equiv e.mapEdgeSet
    intro d
    simp [ω', Hom.mapDart]
  exact ⟨ω', hp⟩

private theorem transport_survival (e : G ≃g J) {a : A → ℤ} {b : B → ℤ}
    (hc : ∀ i, a i = b (e i)) (hs : GraphCapSurvivesInt G a) :
    GraphCapSurvivesInt J b := by
  refine ⟨?_, fun ω => ?_⟩
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [← hc]
    exact hs.1 i
  obtain ⟨ω', hp⟩ := rename_orientation e ω
  obtain ⟨t, ht, hn⟩ := hs.2 ω'
  refine ⟨t.mapDomain e, ?_, ?_⟩
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [Finsupp.mapDomain_apply_of_injective e.injective, ← hc]
    exact ht i
  · rwa [← hp, MvPolynomial.coeff_rename_mapDomain e e.injective]

private theorem deg_sum (G : SimpleGraph A) : ∑ i, deg G i = 2 * numEdges G := by
  classical
  simpa only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    card_edgeSet] using G.sum_degrees_eq_twice_card_edges

private theorem deg_induced (G : SimpleGraph A) (S : Finset A) (x : S) :
    deg (G.induce (S : Set A)) x = degIn G S x := by
  apply Nat.card_congr
  exact ⟨fun y => ⟨y.1.1, y.1.2, y.2⟩, fun y => ⟨⟨y.1,y.2.1⟩,y.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem degIn_card (G : SimpleGraph A) (S : Finset A) (x : A) :
    degIn G S x = (S.filter (G.Adj x)).card := by
  classical
  unfold degIn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext
  simp

private theorem deg_card (G : SimpleGraph A) (x : A) :
    deg G x = (Finset.univ.filter (G.Adj x)).card := by
  classical
  unfold deg
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private theorem sum_degIn (G : SimpleGraph A) (S : Finset A) :
    ∑ i ∈ S, degIn G S i = 2 * inducedEdges G S := by
  rw [Finset.sum_subtype S (p := fun i => i ∈ (S : Set A)) (fun _ => Iff.rfl)]
  simpa only [deg_induced, numEdges, inducedEdges] using deg_sum (G.induce (S : Set A))

private theorem twice_edges_le (G : SimpleGraph A) (S : Finset A) :
    2 * (inducedEdges G S : ℤ) ≤ (S.card : ℤ) * (S.card - 1 : ℤ) := by
  classical
  have h : 2 * inducedEdges G S + S.card ≤ S.card * S.card := by
    rw [← sum_degIn]
    calc
      _ = ∑ i ∈ S, (degIn G S i + 1) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ _i ∈ S, S.card := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [degIn_card]
        exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hh =>
          (G.loopless.irrefl i) (Finset.mem_filter.mp (hh hi)).2⟩
      _ = _ := by simp
  rw [mul_sub, mul_one, le_sub_iff_add_le]
  exact_mod_cast h

private theorem degIn_sdiff (G : SimpleGraph A) {Z S : Finset A} [DecidableEq A]
    (h : Z ⊆ S) (x : A) : degIn G (S \ Z) x + degIn G Z x = degIn G S x := by
  simp only [degIn_card]
  rw [show (S \ Z).filter (G.Adj x) = S.filter (G.Adj x) \ Z.filter (G.Adj x) by
        ext; simp; tauto]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ h)

private theorem cross_symm (G : SimpleGraph A) (S Z : Finset A) :
    ∑ x ∈ S, degIn G Z x = ∑ y ∈ Z, degIn G S y := by
  have h (T : Finset A) (x : A) : degIn G T x =
      ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
    rw [degIn_card, ← Finset.sum_filter]
    simp
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => by rw [adj_comm]

private theorem diff_edges (G : SimpleGraph A) {Z S : Finset A} [DecidableEq A]
    (h : Z ⊆ S) :
    inducedEdges G S + inducedEdges G Z =
      inducedEdges G (S \ Z) + ∑ x ∈ Z, degIn G S x := by
  have h₁ := Finset.sum_sdiff (f := degIn G S) h
  have h₂ (T : Finset A) : ∑ x ∈ T, degIn G (S \ Z) x + ∑ x ∈ T, degIn G Z x =
      ∑ x ∈ T, degIn G S x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => degIn_sdiff G h x
  have ha := h₂ (S \ Z)
  have hb := h₂ Z
  rw [sum_degIn, cross_symm G (S \ Z) Z] at ha
  rw [sum_degIn] at hb h₁
  omega

private noncomputable def pot (G : SimpleGraph A) (c : A → ℤ) (S : Finset A) :=
  4 * (S.card : ℤ) + ∑ i ∈ S, c i - (inducedEdges G S : ℤ)

private theorem diff_pot (G : SimpleGraph A) (c : A → ℤ)
    {Z S : Finset A} [DecidableEq A] (h : Z ⊆ S) :
    pot G c S - pot G c (S \ Z) =
      inducedEdges G Z + (∑ x ∈ Z, (c x + 10 - (degIn G S x : ℤ))) - 6 * (Z.card : ℤ) := by
  have he := diff_edges G h
  have hc := Finset.card_sdiff_add_card_eq_card h
  have hs := Finset.sum_sdiff (f := c) h
  simp only [pot, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Nat.cast_sum]
  omega

private theorem degIn_univ (G : SimpleGraph A) (x : A) : degIn G Finset.univ x = deg G x := by
  rw [degIn_card, deg_card]

private theorem edges_univ (G : SimpleGraph A) : inducedEdges G Finset.univ = numEdges G := by
  have h := sum_degIn G Finset.univ
  simp only [degIn_univ, deg_sum] at h
  omega

private theorem pot_univ (G : SimpleGraph A) (q : A → ℕ) :
    pot G (fun i => deg G i + (q i : ℤ) - 10) Finset.univ =
      numEdges G + (∑ i, (q i : ℤ)) - 6 * (Fintype.card A : ℤ) := by
  simp only [pot, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, edges_univ, ← Nat.cast_sum, deg_sum]
  omega

private noncomputable def mapIso (e : G ↪g J) (S : Finset A) :
    G.induce (S : Set A) ≃g J.induce (↑(S.map e.toEmbedding) : Set B) where
  toFun x := ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
  left_inv x := Subtype.ext (e.injective (Finset.mem_map.mp
    (show e x.1 ∈ S.map e.toEmbedding from Finset.mem_map.mpr ⟨x.1,x.2,rfl⟩)).choose_spec.2)
  right_inv y := Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2
  map_rel_iff' := e.map_rel_iff

private theorem map_edges (e : G ↪g J) (S : Finset A) :
    inducedEdges J (S.map e.toEmbedding) = inducedEdges G S :=
  (Nat.card_congr (mapIso e S).mapEdgeSet).symm

private theorem map_pay (e : G ↪g J) {S : Finset A} {c : B → ℤ}
    (hp : PaysDemands G S (fun i => c (e i))) :
    PaysDemands J (S.map e.toEmbedding) c := by
  refine ⟨hp.1.map, fun ω => ?_⟩
  let f := mapIso e S
  obtain ⟨ω', he⟩ := rename_orientation f ω
  obtain ⟨t, hn, ht⟩ := hp.2 ω'
  refine ⟨t.mapDomain f, ?_, ?_⟩
  · rwa [← he, MvPolynomial.coeff_rename_mapDomain f f.injective]
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [Finsupp.mapDomain_apply_of_injective f.injective]
  exact ht x

private theorem fail_of_nonpay (G : SimpleGraph A) (q : A → ℕ) (hne : Nonempty A)
    (hq : ∀ i, q i ≤ 10)
    (hn : ∀ U, ¬ PaysDemands G U (fun i => (deg G i : ℤ) + q i - 10)) :
    GraphCapFails G (fun i => 10 - q i) := by
  apply (reciprocal_reversal_and_cut_gluing G).2.2.2 hne
  have he : (fun v => (deg G v : ℤ) - ((10 - q v : ℕ) : ℤ)) =
      fun v => (deg G v : ℤ) + q v - 10 := by
    funext v
    have := hq v
    omega
  rwa [he]

private theorem minimal_budget {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (e : G ↪g D) (q : A → ℕ)
    (hc : Fintype.card A < M.verts.card) (hq : ∀ i, q i ≤ 10)
    (hl : ∀ i, q i + deg G i ≤ deg D (e i))
    (hb : ∀ Z : Finset A, inducedEdges G Z + (∑ i ∈ Z, q i) ≤ 6 * Z.card + excessCapK Z.card) :
    ¬ GraphCapFails G (fun i => 10 - q i) := by
  classical
  intro hf
  let S := Finset.univ.map e.toEmbedding
  let f : G ≃g D.induce (S : Set V) :=
    { toFun := fun x => ⟨e x, Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
      invFun := fun y => (Finset.mem_map.mp y.2).choose
      left_inv := fun x => e.injective (Finset.mem_map.mp
        (show e x ∈ S from Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩)).choose_spec.2
      right_inv := fun y => Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2
      map_rel_iff' := e.map_rel_iff }
  let q' : S → ℕ := fun i => q (f.symm i)
  suffices M.verts.card ≤ S.card by
    simp only [S, Finset.card_map, Finset.card_univ] at this
    omega
  refine M.least_order {
    verts := S, load := q', load_le_ten := fun i => hq _,
    load_le_deg_loss := ?_, subset_budget := ?_, fails_loaded_caps := ?_ }
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    have hd : deg G j = deg (D.induce (S : Set V)) (f j) := Nat.card_congr (f.mapNeighborSet j)
    change q (f.symm (f j)) + _ ≤ _
    rw [f.symm_apply_apply, ← hd]
    exact hl j
  · intro Z
    have h := hb (Z.map f.symm.toRelEmbedding.toEmbedding)
    rw [map_edges f.symm.toRelEmbedding, Finset.sum_map, Finset.card_map] at h
    exact h
  · by_contra hn
    apply incompatible hf
    refine transport_survival (a := fun i => ((10 - q' i : ℕ) : ℤ)) f.symm
      (fun _ => rfl) (survives_of_not_fails hn)

private theorem transfer_failure {B : Type*} [Fintype B] {G : SimpleGraph A}
    {J : SimpleGraph B} (e : G ≃g J) {a : A → ℤ} {b : B → ℕ}
    (hb : ∀ i, a i = (b (e i) : ℤ)) (hf : GraphCapFailsInt G a) : GraphCapFails J b := by
  by_contra hn
  have hs := transport_survival (a := fun j => (b j : ℤ)) (b := a) e.symm (by
    intro j
    rw [hb, e.apply_symm_apply]) (survives_of_not_fails hn)
  obtain ⟨t, ht, hne⟩ := hs.2 (orient G)
  rcases hf (orient G) with ⟨x,hx⟩ | hz
  · exact hx.not_ge (hs.1 x)
  exact hne (hz t ht)

private theorem fail_cast {G : SimpleGraph A} {a : A → ℕ} (hf : GraphCapFails G a) :
    GraphCapFailsInt G (fun i => (a i : ℤ)) :=
  fun ω => Or.inr fun t ht => hf ω t fun i => Int.ofNat_le.mp (ht i)

private theorem small_budget (G : SimpleGraph A) (q : A → ℕ) (Z : Finset A)
    (hq : ∀ i ∈ Z, q i ≤ 9) (hz : Z.card < 3) :
    inducedEdges G Z + (∑ i ∈ Z, q i) ≤ 6 * Z.card + excessCapK Z.card := by
  have he := twice_edges_le G Z
  have hs := Finset.sum_le_card_nsmul Z (fun i => q i) 9 hq
  simp only [smul_eq_mul, excessCapK] at *
  have : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 := by omega
  rcases this with h | h | h
  · have he0 : inducedEdges G Z = 0 := by rw [h] at he; norm_num at he; omega
    have hs0 : (∑ i ∈ Z, q i) ≤ 0 := by simpa [h] using hs
    omega
  all_goals rw [h] at he hs ⊢; norm_num at he hs ⊢; omega

open MvPolynomial Finsupp in
private theorem detect_pair {V : Type*} [Fintype V] (a : V → ℕ) (Q : MvPolynomial V ℚ) (x y : V) (hne : x ≠ y)
    (α : V →₀ ℕ) (ha : ∀ v, α v ≤ a v) (hx : α x = 0) (hy : α y = 0) (hc : Q.coeff α ≠ 0)
    (k : ℕ) (hk : k ≤ a x + a y)
    (h : (∑ j ∈ range (k + 1), X x ^ j * X y ^ (k-j)) * Q ∈ cappedIdeal a) : False := by
  let m := min k (a x)
  let d := fun j : ℕ => Finsupp.single x j + Finsupp.single y (k - j)
  have dx (j) : d j x = j := by simp [d, hne.symm]
  have dy (j) : d j y = k - j := by simp [d, hne]
  have hm : m ≤ k := min_le_left _ _
  have hf := (capFails_iff_coeff_zero.2.1 a _).mp h (d m + α) (by
    intro v
    rw [add_apply]
    by_cases vx : v = x
    · subst v; rw [dx, hx, add_zero]; exact min_le_right _ _
    by_cases vy : v = y
    · subst v; rw [dy, hy, add_zero]; unfold m; omega
    simpa [d, Ne.symm vx, Ne.symm vy] using ha v)
  rw [Finset.sum_mul, coeff_sum, sum_eq_single_of_mem m (mem_range.mpr (by omega))] at hf
  · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      coeff_monomial_mul, one_mul] at hf
    exact hc hf
  · intro j hj hjm
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, coeff_monomial_mul', ite_eq_right]
    intro hle
    have hx' : d j x ≤ (d m + α) x := hle x
    have hy' : d j y ≤ (d m + α) y := hle y
    rw [dx j, add_apply, dx, hx] at hx'
    rw [dy j, add_apply, dy, hy] at hy'
    omega
private theorem clique_edges (G : SimpleGraph A) (C : Finset A) (hc : G.IsClique (C : Set A)) :
    inducedEdges G C = C.card.choose 2 := by
  have he : G.induce (C : Set A) = ⊤ := by
    ext x y
    exact ⟨fun h => h.ne, fun h => hc x.2 y.2 (fun e => h (Subtype.ext e))⟩
  unfold inducedEdges
  rw [he, Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  have eq : Fintype.card (↑C : Set A) = C.card := Fintype.card_coe C
  rw [eq]

end

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (R : ProperChargedRestriction M)

-- Charge every lost edge to its endpoint in S.
private noncomputable def q (S : Finset R.FVert) (v : R.FVert) : ℕ :=
  R.charge v + deg R.F v - degIn R.F S v

private theorem qeq (S : Finset R.FVert) (v : R.FVert) :
    (q R S v : ℤ) = R.cDemand v + 10 - degIn R.F S v := by
  have h : degIn R.F S v ≤ deg R.F v := by
    rw [degIn_card, deg_card]
    exact card_le_card (filter_subset_filter _ (subset_univ S))
  unfold q ProperChargedRestriction.cDemand
  omega

private theorem qdiff {Z S : Finset R.FVert} (h : Z ⊆ S) (v : R.FVert) :
    q R (S \ Z) v = q R S v + degIn R.F Z v := by
  have := degIn_sdiff R.F h v
  have := qeq R S v
  have := qeq R (S \ Z) v
  omega

private theorem delta {Z S : Finset R.FVert} (h : Z ⊆ S) :
    R.piPot S - R.piPot (S \ Z) =
      inducedEdges R.F Z + (∑ x ∈ Z, (q R S x : ℤ)) - 6 * (Z.card : ℤ) := by
  simp_rw [qeq]
  exact diff_pot _ _ h

private theorem total : R.piPot univ = R.H := by
  have h := pot_univ R.F R.charge
  rw [show Fintype.card R.FVert = R.fVerts.card from Fintype.card_coe _] at h
  exact h

private theorem one (i : R.FVert) : inducedEdges R.F {i} = 0 := by
  have h := twice_edges_le R.F {i}
  simp at h
  omega

private theorem erase (S : Finset R.FVert) (i : R.FVert) (hi : i ∈ S) :
    R.piPot (S.erase i) = R.piPot S + 6 - (q R S i : ℤ) := by
  have h := delta R (singleton_subset_iff.mpr hi)
  rw [sdiff_singleton_eq_erase, one, sum_singleton, card_singleton] at h
  omega

private def Failed (S : Finset R.FVert) (p : R.FVert → ℕ) :=
  GraphCapFails (R.F.induce (S : Set R.FVert)) (fun x => 10 - p x.val)

private theorem initial {S : Finset R.FVert} (hs : 1 ≤ S.card) (hp : ∀ i ∈ S, q R S i ≤ 10) :
    Failed R S (q R S) := by
  let e : R.F.induce (S : Set R.FVert) ↪g R.F := Embedding.induce _
  apply fail_of_nonpay _ (fun i : S => q R S i.val)
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨⟨v,hv⟩⟩
  · exact fun i => hp _ i.property
  intro Z hz
  apply R.nonpaying (Z.map e.toEmbedding)
  apply map_pay (c := R.cDemand) e
  have he : (fun i : S => R.cDemand (e i)) = fun i : S =>
      (deg (R.F.induce (S : Set R.FVert)) i : ℤ) + q R S i.val - 10 := by
    funext i
    change R.cDemand i.val = _
    rw [deg_induced, qeq]
    omega
  exact (congrArg (PaysDemands _ Z) he).mpr hz

-- A minimal failed subgraph has positive demands. Least order then forces a
-- budget violation inside it, even when the original failure was not minimal.
private theorem witness {T : Finset R.FVert} {p : R.FVert → ℕ}
    (hf : Failed R T p) (hp : ∀ i ∈ T, p i ≤ 9 ∧ p i ≤ q R T i) :
    ∃ W ⊆ T, (∀ i ∈ W, 11 ≤ degIn R.F W i + p i) ∧
      ∃ Z ⊆ W, 12 + 6 * Z.card ≤ inducedEdges R.F Z + ∑ i ∈ Z, p i := by
  classical
  obtain ⟨W,hw,hmin⟩ := (T.powerset.filter fun U => Failed R U p).exists_min_image
    Finset.card ⟨T,by simp [hf]⟩
  obtain ⟨hs,hfw⟩ := mem_filter.mp hw
  have hwt := mem_powerset.mp hs
  let G := R.F.induce (W : Set R.FVert)
  let e : G ↪g R.F := Embedding.induce _
  let a (i : W) := 10 - p i.val
  have surv (U : Finset W) (hu : U.card < Fintype.card W) :
      GraphCapSurvivesInt (G.induce (U : Set W)) (fun i => (a i.val : ℤ)) := by
    apply survives_of_not_fails
    intro hu'
    have hsub : U.map e.toEmbedding ⊆ W := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.property
    have hh := hmin (U.map e.toEmbedding) (mem_filter.mpr
      ⟨mem_powerset.mpr (hsub.trans hwt),transfer_failure (mapIso e U)
        (fun _ => rfl) (fail_cast hu')⟩)
    rw [card_map] at hh
    rw [Fintype.card_coe] at hu
    omega
  refine ⟨W,hwt,?_,?_⟩
  · intro i hi
    have h := ((reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hfw,surv⟩).1 ⟨i,hi⟩
    change 1 ≤ (deg (R.F.induce (W : Set R.FVert)) ⟨i,hi⟩ : ℤ) - ((10 - p i : ℕ) : ℤ) at h
    rw [deg_induced] at h
    have := (hp i (hwt hi)).1
    dsimp at h
    omega
  · by_contra! bad
    let d : R.F ↪g D := (Embedding.induce (R.fVerts : Set M.Vert)).trans
      (Embedding.induce (M.verts : Set V))
    apply minimal_budget M (e.trans d) (fun i => p i.val) _ _ _ _ hfw
    · change Fintype.card W < _
      rw [Fintype.card_coe]
      exact (card_le_univ W).trans_lt ((show Fintype.card R.FVert = R.fVerts.card from
        Fintype.card_coe _).trans_lt R.proper)
    · exact fun i => ((hp _ (hwt i.2)).1).trans (by decide)
    · intro i
      change p i.val + deg (R.F.induce (W : Set R.FVert)) i ≤ deg D i.val.val.val
      rw [deg_induced]
      have h : degIn R.F W i.val ≤ degIn R.F T i.val := by
        rw [degIn_card,degIn_card]
        exact card_le_card (filter_subset_filter _ hwt)
      have h' := (hp _ (hwt i.2)).2
      have := qeq R T i.val
      have hl : R.charge i.val + deg R.F i.val ≤ deg D i.val.val.val := R.charge_le_deg_loss _
      unfold ProperChargedRestriction.cDemand at *
      omega
    · intro U
      have hsub : U.map e.toEmbedding ⊆ W := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        exact j.property
      have hb : inducedEdges R.F (U.map e.toEmbedding) + ∑ i ∈ U.map e.toEmbedding, p i ≤
          6 * (U.map e.toEmbedding).card + excessCapK (U.map e.toEmbedding).card := by
        by_cases h : (U.map e.toEmbedding).card < 3
        · exact small_budget _ _ _ (fun i hi => (hp i (hwt (hsub hi))).1) h
        have := bad _ hsub
        unfold excessCapK
        omega
      rw [map_edges, sum_map, card_map] at hb
      exact hb

-- A smallest violation of the floor inherits caps in range. Its budget
-- witness would leave a smaller violation, or a set of size at most two.
private theorem parabola (S : Finset R.FVert) :
    2 * R.piPot S ≥ (S.card : ℤ) * (11 - S.card : ℤ) := by
  have hsum : (S.card : ℤ) ≤ ∑ i ∈ S, R.cDemand i := by
    simpa using (sum_le_sum (s := S) (f := fun _ => (1 : ℤ)) (g := R.cDemand)
      (fun i _ => R.pos_demands i))
  unfold ProperChargedRestriction.piPot
  linarith [twice_edges_le R.F S]

private theorem floor12 {U : Finset R.FVert} (hu : 3 ≤ U.card) : 12 ≤ R.piPot U := by
  by_contra! h
  let P (S : Finset R.FVert) := 3 ≤ S.card ∧ R.piPot S < 12
  obtain ⟨S,hs,hm⟩ := (univ.filter P).exists_min_image Finset.card
    ⟨U,mem_filter.mpr ⟨mem_univ _,hu,h⟩⟩
  obtain ⟨hk,hp⟩ := (mem_filter.mp hs).2
  have hl (A : Finset R.FVert) (lt : A.card < S.card) :
      0 ≤ R.piPot A ∧ (2 ≤ A.card → 9 ≤ R.piPot A) := by
    by_cases ha : 3 ≤ A.card
    · have he : 12 ≤ R.piPot A := le_of_not_gt fun bad =>
        lt.not_ge (hm A (mem_filter.mpr ⟨mem_univ _,ha,bad⟩))
      omega
    have := parabola R A
    interval_cases A.card <;> norm_num at this <;> omega
  have hq (i) (hi : i ∈ S) : q R S i ≤ 8 := by
    have hi' := (hl _ (card_erase_lt_of_mem hi)).2 (by rw [card_erase_of_mem hi]; omega)
    rw [erase R S _ hi] at hi'
    omega
  have hf := initial R (show 1 ≤ S.card by omega) (fun i hi => (hq i hi).trans (by decide))
  obtain ⟨W,hw,_,Z,hz,hbad⟩ := witness R hf (fun i hi => ⟨(hq i hi).trans (by decide),le_rfl⟩)
  have hd := delta R (hz.trans hw)
  rw [← Nat.cast_sum] at hd
  have hz' : Z.card ≠ 0 := by
    intro h0
    rw [card_eq_zero.mp h0,sum_empty] at hbad
    have he := twice_edges_le R.F ∅
    simp at he hbad
    omega
  have := card_sdiff_add_card_eq_card (hz.trans hw)
  have := (hl (S \ Z) (by omega)).1
  omega

private theorem lower (S : Finset R.FVert) :
    (S.Nonempty → 5 ≤ R.piPot S) ∧ (2 ≤ S.card → 9 ≤ R.piPot S) ∧
    (3 ≤ S.card → 12 ≤ R.piPot S) ∧ (4 ≤ S.card → S.card ≤ 7 → 14 ≤ R.piPot S) := by
  have d := parabola R S
  have c := @floor12 _ _ _ _ R S
  have a (h : S.card = 1) : 5 ≤ R.piPot S := by rw [h] at d; norm_num at d; omega
  have b (h : S.card = 2) : 9 ≤ R.piPot S := by rw [h] at d; norm_num at d; omega
  refine ⟨fun h => ?_, fun h => ?_, c, fun h k => ?_⟩
  · have := card_pos.mpr h
    omega
  · omega
  · interval_cases S.card <;> norm_num at d <;> omega

private theorem bound {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : R.piPot S ≤ 13)
    {v : R.FVert} (hv : v ∈ S) : q R S v ≤ 7 := by
  have := (lower R (S.erase v)).2.2.1 (by rw [card_erase_of_mem hv]; omega)
  rw [erase R S v hv] at this
  omega

private theorem start {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : R.piPot S ≤ 13) :
    Failed R S (q R S) := by
  exact initial R (by omega) (fun _ hi => (bound R hs hp hi).trans (by decide))

set_option maxHeartbeats 450000

section Slice
variable {A B : Type*} [Fintype A] [Fintype B]
section
variable {R : Type*} [CommRing R]
private noncomputable def gval {G : SimpleGraph A} (ω : EdgeOrientation G)
    (f : A → R) : R := by
  classical exact ∏ e : G.edgeSet, (f (ω.chooseDart e).fst - f (ω.chooseDart e).snd)

private theorem factor_one {G : SimpleGraph A} {J : SimpleGraph B} (e : J ↪g G)
    (x : A) (hx : ∀ i, e i ≠ x) (he : ∀ i, i ≠ x → ∃ j, e j = i)
    (ω : EdgeOrientation J) (f : A → R) :
    ∃ ω' : EdgeOrientation G, gval ω' f =
      (∏ j ∈ Finset.univ.filter (fun i => G.Adj x (e i)), (f x - f (e j))) *
        gval ω (f ∘ e) := by
  classical
  let N := Finset.univ.filter (fun i => G.Adj x (e i))
  let d : (↥N ⊕ J.edgeSet) → G.Dart := Sum.elim
    (fun i => ⟨(x,e i.val),(Finset.mem_filter.mp i.2).2⟩)
    (fun w => e.toHom.mapDart (ω.chooseDart w))
  let E (u : ↥N ⊕ J.edgeSet) : G.edgeSet := ⟨(d u).edge, (d u).adj⟩
  have hL (i : N) : (E (.inl i)).val = s(x, e i.val) := rfl
  have hR (w : J.edgeSet) : E (.inr w) = e.mapEdgeSet w := by
    apply Subtype.ext
    change Sym2.map e (ω.chooseDart w).edge = Sym2.map e w.val
    rw [ω.edge_eq]
  have hne (i : N) (w : J.edgeSet) : E (.inl i) ≠ E (.inr w) := by
    intro h
    have h' : s(x,e i.val) = s(e (ω.chooseDart w).fst, e (ω.chooseDart w).snd) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.mp h' with h'' | h'' <;> exact hx _ h''.1.symm
  have hinj : Function.Injective E := by
    rintro (i|w) (j|u) h
    · have h' := congrArg Subtype.val h
      rw [hL,hL] at h'
      rcases Sym2.eq_iff.mp h' with h'' | h''
      · exact congrArg Sum.inl (Subtype.ext (e.injective h''.2))
      exact (hx _ h''.1.symm).elim
    · exact (hne i u h).elim
    · exact (hne j w h.symm).elim
    · rw [hR,hR] at h
      exact congrArg Sum.inr (e.mapEdgeSet.injective h)
  have hsurj : Function.Surjective E := by
    rintro ⟨w,hw⟩
    induction w using Sym2.ind with
    | _ i j =>
      change G.Adj i j at hw
      by_cases hi : i = x
      · subst i
        obtain ⟨b,rfl⟩ := he j hw.ne'
        exact ⟨.inl ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩, rfl⟩
      obtain ⟨b,rfl⟩ := he i hi
      by_cases hj : j = x
      · subst j
        exact ⟨.inl ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw.symm⟩⟩,
          Subtype.ext Sym2.eq_swap⟩
      obtain ⟨c,rfl⟩ := he j hj
      exact ⟨.inr ⟨s(b,c),e.map_rel_iff.mp hw⟩,hR _⟩
  let E' := Equiv.ofBijective E ⟨hinj,hsurj⟩
  let ω' : EdgeOrientation G := ⟨fun w => d (E'.symm w),
    fun w => congrArg Subtype.val (E'.apply_symm_apply w)⟩
  refine ⟨ω', ?_⟩
  unfold gval
  rw [← E'.prod_comp, Fintype.prod_sum_type]
  simp only [ω', Equiv.symm_apply_apply]
  rw [Finset.prod_subtype N (p := fun i => i ∈ N) (fun _ => Iff.rfl)]
  rfl

private theorem val_in_ideal [Algebra ℚ R] (G : SimpleGraph A) (a : A → ℕ)
    (hf : GraphCapFails G a) (I : Ideal R) (f : A → R) (h : ∀ i, f i ^ (a i+1) ∈ I)
    (ω : EdgeOrientation G) : gval ω f ∈ I := by
  classical
  let φ := (MvPolynomial.aeval (R := ℚ) f).toRingHom
  have hm : cappedIdeal a ≤ I.comap φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap,_root_.map_pow]
    exact (show φ (MvPolynomial.X i) = f i from MvPolynomial.aeval_X _ _).symm ▸ h i
  have hφ := Ideal.mem_comap.mp (hm ((capFails_iff_coeff_zero.2.1 _ _).mpr (hf ω)))
  unfold graphPolynomial at hφ
  simpa only [gval, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, _root_.map_prod,
    _root_.map_sub, MvPolynomial.aeval_X] using hφ

private theorem residue_nonzero (G : SimpleGraph A) (a b : A → ℕ) (S : Finset A)
    (hs : ∀ i, a i = b i + (if i ∈ S then 1 else 0))
    (hb : GraphCapSurvivesInt G (fun i => b i)) (ω : EdgeOrientation G) :
    let z := fun i => Ideal.Quotient.mk (cappedIdeal a) (MvPolynomial.X i)
    (∏ i ∈ S, z i) * gval ω z ≠ 0 := by
  classical
  let t : A →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1
  have ht (i) : t i = if i ∈ S then 1 else 0 := by
    simp [t,Finsupp.single_apply]
  obtain ⟨u,hu,hne⟩ := hb.2 ω
  have hh : Ideal.Quotient.mk (cappedIdeal a)
      (MvPolynomial.monomial t (1 : ℚ) * graphPolynomial G ω) ≠ 0 := by
    intro h
    have hf := (capFails_iff_coeff_zero.2.1 a _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have h' := hf (t + u) (by
      intro i
      rw [add_apply,ht,hs]
      have := Int.ofNat_le.mp (hu i)
      omega)
    rw [MvPolynomial.coeff_monomial_mul, one_mul] at h'
    exact hne h'
  have hm : MvPolynomial.monomial t (1 : ℚ) = ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial A ℚ) :=
    MvPolynomial.monomial_sum_one _ _
  rw [hm] at hh
  simpa only [graphPolynomial, gval, _root_.map_mul, _root_.map_sub, _root_.map_prod] using hh

end

/- Keeping one variable free converts failure into divisibility by a power of that variable.
The leading and constant coefficients give the two release rules used below. -/
open Polynomial in
private theorem vertex_slice (G : SimpleGraph A) (a : A → ℕ)
    (x : A) (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ x)
    (hf : GraphCapFails G a) (ω : EdgeOrientation (G.induce W)) :
    let I := cappedIdeal (fun i : W => a i.val)
    let z := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
    X ^ (a x + 1) ∣ (∏ i ∈ Finset.univ.filter (fun i : W => G.Adj x i.val),
      (X - C (z i))) * C (gval ω z) := by
  classical
  let I := cappedIdeal (fun i : W => a i.val)
  let R := MvPolynomial W ℚ ⧸ I
  let z := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
  let f (i : A) : R[X] := if h : i ∈ W then C (z ⟨i,h⟩) else X
  have hw' (i : W) : f i.val = C (z i) := by simp [f,i.property]
  have hx : f x = X := by simp [f,hw]
  let J := Ideal.span ({X ^ (a x + 1)} : Set R[X])
  let alg : Algebra ℚ R := ((Ideal.Quotient.mk I).comp MvPolynomial.C).toAlgebra
  have h (i : A) : f i ^ (a i + 1) ∈ J := by
    by_cases hi : i = x
    · subst i; rw [hx]; exact Ideal.subset_span rfl
    let w : W := ⟨i,(hw i).mpr hi⟩
    have hz : z w ^ (a w.val + 1) = 0 := by
      unfold z
      rw [← _root_.map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨w,rfl⟩
    change f w.val ^ (a w.val + 1) ∈ J
    rw [hw',← _root_.map_pow,hz,_root_.map_zero]
    exact J.zero_mem
  let e : G.induce W ↪g G := Embedding.induce W
  obtain ⟨ω',he⟩ := factor_one e x (fun i => (hw i.val).mp i.property)
    (fun i hi => ⟨⟨i,(hw _).mpr hi⟩,rfl⟩) ω f
  have hm := val_in_ideal G a hf J f h ω'
  rw [he, hx] at hm
  have he' (i : W) : f (e i) = C (z i) := hw' i
  unfold J at hm
  have hdiv := (Ideal.mem_span_singleton (α := R[X]) (y := X ^ (a x + 1))).mp hm
  simpa only [gval, Function.comp_apply, he', _root_.map_prod, _root_.map_sub,
    show (fun i : W => G.Adj x (e i)) = fun i : W => G.Adj x i.val from rfl] using! hdiv

section
open Polynomial
variable {R : Type*} [CommRing R]

private noncomputable def kernel (x y : R) (n : ℕ) :=
  ∑ j ∈ range n, x ^ j * y ^ (n - 1 - j)

private lemma kernel_succ (x y : R) (n : ℕ) :
    kernel x y (n+1) = x ^ n + y * kernel x y n := by
  unfold kernel
  rw [sum_range_succ,Finset.mul_sum,add_comm]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show n - j = n - 1 - j + 1 by omega,pow_succ]
  ring

private lemma recur (x : R) (P : R[X]) (n : ℕ)
    (h : X ^ (n+1) ∣ (X - C x) * P) : P.coeff 0 = x ^ n * P.coeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := X_pow_dvd_iff.mp h (n+1) (by omega)
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,sub_eq_zero] at he
    rw [ih ((pow_dvd_pow X (by omega : n+1 ≤ n+1+1)).trans h), he, pow_succ,mul_assoc]

private lemma recur₂ (x y : R) (P : R[X]) (n : ℕ)
    (h : X ^ (n+1) ∣ (X - C y) * ((X - C x) * P)) :
    P.coeff 0 = x ^ n * P.coeff n + kernel x y n * ((X - C x) * P).coeff n := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    have he := X_pow_dvd_iff.mp h (n+1) (by omega)
    let Q := (X - C x) * P
    change ((X - C y) * Q).coeff (n+1) = 0 at he
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,sub_eq_zero] at he
    have hh := ih ((pow_dvd_pow X (by omega : n+1 ≤ n+1+1)).trans h)
    change P.coeff 0 = x ^ n * P.coeff n + kernel x y n * Q.coeff n at hh
    rw [hh,he,kernel_succ]
    unfold Q
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,pow_succ]
    ring

private lemma two_roots [Nontrivial R] (x y : R) (P : R[X]) (n : ℕ) (z : R)
    (hm : P.Monic) (hn : P.natDegree + 1 = n)
    (h : X ^ (n+1) ∣ (X - C y) * ((X - C x) * (P * C z))) :
    kernel x y (n+1) * z = 0 := by
  have hd : X ^ (n+1+1) ∣ (X - C y) * ((X - C x) * (X * (P * C z))) := by
    rw [pow_succ',← mul_assoc (X - C x),mul_comm (X - C x) X,mul_assoc X,
      mul_left_comm (X - C y) X]
    exact mul_dvd_mul_left _ h
  have hh := recur₂ x y _ _ hd
  have hz : (P * C z).coeff n = 0 := by
    rw [coeff_mul_C,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  have hu : (X * (P * C z)).coeff n = z := by
    rw [← hn,coeff_X_mul,coeff_mul_C,hm.coeff_natDegree,one_mul]
  rw [coeff_X_mul_zero,coeff_X_mul,hz,sub_mul,coeff_sub,coeff_X_mul,hu,
    coeff_C_mul,coeff_X_mul,hz,mul_zero,mul_zero,sub_zero,zero_add] at hh
  exact hh.symm

end

open Polynomial in
private lemma annihilate (G : SimpleGraph A) (a : A → ℕ) (u : A)
    (hu : (deg G u : ℤ) - a u = 1) (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ u)
    (hf : GraphCapFails G a) (ω : EdgeOrientation (G.induce W))
    (r s : W) (hne : r ≠ s) (hr : G.Adj u r.val) (hs : G.Adj u s.val) :
    (∑ j ∈ range (a u + 1), MvPolynomial.X r ^ j * MvPolynomial.X s ^ (a u - j)) *
      graphPolynomial (G.induce W) ω ∈ cappedIdeal (fun i : W => a i.val) := by
  classical
  let I := cappedIdeal (fun i : W => a i.val)
  let R := MvPolynomial W ℚ ⧸ I
  let z := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
  let N := univ.filter (fun i : W => G.Adj u i.val)
  have hc : N.card = deg G u := by
    rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact ⟨fun i => ⟨i.val.val,(mem_filter.mp i.2).2⟩,
      fun j => ⟨⟨j.val,(hw _).mpr (show G.Adj u j.val from j.property).ne.symm⟩,
        mem_filter.mpr ⟨mem_univ _,j.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
  have sn : s ∈ N := mem_filter.mpr ⟨mem_univ _,hs⟩
  have rn : r ∈ N.erase s := mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  let P := ∏ i ∈ (N.erase s).erase r, (X - C (z i))
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [graphPolynomial,_root_.map_mul,_root_.map_sum,_root_.map_prod,
    _root_.map_sub,_root_.map_pow]
  change kernel (z r) (z s) (a u + 1) * gval ω z = 0
  rcases subsingleton_or_nontrivial R with ht|ht
  · exact Subsingleton.elim _ _
  apply two_roots _ _ P _ _ (monic_prod_X_sub_C _ _)
  · unfold P
    rw [natDegree_finsetProd_X_sub_C_eq_card,card_erase_of_mem rn,card_erase_of_mem sn,hc]
    have := card_pos.mpr ⟨r,rn⟩
    rw [card_erase_of_mem sn,hc] at this
    omega
  · have h := vertex_slice G a u W hw hf ω
    change X ^ (a u + 1) ∣ (∏ i ∈ N, (X - C (z i))) * C (gval ω z) at h
    rw [← mul_prod_erase _ _ sn, ← mul_prod_erase _ _ rn,mul_assoc,mul_assoc] at h
    exact h

open Polynomial in
private lemma omit_pair {R : Type*} [CommRing R] (x y : R) (P : R[X]) (n : ℕ)
    (hx : x ^ n = 0) (hy : y ^ n = 0) (hd : C (x - y) ∣ P)
    (h : X ^ (n+1) ∣ (X - C y) * ((X - C x) * P)) : P.coeff 0 = 0 := by
  rw [recur₂ x y P n h,hx,zero_mul,zero_add]
  have hd' : C (x-y) ∣ (X - C x) * P := dvd_mul_of_dvd_right hd _
  obtain ⟨Q,hQ⟩ := hd'
  rw [hQ,coeff_C_mul,← mul_assoc,kernel,geom_sum₂_mul,hx,hy,sub_self,zero_mul]

open Polynomial in
private lemma omit_clique {R : Type*} [CommRing R] (J : SimpleGraph B)
    (ω : EdgeOrientation J) (z : B → R) (K : Finset B) (n : ℕ) (P : R[X])
    (hK : K.card ≤ 2) (hc : J.IsClique (K : Set B))
    (hz : ∀ i ∈ K, z i ^ n = 0)
    (h : X ^ (n+1) ∣ (∏ i ∈ K, (X - C (z i))) * (P * C (gval ω z))) :
    (P * C (gval ω z)).coeff 0 = 0 := by
  classical
  rcases (show K.card = 0 ∨ K.card = 1 ∨ K.card = 2 by omega) with e | e | e
  · rw [card_eq_zero.mp e,prod_empty,one_mul] at h
    exact X_pow_dvd_iff.mp h 0 (by omega)
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    rw [prod_singleton] at h
    rw [recur _ _ _ h,hz _ (mem_singleton_self _),zero_mul]
  obtain ⟨y,x,ne,rfl⟩ := card_eq_two.mp e
  have hxy : J.Adj x y := hc (by simp) (by simp) ne.symm
  rw [prod_insert (by simp [ne]),prod_singleton,mul_assoc] at h
  apply omit_pair _ _ _ _ (hz x (by simp)) (hz y (by simp)) _ h
  apply dvd_mul_of_dvd_right
  apply _root_.map_dvd
  let e : J.edgeSet := ⟨s(x,y),hxy⟩
  have he : s((ω.chooseDart e).fst,(ω.chooseDart e).snd) = s(x,y) := ω.edge_eq e
  unfold gval
  rw [← mul_prod_erase _ _ (mem_univ e)]
  apply dvd_mul_of_dvd_left
  rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b]
  exact ⟨-1,by ring⟩

omit [Fintype B] in
private lemma prod_sign_zero {R : Type*} [CommRing R] (s : Finset B) (z : B → R) (x : R)
    (h : (∏ i ∈ s, -z i) * x = 0) : s.prod z * x = 0 := by
  rw [Finset.prod_neg,mul_assoc] at h
  exact ((IsUnit.neg isUnit_one).pow _).mul_right_eq_zero.mp h

open Polynomial in
private lemma omit_spokes [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ) (u : A)
    (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ u)
    (hf : GraphCapFails G a) (K : Finset W)
    (hK : K.card ≤ 2) (hc : (G.induce W).IsClique (K : Set W))
    (hk : ∀ i ∈ K, G.Adj u i.val ∧ a i.val < a u)
    (b : W → ℕ) (hb : ∀ i, a i.val = b i + if G.Adj u i.val ∧ i ∉ K then 1 else 0) :
    GraphCapFails (G.induce W) b := by
  classical
  by_contra h
  let I := cappedIdeal (fun i : W => a i.val)
  let z := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
  let N := univ.filter (fun i : W => G.Adj u i.val)
  let ω := orient (G.induce W)
  have sub : K ⊆ N := fun i hi => mem_filter.mpr ⟨mem_univ _,(hk i hi).1⟩
  have hv := vertex_slice G a u W hw hf ω
  change X ^ (a u + 1) ∣ (∏ i ∈ N, (X - C (z i))) * C (gval ω z) at hv
  let P := ∏ i ∈ N \ K, (X - C (z i))
  rw [← prod_sdiff sub,mul_assoc] at hv
  have hh := omit_clique (G.induce W) ω z K (a u) P hK hc (by
    intro i hi
    have hz : z i ^ (a i.val + 1) = 0 := by
      unfold z
      rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i,rfl⟩
    exact pow_eq_zero_of_le (hk i hi).2 hz) (dvd_trans hv (dvd_of_eq (mul_left_comm _ _ _)))
  have hn := residue_nonzero (G.induce W) (fun i => a i.val) b (N \ K)
    (by intro i; simpa [N] using hb i) (survives_of_not_fails h) ω
  rw [coeff_mul_C,← constantCoeff_apply] at hh
  simp only [P,_root_.map_prod,_root_.map_sub,show constantCoeff (X : (MvPolynomial W ℚ ⧸ I)[X]) = 0 by simp [constantCoeff_apply],
    show ∀ i : W, constantCoeff (C (z i)) = z i by simp [constantCoeff_apply],zero_sub] at hh
  apply hn
  exact prod_sign_zero (N \ K) z _ hh

end Slice

-- A unit root and two independent neighbors give a failure after marking both neighbors.
private theorem pairFail {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ)
    (hf : GraphCapFails G a)
    (u r s : A) (hu : (deg G u : ℤ) - a u = 1) (hr : G.Adj u r) (hs : G.Adj u s)
    (hne : r ≠ s) (hna : ¬G.Adj r s) (hsum : a u ≤ a r + a s) :
    let B : Set A := (↑({u} : Finset A) : Set A)ᶜ
    let I : Finset B := {⟨r,by simpa [B] using hr.ne.symm⟩,⟨s,by simpa [B] using hs.ne.symm⟩}
    ¬ GraphCapSurvivesInt ((G.induce B).induce (↑I : Set B)ᶜ)
        (fun w => (a w.val.val : ℤ) - degIn (G.induce B) I w.val) := by
  classical
  intro B I h
  let x : B := ⟨r,by simpa [B] using hr.ne.symm⟩
  let y : B := ⟨s,by simpa [B] using hs.ne.symm⟩
  have hxy : x ≠ y := fun e => hne (congrArg Subtype.val e)
  have hi : (G.induce B).IsIndepSet (I : Set B) := by
    change (G.induce B).IsIndepSet (↑({x,y} : Finset B) : Set B)
    intro i h₁ j h₂ hij
    simp only [mem_coe,mem_insert,mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact (hij rfl).elim
    · exact hna
    · exact fun h => hna h.symm
    · exact (hij rfl).elim
  obtain ⟨ω,t,ht,hz,hn⟩ := (capFails_iff_coeff_zero.2.2.2 (G.induce B)
    (fun i => a i.val) I hi).mpr (by convert! h using 1)
  have hmul := annihilate G a u hu B (by simp [B]) hf ω x y hxy hr hs
  exact detect_pair (fun i : B => a i.val) _ x y hxy t ht
    (hz x (mem_insert_self ..)) (hz y (mem_insert_of_mem (mem_singleton_self _))) hn
    (a u) hsum (by convert! hmul using 1)

private theorem twoDeg {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) {r s : A}
    (h : r ≠ s) (x : A) :
    degIn G {r,s} x = (if G.Adj r x then 1 else 0) + (if G.Adj s x then 1 else 0) := by
  have hh : degIn G {r,s} x = ∑ z ∈ ({r,s} : Finset A), if G.Adj x z then 1 else 0 := by rw [degIn_card,card_filter]
  rw [hh, sum_insert (by simp [h]), sum_singleton, adj_comm (u := x) (v := r), adj_comm (u := x) (v := s)]

set_option maxHeartbeats 320000 in
private theorem marked {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : R.piPot S ≤ 13)
    {u r s : R.FVert} (hu : u ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hc : R.IsCUnit u) (hur : R.F.Adj u r) (hus : R.F.Adj u s)
    (hne : r ≠ s) (hna : ¬R.F.Adj r s) (hle : q R S r + q R S s ≤ 10 + q R S u) :
    Failed R ((S \ {r,s}).erase u) (q R (S \ {r,s})) := by
  classical
  let G := R.F.induce (S : Set R.FVert)
  let a (v : S) := 10 - q R S v.val
  let v : S := ⟨u,hu⟩
  let x : S := ⟨r,hr⟩
  let y : S := ⟨s,ht⟩
  have he (i : S) : (deg G i : ℤ) - a i = R.cDemand i.val := by
    change (deg (R.F.induce (S : Set R.FVert)) i : ℤ) - ((10 - q R S i.val : ℕ) : ℤ) = _
    rw [deg_induced]
    have := qeq R S i.val
    have := bound R hs hp i.2
    omega
  have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
  have hn := pairFail G a (start R hs hp)
    v x y ((he v).trans hc) hur hus hxy hna (by
      change 10 - q R S u ≤ 10 - q R S r + (10 - q R S s)
      have := bound R hs hp hu
      omega)
  let B : Set S := (↑({v} : Finset S) : Set S)ᶜ
  let xx : B := ⟨x,by simp [B,x,v,hur.ne.symm]⟩
  let yy : B := ⟨y,by simp [B,y,v,hus.ne.symm]⟩
  let I : Finset B := {xx,yy}
  let T := (S \ {r,s}).erase u
  let C := (↑I : Set B)ᶜ
  have mem (i : B) : i ∈ C ↔ i.val.val ≠ r ∧ i.val.val ≠ s := by
    simp only [C,I,Set.mem_compl_iff,mem_coe,mem_insert,mem_singleton,not_or]
    exact and_congr (not_congr ⟨fun h => congrArg (fun z : B => z.val.val) h,fun h => Subtype.ext (Subtype.ext h)⟩) (not_congr ⟨fun h => congrArg (fun z : B => z.val.val) h,fun h => Subtype.ext (Subtype.ext h)⟩)
  let e : R.F.induce (T : Set R.FVert) ≃g (G.induce B).induce C := by
    refine RelIso.mk (Equiv.ofBijective (fun i : T => ?_) ?_) ?_
    · have h := mem_erase.mp i.2
      have h' := mem_sdiff.mp h.2
      let j : B := ⟨⟨i.val,h'.1⟩,by simp [B,v,h.1]⟩
      exact ⟨j,(mem j).mpr (by simpa [j] using h'.2)⟩
    · constructor
      · intro i j hij
        exact Subtype.ext (congrArg (fun z : C => z.val.val.val) hij)
      · intro i
        have h : i.val.val.val ≠ u := by
          exact fun h => i.val.property (mem_singleton.mpr (Subtype.ext h))
        exact ⟨⟨i.val.val.val,mem_erase.mpr ⟨h,mem_sdiff.mpr
          ⟨i.val.val.property,by simpa using (mem i.val).mp i.property⟩⟩⟩,rfl⟩
    · exact Iff.rfl
  by_contra h
  apply hn
  exact transport_survival (a := fun i : T => ((10 - q R (S \ {r,s}) i.val : ℕ) : ℤ)) (b := fun z : C => (a z.val.val : ℤ) - degIn (G.induce B) I z.val) e (by
    intro i
    have hsub : ({r,s} : Finset R.FVert) ⊆ S := insert_subset hr (singleton_subset_iff.mpr ht)
    change _ = (a (e i).val.val : ℤ) - (degIn (G.induce B) {xx,yy} (e i).val : ℤ)
    rw [twoDeg _ (show xx ≠ yy from fun h => hxy (congrArg Subtype.val h)),qdiff R hsub]
    change _ = ((10 - q R S i.val : ℕ) : ℤ) - ((if R.F.Adj r i.val then 1 else 0) +
      (if R.F.Adj s i.val then 1 else 0) : ℕ)
    rw [twoDeg _ hne]
    have := bound R hs hp (mem_sdiff.mp (mem_erase.mp i.property).2).1
    split_ifs <;> omega
    ) (survives_of_not_fails h)

private theorem mono {S T : Finset R.FVert} (h : S ⊆ T) (i : R.FVert) :
    degIn R.F S i ≤ degIn R.F T i := by
  rw [degIn_card, degIn_card]
  exact card_le_card (filter_subset_filter _ h)

private theorem touch {S : Finset R.FVert} {u i : R.FVert} (h : u ∈ S) (ha : R.F.Adj i u) :
    1 ≤ degIn R.F S i := by
  rw [degIn_card]
  exact card_pos.mpr ⟨u,mem_filter.mpr ⟨h,ha⟩⟩

-- No vertex outside B can be released using only vertices of B.
private def Closed (T B : Finset R.FVert) :=
  ∀ i ∈ T, i ∉ B → (degIn R.F B i : ℤ) < R.cDemand i

private theorem spread {T B : Finset R.FVert} (hc : Closed R T B) {u v : R.FVert}
    (hu : u ∈ B) (hv : v ∈ T) (h : R.IsCUnit v) (e : R.F.Adj u v) : v ∈ B := by
  by_contra hn
  have hh := hc _ hv hn
  rw [show R.cDemand v = 1 from h] at hh
  have := touch R hu e.symm
  omega

-- B is the complement of a minimal failure. A is the complement of its budget witness.
-- Equality of potentials forces every exempted vertex into A.
private theorem obstruction {T U : Finset R.FVert} {p : R.FVert → ℕ}
    (hu : U ⊆ T) (hf : Failed R U p) (hp : ∀ i ∈ U, p i ≤ 9 ∧ p i ≤ q R T i) :
    ∃ A ⊆ T, ∃ B ⊆ A, T \ U ⊆ B ∧ Closed R T B ∧
      R.piPot A + 12 ≤ R.piPot T ∧
      (∀ i ∈ T, p i < q R T i → R.piPot A + 12 = R.piPot T → i ∈ A) ∧
      (∀ i ∈ T, p i < q R T i → R.IsCUnit i → i ∈ B) := by
  obtain ⟨W,hw,hpos,Z,hz,hbad⟩ := witness R hf (fun i hi => by
    have := mono R hu i
    have := qeq R U i
    have := qeq R T i
    obtain ⟨h₁,h₂⟩ := hp i hi
    exact ⟨h₁,by omega⟩)
  have hwt := hw.trans hu
  have hzt := hz.trans hwt
  have hd := delta R hzt
  rw [← Nat.cast_sum] at hd
  have hle := sum_le_sum (s := Z) (f := p) (g := q R T)
    (fun i hi => (hp i (hw (hz hi))).2)
  refine ⟨T \ Z,sdiff_subset,T \ W,sdiff_subset_sdiff (Subset.refl _) hz,
    sdiff_subset_sdiff (Subset.refl _) hw,?_,by omega,?_,?_⟩
  · intro i hi hn
    have hiw : i ∈ W := by by_contra h; exact hn (mem_sdiff.mpr ⟨hi,h⟩)
    have := hpos _ hiw
    have := (hp _ (hw hiw)).2
    have := qeq R T i
    have := degIn_sdiff R.F hwt i
    omega
  · intro i hi hiq he
    refine mem_sdiff.mpr ⟨hi,fun hiz => ?_⟩
    have := sum_lt_sum (s := Z) (f := p) (g := q R T)
      (fun j hj => (hp j (hw (hz hj))).2) ⟨i,hiz,hiq⟩
    omega
  · intro i hi hiq hc
    refine mem_sdiff.mpr ⟨hi,fun hiw => ?_⟩
    have := hpos _ hiw
    have := qeq R T i
    have := mono R hwt i
    unfold ProperChargedRestriction.IsCUnit at hc
    omega

private theorem pairBound {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : R.piPot S ≤ 13)
    {u r s : R.FVert} (hu : u ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hc : R.IsCUnit u) (hur : R.F.Adj u r) (hus : R.F.Adj u s)
    (hne : r ≠ s) (hna : ¬R.F.Adj r s) (hle : q R S r + q R S s ≤ 10 + q R S u) :
    ∃ A ⊆ S \ {r,s}, ∃ B ⊆ A, u ∈ B ∧ Closed R (S \ {r,s}) B ∧
      R.piPot A + q R S r + q R S s ≤ R.piPot S := by
  have hf := marked R hs hp hu hr ht hc hur hus hne hna hle
  have hsub : ({r,s} : Finset R.FVert) ⊆ S := insert_subset hr (singleton_subset_iff.mpr ht)
  have he : inducedEdges R.F {r,s} = 0 := by
    have h := sum_degIn R.F {r,s}
    simp [twoDeg R.F hne,hne,hna,show ¬ R.F.Adj s r from fun e => hna e.symm] at h
    omega
  have hd := delta R hsub
  simp only [he, sum_insert (show r ∉ ({s} : Finset R.FVert) by simp [hne]),sum_singleton,
    card_insert_of_notMem (show r ∉ ({s} : Finset R.FVert) by simp [hne]),card_singleton] at hd
  obtain ⟨A,ha,B,hb,hu',hcl,hp',_⟩ := obstruction R (erase_subset _ _) hf (fun i hi => by
    have h := bound R hs hp (mem_sdiff.mp (mem_erase.mp hi).2).1
    refine ⟨?_,le_rfl⟩
    rw [qdiff R hsub,twoDeg _ hne]
    split_ifs <;> omega)
  exact ⟨A,ha,B,hb,hu' (by simp [hu,hur.ne,hus.ne]),hcl,by omega⟩

private noncomputable def chargeAfter (p : R.FVert → ℕ) (v : R.FVert)
    (E : Finset R.FVert) (i : R.FVert) := p i + if R.F.Adj v i ∧ i ∉ E then 1 else 0

private theorem delete {S E : Finset R.FVert} {v : R.FVert} {p : R.FVert → ℕ}
    (hf : Failed R S p) (hp : ∀ i ∈ S, p i ≤ 9) (hv : v ∈ S)
    (hsmall : E.card ≤ 2) (he : R.F.IsClique (E : Set R.FVert))
    (hle : ∀ i ∈ E, R.F.Adj v i ∧ p v < p i) :
    Failed R (S.erase v) (chargeAfter R p v E) := by
  classical
  let G := R.F.induce (S : Set R.FVert)
  let a (i : S) := 10 - p i.val
  let x : S := ⟨v,hv⟩
  let W : Set S := {i | i ≠ x}
  let K := univ.filter (fun i : W => i.val.val ∈ E)
  let b (i : W) := 10 - chargeAfter R p v E i.val.val
  have hcard : K.card ≤ 2 := by
    apply le_trans _ hsmall
    exact card_le_card_of_injOn (fun i : W => i.val.val)
      (fun i hi => (mem_filter.mp hi).2) (fun i _ j _ eq => Subtype.ext (Subtype.ext eq))
  have hcl : (G.induce W).IsClique (K : Set W) := by
    intro i hi j hj ne
    exact he (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (fun h => ne (Subtype.ext (Subtype.ext h)))
  have hdel := omit_spokes G a x W (fun _ => Iff.rfl) hf K hcard hcl (by
    intro i hi
    obtain ⟨adj,le⟩ := hle _ (mem_filter.mp hi).2
    have := hp _ i.val.property
    exact ⟨adj,show 10 - p i.val.val < 10 - p v by omega⟩) b (by
      intro i
      change 10 - p i.val.val = b i + if R.F.Adj v i.val.val ∧ i ∉ K then 1 else 0
      simp only [b,K,mem_filter,mem_univ,true_and,chargeAfter]
      have := hp _ i.val.property
      split_ifs <;> omega)
  let g : G.induce W ≃g R.F.induce (↑(S.erase v) : Set R.FVert) := {
    toFun := fun i => ⟨i.val.val,mem_erase.mpr
      ⟨fun e => i.property (Subtype.ext e),i.val.property⟩⟩
    invFun := fun j => ⟨⟨j.val,(mem_erase.mp j.property).2⟩,
      fun h => (mem_erase.mp j.property).1 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact transfer_failure g (fun _ => rfl) (fail_cast hdel)

private theorem size : (univ : Finset R.FVert).card = R.fVerts.card :=
  card_univ.trans (Fintype.card_coe _)

end Residual

-- Local planar augmentation. Work on a fixed dart set with unused darts as
-- fixed points. Inserting both darts of a new edge either joins components
-- or splits a face. The cycle-count conventions agree with Planar.Heredity.
namespace Rim
section
open Equiv Equiv.Perm
variable {D : Type*} [Finite D]

private abbrev cyc (p : Perm D) := SameCycle.setoid p
private noncomputable def cnt (R : Setoid D) := Nat.card (Quotient R)

private lemma cycle_le {p : Perm D} {R : Setoid D} :
    cyc p ≤ R ↔ ∀ x, R x (p x) := by
  refine ⟨fun h x => h (SameCycle.rfl.apply_right), ?_⟩
  intro h x y hxy
  obtain ⟨n, rfl⟩ := SameCycle.exists_nat_pow_eq hxy
  clear hxy
  induction n with
  | zero => exact R.refl' x
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact R.trans' ih (h _)

private lemma stepC (p : Perm D) (x : D) : (cyc p) x (p x) :=
  cycle_le.mp le_rfl x

variable [DecidableEq D]

private lemma swap_le {a b : D} {R : Setoid D} :
    cyc (swap a b) ≤ R ↔ R a b := by
  rw [cycle_le]
  refine ⟨fun h => by simpa using h a, fun h x => ?_⟩
  by_cases ha : x = a
  · simpa [ha]
  by_cases hb : x = b
  · simpa [hb] using R.symm' h
  rw [swap_apply_of_ne_of_ne ha hb]

private lemma cnt_merge {R : Setoid D} {a b : D} (h : ¬ R a b) :
    cnt (R ⊔ cyc (swap a b)) + 1 = cnt R := by
  classical
  let q := Quotient.mk R
  have hab : q a ≠ q b := fun e => h (Quotient.exact e)
  let f : D → {z : Quotient R // z ≠ q b} := fun x =>
    if hx : q x = q b then ⟨q a, hab⟩ else ⟨q x, hx⟩
  have sur : Function.Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact ⟨x, Subtype.ext (by simp [f, hz, q] at *)⟩
  let S := R ⊔ cyc (swap a b)
  have he : S = Setoid.ker f := by
    apply le_antisymm
    · refine sup_le (fun x y e => ?_) (swap_le.mpr ?_)
      · change f x = f y
        have : q x = q y := Quotient.sound e
        simp [f, this]
      · change f a = f b
        simp [f, hab]
    · have sub : R ≤ S := le_sup_left
      have ab : S a b := swap_le.mp le_sup_right
      have aux (x : D) : S x (f x).val.out := by
        have rel (z : D) : S z (q z).out :=
          sub (Quotient.exact (Quotient.out_eq (q z)).symm)
        dsimp [f]
        split
        · next hx => exact S.trans' (sub (Quotient.exact hx)) (S.trans' (S.symm' ab) (rel a))
        · exact rel x
      intro x y e
      change f x = f y at e
      exact S.trans' (aux x) (S.symm' (e.symm ▸ aux y : S y (f x).val.out))
  change cnt S + 1 = _
  rw [he, cnt, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f sur)]
  let := Fintype.ofFinite (Quotient R)
  unfold cnt
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun z => z = q b), Fintype.card_subtype_eq]
  have : 0 < Fintype.card (Quotient R) := Fintype.card_pos_iff.mpr ⟨q a⟩
  omega

omit [DecidableEq D] in
private lemma cyc_mul_le (p q : Perm D) : cyc (p * q) ≤ cyc p ⊔ cyc q := by
  apply cycle_le.mpr
  intro x
  exact (cyc p ⊔ cyc q).trans' ((le_sup_right : cyc q ≤ cyc p ⊔ cyc q) (stepC q x)) ((le_sup_left : cyc p ≤ cyc p ⊔ cyc q) (stepC p (q x)))

private lemma swap_merge {p : Perm D} {a b : D} (h : ¬ (cyc p) a b) :
    cyc (p * swap a b) = cyc p ⊔ cyc (swap a b) := by
  let R := cyc (p * swap a b)
  have back (x : D) (hx : (cyc p) a x) : R x a := by
    obtain ⟨n, hn⟩ := SameCycle.exists_nat_pow_eq ((cyc p).symm' hx)
    induction n generalizing x with
    | zero =>
      change x = a at hn
      exact hn ▸ R.refl' x
    | succ n ih =>
      by_cases e : x = a
      · exact e ▸ R.refl' x
      have ne : x ≠ b := fun eq => h (eq ▸ hx)
      have st := stepC (p * swap a b) x
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne e ne] at st
      rw [pow_succ, Perm.mul_apply] at hn
      exact R.trans' st (ih _ ((cyc p).trans' hx (stepC p x)) hn)
  have ab : R a b := by
    have st := stepC (p * swap a b) b
    rw [Perm.mul_apply, swap_apply_right] at st
    exact R.symm' (R.trans' st (back _ (stepC p a)))
  have sub : cyc (swap a b) ≤ R := swap_le.mpr ab
  refine le_antisymm (cyc_mul_le ..) (sup_le ?_ sub)
  have e : p * swap a b * swap a b = p := by simp [mul_assoc]
  have hh : cyc (p * swap a b * swap a b) ≤ R := (cyc_mul_le ..).trans (sup_le le_rfl sub)
  rw [e] at hh
  exact hh

private noncomputable def mov (s : Perm D) := Nat.card {x // s x ≠ x}

omit [Finite D] in
private lemma mov_eq [Fintype D] (s : Perm D) :
    mov s = (Finset.univ.filter fun x => s x ≠ x).card := by
  rw [mov, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Finite D] in
private lemma undo (p : Perm D) (a b : D) : p * swap a b * swap a b = p := by
  simp [mul_assoc]

private lemma unpair {s : Perm D} (hs : Function.Involutive s)
    {a b : D} (hab : a ≠ b) (e : s a = b) :
    let t := s * swap a b
    Function.Involutive t ∧ t a = a ∧ t b = b ∧ mov t + 2 = mov s ∧
    cyc s = cyc t ⊔ cyc (swap a b) := by
  let t := s * swap a b
  have eb : s b = a := e ▸ hs a
  have ta : t a = a := by simp [t, eb]
  have tb : t b = b := by simp [t, e]
  have other (x : D) (ha : x ≠ a) (hb : x ≠ b) : t x = s x := by
    simp [t, swap_apply_of_ne_of_ne ha hb]
  refine ⟨?_,ta,tb,?_,?_⟩
  · intro x
    by_cases ha : x = a
    · simp [ha, eb]
    by_cases hb : x = b
    · simp [hb, e]
    change t (t x) = _
    rw [other x ha hb, other _ (fun z => hb (s.injective (z.trans eb.symm)))
      (fun z => ha (s.injective (z.trans e.symm))), hs x]
  · let _ := Fintype.ofFinite D
    let A := Finset.univ.filter fun x => t x ≠ x
    have he : (Finset.univ.filter fun x => s x ≠ x) = insert a (insert b A) := by
      ext x
      by_cases ha : x = a
      · simp [ha, e, hab.symm]
      by_cases hb : x = b
      · simp [hb, eb, hab]
      simp [A, ha, hb, other x ha hb]
    rw [mov_eq, mov_eq, he, Finset.card_insert_of_notMem (by simp [A,hab,ta]),
      Finset.card_insert_of_notMem (by simp [A,tb])]
  · have h : ¬ (cyc t) a b := fun z => hab (SameCycle.eq_of_left z ta)
    exact (congrArg cyc (undo s a b)).symm.trans (swap_merge h)

/-- Twice the Euler deficit on a fixed dart set. The cycles of `r` are vertices,
the two-element orbits of `s` are edges, and the cycles of `r * s` are faces.
The join counts components. A fixed point of `s` records an unused dart. -/
private noncomputable def defect (r s : Perm D) : ℤ :=
  mov s + 4 * (cnt (cyc r ⊔ cyc s) : ℤ) - 2 * cnt (cyc r) - 2 * cnt (cyc (r * s))

-- Extending a permutation by fixed points adds a singleton cycle per new dart.
variable {A : Type*} [Finite A]
omit [DecidableEq D] in
private lemma cnt_image (R : Setoid A) (S : Setoid D) (f : A → D)
    (hr : ∀ x y, R x y ↔ S (f x) (f y))
    (hi : ∀ x, x ∉ Set.range f → ∀ y, S x y → x = y) :
    cnt S = cnt R + Nat.card {x // x ∉ Set.range f} := by
  let g : Quotient R → Quotient S := Quotient.lift (fun x => Quotient.mk S (f x))
    fun x y h => Quotient.sound ((hr x y).mp h)
  let k : {x // x ∉ Set.range f} → Quotient S := fun x => Quotient.mk S x.val
  have dis (a : Quotient R) (b : {x // x ∉ Set.range f}) : k b ≠ g a := by
    induction a using Quotient.inductionOn with
    | _ x => exact fun e => b.property ⟨x,(hi _ b.property _ (Quotient.exact e)).symm⟩
  have bij : Function.Bijective (Sum.elim g k) := by
    constructor
    · rintro (a|a) (b|b) e
      · induction a using Quotient.inductionOn with
        | _ x =>
          induction b using Quotient.inductionOn with
          | _ y => exact congrArg Sum.inl (Quotient.sound ((hr x y).mpr (Quotient.exact e)))
      · exact (dis a b e.symm).elim
      · exact (dis b a e).elim
      · exact congrArg Sum.inr (Subtype.ext (hi _ a.property _ (Quotient.exact e)))
    · intro z
      induction z using Quotient.inductionOn with
      | _ x =>
        by_cases h : x ∈ Set.range f
        · obtain ⟨y,rfl⟩ := h
          exact ⟨Sum.inl (Quotient.mk R y),rfl⟩
        · exact ⟨Sum.inr ⟨x,h⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ bij)).symm.trans Nat.card_sum

omit [DecidableEq D] in
private lemma restrict_count (f : A → D) (hf : Function.Injective f)
    (p q : Perm A) (r s : Perm D) (hp : ∀ a, r (f a) = f (p a))
    (hq : ∀ a, s (f a) = f (q a))
    (hi : ∀ x, x ∉ Set.range f → r x = x ∧ s x = x) :
    (∀ a b, (cyc p ⊔ cyc q) a b ↔ (cyc r ⊔ cyc s) (f a) (f b)) ∧
    cnt (cyc r ⊔ cyc s) = cnt (cyc p ⊔ cyc q) + Nat.card {x // x ∉ Set.range f} := by
  classical
  let R := cyc p ⊔ cyc q
  let S := cyc r ⊔ cyc s
  let g : D → Quotient R ⊕ D := fun x =>
    if hx : x ∈ Set.range f then Sum.inl (Quotient.mk R hx.choose) else Sum.inr x
  have gf (a) : g (f a) = Sum.inl (Quotient.mk R a) := by
    have h : f a ∈ Set.range f := ⟨a,rfl⟩
    simp [g,hf h.choose_spec]
  have forward : R ≤ Setoid.comap f S := by
    have l : cyc r ≤ S := le_sup_left
    have u : cyc s ≤ S := le_sup_right
    refine sup_le (cycle_le.mpr fun a => ?_) (cycle_le.mpr fun a => ?_)
    · rw [Setoid.comap_rel, ← hp]; exact l (stepC ..)
    · rw [Setoid.comap_rel, ← hq]; exact u (stepC ..)
  have back : S ≤ Setoid.ker g := by
    have l : cyc p ≤ R := le_sup_left
    have u : cyc q ≤ R := le_sup_right
    refine sup_le (cycle_le.mpr fun x => ?_) (cycle_le.mpr fun x => ?_)
    · by_cases h : x ∈ Set.range f
      · obtain ⟨a,rfl⟩ := h
        rw [Setoid.ker_def,hp,gf,gf]
        exact congrArg Sum.inl (Quotient.sound (l (stepC ..)))
      · rw [(hi x h).1]
    · by_cases h : x ∈ Set.range f
      · obtain ⟨a,rfl⟩ := h
        rw [Setoid.ker_def,hq,gf,gf]
        exact congrArg Sum.inl (Quotient.sound (u (stepC ..)))
      · rw [(hi x h).2]
  have rel (a b) : R a b ↔ S (f a) (f b) := by
    refine ⟨fun h => forward h, fun h => ?_⟩
    have e : g (f a) = g (f b) := back h
    rw [gf,gf] at e
    exact Quotient.exact (Sum.inl.inj e)
  refine ⟨rel,cnt_image R S f rel ?_⟩
  intro x hx y h
  have e : g x = g y := back h
  by_cases hy : y ∈ Set.range f
  · obtain ⟨a,rfl⟩ := hy
    rw [gf] at e
    simp only [g,dite_eq_right hx] at e
    contradiction
  · simp only [g,dite_eq_right hx,dite_eq_right hy] at e
    exact Sum.inr.inj e
variable {V : Type*} [Fintype V] {H : SimpleGraph V}

private lemma dart_card (G : SimpleGraph V) :
    Nat.card G.Dart = 2 * numEdges G := by
  classical
  rw [numEdges, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    dart_card_eq_twice_card_edges,edgeFinset_card]

private lemma join_rel {r : Perm H.Dart} (hr : ∀ x y, (cyc r) x y ↔ x.fst = y.fst)
    (x y : H.Dart) : (cyc r ⊔ cyc (dartSymmEquiv H)) x y ↔ H.Reachable x.fst y.fst := by
  let R := cyc r ⊔ cyc (dartSymmEquiv H)
  have l : cyc r ≤ R := le_sup_left
  have u : cyc (dartSymmEquiv H) ≤ R := le_sup_right
  constructor
  · have sub : R ≤ Setoid.comap (fun d : H.Dart => d.fst) H.reachableSetoid := by
      refine sup_le (fun a b h => ?_) (cycle_le.mpr fun a => ?_)
      · change H.Reachable a.fst b.fst
        rw [(hr a b).mp h]
      · exact a.adj.reachable
    exact fun h => sub h
  · rintro ⟨w⟩
    suffices ∀ {a b} (_ : H.Walk a b) (d e : H.Dart), d.fst = a → e.fst = b → R d e from
      this w x y rfl rfl
    intro a b p
    induction p with
    | nil =>
      intro d e hd he
      exact l ((hr _ _).mpr (hd.trans he.symm))
    | @cons a b c hab w ih =>
      intro d e hd he
      let z : H.Dart := ⟨(a,b),hab⟩
      exact R.trans' (l ((hr d z).mpr hd))
        (R.trans' (u (stepC _ z)) (ih z.symm e rfl he))

private noncomputable def isoCount (G : SimpleGraph V) :=
  Nat.card {v : V // ∀ w, ¬ G.Adj v w}

-- The source map misses precisely the isolated vertices. Each of them also
-- forms a singleton component missing from the join of the dart relations.
private lemma graph_counts {r : Perm H.Dart} (hr : ∀ x y, (cyc r) x y ↔ x.fst = y.fst) :
    Nat.card V = cnt (cyc r) + isoCount H ∧
    Nat.card H.ConnectedComponent = cnt (cyc r ⊔ cyc (dartSymmEquiv H)) + isoCount H := by
  have h (v : V) : v ∉ Set.range ((fun d : H.Dart => d.fst) : H.Dart → V) ↔ ∀ w, ¬ H.Adj v w := by
    constructor
    · exact fun hn w hw => hn ⟨⟨(v,w),hw⟩,rfl⟩
    · rintro hn ⟨x,rfl⟩; exact hn _ x.adj
  have he : Nat.card {v // v ∉ Set.range ((fun d : H.Dart => d.fst) : H.Dart → V)} = isoCount H :=
    Nat.card_congr (Equiv.subtypeEquivRight h)
  constructor
  · have e := cnt_image (cyc r) (⊥ : Setoid V) (fun d : H.Dart => d.fst) hr (fun _ _ _ hy => hy)
    rw [he] at e
    exact (Nat.card_congr Setoid.quotientBotEquiv).symm.trans e
  · have e := cnt_image _ H.reachableSetoid (fun d : H.Dart => d.fst) (join_rel hr) (by
      intro x hx y hxy
      by_contra ne
      obtain ⟨w,hw⟩ := Reachable.nonempty_neighborSet_left ne hxy
      exact (h x).mp hx w hw)
    rw [he] at e
    exact e

private lemma euler_iff {r : Perm H.Dart} (hr : ∀ x y, (cyc r) x y ↔ x.fst = y.fst) :
    defect r (dartSymmEquiv H) = 0 ↔
    Nat.card V + cnt (cyc (r * dartSymmEquiv H)) =
      numEdges H + 2 * (Nat.card H.ConnectedComponent - isoCount H) + isoCount H := by
  obtain ⟨hv,hc⟩ := graph_counts hr
  have hm : mov (dartSymmEquiv H) = Nat.card H.Dart :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun d => d.symm_ne)
  rw [defect, hm, dart_card]
  omega

private lemma rotation_rel (m : PlanarMap H) (x y : H.Dart) :
    (cyc m.rot) x y ↔ x.fst = y.fst := by
  have sub : cyc m.rot ≤ Setoid.ker (fun d : H.Dart => d.fst) :=
    cycle_le.mpr fun d => (m.rot_fst d).symm
  exact ⟨fun h => sub h,m.rot_single_cycle x y⟩

private lemma planar_of_rot (r : Perm H.Dart) (hr : ∀ x y, (cyc r) x y ↔ x.fst = y.fst)
    (hz : defect r (dartSymmEquiv H) = 0) : IsPlanar H :=
  ⟨⟨r,fun d => ((hr _ _).mp (stepC r d)).symm,fun x y => (hr x y).mpr,
    (euler_iff hr).mp hz⟩⟩

private lemma split_cycle {p : Perm D} {a b : D} (ne : a ≠ b) (h : (cyc p) a b) :
    cnt (cyc (p * swap a b)) = cnt (cyc p) + 1 := by
  classical
  have ex : ∃ k : ℕ, (p ^ k) b = a := SameCycle.exists_nat_pow_eq ((cyc p).symm' h)
  let n := Nat.find ex
  have hn : (p ^ n) b = a := Nat.find_spec ex
  have min (i : ℕ) (hi : (p ^ i) b = a) : n ≤ i := Nat.find_min' ex hi
  have pos : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,pow_zero] at hn
    exact ne hn.symm
  let q := p * swap a b
  have nb (i : ℕ) (lo : 0 < i) (hi : i ≤ n) : (p ^ i) b ≠ b := by
    intro e
    have he : (p ^ (n-i)) b = a := by
      have h' := hn
      rw [← Nat.sub_add_cancel hi,pow_add,Perm.mul_apply,e] at h'
      exact h'
    have := min _ he
    omega
  have orbit (k : ℕ) : (q ^ k) a = a ∨ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ (q ^ k) a = (p ^ i) b := by
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases ha : (q ^ k) a = a
      · exact .inr ⟨1,by decide,pos,by simp [q,ha]⟩
      obtain ⟨i,lo,hi,eq⟩ := ih.resolve_left ha
      have il : i < n := lt_of_le_of_ne hi (by rintro rfl; exact ha (eq.trans hn))
      refine .inr ⟨i+1,by omega,il,?_⟩
      rw [pow_succ',Perm.mul_apply,show q = p * swap a b from rfl,Perm.mul_apply,
        swap_apply_of_ne_of_ne ha (by rw [eq];exact nb i lo hi),eq]
  have sep : ¬ (cyc q) a b := by
    intro hab
    obtain ⟨k,hk⟩ := SameCycle.exists_nat_pow_eq hab
    rcases orbit k with e|⟨i,lo,hi,eq⟩
    · exact ne (e.symm.trans hk)
    exact nb i lo hi (eq.symm.trans hk)
  have hc := cnt_merge sep
  rw [← swap_merge sep,show q * swap a b = p from undo ..] at hc
  exact hc.symm

private lemma link {r t : Perm D} {a : D} (ht : Function.Involutive t)
    (hr : r a = a) (ha : t a = a) (d : D) :
    let q := r * swap a d
    defect q t = defect r t ∧ cyc q = cyc r ⊔ cyc (swap a d) ∧
      cyc (q*t) = cyc (r*t) ⊔ cyc (swap a (t d)) := by
  intro q
  by_cases h : a = d
  · subst d
    have he : ∀ R : Setoid D, R ⊔ cyc (swap a a) = R :=
      fun R => sup_eq_left.mpr (swap_le.mpr (R.refl' _))
    rw [ha,he,he]
    rw [show q = r from by simp [q,show Equiv.refl D = (1 : Perm D) from rfl]]
    exact ⟨rfl,rfl,rfl⟩
  have ne : ¬ (cyc r) a d := fun e => h (SameCycle.eq_of_left e hr)
  have nf : ¬ (cyc (r*t)) a (t d) := by
    intro e
    have eq := SameCycle.eq_of_left e (show (r*t) a = a by simp [ha,hr])
    exact h (t.injective (ha.trans eq))
  have nc : ¬ (cyc r ⊔ cyc t) a d := by
    have le : cyc r ⊔ cyc t ≤ Setoid.ker (fun i => i = a) := by
      apply sup_le <;> apply cycle_le.mpr <;> intro i <;> rw [Setoid.ker_def]
      · exact propext ⟨fun e => e.symm ▸ hr, fun e => r.injective (e.trans hr.symm)⟩
      · exact propext ⟨fun e => e.symm ▸ ha, fun e => t.injective (e.trans ha.symm)⟩
    intro e
    have eq : (a = a) = (d = a) := le e
    exact h (eq.mp rfl).symm
  have eq : q*t = r*t*swap a (t d) := by
    ext z
    by_cases hz : z = a
    · simp [q,hz,ha,ht d]
    by_cases hz' : z = t d
    · simp [q,hz',ha,ht d]
    have h₁ : t z ≠ a := fun e => hz (t.injective (e.trans ha.symm))
    have h₂ : t z ≠ d := fun e => hz' ((ht z).symm.trans (congrArg t e))
    simp [q,swap_apply_of_ne_of_ne hz hz',swap_apply_of_ne_of_ne h₁ h₂]
  have er : cyc q = _ := swap_merge ne
  have ef : cyc (q*t) = cyc (r*t) ⊔ cyc (swap a (t d)) := by rw [eq]; exact swap_merge nf
  refine ⟨?_,er,ef⟩
  unfold defect
  rw [er,ef,sup_right_comm (cyc r) (cyc (swap a d)) (cyc t)]
  have := cnt_merge ne
  have := cnt_merge nf
  have := cnt_merge nc
  omega

private lemma join_pair {r s : Perm D} {a b : D} (hs : Function.Involutive s)
    (ne : a ≠ b) (he : s a = b) :
    let t := s * swap a b
    defect r t = 0 →
    ((cyc (r*t)) a b ∨ ¬ (cyc r ⊔ cyc t) a b) → defect r s = 0 := by
  intro t h hep
  obtain ⟨_,_,_,hm,hc⟩ := unpair hs ne he
  change mov t + 2 = mov s at hm
  change cyc s = cyc t ⊔ _ at hc
  have ht : r * s = r * t * swap a b := by rw [mul_assoc, show t * swap a b = s from undo ..]
  unfold defect at *
  rw [hc,← sup_assoc,ht]
  rcases hep with e|e
  · rw [sup_eq_left.mpr (swap_le.mpr (cyc_mul_le _ _ e)),split_cycle ne e]
    omega
  have hf : ¬ (cyc (r*t)) a b := fun h => e (cyc_mul_le _ _ h)
  rw [swap_merge hf]
  have := cnt_merge e
  have := cnt_merge hf
  omega

omit [DecidableEq D] in
private lemma liftMap (f : A ↪ D) (p u : Perm A) (t : Perm D)
    (ht : ∀ i, t (f i) = f (u i)) (ho : ∀ i, i ∉ Set.range f → t i = i)
    (hu : ∀ i, u i ≠ i) (hz : defect p u = 0) :
    let r := p.viaEmbedding f
    defect r t = 0 ∧ (∀ a b, (cyc p) a b ↔ (cyc r) (f a) (f b)) ∧
      ∀ a b, (cyc (p*u)) a b ↔ (cyc (r*t)) (f a) (f b) := by
  intro r
  have pr : ∀ a, r (f a) = f (p a) := fun _ => viaEmbedding_apply ..
  have fix : ∀ i, i ∉ Set.range f → r i = i := fun _ h => viaEmbedding_apply_of_notMem _ _ _ h
  have rc := restrict_count f f.injective p p r r pr pr (fun x h => ⟨fix x h,fix x h⟩)
  have jc := restrict_count f f.injective p u r t pr ht (fun x h => ⟨fix x h,ho x h⟩)
  have fc (a) : (r * t) (f a) = f ((p * u) a) := by simp [ht,pr]
  have fo (x) (h : x ∉ Set.range f) : (r * t) x = x := by simp [ho x h,fix x h]
  have cc := restrict_count f f.injective _ _ _ _ fc fc (fun x h => ⟨fo x h,fo x h⟩)
  rw [sup_idem,sup_idem] at rc cc
  refine ⟨?_,rc.1,cc.1⟩
  have mt : mov t = Nat.card A := by
    let g : A → {x // t x ≠ x} := fun a => ⟨f a,by rw [ht]; exact f.injective.ne (hu a)⟩
    refine (Nat.card_congr (Equiv.ofBijective g ⟨fun _ _ e => f.injective (congrArg Subtype.val e),?_⟩)).symm
    rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := show x ∈ Set.range f from Classical.byContradiction fun h => hx (ho x h)
    exact ⟨a,Subtype.ext ha⟩
  have mu : mov u = Nat.card A := Nat.card_congr (Equiv.subtypeUnivEquiv hu)
  unfold defect at *
  rw [mt,rc.2,jc.2,cc.2]
  omega

variable {G : SimpleGraph V}

private def Corners (m : PlanarMap G) (x y : V) :=
  ∃ d e : G.Dart, d.fst = x ∧ e.fst = y ∧
    (cyc (m.rot * dartSymmEquiv G)) d.symm e.symm

private theorem pivot (m : PlanarMap G) {x y : V}
    (hc : Corners m x y ∨ ¬ G.Reachable x y) :
    ∃ d e : Option G.Dart,
      (∀ i : G.Dart, i.fst = x → ∃ j, d = some j) ∧
      (∀ i : G.Dart, i.fst = y → ∃ j, e = some j) ∧
      (∀ i, d = some i → i.fst = x) ∧ (∀ i, e = some i → i.fst = y) ∧
      ((∃ a b, d = some a ∧ e = some b ∧
        (cyc (m.rot * dartSymmEquiv G)) a.symm b.symm) ∨ ¬ G.Reachable x y) := by
  rcases hc with ⟨a,b,ha,hb,he⟩|h
  · exact ⟨some a,some b,fun _ _ => ⟨_,rfl⟩,fun _ _ => ⟨_,rfl⟩,by simpa using ha,by simpa using hb,
      .inl ⟨_,_,rfl,rfl,he⟩⟩
  have aux (v : V) : ∃ d : Option G.Dart,
      (∀ i : G.Dart, i.fst = v → ∃ j, d = some j) ∧ (∀ i, d = some i → i.fst = v) := by
    by_cases hv : ∃ i : G.Dart, i.fst = v
    · obtain ⟨i,hi⟩ := hv
      exact ⟨some i,fun _ _ => ⟨_,rfl⟩,by simpa using hi⟩
    exact ⟨none,fun i hi => (hv ⟨i,hi⟩).elim,by simp⟩
  obtain ⟨a,ha,h₁⟩ := aux x
  obtain ⟨b,hb,h₂⟩ := aux y
  exact ⟨a,b,ha,hb,h₁,h₂,.inr h⟩

set_option maxHeartbeats 1200000 in
private theorem augment (m : PlanarMap G) {x y : V} (ne : x ≠ y) (non : ¬ G.Adj x y)
    (hc : Corners m x y ∨ ¬ G.Reachable x y) :
    ∃ H : SimpleGraph V, G < H ∧ IsPlanar H := by
  classical
  let H : SimpleGraph V := {
    Adj := fun i j => G.Adj i j ∨ i=x ∧ j=y ∨ i=y ∧ j=x
    symm := by
      constructor
      rintro i j (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact .inl h.symm
      · exact .inr (.inr ⟨rfl,rfl⟩)
      · exact .inr (.inl ⟨rfl,rfl⟩)
    loopless := ⟨by
      rintro i (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact h.ne rfl
      · exact ne rfl
      · exact ne rfl⟩ }
  let a : H.Dart := ⟨(x,y),.inr (.inl ⟨rfl,rfl⟩)⟩
  let b := a.symm
  refine ⟨H,⟨fun _ _ h => Or.inl h,fun (h : H ≤ G) => non (h a.adj)⟩,?_⟩
  let f : G.Dart ↪ H.Dart :=
    ⟨fun z => ⟨z.toProd,Or.inl z.adj⟩,fun u v e => Dart.ext _ _ (congrArg (fun z : H.Dart => z.toProd) e)⟩
  have na : a ∉ Set.range f := by
    rintro ⟨z,h⟩
    have he : G.Adj (f z).fst (f z).snd := z.adj
    rw [h] at he
    exact non he
  have nb : b ∉ Set.range f := by
    rintro ⟨z,h⟩
    have he : G.Adj (f z).fst (f z).snd := z.adj
    rw [h] at he
    exact non he.symm
  have casesD (z : H.Dart) : z = a ∨ z = b ∨ ∃ i, z = f i := by
    rcases z.adj with h|⟨h,k⟩|⟨h,k⟩
    · exact .inr (.inr ⟨⟨z.toProd,h⟩,rfl⟩)
    · exact .inl (Dart.ext _ _ (Prod.ext h k))
    · exact .inr (.inl (Dart.ext _ _ (Prod.ext h k)))
  let s := dartSymmEquiv H
  let t := s * swap a b
  have hs : Function.Involutive s := fun d => d.symm_symm
  have ab : a ≠ b := a.symm_ne.symm
  obtain ⟨ht,ta,tb,_⟩ := unpair hs ab (show s a = b from rfl)
  have ft (z) : t (f z) = f ((dartSymmEquiv G) z) := by
    rw [show t = s * swap a b from rfl,Perm.mul_apply,
      swap_apply_of_ne_of_ne (fun h => na ⟨z,h⟩) (fun h => nb ⟨z,h⟩)]
    rfl
  have ot (z) (h : z ∉ Set.range f) : t z = z := by
    rcases casesD z with rfl|rfl|⟨k,rfl⟩
    · exact ta
    · exact tb
    · exact (h ⟨k,rfl⟩).elim
  let r := m.rot.viaEmbedding f
  have hz := (euler_iff (rotation_rel m)).mpr m.euler_genus_zero
  obtain ⟨zero,rr,ff⟩ := liftMap f m.rot (dartSymmEquiv G) t ft ot (fun z => z.symm_ne) hz
  have ra : r a = a := viaEmbedding_apply_of_notMem _ _ _ na
  have rb : r b = b := viaEmbedding_apply_of_notMem _ _ _ nb
  obtain ⟨d,e,hd,he,dx,ey,de⟩ := pivot m hc
  let i := (d.map f).getD a
  let j := (e.map f).getD b
  have ix : i.fst = x := by
    cases h : d with
    | none => simp [i,h]; rfl
    | some z => simpa [i,h] using (show (f z).fst = x from dx z h)
  have jy : j.fst = y := by
    cases h : e with
    | none => simp [j,h]; rfl
    | some z => simpa [j,h] using (show (f z).fst = y from ey z h)
  let q := r * swap a i
  let p := q * swap b j
  have bi : b ≠ i := fun h => ne (ix.symm.trans (congrArg (fun z : H.Dart => z.fst) h.symm))
  have qb : q b = b := by simp [q,swap_apply_of_ne_of_ne ab.symm bi,rb]
  obtain ⟨zq,cq,fq⟩ := link ht ra ta i
  obtain ⟨zp,cp,fp⟩ := link ht qb tb j
  change cyc p = cyc q ⊔ _ at cp
  change cyc q = cyc r ⊔ _ at cq
  have hp (u v : H.Dart) : (cyc p) u v ↔ u.fst = v.fst := by
    have sub : cyc p ≤ Setoid.ker (fun z : H.Dart => z.fst) := by
      rw [cp,cq]
      refine sup_le (sup_le (cycle_le.mpr ?_) (swap_le.mpr ix.symm)) (swap_le.mpr jy.symm)
      intro z
      rw [Setoid.ker_def]
      rcases casesD z with rfl|rfl|⟨k,rfl⟩
      · rw [ra]
      · rw [rb]
      · rw [show r (f k) = f (m.rot k) from viaEmbedding_apply ..]
        exact (m.rot_fst k).symm
    have old : cyc r ≤ cyc p := by rw [cp,cq]; exact le_sup_left.trans le_sup_left
    have rel (k l : G.Dart) (h : k.fst = l.fst) : (cyc p) (f k) (f l) :=
      old ((rr k l).mp (m.rot_single_cycle _ _ h))
    have ax (k : G.Dart) (h : k.fst = x) : (cyc p) a (f k) := by
      obtain ⟨l,hl⟩ := hd k h
      have sub : cyc (swap a i) ≤ cyc p := by rw [cp,cq]; exact le_sup_right.trans le_sup_left
      apply (cyc p).trans' (swap_le.mp sub)
      simpa [i,hl] using rel l k ((dx l hl).trans h.symm)
    have by' (k : G.Dart) (h : k.fst = y) : (cyc p) b (f k) := by
      obtain ⟨l,hl⟩ := he k h
      have sub : cyc (swap b j) ≤ cyc p := by rw [cp]; exact le_sup_right
      apply (cyc p).trans' (swap_le.mp sub)
      simpa [j,hl] using rel l k ((ey l hl).trans h.symm)
    refine ⟨fun h => sub h,fun h => ?_⟩
    rcases casesD u with rfl|rfl|⟨k,rfl⟩ <;> rcases casesD v with rfl|rfl|⟨l,rfl⟩
    · exact (cyc p).refl' _
    · exact (ne h).elim
    · exact ax l h.symm
    · exact (ne h.symm).elim
    · exact (cyc p).refl' _
    · exact by' l h.symm
    · exact (cyc p).symm' (ax k h)
    · exact (cyc p).symm' (by' k h)
    · exact rel k l h
  apply planar_of_rot p hp
  apply join_pair hs ab rfl (zp.trans (zq.trans zero))
  rcases de with ⟨k,l,hk,hl,hkl⟩|h
  · left
    change cyc (p*t) = cyc (q*t) ⊔ _ at fp
    change cyc (q*t) = cyc (r*t) ⊔ _ at fq
    have sa : cyc (swap a (t i)) ≤ cyc (p*t) := by rw [fp,fq]; exact le_sup_right.trans le_sup_left
    have sb : cyc (swap b (t j)) ≤ cyc (p*t) := by rw [fp]; exact le_sup_right
    have so : cyc (r*t) ≤ cyc (p*t) := by rw [fp,fq]; exact le_sup_left.trans le_sup_left
    refine (cyc (p*t)).trans' (swap_le.mp sa) ((cyc (p*t)).trans' ?_
      ((cyc (p*t)).symm' (swap_le.mp sb)))
    rw [show i = f k by simp [i,hk],show j = f l by simp [j,hl],ft,ft]
    exact so ((ff _ _).mp hkl)
  · right
    have sub : cyc p ⊔ cyc t ≤ Setoid.comap (fun d : H.Dart => d.fst) G.reachableSetoid := by
      refine sup_le (fun u v h => ?_) (cycle_le.mpr fun u => ?_)
      · change G.Reachable u.fst v.fst
        rw [(hp u v).mp h]
      change G.Reachable u.fst (t u).fst
      by_cases hu : u ∈ Set.range f
      · obtain ⟨k,rfl⟩ := hu
        rw [ft]
        exact k.adj.reachable
      rw [ot u hu]
    exact fun e => h (sub e)

private structure Full (G : SimpleGraph V) : Prop where
  planar : IsPlanar G
  max : ∀ J, G < J → ¬ IsPlanar J

private theorem completePlanar (pg : IsPlanar G) : ∃ J, G ≤ J ∧ Full J := by
  classical
  let P := Finset.univ.filter (fun J : SimpleGraph V => G ≤ J ∧ IsPlanar J)
  obtain ⟨J,hJ,m⟩ := Finset.exists_max_image P (fun J => J.edgeFinset.card)
    ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,pg⟩⟩
  obtain ⟨h,p⟩ := (Finset.mem_filter.mp hJ).2
  refine ⟨J,h,p,fun K lt pk => ?_⟩
  exact (m K (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans lt.le,pk⟩)).not_gt
    (Finset.card_lt_card (edgeFinset_strict_mono lt))

private theorem Full.connected (g : Full G) : G.Preconnected := by
  intro x y
  by_contra h
  obtain ⟨J,l,p⟩ := augment g.planar.some (show x ≠ y by rintro rfl; exact h .rfl)
    (fun e => h e.reachable) (.inr h)
  exact g.max J l p

private theorem Full.next (g : Full G) (m : PlanarMap G) (d : G.Dart) :
    d.snd = (m.rot d).snd ∨ G.Adj d.snd (m.rot d).snd := by
  by_contra! hn
  obtain ⟨J,l,p⟩ := augment m hn.1 hn.2 (.inl (by
    let a := m.rot.symm d.symm
    have ha : m.rot a = d.symm := m.rot.apply_symm_apply _
    refine ⟨a,(m.rot d).symm, (m.rot_fst a).symm.trans (congrArg (fun z : G.Dart => z.fst) ha),
      rfl,?_⟩
    let φ := m.rot * dartSymmEquiv G
    have ea : φ a.symm = d.symm := by change m.rot a.symm.symm = _; rw [Dart.symm_symm,ha]
    have ed : φ d.symm = m.rot d := by change m.rot d.symm.symm = _; rw [Dart.symm_symm]
    rw [Dart.symm_symm]
    have h := (cyc φ).trans' (stepC φ a.symm) (stepC φ (φ a.symm))
    rw [ea,ed] at h
    exact h))
  exact g.max J l p

private theorem twoOrbit (m : PlanarMap G) (d : G.Dart)
    (h : m.rot (m.rot d) = d) (v : V) (hv : G.Adj d.fst v) :
    v = d.snd ∨ v = (m.rot d).snd := by
  let e : G.Dart := ⟨(d.fst,v),hv⟩
  obtain ⟨n,hn⟩ := (m.rot_single_cycle d e rfl).exists_nat_pow_eq
  have aux (k : ℕ) : (m.rot ^ k) d = d ∨ (m.rot ^ k) d = m.rot d := by
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply]
      rcases ih with l|l
      · exact .inr (congrArg _ l)
      · rw [l,h]; exact .inl rfl
  have hl := aux n
  rw [hn] at hl
  exact hl.imp (congrArg (fun z : G.Dart => z.snd)) (congrArg (fun z : G.Dart => z.snd))

private theorem Full.trap (g : Full G) (m : PlanarMap G) {x a b : V} (ha : G.Adj x a)
    (small : ∀ v, G.Adj x v → v = a ∨ v = b) (v : V) (hv : G.Adj a v) :
    v = x ∨ v = b := by
  let d : G.Dart := ⟨(a,x),ha.symm⟩
  let p := m.rot.symm d
  have ep : m.rot p = d := m.rot.apply_symm_apply _
  have sp : p.fst = a := (m.rot_fst p).symm.trans (congrArg (fun z : G.Dart => z.fst) ep)
  have sn : (m.rot d).fst = a := m.rot_fst d
  have tgt (e : G.Dart) (he : e.fst = a) (h : x = e.snd ∨ G.Adj x e.snd) :
      e = d ∨ e.snd = b := by
    rcases h with h|h
    · exact .inl (Dart.ext _ _ (Prod.ext he h.symm))
    exact .inr ((small _ h).resolve_left fun e' => e.adj.ne (he.trans e'.symm))
  have hp := tgt p sp (by
    have e := g.next m p
    rw [ep] at e
    exact e.imp Eq.symm Adj.symm)
  have hn := tgt (m.rot d) sn (g.next m d)
  have h : m.rot (m.rot d) = d := by
    rcases hp with l|l
    · rw [l] at ep; rw [ep,ep]
    rcases hn with k|k
    · rw [k,k]
    have e : m.rot d = p := Dart.ext _ _ (Prod.ext (sn.trans sp.symm) (k.trans l.symm))
    rw [e,ep]
  rcases twoOrbit m d h v hv with l|l
  · exact .inl l
  rcases hn with k|k
  · rw [k] at l; exact .inl l
  exact .inr (l.trans k)

private theorem Full.large (g : Full G) (hV : Fintype.card V = 9) (m : PlanarMap G)
    (d : G.Dart) : m.rot (m.rot d) ≠ d := by
  classical
  intro h
  let x := d.fst
  let a := d.snd
  let b := (m.rot d).snd
  have ha : G.Adj x a := d.adj
  have hb : G.Adj x b := by
    have e := (m.rot d).adj
    rw [m.rot_fst] at e
    exact e
  have sa := g.trap m ha (twoOrbit m d h)
  have sb := g.trap (b := a) m hb (fun v e => (twoOrbit m d h v e).symm)
  let S : Finset V := {x,a,b}
  have closed (u v : V) (hu : u ∈ S) (e : G.Adj u v) : v ∈ S := by
    simp only [S, Finset.mem_insert,Finset.mem_singleton] at *
    rcases hu with rfl|rfl|rfl
    · exact .inr (twoOrbit m d h v e)
    · exact (sa v e).imp_right Or.inr
    · exact (sb v e).imp_right Or.inl
  have walk {u v} (w : G.Walk u v) : u ∈ S → v ∈ S := by
    induction w with
    | nil => exact id
    | cons e _ ih => exact fun h => ih (closed _ _ h e)
  have sub : Finset.univ ⊆ S := fun v _ => walk (g.connected x v).some (by simp [S])
  have l := Finset.card_le_card sub
  have k : S.card ≤ 3 := by
    have := Finset.card_insert_le x ({a,b} : Finset V)
    have := Finset.card_insert_le a ({b} : Finset V)
    unfold S
    simp only [Finset.card_singleton] at *
    omega
  rw [Finset.card_univ,hV] at l
  omega

private theorem Full.rim (g : Full G) (hV : Fintype.card V = 9) (m : PlanarMap G)
    (d : G.Dart) : G.Adj d.snd (m.rot d).snd := by
  refine (g.next m d).resolve_left fun h => g.large hV m d ?_
  have e : m.rot d = d := Dart.ext _ _ (Prod.ext (m.rot_fst _) h.symm)
  rw [e,e]

private theorem Full.common (g : Full G) (hV : Fintype.card V = 9) {x y : V}
    (h : G.Adj x y) : ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj y a ∧ G.Adj y b := by
  obtain ⟨m⟩ := g.planar
  let d : G.Dart := ⟨(x,y),h⟩
  let p := m.rot.symm d
  have ep : m.rot p = d := m.rot.apply_symm_apply _
  have sp : p.fst = x := (m.rot_fst p).symm.trans (congrArg (fun z : G.Dart => z.fst) ep)
  have sn : (m.rot d).fst = x := m.rot_fst d
  refine ⟨p.snd,(m.rot d).snd,fun e => ?_,sp ▸ p.adj,sn ▸ (m.rot d).adj,?_,g.rim hV m d⟩
  · have l : m.rot d = p := Dart.ext _ _ (Prod.ext (sn.trans sp.symm) e.symm)
    exact g.large hV m d (by rw [l,ep])
  · have l := g.rim hV m p
    rw [ep] at l
    exact l.symm

open Finset Residual

private theorem Full.min (g : Full G) (hV : Fintype.card V = 9) (x : V) : 3 ≤ deg G x := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y,hy⟩ := g.connected.exists_adj_of_nontrivial x
  obtain ⟨a,b,ne,ha,hb,ya,yb⟩ := g.common hV hy
  rw [deg_card]
  have sub : ({y,a,b} : Finset V) ⊆ univ.filter (G.Adj x) := by simp [Finset.insert_subset_iff,hy,ha,hb]
  simpa [ya.ne,yb.ne,ne] using card_le_card sub

private theorem high (g : Full G) (k : Full H) (hV : Fintype.card V = 9)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v) :
    (∃ v, 5 ≤ deg G v) ∨ ∃ v, 5 ≤ deg H v := by
  classical
  by_contra! h
  let N (x : V) := univ.filter (G.Adj x)
  let P (x : V) := univ.filter (H.Adj x)
  have eq (x : V) : (N x).card = 4 ∧ ∀ y, H.Adj x y → ¬ G.Adj x y := by
    have e : N x ∪ P x = univ.erase x := by
      ext y
      simp only [N,P,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
      exact ⟨fun l => l.elim (fun e => e.ne.symm) (fun e => e.ne.symm),
        fun ne => or_iff_not_imp_left.mpr (cover _ _ ne.symm)⟩
    have ng : (N x).card < 5 := (deg_card G x) ▸ h.1 x
    have nh : (P x).card < 5 := (deg_card H x) ▸ h.2 x
    have hc := card_union_add_card_inter (N x) (P x)
    rw [e,card_erase_of_mem (mem_univ _),card_univ,hV] at hc
    refine ⟨by omega,fun y hy gy => ?_⟩
    have : 0 < (N x ∩ P x).card := card_pos.mpr ⟨y,by simp [N,P,hy,gy]⟩
    omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let x : V := Classical.arbitrary V
  have low (y : V) : 2 ≤ degIn G (N x) y := by
    rw [degIn_card,show (N x).filter (G.Adj y) = N x ∩ N y by ext; simp [N]]
    by_cases xy : x = y
    · rw [xy,inter_self,(eq y).1]; decide
    by_cases gy : G.Adj x y
    · obtain ⟨a,b,ne,ha,hb,ya,yb⟩ := g.common hV gy
      have sub : ({a,b} : Finset V) ⊆ N x ∩ N y := by simp [Finset.insert_subset_iff,N,ha,hb,ya,yb]
      simpa [ne] using card_le_card sub
    have hy := cover _ _ xy gy
    obtain ⟨a,b,_,ha,_,ya,_⟩ := k.common hV hy
    have sub : N x ∪ N y ⊆ univ \ ({x,y,a} : Finset V) := by
      intro z hz
      have hx : x ∉ N x ∪ N y := by simp [N,show ¬ G.Adj y x from fun e => gy e.symm]
      have hy' : y ∉ N x ∪ N y := by simp [N,gy]
      have ha' : a ∉ N x ∪ N y := by simp [N,(eq x).2 _ ha,(eq y).2 _ ya]
      simp only [mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl) <;> contradiction
    have hl := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hV] at hl
    simp [xy,ha.ne,ya.ne] at hl
    have := card_union_add_card_inter (N x) (N y)
    rw [(eq x).1,(eq y).1] at this
    omega
  have hl : ∑ _ : V, 2 ≤ ∑ y : V, degIn G (N x) y := sum_le_sum fun y _ => low y
  rw [cross_symm] at hl
  have de (y : V) : degIn G univ y = 4 := by rw [degIn_univ,deg_card]; exact (eq y).1
  simp only [de,sum_const,smul_eq_mul,card_univ,hV,(eq x).1] at hl
  omega

end

-- The wheel and crossing-minor argument from Planar.NoBiplanarK9,
-- with maximal planar layers in place of sphere triangulations.
open Function
section
private abbrev K33 := completeBipartiteGraph (Fin 3) (Fin 3)

private theorem nonplanar33 : ¬ IsPlanar K33 := by
  intro h
  have b := (biplanar_edge_bound (V := Fin 3 ⊕ Fin 3)).2.1 K33 (by simp) h
    (IsBipartite.completeBipartiteGraph _ _)
  have e : numEdges K33 = 9 := by
    rw [numEdges, Nat.card_coe_set_eq, Set.ncard_def, K33, encard_edgeSet_completeBipartiteGraph]
    simp [ENat.card_eq_coe_fintype_card]
  simp [e] at b

variable {V : Type*} {G : SimpleGraph V} {A B C D E F : Set V}

private def Touch (G : SimpleGraph V) (A B : Set V) :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

private theorem Touch.symm (h : Touch G A B) : Touch G B A := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  exact ⟨b, hb, a, ha, h.symm⟩

private theorem one (G : SimpleGraph V) (a : V) : (G.induce {a}).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  exact ⟨⟨a, rfl⟩, fun y => by rw [Subsingleton.elim y (⟨a, rfl⟩ : ({a} : Set V))]⟩

private theorem planarMinor [Fintype V] {U : Type} [Fintype U] (M : SimpleGraph U)
    (hp : IsPlanar G) (s : U → Set V)
    (hc : ∀ i, (G.induce (s i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (ht : ∀ i j, M.Adj i j → Touch G (s i) (s j)) : IsPlanar M := by
  apply isPlanar_induce_and_deleteEdges.2.2.2.1 M G _ hp
  refine ⟨s, ?_, hd, hc, fun i j => ht i j⟩
  intro i
  obtain ⟨v, hv⟩ := (hc i).nonempty
  exact ⟨v, hv⟩

private theorem noFive [Fintype V] (hp : IsPlanar G)
    (hd : [A, B, C, D, E].Pairwise Disjoint)
    (ha : (G.induce A).Connected) (hb : (G.induce B).Connected)
    (hc : (G.induce C).Connected) (hd' : (G.induce D).Connected)
    (he : (G.induce E).Connected)
    (ht : Touch G A B ∧ Touch G A C ∧ Touch G A D ∧ Touch G A E ∧
      Touch G B C ∧ Touch G B D ∧ Touch G B E ∧ Touch G C D ∧ Touch G C E ∧
      Touch G D E) : False := by
  apply (biplanar_edge_bound (V := Fin 5)).2.2.1
  simp at hd
  rcases hd with ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩
  obtain ⟨ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩ := ht
  apply planarMinor _ hp ![A, B, C, D, E]
  · intro i; fin_cases i <;> assumption
  · intro i j h; fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | assumption
      | apply Disjoint.symm; assumption
  · intro i j h; fin_cases i <;> fin_cases j <;> first
      | exact (h.ne rfl).elim
      | assumption
      | apply Touch.symm; assumption

private theorem noSix [Fintype V] (hp : IsPlanar G)
    (hd : [A, B, C, D, E, F].Pairwise Disjoint)
    (ha : (G.induce A).Connected) (hb : (G.induce B).Connected)
    (hc : (G.induce C).Connected) (hd' : (G.induce D).Connected)
    (he : (G.induce E).Connected) (hf : (G.induce F).Connected)
    (ht : Touch G A D ∧ Touch G A E ∧ Touch G A F ∧
      Touch G B D ∧ Touch G B E ∧ Touch G B F ∧
      Touch G C D ∧ Touch G C E ∧ Touch G C F) : False := by
  apply nonplanar33
  simp at hd
  rcases hd with ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩
  obtain ⟨ad, ae, af, bd, be, bf, cd, ce, cf⟩ := ht
  apply planarMinor _ hp (Sum.elim ![A, B, C] ![D, E, F])
  · rintro (i|i) <;> fin_cases i <;> assumption
  · rintro (i|i) (j|j) h <;> fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | assumption
      | apply Disjoint.symm; assumption
  · rintro (i|i) (j|j) h <;> simp [K33] at h
    · fin_cases i <;> fin_cases j <;> assumption
    · fin_cases i <;> fin_cases j <;> apply Touch.symm <;> assumption

/-- The neighbors of the hub in rotation order. -/
private structure Wheel (G : SimpleGraph V) (r : V) where
  n : ℕ
  w : ℕ → V
  inj : ∀ {i j}, i < n → j < n → w i = w j → i = j
  spoke : ∀ i, G.Adj r (w i)
  step : ∀ i, G.Adj (w i) (w (i+1))
  close : w n = w 0
  covers : ∀ v, G.Adj r v → ∃ i < n, w i = v

variable {r : V} (W : Wheel G r) {i j k l : ℕ}

private def arc (a b : ℕ) : Set V := W.w '' Set.Ico a b

private theorem inside (h : i ≤ j) (h' : j < k) : W.w j ∈ arc W i k :=
  ⟨j, ⟨h, h'⟩, rfl⟩

private theorem arcConn (h : i < j) : (G.induce (arc W i j)).Connected := by
  induction j, h using Nat.le_induction with
  | base =>
    have e : arc W i (i+1) = {W.w i} := by
      ext x
      simp [arc, Set.mem_Ico]
      grind
    rw [e]
    exact one _ _
  | succ j hij ih =>
    have e : arc W i (j+1) = arc W i j ∪ {W.w j} := by
      ext x
      simp only [arc, Set.mem_image, Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
        by_cases eq : t = j
        · exact Or.inr (by rw [eq])
        exact Or.inl ⟨t, ⟨ht, by omega⟩, rfl⟩
      · rintro (⟨t, ⟨ht, ht'⟩, rfl⟩|rfl)
        · exact ⟨t, ⟨ht, by omega⟩, rfl⟩
        · exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
    rw [e]
    apply connected_induce_union ih.preconnected (one _ _).preconnected
      (inside W (j := j-1) (by omega) (by omega)) (Set.mem_singleton _)
    simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using W.step (j-1)

private theorem arcTouch (h : i < j) (h' : j < k) :
    Touch G (arc W i j) (arc W j k) := by
  refine ⟨_, inside W (j := j-1) (by omega) (by omega), _, inside W le_rfl h', ?_⟩
  simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using W.step (j-1)

private def Short (G : SimpleGraph V) (X : Set V) (a b : V) :=
  G.Adj a b ∨ ∃ x ∈ X, G.Adj x a ∧ G.Adj x b

private theorem extendArc {X : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hc : (G.induce A).Connected) (h : Short G X a b) :
    ∃ A' : Set V, A ⊆ A' ∧ A' ⊆ A ∪ X ∧ (G.induce A').Connected ∧ Touch G A' B := by
  rcases h with ab | ⟨x, hx, xa, xb⟩
  · exact ⟨A, Set.Subset.rfl, Set.subset_union_left, hc, a, ha, b, hb, ab⟩
  exact ⟨A ∪ {x}, Set.subset_union_left, Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr hx),
    connected_induce_union hc.preconnected (one G x).preconnected ha rfl xa.symm,
    x, Or.inr rfl, b, hb, xb⟩

private theorem Touch.mono {A' B' : Set V} (h : Touch G A B) (a : A ⊆ A') (b : B ⊆ B') :
    Touch G A' B' := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, a hx, y, b hy, hxy⟩

private theorem arcDisj (h : j ≤ k) (h'' : l ≤ W.n) :
    Disjoint (arc W i j) (arc W k l) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, ⟨_, hs⟩, rfl⟩ ⟨t, ⟨ht, ht'⟩, eq⟩
  have := W.inj (by omega : t < W.n) (by omega : s < W.n) eq
  omega

variable {X Y : Set V}

private def Outside (X : Set V) := ∀ x ∈ X, x ≠ r ∧ ¬ G.Adj r x

private theorem arcOff (h : Outside (G := G) (r := r) X) : Disjoint (arc W i j) X := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, _, rfl⟩ ht
  exact (h _ ht).2 (W.spoke t)

private theorem arcHub : Disjoint (arc W i j) {r} := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, _, rfl⟩ h
  exact (W.spoke t).ne (Eq.symm h)

/-- Contract the four consecutive rim arcs and absorb each off-rim
intermediate vertex into the arc at the start of its diagonal. These
four branch sets and the hub are pairwise adjacent. -/
private theorem wheelCross [Fintype V] (hp : IsPlanar G) (hij : i < j) (hjk : j < k)
    (hkl : k < l) (hl : l < W.n) (hx : Outside (G := G) (r := r) X)
    (hy : Outside (G := G) (r := r) Y) (hd : Disjoint X Y)
    (p : Short G X (W.w i) (W.w k)) (q : Short G Y (W.w j) (W.w l)) : False := by
  obtain ⟨a, aa, ax, ca, ac⟩ := extendArc (inside W (Nat.zero_le i) hij) (inside W le_rfl hkl)
    (arcConn W (by omega : 0 < j)) p
  obtain ⟨b, bb, bx, cb, bd⟩ := extendArc (inside W le_rfl hjk) (inside W le_rfl hl)
    (arcConn W hjk) q
  have da : Touch G (arc W l W.n) a := by
    refine ⟨_, inside W (j := W.n-1) (by omega) (by omega), _,
      aa (inside W le_rfl (by omega : 0 < j)), ?_⟩
    simpa [Nat.sub_add_cancel (show 1 ≤ W.n by omega), W.close] using W.step (W.n-1)
  have xr : Disjoint X {r} := Set.disjoint_left.mpr fun x h e => (hx x h).1 e
  have yr : Disjoint Y {r} := Set.disjoint_left.mpr fun y h e => (hy y h).1 e
  have ds : [a, b, arc W k l, arc W l W.n, {r}].Pairwise Disjoint := by
    simp [-Set.disjoint_singleton_right]
    refine ⟨⟨Disjoint.mono ax bx ?_, Disjoint.mono_left ax ?_, Disjoint.mono_left ax ?_,
      Disjoint.mono_left ax ?_⟩, ⟨Disjoint.mono_left bx ?_, Disjoint.mono_left bx ?_,
      Disjoint.mono_left bx ?_⟩, ⟨?_, arcHub W⟩, arcHub W⟩
    all_goals
      try simp only [Set.disjoint_union_left, Set.disjoint_union_right]
      repeat' first | apply And.intro | exact hd | exact xr | exact yr | exact arcHub W
                    | exact arcOff W hy | exact (arcOff W hx).symm | exact (arcOff W hy).symm
                    | apply arcDisj <;> omega
  exact noFive hp ds ca cb (arcConn W hkl) (arcConn W hl) (one G r)
    ⟨(arcTouch W (by omega : 0 < j) hjk).mono aa bb, ac, da.symm,
     ⟨_, aa (inside W (Nat.zero_le i) hij), r, rfl, (W.spoke i).symm⟩,
     (arcTouch W hjk hkl).mono bb Set.Subset.rfl, bd,
     ⟨_, bb (inside W le_rfl hjk), r, rfl, (W.spoke j).symm⟩, arcTouch W hkl hl,
     ⟨_, inside W le_rfl hkl, r, rfl, (W.spoke k).symm⟩,
     ⟨_, inside W le_rfl hl, r, rfl, (W.spoke l).symm⟩⟩

private def Alt (n i k j l : ℕ) :=
  (i < j ∧ j < k ∧ k < l ∧ l < n) ∨ (j < i ∧ i < l ∧ l < k ∧ k < n)

private theorem Alt.flip {n : ℕ} (h : Alt n i k j l) : Alt n j l i k := Or.symm h

private def off (G : SimpleGraph V) (r : V) (X : Set V) := {x ∈ X | x ≠ r ∧ ¬ G.Adj r x}

/-- If the middle vertex lies on the rim, one of the two edges already
alternates with the other diagonal. -/
private theorem trim (alt : Alt W.n i k j l) (hj : W.w j ∉ X) (hl : W.w l ∉ X)
    (hr : r ∉ X) (p : Short G X (W.w i) (W.w k)) :
    ∃ a c, Alt W.n a c j l ∧ Short G (off G r X) (W.w a) (W.w c) ∧
      (W.w a = W.w i ∨ W.w a = W.w k ∨ W.w a ∈ X) ∧ (W.w c = W.w k ∨ W.w c = W.w i ∨ W.w c ∈ X) := by
  rcases p with p | ⟨x, hx, xi, xk⟩
  · exact ⟨i, k, alt, .inl p, .inl rfl, .inl rfl⟩
  by_cases h : G.Adj r x
  · obtain ⟨s, hs, rfl⟩ := W.covers x h
    have sj : s ≠ j := by rintro rfl; contradiction
    have sl : s ≠ l := by rintro rfl; contradiction
    have cases : Alt W.n i s j l ∨ Alt W.n s i j l ∨ Alt W.n s k j l ∨ Alt W.n k s j l := by
      unfold Alt at *
      grind only
    rcases cases with e|e|e|e
    · exact ⟨i, s, e, .inl xi.symm, .inl rfl, .inr (.inr hx)⟩
    · exact ⟨s, i, e, .inl xi, .inr (.inr hx), .inr (.inl rfl)⟩
    · exact ⟨s, k, e, .inl xk, .inr (.inr hx), .inl rfl⟩
    · exact ⟨k, s, e, .inl xk.symm, .inr (.inl rfl), .inr (.inr hx)⟩
  · exact ⟨i, k, alt, .inr ⟨x, ⟨hx, fun e => hr (e ▸ hx), h⟩, xi, xk⟩, .inl rfl, .inl rfl⟩

private theorem noCross [Fintype V] (hp : IsPlanar G) (alt : Alt W.n i k j l)
    (hx : r ∉ X ∧ W.w j ∉ X ∧ W.w l ∉ X)
    (hy : r ∉ Y ∧ W.w i ∉ Y ∧ W.w k ∉ Y) (hd : Disjoint X Y)
    (p : Short G X (W.w i) (W.w k)) (q : Short G Y (W.w j) (W.w l)) : False := by
  obtain ⟨a, c, alt', p', ha, hc⟩ := trim W alt hx.2.1 hx.2.2 hx.1 p
  have ha' : W.w a ∉ Y := by rcases ha with h|h|h <;> grind
  have hc' : W.w c ∉ Y := by rcases hc with h|h|h <;> grind
  obtain ⟨b, d, alt'', q', _, _⟩ := trim W alt'.flip ha' hc' hy.1 q
  have dis : Disjoint (off G r X) (off G r Y) :=
    Disjoint.mono (fun _ h => h.1) (fun _ h => h.1) hd
  have ho (Z : Set V) : Outside (G := G) (r := r) (off G r Z) := fun _ h => h.2
  rcases alt'' with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · exact wheelCross W hp h₁ h₂ h₃ h₄ (ho _) (ho _) dis.symm q' p'
  · exact wheelCross W hp h₁ h₂ h₃ h₄ (ho _) (ho _) dis p' q'

variable {a b c d e x y z : V}

private def Diag (G : SimpleGraph V) (x a c : V) :=
  G.Adj a c ∨ (G.Adj x a ∧ G.Adj x c)

private theorem conflict [Fintype V] (hp : IsPlanar G) (alt : Alt W.n i k j l)
    (hx : r ≠ x ∧ W.w j ≠ x ∧ W.w l ≠ x)
    (hy : r ≠ y ∧ W.w i ≠ y ∧ W.w k ≠ y) (hxy : x ≠ y) :
    ¬ (Diag G x (W.w i) (W.w k) ∧ Diag G y (W.w j) (W.w l)) := by
  rintro ⟨p, q⟩
  apply noCross W hp (X := {x}) (Y := {y}) alt hx hy (by simpa using hxy)
  · simpa [Short, Diag] using p
  · simpa [Short, Diag] using q

private theorem hits (h : G.Adj x a ∨ G.Adj x c) : Touch G {x} {a, c} := by
  simpa [Touch] using h

private theorem joins (h : G.Adj x y) : Touch G {x} {y} := ⟨x, rfl, y, rfl, h⟩

/-- In the second layer, contract ac and bd. If all three vertices hit
both pairs, they form a K₃,₃ with the pairs and r. If e hits both pairs
and x, use y, z, e opposite the pairs and {r, x}. Finally, if the two pairs
are adjacent and e sees y and z, contracting ry gives a K₅. -/
-- B is the complement of a minimal failure. A is the complement of its budget witness.
-- Equality of potentials forces every exempted vertex into A.
private theorem obstruction [Fintype V] (hp : IsPlanar G)
    (hn : [r, a, b, c, d, e, x, y, z].Nodup) (rx : G.Adj r x) (ry : G.Adj r y) (rz : G.Adj r z)
    (ac : G.Adj a c) (bd : G.Adj b d)
    (ya : G.Adj y a ∨ G.Adj y c) (yb : G.Adj y b ∨ G.Adj y d)
    (za : G.Adj z a ∨ G.Adj z c) (zb : G.Adj z b ∨ G.Adj z d) :
    (¬ ((G.Adj x a ∨ G.Adj x c) ∧ (G.Adj x b ∨ G.Adj x d))) ∧
    (G.Adj c e → G.Adj b e → ¬ G.Adj x e ∧ ¬ (G.Adj a d ∧ G.Adj y e ∧ G.Adj z e)) := by
  simp at hn
  have ca := induce_pair_connected_of_adj ac
  have cb := induce_pair_connected_of_adj bd
  constructor
  · rintro ⟨xa, xb⟩
    exact noSix hp (by simp; grind) (one G x) (one G y) (one G z) (one G r) ca cb
      ⟨joins rx.symm, hits xa, hits xb, joins ry.symm, hits ya, hits yb,
        joins rz.symm, hits za, hits zb⟩
  intro ce be
  constructor
  · intro xe
    exact noSix hp (by simp; grind) (one G y) (one G z) (one G e)
      (induce_pair_connected_of_adj rx) ca cb
      ⟨hits (.inl ry.symm), hits ya, hits yb, hits (.inl rz.symm), hits za, hits zb,
        hits (.inr xe.symm), hits (.inr ce.symm), hits (.inl be.symm)⟩
  · rintro ⟨ad, ye, ze⟩
    exact noFive hp (by simp; grind) (induce_pair_connected_of_adj ry) (one G z)
      (one G e) ca cb
      ⟨(hits (.inl rz.symm)).symm, (hits (.inr ye.symm)).symm,
        (hits ya).mono (by simp) Set.Subset.rfl, (hits yb).mono (by simp) Set.Subset.rfl,
        joins ze, hits za, hits zb, hits (.inr ce.symm), hits (.inl be.symm),
        ⟨a, by simp, d, by simp, ad⟩⟩

/-- Restrictions on two crossing diagonals ac and bd. The first two clauses
come from the wheel and the last from the three minors in the second layer. -/
private def Rule (G : SimpleGraph V) (a b c d e x y z : V) :=
  ¬ (Diag G x a c ∧ Diag G y b d) ∧ ¬ (Diag G x a c ∧ Diag G z b d) ∧
  (¬ Diag G y a c → ¬ Diag G y b d → ¬ Diag G z a c → ¬ Diag G z b d →
    (Diag G x a c ∨ Diag G x b d) ∧
    (¬ G.Adj c e → ¬ G.Adj b e → G.Adj x e ∧ (G.Adj a d ∨ G.Adj y e ∨ G.Adj z e)))

variable {H : SimpleGraph V}

private theorem getRule [Fintype V] (hp : IsPlanar H)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v)
    (hn : [r, a, b, c, d, e, x, y, z].Nodup) (rx : H.Adj r x) (ry : H.Adj r y) (rz : H.Adj r z)
    (xy : ¬ (Diag G x a c ∧ Diag G y b d)) (xz : ¬ (Diag G x a c ∧ Diag G z b d)) :
    Rule G a b c d e x y z := by
  refine ⟨xy, xz, ?_⟩
  have obs := obstruction hp hn rx ry rz
  simp at hn
  have hit (u v w : V) (hu : u ≠ v) (hw : u ≠ w) (h : ¬ Diag G u v w) :
      H.Adj u v ∨ H.Adj u w := by
    by_cases huv : G.Adj u v
    · exact .inr (cover _ _ hw fun h' => h (.inr ⟨huv, h'⟩))
    exact .inl (cover _ _ hu huv)
  intro ya yb za zb
  obtain ⟨h₁, h₂⟩ := obs (cover a c (by grind) (fun h => ya (.inl h)))
    (cover b d (by grind) (fun h => yb (.inl h)))
    (hit _ _ _ (by grind) (by grind) ya) (hit _ _ _ (by grind) (by grind) yb)
    (hit _ _ _ (by grind) (by grind) za) (hit _ _ _ (by grind) (by grind) zb)
  constructor
  · by_contra! h
    exact h₁ ⟨hit _ _ _ (by grind) (by grind) h.1, hit _ _ _ (by grind) (by grind) h.2⟩
  intro ce be
  obtain ⟨xe, rest⟩ := h₂ (cover _ _ (by grind) ce) (cover _ _ (by grind) be)
  constructor
  · by_contra h
    exact xe (cover _ _ (by grind) h)
  · by_contra! h
    exact rest ⟨cover _ _ (by grind) h.1, cover _ _ (by grind) h.2.1, cover _ _ (by grind) h.2.2⟩

private def Rules (G : SimpleGraph V) (a b c d e x y z : V) :=
  Rule G a b c d e x y z ∧ Rule G a b c d e y z x ∧ Rule G a b c d e z x y

/-- If two crossing diagonals both go through x, they force all five
spokes from x. The other two vertices must cover the fifth corner
unless the opposite diagonal is an edge. -/
private theorem forceFifth (prev : Rules G e a b c d x y z)
    (cur : Rules G a b c d e x y z) (next : Rules G b c d e a x y z)
    (p : Diag G x a c) (q : Diag G x b d) :
    (G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ G.Adj x d ∧ G.Adj x e) ∧
    ¬ Diag G y a c ∧ ¬ Diag G z a c ∧ (G.Adj a d ∨ G.Adj y e ∨ G.Adj z e) := by
  have ny : ¬ Diag G y a c := fun h => cur.2.1.2.1 ⟨h, q⟩
  have nz : ¬ Diag G z a c := fun h => cur.2.2.1 ⟨h, q⟩
  have my : ¬ Diag G y b d := fun h => cur.1.1 ⟨p, h⟩
  have mz : ¬ Diag G z b d := fun h => cur.1.2.1 ⟨p, h⟩
  obtain ⟨xe, rest⟩ := (cur.1.2.2 ny my nz mz).2
    (fun h => next.1.1 ⟨q, .inl h⟩) (fun h => prev.2.1.2.1 ⟨.inl h.symm, p⟩)
  obtain ⟨xa, xc⟩ := Or.resolve_left p (fun h => ny (.inl h))
  obtain ⟨xb, xd⟩ := Or.resolve_left q (fun h => my (.inl h))
  exact ⟨⟨xa, xb, xc, xd, xe⟩, ny, nz, rest⟩

/-- Once x sees all five corners, y and z must cover them without
either seeing both ends of any diagonal. The diagonals form an odd cycle. -/
private theorem noPair (h₁ : Rules G a b c d e x y z) (h₂ : Rules G b c d e a x y z)
    (h₃ : Rules G c d e a b x y z) (h₄ : Rules G d e a b c x y z)
    (h₅ : Rules G e a b c d x y z) (p : Diag G x a c) (q : Diag G x b d) : False := by
  obtain ⟨⟨xa, xb, xc, xd, xe⟩, u₁⟩ := forceFifth h₅ h₁ h₂ p q
  have s : Diag G x c e := .inr ⟨xc, xe⟩
  have t : Diag G x d a := .inr ⟨xd, xa⟩
  have u : Diag G x e b := .inr ⟨xe, xb⟩
  have u₂ := (forceFifth h₁ h₂ h₃ q s).2
  have u₃ := (forceFifth h₂ h₃ h₄ s t).2
  have u₄ := (forceFifth h₃ h₄ h₅ t u).2
  have u₅ := (forceFifth h₄ h₅ h₁ u p).2
  simp only [Diag, G.adj_comm a d, G.adj_comm b e, G.adj_comm c a,
    G.adj_comm d b, G.adj_comm e c] at u₁ u₂ u₃ u₄ u₅
  grind only

private def Active (G : SimpleGraph V) (x y z a c : V) :=
  Diag G x a c ∨ Diag G y a c ∨ Diag G z a c

private theorem Rules.shift (h : Rules G a b c d e x y z) : Rules G a b c d e y z x :=
  ⟨h.2.1, h.2.2, h.1⟩

private theorem alternate (h₁ : Rules G a b c d e x y z) (h₂ : Rules G b c d e a x y z)
    (h₃ : Rules G c d e a b x y z) (h₄ : Rules G d e a b c x y z)
    (h₅ : Rules G e a b c d x y z) :
    Active G x y z a c ↔ ¬ Active G x y z b d := by
  have nx := noPair h₁ h₂ h₃ h₄ h₅
  have ny := noPair h₁.shift h₂.shift h₃.shift h₄.shift h₅.shift
  have nz := noPair h₁.shift.shift h₂.shift.shift h₃.shift.shift h₄.shift.shift h₅.shift.shift
  simp only [Rules, Rule] at h₁
  unfold Active
  grind only

/-- Activity cannot alternate around the five diagonals either. -/
private theorem pentagon (h₁ : Rules G a b c d e x y z) (h₂ : Rules G b c d e a x y z)
    (h₃ : Rules G c d e a b x y z) (h₄ : Rules G d e a b c x y z)
    (h₅ : Rules G e a b c d x y z) : False := by
  have a₁ := alternate h₁ h₂ h₃ h₄ h₅
  have a₂ := alternate h₂ h₃ h₄ h₅ h₁
  have a₃ := alternate h₃ h₄ h₅ h₁ h₂
  have a₄ := alternate h₄ h₅ h₁ h₂ h₃
  have a₅ := alternate h₅ h₁ h₂ h₃ h₄
  grind only

private theorem Diag.symm (h : Diag G x a c) : Diag G x c a :=
  h.imp Adj.symm And.symm

private def Cyclic (n i j k l : ℕ) :=
  (i < j ∧ j < k ∧ k < l ∧ l < n) ∨ (j < k ∧ k < l ∧ l < i ∧ i < n) ∨
  (k < l ∧ l < i ∧ i < j ∧ j < n) ∨ (l < i ∧ i < j ∧ j < k ∧ k < n)

private theorem cyclicConflict [Fintype V] (hp : IsPlanar G) (cy : Cyclic W.n i j k l)
    (hx : r ≠ x ∧ W.w j ≠ x ∧ W.w l ≠ x)
    (hy : r ≠ y ∧ W.w i ≠ y ∧ W.w k ≠ y) (hxy : x ≠ y) :
    ¬ (Diag G x (W.w i) (W.w k) ∧ Diag G y (W.w j) (W.w l)) := by
  rintro ⟨p, q⟩
  rcases cy with h|h|h|h
  · exact conflict W hp (.inl h) hx hy hxy ⟨p, q⟩
  · exact conflict W hp (.inr h) hx ⟨hy.1, hy.2.symm⟩ hxy ⟨p.symm, q⟩
  · exact conflict W hp (.inl h) ⟨hx.1, hx.2.symm⟩ ⟨hy.1, hy.2.symm⟩ hxy ⟨p.symm, q.symm⟩
  · exact conflict W hp (.inr h) ⟨hx.1, hx.2.symm⟩ hy hxy ⟨p, q.symm⟩

private theorem wheelRule [Fintype V] (pg : IsPlanar G) (ph : IsPlanar H)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v)
    (cy : Cyclic W.n i j k l)
    (hn : [r, W.w i, W.w j, W.w k, W.w l, e, x, y, z].Nodup)
    (rx : H.Adj r x) (ry : H.Adj r y) (rz : H.Adj r z) :
    Rule G (W.w i) (W.w j) (W.w k) (W.w l) e x y z := by
  apply getRule ph cover hn rx ry rz
  all_goals simp at hn; apply cyclicConflict W pg cy <;> grind

private theorem wheelRules [Fintype V] (pg : IsPlanar G) (ph : IsPlanar H)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v)
    (cy : Cyclic W.n i j k l)
    (hn : [r, W.w i, W.w j, W.w k, W.w l, e, x, y, z].Nodup)
    (rx : H.Adj r x) (ry : H.Adj r y) (rz : H.Adj r z) :
    Rules G (W.w i) (W.w j) (W.w k) (W.w l) e x y z := by
  refine ⟨wheelRule W pg ph cover cy hn rx ry rz, wheelRule W pg ph cover cy ?_ ry rz rx,
    wheelRule W pg ph cover cy ?_ rz rx ry⟩ <;> simp at * <;> grind

private theorem fiveRim [Fintype V] (pg : IsPlanar G) (ph : IsPlanar H)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v)
    {m : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hlm : l < m) (hm : m < W.n)
    (hn : [r, W.w i, W.w j, W.w k, W.w l, W.w m, x, y, z].Nodup)
    (rx : H.Adj r x) (ry : H.Adj r y) (rz : H.Adj r z) : False := by
  apply pentagon (wheelRules W pg ph cover (.inl ⟨hij, hjk, hkl, hlm.trans hm⟩) hn rx ry rz)
  · apply wheelRules W pg ph cover (.inl ⟨hjk, hkl, hlm, hm⟩) _ rx ry rz
    simp at hn ⊢; grind
  · apply wheelRules W pg ph cover (.inr (.inr (.inr ⟨hij.trans hjk, hkl, hlm, hm⟩))) _ rx ry rz
    simp at hn ⊢; grind
  · apply wheelRules W pg ph cover (.inr (.inr (.inl ⟨hij, hjk.trans hkl, hlm, hm⟩))) _ rx ry rz
    simp at hn ⊢; grind
  · apply wheelRules W pg ph cover (.inr (.inl ⟨hij, hjk, hkl.trans hlm, hm⟩)) _ rx ry rz
    simp at hn ⊢; grind

/-- Consecutive neighbors in the rotation at r form the rim of a wheel. -/
private theorem hasWheel [Fintype V] (m : PlanarMap G) (hc : ∀ d : G.Dart, G.Adj d.snd (m.rot d).snd)
    (r : V) (h : 5 ≤ deg G r) :
    Nonempty (Wheel G r) := by
  classical
  rw [deg, Nat.card_eq_fintype_card] at h
  obtain ⟨⟨v, hv⟩⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (G.neighborSet r)
    by omega)
  let d : G.Dart := ⟨(r, v), hv⟩
  let ρ := m.rot
  let f (i : ℕ) := ρ^[i] d
  let n := minimalPeriod ρ d
  have hpos : 0 < n := minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts d)
  have next (i : ℕ) : f (i+1) = ρ (f i) := iterate_succ_apply' _ _ _
  have src (i : ℕ) : (f i).fst = r := by
    induction i with
    | zero => rfl
    | succ i ih => rw [next, show (ρ (f i)).fst = _ from m.rot_fst _, ih]
  refine ⟨⟨n, fun i => (f i).snd, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hi hj eq
    apply iterate_injOn_Iio_minimalPeriod (f := ρ) (x := d) hi hj
    exact Dart.ext _ _ (Prod.ext ((src i).trans (src j).symm) eq)
  · intro i
    exact src i ▸ (f i).adj
  · intro i
    rw [next]
    exact hc _
  · exact congrArg (fun t : G.Dart => t.snd) (iterate_minimalPeriod (f := ρ) (x := d))
  · intro u hu
    let e : G.Dart := ⟨(r, u), hu⟩
    obtain ⟨t, ht⟩ := (m.rot_single_cycle d e rfl).exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at ht
    refine ⟨t % n, Nat.mod_lt _ hpos, ?_⟩
    exact congrArg (fun t : G.Dart => t.snd) ((iterate_mod_minimalPeriod_eq (f := ρ) (x := d) (n := t)).trans ht)

/-- Choose three neighbors in the second graph, including every vertex
other than r missed by the first graph. The other five lie on the wheel. -/
private theorem chooseThree [Fintype V] (hV : Fintype.card V = 9)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v)
    (hg : 5 ≤ deg G r) (hh : 3 ≤ deg H r) :
    ∃ U : Finset V, U.card = 3 ∧ (∀ u ∈ U, H.Adj r u) ∧
      ∀ v, v ≠ r → v ∉ U → G.Adj r v := by
  classical
  let s := Finset.univ.erase r
  have sc : s.card = 8 := by simp [s, hV]
  have sub : G.neighborFinset r ⊆ s := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨(G.mem_neighborFinset _ _ |>.mp hv).ne.symm, Finset.mem_univ _⟩
  have st : s \ G.neighborFinset r ⊆ H.neighborFinset r := by
    intro v hv
    simp [s] at hv
    exact (H.mem_neighborFinset _ _).mpr (cover r v (Ne.symm hv.1) hv.2)
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hg hh
  have size : (s \ G.neighborFinset r).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset sub, sc, card_neighborFinset_eq_degree]
    omega
  obtain ⟨U, lo, hi, card⟩ := Finset.exists_subsuperset_card_eq st size
    (by rwa [card_neighborFinset_eq_degree])
  refine ⟨U, card, fun _ h => (H.mem_neighborFinset _ _).mp (hi h), ?_⟩
  intro v hv hu
  by_contra h
  exact hu (lo (by simp [s, hv, h]))

private theorem chooseFive [Fintype V] (hV : Fintype.card V = 9)
    (U : Finset V) (hc : U.card = 3) (hr : r ∉ U)
    (hall : ∀ v, v ≠ r → v ∉ U → G.Adj r v) :
    ∃ f : Fin 5 ↪o ℕ, ∀ i, f i < W.n ∧ W.w (f i) ∉ U := by
  classical
  let s := (Finset.range W.n).filter fun i => W.w i ∉ U
  have img : s.image W.w = (Finset.univ.erase r) \ U := by
    ext v
    simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      exact ⟨(W.spoke i).ne.symm, hi⟩
    · rintro ⟨ne, hu⟩
      obtain ⟨i, hi, rfl⟩ := W.covers v (hall v ne hu)
      exact ⟨i, ⟨hi, hu⟩, rfl⟩
  have inj : Set.InjOn W.w s := by
    intro i hi j hj
    exact W.inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have sub : U ⊆ Finset.univ.erase r := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, Finset.mem_univ _⟩
  have size : s.card = 5 := by
    rw [← Finset.card_image_of_injOn inj, img, Finset.card_sdiff_of_subset sub, hc]
    simp [hV]
  refine ⟨s.orderEmbOfFin size, fun i => ?_⟩
  simpa only [s, Finset.mem_filter, Finset.mem_range] using s.orderEmbOfFin_mem size i

private theorem twoFull [Fintype V] (hV : Fintype.card V = 9)
    (g : Full G) (k : Full H) (r : V) (hr : 5 ≤ deg G r)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v) : False := by
  classical
  obtain ⟨m⟩ := g.planar
  obtain ⟨W⟩ := hasWheel m (g.rim hV m) r hr
  obtain ⟨U, hc, hu, hall⟩ := chooseThree hV cover hr (k.min hV r)
  have ru : r ∉ U := fun h => (hu _ h).ne rfl
  obtain ⟨f, hf⟩ := chooseFive W hV U hc ru hall
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := Finset.card_eq_three.mp hc
  have rx := hu x (by simp)
  have ry := hu y (by simp)
  have rz := hu z (by simp)
  refine fiveRim W g.planar k.planar cover
    (f.strictMono (by decide : (0 : Fin 5) < 1)) (f.strictMono (by decide : (1 : Fin 5) < 2))
    (f.strictMono (by decide : (2 : Fin 5) < 3)) (f.strictMono (by decide : (3 : Fin 5) < 4))
    (hf 4).1 ?_ rx ry rz
  have h₁ (i j : Fin 5) : W.w (f i) = W.w (f j) ↔ i = j :=
    ⟨fun e => f.injective (W.inj (hf i).1 (hf j).1 e), by rintro rfl; rfl⟩
  have h₂ (i : Fin 5) := (W.spoke (f i)).ne
  have h₃ (i : Fin 5) : W.w (f i) ≠ x ∧ W.w (f i) ≠ y ∧ W.w (f i) ≠ z := by
    simpa using (hf i).2
  simp [h₁, h₂, rx.ne, ry.ne, rz.ne, xy, xz, yz, fun i => (h₃ i).1,
    fun i => (h₃ i).2.1, fun i => (h₃ i).2.2]

private theorem noCover (G H : SimpleGraph (Fin 9)) (pg : IsPlanar G) (ph : IsPlanar H)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v) : False := by
  obtain ⟨I,hi,gi⟩ := completePlanar pg
  obtain ⟨J,hj,gj⟩ := completePlanar ph
  have cov : ∀ u v, u ≠ v → ¬ I.Adj u v → J.Adj u v :=
    fun u v ne hn => hj (cover u v ne fun h => hn (hi h))
  rcases high gi gj (by simp) cov with ⟨r,hr⟩|⟨r,hr⟩
  · exact twoFull (by simp) gi gj r hr cov
  exact twoFull (by simp) gj gi r hr (fun u v ne hn => Classical.byContradiction fun h => hn (cov u v ne h))

private theorem restrictPlanar [Fintype V] (pg : IsPlanar G) (f : Fin 9 ↪ V) :
    IsPlanar (G.comap f) := by
  apply planarMinor _ pg (fun i => {f i}) (fun i => one _ _)
  · intro i j h; simpa using h
  · intro i j h; exact joins h

private theorem eightBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hb : IsBiplanar G) (S : Finset V) (hc : G.IsClique (S : Set V)) : S.card ≤ 8 := by
  obtain ⟨A, B, pa, pb, _, eq⟩ := hb
  by_contra! h
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Fin 9) (β := ↥S)
    (by simp; omega)
  let f : Fin 9 ↪ V := e.trans (Embedding.subtype _)
  apply noCover _ _ (restrictPlanar pa f) (restrictPlanar pb f)
  intro u v ne hn
  have adj : G.Adj (f u) (f v) := hc (e u).property (e v).property (f.injective.ne ne)
  rw [← eq, sup_adj] at adj
  exact adj.resolve_left hn

end
end Rim

namespace Residual
open Finset
variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (R : ProperChargedRestriction M)

private theorem cliqueBound (K : Finset R.FVert) (h : R.F.IsClique (K : Set R.FVert)) :
    K.card ≤ 8 := by
  let e : R.F ↪g D := (Embedding.induce (R.fVerts : Set M.Vert)).trans
    (Embedding.induce (M.verts : Set V))
  rw [← card_map (f := e.toEmbedding)]
  apply Rim.eightBound D M.isBiplanar_D
  intro x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact e.map_rel_iff.mpr (h ha hb (fun h => hne (congrArg _ h)))

private theorem gap {u : R.FVert} {K : Finset R.FVert} (hk : 8 ≤ K.card)
    (ha : ∀ i ∈ K, R.F.Adj u i) : ∃ r ∈ K, ∃ s ∈ K, r ≠ s ∧ ¬ R.F.Adj r s := by
  by_contra! h
  have hn : u ∉ K := fun hu => (ha _ hu).ne rfl
  have hb := cliqueBound R (insert u K) (by
    intro i hi j hj ne
    rcases mem_insert.mp hi with hi₁|hi₁ <;> rcases mem_insert.mp hj with hj₁|hj₁
    · exact (ne (hi₁.trans hj₁.symm)).elim
    · subst i; exact ha _ hj₁
    · subst j; exact (ha _ hi₁).symm
    · exact h _ hi₁ _ hj₁ ne)
  rw [card_insert_of_notMem hn] at hb
  omega

-- Choose a smallest superset of U of order at least four below the potential ceiling.
private structure Tight (U S : Finset R.FVert) (n : ℤ) : Prop where
  sub : U ⊆ S
  large : 4 ≤ S.card
  top : R.piPot S ≤ n
  strict : ∀ A : Finset R.FVert, U ⊆ A → 4 ≤ A.card → A.card < S.card → n < R.piPot A

private theorem minimal {U : Finset R.FVert} {n : ℤ}
    (h : 4 ≤ R.fVerts.card) (hh : R.H ≤ n) : ∃ S, Tight R U S n := by
  let P (A : Finset R.FVert) := U ⊆ A ∧ 4 ≤ A.card ∧ R.piPot A ≤ n
  have hp : P univ := ⟨subset_univ _,by rwa [size],by rwa [total]⟩
  obtain ⟨S,hs,hm⟩ := (univ.filter P).exists_min_image Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  obtain ⟨a,b,c⟩ := (mem_filter.mp hs).2
  exact ⟨S,a,b,c,fun A ha hk hl => lt_of_not_ge fun hn =>
    hl.not_ge (hm A (mem_filter.mpr ⟨mem_univ _,ha,hk,hn⟩))⟩

private theorem off {U S : Finset R.FVert} {n : ℤ} (h : Tight R U S n) (hs : 8 ≤ S.card)
    {i : R.FVert} (hi : i ∈ S) (hx : i ∉ U) : q R S i ≤ 5 := by
  have hh := h.strict (S.erase i) (by
    intro j hj
    exact mem_erase.mpr ⟨fun e => hx (e ▸ hj), h.sub hj⟩)
    (by rw [card_erase_of_mem hi]; omega) (card_erase_lt_of_mem hi)
  rw [erase R S i hi] at hh
  have := h.top
  omega

private theorem dense {S : Finset R.FVert}
    (h : S.card = 3 ∨ S.card = 8) (hp : R.piPot S ≤ 13) :
    (R.piPot S ≤ 12 → ∀ i ∈ S, R.IsCUnit i) ∧
    (R.piPot S ≤ 12 ∨ (∃ i ∈ S, ¬ R.IsCUnit i) → R.F.IsClique (S : Set R.FVert)) ∧
    (∀ i ∈ S, ¬ R.IsCUnit i → R.IsCDouble i ∧ ∀ j ∈ S.erase i, R.IsCUnit j) := by
  let d (i : R.FVert) := R.cDemand i - 1
  have hd (i : R.FVert) (_ : i ∈ S) : 0 ≤ d i :=
    sub_nonneg.mpr (R.pos_demands i)
  have ht : S.card.choose 2 + 12 = 5 * S.card := by rcases h with h|h <;> rw [h] <;> decide
  let G := R.F.induce (S : Set R.FVert)
  have he : inducedEdges R.F S ≤ S.card.choose 2 := by
    have hh := G.card_edgeFinset_le_card_choose_two
    rw [show Fintype.card (↑S : Set R.FVert) = S.card from Fintype.card_coe _,
      edgeFinset_card, ← Nat.card_eq_fintype_card] at hh
    exact hh
  have hd' : (∑ i ∈ S, d i) = R.piPot S + inducedEdges R.F S - 5 * S.card := by
    simp [ProperChargedRestriction.piPot,d,sum_sub_distrib]
    ring
  have hn := sum_nonneg hd
  have hle (i) (hi : i ∈ S) := single_le_sum hd hi
  unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.IsCDouble
  unfold d at *
  refine ⟨fun h i hi => ?_,fun hh => ?_,fun i hi hu => ?_⟩
  · have := hd i hi
    have := hle i hi
    omega
  · have eq : inducedEdges R.F S = S.card.choose 2 := by
      rcases hh with hh|⟨i,hi,hc⟩
      · omega
      have := hd i hi
      have := hle i hi
      omega
    have hg : G = ⊤ := by
      by_contra ne
      have hl := card_lt_card (edgeFinset_strict_mono (lt_top_iff_ne_top.mpr ne))
      rw [card_edgeFinset_top_eq_card_choose_two,
        show Fintype.card (↑S : Set R.FVert) = S.card from Fintype.card_coe _,
        edgeFinset_card, ← Nat.card_eq_fintype_card] at hl
      exact hl.ne eq
    intro i hi j hj ne
    change G.Adj ⟨i,hi⟩ ⟨j,hj⟩
    rw [hg]
    exact fun e => ne (congrArg Subtype.val e)
  · have := hd i hi
    have := hle i hi
    refine ⟨by omega,fun j hj => ?_⟩
    have := hd j (mem_erase.mp hj).2
    have := single_le_sum (s := S.erase i) (f := fun v => R.cDemand v - 1)
      (fun v hv => hd v (mem_erase.mp hv).2) hj
    have := sum_erase_add _ (fun v => R.cDemand v - 1) hi
    omega

private noncomputable def side (S U : Finset R.FVert) (i : R.FVert) :=
  (S \ U).filter (R.F.Adj i)

private theorem sideSize {U S : Finset R.FVert} (h : U ⊆ S) {i : R.FVert}
    (hi : R.IsCUnit i) :
    (side R S U i).card + degIn R.F U i + q R S i = 11 := by
  have := degIn_sdiff R.F h i
  rw [degIn_card R.F (S \ U)] at this
  have he := qeq R S i
  rw [show R.cDemand i = 1 from hi] at he
  unfold side
  omega

private theorem compareQ {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : R.piPot S ≤ 13)
    {u v r : R.FVert} (hu : u ∈ S) (hv : v ∈ S) (hr : r ∈ S)
    (cu : R.IsCUnit u) (cv : R.IsCUnit v) (uv : R.F.Adj u v)
    (ur : R.F.Adj u r) (ne : v ≠ r) : q R S u ≤ q R S r := by
  by_contra! bad
  have hf := delete R (E := {u}) (start R hs hp)
    (fun _ hi => (bound R hs hp hi).trans (by decide)) hr
    (by simp) (by simp) (by simpa using And.intro ur.symm bad)
  have hq (i : R.FVert) : q R (S.erase r) i =
      q R S i + if R.F.Adj r i then 1 else 0 := by
    rw [← sdiff_singleton_eq_erase, qdiff R (singleton_subset_iff.mpr hr),degIn_card,
      filter_singleton,adj_comm (u := i) (v := r)]
    split <;> simp
  obtain ⟨A,ha,B,hb,_,cl,le,_,hroot⟩ :=
    obstruction R (Subset.refl _) hf (fun i hi => by
      have := bound R hs hp (mem_erase.mp hi).2
      rw [hq]
      unfold chargeAfter
      split_ifs <;> first | omega | tauto)
  have ub := hroot u (mem_erase.mpr ⟨ur.ne,hu⟩) (by simp [hq,chargeAfter,ur.symm]) cu
  have vb := spread R cl ub (mem_erase.mpr ⟨ne,hv⟩) cv uv
  have hk := card_le_card (insert_subset (hb ub) (singleton_subset_iff.mpr (hb vb)))
  rw [card_pair uv.ne] at hk
  have := (lower R A).2.1 hk
  rw [erase R S _ hr] at le
  omega

private theorem heavy {S K : Finset R.FVert} (sub : K ⊆ S)
    (cl : R.F.IsClique (K : Set R.FVert)) {a : ℕ} (ha : ∀ i ∈ K, a ≤ q R S i) :
    R.piPot (S \ K) + K.card.choose 2 + (K.card : ℤ) * a ≤ R.piPot S + 6 * K.card := by
  have hs := sum_le_sum (s := K) (f := fun _ => a) ha
  rw [sum_const,smul_eq_mul] at hs
  have := delta R sub
  rw [clique_edges _ _ cl,← Nat.cast_sum] at this
  have hm : (K.card : ℤ) * a ≤ ↑(∑ i ∈ K, q R S i) := by exact_mod_cast hs
  omega

-- A heavily charged unit endpoint forces a dense exterior neighborhood.
private theorem light {S : Finset R.FVert} (hs : 9 ≤ S.card) (hp : R.piPot S = 12)
    {u v : R.FVert} (hu : u ∈ S) (hv : v ∈ S) (cu : R.IsCUnit u)
    (cv : R.IsCUnit v) (ha : R.F.Adj u v) : q R S u ≤ 1 := by
  by_contra! neg
  let K := insert u (side R S {u,v} u)
  have sub : K ⊆ S := insert_subset hu (fun i hi => (mem_sdiff.mp (mem_filter.mp hi).1).1)
  have six (i) (hi : i ∈ S) : q R S i ≤ 6 := by
    have := (lower R (S.erase i)).2.2.1 (by rw [card_erase_of_mem hi]; omega)
    rw [erase R S i hi] at this
    omega
  have le (i) (hi : i ∈ K) : q R S u ≤ q R S i := by
    rcases mem_insert.mp hi with e|h
    · rw [e]
    exact compareQ R (by omega) (by omega : R.piPot S ≤ 13) hu hv (sub hi) cu cv ha
      (mem_filter.mp h).2 (fun eq => (mem_sdiff.mp (mem_filter.mp h).1).2
        (mem_insert_of_mem (mem_singleton.mpr eq.symm)))
  have cl : R.F.IsClique (K : Set R.FVert) := by
    intro r hr s ht ne
    have hqr := le _ hr
    have hqs := le _ ht
    have h₁ := sub hr
    have h₂ := sub ht
    rcases mem_insert.mp hr with er|er <;> rcases mem_insert.mp ht with es|es
    · exact (ne (er.trans es.symm)).elim
    · subst r; exact (mem_filter.mp es).2
    · subst s; exact (mem_filter.mp er).2.symm
    by_contra hn
    have := six r h₁
    have := six s h₂
    obtain ⟨A,a,B,b,ub,hc,hd⟩ := pairBound R (by omega) (by omega : R.piPot S ≤ 13)
      hu h₁ h₂ cu (mem_filter.mp er).2 (mem_filter.mp es).2 ne hn (by omega)
    have vr : v ≠ r := by
      rintro rfl
      exact (mem_sdiff.mp (mem_filter.mp er).1).2 (by simp)
    have vs : v ≠ s := by
      rintro rfl
      exact (mem_sdiff.mp (mem_filter.mp es).1).2 (by simp)
    have vb := spread R hc ub (show v ∈ S \ {r,s} by simp [hv,vr,vs]) cv ha
    have ht := card_le_card (insert_subset (b ub) (singleton_subset_iff.mpr (b vb)))
    rw [card_pair ha.ne] at ht
    have := (lower R A).2.1 ht
    omega
  have hk : K.card + q R S u = 11 := by
    have ht := sideSize R (insert_subset hu (singleton_subset_iff.mpr hv)) cu
    simp [twoDeg R.F ha.ne,ha.symm] at ht
    unfold K
    rw [card_insert_of_notMem (fun h => (mem_filter.mp h).2.ne rfl)]
    omega
  have := six u hu
  have hb := cliqueBound R K cl
  have h5 : 5 ≤ K.card := by omega
  have hi := heavy R sub cl le
  by_cases h : 2 ≤ (S \ K).card
  · have := (lower R (S \ K)).2.1 h
    interval_cases K.card <;> norm_num [Nat.choose] at hi <;> omega
  rw [card_sdiff_of_subset sub] at h
  have ek : K.card = 8 := by omega
  have es : S.card = 9 := by omega
  have vn : v ∉ K := by simp [K,side,ha.ne.symm]
  have eq : S \ K = {v} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv,vn⟩))
      (by rw [card_sdiff_of_subset sub,es,ek,card_singleton])
  have subset : S.erase v ⊆ K := by
    intro i he
    by_contra hn
    exact (mem_erase.mp he).1 (mem_singleton.mp (eq ▸ mem_sdiff.mpr ⟨(mem_erase.mp he).2,hn⟩))
  have lt : 4 ≤ q R S v := by
    by_contra! small
    have he : S.filter (R.F.Adj v) = S.erase v := by
      apply eq_of_subset_of_card_le
      · intro i hi
        exact mem_erase.mpr ⟨(mem_filter.mp hi).2.ne.symm,(mem_filter.mp hi).1⟩
      rw [card_erase_of_mem hv,← degIn_card]
      have t := qeq R S v
      rw [show R.cDemand v = 1 from cv] at t
      omega
    have hl := cliqueBound R S (by
      intro i h₁ j h₂ ne
      by_cases e : i = v
      · subst i; exact (mem_filter.mp (he.symm ▸ mem_erase.mpr ⟨ne.symm,h₂⟩)).2
      by_cases e' : j = v
      · subst j; exact (mem_filter.mp (he.symm ▸ mem_erase.mpr ⟨ne,h₁⟩)).2.symm
      exact cl (subset (mem_erase.mpr ⟨e,h₁⟩)) (subset (mem_erase.mpr ⟨e',h₂⟩)) ne)
    omega
  let W := side R S {v,u} v
  have hw : W ⊆ K := by
    intro i hi
    have hm := mem_filter.mp hi
    exact subset (mem_erase.mpr ⟨hm.2.ne.symm,(mem_sdiff.mp hm.1).1⟩)
  have hw' : 4 ≤ W.card := by
    have ht := sideSize R (insert_subset hv (singleton_subset_iff.mpr hu)) cv
    simp [twoDeg R.F ha.ne.symm,ha] at ht
    have := six v hv
    unfold W
    omega
  have lb := sum_le_sum (s := K) (f := fun i => 3 + if i ∈ W then 1 else 0)
    (g := q R S) (by
      intro i hi
      split
      · next hmem =>
        have m := mem_filter.mp hmem
        have ne : u ≠ i := fun e => (mem_sdiff.mp m.1).2 (by simp [e])
        exact lt.trans (compareQ R (by omega) (by omega : R.piPot S ≤ 13)
          hv hu (sub hi) cv cu ha.symm m.2 ne)
      · have := le _ hi; omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,show K.filter (· ∈ W) = W by
    ext; simp only [mem_filter]; exact and_iff_right_of_imp fun h => hw h] at lb
  have hd := delta R sub
  rw [clique_edges _ _ cl,ek,← Nat.cast_sum,show Nat.choose 8 2 = 28 by decide] at hd
  have := (lower R (S \ K)).1 (by rw [eq]; simp)
  omega

private theorem triple {S₀ : Finset R.FVert} (hh : R.piPot S₀ ≤ 12)
    {u v w : R.FVert} (hu : u ∈ S₀) (hv : v ∈ S₀) (hw : w ∈ S₀)
    (cu : R.IsCUnit u) (cv : R.IsCUnit v) (uv : R.F.Adj u v) (uw : R.F.Adj u w)
    (ne : v ≠ w) (cw : R.IsCUnit w ∨ (R.IsCDouble w ∧ R.F.Adj v w)) :
    R.IsCUnit w ∧ R.F.Adj v w := by
  by_contra bad
  let U : Finset R.FVert := {u,v,w}
  have h3 : U.card = 3 := by simp [U,uv.ne,uw.ne,ne]
  have sub : U ⊆ S₀ := insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  have notSmall (A : Finset R.FVert) (ha : U ⊆ A) (hp : R.piPot A ≤ 12)
      (hs : A.card = 3 ∨ A.card = 8) : False := by
    obtain ⟨a,b,_⟩ := dense R hs (by omega)
    exact bad ⟨a hp _ (ha (by simp [U])),b (.inl hp)
      (ha (by simp [U])) (ha (by simp [U])) ne⟩
  have h4 : 4 ≤ S₀.card := by
    have := card_le_card sub
    by_contra h
    exact notSmall _ sub hh (.inl (by omega))
  let P (A : Finset R.FVert) := U ⊆ A ∧ 4 ≤ A.card ∧ R.piPot A ≤ 12
  obtain ⟨S,hS,hm⟩ := (univ.filter P).exists_min_image Finset.card
    ⟨S₀,mem_filter.mpr ⟨mem_univ _,sub,h4,hh⟩⟩
  obtain ⟨hsub,hs,hp⟩ := (mem_filter.mp hS).2
  have tight : Tight R U S 12 := ⟨hsub,hs,hp,fun A ha hk hl => lt_of_not_ge fun hn =>
    hl.not_ge (hm A (mem_filter.mpr ⟨mem_univ _,ha,hk,hn⟩))⟩
  have h9 : 9 ≤ S.card := by
    have := (lower R S).2.2.2 hs
    have h8 : S.card ≠ 8 := fun h => notSmall _ hsub hp (.inr h)
    omega
  have us := hsub (show u ∈ U by simp [U])
  have vs := hsub (show v ∈ U by simp [U])
  have hl := light R h9 (show R.piPot S = 12 by
    have := (lower R S).2.2.1 (by omega); omega) us vs cu cv uv
  have hk := sideSize R hsub cu
  have hd : degIn R.F U u ≤ 2 := by
    rw [degIn_card]
    have hle : U.filter (R.F.Adj u) ⊆ U.erase u :=
      fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2.ne.symm,(mem_filter.mp hi).1⟩
    apply (card_le_card hle).trans
    rw [card_erase_of_mem (by simp [U]),h3]
  obtain ⟨r,hr,s,ht,hrs,hna⟩ := gap R (show 8 ≤ (side R S U u).card by omega)
    (fun i hi => (mem_filter.mp hi).2)
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨ht,ut⟩ := mem_filter.mp ht
  obtain ⟨hr,rn⟩ := mem_sdiff.mp hr
  obtain ⟨ht,tn⟩ := mem_sdiff.mp ht
  have hq := off R tight (by omega) hr rn
  have hq' := off R tight (by omega) ht tn
  obtain ⟨A,ha,B,hb,ub,cl,le⟩ := pairBound R hs (by omega) us hr ht cu ur
    ut hrs hna (by omega)
  have ht' : U ⊆ S \ {r,s} := by
    intro i hi
    apply mem_sdiff.mpr
    refine ⟨hsub hi,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> contradiction
  have vb := spread R cl ub (ht' (by simp [U] : v ∈ U)) cv uv
  have wb : w ∈ B := by
    have wt := ht' (show w ∈ U by simp [U])
    rcases cw with cw | ⟨cw,vw⟩
    · exact spread R cl ub wt cw uw
    by_contra hn
    have hd := cl _ wt hn
    have hl := mono R (insert_subset ub (singleton_subset_iff.mpr vb)) w
    rw [twoDeg _ uv.ne,ite_eq_left uw,ite_eq_left vw] at hl
    unfold ProperChargedRestriction.IsCDouble at cw
    omega
  have ua : U ⊆ A := insert_subset (hb ub) (insert_subset (hb vb) (singleton_subset_iff.mpr (hb wb)))
  have lt : A.card < S.card := card_lt_card ⟨ha.trans sdiff_subset,
    fun h => (mem_sdiff.mp (ha (h hr))).2 (mem_insert_self ..)⟩
  have := card_le_card ua
  by_cases h : 4 ≤ A.card
  · have := tight.strict A ua h lt
    omega
  exact notSmall A ua (by omega) (.inl (by omega))

private theorem avoid {U S : Finset R.FVert} (hs : U ⊆ S)
    {r s : R.FVert} (hr : r ∉ U) (ht : s ∉ U) : U ⊆ S \ {r,s} := by
  intro i hi
  refine mem_sdiff.mpr ⟨hs hi,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl) <;> contradiction

private theorem triSpread {U S : Finset R.FVert} (h : Tight R U S 12)
    (h3 : U.card = 3) (unit : ∀ i ∈ U, R.IsCUnit i) (cl : R.F.IsClique (U : Set R.FVert))
    {u r s : R.FVert} (hu : u ∈ U) (rn : r ∉ U) (sn : s ∉ U) (hr : r ∈ S)
    {A B : Finset R.FVert} (ha : A ⊆ S \ {r,s}) (hb : B ⊆ A) (ub : u ∈ B)
    (hc : Closed R (S \ {r,s}) B) (hp : R.piPot A ≤ 12) : U = A ∧ U = B := by
  have sub : U ⊆ B := by
    intro i hi
    by_cases he : u = i
    · rwa [← he]
    exact spread R hc ub (avoid R h.sub rn sn hi) (unit _ hi) (cl hu hi he)
  have lt : A.card < S.card := card_lt_card ⟨ha.trans sdiff_subset,
    fun e => (mem_sdiff.mp (ha (e hr))).2 (mem_insert_self ..)⟩
  have ht := h.strict A (sub.trans hb)
  have eq := eq_of_subset_of_card_le (sub.trans hb) (by omega)
  exact ⟨eq,eq_of_subset_of_card_le sub (by rw [eq]; exact card_le_card hb)⟩

private theorem triZero {U S : Finset R.FVert} (h : Tight R U S 12)
    (h9 : 9 ≤ S.card) (h3 : U.card = 3) (unit : ∀ i ∈ U, R.IsCUnit i)
    (cl : R.F.IsClique (U : Set R.FVert))
    {u r s : R.FVert} (hu : u ∈ U) (hr : r ∈ side R S U u) (ht : s ∈ side R S U u)
    (hne : r ≠ s) (hna : ¬R.F.Adj r s) : q R S r = 0 := by
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨ht,us⟩ := mem_filter.mp ht
  obtain ⟨hr,rn⟩ := mem_sdiff.mp hr
  obtain ⟨ht,sn⟩ := mem_sdiff.mp ht
  have := off R h (by omega) hr rn
  have := off R h (by omega) ht sn
  have := h.top
  obtain ⟨A,ha,B,hb,ub,hc,le⟩ :=
    pairBound R h.large (by omega) (h.sub hu) hr ht (unit u hu) ur us hne hna (by omega)
  have eq := (triSpread R h h3 unit cl hu rn sn hr ha hb ub hc (by omega)).1
  have := (lower R A).2.2.1 (by rw [← eq,h3])
  omega

-- Deleting two nonadjacent neighbors releases the triangle. Tightness leaves no
-- room for exemptions at any remaining vertex outside the triangle.
private theorem exemptions {U S : Finset R.FVert} (h : Tight R U S 12)
    (h9 : 9 ≤ S.card) (h3 : U.card = 3) (unit : ∀ i ∈ U, R.IsCUnit i)
    (cl : R.F.IsClique (U : Set R.FVert))
    {u r s : R.FVert} (hu : u ∈ U) (hr : r ∈ side R S U u) (ht : s ∈ side R S U u)
    (hne : r ≠ s) (hna : ¬R.F.Adj r s)
    (E L : Finset R.FVert) (se : E.card ≤ 2) (sl : L.card ≤ 2) (he : R.F.IsClique (E : Set R.FVert))
    (hl : R.F.IsClique (L : Set R.FVert)) (ul : u ∈ L)
    (ge : ∀ i ∈ E, R.F.Adj r i ∧ 0 < q R S i)
    (gl : ∀ i ∈ L, R.F.Adj s i ∧ 0 < chargeAfter R (q R S) r E i) :
    ∀ y ∈ S \ {r,s}, y ∉ U →
      (degIn R.F U y : ℤ) < R.cDemand y ∧ y ∉ E ∧ y ∉ L := by
  have qr := triZero R h h9 h3 unit cl hu hr ht hne hna
  have qs := triZero R h h9 h3 unit cl hu ht hr hne.symm (fun e => hna e.symm)
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨ht,us⟩ := mem_filter.mp ht
  obtain ⟨hr,rn⟩ := mem_sdiff.mp hr
  obtain ⟨ht,sn⟩ := mem_sdiff.mp ht
  have hp : R.piPot S ≤ 13 := h.top.trans (by decide)
  have hf := delete R (start R h.large hp)
    (fun _ hi => (bound R h.large hp hi).trans (by decide)) hr se he (by rwa [qr])
  have fs := delete R hf (fun i hi => by
    have := bound R h.large hp (mem_erase.mp hi).2
    unfold chargeAfter
    split <;> omega) (mem_erase.mpr ⟨hne.symm,ht⟩) sl hl (by
      have h0 : chargeAfter R (q R S) r E s = 0 := by simp [chargeAfter,qs,hna]
      rwa [h0])
  have heq : (S.erase r).erase s = S \ {r,s} := by ext; simp; tauto
  rw [heq] at fs
  have hsub : ({r,s} : Finset R.FVert) ⊆ S := insert_subset hr (singleton_subset_iff.mpr ht)
  let p := chargeAfter R (chargeAfter R (q R S) r E) s L
  have strict (i : R.FVert) (hi : i ∈ E ∨ i ∈ L) : p i < q R (S \ {r,s}) i := by
    rw [qdiff R hsub, twoDeg _ hne]
    unfold p chargeAfter
    rcases hi with hi|hi
    · simp only [hi,(ge i hi).1,not_true_eq_false,and_false,ite_false]
      split_ifs <;> first | omega | tauto
    · simp only [hi,(gl i hi).1,not_true_eq_false,and_false,ite_false]
      split_ifs <;> first | omega | tauto
  obtain ⟨A,ha,B,hb,_,hc,le,out,root⟩ :=
    obstruction R (Subset.refl _) fs (fun i hi => by
      have := bound R h.large hp (mem_sdiff.mp hi).1
      rw [qdiff R hsub,twoDeg _ hne]
      unfold chargeAfter
      split_ifs <;> first | omega | tauto)
  have ub := root _ (avoid R h.sub rn sn hu) (strict _ (.inr ul)) (unit _ hu)
  have hd := delta R hsub
  simp [hne,qr,qs] at hd
  obtain ⟨eq,eq'⟩ := triSpread R h h3 unit cl hu rn sn hr ha hb ub hc (by have := h.top; omega)
  have := (lower R A).2.2.1 (by rw [← eq,h3])
  have := h.top
  intro y hy yn
  have no (he : y ∈ E ∨ y ∈ L) : False :=
    yn (eq.symm ▸ out _ hy (strict _ he) (by omega))
  rw [← eq'] at hc
  exact ⟨hc y hy yn,fun e => no (.inl e),fun e => no (.inr e)⟩

private theorem allNbr {S : Finset R.FVert} {u : R.FVert} (hq : q R S u = 0) :
    R.charge u = 0 ∧ ∀ v, R.F.Adj u v → v ∈ S := by
  have h := qdiff R (subset_univ S) u
  have hl := degIn_sdiff R.F (subset_univ S) u
  rw [degIn_univ] at hl
  unfold q at hq
  refine ⟨by omega,fun v hv => ?_⟩
  by_contra hn
  have := touch R (mem_sdiff.mpr ⟨mem_univ _,hn⟩) hv
  omega

private theorem someOther {U : Finset R.FVert} (h : 2 ≤ U.card) {i : R.FVert} (hi : i ∈ U) :
    ∃ j ∈ U, i ≠ j := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (U.erase i).card by rw [card_erase_of_mem hi]; omega)
  exact ⟨j,(mem_erase.mp hj).2,(mem_erase.mp hj).1.symm⟩

private theorem triLocal {U S : Finset R.FVert} (h : Tight R U S 12)
    (h9 : 9 ≤ S.card) (h3 : U.card = 3) (unit : ∀ i ∈ U, R.IsCUnit i)
    (cl : R.F.IsClique (U : Set R.FVert)) {u : R.FVert} (hu : u ∈ U) :
    q R S u = 0 ∧ 9 ≤ (side R S U u).card := by
  obtain ⟨v,hv,ne⟩ := someOther R (by omega : 2 ≤ U.card) hu
  have uv := cl hu hv ne
  have := h.top
  have := (lower R S).2.2.1 (by omega)
  have := light R h9 (by omega) (h.sub hu) (h.sub hv) (unit _ hu) (unit _ hv) uv
  have := sideSize R h.sub (unit _ hu)
  have hd : degIn R.F U u ≤ 2 := by
    rw [degIn_card]
    have e : U.filter (R.F.Adj u) ⊆ U.erase u :=
      fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2.ne.symm,(mem_filter.mp hi).1⟩
    apply (card_le_card e).trans
    rw [card_erase_of_mem hu,h3]
  obtain ⟨r,hr,s,ht,hrs,hna⟩ := gap R (show 8 ≤ (side R S U u).card by omega)
    (fun i hi => (mem_filter.mp hi).2)
  have := triZero R h h9 h3 unit cl hu hr ht hrs hna
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨hr,rn⟩ := mem_sdiff.mp hr
  have := compareQ R h.large (by omega) (h.sub hu) (h.sub hv) hr (unit _ hu) (unit _ hv)
    uv ur (fun e => rn (e ▸ hv))
  omega

private theorem triNear {U S : Finset R.FVert} (h : Tight R U S 12)
    (h9 : 9 ≤ S.card) (h3 : U.card = 3) (unit : ∀ i ∈ U, R.IsCUnit i)
    (cl : R.F.IsClique (U : Set R.FVert)) {u y : R.FVert} (hu : u ∈ U)
    (yn : y ∉ U) (yu : R.F.Adj y u) :
    q R S y = 0 ∧ (degIn R.F U y : ℤ) < R.cDemand y ∧
    ∀ z, R.F.Adj y z → q R S z = 0 := by
  obtain ⟨qu,hk⟩ := triLocal R h h9 h3 unit cl hu
  have ys := (allNbr R qu).2 _ yu.symm
  have hy : y ∈ side R S U u := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ys,yn⟩,yu.symm⟩
  obtain ⟨r,hr,s,ht,hrs,hna⟩ := gap R (u := u)
    (show 8 ≤ ((side R S U u).erase y).card by rw [card_erase_of_mem hy]; omega)
    (fun i hi => (mem_filter.mp (mem_erase.mp hi).2).2)
  obtain ⟨ry,hr⟩ := mem_erase.mp hr
  obtain ⟨sy,ht⟩ := mem_erase.mp ht
  have ru := (mem_filter.mp hr).2.symm
  have su := (mem_filter.mp ht).2.symm
  have ym : y ∈ S \ {r,s} := by simp [ys,ry.symm,sy.symm]
  have ex := exemptions R h h9 h3 unit cl hu hr ht hrs hna
  have hd := (ex ∅ {u} (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [su,ru,chargeAfter]) y ym yn).1
  have miss : ∃ t ∈ side R S U u, y ≠ t ∧ ¬R.F.Adj y t := by
    by_cases yr : R.F.Adj y r
    · by_cases yt : R.F.Adj y s
      · have hh := ex ∅ {u,y} (by simp) (by simp [yu.ne.symm]) (by simp) (by
          intro a ha b hb ne
          simp only [mem_coe,mem_insert,mem_singleton] at ha hb
          rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
          · contradiction
          · exact yu.symm
          · exact yu
          · contradiction) (by simp) (by simp)
          (by simp [chargeAfter,su,ru,yr.symm,yt.symm]) y ym yn
        exact (hh.2.2 (by simp)).elim
      exact ⟨s,ht,sy.symm,yt⟩
    exact ⟨r,hr,ry.symm,yr⟩
  obtain ⟨t,ht,ne,nt⟩ := miss
  have qy := triZero R h h9 h3 unit cl hu hy ht ne nt
  refine ⟨qy,hd,fun z yz => ?_⟩
  by_cases hz : z ∈ U
  · exact (triLocal R h h9 h3 unit cl hz).1
  by_contra! hq
  have zs := (allNbr R qy).2 _ yz
  have zt : z ≠ t := fun e => nt (e ▸ yz)
  have zu : u ≠ z := fun e => hz (e ▸ hu)
  have hh := exemptions R h h9 h3 unit cl hu hy ht ne nt {z} {u} (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp [yz,Nat.pos_of_ne_zero hq])
    (by simp [chargeAfter,zu,yu,(mem_filter.mp ht).2.symm]) z
    (by simp [zs,yz.ne.symm,zt]) hz
  exact hh.2.1 (mem_singleton_self _)

private theorem inClique {K : Finset R.FVert} (h : R.F.IsClique (K : Set R.FVert))
    {u : R.FVert} (hu : u ∈ K) : degIn R.F K u = K.card - 1 := by
  have he : K.filter (R.F.Adj u) = K.erase u := by
    ext i
    rw [mem_filter,mem_erase]
    exact ⟨fun hh => ⟨hh.2.ne.symm,hh.1⟩,fun hh => ⟨hh.2,h hu hh.2 hh.1.symm⟩⟩
  rw [degIn_card,he,card_erase_of_mem hu]

private theorem thick {S K : Finset R.FVert} (hk : K ⊆ S) (h8 : K.card = 8)
    (cl : R.F.IsClique (K : Set R.FVert)) {i : R.FVert} (hi : i ∈ K)
    (ci : R.cDemand i ≤ 2) : q R S i ≤ 5 := by
  have := mono R hk i
  rw [inClique R cl hi,h8] at this
  have := qeq R S i
  omega

private theorem highPart {S K : Finset R.FVert} (hk : K ⊆ S)
    (h8 : K.card = 8) (cl : R.F.IsClique (K : Set R.FVert))
    (C : Finset R.FVert) (hc : C ⊆ K) (h7 : 7 ≤ C.card) (unit : ∀ i ∈ C, R.IsCUnit i)
    (h2 : ∀ i ∈ K, R.cDemand i ≤ 2) {r : R.FVert} (hr : r ∈ K) :
    14 ≤ R.piPot (S.erase r) := by
  have := card_le_card hk
  have := (lower R S).2.2.1 (by omega)
  have hq := thick R hk h8 cl hr (h2 r hr)
  rw [erase R S r (hk hr)]
  by_cases he : R.IsCUnit r
  · have := mono R hk r
    rw [inClique R cl hr,h8] at this
    have := qeq R S r
    unfold ProperChargedRestriction.IsCUnit at he
    omega
  by_contra! bad
  have rn : r ∉ C := fun h => he (unit _ h)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨v,hv,ne⟩ := someOther R (by omega : 2 ≤ C.card) hu
  have ur : u ≠ r := by rintro rfl; contradiction
  have vr : v ≠ r := by rintro rfl; contradiction
  have cr : R.IsCDouble r := by
    have hp : 1 ≤ R.cDemand r := R.pos_demands _
    have := h2 r hr
    unfold ProperChargedRestriction.IsCUnit at he
    unfold ProperChargedRestriction.IsCDouble
    omega
  exact he (triple R (by omega : R.piPot S ≤ 12) (hk (hc hu)) (hk (hc hv)) (hk hr)
    (unit _ hu) (unit _ hv) (cl (hc hu) (hc hv) ne) (cl (hc hu) hr ur)
    vr (.inr ⟨cr,cl (hc hv) hr vr⟩)).1

-- The same cut and deletion argument handles eight units or seven units and a double.
private theorem noEight (hCard : 9 ≤ R.fVerts.card) (hH : R.H ≤ 13)
    (K : Finset R.FVert) (h8 : K.card = 8) (cl : R.F.IsClique (K : Set R.FVert))
    (C : Finset R.FVert) (hc : C ⊆ K) (h7 : 7 ≤ C.card) (unit : ∀ i ∈ C, R.IsCUnit i)
    (h2 : ∀ i ∈ K, R.cDemand i ≤ 2) : False := by
  let P (S : Finset R.FVert) := K ⊆ S ∧ 9 ≤ S.card ∧ R.piPot S ≤ 13
  have hp : P univ := ⟨subset_univ _,by rwa [size],by rwa [total]⟩
  obtain ⟨S,hs,hm⟩ := (univ.filter P).exists_min_image Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  obtain ⟨hk,h9,le⟩ := (mem_filter.mp hs).2
  have cross : ∃ u ∈ C, ∃ s ∈ S, s ∉ K ∧ R.F.Adj u s := by
    by_contra! hn
    have four (u : R.FVert) (hu : u ∈ C) : q R S u = 4 := by
      have eq : S.filter (R.F.Adj u) = K.filter (R.F.Adj u) := by
        apply Subset.antisymm _ (filter_subset_filter _ hk)
        intro i hi
        exact mem_filter.mpr ⟨Classical.byContradiction fun h => hn _ hu _ (mem_filter.mp hi).1 h
          (mem_filter.mp hi).2,(mem_filter.mp hi).2⟩
      have h := qeq R S u
      rw [degIn_card,eq,← degIn_card,inClique R cl (hc hu),h8,show R.cDemand u = 1 from unit _ hu] at h
      omega
    have high (i : R.FVert) (hi : i ∈ K) : 4 ≤ q R S i := by
      by_cases h : i ∈ C
      · exact (four i h).ge
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < C.card by omega)
      obtain ⟨v,hv,ne⟩ := someOther R (by omega : 2 ≤ C.card) hu
      rw [← four u hu]
      exact compareQ R (by omega) le (hk (hc hu)) (hk (hc hv)) (hk hi) (unit _ hu)
        (unit _ hv) (cl (hc hu) (hc hv) ne) (cl (hc hu) hi (by rintro rfl; contradiction))
        (by rintro rfl; contradiction)
    have ht := sum_le_sum (s := K) (f := fun _ => 4) high
    simp [h8] at ht
    have hd := delta R hk
    rw [clique_edges _ _ cl,h8,← Nat.cast_sum,show Nat.choose 8 2 = 28 by decide] at hd
    have := (lower R (S \ K)).1 (card_pos.mp (by rw [card_sdiff_of_subset hk]; omega))
    omega
  obtain ⟨u,hu,s,hs,sn,us⟩ := cross
  have miss : ∃ r ∈ K, ¬ R.F.Adj s r := by
    by_contra! h
    obtain ⟨a,ha,b,hb,ne,hna⟩ := gap R h8.ge h
    exact hna (cl ha hb ne)
  obtain ⟨r,hr,hna⟩ := miss
  have ur : u ≠ r := by rintro rfl; exact hna us.symm
  have rs : r ≠ s := by rintro rfl; contradiction
  have hq := thick R hk h8 cl hr (h2 r hr)
  have sum : q R S r + q R S s ≤ 10 + q R S u := by
    by_cases h : 9 ≤ (S.erase s).card
    · have hp : 13 < R.piPot (S.erase s) := by
        by_contra! hle
        exact (card_erase_lt_of_mem hs).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,
          fun i hi => mem_erase.mpr ⟨by rintro rfl; contradiction,hk hi⟩,h,hle⟩))
      rw [erase R S s hs] at hp
      omega
    have := bound R (by omega) le hs
    have he := qeq R S u
    rw [show R.cDemand u = 1 from unit _ hu,degIn_card] at he
    have := card_filter_le S (R.F.Adj u)
    rw [card_erase_of_mem hs] at h
    omega
  obtain ⟨A,ha,B,hb,ub,hcl,hle⟩ := pairBound R (by omega) le (hk (hc hu)) (hk hr)
    hs (unit _ hu) (cl (hc hu) hr ur) us rs (fun e => hna e.symm) sum
  have ht (i) (hi : i ∈ K) (ne : i ≠ r) : i ∈ S \ {r,s} :=
    mem_sdiff.mpr ⟨hk hi,by simp [ne,show i ≠ s by rintro rfl; contradiction]⟩
  have cb : C.erase r ⊆ B := by
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    by_cases eq : u = i
    · rwa [← eq]
    exact spread R hcl ub (ht _ (hc hi) ne) (unit _ hi) (cl (hc hu) (hc hi) eq)
  have sub : K ⊆ insert r A := by
    intro i hi
    by_cases ne : i = r
    · simp [ne]
    apply mem_insert_of_mem
    apply hb
    by_contra hn
    have hd := hcl i (ht i hi ne) hn
    have hsub : C.erase r ⊆ B.filter (R.F.Adj i) := by
      intro j hj
      exact mem_filter.mpr ⟨cb hj,cl hi (hc (mem_erase.mp hj).2) (by
        rintro rfl; exact hn (cb hj))⟩
    rw [degIn_card] at hd
    have := card_le_card hsub
    have := card_le_card (show C ⊆ insert r (C.erase r) by intro a ha; simp; grind)
    have := card_insert_le r (C.erase r)
    have := h2 i hi
    omega
  have hh := highPart R sub h8 cl C hc h7 unit h2 hr
  have rn : r ∉ A := fun h => (mem_sdiff.mp (ha h)).2 (mem_insert_self ..)
  rw [erase_insert rn] at hh
  omega

-- On four vertices a square pays unit demands with or without its diagonal.
section Four
open MvPolynomial
variable {A : Type*} [Fintype A]

omit [Fintype A] in
private theorem squareRow (a b c d : A) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) (k : Prop) [Decidable k] :
    ∃ t : A →₀ ℕ, ((X a - X c) * (X a - X d) * (X b - X c) * (X b - X d) *
      (if k then X c - X d else 1) : MvPolynomial A ℚ).coeff t ≠ 0 ∧ ∀ i, 1 ≤ t i := by
  classical
  have eq (m n : A →₀ ℕ) : m = n ↔ m a = n a ∧ m b = n b ∧ m c = n c ∧ m d = n d := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      ext i
      rcases all i with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c (if k then 2 else 1) +
    Finsupp.single d 1,?_,?_⟩
  · by_cases h : k <;>
      simp only [h,ite_true,ite_false,mul_one,mul_sub,sub_mul, X,monomial_mul_monomial,
        AddMonoidAlgebra.coeff_sub_apply,coeff_monomial] <;>
      norm_num [eq,Finsupp.single_apply,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  · intro i
    rcases all i with rfl|rfl|rfl|rfl <;> simp [Finsupp.single_apply] <;> split_ifs <;> omega

private theorem squarePay (G : SimpleGraph A) (a b c d : A) (ab : a ≠ b) (cd : c ≠ d)
    (ac : G.Adj a c) (ad : G.Adj a d) (bc : G.Adj b c) (bd : G.Adj b d)
    (miss : ¬G.Adj a b) (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (ω : EdgeOrientation G) :
    ∃ t : A →₀ ℕ, (graphPolynomial G ω).coeff t ≠ 0 ∧ ∀ i, 1 ≤ t i := by
  classical
  let p (e : G.edgeSet) : MvPolynomial A ℚ :=
    X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  have sign (x y : A) (h : G.Adj x y) : ∃ z : ℚ, z ≠ 0 ∧
      p ⟨s(x,y),h⟩ = C z * (X x - X y) := by
    have he : s((ω.chooseDart ⟨s(x,y),h⟩).fst,(ω.chooseDart ⟨s(x,y),h⟩).snd) = s(x,y) :=
      ω.edge_eq _
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨1,one_ne_zero,by simp [p,h₁,h₂]⟩
    · exact ⟨-1,by simp,by simp [p,h₁,h₂]⟩
  let E : Finset G.edgeSet := if h : G.Adj c d then {⟨s(c,d),h⟩} else ∅
  have hz : ∃ z : ℚ, z ≠ 0 ∧ (∏ e ∈ E, p e) =
      C z * (if G.Adj c d then X c - X d else 1) := by
    by_cases h : G.Adj c d
    · simpa [E,h] using sign c d h
    exact ⟨1,one_ne_zero,by simp [E,h]⟩
  have sub (x y : G.edgeSet) : x = y ↔ x.val = y.val := Subtype.ext_iff
  have he : (univ : Finset G.edgeSet) = insert ⟨s(a,c),ac⟩ (insert ⟨s(a,d),ad⟩
      (insert ⟨s(b,c),bc⟩ (insert ⟨s(b,d),bd⟩ E))) := by
    ext e
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have hh : G.Adj x y := he
      have hne := hh.ne
      have hE : (⟨s(x,y),he⟩ : G.edgeSet) ∈ E ↔ s(x,y) = s(c,d) := by
        by_cases h : G.Adj c d
        · simp [E,h,sub]
        simp [E,h]
        grind [Adj.symm]
      simp only [mem_univ,true_iff,mem_insert,hE,sub,Sym2.eq_iff]
      have := all x
      have := all y
      grind [Adj.symm]
  have no (x y : A) (h : G.Adj x y) (hx : x ≠ c) (hx' : x ≠ d) :
      (⟨s(x,y),h⟩ : G.edgeSet) ∉ E := by
    unfold E
    split <;> simp [sub,hx,hx']
  obtain ⟨z,hz,ez⟩ := hz
  obtain ⟨z₁,h₁,e₁⟩ := sign a c ac
  obtain ⟨z₂,h₂,e₂⟩ := sign a d ad
  obtain ⟨z₃,h₃,e₃⟩ := sign b c bc
  obtain ⟨z₄,h₄,e₄⟩ := sign b d bd
  obtain ⟨t,hn,ht⟩ := squareRow a b c d ab ac.ne ad.ne bc.ne bd.ne cd all (G.Adj c d)
  refine ⟨t,?_,ht⟩
  change (∏ e, p e).coeff t ≠ 0
  rw [he,prod_insert,prod_insert,prod_insert,prod_insert,ez,e₁,e₂,e₃,e₄]
  · have hm : ∀ x y w z' l : MvPolynomial A ℚ,
        C z₁ * x * (C z₂ * y * (C z₃ * w * (C z₄ * z' * (C z * l)))) =
        C (z₁*z₂*z₃*z₄*z) * (x*y*w*z'*l) := by
      intros
      simp only [map_mul]
      ac_rfl
    rw [hm,coeff_C_mul]
    exact mul_ne_zero (by simp [h₁,h₂,h₃,h₄,hz]) hn
  all_goals simp [sub,no,ab,ac.ne,ad.ne,bc.ne,bd.ne,cd,cd.symm,bc.ne.symm,bd.ne.symm]

end Four

private theorem fourClique {U : Finset R.FVert} (h4 : U.card = 4)
    (hc : ∀ i ∈ U, R.IsCUnit i) (hd : ∀ i ∈ U, 2 ≤ degIn R.F U i) :
    R.F.IsClique (U : Set R.FVert) := by
  intro a ha b hb ab
  by_contra miss
  change a ∈ U at ha
  change b ∈ U at hb
  let W := (U.erase a).erase b
  have hw : W.card = 2 := by
    unfold W
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hb⟩),card_erase_of_mem ha,h4]
  have allA : W = U.filter (R.F.Adj a) := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun h => miss (h ▸ e),mem_erase.mpr ⟨e.ne.symm,hi⟩⟩
    rw [hw,← degIn_card]
    exact hd _ ha
  have allB : W = U.filter (R.F.Adj b) := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr ⟨fun h => miss (h ▸ e.symm),hi⟩⟩
    rw [hw,← degIn_card]
    exact hd _ hb
  obtain ⟨c,d,cd,he⟩ := card_eq_two.mp hw
  have cw : c ∈ W := he.symm ▸ mem_insert_self ..
  have dw : d ∈ W := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have ca := mem_filter.mp (allA ▸ cw : c ∈ U.filter (R.F.Adj a))
  have da := mem_filter.mp (allA ▸ dw : d ∈ U.filter (R.F.Adj a))
  have cb := mem_filter.mp (allB ▸ cw : c ∈ U.filter (R.F.Adj b))
  have db := mem_filter.mp (allB ▸ dw : d ∈ U.filter (R.F.Adj b))
  apply R.nonpaying U
  refine ⟨⟨a,ha⟩,fun ω => ?_⟩
  have all (i : U) : i = ⟨a,ha⟩ ∨ i = ⟨b,hb⟩ ∨ i = ⟨c,ca.1⟩ ∨ i = ⟨d,da.1⟩ := by
    by_cases x : i.val = a
    · exact .inl (Subtype.ext x)
    by_cases y : i.val = b
    · exact .inr (.inl (Subtype.ext y))
    have h : i.val ∈ W := mem_erase.mpr ⟨y,mem_erase.mpr ⟨x,i.property⟩⟩
    rw [he,mem_insert,mem_singleton] at h
    exact .inr (.inr (h.imp Subtype.ext Subtype.ext))
  obtain ⟨t,hn,ht⟩ := squarePay (R.F.induce (U : Set R.FVert)) ⟨a,ha⟩ ⟨b,hb⟩
    ⟨c,ca.1⟩ ⟨d,da.1⟩ (fun e => ab (congrArg Subtype.val e))
    (fun e => cd (congrArg Subtype.val e)) ca.2 da.2 cb.2 db.2 miss all ω
  refine ⟨t,hn,fun i => ?_⟩
  change R.cDemand i.val ≤ _
  rw [show R.cDemand i.val = 1 from hc _ i.property]
  exact_mod_cast ht i

-- Express connectivity by closure under adjacency within U.
private def Linked (U : Finset R.FVert) :=
  ∀ B : Finset R.FVert, ∀ u ∈ U, u ∈ B →
    (∀ i ∈ U, i ∈ B → ∀ j ∈ U, R.F.Adj i j → j ∈ B) → U ⊆ B

private theorem addLinked {U : Finset R.FVert} (h : Linked R U) {u v : R.FVert}
    (hu : u ∈ U) (e : R.F.Adj u v) : Linked R (insert v U) := by
  intro B i hi ib hc
  have us : U ⊆ insert v U := subset_insert _ _
  have ul (x) (hx : x ∈ U) (xb : x ∈ B) : U ⊆ B :=
    h B x hx xb fun a ha ab b hb => hc a (us ha) ab b (us hb)
  have sub : U ⊆ B := by
    rcases mem_insert.mp hi with rfl|hi
    · exact ul u hu (hc i (mem_insert_self ..) ib u (us hu) e.symm)
    exact ul i hi ib
  exact insert_subset (hc _ (us hu) (sub hu) _ (mem_insert_self ..) e) sub

private theorem mate {U : Finset R.FVert} (h : Linked R U) (h4 : U.card = 4)
    {u : R.FVert} (hu : u ∈ U) : ∃ v ∈ U, R.F.Adj u v := by
  by_contra! none
  have sub := h {u} u hu (mem_singleton_self _) (by
    intro i _ hi j hj ij
    rw [mem_singleton.mp hi] at ij
    exact (none _ hj ij).elim)
  have := card_le_card sub
  simp [h4] at this

private theorem outer {S U : Finset R.FVert} (h : Tight R U S 13) (hs : 8 ≤ S.card)
    (h4 : U.card = 4) (hl : Linked R U) (cu : ∀ i ∈ U, R.IsCUnit i)
    {u : R.FVert} (hu : u ∈ U) :
    R.F.IsClique (side R S U u : Set R.FVert) ∧
      ∀ i ∈ side R S U u, q R S u ≤ q R S i := by
  obtain ⟨v,hv,uv⟩ := mate R hl h4 hu
  constructor
  · intro r hr s ht ne
    by_contra hna
    obtain ⟨hr,ur⟩ := mem_filter.mp hr
    obtain ⟨ht,ut⟩ := mem_filter.mp ht
    obtain ⟨hr,rn⟩ := mem_sdiff.mp hr
    obtain ⟨ht,tn⟩ := mem_sdiff.mp ht
    have := off R h hs hr rn
    have := off R h hs ht tn
    obtain ⟨A,ha,B,hb,ub,hcl,le⟩ :=
      pairBound R h.large h.top (h.sub hu) hr ht (cu u hu) ur ut ne hna (by omega)
    have sub := hl B u hu ub (fun i _ ib j hj ij =>
      spread R hcl ib (avoid R h.sub rn tn hj) (cu j hj) ij)
    have lt : A.card < S.card := card_lt_card ⟨ha.trans sdiff_subset,
      fun e => (mem_sdiff.mp (ha (e hr))).2 (mem_insert_self ..)⟩
    have := card_le_card (sub.trans hb)
    have := h.strict A (sub.trans hb) (by omega) lt
    have := h.top
    omega
  · intro i hi
    obtain ⟨hi,ui⟩ := mem_filter.mp hi
    obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
    exact compareQ R h.large h.top (h.sub hu) (h.sub hv) hi (cu _ hu) (cu _ hv)
      uv ui (fun e => ni (e ▸ hv))

private theorem closedSide {S U : Finset R.FVert} (h : Tight R U S 13) (hs : 8 ≤ S.card)
    (h4 : U.card = 4) (hl : Linked R U) (cu : ∀ i ∈ U, R.IsCUnit i)
    {u : R.FVert} (hu : u ∈ U) :
    let K := insert u (side R S U u)
    K ⊆ S ∧ R.F.IsClique (K : Set R.FVert) ∧ (∀ i ∈ K, q R S u ≤ q R S i) ∧
    K.card + degIn R.F U u + q R S u = 12 := by
  intro K
  obtain ⟨cl,le⟩ := outer R h hs h4 hl cu hu
  have hn : u ∉ side R S U u := fun h => (mem_filter.mp h).2.ne rfl
  refine ⟨insert_subset (h.sub hu) (fun i hi => (mem_sdiff.mp (mem_filter.mp hi).1).1),
    ?_,?_,?_⟩
  · intro i hi j hj ne
    rcases mem_insert.mp hi with a|a <;> rcases mem_insert.mp hj with b|b
    · exact (ne (a.trans b.symm)).elim
    · subst i; exact (mem_filter.mp b).2
    · subst j; exact (mem_filter.mp a).2.symm
    · exact cl a b ne
  · intro i hi
    rcases mem_insert.mp hi with a|a
    · rw [a]
    exact le _ a
  · unfold K
    rw [card_insert_of_notMem hn]
    have := sideSize R h.sub (cu _ hu)
    omega

private theorem noLeaf {S U : Finset R.FVert} (h : Tight R U S 13) (hs : 8 ≤ S.card)
    (h4 : U.card = 4) (hl : Linked R U) (cu : ∀ i ∈ U, R.IsCUnit i)
    (u : R.FVert) (hu : u ∈ U) : 2 ≤ degIn R.F U u := by
  by_contra! low
  obtain ⟨v,hv,uv⟩ := mate R hl h4 hu
  have hd := touch R hv uv
  let K := insert u (side R S U u)
  obtain ⟨sub,cl,le,hk⟩ := closedSide R h hs h4 hl cu hu
  have hb := cliqueBound R K cl
  have hq := bound R h.large h.top (h.sub hu)
  have high := heavy R sub cl le
  have rem : U.erase u ⊆ S \ K := by
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    refine mem_sdiff.mpr ⟨h.sub hi,fun hn => ?_⟩
    exact (mem_sdiff.mp (mem_filter.mp ((mem_insert.mp hn).resolve_left ne)).1).2 hi
  have hl' := card_le_card rem
  rw [card_erase_of_mem hu,h4] at hl'
  have hp := (lower R (S \ K)).2.2.1 hl'
  change K.card + _ + _ = _ at hk
  change R.piPot (S \ K) + K.card.choose 2 + (K.card : ℤ) * q R S u ≤
    R.piPot S + 6 * K.card at high
  have := h.top
  have hmin : 4 ≤ K.card := by omega
  interval_cases K.card <;> norm_num [Nat.choose] at high <;> omega

private theorem triMate {S U : Finset R.FVert} (h : Tight R U S 13)
    (h4 : U.card = 4) (cl : R.F.IsClique (U : Set R.FVert)) (cu : ∀ i ∈ U, R.IsCUnit i)
    {u r : R.FVert} (hu : u ∈ U) (hr : r ∈ U) :
    q R S u ≤ q R S r := by
  by_cases e : u = r
  · rw [e]
  have uu : u ∈ U.erase r := mem_erase.mpr ⟨e,hu⟩
  obtain ⟨v,hv,uv⟩ := someOther R (by rw [card_erase_of_mem hr,h4]; decide : 2 ≤ (U.erase r).card) uu
  obtain ⟨vr,hv⟩ := mem_erase.mp hv
  exact compareQ R h.large h.top (h.sub hu) (h.sub hv) (h.sub hr) (cu _ hu) (cu _ hv)
    (cl hu hv uv) (cl hu hr e) vr

private theorem completeSide {S U : Finset R.FVert} (h : Tight R U S 13) (hs : 8 ≤ S.card)
    (h4 : U.card = 4) (hl : Linked R U) (cu : ∀ i ∈ U, R.IsCUnit i)
    (cl : R.F.IsClique (U : Set R.FVert)) {u : R.FVert} (hu : u ∈ U)
    {r s : R.FVert} (hr : r ∈ U) (ht : s ∈ side R S U u) : R.F.Adj r s := by
  obtain ⟨_,cl',_,hk⟩ := closedSide R h hs h4 hl cu hu
  have hb := cliqueBound R _ cl'
  rw [inClique R cl hu,h4] at hk
  have le := (outer R h hs h4 hl cu hu).2 s ht
  obtain ⟨ht,us⟩ := mem_filter.mp ht
  obtain ⟨ht,sn⟩ := mem_sdiff.mp ht
  by_cases e : u = r
  · rwa [← e]
  have rs : r ≠ s := by rintro rfl; contradiction
  have := triMate R h h4 cl cu hu hr
  have := triMate R h h4 cl cu hr hu
  have := off R h hs ht sn
  by_contra hn
  obtain ⟨A,ha,B,hb',ub,hc,hle⟩ := pairBound R h.large h.top (h.sub hu) (h.sub hr)
    ht (cu _ hu) (cl hu hr e) us rs hn (by omega)
  have sub : U.erase r ⊆ A := by
    intro i hi
    obtain ⟨ir,hi⟩ := mem_erase.mp hi
    apply hb'
    by_cases ui : u = i
    · rwa [← ui]
    have ist : i ∈ S \ {r,s} := mem_sdiff.mpr ⟨h.sub hi,by
      simp [ir, show i ≠ s by rintro rfl; contradiction]⟩
    exact spread R hc ub ist (cu i hi) (cl hu hi ui)
  have hc := card_le_card sub
  rw [card_erase_of_mem hr,h4] at hc
  have := (lower R A).2.2.1 hc
  have := h.top
  omega

private theorem noFour (hn : 9 ≤ R.fVerts.card) (hh : R.H ≤ 13)
    (U : Finset R.FVert) (h4 : U.card = 4) (hl : Linked R U)
    (cu : ∀ i ∈ U, R.IsCUnit i) : False := by
  obtain ⟨S,h⟩ := minimal R (U := U) (by omega) hh
  have hs : 8 ≤ S.card := by
    have := (lower R S).2.2.2 h.large
    have := h.top
    omega
  have cl := fourClique R h4 cu (noLeaf R h hs h4 hl cu)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  let K := U ∪ side R S U u
  obtain ⟨cs,le⟩ := outer R h hs h4 hl cu hu
  have ck : R.F.IsClique (K : Set R.FVert) := by
    intro i hi j hj ne
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · exact cl a b ne
    · exact completeSide R h hs h4 hl cu cl hu a b
    · exact (completeSide R h hs h4 hl cu cl hu b a).symm
    · exact cs a b ne
  have sub : K ⊆ S := union_subset h.sub (fun i hi => (mem_sdiff.mp (mem_filter.mp hi).1).1)
  have qk (i) (hi : i ∈ K) : q R S u ≤ q R S i := by
    rcases mem_union.mp hi with a|a
    · exact triMate R h h4 cl cu hu a
    exact le _ a
  have hk : K.card + q R S u = 12 := by
    have hd : Disjoint U (side R S U u) :=
      disjoint_left.mpr (fun i hi h => (mem_sdiff.mp (mem_filter.mp h).1).2 hi)
    have ht := sideSize R h.sub (cu _ hu)
    rw [inClique R cl hu,h4] at ht
    unfold K
    rw [card_union_of_disjoint hd,h4]
    omega
  have q5 : q R S u ≤ 5 := by
    have ht := sideSize R h.sub (cu _ hu)
    rw [inClique R cl hu,h4] at ht
    have := bound R h.large h.top (h.sub hu)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (side R S U u).card by omega)
    exact (le i hi).trans (off R h hs (mem_sdiff.mp (mem_filter.mp hi).1).1
      (mem_sdiff.mp (mem_filter.mp hi).1).2)
  have high := heavy R sub ck qk
  have hb := cliqueBound R K ck
  have := h.top
  have eq : K = S := by
    by_contra hn'
    have hp := (lower R (S \ K)).1 (sdiff_nonempty.mpr
      (fun he => hn' (Subset.antisymm sub he)))
    have h7 : 7 ≤ K.card := by omega
    interval_cases K.card <;> norm_num [Nat.choose] at high <;> omega
  have h8 : S.card = 8 := by rw [eq] at hb; omega
  rw [eq] at ck
  obtain ⟨_,_,hD⟩ := dense R (.inr h8) h.top
  by_cases un : ∀ i ∈ S, R.IsCUnit i
  · exact noEight R hn hh S h8 ck S (Subset.refl _) (by omega) un
      (fun i hi => (show R.cDemand i = 1 from un _ hi).le.trans (by decide))
  push Not at un
  obtain ⟨w,hw,ne⟩ := un
  obtain ⟨cw,units⟩ := hD w hw ne
  apply noEight R hn hh S h8 ck (S.erase w) (erase_subset _ _)
    (by rw [card_erase_of_mem hw,h8]) units
  intro i hi
  by_cases e : i = w
  · subst i; exact le_of_eq cw
  exact (show R.cDemand i = 1 from units _ (mem_erase.mpr ⟨e,hi⟩)).le.trans (by decide)

private theorem inComponent (C : (R.F.induce (R.cUnits : Set R.FVert)).ConnectedComponent)
    (n : ℕ) (hn : n + 1 ≤ Nat.card { u : {v : R.FVert // v ∈ R.cUnits} //
      (R.F.induce (R.cUnits : Set R.FVert)).connectedComponentMk u = C }) :
    ∃ U : Finset R.FVert, U.card = n + 1 ∧ Linked R U ∧
      ∀ i ∈ U, ∃ hi : i ∈ R.cUnits,
        (R.F.induce (R.cUnits : Set R.FVert)).connectedComponentMk ⟨i,hi⟩ = C := by
  classical
  let G := R.F.induce (R.cUnits : Set R.FVert)
  let W := {u : {v : R.FVert // v ∈ R.cUnits} // G.connectedComponentMk u = C}
  change n + 1 ≤ Nat.card W at hn
  induction n with
  | zero =>
    obtain ⟨x⟩ := Nat.card_pos_iff.mp hn |>.1
    refine ⟨{x.val.val},card_singleton _,?_,?_⟩
    · intro B i hi ib _
      exact singleton_subset_iff.mpr (mem_singleton.mp hi ▸ ib)
    · intro i hi
      rw [mem_singleton.mp hi]
      exact ⟨x.val.property,x.property⟩
  | succ n ih =>
    obtain ⟨U,hcard,hl,hu⟩ := ih (by omega)
    have step : ∃ (x : {v : R.FVert // v ∈ R.cUnits}) (y : {v : R.FVert // v ∈ R.cUnits}),
        x.val ∈ U ∧ y.val ∉ U ∧ G.Adj x y := by
      by_contra! h
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
      obtain ⟨hic,hix⟩ := hu _ hi
      have mem (w : W) : w.val.val ∈ U := by
        have hr : G.Reachable ⟨i,hic⟩ w.val :=
          ConnectedComponent.exact (hix.trans w.property.symm)
        rw [reachable_iff_reflTransGen] at hr
        suffices ∀ j : {v : R.FVert // v ∈ R.cUnits},
            Relation.ReflTransGen G.Adj ⟨i,hic⟩ j → j.val ∈ U from this _ hr
        intro j hj
        induction hj with
        | refl => exact hi
        | @tail a b _ e ha => exact Classical.byContradiction fun hb => h a b ha hb e
      have he : Nat.card W ≤ Nat.card U :=
        Nat.card_le_card_of_injective (fun w : W => (⟨w.val.val,mem w⟩ : U)) (by
          intro a b eq
          exact Subtype.ext (Subtype.ext (congrArg (fun w : U => w.val) eq)))
      rw [Nat.card_eq_fintype_card (α := ↥U),Fintype.card_coe] at he
      omega
    obtain ⟨x,y,hx,hy,ha⟩ := step
    refine ⟨insert y.val U,by rw [card_insert_of_notMem hy,hcard],addLinked R hl hx ha,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · obtain ⟨_,hc⟩ := hu _ hx
      exact ⟨y.property,(ConnectedComponent.sound ha.symm.reachable).trans hc⟩
    exact hu _ hi

end Residual
open Residual

/-- **Lemma: At Excess Twelve, Residual Units Form
    Disjoint Cliques and Residual Unit Neighbors of Any Residual Double Are Independent.** -/
theorem excess_twelve_unit_cliques_and_double_indep {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M) (hH : R.H = 12) :
    (∀ a b c : R.FVert,
      R.IsCUnit a → R.IsCUnit b → R.IsCUnit c → a ≠ c →
      R.F.Adj a b → R.F.Adj b c → R.F.Adj a c) ∧
    (∀ w u₁ u₂ : R.FVert,
      R.IsCDouble w → R.IsCUnit u₁ → R.IsCUnit u₂ →
      R.F.Adj w u₁ → R.F.Adj w u₂ → ¬ R.F.Adj u₁ u₂) := by
  constructor
  · intro a b c ca cb cc ne ab bc
    exact (triple R (S₀ := Finset.univ) (by rw [total,hH]) (Finset.mem_univ b)
      (Finset.mem_univ a) (Finset.mem_univ c) cb ca ab.symm bc ne (.inl cc)).2
  · intro w a b cw ca cb wa wb ab
    have h := (triple R (S₀ := Finset.univ) (by rw [total,hH]) (Finset.mem_univ a)
      (Finset.mem_univ b) (Finset.mem_univ w) ca cb ab wa.symm wb.ne.symm (.inr ⟨cw,wb.symm⟩)).1
    unfold ProperChargedRestriction.IsCUnit at h
    unfold ProperChargedRestriction.IsCDouble at cw
    omega

/-- **Lemma: Zero Charge Within Distance Two of a Non-$K_8$
    Residual Unit Triangle at Excess Twelve.** -/
theorem tight_unit_triangle_zero_charge_distance_two {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M)
    (hCard : 9 ≤ R.fVerts.card) (hH : R.H = 12)
    (U : Finset R.FVert) (hU : U.card = 3)
    (hUnits : ∀ u ∈ U, R.IsCUnit u) (hTri : R.F.IsClique (U : Set R.FVert))
    (hNotK8 : ¬ ∃ K : Finset R.FVert, U ⊆ K ∧ K.card = 8 ∧
      (∀ v ∈ K, R.IsCUnit v) ∧ R.F.IsClique (K : Set R.FVert)) :
    (∀ u ∈ U, R.charge u = 0) ∧
    (∀ y : R.FVert, y ∉ U → (∃ u ∈ U, R.F.Adj y u) →
      R.charge y = 0 ∧
      1 + ((U.filter (R.F.Adj y)).card : ℤ) ≤ R.cDemand y ∧
      ∀ z : R.FVert, R.F.Adj y z → R.charge z = 0) := by
  obtain ⟨S,h⟩ := minimal R (U := U) (by omega) hH.le
  have hi : 9 ≤ S.card := by
    have := (lower R S).2.2.2 h.large
    have := h.top
    by_contra! bad
    have h8 : S.card = 8 := by omega
    obtain ⟨a,b,_⟩ := dense R (.inr h8) (by omega)
    exact hNotK8 ⟨S,h.sub,h8,a h.top,b (.inl h.top)⟩
  refine ⟨fun u hu => (allNbr R (triLocal R h hi hU hUnits hTri hu).1).1,?_⟩
  rintro y yn ⟨u,hu,yu⟩
  obtain ⟨qy,hd,hz⟩ := triNear R h hi hU hUnits hTri hu yn yu
  rw [degIn_card] at hd
  exact ⟨(allNbr R qy).1,by omega,fun z yz => (allNbr R (hz _ yz)).1⟩

/-- **Lemma: No $K_8$ of Residual Units at
    Order $\ge 9$, Excess $\le 13$, and Full Excess-Twelve Component/Charge Classification.** -/
theorem excess_thirteen_no_unit_k8_and_edge_charge {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M)
    (hCard : 9 ≤ R.fVerts.card) (hH : R.H ≤ 13) :
    (¬ ∃ K : Finset R.FVert, K.card = 8 ∧
      (∀ v ∈ K, R.IsCUnit v) ∧ R.F.IsClique (K : Set R.FVert)) ∧
    (R.H = 12 →
      (∀ u v : R.FVert, R.IsCUnit u → R.IsCUnit v → R.F.Adj u v →
        R.charge u ≤ 1 ∧ R.charge v ≤ 1) ∧
      (∀ K : Finset R.FVert, (∀ v ∈ K, R.IsCUnit v) →
        R.F.IsClique (K : Set R.FVert) → K.card ≤ 3) ∧
      (∀ U : Finset R.FVert, U.card = 3 → (∀ u ∈ U, R.IsCUnit u) →
        R.F.IsClique (U : Set R.FVert) →
        (∀ u ∈ U, R.charge u = 0) ∧
        ∀ y : R.FVert, y ∉ U →
          1 + ((U.filter (R.F.Adj y)).card : ℤ) ≤ R.cDemand y ∧
          ((∃ u ∈ U, R.F.Adj y u) → R.charge y = 0 ∧ ∀ z : R.FVert, R.F.Adj y z → R.charge z = 0))) := by
  have no : ¬ ∃ K : Finset R.FVert, K.card = 8 ∧
      (∀ v ∈ K, R.IsCUnit v) ∧ R.F.IsClique (K : Set R.FVert) := by
    rintro ⟨K,hk,cu,cl⟩
    exact noEight R hCard hH K hk cl K (Finset.Subset.refl _) (by omega) cu
      (fun v hv => (show R.cDemand v = 1 from cu v hv).le.trans (by decide))
  refine ⟨no,fun h12 => ⟨?_,?_,?_⟩⟩
  · intro u v cu cv e
    have hh : R.piPot Finset.univ = 12 := (total R).trans h12
    have hs : 9 ≤ (Finset.univ : Finset R.FVert).card := by rwa [size]
    have a := light R hs hh (Finset.mem_univ u) (Finset.mem_univ v) cu cv e
    have b := light R hs hh (Finset.mem_univ v) (Finset.mem_univ u) cv cu e.symm
    simpa only [q,degIn_univ,Nat.add_sub_cancel] using And.intro a b
  · intro K cu cl
    by_contra! h
    obtain ⟨U,sub,h3⟩ := Finset.exists_subset_card_eq (show 3 ≤ K.card by omega)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (K \ U).card by
      rw [Finset.card_sdiff_of_subset sub]; omega)
    obtain ⟨yk,yn⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    have yu := cl yk (sub hu) (by rintro rfl; contradiction)
    have hd := (tight_unit_triangle_zero_charge_distance_two M R hCard h12 U h3
      (fun i hi => cu i (sub hi)) (fun _ hi _ hj => cl (sub hi) (sub hj))
      (by rintro ⟨S,_,hs,hS⟩; exact no ⟨S,hs,hS⟩)).2 y yn ⟨u,hu,yu⟩
    have := touch R hu yu
    rw [degIn_card] at this
    have : R.cDemand y = 1 := cu _ yk
    omega
  · intro U h3 cu cl
    obtain ⟨hz,ht⟩ := tight_unit_triangle_zero_charge_distance_two M R hCard h12 U h3 cu cl
      (by rintro ⟨S,_,hs,hS⟩; exact no ⟨S,hs,hS⟩)
    refine ⟨hz,fun y yn => ?_⟩
    by_cases h : ∃ u ∈ U, R.F.Adj y u
    · obtain ⟨a,b,c⟩ := ht y yn h
      exact ⟨b,fun _ => ⟨a,c⟩⟩
    have he : U.filter (R.F.Adj y) = ∅ := Finset.filter_eq_empty_iff.mpr
      (fun i hi ha => h ⟨i,hi,ha⟩)
    rw [he,Finset.card_empty,Nat.cast_zero,add_zero]
    exact ⟨R.pos_demands _,fun e => (h e).elim⟩

/-- **Lemma: Residual Unit Components Have
    Order $\le 3$ and No $8$-Clique Has Demands $(1^7, 2)$ at Order $\ge 9$, Excess $\le 13$.** -/
theorem excess_thirteen_unit_component_le_three {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M)
    (hCard : 9 ≤ R.fVerts.card) (hH : R.H ≤ 13) :
    (∀ C : (R.F.induce (R.cUnits : Set R.FVert)).ConnectedComponent,
      Nat.card { u : { v : R.FVert // v ∈ R.cUnits } //
        (R.F.induce (R.cUnits : Set R.FVert)).connectedComponentMk u = C } ≤ 3) ∧
    (¬ ∃ (K : Finset R.FVert) (w : R.FVert),
      K.card = 8 ∧ w ∈ K ∧ R.IsCDouble w ∧
      (∀ u ∈ K.erase w, R.IsCUnit u) ∧ R.F.IsClique (K : Set R.FVert)) := by
  constructor
  · intro C
    by_contra! h
    obtain ⟨U,h4,hl,hc⟩ := inComponent R C 3 h
    apply noFour R hCard hH U h4 hl
    intro i hi
    obtain ⟨hu,_⟩ := hc _ hi
    exact (Finset.mem_filter.mp hu).2
  · rintro ⟨K,w,h8,hw,cw,cu,cl⟩
    apply noEight R hCard hH K h8 cl (K.erase w) (Finset.erase_subset _ _)
      (by rw [Finset.card_erase_of_mem hw,h8]) cu
    intro i hi
    by_cases e : i = w
    · subst i; exact le_of_eq cw
    exact (show R.cDemand i = 1 from cu _ (Finset.mem_erase.mpr ⟨e,hi⟩)).le.trans (by decide)

end EarthMoon
