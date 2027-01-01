import EarthMoon.Allocation.CoreSurvival
import EarthMoon.Polynomial.CappedRing
import EarthMoon.Planar.Heredity

/-!
# Degree-$\le 10$ Peeling, Disjoint Components, and Universal Biplanar Cap-Ten Survival

Main declarations:
- `EarthMoon.peeling_and_reinsertion_cap10`
- `EarthMoon.biplanar_cap10_survival`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

private def SurvivesTen {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ ω : EdgeOrientation G, ∃ α : V →₀ ℕ, (∀ v, α v ≤ 10) ∧ (graphPolynomial G ω).coeff α ≠ 0

private lemma survivesTen_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SurvivesTen G ↔ GraphCapSurvivesInt G (fun _ => 10) := by
  constructor
  · refine fun h => ⟨fun _ => by simp, fun ω => ?_⟩
    obtain ⟨α, ha, hc⟩ := h ω
    exact ⟨α, fun v => Int.ofNat_le.mpr (ha v), hc⟩
  · intro h ω
    obtain ⟨α, ha, hc⟩ := h.2 ω
    exact ⟨α, fun v => Int.ofNat_le.mp (ha v), hc⟩

private lemma edgeless_coeff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : ∀ x y, ¬ G.Adj x y) (ω : EdgeOrientation G) : (graphPolynomial G ω).coeff 0 = 1 := by
  have hp : graphPolynomial G ω = 1 := by
    unfold graphPolynomial
    exact Finset.prod_eq_one fun e _ => (h _ _ (ω.chooseDart e).adj).elim
  simp [hp]

-- Restricting to a remaining component introduces a nested subtype.
-- Renaming along its graph isomorphism preserves every coefficient.
private lemma survivesTen_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (h : SurvivesTen H) :
    SurvivesTen G := by
  intro ω
  let ω' : EdgeOrientation H :=
    { chooseDart := fun e => f.toHom.mapDart (ω.chooseDart (f.mapEdgeSet.symm e))
      edge_eq := by
        intro e
        change Sym2.map f (ω.chooseDart _).edge = _
        rw [ω.edge_eq]
        exact congrArg Subtype.val (f.mapEdgeSet.apply_symm_apply e) }
  have hp : MvPolynomial.rename f (graphPolynomial G ω) = graphPolynomial H ω' := by
    unfold graphPolynomial
    rw [map_prod]
    refine Fintype.prod_equiv f.mapEdgeSet _ _ ?_
    intro e
    simp only [map_sub, MvPolynomial.rename_X, ω', Equiv.symm_apply_apply]
    rfl
  obtain ⟨β, hb, hc⟩ := h ω'
  let α := Finsupp.equivFunOnFinite.symm (fun v => β (f v))
  have he : Finsupp.mapDomain f α = β := by
    ext w
    obtain ⟨v, rfl⟩ := f.surjective w
    rw [Finsupp.mapDomain_apply_of_injective f.injective]
    rfl
  refine ⟨α, fun v => hb (f v), ?_⟩
  rw [← MvPolynomial.coeff_rename_mapDomain _ f.injective, hp, he]
  exact hc

-- Glue a block with no edges to its complement. The cut charge is zero.
private lemma survivesTen_union {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V)
    (hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A)
    (ha : SurvivesTen (G.induce (A : Set V)))
    (hr : SurvivesTen (G.induce (A : Set V)ᶜ)) : SurvivesTen G := by
  apply (survivesTen_iff G).mpr
  refine (reciprocal_reversal_and_cut_gluing G).2.1 _ A
    ((survivesTen_iff _).mp hr) (Or.inl ?_)
  have hz (u : ↥A) : Nat.card {w : V // w ∉ A ∧ G.Adj u.val w} = 0 := by
    let : IsEmpty {w : V // w ∉ A ∧ G.Adj u.val w} :=
      ⟨fun w => w.2.1 (hclosed _ u.2 _ w.2.2)⟩
    exact Nat.card_of_isEmpty
  simp only [hz, Nat.cast_zero, sub_zero]
  exact (survivesTen_iff _).mp ha

-- Remove one nonempty fiber at a time, keeping the original labels on the rest.
private lemma survivesTen_partition {V I : Type*} [Fintype V] (G : SimpleGraph V) (f : V → I)
    (hedge : ∀ ⦃x y⦄, G.Adj x y → f x = f y)
    (hf : ∀ x, SurvivesTen (G.induce {y | f y = f x})) : SurvivesTen G := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    intro ω
    refine ⟨0, fun _ => Nat.zero_le _, ?_⟩
    rw [edgeless_coeff (fun x => isEmptyElim x)]
    exact one_ne_zero
  | inr h =>
    let x := h.some
    let A := Finset.univ.filter (fun y => f y = f x)
    let R : Set V := (A : Set V)ᶜ
    have mem (y : V) : y ∈ A ↔ f y = f x := by simp [A]
    refine survivesTen_union G A (fun u hu v huv =>
      (mem v).mpr ((hedge huv).symm.trans ((mem u).mp hu))) ?_ ?_
    · apply survivesTen_iso (H := G.induce {y | f y = f x}) _ (hf x)
      exact { toEquiv := Equiv.subtypeEquivRight mem, map_rel_iff' := by intros; rfl }
    · refine survivesTen_partition (G.induce R) (fun u => f u.val)
        (fun _ _ huv => hedge huv) ?_
      intro u
      have inside (y : V) (hy : f y = f u.val) : y ∈ R := by
        intro hyA
        exact u.property ((mem _).mpr (hy.symm.trans ((mem _).mp hyA)))
      apply survivesTen_iso (H := G.induce {y | f y = f u.val}) _ (hf u.val)
      exact
        { toEquiv :=
            { toFun := fun y => ⟨y.val.val, y.property⟩
              invFun := fun y => ⟨⟨y.val, inside _ y.property⟩, y.property⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          map_rel_iff' := by intros; rfl }
termination_by Fintype.card V
decreasing_by
  exact Fintype.card_subtype_lt (x := x) (fun hx => hx ((mem x).mpr rfl))

/-- **Lemma: Empty-Graph Survival, Disjoint-Component Polynomial
    Factorization, and Reverse Vertex Reinsertion at Degree $d \le 10$.** -/
theorem peeling_and_reinsertion_cap10 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    -- (a) Empty edge set survives at α = 0 with coefficient 1:
    (G.edgeSet = ∅ → ∀ ω : EdgeOrientation G, (graphPolynomial G ω).coeff 0 = 1) ∧
    -- (b) Componentwise cap-10 survival lifts to the disjoint union of connected components:
    ((∀ C : G.ConnectedComponent,
        let SC : Set V := { u : V | G.connectedComponentMk u = C }
        ∀ ωC : EdgeOrientation (G.induce SC),
          ∃ αC : SC →₀ ℕ, (∀ u : SC, αC u ≤ 10) ∧
            (graphPolynomial (G.induce SC) ωC).coeff αC ≠ 0) →
      ∀ ω : EdgeOrientation G,
        ∃ α : V →₀ ℕ, (∀ v : V, α v ≤ 10) ∧ (graphPolynomial G ω).coeff α ≠ 0) ∧
    -- (c) Reverse vertex reinsertion at current degree d <= 10 preserves cap-10 survival:
    (∀ v : V, deg G v ≤ 10 →
      let U : Set V := { u : V | u ≠ v }
      (∀ ωU : EdgeOrientation (G.induce U),
        ∃ αU : U →₀ ℕ, (∀ u : U, αU u ≤ 10) ∧
          (graphPolynomial (G.induce U) ωU).coeff αU ≠ 0) →
      ∀ ω : EdgeOrientation G,
        ∃ α : V →₀ ℕ, (∀ w : V, α w ≤ 10) ∧ (graphPolynomial G ω).coeff α ≠ 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro he ω
    apply edgeless_coeff _ ω
    intro x y hxy
    have h : s(x, y) ∈ G.edgeSet := hxy
    rw [he] at h
    exact h
  · intro h
    exact survivesTen_partition G G.connectedComponentMk
      (fun _ _ => ConnectedComponent.connectedComponentMk_eq_of_adj)
      (fun x => h (G.connectedComponentMk x))
  · intro v hv U hU
    apply (survivesTen_iff G).mpr
    refine (reciprocal_reversal_and_cut_gluing G).2.1 _ {v} ?_ (Or.inr ?_)
    · apply (survivesTen_iff _).mp
      apply survivesTen_iso (H := G.induce U) _ hU
      exact
        { toEquiv := Equiv.subtypeEquivRight (fun y => by simp [U])
          map_rel_iff' := by intros; rfl }
    -- The singleton's constant term pays its nonpositive demand.
    · refine ⟨Finset.singleton_nonempty v, fun ω => ⟨0, ?_, ?_⟩⟩
      · have he : ∀ x y, ¬ (G.induce (↑({v} : Finset V) : Set V)).Adj x y := by
          intro x y hxy
          have hx : x.val = v := Finset.mem_singleton.mp x.property
          have hy : y.val = v := Finset.mem_singleton.mp y.property
          exact hxy.ne (Subtype.ext (hx.trans hy.symm))
        rw [edgeless_coeff he]
        exact one_ne_zero
      · intro x
        have hx : x.val = v := Finset.mem_singleton.mp x.property
        simp only [hx, zero_apply, Nat.cast_zero]
        omega

private lemma component_deg {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) (x : C.supp) :
    deg (G.induce C.supp) x = deg G x.val := by
  apply Nat.card_congr
  exact
    { toFun := fun y => ⟨y.val.val, y.property⟩
      invFun := fun y => ⟨⟨y.val, C.mem_supp_of_adj_mem_supp x.property y.property⟩, y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Theorem 1: Rational Cap-Ten
    Graph-Polynomial Survival for Every Finite Simple Biplanar Graph.**
    Elaborated type matches standalone `Challenge.lean` identically. -/
theorem biplanar_cap10_survival
    {V : Type} [Fintype V] (G : SimpleGraph V) (ω : EdgeOrientation G)
    (hG : IsBiplanar G) :
    ∃ α : V →₀ ℕ, (∀ v : V, α v ≤ 10) ∧
      (graphPolynomial G ω).coeff α ≠ 0 := by
  classical
  have hind (S : Set V) [Fintype S] : IsBiplanar (G.induce S) :=
    isPlanar_induce_and_deleteEdges.{0,0}.2.2.2.2.2.2.1 G S hG
  by_cases h : ∃ v, deg G v ≤ 10
  · obtain ⟨v, hv⟩ := h
    refine (peeling_and_reinsertion_cap10 G).2.2 v hv ?_ ω
    let U : Set V := {u | u ≠ v}
    intro ωU
    exact biplanar_cap10_survival (G.induce U) ωU (hind U)
  · refine (peeling_and_reinsertion_cap10 G).2.1 ?_ ω
    intro C SC ωC
    have hconn : (G.induce SC).Connected := C.connected_toSimpleGraph
    have : Nonempty SC := hconn.nonempty
    refine connected_min_deg_eleven_cap10_survival _ ωC (hind SC) hconn ?_
    intro x
    refine le_trans ?_ (component_deg C x).ge
    exact Nat.lt_of_not_ge fun hv => h ⟨x.val, hv⟩
termination_by Fintype.card V
decreasing_by
  exact Fintype.card_subtype_lt (x := v) (fun hv => hv rfl)

end EarthMoon
