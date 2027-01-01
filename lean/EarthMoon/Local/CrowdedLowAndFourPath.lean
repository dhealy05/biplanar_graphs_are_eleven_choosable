import EarthMoon.Local.LeafAndPath
import EarthMoon.Local.ClawAndLowCommonPair
import EarthMoon.Local.UnitConnections

/-!
# Single-Layer Four-Paths, Crowded Low Centers, and Double-With-Unit-Edge Potentials

Main declarations:
- `EarthMoon.single_layer_four_path_zero_charge`
- `EarthMoon.crowded_low_center_cliques_and_sharing`
- `EarthMoon.double_with_unit_edge_and_leaves_potential`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

open Finset
namespace Crowded

-- Ambient-vertex restriction calculus adapted from the private helpers in LeafAndPath.

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma bipY : IsBiplanar M.Y :=
  isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.1 D _ M.isBiplanar_D

private lemma cliqueBound (S : Finset M.Vert) (h : M.Y.IsClique (S : Set M.Vert)) :
    S.card ≤ 8 :=
  not_isBiplanar_completeGraph_nine.2.2 M.Y (bipY M) S h

private lemma sizeY : 9 ≤ M.verts.card :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1

private lemma loadBound (v : M.Vert) : M.load v ≤ 5 :=
  (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).2.2

private lemma sizeUniv : (univ : Finset M.Vert).card = M.verts.card := by
  rw [card_univ, Fintype.card_coe]

private noncomputable abbrev neigh (S : Finset M.Vert) (u : M.Vert) := S.filter (M.Y.Adj u)

private lemma degSub (S : Finset M.Vert) (v : {u // u ∈ S}) :
    deg (M.Y.induce (S : Set M.Vert)) v = (neigh M S v.val).card := by
  classical
  rw [deg, show (neigh M S v.val).card = Nat.card ↥(neigh M S v.val) by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
  exact Nat.card_congr
    ⟨fun w => ⟨w.1.1, mem_filter.mpr ⟨w.1.2,w.2⟩⟩,
     fun w => ⟨⟨w.val,(mem_filter.mp w.2).1⟩,(mem_filter.mp w.2).2⟩,
     fun _ => rfl, fun _ => rfl⟩

private lemma degAll (u : M.Vert) : deg M.Y u = (neigh M univ u).card := by
  classical
  simp [deg, neigh, Nat.card_eq_fintype_card, neighborSet, Fintype.card_subtype]

private lemma neighInsert (S : Finset M.Vert) (u v : M.Vert) (h : v ∉ S) :
    (neigh M (insert v S) u).card =
      (neigh M S u).card + (if M.Y.Adj v u then 1 else 0) := by
  classical
  by_cases e : M.Y.Adj v u
  · simp [neigh, filter_insert, e, e.symm, h]
  · simp [neigh, filter_insert, e, show ¬ M.Y.Adj u v from mt Adj.symm e]

end

/-! ### Transport between induced graphs

All deletion sets below use vertices of the original loaded graph. The isomorphisms
identify an iterated induced graph with the graph on its surviving vertices. -/

open MvPolynomial

private noncomputable def anyOrient {V : Type*} (G : SimpleGraph V) : EdgeOrientation G := by
  have h (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y),he⟩,rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

section
variable {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph A} {J : SimpleGraph B}

private lemma polyIso (f : G ≃g J) (ω : EdgeOrientation G) :
    ∃ ω' : EdgeOrientation J, graphPolynomial J ω' = rename f (graphPolynomial G ω) := by
  let o : EdgeOrientation J := {
    chooseDart := fun e => SimpleGraph.Hom.mapDart f (ω.chooseDart (f.mapEdgeSet.symm e))
    edge_eq := by
      intro e
      change Sym2.map f (ω.chooseDart (f.mapEdgeSet.symm e)).edge = _
      rw [ω.edge_eq]
      exact congrArg Subtype.val (f.mapEdgeSet.apply_symm_apply e) }
  refine ⟨o, ?_⟩
  unfold graphPolynomial
  rw [map_prod, ← Equiv.prod_comp f.mapEdgeSet]
  refine prod_congr rfl fun e _ => ?_
  simp only [o, Equiv.symm_apply_apply, map_sub,rename_X]
  rfl

private lemma failIso (f : G ≃g J) (a : A → ℕ) (b : B → ℕ)
    (he : ∀ u, a u = b (f u)) (hf : GraphCapFails G a) : GraphCapFails J b := by
  intro ω t ht
  obtain ⟨o,ho⟩ := polyIso f.symm ω
  have h := hf o (t.mapDomain f.symm) (by
    intro u
    obtain ⟨v,rfl⟩ := f.symm.surjective u
    rw [Finsupp.mapDomain_apply_of_injective f.symm.injective, he, f.apply_symm_apply]
    exact ht _)
  rwa [ho,coeff_rename_mapDomain f.symm f.symm.injective] at h

private lemma fail_of_int (a : A → ℤ) (b : A → ℕ)
    (he : ∀ u, a u = (b u : ℤ)) (hf : GraphCapFailsInt G a) : GraphCapFails G b := by
  intro ω t ht
  rcases hf ω with ⟨u,hu⟩|h
  · rw [he] at hu
    omega
  · exact h t fun u => by rw [he]; exact_mod_cast ht u

private lemma survives_of_not_fail (a : A → ℕ) (hf : ¬ GraphCapFails G a) :
    GraphCapSurvivesInt G (fun u => a u) := by
  unfold GraphCapFails CapFails at hf
  push Not at hf
  obtain ⟨o,t,ht,h⟩ := hf
  refine ⟨fun _ => by simp, fun ω => ⟨t, fun u => Int.ofNat_le.mpr (ht u), ?_⟩⟩
  obtain ⟨ε,he,hw⟩ := capFails_iff_coeff_zero.1 G o ω
  rw [hw]
  rcases he with rfl|rfl <;> simp [h]
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

/-! ### Charges, demands and the complementary potential identity

The function `over` measures excess with inherited charges. The function `pot` measures
potential with inherited demands. Deleting a vertex and applying `boost` preserves
demands at the surviving vertices. -/

private abbrev subG (S : Finset M.Vert) := M.Y.induce (S : Set M.Vert)

private def failsOn (S : Finset M.Vert) (q : M.Vert → ℕ) :=
  GraphCapFails (subG M S) (fun v => 10 - q v.1)

private noncomputable def over (q : M.Vert → ℕ) (S : Finset M.Vert) : ℤ :=
  (inducedEdges M.Y S : ℤ) + (∑ v ∈ S, (q v : ℤ)) - 6 * (S.card : ℤ)

private noncomputable def pot (d : M.Vert → ℤ) (S : Finset M.Vert) : ℤ :=
  4 * (S.card : ℤ) + (∑ v ∈ S, d v) - (inducedEdges M.Y S : ℤ)

private noncomputable def dem (S : Finset M.Vert) (q : M.Vert → ℕ) (v : M.Vert) : ℤ :=
  ((neigh M S v).card : ℤ) + q v - 10

private noncomputable def boost (q : M.Vert → ℕ) (r : M.Vert) (v : M.Vert) : ℕ :=
  q v + (if M.Y.Adj r v then 1 else 0)

private noncomputable def flatIso {A : Type*} (G : SimpleGraph A) (S : Finset M.Vert)
    (f : A → M.Vert) (hi : Function.Injective f)
    (ha : ∀ u v, G.Adj u v ↔ M.Y.Adj (f u) (f v))
    (hh : ∀ v, v ∈ S ↔ ∃ a, f a = v) : G ≃g subG M S :=
  { Equiv.ofBijective (fun a => (⟨f a,(hh _).mpr ⟨a,rfl⟩⟩ : (S : Set M.Vert)))
      ⟨fun _ _ h => hi (congrArg Subtype.val h), fun v => by
        obtain ⟨a,ha⟩ := (hh v.val).mp v.property
        exact ⟨a, Subtype.ext ha⟩⟩ with
    map_rel_iff' := (ha _ _).symm }

private noncomputable def flatSub (S : Finset M.Vert) (W : Set (S : Set M.Vert))
    (T : Finset M.Vert)
    (h : ∀ v, v ∈ T ↔ ∃ a : (S : Set M.Vert), a ∈ W ∧ a.val = v) :
    (subG M S).induce W ≃g subG M T :=
  flatIso M _ T (fun a => a.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    (fun _ _ => Iff.rfl) (fun v => (h v).trans (by simp))

private lemma edgeInsert (S : Finset M.Vert) (r : M.Vert) (hr : r ∉ S) :
    inducedEdges M.Y (insert r S) = inducedEdges M.Y S + (neigh M S r).card := by
  classical
  let T := insert r S
  let a : (T : Set M.Vert) := ⟨r,mem_insert_self _ _⟩
  let e := flatSub M T {a}ᶜ S (by
    intro v
    constructor
    · exact fun hv => ⟨⟨v,mem_insert_of_mem hv⟩,fun h => hr ((show v = r from congrArg Subtype.val
        (show (⟨v,_⟩ : (T : Set M.Vert)) = a from h)) ▸ hv),rfl⟩
    · rintro ⟨⟨w,hw⟩,hne,rfl⟩
      exact (mem_insert.mp hw).resolve_left fun h => hne (Subtype.ext h))
  have h := e.card_edgeFinset_eq
  rw [card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet] at h
  have he : (subG M T).degree a = (neigh M S r).card := by
    have hd := degSub M T a
    rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hd
    rw [hd]
    change (neigh M (insert r S) r).card = _
    rw [neighInsert _ _ _ _ hr]
    simp
  have hl := (subG M T).degree_le_card_edgeFinset a
  rw [he] at hl h
  have eq (X : Finset M.Vert) : inducedEdges M.Y X = (subG M X).edgeFinset.card := by
    rw [inducedEdges, Nat.card_eq_fintype_card,edgeFinset_card]
  rw [eq,eq]
  change (subG M T).edgeFinset.card = _
  omega

private lemma overInsert (q : M.Vert → ℕ) (S : Finset M.Vert) (r : M.Vert) (hr : r ∉ S) :
    over M q (insert r S) = over M (boost M q r) S + q r - 6 := by
  classical
  unfold over boost
  rw [edgeInsert _ _ _ hr, sum_insert hr, card_insert_of_notMem hr, neigh, card_filter]
  simp only [Nat.cast_add, Nat.cast_sum, sum_add_distrib, Nat.cast_one]
  omega

private lemma emptyEdges : inducedEdges M.Y ∅ = 0 := by
  classical
  rw [inducedEdges,Nat.card_eq_fintype_card,← edgeFinset_card]
  have := (subG M ∅).card_edgeFinset_le_card_choose_two
  simpa using this

private lemma potComplement (q : M.Vert → ℕ) (S A : Finset M.Vert) (ha : A ⊆ S) :
    pot M (dem M S q) A = over M q S - over M q (S \ A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [pot,emptyEdges M]
  | @insert a A ha' ih =>
    obtain ⟨has,hs⟩ := insert_subset_iff.mp ha
    specialize ih hs
    let B := S \ insert a A
    have hn : a ∉ B := by simp [B]
    have hB : S \ A = insert a B := by
      ext v
      by_cases h : v = a <;> simp [B,h,has,ha']
    have hd : (neigh M S a).card = (neigh M A a).card + (neigh M B a).card := by
      have e : neigh M S a = neigh M A a ∪ neigh M B a := by
        ext v
        simp only [neigh,mem_filter,mem_union,B,mem_sdiff,mem_insert]
        by_cases h : v ∈ A
        · simp [h,hs h]
        by_cases e : v = a <;> simp [h,e]
      rw [e,card_union_of_disjoint]
      exact disjoint_left.mpr fun v hv hv' =>
        (mem_sdiff.mp (mem_filter.mp hv').1).2 (mem_insert_of_mem (mem_filter.mp hv).1)
    rw [hB] at ih
    have he : over M q (insert a B) = over M q B + (neigh M B a).card + q a - 6 := by
      unfold over
      rw [edgeInsert _ _ _ hn, sum_insert hn, card_insert_of_notMem hn]
      push_cast
      omega
    unfold pot at *
    rw [sum_insert ha',card_insert_of_notMem ha',edgeInsert _ _ _ ha']
    unfold dem at *
    change _ = _ - over M q B
    omega

private lemma potFull (q : M.Vert → ℕ) (S : Finset M.Vert) :
    pot M (dem M S q) S = over M q S := by
  rw [potComplement _ _ _ _ Subset.rfl, sdiff_self]
  simp [over,emptyEdges M]

private lemma demDegree (q : M.Vert → ℕ) (S : Finset M.Vert) (v : (S : Set M.Vert)) :
    (deg (subG M S) v : ℤ) + q v.val - 10 = dem M S q v.val := by
  rw [subG,degSub]; rfl

private lemma demMono (q : M.Vert → ℕ) {S T : Finset M.Vert} (h : S ⊆ T) (v : M.Vert) :
    dem M S q v ≤ dem M T q v := by
  have hc : (neigh M S v).card ≤ (neigh M T v).card := card_le_card (filter_subset_filter _ h)
  unfold dem
  omega

private lemma degLoss (q : M.Vert → ℕ) (S : Finset M.Vert)
    (hd : ∀ v ∈ S, dem M S q v ≤ (deg D v.val : ℤ) - 10) (v : (S : Set M.Vert)) :
    q v.val + deg (subG M S) v ≤ deg D v.val.val := by
  have hh := hd v.val v.property
  rw [← demDegree M q S v] at hh
  have h : M.load v.val + deg M.Y v.val ≤ deg D v.val.val := M.load_le_deg_loss _
  omega

private lemma floorR (R : ProperChargedRestriction M) (q : M.Vert → ℕ)
    (eq : ∀ v : R.FVert, R.charge v = q v.val) (A : Finset M.Vert) (ha : A ⊆ R.fVerts) :
    (A.card = 2 → 9 ≤ pot M (dem M R.fVerts q) A) ∧
    (3 ≤ A.card → 12 ≤ pot M (dem M R.fVerts q) A) := by
  classical
  let W : Finset R.FVert := univ.filter fun v => v.val ∈ A
  let e := flatSub M R.fVerts W A (by
    intro v
    constructor
    · exact fun h => ⟨⟨v,ha h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · rintro ⟨a,hw,rfl⟩; exact (mem_filter.mp hw).2)
  have hc : W.card = A.card := by
    simpa using Fintype.card_congr e.toEquiv
  have he : inducedEdges R.F W = inducedEdges M.Y A := Nat.card_congr e.mapEdgeSet
  have hs : ∑ v ∈ W, R.cDemand v = ∑ v ∈ A, dem M R.fVerts q v := by
    refine sum_bij' (fun v _ => v.val) (fun v hv => ⟨v,ha hv⟩)
      (fun v hv => (mem_filter.mp hv).2) (fun v hv => mem_filter.mpr ⟨mem_univ _,hv⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro v _
    unfold ProperChargedRestriction.cDemand
    rw [eq]
    exact demDegree M q _ v
  have hp : R.piPot W = pot M (dem M R.fVerts q) A := by
    unfold ProperChargedRestriction.piPot pot
    rw [he,hc,hs]
  have h := ((master_charged_restriction_floor M).2 R).2.1 W
  rw [hp,hc] at h
  exact ⟨h.2.1,h.2.2.1⟩
private def NoPay (S : Finset M.Vert) (d : M.Vert → ℤ) :=
  ∀ A : Finset ↥S, ¬ PaysDemands (subG M S) A (fun v => d v.val)

private lemma noPaySub {S T : Finset M.Vert} {d : M.Vert → ℤ}
    (hn : NoPay M S d) (ht : T ⊆ S) : NoPay M T d := by
  classical
  let f : ↥T ↪ ↥S := ⟨fun u => ⟨u.1,ht u.2⟩,fun _ _ h => Subtype.ext (congrArg (fun a : ↥S => a.val) h)⟩
  intro A hp
  apply hn (A.map f)
  refine ⟨hp.1.map,fun ω => ?_⟩
  let e : ((subG M T).induce (A : Set ↥T)) ≃g
      ((subG M S).induce (A.map f : Set ↥S)) :=
    { Equiv.ofBijective (fun a => (⟨f a.1, mem_map.mpr ⟨_,a.2,rfl⟩⟩ : ↥(A.map f)))
        ⟨fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)), fun a => by
          obtain ⟨b,hb,he⟩ := mem_map.mp a.property
          exact ⟨⟨b,hb⟩,Subtype.ext he⟩⟩ with
      map_rel_iff' := Iff.rfl }
  obtain ⟨o,ho⟩ := polyIso e.symm ω
  obtain ⟨t,h,ht'⟩ := hp.2 o
  refine ⟨t.mapDomain e,?_,?_⟩
  · erw [ho] at h
    have he : rename e (rename e.symm (graphPolynomial _ ω)) = graphPolynomial _ ω := by
      rw [rename_rename,show (⇑e ∘ ⇑e.symm) = id by funext x; exact e.apply_symm_apply x,rename_id]; rfl
    erw [← he,coeff_rename_mapDomain _ e.injective]
    exact h
  · intro a
    obtain ⟨b,rfl⟩ := e.surjective a
    rw [Finsupp.mapDomain_apply_of_injective e.injective]
    exact ht' b

/-- A charged restriction with both charge and demand functions on the ambient vertices.
Only their values on `S` enter the hypotheses. -/
private structure Patch (S : Finset M.Vert) (q : M.Vert → ℕ) (d : M.Vert → ℤ) : Prop where
  small : S.card < M.verts.card
  cap : ∀ v ∈ S, q v ≤ 10
  bound : ∀ v ∈ S, d v ≤ (deg D v.val : ℤ) - 10
  pos : ∀ v ∈ S, 1 ≤ d v
  eq : ∀ v ∈ S, dem M S q v = d v
  np : NoPay M S d

-- Retain the entire nonpaying restriction so that later arguments can use
-- both the positive demands and the induced subgraph on its vertices.
private lemma minimalFailure (S : Finset M.Vert) (q : M.Vert → ℕ)
    (hs : S.card < M.verts.card) (hq : ∀ v ∈ S, q v ≤ 10)
    (hd : ∀ v ∈ S, dem M S q v ≤ (deg D v.val : ℤ) - 10) (hf : failsOn M S q) :
    ∃ Z ⊆ S, Z.Nonempty ∧ Patch M Z q (dem M Z q) := by
  classical
  let L := S.powerset.filter (fun Z => failsOn M Z q)
  obtain ⟨Z,hZ,hmin⟩ := exists_min_image L Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hf⟩⟩
  obtain ⟨hz,hf'⟩ := mem_filter.mp hZ
  have hz' := mem_powerset.mp hz
  let a : ↥Z → ℕ := fun u => 10 - q u.1
  have hsub (U : Finset (Z : Set M.Vert)) (hu : U.card < Fintype.card (Z : Set M.Vert)) :
      GraphCapSurvivesInt ((subG M Z).induce (U : Set _)) (fun u => (a u.1 : ℤ)) := by
    apply survives_of_not_fail
    intro h
    let W := U.map ⟨Subtype.val,Subtype.val_injective⟩
    have hw : W ⊆ S := by
      intro v hv
      obtain ⟨w,_,rfl⟩ := mem_map.mp hv
      exact hz' w.property
    let e := flatSub M Z U W (fun _ => mem_map)
    have hfw : failsOn M W q := failIso e _ _ (fun _ => rfl) h
    have hle := hmin W (mem_filter.mpr ⟨mem_powerset.mpr hw,hfw⟩)
    change U.card < Fintype.card ↥Z at hu
    rw [Fintype.card_coe] at hu
    rw [show W.card = U.card from card_map _] at hle
    omega
  have ht := (reciprocal_reversal_and_cut_gluing (subG M Z)).2.2.1 a ⟨hf',hsub⟩
  have he : (fun v => (deg (subG M Z) v : ℤ) - a v) =
      (fun v => (deg (subG M Z) v : ℤ) + q v.val - 10) := by
    funext v
    have := (hq v.val (hz' v.property))
    unfold a
    omega
  rw [he] at ht
  let R : ProperChargedRestriction M := {
    fVerts := Z
    proper := lt_of_le_of_lt (card_le_card hz') hs
    charge := fun v => q v.val
    charge_le_ten := fun v => (hq v.val (hz' v.property))
    charge_le_deg_loss := degLoss M q Z (fun v hv =>
      le_trans (demMono M q hz' v) (hd v (hz' hv)))
    pos_demands := fun v => (congrFun he v) ▸ ht.1 v
    nonpaying := ht.2 }
  have hn : Z.Nonempty := by
    by_contra h
    have hz0 := not_nonempty_iff_eq_empty.mp h
    subst Z
    have hE : IsEmpty (subG M ∅).edgeSet := by
      constructor
      intro e
      exact notMem_empty _ ((anyOrient _).chooseDart e).fst.property
    have hh := hf' (anyOrient _) 0 (by simp)
    simp [graphPolynomial] at hh
  refine ⟨Z,hz',hn,R.proper,fun v hv => hq v (hz' hv),fun v hv =>
    le_trans (demMono M q hz' v) (hd v (hz' hv)),?_,fun _ _ => rfl,?_⟩
  · intro v hv
    rw [← demDegree M q Z ⟨v,hv⟩]
    exact R.pos_demands ⟨v,hv⟩
  · unfold NoPay
    erw [show (fun v : ↥Z => dem M Z q v.val) =
      (fun v => (deg (subG M Z) v : ℤ) + q v.val - 10) from
      funext fun v => (demDegree M q Z v).symm]
    exact R.nonpaying

variable {M} {S : Finset M.Vert} {q : M.Vert → ℕ} {d : M.Vert → ℤ}

private noncomputable def Patch.restrict (p : Patch M S q d) : ProperChargedRestriction M where
  fVerts := S
  proper := p.small
  charge := fun v => q v.1
  charge_le_ten := fun v => p.cap _ v.2
  charge_le_deg_loss := degLoss M q S (fun v h => (p.eq v h).le.trans (p.bound v h))
  pos_demands := fun v => by
    change 1 ≤ (deg (subG M S) v : ℤ) + q v.val - 10
    rw [demDegree, p.eq _ v.2]
    exact p.pos _ v.2
  nonpaying := by
    have he : (fun v : ↥S => (deg (subG M S) v : ℤ) + q v.val - 10) =
        (fun v => d v.val) := funext fun v => (demDegree M q S v).trans (p.eq _ v.2)
    exact he.symm ▸ (show ∀ U : Finset ↥S, ¬ PaysDemands (subG M S) U (fun v => d v.val)
      from p.np)

private lemma Patch.fail (p : Patch M S q d) (hs : S.Nonempty) : failsOn M S q := by
  obtain ⟨x,hx⟩ := hs
  apply (reciprocal_reversal_and_cut_gluing (subG M S)).2.2.2 ⟨⟨x,hx⟩⟩
  have h : (fun v : ↥S => (deg (subG M S) v : ℤ) - ((10 - q v.1 : ℕ) : ℤ)) =
      (fun v => d v.val) := by
    funext v
    have := p.cap _ v.property
    rw [← p.eq _ v.property, ← demDegree M q S v]
    omega
  erw [h]
  exact p.np

private lemma Patch.potEq (p : Patch M S q d) (A : Finset M.Vert) (ha : A ⊆ S) :
    pot M d A = over M q S - over M q (S \ A) := by
  rw [← potComplement M q S A ha]
  unfold pot
  rw [sum_congr (s₁ := A) (f := dem M S q) (g := d) rfl (fun v h => p.eq v (ha h))]

private lemma Patch.floor (p : Patch M S q d) (A : Finset M.Vert) (ha : A ⊆ S) :
    (A.card = 2 → 9 ≤ pot M d A) ∧ (3 ≤ A.card → 12 ≤ pot M d A) := by
  rw [p.potEq A ha, ← potComplement M q S A ha]
  exact floorR M p.restrict q (fun _ => rfl) A ha

private lemma Patch.total (p : Patch M S q d) : pot M d S = over M q S := by
  rw [p.potEq S Subset.rfl, ← potComplement M q S S Subset.rfl, potFull]

-- With the stronger charge ceiling a minimal failure has at least three
-- vertices, so the potential floor applies to the whole subset.
private lemma witness (M : LoadedMinFailure D) (S : Finset M.Vert) (q : M.Vert → ℕ)
    (hs : S.card < M.verts.card) (hq : ∀ v ∈ S, q v ≤ 10 ∧ (1 ≤ dem M S q v → q v ≤ 9))
    (hd : ∀ v ∈ S, dem M S q v ≤ (deg D v.val : ℤ) - 10) (hf : failsOn M S q) :
    ∃ Z ⊆ S, 3 ≤ Z.card ∧ 12 ≤ over M q Z ∧ (∀ v ∈ Z, 1 ≤ dem M Z q v) ∧ Patch M Z q (dem M Z q) := by
  obtain ⟨Z,hz',⟨u,hu⟩,p⟩ := minimalFailure M S q hs (fun v hv => (hq v hv).1) hd hf
  have hp := p.pos u hu
  have hc : 3 ≤ Z.card := by
    have he : neigh M Z u ⊆ Z.erase u := by
      intro v hv
      exact mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
    have hh := card_le_card he
    rw [card_erase_of_mem hu] at hh
    have := (hq u (hz' hu)).2 (hp.trans (demMono M q hz' u))
    change 1 ≤ dem M Z q u at hp
    unfold dem at hp
    omega
  refine ⟨Z,hz',hc,?_,p.pos,p⟩
  rw [← potFull]
  exact (p.floor Z Subset.rfl).2 hc

private lemma deleteOne (hf : failsOn M S q) (hc : ∀ v ∈ S, q v ≤ 10)
    (r : M.Vert) (hr : r ∈ S) (K : Finset M.Vert) (_hk : K ⊆ S)
    (ht : M.Y.IsClique (K : Set M.Vert))
    (he : ∀ v ∈ K, M.Y.Adj r v ∧ q r < q v)
    (hb : ∀ v ∈ S.erase r, boost M q r v ≤ 10) :
    failsOn M (S.erase r) (fun v => boost M q r v - if v ∈ K then 1 else 0) := by
  classical
  let a : ↥S := ⟨r,hr⟩
  let W := univ.filter (fun u : ↥S => u.val ∈ K)
  have hw (u : ↥S) : u ∈ W ↔ u.val ∈ K := by simp [W]
  have hg := (master_short_token_and_clique_release M).1 S (fun v => 10 - q v.1) a W hf
    (fun h => (he _ ((hw _).mp h)).1.ne rfl)
    (fun u hu v hv hne => ht ((hw u).mp hu) ((hw v).mp hv) (fun h => hne (Subtype.ext h)))
    (fun u hu => by
      obtain ⟨h1,h2⟩ := he _ ((hw u).mp hu)
      have h3 := hc _ u.property
      exact ⟨h1,show 10 - q u.val < 10 - q r by omega⟩)
  let e := flatSub M S {w | w ≠ a} (S.erase r) (by
    intro v
    constructor
    · intro h
      obtain ⟨hne,hm⟩ := mem_erase.mp h
      exact ⟨⟨v,hm⟩,fun e => hne (congrArg Subtype.val e),rfl⟩
    · rintro ⟨v,hn,rfl⟩
      exact mem_erase.mpr ⟨fun h => hn (Subtype.ext h),v.property⟩)
  refine failIso e (fun w => 10 - (boost M q r w.val.val -
    if w.val.val ∈ K then 1 else 0)) _ (fun _ => rfl) (fail_of_int _ _ ?_ hg)
  intro w
  have h := hc w.val.val w.val.property
  have hh := hb w.val.val (mem_erase.mpr ⟨fun e => w.property (Subtype.ext e),w.val.property⟩)
  unfold boost at hh
  have ha : (subG M S).Adj a w.val ↔ M.Y.Adj r w.val.val := Iff.rfl
  simp only [hw,ha,boost]
  by_cases hk' : w.val.val ∈ K
  · simp [hk',(he _ hk').1]
  · simp only [hk',not_false_eq_true,and_true,↓reduceIte]
    split_ifs at hh ⊢ <;> omega

private lemma cascade (hf : failsOn M S q) (hc : ∀ v ∈ S, q v ≤ 10)
    (U : Finset M.Vert) (hu : U ⊆ S) (ht : (subG M U).Connected)
    (hd : ∀ u ∈ U, dem M S q u ≤ 1)
    (hr : ∃ u ∈ U, dem M S q u ≤ 0) :
    failsOn M (S \ U) q := by
  classical
  let W := univ.filter fun u : ↥S => u.val ∈ U
  have hw (u : ↥S) : u ∈ W ↔ u.val ∈ U := by simp [W]
  obtain ⟨r,hr,er⟩ := hr
  let a : ↥S := ⟨r,hu hr⟩
  have ha : a ∈ W := (hw a).mpr hr
  have conn : ((subG M S).induce (W : Set ↥S)).Connected := by
    let e := flatSub M S W U (by
      intro v
      constructor
      · exact fun h => ⟨⟨v,hu h⟩,(hw _).mpr h,rfl⟩
      · rintro ⟨w,h,rfl⟩; exact (hw _).mp h)
    exact e.connected_iff.mpr ht
  have he (v : ↥S) : (deg (subG M S) v : ℤ) - ((10 - q v.val : ℕ) : ℤ) =
      dem M S q v.val := by
    have := hc _ v.property
    rw [← demDegree M q S v]
    omega
  have hg := (master_charged_restriction_floor M).1 S (fun v => 10 - q v.1) W hf
    ⟨a,ha⟩ conn (fun v hv => (he v).le.trans (hd _ ((hw v).mp hv)))
    ⟨a,ha,(he a).le.trans er⟩
  let e := flatSub M S (W : Set ↥S)ᶜ (S \ U) (by
    intro v
    constructor
    · intro h
      obtain ⟨hm,hn⟩ := mem_sdiff.mp h
      exact ⟨⟨v,hm⟩,fun h => hn ((hw _).mp h),rfl⟩
    · rintro ⟨v,hn,rfl⟩
      exact mem_sdiff.mpr ⟨v.property, fun h => hn ((hw _).mpr h)⟩)
  exact failIso e _ _ (fun _ => rfl) hg

private lemma demErase {r : M.Vert} (hr : r ∈ S) (v : M.Vert) :
    dem M (S.erase r) (boost M q r) v = dem M S q v := by
  classical
  have h := neighInsert M (S.erase r) v r (notMem_erase _ _)
  rw [insert_erase hr] at h
  unfold dem boost
  rw [h]
  split_ifs <;> omega

private lemma overErase {r : M.Vert} (hr : r ∈ S) :
    over M (boost M q r) (S.erase r) = over M q S + 6 - q r := by
  have h := overInsert M q (S.erase r) r (notMem_erase _ _)
  rw [insert_erase hr] at h
  omega

end

section
variable {A : Type*} [Fintype A]

/-! ### Merging a nonadjacent pair

Convert the simple graph polynomial to the multigraph convention, suppress one
duplicate spoke at the chosen triangle vertex, and extract the constant term at
the merged vertex. This gives the pair deletion even when both marks carry charge. -/

private noncomputable def simpleMulti (G : SimpleGraph A) : MultiGraph A where
  mult u v := if G.Adj u v then 1 else 0
  symm u v := by rw [adj_comm]
  loopless v := by simp

private lemma multiPoly (G : SimpleGraph A) (r : A → A → Prop)
    (hr : ∀ u v : A, u ≠ v → (r u v ↔ ¬ r v u)) :
    ∃ ω : EdgeOrientation G, graphPolynomial G ω =
      ∏ p : {z : A × A // z.1 ≠ z.2 ∧ r z.1 z.2},
        (X p.1.1 - X p.1.2) ^ (simpleMulti G).mult p.1.1 p.1.2 := by
  classical
  let P := {z : A × A // z.1 ≠ z.2 ∧ r z.1 z.2}
  let R := {p : P // G.Adj p.1.1 p.1.2}
  let f : R → G.edgeSet := fun p => ⟨s(p.1.1.1,p.1.1.2),p.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨⟨u,v⟩,hn,hu⟩,h⟩ ⟨⟨⟨w,z⟩,hm,hw⟩,g⟩ he
      have he' : s(u,v) = s(w,z) := congrArg Subtype.val he
      rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact ((hr _ _ hn).mp hu hw).elim
    · rintro ⟨e,he⟩
      induction e using Sym2.ind with
      | _ u v =>
        change G.Adj u v at he
        by_cases h : r u v
        · exact ⟨⟨⟨(u,v),he.ne,h⟩,he⟩,rfl⟩
        · exact ⟨⟨⟨(v,u),he.ne.symm,(hr _ _ he.ne.symm).mpr h⟩,he.symm⟩,
            Subtype.ext (Sym2.eq_swap ..)⟩
  let e := Equiv.ofBijective f hf
  let ω : EdgeOrientation G := {
    chooseDart := fun a => ⟨(e.symm a).1.1,(e.symm a).2⟩
    edge_eq := fun a => congrArg Subtype.val (e.apply_symm_apply a) }
  refine ⟨ω,?_⟩
  rw [graphPolynomial,← Equiv.prod_comp e]
  simp only [ω,Equiv.symm_apply_apply,simpleMulti]
  rw [← prod_subtype (univ.filter fun p : P => G.Adj p.1.1 p.1.2)
    (p := fun p : P => G.Adj p.1.1 p.1.2) (by simp)
    (fun p => (X p.1.1 - X p.1.2 : MvPolynomial A ℚ)),prod_filter]
  refine prod_congr rfl fun p _ => ?_
  split_ifs <;> simp_all only [pow_one,pow_zero]

private lemma toMulti (G : SimpleGraph A) (a : A → ℕ) (h : GraphCapFails G a) :
    multiGraphCapFails (simpleMulti G) (fun u => (a u : ℤ)) := by
  intro r hr
  obtain ⟨o,ho⟩ := multiPoly G r hr
  rw [← ho]
  exact Or.inr fun t ht => h o t (fun v => Int.ofNat_le.mp (ht v))

private lemma fromMulti (G : SimpleGraph A) (a : A → ℕ)
    (h : multiGraphCapFails (simpleMulti G) (fun u => (a u : ℤ))) : GraphCapFails G a := by
  classical
  let _ := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have hr (u v : A) (hn : u ≠ v) : u < v ↔ ¬ v < u := by
    rw [not_lt,lt_iff_le_and_ne]; simp [hn]
  obtain ⟨o,ho⟩ := multiPoly G (· < ·) hr
  have hh := h (· < ·) hr
  rw [← ho] at hh
  intro ω t ht
  obtain ⟨ε,he,hw⟩ := capFails_iff_coeff_zero.1 G o ω
  rcases hh with ⟨v,hv⟩|hh
  · change (a v : ℤ) < 0 at hv; omega
  · have hz := hh t (fun v => Int.ofNat_le.mpr (ht v))
    rw [hw]
    rcases he with rfl|rfl <;> simp [hz]

private lemma extractHub (G : MultiGraph A) (a : A → ℕ)
    (h : multiGraphCapFails G (fun u => (a u : ℤ))) (z : A)
    (J : SimpleGraph {v : A // v ≠ z}) (b : {v : A // v ≠ z} → ℕ)
    (he : ∀ u v : {v : A // v ≠ z}, G.mult u.val v.val = (simpleMulti J).mult u v)
    (hc : ∀ v : {v : A // v ≠ z}, b v + G.mult z v.val = a v.val) :
    GraphCapFails J b := by
  classical
  have h' := clique_merge_and_cyclic_omissions.2.1 G a z ∅ h (notMem_empty _)
    (by simp) (Or.inl (by simp))
  let g : MultiGraph {v : A // v ≠ z} := {
    mult := fun u v => G.mult u.1 v.1
    symm := fun u v => G.symm _ _
    loopless := fun u => G.loopless _ }
  have eg : g = simpleMulti J := by
    cases hh : simpleMulti J with
    | mk m s l =>
      have em := funext fun u => funext (he u)
      rw [hh] at em
      change (fun u v : {v : A // v ≠ z} => G.mult u.val v.val) = m at em
      subst m
      rfl
  apply fromMulti
  rw [← eg]
  change multiGraphCapFails g (fun v => (a v.1 : ℤ) - if v.1 ∈ (∅ : Finset A)
    then ((G.mult z v.1 - 1 : ℕ) : ℤ) else (G.mult z v.1 : ℤ)) at h'
  convert h' using 1
  funext v
  simp only [notMem_empty,↓reduceIte]
  have := hc v
  omega

private lemma mergedSimple (G : SimpleGraph A) (a : A → ℕ) (h : GraphCapFails G a)
    (r s u : A) (hrs : r ≠ s) (hn : ¬ G.Adj r s) (hr : G.Adj r u) (hs : G.Adj s u)
    (hl : a u ≤ a r + a s) :
    let B := {v : A // v ≠ r}
    let z : B := ⟨s,hrs.symm⟩
    let C := {v : B // v ≠ z}
    ∀ b : C → ℕ, (∀ v, b v +
      ((if G.Adj r v.val.val then 1 else 0) + (if G.Adj s v.val.val then 1 else 0) -
        (if v.val.val = u then 1 else 0)) = a v.val.val) →
    GraphCapFails ((G.induce {v | v ≠ r}).induce {v | v ≠ z}) b := by
  classical
  intro B z C b hb
  let L := max (max (a r) (a s)) (({u} : Finset A).sup a)
  have hL : L ≤ a r + a s := by simp [L,hl]
  have h' := clique_merge_and_cyclic_omissions.1 (simpleMulti G) a r s {u}
    (toMulti G a h) hrs (by simp [simpleMulti,hn]) (by simp [hr.ne]) (by simp [hs.ne])
    (by simp [simpleMulti,hr,hs]) hL
  let a' : B → ℕ := fun v => if v.1 = s then a r + a s - L else a v.1
  have ea : (fun v : B => if v.val = s then ((a r + a s - L : ℕ) : ℤ) else (a v.val : ℤ)) =
      (fun v => (a' v : ℤ)) := by
    funext v
    unfold a'
    split <;> rfl
  dsimp only at h'
  erw [ea] at h'
  have hub := extractHub (A := B) _ a' h' z
  convert! hub ((G.induce {v | v ≠ r}).induce {v | v ≠ z}) b ?_ ?_ using 1
  · intro v w
    have hv : v.1.1 ≠ s := fun h => v.property (Subtype.ext h)
    have hw : w.1.1 ≠ s := fun h => w.property (Subtype.ext h)
    by_cases e : v.val = w.val
    · have ev : v = w := Subtype.ext e
      subst w
      simp [simpleMulti]
    have hne : ¬(v.1.1 = u ∧ w.1.1 = u) := fun h => e (Subtype.ext (h.1.trans h.2.symm))
    simp [e,hv,hw,hne,simpleMulti]
  · intro v
    have hv : v.1.1 ≠ s := fun h => v.property (Subtype.ext h)
    have he : z ≠ v.val := v.property.symm
    have hz : z.val = s := rfl
    have hh := hb v
    by_cases h : v.val.val = u <;> simp [he,hz,hv,a',simpleMulti,h,hs.ne.symm] at hh ⊢ <;> exact hh

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {S U : Finset M.Vert} {q : M.Vert → ℕ} {d : M.Vert → ℤ} {x r s u : M.Vert}

private lemma pairFail (hf : failsOn M S q) (hc : ∀ v ∈ S, q v ≤ 10)
    (hr : r ∈ S) (hs : s ∈ S) (hu : u ∈ S)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hr' : M.Y.Adj r u) (hs' : M.Y.Adj s u)
    (hl : q r + q s ≤ 10 + q u)
    (hb : ∀ v ∈ (S.erase r).erase s, boost M (boost M q r) s v ≤ 10) :
    failsOn M ((S.erase r).erase s)
      (fun v => boost M (boost M q r) s v - if v = u then 1 else 0) := by
  classical
  let a : ↥S := ⟨r,hr⟩
  let b : ↥S := ⟨s,hs⟩
  let c : ↥S := ⟨u,hu⟩
  have hab : a ≠ b := fun e => hrs (congrArg Subtype.val e)
  let B := {v : ↥S // v ≠ a}
  let z : B := ⟨b,hab.symm⟩
  let C := {v : B // v ≠ z}
  let g := ((subG M S).induce {v | v ≠ a}).induce {v | v ≠ z}
  let f : C → M.Vert := fun v => v.val.val.val
  let e := flatIso M g ((S.erase r).erase s) f
    (Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    (fun _ _ => Iff.rfl) (by
      intro v
      constructor
      · intro hv
        obtain ⟨hvs,hv⟩ := mem_erase.mp hv
        obtain ⟨hvr,hv⟩ := mem_erase.mp hv
        let w : B := ⟨⟨v,hv⟩,fun e => hvr (congrArg Subtype.val e)⟩
        exact ⟨⟨w,fun e => hvs (congrArg (fun t : B => t.val.val) e)⟩,rfl⟩
      · rintro ⟨v,rfl⟩
        exact mem_erase.mpr ⟨fun h => v.property (Subtype.ext (Subtype.ext h)),
          mem_erase.mpr ⟨fun h => v.val.property (Subtype.ext h),v.val.val.property⟩⟩)
  let Q := fun v => boost M (boost M q r) s v - if v = u then 1 else 0
  have hcu := hc u hu
  have h := mergedSimple (subG M S) (fun v => 10 - q v.val) hf a b c hab hn hr' hs'
    (show 10 - q u ≤ 10 - q r + (10 - q s) by omega) (fun v => 10 - Q (f v)) (by
      intro v
      have hv := hc (f v) v.val.val.property
      have hh := hb (f v) (e v).property
      unfold boost at hh
      have he : v.val.val = c ↔ f v = u := Subtype.ext_iff
      have h1 : (subG M S).Adj a v.val.val ↔ M.Y.Adj r (f v) := Iff.rfl
      have h2 : (subG M S).Adj b v.val.val ↔ M.Y.Adj s (f v) := Iff.rfl
      simp only [he,h1,h2,Q,boost]
      change _ = 10 - q (f v)
      by_cases hv' : f v = u
      · simp [hv',hr',hs'] at hh ⊢
        have := hc u hu
        omega
      · simp only [hv',↓reduceIte]
        split_ifs at hh ⊢ <;> omega)
  refine failIso e (fun v => 10 - Q (f v)) _ (fun _ => rfl) ?_
  convert! h using 1

private lemma patchH (p : Patch M S q d) : p.restrict.H = over M q S := by
  unfold ProperChargedRestriction.H over
  rw [← sum_attach S (fun v => (q v : ℤ))]
  rfl

private lemma overAll (M : LoadedMinFailure D) :
    over M M.load univ = M.excess := by
  let e : subG M univ ≃g M.Y :=
    { Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun v => ⟨⟨v,mem_univ _⟩,rfl⟩⟩ with
      map_rel_iff' := Iff.rfl }
  have h : inducedEdges M.Y univ = numEdges M.Y := Nat.card_congr e.mapEdgeSet
  unfold over LoadedMinFailure.excess
  rw [sizeUniv,h]

private lemma failAll (M : LoadedMinFailure D) : failsOn M univ M.load := by
  let e := flatIso M M.Y univ id Function.injective_id (fun _ _ => Iff.rfl) (by simp)
  exact failIso e _ _ (fun _ => rfl) M.fails_loaded_caps

variable {T B : Finset M.Vert} {b : M.Vert → ℕ} {v y t : M.Vert}

private lemma potInsert (d : M.Vert → ℤ) (hv : v ∉ S) :
    pot M d (insert v S) = pot M d S + 4 + d v - (neigh M S v).card := by
  unfold pot
  rw [edgeInsert _ _ _ hv,card_insert_of_notMem hv,sum_insert hv]
  omega

private lemma potErase (p : Patch M S q d) (hv : v ∈ S) :
    pot M d (S.erase v) = pot M d S + 6 - q v := by
  have h := potInsert (M := M) d (notMem_erase v S)
  have e := neighInsert M (S.erase v) v v (notMem_erase v S)
  rw [insert_erase hv] at h e
  have hd := p.eq v hv
  simp at e
  unfold dem at hd
  omega

private lemma diffNeigh (M : LoadedMinFailure D) {S U : Finset M.Vert}
    (h : U ⊆ S) (v : M.Vert) :
    (neigh M (S \ U) v).card + (neigh M U v).card = (neigh M S v).card := by
  have e : neigh M (S \ U) v = neigh M S v \ neigh M U v := by
    ext; simp only [neigh,mem_filter,mem_sdiff]; tauto
  rw [e,card_sdiff_add_card_eq_card (filter_subset_filter _ h)]

private lemma shrink (p : Patch M S q d) (h : T ⊆ S)
    (hc : ∀ v ∈ T, pot M d T - 4 ≤ pot M d (T.erase v)) :
    ∃ b, Patch M T b d ∧ ∀ v ∈ T, q v ≤ b v := by
  let b := fun v => q v + ((neigh M S v).card - (neigh M T v).card)
  have eq (v) (hv : v ∈ T) : dem M T b v = d v := by
    have := p.eq v (h hv)
    have hl := card_le_card (filter_subset_filter (M.Y.Adj v) h)
    unfold dem neigh at *
    unfold b neigh
    omega
  refine ⟨b,⟨lt_of_le_of_lt (card_le_card h) p.small,?_,fun v hv => p.bound v (h hv),
    fun v hv => p.pos v (h hv),eq,noPaySub M p.np h⟩,fun v _ => Nat.le_add_right _ _⟩
  intro v hv
  have h1 := potInsert (M := M) d (notMem_erase v T)
  have h2 := neighInsert M (T.erase v) v v (notMem_erase v T)
  rw [insert_erase hv] at h1 h2
  have hd := eq v hv
  have := hc v hv
  unfold dem at hd
  omega

private lemma shrinkSmall (p : Patch M S q d) (h : T ⊆ S)
    (hc : 4 ≤ T.card) (he : pot M d T ≤ 16) :
    ∃ b, Patch M T b d ∧ ∀ v ∈ T, q v ≤ b v := by
  apply shrink p h
  intro v hv
  have := (p.floor _ ((erase_subset v T).trans h)).2 (by rw [card_erase_of_mem hv]; omega)
  omega

private structure Block (M : LoadedMinFailure D) (d : M.Vert → ℤ)
    (U : Finset M.Vert) : Prop where
  conn : (subG M U).Connected
  size : 2 ≤ U.card
  one : ∀ v ∈ U, d v = 1

private lemma Block.deg (c : Block M d U) (hv : v ∈ U) :
    1 ≤ (neigh M U v).card := by
  have : Nontrivial ↥U := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_coe]; exact c.size)
  obtain ⟨w,e⟩ := c.conn.preconnected.exists_adj_of_nontrivial (⟨v,hv⟩ : ↥U)
  exact card_pos.mpr ⟨w.1,mem_filter.mpr ⟨w.2,e⟩⟩

private lemma Block.cap (c : Block M d U) (h : U ⊆ T)
    (eq : ∀ v ∈ T, dem M T b v = d v) (hv : v ∈ U) : b v ≤ 10 := by
  have hd := eq v (h hv)
  rw [c.one v hv] at hd
  have hl := (c.deg hv).trans (card_le_card (filter_subset_filter _ h))
  change 1 ≤ (neigh M T v).card at hl
  unfold dem at hd
  omega

private lemma afterRelease (p : Patch M S q d) (c : Block M d U)
    (h : U ⊆ T) (hs : T ⊆ S) (eq : ∀ v ∈ T, dem M T b v = d v)
    (cap : ∀ v ∈ T, v ∉ U → b v ≤ 9 ∨ d v ≤ (neigh M U v).card)
    (hu : u ∈ U) (hb : 1 ≤ b u)
    (hf : failsOn M T (fun v => b v - if v = u then 1 else 0)) :
    ∃ A ⊆ T, U ⊆ A ∧ pot M d A ≤ over M b T - 12 ∧
      ∀ w ∈ T, d w ≤ (neigh M U w).card → w ∈ A := by
  classical
  let a := fun v => b v - if v = u then 1 else 0
  have ha (v) (hv : v ∈ T) : a v ≤ 10 := by
    apply (Nat.sub_le _ _).trans
    by_cases e : v ∈ U
    · exact c.cap h eq e
    · rcases cap v hv e with h1|h1
      · omega
      have hd := eq v hv
      have ht := diffNeigh M h v
      unfold dem at hd
      omega
  have hh : failsOn M (T \ U) a := by
    apply cascade hf ha U h c.conn
    · intro v hv
      have he := eq v (h hv)
      rw [c.one v hv] at he
      simp only [dem] at he ⊢
      omega
    · refine ⟨u,hu,?_⟩
      have he := eq u (h hu)
      rw [c.one u hu] at he
      simp only [dem,↓reduceIte] at he ⊢
      omega
  have he (v) (hv : v ∈ T \ U) : a v = b v := by
    have e : v ≠ u := fun e => (mem_sdiff.mp hv).2 (e.symm ▸ hu)
    simp [a,e]
  have hd (v) (hv : v ∈ T \ U) :
      dem M (T \ U) a v = d v - (neigh M U v).card := by
    have e := eq v (mem_sdiff.mp hv).1
    have hl := diffNeigh M h v
    unfold dem at *
    rw [he v hv]
    omega
  have hw (v) (hv : v ∈ T \ U) := mem_sdiff.mp hv
  obtain ⟨Z,hz,_,h12,hpos,_⟩ := witness M (T \ U) a
    (lt_of_le_of_lt (card_le_card (sdiff_subset.trans hs)) p.small)
    (fun v hv => ⟨ha v (hw v hv).1,fun hpos => by
      rw [he v hv]
      rw [hd v hv] at hpos
      exact (cap v (hw v hv).1 (hw v hv).2).resolve_right (by omega)⟩)
    (fun v hv => by rw [hd v hv]; have := p.bound v (hs (hw v hv).1); omega) hh
  have hz' := hz.trans (show T \ U ⊆ T from sdiff_subset)
  have h1 := potComplement M b T (T \ Z) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hz'] at h1
  have h2 : pot M (dem M T b) (T \ Z) = pot M d (T \ Z) := by
    unfold pot
    rw [sum_congr (s₁ := T \ Z) (f := dem M T b) (g := d) rfl
      (fun v hv => eq v (mem_sdiff.mp hv).1)]
  have h3 : over M a Z = over M b Z := by
    unfold over
    rw [sum_congr (s₁ := Z) (f := fun v => (a v : ℤ)) (g := fun v => (b v : ℤ)) rfl
      (fun v hv => by rw [he v (hz hv)])]
  refine ⟨T \ Z,sdiff_subset,fun v hv => mem_sdiff.mpr ⟨h hv,fun e => (hw v (hz e)).2 hv⟩,
    by omega,fun v hv hle => mem_sdiff.mpr ⟨hv,?_⟩⟩
  intro e
  have hp := hpos v e
  have hl := demMono M a hz v
  rw [hd v (hz e)] at hl
  omega

private lemma avoid (h : U ⊆ S) (hr : r ∉ U) : U ⊆ S.erase r :=
  fun _ hv => mem_erase.mpr ⟨fun e => hr (e ▸ hv), h hv⟩

private lemma singleTest (p : Patch M S q d) (c : Block M d U) (h : U ⊆ S)
    (hu : u ∈ U) (hr : r ∈ S) (hn : r ∉ U) (e : M.Y.Adj r u)
    (cap : ∀ v ∈ S, v ∉ U → v ≠ r → q v ≤ 8)
    (hlt : q r < q u) :
    ∃ A ⊆ S.erase r, U ⊆ A ∧ pot M d A ≤ pot M d S - 6 - q r := by
  let T := S.erase r
  let b := boost M q r
  have sub := avoid h hn
  have eq (v) (hv : v ∈ T) : dem M T b v = d v := by
    rw [show dem M T b v = dem M S q v from demErase hr v,p.eq v (mem_of_mem_erase hv)]
  have hb (v) (hv : v ∈ T) (hn : v ∉ U) : b v ≤ 9 := by
    have := cap v (mem_of_mem_erase hv) hn (mem_erase.mp hv).1
    unfold b boost
    split_ifs <;> omega
  have hf := deleteOne (p.fail ⟨r,hr⟩) p.cap r hr {u}
    (singleton_subset_iff.mpr (h hu)) (by simp) (by simp [e,hlt])
    (fun v hv => by
      by_cases hm : v ∈ U
      · exact c.cap sub eq hm
      · exact (hb v hv hm).trans (by decide))
  obtain ⟨A,ha,h1,h2,_⟩ := afterRelease p c sub (erase_subset _ _) eq
    (fun v hv hn => Or.inl (hb v hv hn)) hu (by simp [b,boost,e])
    (by simpa only [mem_singleton] using hf)
  have he : over M b T = pot M d S + 6 - q r := by rw [p.total]; exact overErase hr
  dsimp only [T] at he
  exact ⟨A,ha,h1,by omega⟩

private lemma pairTest (p : Patch M S q d) (c : Block M d U) (h : U ⊆ S)
    (hu : u ∈ U) (hr : r ∈ S) (hs : s ∈ S) (hr' : r ∉ U) (hs' : s ∉ U)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (e : M.Y.Adj r u) (f : M.Y.Adj s u)
    (cap : ∀ v ∈ S, v ∉ U → q v ≤ 7 ∨ d v ≤ (neigh M U v).card)
    (hl : q r + q s ≤ 10 + q u) :
    ∃ A ⊆ (S.erase r).erase s, U ⊆ A ∧ pot M d A ≤ pot M d S - q r - q s ∧
      ∀ w ∈ (S.erase r).erase s, d w ≤ (neigh M U w).card → w ∈ A := by
  let T := (S.erase r).erase s
  let b := boost M (boost M q r) s
  have sub := avoid (avoid h hr') hs'
  have hT : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hs0 := mem_erase.mpr ⟨hrs.symm,hs⟩
  have eq (v) (hv : v ∈ T) : dem M T b v = d v := by
    unfold T b
    rw [demErase hs0,demErase hr,p.eq v (hT hv)]
  have hb (v) (hv : v ∈ T) (hn : v ∉ U) : b v ≤ 9 ∨ d v ≤ (neigh M U v).card := by
    refine (cap v (hT hv) hn).imp_left fun h0 => ?_
    unfold b boost
    split_ifs <;> omega
  have hf := pairFail (p.fail ⟨r,hr⟩) p.cap hr hs (h hu) hrs hn e f hl (by
    intro v hv
    by_cases hm : v ∈ U
    · exact c.cap sub eq hm
    change b v ≤ 10
    have h1 := eq v hv
    have h2 := diffNeigh M sub v
    have h3 := hb v hv hm
    unfold dem at h1
    dsimp only [T] at h1
    omega)
  obtain ⟨A,ha,h1,h2,h3⟩ := afterRelease p c sub hT eq hb hu (by simp [b,boost,e,f]) hf
  have he : over M b T = pot M d S + 12 - q r - q s := by
    unfold b T
    rw [overErase hs0,overErase hr,p.total,show boost M q r s = q s by simp [boost,hn]]
    omega
  dsimp only [T] at he
  exact ⟨A,ha,h1,by omega,h3⟩

private theorem clique_edges {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset V) (hc : G.IsClique (C : Set V)) :
    inducedEdges G C = C.card.choose 2 := by
  have he : G.induce (C : Set V) = ⊤ := by
    ext x y
    exact ⟨fun h => h.ne, fun h => hc x.2 y.2 (fun e => h (Subtype.ext e))⟩
  unfold inducedEdges
  rw [he, Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  have eq : Fintype.card (↑C : Set V) = C.card := Fintype.card_coe C
  rw [eq]

private structure MinSet (M : LoadedMinFailure D) (S U : Finset M.Vert)
    (d : M.Vert → ℤ) (n : ℕ) : Prop where
  sub : U ⊆ S
  size : n ≤ S.card
  lt : ∀ A ⊆ S, U ⊆ A → n ≤ A.card → A.card < S.card → pot M d S < pot M d A

variable {n : ℕ}

private lemma minimize (p : Patch M S q d) (h : U ⊆ S) (hn : n ≤ S.card)
    (hc : ∀ T ⊆ S, MinSet M T U d n → pot M d T ≤ pot M d S →
      ∀ v ∈ T, pot M d T - 4 ≤ pot M d (T.erase v)) :
    ∃ T ⊆ S, ∃ b, Patch M T b d ∧ MinSet M T U d n ∧ pot M d T ≤ pot M d S ∧
      ∀ v ∈ T, q v ≤ b v := by
  classical
  let L := S.powerset.filter fun T => U ⊆ T ∧ n ≤ T.card ∧ pot M d T ≤ pot M d S
  obtain ⟨T,ht,hm⟩ := exists_min_image L Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h,hn,le_rfl⟩⟩
  obtain ⟨ht,h1,h2,h3⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp ht
  have m : MinSet M T U d n := by
    refine ⟨h1,h2,fun A ha hU hn hl => ?_⟩
    by_contra! hh
    exact hl.not_ge (hm A (mem_filter.mpr
      ⟨mem_powerset.mpr (ha.trans hs),hU,hn,hh.trans h3⟩))
  obtain ⟨b,p',hb⟩ := shrink p hs (hc T hs m h3)
  exact ⟨T,hs,b,p',m,h3,hb⟩

private lemma MinSet.out (m : MinSet M S U d n) (p : Patch M S q d) (hn : n < S.card)
    (hr : r ∈ S) (hn' : r ∉ U) : q r ≤ 5 := by
  have h := m.lt _ (erase_subset r S) (avoid m.sub hn')
    (by rw [card_erase_of_mem hr]; omega) (card_erase_lt_of_mem hr)
  rw [potErase p hr] at h
  omega

private lemma minBlock (p : Patch M S q d) (c : ∀ v ∈ U, d v ≤ (neigh M U v).card) (_h : U ⊆ S)
    {A : Finset M.Vert} (ha : A ⊆ S) (hu : U ⊆ A) :
    ∃ T ⊆ A, ∃ b, Patch M T b d ∧ MinSet M T U d 0 ∧ pot M d T ≤ pot M d A := by
  classical
  let L := A.powerset.filter fun T => U ⊆ T ∧ pot M d T ≤ pot M d A
  obtain ⟨T,ht,hm⟩ := exists_min_image L Finset.card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hu,le_rfl⟩⟩
  obtain ⟨ht,h1,h2⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp ht
  have m : MinSet M T U d 0 := by
    refine ⟨h1,Nat.zero_le _,fun B hb hu _ hl => ?_⟩
    by_contra! hh
    exact hl.not_ge (hm B (mem_filter.mpr
      ⟨mem_powerset.mpr (hb.trans hs),hu,hh.trans h2⟩))
  suffices he : ∀ v ∈ T, pot M d T - 4 ≤ pot M d (T.erase v) by
    obtain ⟨b,p',_⟩ := shrink p (hs.trans ha) he
    exact ⟨T,hs,b,p',m,h2⟩
  intro v hv
  by_cases e : v ∈ U
  · have hd := c v e
    have h3 := card_le_card (filter_subset_filter (M.Y.Adj v) h1)
    change (neigh M U v).card ≤ (neigh M T v).card at h3
    have h4 := potInsert (M := M) d (notMem_erase v T)
    have h5 := neighInsert M (T.erase v) v v (notMem_erase v T)
    rw [insert_erase hv] at h4
    simp [insert_erase hv] at h5
    omega
  · have := m.lt _ (erase_subset v T) (avoid h1 e) (Nat.zero_le _) (card_erase_lt_of_mem hv)
    omega

private noncomputable abbrev extN (M : LoadedMinFailure D) (S U : Finset M.Vert)
    (v : M.Vert) := neigh M (S \ U) v

private lemma memExt : r ∈ extN M S U v ↔ r ∈ S ∧ r ∉ U ∧ M.Y.Adj r v := by
  simp [extN,neigh,and_assoc,adj_comm]

private lemma boundary (p : Patch M S q d) (c : Block M d U) (m : MinSet M S U d n)
    (hs : n < S.card) (hu : u ∈ U)
    (ha : n ≤ U.card ∨ pot M d S ≤ pot M d U + 5 ∧ n = U.card + 1)
    (hb : n ≤ U.card ∨ pot M d S < pot M d U + 2 * q u ∧ n = U.card + 1) :
    (∀ i ∈ extN M S U u, q u ≤ q i) ∧ M.Y.IsClique (extN M S U u : Set M.Vert) := by
  have cap (v) (hv : v ∈ S) (hn : v ∉ U) := m.out p hs hv hn
  have ht (r : M.Vert) (hr : r ∈ S) (A : Finset M.Vert) (hA : A ⊆ S.erase r)
      (hU : U ⊆ A) (hle : pot M d A ≤ pot M d S) : A = U ∧ U.card < n := by
    have hn : A.card < n := by
      by_contra! e
      exact hle.not_gt (m.lt A (hA.trans (erase_subset _ _)) hU e
        (lt_of_le_of_lt (card_le_card hA) (card_erase_lt_of_mem hr)))
    have := card_le_card hU
    exact ⟨(eq_of_subset_of_card_le hU (by omega)).symm,by omega⟩
  have hq (r) (h : r ∈ extN M S U u) : q u ≤ q r := by
    obtain ⟨hr,hn,he⟩ := memExt.mp h
    by_contra! hlt
    obtain ⟨A,hA,hU,hle⟩ := singleTest p c m.sub hu hr hn he
      (fun v hv hn _ => (cap v hv hn).trans (by decide)) hlt
    obtain ⟨rfl,h1⟩ := ht r hr A hA hU (by omega)
    omega
  refine ⟨hq,fun r hr s hs' hrs => ?_⟩
  by_contra hn
  have qr := hq r hr
  have qs := hq s hs'
  obtain ⟨hr,hr',e⟩ := memExt.mp hr
  obtain ⟨hs',hs'',f⟩ := memExt.mp hs'
  obtain ⟨A,hA,hU,hle,_⟩ := pairTest p c m.sub hu hr hs' hr' hs'' hrs hn e f
    (fun v hv hn => Or.inl ((cap v hv hn).trans (by decide)))
    (by have := cap r hr hr'; have := cap s hs' hs''; omega)
  obtain ⟨rfl,h1⟩ := ht r hr A (hA.trans (erase_subset _ _)) hU (by omega)
  omega

private lemma cliqueCost (p : Patch M S q d) (h : B ⊆ S)
    (hc : M.Y.IsClique (B : Set M.Vert)) {a : ℕ} (hq : ∀ v ∈ B, a ≤ q v) :
    (B.card.choose 2 : ℤ) + B.card * (a : ℤ) - 6 * B.card ≤
      pot M d S - pot M d (S \ B) := by
  have he := p.potEq (S \ B) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self h,← p.total] at he
  have hl := sum_le_sum (s := B) (f := fun _ => (a : ℤ)) (g := fun v => (q v : ℤ))
    (fun v hv => Int.ofNat_le.mpr (hq v hv))
  rw [sum_const,nsmul_eq_mul] at hl
  unfold over at he
  rw [clique_edges _ _ hc] at he
  omega

private lemma closedClique (hc : M.Y.IsClique (extN M S U u : Set M.Vert)) :
    M.Y.IsClique (insert u (extN M S U u) : Finset M.Vert) := by
  intro a ha b hb hne
  rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
  · contradiction
  · exact (memExt.mp hb).2.2.symm
  · exact (memExt.mp ha).2.2
  · exact hc ha hb hne

private lemma extCard (p : Patch M S q d) (h : U ⊆ S) (hu : u ∈ U) (hd : d u = 1) :
    (extN M S U u).card + (neigh M U u).card + q u = 11 := by
  have ht := diffNeigh M h u
  have he := p.eq u (h hu)
  unfold dem at he
  unfold extN
  omega

private lemma costFour {l a : ℕ} (h : l + a = 11) (hl : 1 ≤ l) (hu : l ≤ 8) :
    4 ≤ (l.choose 2 : ℤ) + l * (a : ℤ) - 6 * l := by
  interval_cases l <;> norm_num [Nat.choose] <;> omega

private lemma connInsert (h : (subG M U).Connected) (hu : u ∈ U) (e : M.Y.Adj v u) :
    (subG M (insert v U)).Connected := by
  have hc : (M.Y.induce {v}).Preconnected := fun a b =>
    (Subsingleton.elim a b) ▸ Reachable.rfl
  have he : (↑(insert v U : Finset M.Vert) : Set M.Vert) = {v} ∪ (U : Set M.Vert) := by
    ext; simp
  unfold subG
  rw [he]
  exact
    connected_induce_union hc h.preconnected (Set.mem_singleton v) hu e

private lemma leaf (p : Patch M S q d) (h : (subG M U).Connected)
    (hd : ∀ w ∈ U, d w = 1) (hv : v ∉ U) (hu : u ∈ U) (he : d v = 1)
    (had : ∀ w ∈ U, M.Y.Adj v w ↔ w = u)
    {k : ℤ} (hk : ∀ A ⊆ S, U ⊆ A → k ≤ pot M d A)
    (A : Finset M.Vert) (ha : A ⊆ S) (hu' : U ⊆ A) (hv' : v ∈ A) :
    k + 4 ≤ pot M d A := by
  classical
  let W := insert v U
  have hw : W ⊆ A := insert_subset hv' hu'
  have c : Block M d W := by
    refine ⟨connInsert h hu ((had _ hu).mpr rfl),?_,?_⟩
    · unfold W
      rw [card_insert_of_notMem hv]
      have := card_pos.mpr (show U.Nonempty from ⟨u,hu⟩)
      omega
    · intro w hw; rcases mem_insert.mp hw with rfl|hw; exact he; exact hd w hw
  obtain ⟨T,ht,b,p',m,hb⟩ := minBlock p (fun i hi => by rw [c.one i hi]; exact_mod_cast c.deg hi) (hw.trans ha) ha hw
  have hT := m.sub
  have hvW : v ∈ W := mem_insert_self _ _
  obtain ⟨hq,hc⟩ := boundary p' c m (by have := c.size.trans (card_le_card hT); omega)
    hvW (.inl (Nat.zero_le _)) (.inl (Nat.zero_le _))
  let C := insert v (extN M T W v)
  have hC : C ⊆ T := insert_subset (hT hvW) (fun _ h => (memExt.mp h).1)
  have hcl := closedClique hc
  have hc8 := cliqueBound M C hcl
  have hne : v ∉ extN M T W v := fun h => (memExt.mp h).2.1 hvW
  have hl : C.card = (extN M T W v).card + 1 := card_insert_of_notMem hne
  have h1 : neigh M W v = {u} := by
    ext w
    by_cases e : w = v
    · simp [e,neigh,(show v ≠ u from fun e => hv (e.symm ▸ hu))]
    by_cases a : w ∈ U
    · simp [neigh,W,a,had _ a]
    · simp [neigh,W,e,a,show w ≠ u from fun e => a (e.symm ▸ hu)]
  have h2 := extCard p' hT hvW he
  rw [h1,card_singleton] at h2
  have hc4 := costFour (show C.card + b v = 11 by omega) (by omega) hc8
  have hcost := cliqueCost p' hC hcl (a := b v) (by
    intro w hw; rcases mem_insert.mp hw with rfl|hw; exact le_rfl; exact hq w hw)
  have hm := hk (T \ C) (sdiff_subset.trans (ht.trans ha)) (by
    intro w hw
    have hw' : w ∈ W := mem_insert_of_mem hw
    refine mem_sdiff.mpr ⟨hT hw',fun e => ?_⟩
    rcases mem_insert.mp e with rfl|e
    · contradiction
    · exact (memExt.mp e).2.1 hw')
  omega

private noncomputable def charges (R : ProperChargedRestriction M) (v : M.Vert) :=
  if h : v ∈ R.fVerts then R.charge ⟨v,h⟩ else 0

private noncomputable abbrev demands (R : ProperChargedRestriction M) :=
  dem M R.fVerts (charges R)

private lemma qeq (R : ProperChargedRestriction M) (v : R.FVert) :
    charges R v.val = R.charge v := by simp [charges,v.property]

private lemma deq (R : ProperChargedRestriction M) (v : R.FVert) :
    demands R v.val = R.cDemand v := by
  unfold demands
  rw [← demDegree M _ _ v,qeq]
  rfl

private lemma original (R : ProperChargedRestriction M) :
    Patch M R.fVerts (charges R) (demands R) := by
  refine ⟨R.proper,?_,?_,?_,fun _ _ => rfl,?_⟩
  · intro v hv
    rw [qeq R ⟨v,hv⟩]
    exact R.charge_le_ten _
  · intro v hv
    rw [deq R ⟨v,hv⟩]
    let w : R.FVert := ⟨v,hv⟩
    have h : R.charge w + deg R.F w ≤ deg D v.val := R.charge_le_deg_loss w
    change (deg R.F w : ℤ) + R.charge w - 10 ≤ _
    omega
  · intro v hv
    rw [deq R ⟨v,hv⟩]
    exact R.pos_demands _
  · change ∀ A : Finset R.FVert, ¬ PaysDemands R.F A (fun w => demands R w.val)
    rw [show (fun w : R.FVert => demands R w.val) = R.cDemand from funext (deq R)]
    exact R.nonpaying

private lemma originalH (R : ProperChargedRestriction M) : pot M (demands R) R.fVerts = R.H := by
  rw [(original R).total]
  unfold over ProperChargedRestriction.H
  rw [← sum_attach R.fVerts (fun v => (charges R v : ℤ))]
  simp only [qeq]
  rfl

private noncomputable abbrev liftS (R : ProperChargedRestriction M) (A : Finset R.FVert) :=
  A.map ⟨Subtype.val,Subtype.val_injective⟩

private lemma liftSub (R : ProperChargedRestriction M) (A : Finset R.FVert) : liftS R A ⊆ R.fVerts := by
  intro v hv
  obtain ⟨w,_,rfl⟩ := mem_map.mp hv
  exact w.property

private lemma liftMem {R : ProperChargedRestriction M} {A : Finset R.FVert} {v : R.FVert} :
    v.val ∈ liftS R A ↔ v ∈ A := mem_map' _

private lemma liftPot (R : ProperChargedRestriction M) (A : Finset R.FVert) :
    pot M (demands R) (liftS R A) = R.piPot A := by
  have he : inducedEdges M.Y (liftS R A) = inducedEdges R.F A :=
    (Nat.card_congr (flatSub M R.fVerts A (liftS R A) (fun _ => mem_map)).mapEdgeSet).symm
  unfold pot ProperChargedRestriction.piPot
  rw [he,card_map,sum_map]
  exact congrArg (fun z => 4 * (A.card : ℤ) + z - (inducedEdges R.F A : ℤ))
    (sum_congr rfl (fun v _ => deq R v))

private lemma patchUnit (p : Patch M S q d) (hv : v ∈ S) (hd : d v = 1) :
    p.restrict.IsCUnit ⟨v,hv⟩ :=
  (demDegree M q S ⟨v,hv⟩).trans ((p.eq v hv).trans hd)

/-! ### Small induced payments
The list of labels records the variables of a monomial, with repetitions.
Expanding one difference at a time gives a kernel-computable recurrence. -/

private def rowCoeff {n : ℕ} : List (Fin n × Fin n) → List (Fin n) → ℤ
  | [], t => if t = [] then 1 else 0
  | (i,j)::L, t =>
    (if i ∈ t then rowCoeff L (t.erase i) else 0) -
    (if j ∈ t then rowCoeff L (t.erase j) else 0)

section
variable {A : Type*} {f : Fin n → A}
private noncomputable def powers (f : Fin n → A) (t : List (Fin n)) :=
  (t.map (fun i => Finsupp.single (f i) (1 : ℕ))).sum

private lemma powersAt (hf : Function.Injective f) (t : List (Fin n)) (i : Fin n) :
    powers f t (f i) = t.count i := by
  classical
  induction t with
  | nil => simp [powers]
  | cons j t ih =>
    unfold powers at *
    by_cases e : j = i
    · simp [e,ih,add_comm]
    · simp [e,ih,hf.eq_iff]

private noncomputable def listed (f : Fin n → A) (L : List (Fin n × Fin n)) :
    MvPolynomial A ℚ := (L.map fun p => X (f p.1) - X (f p.2)).prod

private lemma listedCoeff (hf : Function.Injective f) (L : List (Fin n × Fin n))
    (t : List (Fin n)) : (listed f L).coeff (powers f t) = (rowCoeff L t : ℚ) := by
  classical
  induction L generalizing t with
  | nil =>
    have h : powers f t = 0 ↔ t = [] := by
      cases t with
      | nil => simp [powers]
      | cons i t =>
        have h := powersAt hf (i::t) i
        simp only [List.count_cons_self] at h
        exact iff_of_false (fun e => by rw [e,zero_apply] at h; omega) (by simp)
    simp [rowCoeff,listed,coeff_one,h]
  | cons p L ih =>
    have step (i : Fin n) : (X (f i) * listed f L).coeff (powers f t) =
        ((if i ∈ t then rowCoeff L (t.erase i) else 0 : ℤ) : ℚ) := by
      by_cases h : i ∈ t
      · have he : powers f t = Finsupp.single (f i) 1 + powers f (t.erase i) := by
          unfold powers
          exact ((List.perm_cons_erase h).map _).sum_eq.trans (by simp)
        rw [he,coeff_X_mul,ih,ite_eq_left h]
      · rw [coeff_X_mul',ite_eq_right h]
        simp [Finsupp.mem_support_iff,powersAt hf,List.count_eq_zero_of_not_mem h]
    change ((X (f p.1) - X (f p.2)) * listed f L).coeff _ = _
    rw [sub_mul,AddMonoidAlgebra.coeff_sub_apply,step,step,rowCoeff,Int.cast_sub]

private lemma listedGraph [Fintype A] (G : SimpleGraph A) (o : EdgeOrientation G)
    (hf : Function.Bijective f) (L : List (Fin n × Fin n))
    (hl : L.Nodup) (ho : ∀ p ∈ L, p.1 < p.2)
    (he : ∀ i j, G.Adj (f i) (f j) ↔ (i,j) ∈ L ∨ (j,i) ∈ L) :
    graphPolynomial G o = listed f L ∨ graphPolynomial G o = -listed f L := by
  classical
  let g (e : G.edgeSet) : MvPolynomial A ℚ := X (o.chooseDart e).fst - X (o.chooseDart e).snd
  let w (p : Fin n × Fin n) (h : p ∈ L.toFinset) : G.edgeSet :=
    ⟨s(f p.1,f p.2),(he _ _).mpr (.inl (List.mem_toFinset.mp h))⟩
  let a (p : Fin n × Fin n) := if h : p ∈ L.toFinset then g (w p h) else 0
  let b (p : Fin n × Fin n) : MvPolynomial A ℚ := X (f p.1) - X (f p.2)
  have eq : ∏ p ∈ L.toFinset, a p = graphPolynomial G o := by
    refine prod_bij w (fun _ _ => mem_univ _) ?_ ?_ (fun p h => dite_eq_left h)
    · intro p hp r hr h
      have e : s(f p.1,f p.2) = s(f r.1,f r.2) := congrArg Subtype.val h
      simp only [Sym2.eq_iff,hf.1.eq_iff] at e
      rcases e with h|⟨h1,h2⟩
      · exact Prod.ext h.1 h.2
      · have := ho p (List.mem_toFinset.mp hp)
        have := ho r (List.mem_toFinset.mp hr)
        omega
    · intro e _
      let a := o.chooseDart e
      obtain ⟨i,hi⟩ := hf.2 a.fst
      obtain ⟨j,hj⟩ := hf.2 a.snd
      have ha : G.Adj (f i) (f j) := by rw [hi,hj]; exact a.adj
      have h : s(f i,f j) = e.val := by rw [hi,hj]; exact o.edge_eq _
      rcases (he _ _).mp ha with h1|h1
      · exact ⟨_,List.mem_toFinset.mpr h1,Subtype.ext h⟩
      · exact ⟨_,List.mem_toFinset.mpr h1,Subtype.ext (Sym2.eq_swap.trans h)⟩
  have eq' : ∏ p ∈ L.toFinset, b p = listed f L := List.prod_toFinset b hl
  rw [← eq,← eq']
  have sign (p) (hp : p ∈ L.toFinset) : a p = b p ∨ a p = -b p := by
    have h : s((o.chooseDart (w p hp)).fst,(o.chooseDart (w p hp)).snd) =
        s(f p.1,f p.2) := o.edge_eq _
    unfold a
    rw [dite_eq_left hp]
    unfold g b
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2]
  generalize L.toFinset = B at sign ⊢
  induction B using Finset.induction_on with
  | empty => simp
  | @insert r B hr ih =>
    rw [prod_insert hr,prod_insert hr]
    rcases sign r (mem_insert_self _ _) with h|h <;>
      rcases ih (fun p hp => sign p (mem_insert_of_mem hp)) with h'|h' <;> simp [h,h']
end

private lemma payment (p : Patch M S q d) (f : Fin n → M.Vert) (hf : Function.Injective f)
    (hs : ∀ i, f i ∈ S) (L : List (Fin n × Fin n)) (t : List (Fin n))
    (hn : 0 < n) (hl : L.Nodup) (ho : ∀ p ∈ L, p.1 < p.2)
    (he : ∀ i j, M.Y.Adj (f i) (f j) ↔ (i,j) ∈ L ∨ (j,i) ∈ L)
    (hr : rowCoeff L t ≠ 0) (hd : ∀ i, d (f i) ≤ (t.count i : ℤ)) : False := by
  classical
  let g : Fin n ↪ ↥S := ⟨fun i => ⟨f i,hs i⟩,fun _ _ h => hf (congrArg Subtype.val h)⟩
  let A := univ.map g
  let k : Fin n → ↥A := fun i => ⟨g i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hk : Function.Bijective k := by
    refine ⟨fun _ _ h => g.injective (congrArg Subtype.val h),fun a => ?_⟩
    obtain ⟨i,_,hi⟩ := mem_map.mp a.2
    exact ⟨i,Subtype.ext hi⟩
  apply p.np A
  refine ⟨⟨_,(k ⟨0,hn⟩).property⟩,fun o => ⟨powers k t,?_,?_⟩⟩
  · have h := listedCoeff hk.1 L t
    rcases listedGraph _ o hk L hl ho he with e|e <;> rw [e] <;> simp [h,hr]
  · intro a
    obtain ⟨i,rfl⟩ := hk.2 a
    rw [powersAt hk.1]
    exact hd i

set_option maxHeartbeats 2000000 in
private lemma diamond (p : Patch M S q d) (v y t w : M.Vert)
    (hv : v ∈ S) (hy : y ∈ S) (ht : t ∈ S) (hw : w ∈ S)
    (dv : d v ≤ 1) (dy : d y ≤ 1) (dt : d t ≤ 1) (dw : d w ≤ 2)
    (nvt : v ≠ t)
    (evy : M.Y.Adj v y)
    (evt : ¬ M.Y.Adj v t)
    (evw : M.Y.Adj v w)
    (eyt : M.Y.Adj y t)
    (eyw : M.Y.Adj y w)
    (etw : M.Y.Adj t w) : False := by
  have nvy := evy.ne
  have nvw := evw.ne
  have nyt := eyt.ne
  have nyw := eyw.ne
  have ntw := etw.ne
  refine payment p ![v,y,t,w] ?_ ?_ [(0, 1), (1, 2), (0, 3), (1, 3), (2, 3)] [0, 1, 2, 3, 3]
    (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nvy,nvy.symm,nvt,nvt.symm,nvw,nvw.symm,nyt,nyt.symm,nyw,nyw.symm,ntw,ntw.symm]
  · intro i
    fin_cases i <;> simp [hv,hy,ht,hw]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [evy,evy.symm,evt,show ¬ M.Y.Adj t v from mt Adj.symm evt,evw,evw.symm,eyt,eyt.symm,eyw,eyw.symm,etw,etw.symm]
  · intro i
    fin_cases i <;> simp <;> assumption

/-! ### Endpoint charges on four-vertex paths -/

private structure Chain (M : LoadedMinFailure D) (d : M.Vert → ℤ)
    (v y t : M.Vert) : Prop where
  dv : d v = 1
  dy : d y = 1
  dt : d t = 1
  vy : M.Y.Adj v y
  yt : M.Y.Adj y t
  vt : v ≠ t
  miss : ¬ M.Y.Adj v t

private noncomputable abbrev triple (v y t : M.Vert) : Finset M.Vert := {v,y,t}

private lemma Chain.rev (c : Chain M d v y t) : Chain M d t y v :=
  ⟨c.dt,c.dy,c.dv,c.yt.symm,c.vy.symm,c.vt.symm,mt Adj.symm c.miss⟩

private lemma Chain.size (c : Chain M d v y t) : (triple v y t).card = 3 := by
  simp [triple,c.vy.ne,c.yt.ne,c.vt]

private lemma pairBlock (e : M.Y.Adj y t) (dy : d y = 1) (dt : d t = 1) :
    Block M d {y,t} := by
  refine ⟨?_,by simp [e.ne],?_⟩
  · have he : (↑({y,t} : Finset M.Vert) : Set M.Vert) = {y,t} := by ext; simp
    unfold subG
    rw [he]
    exact induce_pair_connected_of_adj e
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl <;> assumption

private lemma Chain.block (c : Chain M d v y t) : Block M d (triple v y t) := by
  refine ⟨connInsert (pairBlock c.yt c.dy c.dt).conn (mem_insert_self _ _) c.vy,
    by rw [c.size]; decide,?_⟩
  intro w hw
  simp only [triple,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact c.dv
  · exact c.dy
  · exact c.dt

private lemma pairPot (e : M.Y.Adj y t) (dy : d y = 1) (dt : d t = 1) :
    pot M d {y,t} = 9 := by
  have hc : M.Y.IsClique (↑({y,t} : Finset M.Vert) : Set M.Vert) := by simp [e]
  unfold pot
  rw [clique_edges _ _ hc]
  norm_num [e.ne,dy,dt,Nat.choose]

private lemma Chain.value (c : Chain M d v y t) : pot M d (triple v y t) = 13 := by
  unfold triple
  rw [potInsert d (by simp [c.vy.ne,c.vt]),pairPot c.yt c.dy c.dt,c.dv]
  simp [neigh,filter_insert,filter_singleton,c.vy,c.miss]

variable {a z : M.Vert}

private lemma Chain.path (l : Chain M d v y t) (p : Patch M S q d)
    (hv : v ∈ S) (hy : y ∈ S) (ht : t ∈ S) :
    IsInducedPath p.restrict.F [⟨v,hv⟩,⟨y,hy⟩,⟨t,ht⟩] := by
  constructor
  · simp
    exact ⟨⟨fun h => l.vy.ne (congrArg Subtype.val h),fun h => l.vt (congrArg Subtype.val h)⟩,
      fun h => l.yt.ne (congrArg Subtype.val h)⟩
  · change ∀ i j : Fin 3, _
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ProperChargedRestriction.F,Patch.restrict,l.vy,l.vy.symm,l.yt,l.yt.symm,
        l.miss,show ¬ M.Y.Adj t v from mt Adj.symm l.miss]

private structure Four (M : LoadedMinFailure D) (d : M.Vert → ℤ) (x v y t : M.Vert) : Prop where
  left : Chain M d x v y
  right : Chain M d v y t
  ne : x ≠ t
  miss : ¬ M.Y.Adj x t

private noncomputable abbrev quad (x v y t : M.Vert) := insert x (triple v y t)

private lemma Four.rev (l : Four M d x v y t) : Four M d t y v x :=
  ⟨l.right.rev,l.left.rev,l.ne.symm,mt Adj.symm l.miss⟩

private lemma Four.out (l : Four M d x v y t) : x ∉ triple v y t := by
  simp [triple,l.left.vy.ne,l.left.vt,l.ne]

private lemma Four.size (l : Four M d x v y t) : (quad x v y t).card = 4 := by
  rw [quad,card_insert_of_notMem l.out,l.right.size]

private lemma Four.block (l : Four M d x v y t) : Block M d (quad x v y t) := by
  refine ⟨connInsert l.right.block.conn (mem_insert_self _ _) l.left.vy,
    by rw [l.size]; decide,?_⟩
  intro w hw
  rcases mem_insert.mp hw with rfl|h
  · exact l.left.dv
  · exact l.right.block.one _ h

private lemma Four.value (l : Four M d x v y t) : pot M d (quad x v y t) = 17 := by
  rw [quad,potInsert d l.out,l.right.value,l.left.dv]
  simp [neigh,triple,filter_insert,filter_singleton,l.left.vy,l.left.miss,l.miss]

private lemma Four.drop (l : Four M d x v y t) (p : Patch M S q d) (hx : x ∈ S)
    (h : triple v y t ⊆ T) (hs : T ⊆ S) (hn : x ∉ T) (hl : pot M d T ≤ 14) :
    T = triple v y t := by
  by_contra he
  have hc := card_lt_card (show triple v y t ⊂ T from ⟨h,fun k => he (Subset.antisymm k h)⟩)
  rw [l.right.size] at hc
  obtain ⟨b,p',_⟩ := shrinkSmall p hs hc (by omega)
  have hv := h (show v ∈ triple v y t by simp [triple])
  have hy := h (show y ∈ triple v y t by simp [triple])
  have ht := h (show t ∈ triple v y t by simp [triple])
  have hq : b v = 0 :=
    ((three_unit_path_charge_thresholds M p'.restrict hc _ _ _
      (patchUnit p' hv l.right.dv) (patchUnit p' hy l.right.dy) (patchUnit p' ht l.right.dt)
      (l.right.path p' hv hy ht)).1 (by rw [patchH,← p'.total]; exact hl)).1
  have h1 := p.eq v (hs hv)
  have h2 := p'.eq v hv
  have h3 := diffNeigh M hs v
  have h4 := card_pos.mpr (show (neigh M (S \ T) v).Nonempty from
    ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hn⟩,l.left.vy.symm⟩⟩)
  unfold dem at h1 h2
  omega

private lemma Four.large (l : Four M d x v y t) (p : Patch M S q d)
    (h : quad x v y t ⊆ S) (hs : 5 ≤ S.card) (hl : pot M d S ≤ 18) : 5 < S.card := by
  by_contra! he
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (S \ quad x v y t).card by
    rw [card_sdiff_of_subset h,l.size]; omega)
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
  have eq := eq_of_subset_of_card_le (insert_subset hw h)
    (by rw [card_insert_of_notMem hn,l.size]; omega)
  rw [← eq,potInsert d hn,l.value] at hl
  have h1 := p.pos w hw
  have h2 := filter_subset (M.Y.Adj w) (quad x v y t)
  have h3 := card_le_card h2
  rw [l.size] at h3
  unfold neigh at hl
  have hh := eq_of_subset_of_card_le h2 (by rw [l.size]; omega)
  have adj (i) (hi : i ∈ quad x v y t) : M.Y.Adj i w :=
    (mem_filter.mp (show i ∈ (quad x v y t).filter (M.Y.Adj w) by rwa [hh])).2.symm
  have hx : x ∈ quad x v y t := mem_insert_self _ _
  have hv : v ∈ quad x v y t := by simp [quad,triple]
  have hy : y ∈ quad x v y t := by simp [quad,triple]
  exact diamond p x v y w (h hx) (h hv) (h hy) hw l.left.dv.le l.left.dy.le l.left.dt.le
    (by omega) l.left.vt l.left.vy l.left.miss (adj x hx) l.left.yt (adj v hv) (adj y hy)

private lemma smallCost {n g : ℕ} (hn : n + g = 11) (h : 1 ≤ n) (hu : n ≤ 8)
    (hl : (n.choose 2 : ℤ) + n * (g : ℤ) - 6 * n ≤ 5) : n = 1 ∨ n = 8 := by
  interval_cases n <;> norm_num [Nat.choose] at * <;> omega

-- A positive endpoint forces the exterior of the minimizing restriction to
-- consist of exactly seven vertices, all adjacent to this endpoint.
private lemma Four.endpoint (l : Four M d x v y t) (p : Patch M S q d)
    (m : MinSet M S (quad x v y t) d 5) (hl : pot M d S ≤ 18) :
    q v ≤ q x ∧ (1 ≤ q x →
      (S \ quad x v y t).card = 7 ∧ M.Y.IsClique (↑(S \ quad x v y t) : Set M.Vert) ∧
      ∀ i ∈ S \ quad x v y t, M.Y.Adj i x) := by
  have h := m.sub
  have hx := h (mem_insert_self _ _)
  have h5 := l.large p h m.size hl
  have h3 : triple v y t ⊆ S := (subset_insert _ _).trans h
  constructor
  · by_contra! hlt
    obtain ⟨A,ha,hU,hle⟩ := singleTest p l.right.block h3 (mem_insert_self _ _) hx l.out
      l.left.vy (by
        intro i hi hn hne
        exact (m.out p h5 hi (by simp [quad,hne,hn])).trans (by decide)) hlt
    have he := l.drop p hx hU (ha.trans (erase_subset _ _))
      (fun e => notMem_erase _ _ (ha e)) (by omega)
    rw [he,l.right.value] at hle
    omega
  intro hpos
  obtain ⟨hq,hc⟩ := boundary p l.block m h5 (mem_insert_self _ _)
    (.inr (by rw [l.size,l.value]; omega)) (.inr (by rw [l.size,l.value]; omega))
  let E := extN M S (quad x v y t) x
  let C := insert x E
  have hC : C ⊆ S := insert_subset hx (fun _ h => (memExt.mp h).1)
  have he : C.card = E.card + 1 := card_insert_of_notMem (fun h => (memExt.mp h).2.2.ne rfl)
  have hcl := closedClique hc
  have h8 : C.card ≤ 8 := cliqueBound M _ hcl
  have h1 := extCard p h (mem_insert_self _ _) l.left.dv
  have hd : (neigh M (quad x v y t) x).card = 1 := by
    simp [quad,triple,neigh,filter_insert,filter_singleton,l.left.vy,l.left.miss,l.miss]
  change E.card + _ + _ = 11 at h1
  have heq : C.card + q x = 11 := by omega
  have hcost := cliqueCost p hC hcl (a := q x) (by
    intro w hw; rcases mem_insert.mp hw with rfl|hw; exact le_rfl; exact hq w hw)
  have h4 := costFour heq (by omega) h8
  have hsub : triple v y t ⊆ S \ C := by
    intro i hi
    refine mem_sdiff.mpr ⟨h3 hi,?_⟩
    intro hh
    rcases mem_insert.mp hh with rfl|hh
    · exact l.out hi
    · exact (memExt.mp hh).2.1 (mem_insert_of_mem hi)
  have eq := l.drop p hx hsub sdiff_subset
    (fun hh => (mem_sdiff.mp hh).2 (mem_insert_self _ _)) (by omega)
  rw [eq,l.right.value] at hcost
  have hsize := smallCost heq (by omega) h8 (by omega)
  have hcard := congrArg Finset.card eq
  rw [card_sdiff_of_subset hC,l.right.size] at hcard
  have hs : S \ quad x v y t = E := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      by_contra hh
      have hh' : i ∉ C := by
        simp only [C,mem_insert]
        exact fun e => e.elim (fun e => hn (mem_insert.mpr (.inl e))) hh
      exact hn (mem_insert_of_mem (show i ∈ triple v y t by rw [← eq]; exact mem_sdiff.mpr ⟨hi,hh'⟩))
    · exact filter_subset _ _
  rw [hs]
  exact ⟨by omega,hc,fun _ hi => (memExt.mp hi).2.2⟩

-- Contract the first three vertices in the layer containing the path.
-- The other layer is simply restricted to the nine retained vertices.
private lemma contractPath {G J : SimpleGraph M.Vert} (hg : IsPlanar G) (hj : IsPlanar J)
    (hs : M.Y ≤ G ⊔ J) (l : Four M d x v y t)
    (ep : G.Adj x v ∧ G.Adj v y ∧ G.Adj y t)
    (A : Finset M.Vert) (ha : A.card = 7)
    (ho : ∀ i ∈ A, i ∉ quad x v y t) (hc : M.Y.IsClique (A : Set M.Vert))
    (hx : ∀ i ∈ A, M.Y.Adj i x) (ht : ∀ i ∈ A, M.Y.Adj i t) : False := by
  classical
  let K := insert x (insert t A)
  have out (i) (hi : i ∈ quad x v y t) : i ∉ A := fun h => ho i h hi
  have hk : K.card = 9 := by
    have h1 := out x (mem_insert_self _ _)
    have h2 := out t (by simp [quad,triple])
    simp [K,h1,h2,l.ne,ha]
  have nv : v ∉ K := by
    simp [K,l.left.vy.ne.symm,l.right.vt,out v (by simp [quad,triple])]
  have ny : y ∉ K := by
    simp [K,l.left.vt.symm,l.right.yt.ne,out y (by simp [quad,triple])]
  let B (i : ↥K) : Set M.Vert := if i.val = x then {x,v,y} else {i.val}
  have self (i : ↥K) : i.val ∈ B i := by
    by_cases hi : i.val = x <;> simp [B,hi]
  have dis (i j : ↥K) (hne : i ≠ j) : Disjoint (B i) (B j) := by
    have h1 : i.val ≠ j.val := fun e => hne (Subtype.ext e)
    have h2 (k : ↥K) : k.val ≠ v ∧ k.val ≠ y :=
      ⟨fun e => nv (e ▸ k.property),fun e => ny (e ▸ k.property)⟩
    rw [Set.disjoint_left]
    intro w hw hw'
    simp only [B] at hw hw'
    have := h2 i
    have := h2 j
    split_ifs at hw hw' <;> simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw hw' <;> grind
  let H : SimpleGraph ↥K := {
    Adj := fun i j => i ≠ j ∧ ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b
    symm := by constructor; rintro i j ⟨h,a,ha,b,hb,e⟩; exact ⟨h.symm,b,hb,a,ha,e.symm⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hm : IsBranchSetMinor H G := by
    refine ⟨B,fun i => ⟨_,self i⟩,dis,?_,fun _ _ h => h.2⟩
    intro i
    by_cases hi : i.val = x
    · rw [show B i = {x,v,y} by simp [B,hi],show ({x,v,y} : Set M.Vert) = {x} ∪ {v,y} by ext; simp; tauto]
      exact connected_induce_union (fun a b => (Subsingleton.elim a b) ▸ Reachable.rfl)
        (induce_pair_connected_of_adj ep.2.1).preconnected (Set.mem_singleton x)
        (Set.mem_insert v _) ep.1
    · rw [show B i = {i.val} by simp [B,hi],connected_iff]
      exact ⟨fun a b => (Subsingleton.elim a b) ▸ Reachable.rfl,⟨⟨_,rfl⟩⟩⟩
  have cover : (⊤ : SimpleGraph ↥K) ≤ H ⊔ J.induce (K : Set M.Vert) := by
    intro i j hij
    have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
    have path (i j : ↥K) (h : i.val = x) (k : j.val = t) : H.Adj i j := by
      refine ⟨fun e => l.ne (h.symm.trans ((congrArg Subtype.val e).trans k)),y,by simp [B,h],
        j.val,self j,?_⟩
      rw [k]; exact ep.2.2
    by_cases h : i.val = x ∧ j.val = t
    · exact .inl (path i j h.1 h.2)
    by_cases k : j.val = x ∧ i.val = t
    · exact .inl (path j i k.1 k.2).symm
    have e : M.Y.Adj i.val j.val := by
      rcases mem_insert.mp i.property with hi|hi
      · have hj := (mem_insert.mp j.property).resolve_left (fun e => hne (hi.trans e.symm))
        rw [hi]
        exact (hx _ ((mem_insert.mp hj).resolve_left (fun e => h ⟨hi,e⟩))).symm
      rcases mem_insert.mp j.property with hj|hj
      · rw [hj]; exact hx _ ((mem_insert.mp hi).resolve_left (fun e => k ⟨hj,e⟩))
      rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hj with hj|hj
      · exact (hne (hi.trans hj.symm)).elim
      · rw [hi]; exact (ht _ hj).symm
      · rw [hj]; exact ht _ hi
      · exact hc hi hj hne
    rcases hs e with e|e
    · exact .inl ⟨hij,i.val,self i,j.val,self j,e⟩
    · exact .inr e
  have hb : IsBiplanar (⊤ : SimpleGraph ↥K) :=
    (isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.2 _).mpr
      ⟨H,_,isPlanar_induce_and_deleteEdges.2.2.2.1 H G hm hg,
        isPlanar_induce_and_deleteEdges.{_,0}.2.2.1 J _ hj,cover⟩
  have hh := not_isBiplanar_completeGraph_nine.2.2 _ hb univ (fun _ _ _ _ h => h)
  rw [card_univ,Fintype.card_coe,hk] at hh
  omega

private lemma zeroFour (p : Patch M S q d) (l : Four M d x v y t)
    (hs : 5 ≤ S.card) (h : quad x v y t ⊆ S) (hl : pot M d S ≤ 18)
    (bad : ∀ A : Finset M.Vert, A.card = 7 → (∀ i ∈ A, i ∉ quad x v y t) →
      M.Y.IsClique (A : Set M.Vert) → (∀ i ∈ A, M.Y.Adj i x) → (∀ i ∈ A, M.Y.Adj i t) → False) :
    q x = 0 ∧ q v = 0 ∧ q y = 0 ∧ q t = 0 := by
  obtain ⟨T,_,b,p',m,hT,hb⟩ := minimize p h hs (by
    intro T ht m hT i hi
    by_cases e : i ∈ quad x v y t
    · have hd := l.block.deg e
      have h3 := card_le_card (filter_subset_filter (M.Y.Adj i) m.sub)
      change (neigh M _ i).card ≤ (neigh M T i).card at h3
      have h4 := potInsert (M := M) d (notMem_erase i T)
      have h5 := neighInsert M (T.erase i) i i (notMem_erase _ _)
      rw [insert_erase hi,l.block.one i e] at h4
      simp [insert_erase hi] at h5
      omega
    have h1 := avoid m.sub e
    by_cases he : 5 ≤ (T.erase i).card
    · have := m.lt _ (erase_subset _ _) h1 he (card_erase_lt_of_mem hi)
      omega
    rw [← eq_of_subset_of_card_le h1 (by rw [l.size]; omega),l.value]
    omega)
  have eq : quad t y v x = quad x v y t := by ext; simp [quad,triple]; tauto
  have m' : MinSet M T (quad t y v x) d 5 := by rwa [eq]
  have h1 := l.endpoint p' m (hT.trans hl)
  have h2 := l.rev.endpoint p' m' (hT.trans hl)
  rw [eq] at h2
  have h3 (i) (hi : i ∈ quad x v y t) := hb i (m.sub hi)
  have i1 := h3 x (by simp [quad])
  have i2 := h3 v (by simp [quad,triple])
  have i3 := h3 y (by simp [quad,triple])
  have i4 := h3 t (by simp [quad,triple])
  by_contra! fail
  have hc : (T \ quad x v y t).card = 7 := by
    by_cases e : 1 ≤ b x
    · exact (h1.2 e).1
    exact (h2.2 (by omega)).1
  have pos {a b₀ c e : M.Vert} (l : Four M d a b₀ c e)
      (eq : quad a b₀ c e = quad x v y t) : 1 ≤ b a := by
    have sub : quad a b₀ c e ⊆ T := by rw [eq]; exact m.sub
    have h4 := extCard p' sub (mem_insert_self _ _) l.left.dv
    have hd : (neigh M (quad a b₀ c e) a).card = 1 := by
      simp [quad,triple,neigh,filter_insert,filter_singleton,l.left.vy,l.left.miss,l.miss]
    rw [hd,eq] at h4
    have h5 : (extN M T (quad x v y t) a).card ≤ 7 := (card_le_card (filter_subset _ _)).trans hc.le
    omega
  exact bad _ hc (fun _ hi => (mem_sdiff.mp hi).2) (h1.2 (pos l rfl)).2.1
    (h1.2 (pos l rfl)).2.2 (h2.2 (pos l.rev eq)).2.2

/-! ### Unit neighbors of a low center -/
private noncomputable abbrev unitsAt (M : LoadedMinFailure D) (z : M.Vert) :=
  NFinset M.Y z ∩ M.units

private lemma memAt : x ∈ unitsAt M z ↔ M.IsUnitVert x ∧ M.Y.Adj z x := by
  simp [unitsAt,NFinset,LoadedMinFailure.units,and_comm]

private lemma mate (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (hxy : M.Y.Adj x y)
    (hu : M.IsUnitVert u) (h : u ≠ y) : ¬ M.Y.Adj x u := by
  intro e
  have hc := (unit_sites_matching M).1 x hx
  rw [Nat.card_eq_fintype_card] at hc
  exact (not_lt.mpr hc) (Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨u,hu,e⟩,⟨y,hy,hxy⟩,fun e => h (congrArg Subtype.val e)⟩⟩)

private lemma outsidePair (hx : M.IsUnitVert x) (B : Finset M.Vert)
    (hb : B.card + M.load x ≤ 3) :
    ∃ i j, i ∉ B ∧ j ∉ B ∧ i ≠ j ∧ ¬ M.Y.Adj i j ∧ M.Y.Adj x i ∧ M.Y.Adj x j := by
  classical
  let E := neigh M univ x \ B
  have he (i) (hi : i ∈ E) : i ∉ B ∧ M.Y.Adj x i :=
    ⟨(mem_sdiff.mp hi).2,(mem_filter.mp (mem_sdiff.mp hi).1).2⟩
  by_contra hn
  have hcl : M.Y.IsClique (↑(insert x E) : Set M.Vert) := by
    intro i hi j hj hij
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · contradiction
    · exact (he _ hj).2
    · exact (he _ hi).2.symm
    · by_contra h
      exact hn ⟨_,_,(he _ hi).1,(he _ hj).1,hij,h,(he _ hi).2,(he _ hj).2⟩
  have hc := cliqueBound M _ hcl
  rw [card_insert_of_notMem (fun e => (he _ e).2.ne rfl)] at hc
  have h := le_card_sdiff B (neigh M univ x)
  rw [← degAll] at h
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
  unfold E at hc
  omega

-- Merging two exterior neighbors releases both ends of the matching edge.
-- The strict potential floor forces the minimal failure to keep all other vertices.
private lemma matchedPatch (hx : M.IsUnitVert x) (hy : M.IsUnitVert y)
    (e : M.Y.Adj x y) (hi : M.Y.Adj x r) (hj : M.Y.Adj x s) (hrs : r ≠ s)
    (hn : ¬ M.Y.Adj r s) (hry : r ≠ y) (hsy : s ≠ y) :
    ∃ S q d, Patch M S q d ∧ pot M d S ≤ 14 ∧ 4 ≤ S.card ∧
      (∀ i, i ∈ S ↔ i ≠ r ∧ i ≠ s ∧ i ≠ x ∧ i ≠ y) ∧
      ∀ i ∈ S, d i = M.demand i - (if M.Y.Adj x i then 1 else 0) -
        (if M.Y.Adj y i then 1 else 0) := by
  classical
  let T := ((univ : Finset M.Vert).erase r).erase s
  let q := boost M (boost M M.load r) s
  let a := fun i => q i - if i = x then 1 else 0
  have ht : T.card + 2 = M.verts.card := by
    unfold T
    rw [card_erase_of_mem (by simp [hrs.symm]),card_erase_of_mem (mem_univ _),sizeUniv]
    have := sizeY M
    omega
  have hb (i) : q i ≤ 7 := by
    have := loadBound M i
    unfold q boost
    split_ifs <;> omega
  have hs := mem_erase.mpr ⟨hrs.symm,mem_univ s⟩
  have hd (i) : dem M T q i = M.demand i := by
    unfold T q
    rw [demErase hs,demErase (mem_univ r),dem,← degAll]
    rfl
  have h0 := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have ho : over M q T ≤ 23 := by
    unfold T q
    rw [overErase hs,overErase (mem_univ r),overAll,
      show boost M M.load r s = M.load s by simp [boost,hn]]
    have := h0.2.2.1
    omega
  have hf : failsOn M T a := pairFail (failAll M)
    (fun i _ => (loadBound M i).trans (by decide)) (mem_univ _) (mem_univ _) (mem_univ _)
    hrs hn hi.symm hj.symm (by have := loadBound M r; have := loadBound M s; omega)
    (fun i _ => (hb i).trans (by decide))
  obtain ⟨Z,hz,h3,h12,hpos,p⟩ := witness M T a (by omega)
    (fun i _ => by have := hb i; unfold a; omega) (by
      intro i _
      have h : dem M T a i ≤ M.demand i := by rw [← hd]; unfold dem a; omega
      have h' : M.load i + deg M.Y i ≤ deg D i.val := M.load_le_deg_loss _
      unfold LoadedMinFailure.demand at h
      omega) hf
  have hxT : x ∈ T := by simp [T,hi.ne,hj.ne]
  have hyT : y ∈ T := by simp [T,hry.symm,hsy.symm]
  have hxZ : x ∉ Z := by
    intro h
    have h1 := (hpos x h).trans (demMono M a hz x)
    have h2 := hd x
    have h3 : 1 ≤ q x := by simp [q,boost,hi.symm,hj.symm]
    rw [show M.demand x = 1 from hx] at h2
    simp only [dem,a,↓reduceIte] at h1 h2
    omega
  have hyZ : y ∉ Z := by
    intro h
    have h1 := (hpos y h).trans (demMono M a (avoid hz hxZ) y)
    have h2 := hd y
    rw [show M.demand y = 1 from hy] at h2
    have h4 := neighInsert M (T.erase x) y x (notMem_erase _ _)
    rw [insert_erase hxT,ite_eq_left e] at h4
    unfold dem a at *
    omega
  have eq : over M a Z = over M q Z := by
    unfold over
    rw [sum_congr (s₁ := Z) (f := fun i => (a i : ℤ)) (g := fun i => (q i : ℤ)) rfl
      (fun i hi => by simp [a,show i ≠ x from fun e => hxZ (e ▸ hi)])]
  have he := potComplement M q T (T \ Z) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hz,show dem M T q = M.demand from funext hd] at he
  have hpair : T \ Z = {x,y} := by
    have sub : ({x,y} : Finset M.Vert) ⊆ T \ Z :=
      insert_subset (mem_sdiff.mpr ⟨hxT,hxZ⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hyT,hyZ⟩))
    apply (eq_of_subset_of_card_le sub _).symm
    simp only [card_pair e.ne]
    by_contra! hh
    have hl := h0.2.2.2.2.2.2.1 (T \ Z) (card_pos.mp (by omega))
      (lt_of_le_of_lt (card_le_card sdiff_subset) (by omega))
    change _ < pot M M.demand (T \ Z) at hl
    unfold excessCapK at hl
    omega
  have hcard := congrArg Finset.card hpair
  rw [card_sdiff_of_subset hz,card_pair e.ne] at hcard
  rw [hpair,pairPot e hx hy] at he
  refine ⟨Z,a,_,p,by rw [p.total]; omega,by have := sizeY M; omega,?_,?_⟩
  · have h := Finset.sdiff_sdiff_eq_self hz
    rw [hpair] at h
    intro i
    conv => lhs; rw [← h]
    simp [T]; tauto
  · intro i hi
    have h := diffNeigh M hz i
    rw [hpair] at h
    have hn := hd i
    have ha : a i = q i := by simp [a,show i ≠ x from fun e => hxZ (e ▸ hi)]
    have hh : (neigh M {x,y} i).card =
        (if M.Y.Adj x i then 1 else 0) + (if M.Y.Adj y i then 1 else 0) := by
      unfold neigh
      rw [card_filter,sum_insert (by simp [e.ne]),sum_singleton,adj_comm (u := i) (v := x),
        adj_comm (u := i) (v := y)]
    unfold dem at hn ⊢
    split_ifs at hh ⊢ <;> omega

private lemma independent (hz : M.IsLowCenter z) (hc : 5 ≤ M.unitDeg z) :
    M.Y.IsIndepSet {x | M.IsUnitVert x ∧ M.Y.Adj z x} := by
  classical
  rintro x ⟨hx,hzx⟩ y ⟨hy,hzy⟩ _ e
  have hload := ((unit_edge_loads_le_one M).1 x y hx hy e).1
  obtain ⟨r,s,hr,hs,hrs,hn,hi,hj⟩ := outsidePair hx {y,z}
    (by rw [card_pair hzy.ne.symm]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hr hs
  obtain ⟨S,q,d,p,h14,h4,mem,hd⟩ := matchedPatch hx hy e hi hj hrs hn hr.1 hs.1
  have hzS := (mem z).mpr ⟨Ne.symm hr.2,Ne.symm hs.2,hzx.ne,hzy.ne⟩
  have dz : d z = 1 := by rw [hd _ hzS,show M.demand z = 3 from hz,ite_eq_left hzx.symm,ite_eq_left hzy.symm]; decide
  let A := unitsAt M z \ {x,y}
  have hA : 2 < A.card := by
    have h := le_card_sdiff ({x,y} : Finset M.Vert) (unitsAt M z)
    rw [card_pair e.ne] at h
    change 5 ≤ (unitsAt M z).card at hc
    unfold A; omega
  have facts (i) (h : i ∈ A) : i ∈ S ∧ d i = 1 ∧ M.IsUnitVert i ∧ M.Y.Adj z i := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp h
    obtain ⟨hu,hz⟩ := memAt.mp hu
    simp only [mem_insert,mem_singleton,not_or] at hn
    have ex := mate hx hy e hu hn.2
    have ey := mate hy hx e.symm hu hn.1
    have hS := (mem i).mpr ⟨fun h => ex (h.symm ▸ hi),fun h => ex (h.symm ▸ hj),hn⟩
    exact ⟨hS,by rw [hd _ hS,ite_eq_right ex,ite_eq_right ey,show M.demand i = 1 from hu]; decide,hu,hz⟩
  have aux (i j k) (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (ij : i ≠ j)
      (ik : i ≠ k) (jk : j ≠ k) (hn : ¬ M.Y.Adj i j) : False := by
    obtain ⟨hi,di,_,ei⟩ := facts _ hi
    obtain ⟨hj,dj,_,ej⟩ := facts _ hj
    obtain ⟨hk,dk,_,ek⟩ := facts _ hk
    have l : Chain M d i z j := ⟨di,dz,dj,ei.symm,ej,ij,hn⟩
    have h := ((three_unit_path_charge_thresholds M p.restrict h4 _ _ _
      (patchUnit p hi di) (patchUnit p hzS dz) (patchUnit p hj dj) (l.path p hi hzS hj)).1
      (by rw [patchH,← p.total]; exact h14)).2.2.2 ⟨k,hk⟩
      (fun e => ik (congrArg Subtype.val e.symm)) (fun e => ek.ne (congrArg Subtype.val e.symm))
      (fun e => jk (congrArg Subtype.val e.symm))
    rw [show p.restrict.cDemand ⟨k,hk⟩ = 1 from patchUnit p hk dk,ite_eq_left
      (show p.restrict.F.Adj ⟨k,hk⟩ ⟨z,hzS⟩ from ek.symm)] at h
    split_ifs at h <;> omega
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp hA
  by_cases h : M.Y.Adj i j
  · exact aux i k j hi hk hj ik ij jk.symm
      (mate (facts _ hi).2.2.1 (facts _ hj).2.2.1 h (facts _ hk).2.2.1 jk.symm)
  exact aux i j k hi hj hk ij ik jk h

private lemma commonClique (hz : M.IsLowCenter z) (hc : 5 ≤ M.unitDeg z)
    (hx : M.IsUnitVert x) (e : M.Y.Adj z x) :
    M.Y.IsClique {i | M.Y.Adj z i ∧ M.Y.Adj x i} := by
  classical
  rintro r ⟨zr,xr⟩ s ⟨zs,xs⟩ hrs
  by_contra hn
  have ind := independent hz hc
  have nr : ¬ M.IsUnitVert r := fun hr => ind ⟨hx,e⟩ ⟨hr,zr⟩ xr.ne xr
  have ns : ¬ M.IsUnitVert s := fun hs => ind ⟨hx,e⟩ ⟨hs,zs⟩ xs.ne xs
  have h := ((attached_leaf_zero_charge_and_low_common_pair M).2 x z r s hx hz e.symm
    nr ns hrs hn xr xs zr zs).2
  let A := univ.filter fun w : M.Vert =>
      w ∉ ({r,s,x} : Finset M.Vert) ∧ ((M.IsUnitVert w ∧ M.Y.Adj z w) ∨
        (M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w))
  have h3 : A.card ≤ 3 := h.elim (fun h => h.trans (by decide)) (fun h => h.1.le)
  have sub : (unitsAt M z).erase x ⊆ A := by
    intro i hi
    obtain ⟨ne,h⟩ := mem_erase.mp hi
    have hi := memAt.mp h
    refine mem_filter.mpr ⟨mem_univ _,?_,.inl hi⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun h => nr (h ▸ hi.1),fun h => ns (h ▸ hi.1),ne⟩
  have h4 := (card_le_card sub).trans h3
  rw [card_erase_of_mem (memAt.mpr ⟨hx,e⟩)] at h4
  change 5 ≤ (unitsAt M z).card at hc
  omega

-- An enumerated row that is short only at the center makes the remaining
-- neighbors a clique. Count the unit vertices of the enumeration separately.
private lemma shortAt (hz : M.IsLowCenter z) (hc : 6 ≤ M.unitDeg z)
    (f : Fin n → M.Vert) (hf : Function.Injective f) (i : Fin n) (hi : f i = z)
    (hn : 3 ≤ n) (W : Finset M.Vert) (hw : W.card ≤ 4)
    (hw' : ∀ j, M.IsUnitVert (f j) → f j ∈ W)
    (L : List (Fin n × Fin n)) (t : List (Fin n))
    (hl : L.Nodup) (ho : ∀ p ∈ L, p.1 < p.2)
    (he : ∀ i j, M.Y.Adj (f i) (f j) ↔ (i,j) ∈ L ∨ (j,i) ∈ L)
    (hr : rowCoeff L t ≠ 0) (ht : t.count i = 2)
    (hd : ∀ j, j ≠ i → M.demand (f j) ≤ (t.count j : ℤ)) : False := by
  classical
  let g : Fin n ↪ M.Vert := ⟨f,hf⟩
  let A := univ.map g
  let k : Fin n → ↥A := fun i => ⟨g i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hk : Function.Bijective k := by
    refine ⟨fun _ _ h => g.injective (congrArg Subtype.val h),fun a => ?_⟩
    obtain ⟨i,_,hi⟩ := mem_map.mp a.2
    exact ⟨i,Subtype.ext hi⟩
  have hrow : HasShortRow M.Y A (k i) 1 M.demand := by
    intro o
    refine ⟨powers k t,?_,?_,?_⟩
    · have h := listedCoeff hk.1 L t
      rcases listedGraph _ o hk L hl ho he with e|e <;> rw [e] <;> simp [h,hr]
    · rw [powersAt hk.1,ht,show (k i).val = z from hi,show M.demand z = 3 from hz]
      decide
    · intro a ha
      obtain ⟨j,rfl⟩ := hk.2 a
      rw [powersAt hk.1]
      exact hd j (fun e => ha (congrArg k e))
  have h3 : 3 ≤ A.card := by simpa [A] using hn
  have hcl := ((short_clique_boundary M).1 A (k i) (by omega) hrow).2.1 h3
  have h2 : 1 < (unitsAt M z \ W).card := by
    have := le_card_sdiff W (unitsAt M z)
    change 6 ≤ (unitsAt M z).card at hc
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp h2
  have ext (v) (hv : v ∈ unitsAt M z \ W) : v ∉ A ∧ M.Y.Adj (k i).val v := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hv
    obtain ⟨hu,he⟩ := memAt.mp hu
    refine ⟨?_,by rwa [show (k i).val = z from hi]⟩
    intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact hn (hw' j hu)
  exact independent hz (by omega) (memAt.mp (mem_sdiff.mp ha).1)
    (memAt.mp (mem_sdiff.mp hb).1) ne (hcl (ext _ ha) (ext _ hb) ne)

private lemma diffDemand {i j : M.Vert} {a b : ℤ} (h : M.demand i = a) (h' : M.demand j = b)
    (hne : a ≠ b) : i ≠ j := fun e => hne (h.symm.trans ((congrArg M.demand e).trans h'))

set_option maxHeartbeats 4000000 in
private lemma overlappingOwners {z w v i j k : M.Vert} (hz : M.IsLowCenter z) (hc : 6 ≤ M.unitDeg z)
    (dz : M.demand z = 3)
    (dw : M.demand w = 2)
    (dv : M.demand v = 2)
    (di : M.demand i = 1)
    (dj : M.demand j = 1)
    (dk : M.demand k = 1)
    (nwv : w ≠ v) (nij : i ≠ j) (nik : i ≠ k) (njk : j ≠ k)
    (ezw : M.Y.Adj z w)
    (ezv : M.Y.Adj z v)
    (ezi : M.Y.Adj z i)
    (ezj : M.Y.Adj z j)
    (ezk : M.Y.Adj z k)
    (ewv : M.Y.Adj w v)
    (ewi : M.Y.Adj w i)
    (ewj : M.Y.Adj w j)
    (ewk : ¬ M.Y.Adj w k)
    (evi : M.Y.Adj v i)
    (evj : ¬ M.Y.Adj v j)
    (evk : M.Y.Adj v k) : False := by
  have nzw := diffDemand dz dw (by decide)
  have nzv := diffDemand dz dv (by decide)
  have nzi := diffDemand dz di (by decide)
  have nzj := diffDemand dz dj (by decide)
  have nzk := diffDemand dz dk (by decide)
  have nwi := diffDemand dw di (by decide)
  have nwj := diffDemand dw dj (by decide)
  have nwk := diffDemand dw dk (by decide)
  have nvi := diffDemand dv di (by decide)
  have nvj := diffDemand dv dj (by decide)
  have nvk := diffDemand dv dk (by decide)
  have eij : ¬ M.Y.Adj i j := independent hz (by omega) ⟨di,ezi⟩ ⟨dj,ezj⟩ nij
  have eik : ¬ M.Y.Adj i k := independent hz (by omega) ⟨di,ezi⟩ ⟨dk,ezk⟩ nik
  have ejk : ¬ M.Y.Adj j k := independent hz (by omega) ⟨dj,ezj⟩ ⟨dk,ezk⟩ njk
  refine shortAt hz hc ![z,w,v,i,j,k] ?_ 0 rfl (by decide) {i,j,k} ?_ ?_
    [(0,1),(0,2),(1,2),(0,3),(0,4),(0,5),(1,3),(2,3),(1,4),(2,5)] [0,0,1,1,2,2,2,3,4,5]
    (by decide) (by decide) ?_ (by decide) (by decide) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nzw,nzw.symm,
      nzv,nzv.symm,
      nzi,nzi.symm,
      nzj,nzj.symm,
      nzk,nzk.symm,
      nwv,nwv.symm,
      nwi,nwi.symm,
      nwj,nwj.symm,
      nwk,nwk.symm,
      nvi,nvi.symm,
      nvj,nvj.symm,
      nvk,nvk.symm,
      nij,nij.symm,
      nik,nik.symm,
      njk,njk.symm]
  · simp [nij,nik,njk]
  · intro i
    fin_cases i <;> simp [LoadedMinFailure.IsUnitVert,dz,dw,dv]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ezw,ezw.symm,
      ezv,ezv.symm,
      ezi,ezi.symm,
      ezj,ezj.symm,
      ezk,ezk.symm,
      ewv,ewv.symm,
      ewi,ewi.symm,
      ewj,ewj.symm,
      ewk,show ¬ M.Y.Adj k w from mt Adj.symm ewk,
      evi,evi.symm,
      evj,show ¬ M.Y.Adj j v from mt Adj.symm evj,
      evk,evk.symm,
      eij,show ¬ M.Y.Adj j i from mt Adj.symm eij,
      eik,show ¬ M.Y.Adj k i from mt Adj.symm eik,
      ejk,show ¬ M.Y.Adj k j from mt Adj.symm ejk]
  · intro i
    fin_cases i <;> simp [dw,dv,di,dj,dk]

set_option maxHeartbeats 4000000 in
private lemma disjointOwnersNonedge {z w v i j k l : M.Vert} (hz : M.IsLowCenter z) (hc : 6 ≤ M.unitDeg z)
    (dz : M.demand z = 3)
    (dw : M.demand w = 2)
    (dv : M.demand v = 2)
    (di : M.demand i = 1)
    (dj : M.demand j = 1)
    (dk : M.demand k = 1)
    (dl : M.demand l = 1)
    (nwv : w ≠ v) (nij : i ≠ j) (nik : i ≠ k) (nil : i ≠ l) (njk : j ≠ k) (njl : j ≠ l) (nkl : k ≠ l)
    (ezw : M.Y.Adj z w)
    (ezv : M.Y.Adj z v)
    (ezi : M.Y.Adj z i)
    (ezj : M.Y.Adj z j)
    (ezk : M.Y.Adj z k)
    (ezl : M.Y.Adj z l)
    (ewv : ¬ M.Y.Adj w v)
    (ewi : M.Y.Adj w i)
    (ewj : M.Y.Adj w j)
    (ewk : ¬ M.Y.Adj w k)
    (ewl : ¬ M.Y.Adj w l)
    (evi : ¬ M.Y.Adj v i)
    (evj : ¬ M.Y.Adj v j)
    (evk : M.Y.Adj v k)
    (evl : M.Y.Adj v l) : False := by
  have nzw := diffDemand dz dw (by decide)
  have nzv := diffDemand dz dv (by decide)
  have nzi := diffDemand dz di (by decide)
  have nzj := diffDemand dz dj (by decide)
  have nzk := diffDemand dz dk (by decide)
  have nzl := diffDemand dz dl (by decide)
  have nwi := diffDemand dw di (by decide)
  have nwj := diffDemand dw dj (by decide)
  have nwk := diffDemand dw dk (by decide)
  have nwl := diffDemand dw dl (by decide)
  have nvi := diffDemand dv di (by decide)
  have nvj := diffDemand dv dj (by decide)
  have nvk := diffDemand dv dk (by decide)
  have nvl := diffDemand dv dl (by decide)
  have eij : ¬ M.Y.Adj i j := independent hz (by omega) ⟨di,ezi⟩ ⟨dj,ezj⟩ nij
  have eik : ¬ M.Y.Adj i k := independent hz (by omega) ⟨di,ezi⟩ ⟨dk,ezk⟩ nik
  have eil : ¬ M.Y.Adj i l := independent hz (by omega) ⟨di,ezi⟩ ⟨dl,ezl⟩ nil
  have ejk : ¬ M.Y.Adj j k := independent hz (by omega) ⟨dj,ezj⟩ ⟨dk,ezk⟩ njk
  have ejl : ¬ M.Y.Adj j l := independent hz (by omega) ⟨dj,ezj⟩ ⟨dl,ezl⟩ njl
  have ekl : ¬ M.Y.Adj k l := independent hz (by omega) ⟨dk,ezk⟩ ⟨dl,ezl⟩ nkl
  refine shortAt hz hc ![z,w,v,i,j,k,l] ?_ 0 rfl (by decide) {i,j,k,l} ?_ ?_
    [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,3),(1,4),(2,5),(2,6)] [0,0,1,1,2,2,3,4,5,6]
    (by decide) (by decide) ?_ (by decide) (by decide) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nzw,nzw.symm,
      nzv,nzv.symm,
      nzi,nzi.symm,
      nzj,nzj.symm,
      nzk,nzk.symm,
      nzl,nzl.symm,
      nwv,nwv.symm,
      nwi,nwi.symm,
      nwj,nwj.symm,
      nwk,nwk.symm,
      nwl,nwl.symm,
      nvi,nvi.symm,
      nvj,nvj.symm,
      nvk,nvk.symm,
      nvl,nvl.symm,
      nij,nij.symm,
      nik,nik.symm,
      nil,nil.symm,
      njk,njk.symm,
      njl,njl.symm,
      nkl,nkl.symm]
  · simp [nij,nik,nil,njk,njl,nkl]
  · intro i
    fin_cases i <;> simp [LoadedMinFailure.IsUnitVert,dz,dw,dv]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ezw,ezw.symm,
      ezv,ezv.symm,
      ezi,ezi.symm,
      ezj,ezj.symm,
      ezk,ezk.symm,
      ezl,ezl.symm,
      ewv,show ¬ M.Y.Adj v w from mt Adj.symm ewv,
      ewi,ewi.symm,
      ewj,ewj.symm,
      ewk,show ¬ M.Y.Adj k w from mt Adj.symm ewk,
      ewl,show ¬ M.Y.Adj l w from mt Adj.symm ewl,
      evi,show ¬ M.Y.Adj i v from mt Adj.symm evi,
      evj,show ¬ M.Y.Adj j v from mt Adj.symm evj,
      evk,evk.symm,
      evl,evl.symm,
      eij,show ¬ M.Y.Adj j i from mt Adj.symm eij,
      eik,show ¬ M.Y.Adj k i from mt Adj.symm eik,
      eil,show ¬ M.Y.Adj l i from mt Adj.symm eil,
      ejk,show ¬ M.Y.Adj k j from mt Adj.symm ejk,
      ejl,show ¬ M.Y.Adj l j from mt Adj.symm ejl,
      ekl,show ¬ M.Y.Adj l k from mt Adj.symm ekl]
  · intro i
    fin_cases i <;> simp [dw,dv,di,dj,dk,dl]

set_option maxHeartbeats 4000000 in
private lemma disjointOwnersEdge {z w v i j k l : M.Vert} (hz : M.IsLowCenter z) (hc : 6 ≤ M.unitDeg z)
    (dz : M.demand z = 3)
    (dw : M.demand w = 2)
    (dv : M.demand v = 2)
    (di : M.demand i = 1)
    (dj : M.demand j = 1)
    (dk : M.demand k = 1)
    (dl : M.demand l = 1)
    (nwv : w ≠ v) (nij : i ≠ j) (nik : i ≠ k) (nil : i ≠ l) (njk : j ≠ k) (njl : j ≠ l) (nkl : k ≠ l)
    (ezw : M.Y.Adj z w)
    (ezv : M.Y.Adj z v)
    (ezi : M.Y.Adj z i)
    (ezj : M.Y.Adj z j)
    (ezk : M.Y.Adj z k)
    (ezl : M.Y.Adj z l)
    (ewv : M.Y.Adj w v)
    (ewi : M.Y.Adj w i)
    (ewj : M.Y.Adj w j)
    (ewk : ¬ M.Y.Adj w k)
    (ewl : ¬ M.Y.Adj w l)
    (evi : ¬ M.Y.Adj v i)
    (evj : ¬ M.Y.Adj v j)
    (evk : M.Y.Adj v k)
    (evl : M.Y.Adj v l) : False := by
  have nzw := diffDemand dz dw (by decide)
  have nzv := diffDemand dz dv (by decide)
  have nzi := diffDemand dz di (by decide)
  have nzj := diffDemand dz dj (by decide)
  have nzk := diffDemand dz dk (by decide)
  have nzl := diffDemand dz dl (by decide)
  have nwi := diffDemand dw di (by decide)
  have nwj := diffDemand dw dj (by decide)
  have nwk := diffDemand dw dk (by decide)
  have nwl := diffDemand dw dl (by decide)
  have nvi := diffDemand dv di (by decide)
  have nvj := diffDemand dv dj (by decide)
  have nvk := diffDemand dv dk (by decide)
  have nvl := diffDemand dv dl (by decide)
  have eij : ¬ M.Y.Adj i j := independent hz (by omega) ⟨di,ezi⟩ ⟨dj,ezj⟩ nij
  have eik : ¬ M.Y.Adj i k := independent hz (by omega) ⟨di,ezi⟩ ⟨dk,ezk⟩ nik
  have eil : ¬ M.Y.Adj i l := independent hz (by omega) ⟨di,ezi⟩ ⟨dl,ezl⟩ nil
  have ejk : ¬ M.Y.Adj j k := independent hz (by omega) ⟨dj,ezj⟩ ⟨dk,ezk⟩ njk
  have ejl : ¬ M.Y.Adj j l := independent hz (by omega) ⟨dj,ezj⟩ ⟨dl,ezl⟩ njl
  have ekl : ¬ M.Y.Adj k l := independent hz (by omega) ⟨dk,ezk⟩ ⟨dl,ezl⟩ nkl
  refine shortAt hz hc ![z,w,v,i,j,k,l] ?_ 0 rfl (by decide) {i,j,k,l} ?_ ?_
    [(0,1),(0,2),(1,2),(0,3),(0,4),(0,5),(0,6),(1,3),(1,4),(2,5),(2,6)] [0,0,1,1,1,2,2,3,4,5,6]
    (by decide) (by decide) ?_ (by decide) (by decide) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nzw,nzw.symm,
      nzv,nzv.symm,
      nzi,nzi.symm,
      nzj,nzj.symm,
      nzk,nzk.symm,
      nzl,nzl.symm,
      nwv,nwv.symm,
      nwi,nwi.symm,
      nwj,nwj.symm,
      nwk,nwk.symm,
      nwl,nwl.symm,
      nvi,nvi.symm,
      nvj,nvj.symm,
      nvk,nvk.symm,
      nvl,nvl.symm,
      nij,nij.symm,
      nik,nik.symm,
      nil,nil.symm,
      njk,njk.symm,
      njl,njl.symm,
      nkl,nkl.symm]
  · simp [nij,nik,nil,njk,njl,nkl]
  · intro i
    fin_cases i <;> simp [LoadedMinFailure.IsUnitVert,dz,dw,dv]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ezw,ezw.symm,
      ezv,ezv.symm,
      ezi,ezi.symm,
      ezj,ezj.symm,
      ezk,ezk.symm,
      ezl,ezl.symm,
      ewv,ewv.symm,
      ewi,ewi.symm,
      ewj,ewj.symm,
      ewk,show ¬ M.Y.Adj k w from mt Adj.symm ewk,
      ewl,show ¬ M.Y.Adj l w from mt Adj.symm ewl,
      evi,show ¬ M.Y.Adj i v from mt Adj.symm evi,
      evj,show ¬ M.Y.Adj j v from mt Adj.symm evj,
      evk,evk.symm,
      evl,evl.symm,
      eij,show ¬ M.Y.Adj j i from mt Adj.symm eij,
      eik,show ¬ M.Y.Adj k i from mt Adj.symm eik,
      eil,show ¬ M.Y.Adj l i from mt Adj.symm eil,
      ejk,show ¬ M.Y.Adj k j from mt Adj.symm ejk,
      ejl,show ¬ M.Y.Adj l j from mt Adj.symm ejl,
      ekl,show ¬ M.Y.Adj l k from mt Adj.symm ekl]
  · intro i
    fin_cases i <;> simp [dw,dv,di,dj,dk,dl]

/-! ### Triangle with independent leaves

Keep the entire vertex set U as the induction parameter. The same geometry is
used both before and after releasing one leaf. -/
private structure Fan (M : LoadedMinFailure D) (U : Finset M.Vert) (z a b : M.Vert) : Prop where
  hz : z ∈ U
  ha : a ∈ U
  hb : b ∈ U
  ab : M.Y.Adj a b
  za : M.Y.Adj z a
  zb : M.Y.Adj z b
  spoke : ∀ i ∈ U, i ≠ z → M.Y.Adj z i
  tip : ∀ i ∈ U, i ∉ triple z a b → ∀ j ∈ U, M.Y.Adj i j → j = z

variable {j : M.Vert}
private lemma Fan.size (f : Fan M U z a j) : 3 ≤ U.card := by
  have h := card_le_card (insert_subset f.hz (insert_subset f.ha
    (singleton_subset_iff.mpr f.hb)))
  simpa [f.ab.ne,f.za.ne,f.zb.ne] using h

private lemma Fan.connected (f : Fan M U z a j) : (subG M U).Connected := by
  have h (i : ↥U) : (subG M U).Reachable i ⟨z,f.hz⟩ := by
    by_cases e : i.val = z
    · exact (show i = ⟨z,f.hz⟩ from Subtype.ext e) ▸ Reachable.rfl
    exact Adj.reachable (show (subG M U).Adj i ⟨z,f.hz⟩ from (f.spoke _ i.2 e).symm)
  rw [connected_iff]
  exact ⟨fun i k => (h i).trans (h k).symm,⟨⟨z,f.hz⟩⟩⟩

private lemma Fan.remove (f : Fan M U z a j) (hy : y ∉ triple z a j) :
    Fan M (U.erase y) z a j := by
  simp only [triple,mem_insert,mem_singleton,not_or] at hy
  refine ⟨mem_erase.mpr ⟨Ne.symm hy.1,f.hz⟩,mem_erase.mpr ⟨Ne.symm hy.2.1,f.ha⟩,
    mem_erase.mpr ⟨Ne.symm hy.2.2,f.hb⟩,f.ab,f.za,f.zb,
    fun i hi => f.spoke i (mem_of_mem_erase hi),?_⟩
  exact fun i hi hn k hk => f.tip i (mem_of_mem_erase hi) hn k (mem_of_mem_erase hk)

private lemma Fan.deg (f : Fan M U z a j) (dz : d z = 2) (hd : ∀ i ∈ U, i ≠ z → d i = 1)
    (i) (hi : i ∈ U) : d i ≤ (neigh M U i).card := by
  by_cases h : i = z
  · subst i
    rw [dz]
    exact_mod_cast (one_lt_card.mpr ⟨a,mem_filter.mpr ⟨f.ha,f.za⟩,j,
      mem_filter.mpr ⟨f.hb,f.zb⟩,f.ab.ne⟩ : 1 < (neigh M U z).card)
  rw [hd i hi h]
  exact_mod_cast (card_pos.mpr ⟨z,mem_filter.mpr ⟨f.hz,(f.spoke i hi h).symm⟩⟩ :
    0 < (neigh M U i).card)

private lemma fanUnit (p : Patch M S q d) (f : Fan M U z a j)
    (hd : ∀ i ∈ U, d i = 1) (T) (ht : T ⊆ S) (hu : U ⊆ T) :
    4 * (U.card : ℤ) ≤ pot M d T := by
  induction U using Finset.strongInductionOn generalizing T with
  | _ U ih =>
    by_cases h : U ⊆ triple z a j
    · have h3 := card_le_card h
      simp [triple,f.za.ne,f.zb.ne,f.ab.ne] at h3
      have := (p.floor _ ht).2 (f.size.trans (card_le_card hu))
      omega
    obtain ⟨y,hy,hn⟩ := not_subset.mp h
    have f' := f.remove hn
    have hyz : y ≠ z := fun e => hn (mem_insert.mpr (.inl e))
    have hd' (i) (hi : i ∈ U.erase y) := hd i (mem_of_mem_erase hi)
    have hle := leaf p f'.connected hd' (notMem_erase y U) f'.hz (hd y hy)
      (fun i hi => ⟨f.tip y hy hn i (mem_of_mem_erase hi),
        fun e => e.symm ▸ (f.spoke y hy hyz).symm⟩)
      (ih _ (erase_ssubset hy) f' hd') T ht ((erase_subset _ _).trans hu) (hu hy)
    rw [card_erase_of_mem hy] at hle
    have := f.size
    omega

private lemma tipNeigh (f : Fan M U z a j) (hy : y ∈ U) (hn : y ∉ triple z a j) :
    neigh M U y = {z} := by
  ext i
  rw [mem_filter,mem_singleton]
  refine ⟨fun h => f.tip y hy hn i h.1 h.2,?_⟩
  rintro rfl
  exact ⟨f.hz,(f.spoke y hy (fun e => hn (mem_insert.mpr (.inl e)))).symm⟩

-- Positivity in a minimal failure forces a residual unit to retain every neighbor.
private lemma retain (p : Patch M B q (dem M B q)) (hb : B ⊆ T)
    (hi : x ∈ B) (hu : dem M T q x ≤ 1) :
    dem M B q x = 1 ∧ ∀ v ∈ T, M.Y.Adj x v → v ∈ B := by
  have h1 := p.pos x hi
  have h2 := diffNeigh M hb x
  unfold dem at h1 hu ⊢
  refine ⟨by omega,?_⟩
  intro v hv he
  by_contra hn
  have h3 := card_pos.mpr (show (neigh M (T \ B) x).Nonempty from
    ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,hn⟩,he⟩⟩)
  omega

private lemma fiveFloor (p : Patch M S q d) (h : T ⊆ S) (hy : y ∈ T) : 5 ≤ pot M d T := by
  have h1 := card_pos.mpr (show T.Nonempty from ⟨y,hy⟩)
  by_cases h3 : 3 ≤ T.card
  · have := (p.floor T h).2 h3; omega
  by_cases h2 : T.card = 2
  · have := (p.floor T h).1 h2; omega
  have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hy) (by rw [card_singleton]; omega)
  have e : inducedEdges M.Y {y} = 0 := by simpa [neigh,emptyEdges] using edgeInsert M ∅ y (notMem_empty _)
  have := p.pos y (h hy)
  rw [← he,pot,e,card_singleton,sum_singleton]
  omega

-- After exempting y, a minimal failure B cannot miss the whole fan by
-- minimality of S. Every surviving fan vertex has demand one, so B contains
-- the entire smaller fan. Its unit-leaf lower bound exceeds the excess budget.
private lemma fanRelease (p : Patch M S q d) (m : MinSet M S U d 0)
    (f : Fan M U z a j) (dz : d z = 2) (hd : ∀ i ∈ U, i ≠ z → d i = 1)
    (hy : y ∈ U) (hn : y ∉ triple z a j) (hlt : pot M d S < 4 * (U.card : ℤ) - 11)
    (ht : T ⊆ S) (hu : U ⊆ T) (he : ∀ i ∈ T, dem M T b i = d i)
    (ho : over M b T ≤ pot M d S + 12)
    (cap : ∀ i ∈ T, i ∉ U → b i ≤ 7) (by' : 1 ≤ b y)
    (hf : failsOn M T (fun i => b i - if i = y then 1 else 0)) : False := by
  classical
  let g := fun i => b i - if i = y then 1 else 0
  have small := lt_of_le_of_lt (card_le_card ht) p.small
  have hb (i) (hi : i ∈ T) : g i ≤ 10 := by
    by_cases h : i ∈ U
    · have h1 := f.deg dz hd i h
      have h2 := diffNeigh M hu i
      have h3 := he i hi
      unfold dem at h3
      unfold g; omega
    · exact (Nat.sub_le _ _).trans ((cap i hi h).trans (by decide))
  have bound (i) (hi : i ∈ T) : dem M T g i ≤ (deg D i.val : ℤ) - 10 := by
    apply le_trans _ (p.bound i (ht hi))
    rw [← he i hi]
    unfold dem g; omega
  obtain ⟨B,hB,⟨w,hw⟩,p'⟩ := minimalFailure M T g small hb bound hf
  have hyz : y ≠ z := fun e => hn (mem_insert.mpr (.inl e))
  have hyB : y ∉ B := by
    intro h
    have h1 := (p'.pos _ h).trans (demMono M g hB y)
    have h2 := (he _ (hu hy)).trans (hd y hy hyz)
    simp only [dem,g,↓reduceIte] at h1 h2
    omega
  have hcost : over M g B = over M b T - pot M d (T \ B) := by
    have h := potComplement M b T (T \ B) sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hB] at h
    have h1 : pot M (dem M T b) (T \ B) = pot M d (T \ B) := by
      unfold pot
      rw [sum_congr (s₁ := T \ B) (f := dem M T b) (g := d) rfl
        (fun v hv => he v (mem_sdiff.mp hv).1)]
    have h2 : over M g B = over M b B := by
      unfold over
      rw [sum_congr (s₁ := B) (f := fun i => (g i : ℤ)) (g := fun i => (b i : ℤ)) rfl
        (fun i hi => by simp [g,show i ≠ y from fun e => hyB (e ▸ hi)])]
    omega
  have meet : ∃ i ∈ B, i ∈ U := by
    by_contra! hn
    have h1 := cap w (hB hw) (hn _ hw)
    have h2 := p'.pos w hw
    have h3 : neigh M B w ⊆ B := filter_subset _ _
    have h4 := card_le_card h3
    unfold dem g at h2
    have h5 := (p'.floor B Subset.rfl).2 (by omega)
    rw [p'.total] at h5
    have h6 := m.lt (T \ B) (sdiff_subset.trans ht)
      (fun i hi => mem_sdiff.mpr ⟨hu hi,fun e => hn _ e hi⟩) (Nat.zero_le _)
      (by rw [card_sdiff_of_subset hB]; have := card_le_card ht
          have := card_le_card hB; have := card_pos.mpr (show B.Nonempty from ⟨w,hw⟩); omega)
    omega
  have unit (i) (hi : i ∈ U.erase y) : dem M (T.erase y) g i ≤ 1 := by
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have h1 := he i (hu hi)
    have h2 := neighInsert M (T.erase y) i y (notMem_erase _ _)
    rw [insert_erase (hu hy)] at h2
    have h3 : g i = b i := by simp [g,ne]
    unfold dem at h1 ⊢
    rw [h3]
    by_cases h : i = z
    · subst i; rw [ite_eq_left (f.spoke y hy hyz).symm] at h2; omega
    · have := hd i hi h; split_ifs at h2 <;> omega
  have sub : U.erase y ⊆ T.erase y := erase_subset_erase _ hu
  have h' := avoid hB hyB
  have f' := f.remove hn
  have hz : z ∈ B := by
    obtain ⟨i,hi,hi'⟩ := meet
    by_cases e : i = z
    · exact e ▸ hi
    exact (retain p' h' hi (unit i (mem_erase.mpr ⟨fun h => hyB (h ▸ hi),hi'⟩))).2
      _ (sub f'.hz) (f.spoke i hi' e).symm
  have full : U.erase y ⊆ B := by
    intro i hi
    by_cases e : i = z
    · exact e.symm ▸ hz
    exact (retain p' h' hz (unit z f'.hz)).2 i (sub hi) (f'.spoke i hi e)
  have hl := fanUnit p' f' (fun i hi => (retain p' h' (full hi) (unit i hi)).1) B Subset.rfl full
  rw [card_erase_of_mem hy,p'.total] at hl
  have h5 := fiveFloor p (sdiff_subset.trans ht) (mem_sdiff.mpr ⟨hu hy,hyB⟩)
  have := f.size
  omega

private lemma fanBoundary (p : Patch M S q d) (m : MinSet M S U d 0)
    (f : Fan M U z a j) (dz : d z = 2) (hd : ∀ i ∈ U, i ≠ z → d i = 1)
    (hy : y ∈ U) (hn : y ∉ triple z a j) (hlt : pot M d S < 4 * (U.card : ℤ) - 11) :
    (∀ i ∈ extN M S U y, q y ≤ q i) ∧ M.Y.IsClique (extN M S U y : Set M.Vert) := by
  have h := m.sub
  have hs : 0 < S.card := card_pos.mpr ⟨y,h hy⟩
  have cap (T : Finset M.Vert) (b : M.Vert → ℕ) (sub : U ⊆ T)
      (he : ∀ i ∈ T, dem M T b i = d i) (hc : ∀ i ∈ T, i ∉ U → b i ≤ 7)
      (i) (hi : i ∈ T) : b i ≤ 10 := by
    by_cases e : i ∈ U
    · have h1 := f.deg dz hd i e
      have h2 := diffNeigh M sub i
      have h3 := he i hi
      unfold dem at h3
      omega
    exact (hc i hi e).trans (by decide)
  have hf := p.fail ⟨y,h hy⟩
  constructor
  · intro r hr
    obtain ⟨hr,hr',e⟩ := memExt.mp hr
    by_contra! lt
    let b := boost M q r
    have eq (i) (hi : i ∈ S.erase r) : dem M (S.erase r) b i = d i :=
      (demErase hr i).trans (p.eq _ (mem_of_mem_erase hi))
    have hc (i) (hi : i ∈ S.erase r) (hn : i ∉ U) : b i ≤ 7 := by
      have := m.out p hs (mem_of_mem_erase hi) hn
      unfold b boost; split_ifs <;> omega
    have hg := deleteOne hf p.cap r hr {y} (singleton_subset_iff.mpr (h hy))
      (by simp) (by simp [e,lt]) (cap _ _ (avoid h hr') eq hc)
    exact fanRelease p m f dz hd hy hn hlt (erase_subset _ _) (avoid h hr') eq
      (by unfold b; rw [overErase hr,p.total]; omega) hc (by simp [b,boost,e])
      (by simpa only [mem_singleton] using hg)
  intro r hr s hs' hrs
  by_contra miss
  obtain ⟨hr,hr',e⟩ := memExt.mp hr
  obtain ⟨hs',hs'',e'⟩ := memExt.mp hs'
  let T := (S.erase r).erase s
  let b := boost M (boost M q r) s
  have sub := avoid (avoid h hr') hs''
  have hT : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hs0 := mem_erase.mpr ⟨hrs.symm,hs'⟩
  have eq (i) (hi : i ∈ T) : dem M T b i = d i := by
    unfold T b
    rw [demErase hs0,demErase hr,p.eq i (hT hi)]
  have hc (i) (hi : i ∈ T) (hn : i ∉ U) : b i ≤ 7 := by
    have := m.out p hs (hT hi) hn
    unfold b boost; split_ifs <;> omega
  have hg := pairFail hf p.cap hr hs' (h hy) hrs miss e e'
    (by have := m.out p hs hr hr'; have := m.out p hs hs' hs''; omega)
    (cap T b sub eq hc)
  exact fanRelease p m f dz hd hy hn hlt hT sub eq
    (by unfold b T; rw [overErase hs0,overErase hr,p.total]; omega)
    hc (by simp [b,boost,e,e']) hg

private lemma fanDouble (p : Patch M S q d) (f : Fan M U z a j)
    (dz : d z = 2) (hd : ∀ i ∈ U, i ≠ z → d i = 1)
    (T) (ht : T ⊆ S) (hu : U ⊆ T) : 4 * (U.card : ℤ) - 11 ≤ pot M d T := by
  induction U using Finset.strongInductionOn generalizing T with
  | _ U ih =>
    by_cases h : U ⊆ triple z a j
    · have h3 := card_le_card h
      simp [triple,f.za.ne,f.zb.ne,f.ab.ne] at h3
      have := (p.floor _ ht).2 (f.size.trans (card_le_card hu))
      omega
    obtain ⟨y,hy,hn⟩ := not_subset.mp h
    obtain ⟨X,hX,b,p',m,hb⟩ := minBlock p (f.deg dz hd) (hu.trans ht) ht hu
    by_contra! fail
    obtain ⟨hq,hc⟩ := fanBoundary p' m f dz hd hy hn (hb.trans_lt fail)
    let C := insert y (extN M X U y)
    have hC : C ⊆ X := insert_subset (m.sub hy) (fun _ h => (memExt.mp h).1)
    have hcl := closedClique hc
    have hc8 := cliqueBound M C hcl
    have hne : y ∉ extN M X U y := fun h => (memExt.mp h).2.1 hy
    have hl : C.card = (extN M X U y).card + 1 := card_insert_of_notMem hne
    have h2 := extCard p' m.sub hy (hd y hy (fun e => hn (mem_insert.mpr (.inl e))))
    rw [tipNeigh f hy hn,card_singleton] at h2
    have hc4 := costFour (show C.card + b y = 11 by omega) (by omega) hc8
    have hcost := cliqueCost p' hC hcl (a := b y) (by
      intro w hw; rcases mem_insert.mp hw with rfl|hw; exact le_rfl; exact hq w hw)
    have hm := ih _ (erase_ssubset hy) (f.remove hn) (fun i hi => hd i (mem_of_mem_erase hi))
      (X \ C) (sdiff_subset.trans (hX.trans ht)) (by
        intro i hi
        obtain ⟨ne,hi⟩ := mem_erase.mp hi
        refine mem_sdiff.mpr ⟨m.sub hi,?_⟩
        intro h
        exact (memExt.mp ((mem_insert.mp h).resolve_left ne)).2.1 hi)
    rw [card_erase_of_mem hy] at hm
    have := f.size
    omega

private lemma leavesBound (p : Patch M S q d) (L : Finset M.Vert)
    (dz : d z = 2) (da : d a = 1) (dj : d j = 1)
    (ab : M.Y.Adj a j) (za : M.Y.Adj z a) (zj : M.Y.Adj z j)
    (nz : z ∉ L) (na : a ∉ L) (nj : j ∉ L)
    (hl : ∀ i ∈ L, d i = 1 ∧ M.Y.Adj z i ∧ ¬ M.Y.Adj a i ∧ ¬ M.Y.Adj j i)
    (hi : M.Y.IsIndepSet (L : Set M.Vert))
    (T) (ht : T ⊆ S) (hz : z ∈ T) (ha : a ∈ T) (hj : j ∈ T) (hL : L ⊆ T) :
    4 * (L.card : ℤ) + 1 ≤ pot M d T := by
  classical
  let U := insert z (insert a (insert j L))
  have hu : U ⊆ T := insert_subset hz (insert_subset ha (insert_subset hj hL))
  have hc : U.card = L.card + 3 := by simp [U,nz,na,nj,za.ne,zj.ne,ab.ne]
  have hd (i) (hi : i ∈ U) (ne : i ≠ z) : d i = 1 ∧ M.Y.Adj z i := by
    rcases mem_insert.mp hi with h|hi
    · contradiction
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨da,za⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨dj,zj⟩
    exact ⟨(hl _ hi).1,(hl _ hi).2.1⟩
  have f : Fan M U z a j := by
    refine ⟨by simp [U],by simp [U],by simp [U],ab,za,zj,fun i hi ne => (hd _ hi ne).2,?_⟩
    intro i h hn k hk e
    have hil : i ∈ L := by simp [U] at h; simp [triple] at hn; tauto
    rcases mem_insert.mp hk with h|hk
    · exact h
    rcases mem_insert.mp hk with rfl|hk
    · exact ((hl _ hil).2.2.1 e.symm).elim
    rcases mem_insert.mp hk with rfl|hk
    · exact ((hl _ hil).2.2.2 e.symm).elim
    exact (hi hil hk e.ne e).elim
  have := fanDouble p f dz (fun i h ne => (hd i h ne).1) _ ht hu
  omega

end
end Crowded
open Crowded Finset

/-- The path vanishing argument works with a planar cover of the restriction itself. -/
theorem four_path_zero_charge_on_layers {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D)
    (D₁ D₂ : SimpleGraph M.Vert) (hP₁ : IsPlanar D₁) (hP₂ : IsPlanar D₂)
    (h : M.Y ≤ D₁ ⊔ D₂)
    (R : ProperChargedRestriction M) (hCard : 5 ≤ R.fVerts.card) (hH : R.H ≤ 18)
    (u₁ u₂ u₃ u₄ : R.FVert)
    (hUnits : R.IsCUnit u₁ ∧ R.IsCUnit u₂ ∧ R.IsCUnit u₃ ∧ R.IsCUnit u₄)
    (hPath : IsInducedPath R.F [u₁, u₂, u₃, u₄])
    (hSameLayer :
      (D₁.Adj u₁.1 u₂.1 ∧ D₁.Adj u₂.1 u₃.1 ∧ D₁.Adj u₃.1 u₄.1) ∨
      (D₂.Adj u₁.1 u₂.1 ∧ D₂.Adj u₂.1 u₃.1 ∧ D₂.Adj u₃.1 u₄.1)) :
    R.charge u₁ = 0 ∧ R.charge u₂ = 0 ∧ R.charge u₃ = 0 ∧ R.charge u₄ = 0 := by
  classical
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hUnits
  have hn := hPath.1
  simp at hn
  have l : Four M (demands R) u₁.val u₂.val u₃.val u₄.val := by
    have d₁ := (deq R u₁).trans h₁
    have d₂ := (deq R u₂).trans h₂
    have d₃ := (deq R u₃).trans h₃
    have d₄ := (deq R u₄).trans h₄
    exact ⟨⟨d₁,d₂,d₃,(hPath.2 0 1).mpr (.inl rfl),(hPath.2 1 2).mpr (.inl rfl),
      fun e => hn.1.2.1 (Subtype.ext e),fun e => (by decide : ¬ (0 + 1 = 2 ∨ 2 + 1 = 0))
        ((hPath.2 0 2).mp e)⟩,
      ⟨d₂,d₃,d₄,(hPath.2 1 2).mpr (.inl rfl),(hPath.2 2 3).mpr (.inl rfl),
      fun e => hn.2.1.2 (Subtype.ext e),fun e => (by decide : ¬ (1 + 1 = 3 ∨ 3 + 1 = 1))
        ((hPath.2 1 3).mp e)⟩,
      fun e => hn.1.2.2 (Subtype.ext e),fun e => (by decide : ¬ (0 + 1 = 3 ∨ 3 + 1 = 0))
        ((hPath.2 0 3).mp e)⟩
  simp only [← qeq]
  refine zeroFour (original R) l hCard (insert_subset u₁.property (insert_subset u₂.property
    (insert_subset u₃.property (singleton_subset_iff.mpr u₄.property)))) ((originalH R).le.trans hH) ?_
  rcases hSameLayer with e|e
  · exact contractPath hP₁ hP₂ h l e
  · rw [sup_comm] at h
    exact contractPath hP₂ hP₁ h l e

/-- **Lemma: Induced Four-Vertex Residual Unit
    Paths Inside One Planar Layer Have Zero Charge at Excess $\le 18$.** -/
theorem single_layer_four_path_zero_charge {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D)
    (D₁ D₂ : SimpleGraph V) (hP₁ : IsPlanar D₁) (hP₂ : IsPlanar D₂)
    (hDisj : Disjoint D₁ D₂) (hSup : D₁ ⊔ D₂ = D)
    (R : ProperChargedRestriction M) (hCard : 5 ≤ R.fVerts.card) (hH : R.H ≤ 18)
    (u₁ u₂ u₃ u₄ : R.FVert)
    (hUnits : R.IsCUnit u₁ ∧ R.IsCUnit u₂ ∧ R.IsCUnit u₃ ∧ R.IsCUnit u₄)
    (hPath : IsInducedPath R.F [u₁, u₂, u₃, u₄])
    (hSameLayer :
      (D₁.Adj u₁.1.1 u₂.1.1 ∧ D₁.Adj u₂.1.1 u₃.1.1 ∧ D₁.Adj u₃.1.1 u₄.1.1) ∨
      (D₂.Adj u₁.1.1 u₂.1.1 ∧ D₂.Adj u₂.1.1 u₃.1.1 ∧ D₂.Adj u₃.1.1 u₄.1.1)) :
    R.charge u₁ = 0 ∧ R.charge u₂ = 0 ∧ R.charge u₃ = 0 ∧ R.charge u₄ = 0 := by
  have p₁ := isPlanar_induce_and_deleteEdges.{_,0}.2.2.1 D₁ (M.verts : Set V) hP₁
  have p₂ := isPlanar_induce_and_deleteEdges.{_,0}.2.2.1 D₂ (M.verts : Set V) hP₂
  -- A cover suffices here, even if the two layers overlap.
  have h : M.Y ≤ D₁.induce (M.verts : Set V) ⊔ D₂.induce (M.verts : Set V) := by
    intro i j e
    change D.Adj i.val j.val at e
    exact (show D ≤ D₁ ⊔ D₂ from hSup.ge) e
  exact four_path_zero_charge_on_layers M _ _ p₁ p₂ h R hCard hH u₁ u₂ u₃ u₄ hUnits hPath hSameLayer

/-- **Lemma: Independence, Common-Neighborhood
    Cliques, and At-Most-One Shared Double at Crowded Low Centers ($l_z \ge 5, 6$).** -/
theorem crowded_low_center_cliques_and_sharing {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (z : M.Vert) (hz : M.IsLowCenter z) :
    (5 ≤ M.unitDeg z →
      M.Y.IsIndepSet { x : M.Vert | M.IsUnitVert x ∧ M.Y.Adj z x } ∧
      ∀ x : M.Vert, M.IsUnitVert x → M.Y.Adj z x →
        M.Y.IsClique { w : M.Vert | M.Y.Adj z w ∧ M.Y.Adj x w }) ∧
    (6 ≤ M.unitDeg z →
      Nat.card { w : M.Vert //
        M.IsDoubleVert w ∧ M.Y.Adj z w ∧
        2 ≤ Nat.card { x : M.Vert // M.IsUnitVert x ∧ M.Y.Adj z x ∧ M.Y.Adj w x } } ≤ 1) := by
  classical
  refine ⟨fun h => ⟨independent hz h,fun _ hx e => commonClique hz h hx e⟩,?_⟩
  intro h
  by_contra! hbad
  rw [Nat.card_eq_fintype_card] at hbad
  obtain ⟨⟨⟨w,dw,zw,hw⟩,⟨v,dv,zv,hv⟩,ne⟩⟩ := Fintype.one_lt_card_iff_nontrivial.mp hbad
  have nwv : w ≠ v := fun e => ne (Subtype.ext e)
  let P := fun a i => M.IsUnitVert i ∧ M.Y.Adj z i ∧ M.Y.Adj a i
  have two (a) (ha : 2 ≤ Nat.card {i // P a i}) : ∃ i j, i ≠ j ∧ P a i ∧ P a j := by
    rw [Nat.card_eq_fintype_card] at ha
    obtain ⟨⟨i,j,ne⟩⟩ := Fintype.one_lt_card_iff_nontrivial.mp ha
    exact ⟨i,j,fun e => ne (Subtype.ext e),i.property,j.property⟩
  have other (a) (ha : 2 ≤ Nat.card {i // P a i}) (i) : ∃ j, i ≠ j ∧ P a j := by
    obtain ⟨j,k,n,hj,hk⟩ := two a ha
    by_cases he : i = j
    · subst i; exact ⟨k,n,hk⟩
    exact ⟨j,he,hj⟩
  by_cases overlap : ∃ i, P w i ∧ M.Y.Adj v i
  · obtain ⟨i,⟨di,zi,wi⟩,vi⟩ := overlap
    have wv := commonClique hz (by omega) di zi ⟨zw,wi.symm⟩ ⟨zv,vi.symm⟩ nwv
    have unique (j) (nij : i ≠ j) (dj : M.IsUnitVert j) (zj : M.Y.Adj z j)
        (wj : M.Y.Adj w j) (vj : M.Y.Adj v j) : False := by
      have hn := independent hz (by omega) ⟨di,zi⟩ ⟨dj,zj⟩ nij
      have hc := common_double_clique_lt_demand_sum M i j nij hn {w,v} (by
        intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact ⟨dw,wi.symm,wj.symm⟩
        · rw [mem_singleton.mp ha]; exact ⟨dv,vi.symm,vj.symm⟩) (by simp [wv])
      rw [card_pair nwv,show M.demand i = 1 from di,show M.demand j = 1 from dj] at hc
      omega
    obtain ⟨j,nij,dj,zj,wj⟩ := other w hw i
    obtain ⟨k,nik,dk,zk,vk⟩ := other v hv i
    have nvj := unique j nij dj zj wj
    have nwk : ¬ M.Y.Adj w k := fun e => unique k nik dk zk e vk
    exact overlappingOwners hz h hz dw dv di dj dk nwv nij nik (fun e => nvj (e.symm ▸ vk))
      zw zv zi zj zk wv wi wj nwk vi nvj vk
  obtain ⟨i,j,nij,⟨di,zi,wi⟩,dj,zj,wj⟩ := two w hw
  obtain ⟨k,l,nkl,⟨dk,zk,vk⟩,dl,zl,vl⟩ := two v hv
  have nvi : ¬ M.Y.Adj v i := fun e => overlap ⟨i,⟨di,zi,wi⟩,e⟩
  have nvj : ¬ M.Y.Adj v j := fun e => overlap ⟨j,⟨dj,zj,wj⟩,e⟩
  have nwk : ¬ M.Y.Adj w k := fun e => overlap ⟨k,⟨dk,zk,e⟩,vk⟩
  have nwl : ¬ M.Y.Adj w l := fun e => overlap ⟨l,⟨dl,zl,e⟩,vl⟩
  have nik : i ≠ k := fun e => nwk (e ▸ wi)
  have nil : i ≠ l := fun e => nwl (e ▸ wi)
  have njk : j ≠ k := fun e => nwk (e ▸ wj)
  have njl : j ≠ l := fun e => nwl (e ▸ wj)
  by_cases wv : M.Y.Adj w v
  · exact disjointOwnersEdge hz h hz dw dv di dj dk dl nwv nij nik nil njk njl nkl
      zw zv zi zj zk zl wv wi wj nwk nwl nvi nvj vk vl
  exact disjointOwnersNonedge hz h hz dw dv di dj dk dl nwv nij nik nil njk njl nkl
    zw zv zi zj zk zl wv wi wj nwk nwl nvi nvj vk vl

/-- **Lemma: Potential $\ge 4t + 1$ for a
    Residual Double With a Residual Unit Edge and $t$ Independent Leaves.** -/
theorem double_with_unit_edge_and_leaves_potential {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    (∀ (R : ProperChargedRestriction M) (z a b : R.FVert) (leaves : Finset R.FVert),
      R.IsCDouble z → R.IsCUnit a → R.IsCUnit b →
      R.F.Adj a b → R.F.Adj z a → R.F.Adj z b →
      z ∉ leaves → a ∉ leaves → b ∉ leaves →
      (∀ y ∈ leaves, R.IsCUnit y ∧ R.F.Adj z y ∧ ¬ R.F.Adj a y ∧ ¬ R.F.Adj b y) →
      R.F.IsIndepSet (leaves : Set R.FVert) →
      ∀ S : Finset R.FVert, z ∈ S → a ∈ S → b ∈ S → leaves ⊆ S →
        4 * (leaves.card : ℤ) + 1 ≤ R.piPot S) ∧
    (∀ (x z a b : M.Vert),
      M.IsIsolatedUnit x → M.load x = 0 →
      M.IsLowCenter z → M.Y.Adj x z → 6 ≤ M.unitDeg z →
      M.IsDoubleVert a → M.IsDoubleVert b → a ≠ b →
      M.Y.Adj x a → M.Y.Adj x b → M.Y.Adj z a → M.Y.Adj z b →
      ¬ (M.IsExclusiveAt z a x ∧ M.IsExclusiveAt z b x)) := by
  classical
  constructor
  · intro R z a b L dz da db ab za zb nz na nb hl hi S hz ha hb hL
    rw [← liftPot]
    have hc : (liftS R L).card = L.card := card_map _
    rw [← hc]
    refine leavesBound (original R) (liftS R L) ((deq R z).trans dz)
      ((deq R a).trans da) ((deq R b).trans db) ab za zb
      (mt liftMem.mp nz) (mt liftMem.mp na) (mt liftMem.mp nb) ?_ ?_
      _ (liftSub R S) (liftMem.mpr hz) (liftMem.mpr ha) (liftMem.mpr hb) ?_
    · intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
      obtain ⟨dv,e,na,nb⟩ := hl v hv
      exact ⟨(deq R v).trans dv,e,na,nb⟩
    · intro i hi' j hj' ne
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hi'
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hj'
      exact hi hv hw (fun e => ne (congrArg Subtype.val e))
    · intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
      exact liftMem.mpr (hL hv)
  rintro x z a b hx h0 hz xz h6 da db ne xa xb za zb ⟨exA,exB⟩
  have ab := commonClique hz (by omega) hx.1 xz.symm ⟨za,xa⟩ ⟨zb,xb⟩ ne
  obtain ⟨i,j,hi,hj,ij,hn,xi,xj⟩ := outsidePair hx.1 {z,a,b}
    (by simp [h0,za.ne,zb.ne,ne])
  simp only [mem_insert,mem_singleton,not_or] at hi hj
  obtain ⟨R,_,h18,mem,charge⟩ := (residual_unit_leaf_potential M).2.2 x i j hx ij hn xi xj
  have res (u) (hu : u ∈ R.fVerts) :
      demands R u = M.demand u - (if M.Y.Adj x u then 1 else 0) := by
    let T := ((univ : Finset M.Vert).erase i).erase j
    let q := boost M (boost M M.load i) j
    have e : R.fVerts = T.erase x := by ext w; rw [mem]; simp [T]; tauto
    have he : charges R u = q u := by
      rw [qeq R ⟨u,hu⟩,charge]; simp [q,boost,add_assoc]
    have eq : dem M T q u = M.demand u := by
      unfold T q
      rw [demErase (mem_erase.mpr ⟨ij.symm,mem_univ j⟩),demErase (mem_univ i),dem,← degAll]
      rfl
    have h := neighInsert M (T.erase x) u x (notMem_erase _ _)
    rw [insert_erase (show x ∈ T by simp [T,xi.ne,xj.ne])] at h
    unfold demands dem
    rw [he,e,← eq,dem,h]
    split_ifs <;> omega
  have hzR := (mem z).mpr ⟨xz.ne.symm,Ne.symm hi.1,Ne.symm hj.1⟩
  have haR := (mem a).mpr ⟨xa.ne.symm,Ne.symm hi.2.1,Ne.symm hj.2.1⟩
  have hbR := (mem b).mpr ⟨xb.ne.symm,Ne.symm hi.2.2,Ne.symm hj.2.2⟩
  have dz : demands R z = 2 := by rw [res z hzR,show M.demand z = 3 from hz,ite_eq_left xz]; decide
  have da' : demands R a = 1 := by rw [res a haR,show M.demand a = 2 from da,ite_eq_left xa]; decide
  have db' : demands R b = 1 := by rw [res b hbR,show M.demand b = 2 from db,ite_eq_left xb]; decide
  let L := (unitsAt M z).erase x
  have info (y) (hy : y ∈ L) : y ≠ x ∧ M.IsUnitVert y ∧ M.Y.Adj z y :=
    ⟨(mem_erase.mp hy).1,memAt.mp (mem_of_mem_erase hy)⟩
  have sub : L ⊆ R.fVerts := by
    intro y hy
    obtain ⟨ne,dy,_⟩ := info y hy
    exact (mem y).mpr ⟨ne,fun e => hx.2 y dy (e.symm ▸ xi),fun e => hx.2 y dy (e.symm ▸ xj)⟩
  have cost := leavesBound (original R) L dz da' db' ab za zb
    (fun h => (info z h).2.2.ne rfl)
    (fun h => (by have h1 : M.demand a = 1 := (info a h).2.1; unfold LoadedMinFailure.IsDoubleVert at da; omega))
    (fun h => (by have h1 : M.demand b = 1 := (info b h).2.1; unfold LoadedMinFailure.IsDoubleVert at db; omega))
    (by
      intro y hy
      obtain ⟨ne,dy,zy⟩ := info y hy
      exact ⟨by rw [res y (sub hy),ite_eq_right (hx.2 y dy),show M.demand y = 1 from dy]; decide,
        zy,mt (exA y dy zy).mp ne,mt (exB y dy zy).mp ne⟩)
    (fun u hu v hv => independent hz (by omega) (info u hu).2 (info v hv).2)
    R.fVerts Subset.rfl hzR haR hbR sub
  rw [originalH] at cost
  have hc : L.card = M.unitDeg z - 1 := card_erase_of_mem (memAt.mpr ⟨hx.1,xz.symm⟩)
  omega

end EarthMoon
