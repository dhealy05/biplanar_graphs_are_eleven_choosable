import EarthMoon.Polynomial.Master
import EarthMoon.Polynomial.Merging
import EarthMoon.Polynomial.CappedRing
import EarthMoon.Polynomial.LoadedMin
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Residual Unit Leaf Potentials, Shared Unit Triangles, and Three-Unit Paths

Main declarations:
- `EarthMoon.residual_unit_leaf_potential`
- `EarthMoon.two_unit_triangles_excess_ge_eighteen`
- `EarthMoon.three_unit_path_charge_thresholds`
- `EarthMoon.three_unit_path_strict_exterior_fifteen`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

open Finset
namespace LeafPath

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

-- A minimal failing subset is nonpaying. Its positive demands and charge ceiling
-- give at least three vertices, so the potential floor applies to the whole subset.
private lemma witness (S : Finset M.Vert) (q : M.Vert → ℕ)
    (hs : S.card < M.verts.card) (hq : ∀ v ∈ S, q v ≤ 10 ∧ (1 ≤ dem M S q v → q v ≤ 9))
    (hd : ∀ v ∈ S, dem M S q v ≤ (deg D v.val : ℤ) - 10) (hf : failsOn M S q) :
    ∃ Z ⊆ S, 3 ≤ Z.card ∧ 12 ≤ over M q Z ∧ ∀ v ∈ Z, 1 ≤ dem M Z q v := by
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
    have := (hq v.val (hz' v.property)).1
    unfold a
    omega
  rw [he] at ht
  let R : ProperChargedRestriction M := {
    fVerts := Z
    proper := lt_of_le_of_lt (card_le_card hz') hs
    charge := fun v => q v.val
    charge_le_ten := fun v => (hq v.val (hz' v.property)).1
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
  obtain ⟨u,hu⟩ := hn
  have hc : 3 ≤ Z.card := by
    have hp := ht.1 ⟨u,hu⟩
    have hh' : (deg (subG M Z) ⟨u,hu⟩ : ℤ) - a ⟨u,hu⟩ = dem M Z q u :=
      (congrFun he _).trans (demDegree M q Z ⟨u,hu⟩)
    rw [hh'] at hp
    have he : neigh M Z u ⊆ Z.erase u := by
      intro v hv
      exact mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
    have hh := card_le_card he
    rw [card_erase_of_mem hu] at hh
    have := (hq u (hz' hu)).2 (hp.trans (demMono M q hz' u))
    change 1 ≤ dem M Z q u at hp
    unfold dem at hp
    omega
  refine ⟨Z,hz',hc,?_,fun v hv => ?_⟩
  case refine_2 =>
    rw [← demDegree M q Z ⟨v,hv⟩]
    exact (congrFun he ⟨v,hv⟩) ▸ ht.1 ⟨v,hv⟩
  rw [← potFull]
  exact (floorR M R q (fun _ => rfl) Z Subset.rfl).2 hc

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

private lemma noPayOfFail (hf : failsOn M S q) (hc : S.card < M.verts.card)
    (hq : ∀ v ∈ S, q v ≤ 9) (hd : ∀ v ∈ S, dem M S q v ≤ (deg D v.val : ℤ) - 10)
    (hp : ∀ v ∈ S, 1 ≤ dem M S q v)
    (hs : ∀ Z ⊆ S, Z.card + 2 ≤ S.card → over M q Z ≤ 11) :
    NoPay M S (dem M S q) := by
  classical
  intro A h
  let a : ↥S → ℤ := fun v => ((10 - q v.val : ℕ) : ℤ)
  have he (v : ↥S) : (deg (subG M S) v : ℤ) - a v = dem M S q v.val := by
    rw [← demDegree M q S v]
    have := hq _ v.property
    unfold a
    omega
  have hc2 : 2 ≤ A.card := by
    by_contra! hh
    have hn := card_pos.mpr h.1
    obtain ⟨v,hv⟩ := card_eq_one.mp (show A.card = 1 by omega)
    subst A
    let G := (subG M S).induce (↑({v} : Finset ↥S) : Set ↥S)
    have hi : IsEmpty G.edgeSet := by
      constructor
      intro e
      let w := (anyOrient G).chooseDart e
      exact w.adj.ne (Subtype.ext ((mem_singleton.mp w.fst.property).trans
        (mem_singleton.mp w.snd.property).symm))
    obtain ⟨t,ht,ht'⟩ := h.2 (anyOrient G)
    have h1 : graphPolynomial G (anyOrient G) = 1 := by simp [graphPolynomial]
    change (graphPolynomial G _).coeff t ≠ 0 at ht
    rw [h1,coeff_one] at ht
    have ht0 : t = 0 := by by_contra hh'; simp [hh'] at ht
    subst t
    have hz := ht' ⟨v,mem_singleton_self v⟩
    change dem M S q v.val ≤ 0 at hz
    have := hp _ v.property
    omega
  let W := A.map ⟨Subtype.val,Subtype.val_injective⟩
  have hW : W ⊆ S := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    exact w.property
  let e := flatSub M S (A : Set ↥S)ᶜ (S \ W) (by
    intro v
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := mem_sdiff.mp h
      exact ⟨⟨v,h1⟩,fun h => h2 (mem_map.mpr ⟨_,h,rfl⟩),rfl⟩
    · rintro ⟨w,hw,rfl⟩
      refine mem_sdiff.mpr ⟨w.property,?_⟩
      intro h
      obtain ⟨z,hz,hzw⟩ := mem_map.mp h
      exact hw ((show z = w from Subtype.ext hzw) ▸ hz))
  have hh : GraphCapSurvivesInt ((subG M S).induce (A : Set ↥S)ᶜ)
      (fun u => a u.val) := by
    apply survives_of_not_fail
    intro hg
    have h1 : S \ W ⊆ S := sdiff_subset
    have hw : failsOn M (S \ W) q := failIso e _ _ (fun _ => rfl) hg
    obtain ⟨Z,hz,_,h12,_⟩ := witness M (S \ W) q (lt_of_le_of_lt (card_le_card h1) hc)
      (fun v hv => ⟨(hq v (h1 hv)).trans (by decide),fun _ => hq v (h1 hv)⟩) (fun v hv =>
        (demMono M q h1 v).trans (hd v (h1 hv))) hw
    have h2 := card_le_card hz
    rw [card_sdiff_of_subset hW,show W.card = A.card from card_map _] at h2
    have h3 := card_le_card hW
    rw [show W.card = A.card from card_map _] at h3
    have := hs Z (hz.trans h1) (by omega)
    omega
  have hsurv : GraphCapSurvivesInt (subG M S) a := by
    apply (reciprocal_reversal_and_cut_gluing (subG M S)).2.1 a A
    · convert! hh using 1
    · right
      rw [show (fun v => (deg (subG M S) v : ℤ) - a v) =
        (fun v => dem M S q v.val) from funext he]
      exact h
  obtain ⟨t,ht,ht'⟩ := hsurv.2 (anyOrient _)
  exact ht' (hf _ _ fun v => Int.ofNat_le.mp (ht v))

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
  obtain ⟨Z,hz,_,h12,hpos⟩ := witness M (T \ U) a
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

private lemma minBlock (p : Patch M S q d) (c : Block M d U) (_h : U ⊆ S)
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
  · have hd := c.deg e
    have h3 := card_le_card (filter_subset_filter (M.Y.Adj v) h1)
    change (neigh M U v).card ≤ (neigh M T v).card at h3
    have h4 := potInsert (M := M) d (notMem_erase v T)
    have h5 := neighInsert M (T.erase v) v v (notMem_erase v T)
    rw [insert_erase hv,c.one v e] at h4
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
  obtain ⟨T,ht,b,p',m,hb⟩ := minBlock p c (hw.trans ha) ha hw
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

private lemma treeBound (p : Patch M S q d) (U : Finset M.Vert)
    (hn : U.Nonempty) (h : (subG M U).Connected)
    (hc : inducedEdges M.Y U + 1 = U.card) (hd : ∀ w ∈ U, d w = 1) :
    ∀ A ⊆ S, U ⊆ A → 4 * (U.card : ℤ) + 1 ≤ pot M d A := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro A ha hu
    have hpos := card_pos.mpr hn
    by_cases e : U.card = 1
    · rw [e]
      have hp := card_le_card hu
      have hf := p.floor A ha
      by_cases he : A.card = 1
      · have heq := eq_of_subset_of_card_le hu (by omega)
        subst A
        unfold pot
        rw [sum_congr (s₁ := U) (f := d) (g := fun _ => (1 : ℤ)) rfl hd,sum_const]
        simp [e,show inducedEdges M.Y U = 0 by omega]
      omega
    have : Nontrivial ↥U := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_coe]; omega)
    have ht : (subG M U).IsTree := isTree_iff_connected_and_card.mpr ⟨h,by
      change inducedEdges M.Y U + 1 = Nat.card ↥U
      rw [Nat.card_eq_fintype_card (α := ↥U),Fintype.card_coe]; exact hc⟩
    obtain ⟨v,hv⟩ := ht.exists_vert_degree_one_of_nontrivial
    have hh := h.induce_compl_singleton_of_degree_eq_one hv
    obtain ⟨u,huv,huni⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let B := U.erase v.val
    have huB : u.val ∈ B := mem_erase.mpr ⟨fun e => huv.ne.symm (Subtype.ext e),u.2⟩
    have hconn : (subG M B).Connected := by
      let f := flatSub M U {v}ᶜ B (by
        intro w
        constructor
        · intro hw
          exact ⟨⟨w,mem_of_mem_erase hw⟩,fun e => (mem_erase.mp hw).1
            (congrArg Subtype.val (show (⟨w,_⟩ : ↥U) = v from e)),rfl⟩
        · rintro ⟨w,hw,rfl⟩
          exact mem_erase.mpr ⟨fun e => hw (Subtype.ext e),w.property⟩)
      exact f.connected_iff.mp hh
    have had (w) (hw : w ∈ B) : M.Y.Adj v.val w ↔ w = u.val :=
      ⟨fun e => congrArg Subtype.val (huni ⟨w,mem_of_mem_erase hw⟩ e),fun e => e.symm ▸ huv⟩
    have hB : neigh M B v.val = {u.val} := by
      ext w
      exact ⟨fun hw => mem_singleton.mpr ((had w (mem_filter.mp hw).1).mp (mem_filter.mp hw).2),
        fun hw => (mem_singleton.mp hw).symm ▸ mem_filter.mpr ⟨huB,huv⟩⟩
    have he := edgeInsert M B v.val (notMem_erase _ _)
    rw [hB,card_singleton,show insert v.val B = U from insert_erase v.property] at he
    have hs : B.card = U.card - 1 := card_erase_of_mem v.property
    have ho (w) (hw : w ∈ B) := hd w (mem_of_mem_erase hw)
    have hb := ih B (erase_ssubset v.property) ⟨_,huB⟩ hconn (by omega) ho
    have := leaf p hconn ho (notMem_erase _ _) huB (hd v.val v.property) had hb A ha
      ((erase_subset _ _).trans hu) (hu v.property)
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

private lemma twoMark (M : LoadedMinFailure D) (x i j : M.Vert)
    (hx : M.IsIsolatedUnit x) (hij : i ≠ j) (hn : ¬ M.Y.Adj i j)
    (hi : M.Y.Adj x i) (hj : M.Y.Adj x j) :
    ∃ R : ProperChargedRestriction M,
      R.H = M.excess + 7 - ((M.load i : ℤ) + M.load j) ∧ R.H ≤ 18 ∧
      (∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ i ∧ u ≠ j) ∧
      ∀ u : R.FVert, R.charge u = M.load u.1 +
        ((if M.Y.Adj i u.1 then 1 else 0) + (if M.Y.Adj j u.1 then 1 else 0)) := by
  classical
  let T := ((univ : Finset M.Vert).erase i).erase j
  let S := T.erase x
  let b := boost M (boost M M.load i) j
  let a := fun w => b w - if w = x then 1 else 0
  have hc (v) : b v ≤ 7 := by
    have := loadBound M v
    unfold b boost
    split_ifs <;> omega
  have h1 := mem_univ i
  have h2 := mem_erase.mpr ⟨hij.symm,mem_univ j⟩
  have hxT : x ∈ T := by simp [T,hi.ne,hj.ne]
  have hs : S.card < M.verts.card := by
    unfold S T
    rw [card_erase_of_mem hxT,card_erase_of_mem h2,card_erase_of_mem h1,sizeUniv]
    have := sizeY M
    omega
  have hb (v) : dem M T b v = M.demand v := by
    unfold T b
    rw [demErase h2,demErase h1,dem,← degAll]
    rfl
  have ht : over M b T = M.excess + 12 - M.load i - M.load j := by
    unfold T b
    rw [overErase h2,overErase h1,overAll,show boost M M.load i j = M.load j by simp [boost,hn]]
    omega
  have hfail : failsOn M T a :=
    pairFail (failAll M) (fun v _ => (loadBound M v).trans (by decide))
      h1 (mem_univ j) (mem_univ x) hij hn hi.symm hj.symm
      (by have := loadBound M i; have := loadBound M j; omega)
      (fun v _ => (hc v).trans (by decide))
  have hx0 : dem M T a x ≤ 0 := by
    have h := hb x
    rw [show M.demand x = 1 from hx.1] at h
    have hpos : 1 ≤ b x := by simp [b,boost,hi.symm,hj.symm]
    simp only [a,dem,↓reduceIte] at h ⊢
    omega
  have hf : failsOn M S b := by
    have h := cascade hfail (fun v _ => (Nat.sub_le _ _).trans ((hc v).trans (by decide)))
      {x} (singleton_subset_iff.mpr hxT) (by
        rw [connected_iff]
        exact ⟨fun u v => (show u = v from Subtype.ext ((mem_singleton.mp u.2).trans (mem_singleton.mp v.2).symm)) ▸ Reachable.rfl,⟨⟨x,mem_singleton_self _⟩⟩⟩)
      (fun v hv => (mem_singleton.mp hv).symm ▸ hx0.trans (by decide))
      ⟨x,mem_singleton_self _,hx0⟩
    rw [sdiff_singleton_eq_erase] at h
    have he : (fun v : ↥S => 10 - a v.1) = (fun v => 10 - b v.1) := by
      funext v
      simp [a,(mem_erase.mp v.property).1]
    unfold failsOn at *
    erw [he] at h
    exact h
  have hprop := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have hd (v) (_ : v ∈ S) : dem M S b v ≤ (deg D v.val : ℤ) - 10 := by
    apply (demMono M b (erase_subset _ _) v).trans
    rw [hb,LoadedMinFailure.demand]
    have h : M.load v + deg M.Y v ≤ deg D v.val := M.load_le_deg_loss _
    omega
  have hp (v) (_ : v ∈ S) : 1 ≤ dem M S b v := by
    have h := (hprop.2.2.2.1 v).1
    have he := neighInsert M S v x (notMem_erase _ _)
    rw [show insert x S = T from insert_erase hxT] at he
    have h0 := hb v
    have hn : M.demand v = 1 → ¬ M.Y.Adj x v := hx.2 v
    unfold dem at *
    split_ifs at he with h1
    · have hne : M.demand v ≠ 1 := fun e => hn e h1
      omega
    · omega
  have hmax := hprop.2.2.1
  have hq (v) (_ : v ∈ S) := (hc v).trans (show 7 ≤ 9 by decide)
  have hnp := noPayOfFail hf hs hq hd hp (by
    intro Z hz hz'
    have hzt := hz.trans (show S ⊆ T from erase_subset _ _)
    have h3 : 3 ≤ (T \ Z).card := by
      rw [card_sdiff_of_subset hzt]
      unfold S at hz'
      rw [card_erase_of_mem hxT] at hz'
      omega
    have hl : (T \ Z).card < M.verts.card := by
      apply lt_of_le_of_lt (card_le_card sdiff_subset)
      unfold T
      rw [card_erase_of_mem h2,card_erase_of_mem h1,sizeUniv]
      have := sizeY M
      omega
    have h4 := hprop.2.2.2.2.2.2.1 (T \ Z) (card_pos.mp (by omega)) hl
    have he := potComplement M b T (T \ Z) sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hzt,show dem M T b = M.demand from funext hb] at he
    change _ < pot M M.demand (T \ Z) at h4
    unfold excessCapK at h4
    omega)
  let p : Patch M S b (dem M S b) :=
    ⟨hs,fun v _ => (hc v).trans (by decide),hd,hp,fun _ _ => rfl,hnp⟩
  have he := potComplement M b T {x} (singleton_subset_iff.mpr hxT)
  have ex : inducedEdges M.Y {x} = 0 := by
    simpa [emptyEdges,neigh] using edgeInsert M ∅ x (notMem_empty _)
  rw [sdiff_singleton_eq_erase,pot,card_singleton,sum_singleton,hb,
    show M.demand x = 1 from hx.1,ex] at he
  change _ = _ - over M b S at he
  refine ⟨p.restrict,by rw [patchH]; omega,by rw [patchH]; omega,?_,?_⟩
  · intro v
    change v ∈ S ↔ _
    simp [S,T,and_comm]
  · intro v
    change b v.val = _
    simp [b,boost,add_assoc]


private lemma patchUnit (p : Patch M S q d) (hv : v ∈ S) (hd : d v = 1) :
    p.restrict.IsCUnit ⟨v,hv⟩ :=
  (demDegree M q S ⟨v,hv⟩).trans ((p.eq v hv).trans hd)

private lemma chargeSmall (p : Patch M S q d) (hs : 4 ≤ S.card)
    (hv : v ∈ S) : (q v : ℤ) ≤ pot M d S - 6 := by
  have := (p.floor _ (erase_subset v S)).2 (by rw [card_erase_of_mem hv]; omega)
  rw [potErase p hv] at this
  omega

private lemma edgeTwelve (p : Patch M S q d) (hs : 4 ≤ S.card)
    (he : pot M d S = 12) (hv : v ∈ S) (hy : y ∈ S)
    (dv : d v = 1) (dy : d y = 1) (e : M.Y.Adj v y) (hq : 2 ≤ q v) :
    M.Y.IsClique (S : Set M.Vert) ∧ ∀ u ∈ S, d u = 1 := by
  have hh := ((master_short_token_and_clique_release M).2.2.1 p.restrict hs
    (by rw [patchH,← p.total,he])).1
  by_cases h : S.card = 8 ∧ p.restrict.F.IsClique (Set.univ : Set p.restrict.FVert) ∧
      ∀ w, p.restrict.IsCUnit w
  · refine ⟨fun a ha b hb hab => h.2.1 (Set.mem_univ (⟨a,ha⟩ : p.restrict.FVert))
      (Set.mem_univ (⟨b,hb⟩ : p.restrict.FVert)) (fun e => hab (congrArg Subtype.val e)),?_⟩
    intro w hw
    rw [← p.eq w hw,← demDegree M q S ⟨w,hw⟩]
    exact h.2.2 ⟨w,hw⟩
  · have h1 : q v ≤ 1 := (hh h _ _ (patchUnit p hv dv) (patchUnit p hy dy) e).1
    omega

private lemma missBound (p : Patch M S q d) (h : U ⊆ S) (hc : U.card = 3)
    (hu : u ∈ U) (hd : ∀ v ∈ U, d v = 1) (ht : M.Y.IsClique (U : Set M.Vert))
    (he : pot M d S ≤ 13)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x ∉ U) (hy' : y ∉ U)
    (ex : ¬ M.Y.Adj x u) (ey : ¬ M.Y.Adj y u)
    (hxy : x ≠ y ∨ pot M d S ≤ 12) :
    q u ≤ 2 ∧ (pot M d S ≤ 12 → q u ≤ 1) := by
  have hs := card_le_card (insert_subset hx h)
  rw [card_insert_of_notMem hx',hc] at hs
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (U.erase u).card by rw [card_erase_of_mem hu]; omega)
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  have e := (ht hu hv hne.symm)
  have h1 (hl : pot M d S ≤ 12) : q u ≤ 1 := by
    by_contra! hh
    have hc := (p.floor S Subset.rfl).2 (by omega)
    exact ex ((edgeTwelve p hs (by omega) (h hu) (h hv) (hd _ hu) (hd _ hv) e hh).1
      hx (h hu) (fun he => hx' (he.symm ▸ hu)))
  refine ⟨?_,h1⟩
  rcases hxy with hxy|hl
  · have hh := (master_short_token_and_clique_release M).2.2.2 p.restrict
      (by rw [patchH,← p.total]; omega)
      (fun w => show q w.val ≤ 7 by have := chargeSmall p hs w.property; omega)
      _ _ (patchUnit p (h hu) (hd _ hu)) (patchUnit p (h hv) (hd _ hv)) e
    apply hh.1
    rw [Nat.card_eq_fintype_card]
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    exact ⟨⟨⟨⟨x,hx⟩,fun h => hx' ((show x = u from congrArg Subtype.val h).symm ▸ hu),mt Adj.symm ex⟩,
      ⟨⟨y,hy⟩,fun h => hy' ((show y = u from congrArg Subtype.val h).symm ▸ hu),mt Adj.symm ey⟩,
      fun h => hxy (congrArg (fun w => w.val.val) h)⟩⟩
  · exact (h1 hl).trans (by decide)

private lemma triExterior (p : Patch M S q d) (h : U ⊆ S) (hc : U.card = 3)
    (hu : u ∈ U) (hd : ∀ v ∈ U, d v = 1) (ht : M.Y.IsClique (U : Set M.Vert))
    (he : pot M d S ≤ 13) (hq : 1 ≤ q u)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x ∉ U) (hy' : y ∉ U)
    (ex : ¬ M.Y.Adj x u) (ey : ¬ M.Y.Adj y u)
    (hxy : x ≠ y ∨ pot M d S ≤ 12) :
    12 < pot M d S ∧ q u = 2 ∧ (extN M S U u).card = 7 ∧
      M.Y.IsClique (extN M S U u : Set M.Vert) := by
  have hs := card_le_card (insert_subset hx h)
  rw [card_insert_of_notMem hx',hc] at hs
  have c : Block M d U := by
    refine ⟨?_,by omega,hd⟩
    rw [connected_iff]
    refine ⟨fun a b => ?_,⟨⟨u,hu⟩⟩⟩
    by_cases e : a = b
    · exact e ▸ Reachable.rfl
    · exact Adj.reachable (ht a.2 b.2 (fun h => e (Subtype.ext h)) : (subG M U).Adj a b)
  have cap (v) (hv : v ∈ S) : q v ≤ 7 := by have := chargeSmall p hs hv; omega
  have le (r) (hr : r ∈ S) (hn : r ∉ U) (e : M.Y.Adj r u) : q u ≤ q r := by
    by_contra! hlt
    obtain ⟨A,ha,hU,hl⟩ := singleTest p c h hu hr hn e
      (fun v hv _ _ => (cap v hv).trans (by decide)) hlt
    have := (p.floor A (ha.trans (erase_subset _ _))).2 (hc ▸ card_le_card hU)
    omega
  have cl : M.Y.IsClique (extN M S U u : Set M.Vert) := by
    intro r hr s hs hrs
    obtain ⟨hr,hr',er⟩ := memExt.mp hr
    obtain ⟨hs,hs',es⟩ := memExt.mp hs
    by_contra hn
    have qr := le _ hr hr' er
    have qs := le _ hs hs' es
    by_cases hsum : q r + q s ≤ 10 + q u
    · obtain ⟨A,ha,hU,hl,_⟩ := pairTest p c h hu hr hs hr' hs' hrs hn er es
        (fun v hv _ => Or.inl (cap v hv)) hsum
      have := (p.floor A (ha.trans ((erase_subset _ _).trans (erase_subset _ _)))).2
        (hc ▸ card_le_card hU)
      omega
    let T := (S.erase r).erase s
    have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hU := avoid (avoid h hr') hs'
    have hm (w) (hw : w ∈ S) (ew : ¬ M.Y.Adj w u) : w ∈ T := mem_erase.mpr
      ⟨fun e => ew (e.symm ▸ es),mem_erase.mpr ⟨fun e => ew (e.symm ▸ er),hw⟩⟩
    have h4 := card_le_card (insert_subset (hm x hx ex) hU)
    rw [card_insert_of_notMem hx',hc] at h4
    let b := boost M (boost M q r) s
    have hs0 := mem_erase.mpr ⟨hrs.symm,hs⟩
    have eq (v) (hv : v ∈ T) : dem M T b v = d v := by
      unfold T b
      rw [demErase hs0,demErase hr,p.eq v (sub hv)]
    have p' : Patch M T b d := by
      refine ⟨lt_of_le_of_lt (card_le_card sub) p.small,?_,fun v hv => p.bound _ (sub hv),
        fun v hv => p.pos _ (sub hv),eq,noPaySub M p.np sub⟩
      intro v hv
      have := cap v (sub hv)
      unfold b boost
      split_ifs <;> omega
    have hT : pot M d T ≤ pot M d S := by
      rw [p'.total,p.total]
      unfold b T
      rw [overErase hs0,overErase hr,show boost M q r s = q s by simp [boost,hn]]
      omega
    have hh := (missBound p' hU hc hu hd ht (hT.trans he) (hm x hx ex) (hm y hy ey)
      hx' hy' ex ey (hxy.imp_right (hT.trans ·))).1
    simp [b,boost,er,es] at hh
    omega
  have h8 := cliqueBound M _ (closedClique cl)
  rw [card_insert_of_notMem (fun e => (memExt.mp e).2.1 hu)] at h8
  have hdeg := extCard p h hu (hd _ hu)
  have ne : neigh M U u = U.erase u := by
    ext w
    exact ⟨fun e => mem_erase.mpr ⟨(mem_filter.mp e).2.ne.symm,(mem_filter.mp e).1⟩,
      fun e => mem_filter.mpr ⟨mem_of_mem_erase e,ht hu (mem_of_mem_erase e)
        (mem_erase.mp e).1.symm⟩⟩
  rw [ne,card_erase_of_mem hu,hc] at hdeg
  obtain ⟨h1,h2⟩ := missBound p h hc hu hd ht he hx hy hx' hy' ex ey hxy
  exact ⟨by by_contra! e; have := h2 e; omega,by omega,by omega,cl⟩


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

set_option maxHeartbeats 2000000 in
private lemma square (p : Patch M S q d) (v y t w : M.Vert)
    (hv : v ∈ S) (hy : y ∈ S) (ht : t ∈ S) (hw : w ∈ S)
    (dv : d v ≤ 1) (dy : d y ≤ 1) (dt : d t ≤ 1) (dw : d w ≤ 1)
    (nvt : v ≠ t) (nyw : y ≠ w)
    (evy : M.Y.Adj v y)
    (evt : ¬ M.Y.Adj v t)
    (evw : M.Y.Adj v w)
    (eyt : M.Y.Adj y t)
    (eyw : ¬ M.Y.Adj y w)
    (etw : M.Y.Adj t w) : False := by
  have nvy := evy.ne
  have nvw := evw.ne
  have nyt := eyt.ne
  have ntw := etw.ne
  refine payment p ![v,y,t,w] ?_ ?_ [(0, 1), (1, 2), (0, 3), (2, 3)] [0, 1, 2, 3]
    (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nvy,nvy.symm,nvt,nvt.symm,nvw,nvw.symm,nyt,nyt.symm,nyw,nyw.symm,ntw,ntw.symm]
  · intro i
    fin_cases i <;> simp [hv,hy,ht,hw]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [evy,evy.symm,evt,show ¬ M.Y.Adj t v from mt Adj.symm evt,evw,evw.symm,eyt,eyt.symm,eyw,show ¬ M.Y.Adj w y from mt Adj.symm eyw,etw,etw.symm]
  · intro i
    fin_cases i <;> simp <;> assumption

set_option maxHeartbeats 2000000 in
private lemma bowPay (p : Patch M S q d) (z j k v w i : M.Vert)
    (hz : z ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hv : v ∈ S) (hw : w ∈ S) (hi : i ∈ S)
    (dz : d z ≤ 1) (dj : d j ≤ 1) (dk : d k ≤ 2) (dv : d v ≤ 1) (dw : d w ≤ 2) (di : d i ≤ 4)
    (njv : j ≠ v) (njw : j ≠ w) (nkv : k ≠ v) (nkw : k ≠ w)
    (ezj : M.Y.Adj z j)
    (ezk : M.Y.Adj z k)
    (ezv : M.Y.Adj z v)
    (ezw : M.Y.Adj z w)
    (ezi : M.Y.Adj z i)
    (ejk : M.Y.Adj j k)
    (ejv : ¬ M.Y.Adj j v)
    (ejw : ¬ M.Y.Adj j w)
    (eji : M.Y.Adj j i)
    (ekv : ¬ M.Y.Adj k v)
    (ekw : ¬ M.Y.Adj k w)
    (eki : M.Y.Adj k i)
    (evw : M.Y.Adj v w)
    (evi : M.Y.Adj v i)
    (ewi : M.Y.Adj w i) : False := by
  have nzj := ezj.ne
  have nzk := ezk.ne
  have nzv := ezv.ne
  have nzw := ezw.ne
  have nzi := ezi.ne
  have njk := ejk.ne
  have nji := eji.ne
  have nki := eki.ne
  have nvw := evw.ne
  have nvi := evi.ne
  have nwi := ewi.ne
  refine payment p ![z,j,k,v,w,i] ?_ ?_ [(1, 2), (0, 1), (0, 2), (1, 5), (2, 5), (3, 4), (0, 3), (0, 4), (3, 5), (4, 5), (0, 5)] [0, 1, 2, 2, 3, 4, 4, 5, 5, 5, 5]
    (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nzj,nzj.symm,nzk,nzk.symm,nzv,nzv.symm,nzw,nzw.symm,nzi,nzi.symm,njk,njk.symm,njv,njv.symm,njw,njw.symm,nji,nji.symm,nkv,nkv.symm,nkw,nkw.symm,nki,nki.symm,nvw,nvw.symm,nvi,nvi.symm,nwi,nwi.symm]
  · intro i
    fin_cases i <;> simp [hz,hj,hk,hv,hw,hi]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ezj,ezj.symm,ezk,ezk.symm,ezv,ezv.symm,ezw,ezw.symm,ezi,ezi.symm,ejk,ejk.symm,ejv,show ¬ M.Y.Adj v j from mt Adj.symm ejv,ejw,show ¬ M.Y.Adj w j from mt Adj.symm ejw,eji,eji.symm,ekv,show ¬ M.Y.Adj v k from mt Adj.symm ekv,ekw,show ¬ M.Y.Adj w k from mt Adj.symm ekw,eki,eki.symm,evw,evw.symm,evi,evi.symm,ewi,ewi.symm]
  · intro i
    fin_cases i <;> simp <;> assumption


/-! ### Three-vertex paths -/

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

private lemma Chain.endDeg (c : Chain M d v y t) : (neigh M (triple v y t) v).card = 1 := by
  simp [neigh,triple,filter_insert,filter_singleton,c.vy,c.miss]

private lemma Chain.ncount (c : Chain M d v y t) (w : M.Vert) :
    ((neigh M (triple v y t) w).card : ℤ) =
      (if M.Y.Adj w v then 1 else 0) + (if M.Y.Adj w y then 1 else 0) +
        (if M.Y.Adj w t then 1 else 0) := by
  unfold triple neigh
  rw [card_filter,sum_insert (by simp [c.vy.ne,c.vt]),sum_insert (by simp [c.yt.ne]),sum_singleton]
  split_ifs <;> decide

private def Free (M : LoadedMinFailure D) (S : Finset M.Vert) (d : M.Vert → ℤ)
    (v y t : M.Vert) : Prop := ∀ w ∈ S, d w = 1 →
      ¬ (M.Y.Adj w v ∧ M.Y.Adj w y) ∧ ¬ (M.Y.Adj w y ∧ M.Y.Adj w t)

private lemma fivePath (p : Patch M S q d) (c : Chain M d v y t)
    (h : triple v y t ⊆ S) (hs : 4 ≤ S.card) (he : pot M d S ≤ 16)
    (hf : pot M d S ≤ 15 ∨ Free M S d v y t) : 4 < S.card := by
  by_contra! h4
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (S \ triple v y t).card = 1 by
    rw [card_sdiff_of_subset h,c.size]; omega)
  obtain ⟨hwS,hwU⟩ := mem_sdiff.mp (show w ∈ S \ triple v y t by simp [hw])
  have ee : insert w (triple v y t) = S := by
    apply eq_of_subset_of_card_le (insert_subset hwS h)
    rw [card_insert_of_notMem hwU,c.size]; omega
  have hv := h (show v ∈ triple v y t by simp [triple])
  have hy := h (show y ∈ triple v y t by simp [triple])
  have ht := h (show t ∈ triple v y t by simp [triple])
  have hp := potInsert (M := M) d hwU
  rw [ee,c.value,c.ncount] at hp
  have hd := p.pos w hwS
  have a (ev : M.Y.Adj w v) (ey : M.Y.Adj w y) (et : M.Y.Adj w t) (hl : d w ≤ 2) :=
    diamond p v y t w hv hy ht hwS c.dv.le c.dy.le c.dt.le hl c.vt c.vy c.miss ev.symm
      c.yt ey.symm et.symm
  have b (ev : M.Y.Adj w v) (ey : ¬ M.Y.Adj w y) (et : M.Y.Adj w t) (hl : d w ≤ 1) :=
    square p v y t w hv hy ht hwS c.dv.le c.dy.le c.dt.le hl c.vt
      (fun e => hwU (e ▸ (show y ∈ triple v y t by simp [triple]))) c.vy c.miss
        ev.symm c.yt (mt Adj.symm ey) et.symm
  have g : pot M d S ≤ 15 ∨ (d w = 1 → ¬ (M.Y.Adj w v ∧ M.Y.Adj w y) ∧
      ¬ (M.Y.Adj w y ∧ M.Y.Adj w t)) := hf.imp_right (fun H => H w hwS)
  split_ifs at hp <;> grind

private lemma chargeAlong (p : Patch M S q d) (c : Chain M d v y t)
    (m : MinSet M S (triple v y t) d 4) (hs : 4 < S.card)
    (hlt : q v < q y) : 15 + (q v : ℤ) ≤ pot M d S := by
  obtain ⟨hv,hU⟩ := insert_subset_iff.mp m.sub
  obtain ⟨A,ha,hu,he⟩ := singleTest p (pairBlock c.yt c.dy c.dt) hU (mem_insert_self _ _)
    hv (by simp [c.vy.ne,c.vt]) c.vy (by
      intro w hw hn ne
      exact (m.out p hs hw (by simp only [triple,mem_insert,ne,hn,or_self,not_false_eq_true])).trans (by decide)) hlt
  have hf := p.floor A (ha.trans (erase_subset _ _))
  have := card_le_card hu
  rw [card_pair c.yt.ne] at this
  omega

private lemma strictEdge (p : Patch M S q d) (c : Chain M d v y t) (h : {y,t} ⊆ T)
    (ht : T ⊆ S) (hs : 3 ≤ T.card) (hf : Free M S d v y t) (hq : 2 ≤ q y) :
    13 ≤ pot M d T := by
  have hl := (p.floor T ht).2 hs
  by_contra! hlt
  have he : pot M d T = 12 := by omega
  have hy := h (mem_insert_self _ _)
  have ht' := h (show t ∈ ({y,t} : Finset M.Vert) by simp)
  have hc : ({y,t} : Finset M.Vert).card = 2 := card_pair c.yt.ne
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (T \ {y,t}).card by
    rw [card_sdiff_of_subset h,hc]; omega)
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
  by_cases h4 : 4 ≤ T.card
  · obtain ⟨b,p',hb⟩ := shrinkSmall p ht h4 (by omega)
    obtain ⟨cl,one⟩ := edgeTwelve p' h4 he hy ht' c.dy c.dt c.yt (hq.trans (hb y hy))
    exact (hf w (ht hw) (one _ hw)).2 ⟨cl hw hy (by simpa using
      (show w ≠ y from fun e => hn (by simp [e]))),cl hw ht' (fun e => hn (by simp [e]))⟩
  have eq := eq_of_subset_of_card_le (insert_subset hw h)
    (by rw [card_insert_of_notMem hn,hc]; omega)
  have hp := potInsert (M := M) d hn
  rw [eq,pairPot c.yt c.dy c.dt,neigh,card_filter,sum_insert (by simp [c.yt.ne]),sum_singleton] at hp
  have hd := p.pos w (ht hw)
  have hh (e : d w = 1) := (hf w (ht hw) e).2
  split_ifs at hp <;> grind


private lemma addedCost (p : Patch M S q d) (h : B ⊆ S)
    (hc : M.Y.IsClique (B : Set M.Vert)) {a : ℕ} (hq : ∀ v ∈ B, a ≤ q v)
    {E : Finset M.Vert} (he : E ⊆ B) (hp : ∀ v ∈ E, a < q v) :
    (B.card.choose 2 : ℤ) + B.card * (a : ℤ) - 6 * B.card + E.card ≤
      pot M d S - pot M d (S \ B) := by
  have h1 := p.potEq (S \ B) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self h,← p.total] at h1
  have hl := sum_le_sum (s := B) (f := fun v => (a : ℤ) + if v ∈ E then 1 else 0)
    (g := fun v => (q v : ℤ)) (by
      intro v hv
      split_ifs with e
      · have := hp v e; omega
      · have := hq v hv; omega)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,
    show B.filter (· ∈ E) = E by ext; simp only [mem_filter]; exact ⟨And.right,fun e => ⟨he e,e⟩⟩,
    sum_const,nsmul_eq_mul,mul_one] at hl
  unfold over at h1
  rw [clique_edges _ _ hc] at h1
  omega

private lemma degUpper (hv : v ∈ S) :
    (neigh M S v).card + 1 ≤ S.card := by
  have h : neigh M S v ⊆ S.erase v := fun w hw =>
    mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,(mem_filter.mp hw).1⟩
  have := card_le_card h
  rw [card_erase_of_mem hv] at this
  have := card_pos.mpr (show S.Nonempty from ⟨v,hv⟩)
  omega

set_option maxHeartbeats 1000000 in
private lemma noHeavy (p : Patch M S q d) (c : Chain M d v y t)
    (m : MinSet M S (triple v y t) d 4) (hs : 4 < S.card)
    (he : pot M d S ≤ 16)
    (hf : pot M d S ≤ 15 ∨ Free M S d v y t ∧ 2 ≤ q y)
    (hmax : q t ≤ q v) (hbad : pot M d S < 13 + 2 * q v) : False := by
  let U := triple v y t
  obtain ⟨hv,hU⟩ := insert_subset_iff.mp m.sub
  obtain ⟨hy,ht⟩ := insert_subset_iff.mp hU
  have ht := singleton_subset_iff.mp ht
  have hfloor (T) (hT : T ⊆ S) (hh : {y,t} ⊆ T) (hl : 3 ≤ T.card) :
      pot M d S - 3 ≤ pot M d T := by
    rcases hf with h|⟨f,hq⟩
    · have := (p.floor T hT).2 hl; omega
    · have := strictEdge p c hh hT hl f hq; omega
  have hne : v ∉ ({y,t} : Finset M.Vert) := by simp [c.vy.ne,c.vt]
  have h9 := hfloor _ (erase_subset v S) (avoid hU hne)
    (by rw [card_erase_of_mem hv]; omega)
  rw [potErase p hv] at h9
  obtain ⟨hq,hcl⟩ := boundary p c.block m hs (show v ∈ triple v y t by simp [triple])
    (.inr ⟨by rw [c.value]; omega,by rw [c.size]⟩)
    (.inr ⟨by rw [c.value]; exact hbad,by rw [c.size]⟩)
  let C := insert v (extN M S U v)
  have cl := closedClique hcl
  have hC : C ⊆ S := insert_subset hv fun w hw => (memExt.mp hw).1
  have h8 := cliqueBound M C cl
  have hqC : ∀ i ∈ C, q v ≤ q i := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    · exact hq i hi
  have lc : C.card = (extN M S (triple v y t) v).card + 1 :=
    card_insert_of_notMem (fun e => (memExt.mp e).2.2.ne rfl)
  have h1 := extCard p m.sub (show v ∈ triple v y t by simp [triple]) c.dv
  rw [c.endDeg] at h1
  have hl : C.card + q v = 11 := by omega
  have h5 : q v ≤ 5 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (extN M S (triple v y t) v).card by omega)
    exact (hq i hi).trans (m.out p hs (memExt.mp hi).1 (memExt.mp hi).2.1)
  have hyq : q y ≤ q v := by
    by_contra! hlt
    have := chargeAlong p c m hs hlt
    omega
  have cost := costFour hl (by omega) h8
  have h2 := cliqueCost p hC cl hqC
  have hh : {y,t} ⊆ S \ C := by
    intro w hw
    refine mem_sdiff.mpr ⟨hU hw,fun e => ?_⟩
    rcases mem_insert.mp e with rfl|e
    · contradiction
    · exact (memExt.mp e).2.1 (mem_insert_of_mem hw)
  have eq : ({y,t} : Finset M.Vert) = S \ C := by
    apply eq_of_subset_of_card_le hh
    rw [card_pair c.yt.ne]
    by_contra! hlt
    have := hfloor _ sdiff_subset hh hlt
    omega
  have h3 := congrArg Finset.card eq
  rw [card_pair c.yt.ne,card_sdiff_of_subset hC] at h3
  have hn : S.card + q v = 13 := by omega
  have htAll : neigh M S t = (S.erase t).erase v := by
    have hsub : neigh M S t ⊆ (S.erase t).erase v := by
      intro w hw
      obtain ⟨hw,e⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨fun h => c.miss (h ▸ e.symm),mem_erase.mpr ⟨e.ne.symm,hw⟩⟩
    apply eq_of_subset_of_card_le hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨c.vt,hv⟩),card_erase_of_mem ht]
    have hd := p.eq _ ht
    rw [c.dt,dem] at hd
    omega
  let E := extN M S U y
  have hE : E ⊆ C := by
    intro i hi
    obtain ⟨hi,hi',_⟩ := memExt.mp hi
    by_contra h
    have h4 := mem_sdiff.mpr ⟨hi,h⟩
    rw [← eq] at h4
    exact hi' (mem_insert_of_mem h4)
  have hydeg := extCard p m.sub (show y ∈ triple v y t by simp [triple]) c.dy
  have hedeg : 4 ≤ E.card := by
    change E.card + (neigh M U y).card + q y = 11 at hydeg
    have h0 := degUpper (M := M) (S := U) (v := y) (by simp [U,triple])
    have h4 : U.card = 3 := c.size
    omega
  have hplus (i) (hi : i ∈ E) : q v < q i := by
    obtain ⟨hiS,hiU,e⟩ := memExt.mp hi
    have hiv : i ≠ v := fun e => hiU (by simp [U,triple,e])
    have hit : i ≠ t := fun e => hiU (by simp [U,triple,e])
    have adj := (memExt.mp ((mem_insert.mp (hE hi)).resolve_left hiv)).2.2
    have adj' : M.Y.Adj t i := (mem_filter.mp (show i ∈ neigh M S t by
      rw [htAll]; exact mem_erase.mpr ⟨hiv,mem_erase.mpr ⟨hit,hiS⟩⟩)).2
    have hd := p.eq i hiS
    unfold dem at hd
    have hu := degUpper (M := M) hiS
    by_contra! hh
    exact diamond p v y t i hv hy ht hiS c.dv.le c.dy.le c.dt.le (by omega) c.vt c.vy
      c.miss adj.symm c.yt e.symm adj'
  have h4 := addedCost p hC cl hqC hE hplus
  rw [← eq,pairPot c.yt c.dy c.dt] at h4
  omega


private lemma smallMin (p : Patch M S q d) (h : U ⊆ S) (hn : 4 ≤ S.card)
    (he : pot M d S ≤ 16) :
    ∃ T ⊆ S, ∃ b, Patch M T b d ∧ MinSet M T U d 4 ∧ pot M d T ≤ pot M d S ∧
      ∀ v ∈ T, q v ≤ b v := by
  apply minimize p h hn
  intro T ht m hT v hv
  have := (p.floor _ ((erase_subset v T).trans ht)).2
    (by rw [card_erase_of_mem hv]; have := m.size; omega)
  omega

private lemma endBound (p : Patch M S q d) (c : Chain M d v y t)
    (h : triple v y t ⊆ S) (hs : 4 ≤ S.card) (he : pot M d S ≤ 16)
    (hf : pot M d S ≤ 15 ∨ Free M S d v y t ∧ 2 ≤ q y) :
    13 + 2 * (q v : ℤ) ≤ pot M d S ∧
    (pot M d S ≤ 14 → q y = 0) ∧ (pot M d S ≤ 15 → 2 ≤ q y → q v = 0) := by
  obtain ⟨T,ht,b,p',m,h1,hb⟩ := smallMin p h hs he
  have hv := hb v (m.sub (by simp [triple]))
  have hy := hb y (m.sub (by simp [triple]))
  have hf' : pot M d T ≤ 15 ∨ Free M T d v y t ∧ 2 ≤ b y := by
    rcases hf with hl|⟨f,hq⟩
    · exact .inl (h1.trans hl)
    · exact .inr ⟨fun w hw => f w (ht hw),hq.trans hy⟩
  have h2 := fivePath p' c m.sub m.size (h1.trans he) (hf'.imp_right And.left)
  have h3 : 13 + 2 * (b v : ℤ) ≤ pot M d T := by
    by_contra! hh
    rcases le_total (b t) (b v) with hle|hle
    · exact noHeavy p' c m h2 (h1.trans he) hf' hle hh
    · have hU : triple v y t = triple t y v := by ext; simp [triple]; tauto
      rw [hU] at m
      exact noHeavy p' c.rev m h2 (h1.trans he)
        (hf'.imp_right fun ⟨f,hq⟩ => ⟨fun w hw hd =>
          ⟨fun ⟨a,b⟩ => (f w hw hd).2 ⟨b,a⟩,fun ⟨a,b⟩ => (f w hw hd).1 ⟨b,a⟩⟩,hq⟩)
        hle (by omega)
  have h4 := chargeAlong p' c m h2
  omega

private lemma pathExterior (p : Patch M S q d) (c : Chain M d v y t)
    (h : triple v y t ⊆ S) (he : pot M d S ≤ 15) (hx : x ∈ S) (hn : x ∉ triple v y t) :
    1 + ((neigh M (triple v y t) x).card : ℤ) ≤ d x := by
  by_contra! hbad
  let U := triple v y t
  let B := insert x U
  have hB : B ⊆ S := insert_subset hx h
  have hc : B.card = 4 := by unfold B U; rw [card_insert_of_notMem hn,c.size]
  obtain ⟨T,ht,b,p',m,h1,hb⟩ := smallMin p hB (hc ▸ card_le_card hB) (by omega)
  obtain ⟨hxT,hU⟩ := insert_subset_iff.mp m.sub
  have hv := endBound p' c hU m.size (by omega) (.inl (h1.trans he))
  have hdeg := extCard p' hU (show v ∈ U by simp [U,triple]) c.dv
  have heq : (extN M T U v).card + 1 + b v = 11 := by
    rw [show (neigh M U v).card = 1 from c.endDeg] at hdeg
    exact hdeg
  have hl : (extN M T U v).card ≤ (extN M T B v).card + 1 := by
    have hs : extN M T U v ⊆ insert x (extN M T B v) := by
      intro w hw
      obtain ⟨hw,hn,e⟩ := memExt.mp hw
      by_cases he : w = x
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert_of_mem (memExt.mpr ⟨hw,by simp [B,he,hn],e⟩)
    exact (card_le_card hs).trans (card_insert_le _ _)
  have h8 : 8 ≤ (extN M T B v).card := by omega
  have hs : 4 < T.card := by
    have := card_le_card (show extN M T B v ⊆ T from fun _ h => (memExt.mp h).1)
    omega
  have cl : M.Y.IsClique (extN M T B v : Set M.Vert) := by
    intro i hi j hj hij
    by_contra hne
    obtain ⟨hi,hiB,ei⟩ := memExt.mp hi
    obtain ⟨hj,hjB,ej⟩ := memExt.mp hj
    have cap (w) (hw : w ∈ T) (hn : w ∉ U) :
        b w ≤ 7 ∨ d w ≤ (neigh M U w).card := by
      by_cases e : w = x
      · subst w; right; unfold U; omega
      · exact .inl ((m.out p' hs hw (by simp [B,hn,e])).trans (by decide))
    obtain ⟨A,ha,hA,hle,hxA⟩ := pairTest p' c.block hU (show v ∈ U by simp [U,triple])
      hi hj (fun e => hiB (mem_insert_of_mem e)) (fun e => hjB (mem_insert_of_mem e))
      hij hne ei ej cap (by have := m.out p' hs hi hiB; have := m.out p' hs hj hjB; omega)
    have hB' := avoid (avoid m.sub hiB) hjB
    have hBA : B ⊆ A := insert_subset
      (hxA x (hB' (mem_insert_self _ _)) (by omega)) hA
    have ha' := ha.trans (erase_subset _ _)
    have := m.lt A (ha'.trans (erase_subset _ _)) hBA (hc ▸ card_le_card hBA)
      (lt_of_le_of_lt (card_le_card ha') (card_erase_lt_of_mem hi))
    omega
  have h9 := cliqueBound M _ (closedClique cl)
  rw [card_insert_of_notMem (fun e => (memExt.mp e).2.2.ne rfl)] at h9
  omega

private lemma toChain (R : ProperChargedRestriction M) (v y t : R.FVert)
    (hv : R.IsCUnit v) (hy : R.IsCUnit y) (ht : R.IsCUnit t)
    (hp : IsInducedPath R.F [v,y,t]) :
    Chain M (demands R) v.val y.val t.val := by
  have hn := hp.1
  simp at hn
  exact ⟨(deq R v).trans hv,(deq R y).trans hy,(deq R t).trans ht,
    (hp.2 0 1).mpr (.inl rfl),(hp.2 1 2).mpr (.inl rfl),
    fun e => hn.1.2 (Subtype.ext e),fun e => (by
      have h := (hp.2 0 2).mp e
      change 0 + 1 = (2 : ℕ) ∨ 2 + 1 = (0 : ℕ) at h
      omega)⟩

private lemma extResult (R : ProperChargedRestriction M) (v y t : R.FVert)
    (c : Chain M (demands R) v.val y.val t.val) (h : R.H ≤ 15)
    (w : R.FVert) (hv : w ≠ v) (hy : w ≠ y) (ht : w ≠ t) :
    1 + ((if R.F.Adj w v then 1 else 0) + (if R.F.Adj w y then 1 else 0) +
      (if R.F.Adj w t then 1 else 0) : ℤ) ≤ R.cDemand w := by
  have hh := pathExterior (original R) c
    (insert_subset v.property (insert_subset y.property (singleton_subset_iff.mpr t.property)))
    ((originalH R).le.trans h) w.property (by
      simp only [triple,mem_insert,mem_singleton]
      exact fun e => e.elim (fun a => hv (Subtype.ext a)) (fun b =>
        b.elim (fun a => hy (Subtype.ext a)) (fun a => ht (Subtype.ext a))))
  rw [c.ncount,deq] at hh
  exact hh


/-! ### Two triangles meeting at a vertex -/

variable {z j k w i : M.Vert}

private structure Bow (M : LoadedMinFailure D) (d : M.Vert → ℤ)
    (U : Finset M.Vert) (z j k v w : M.Vert) : Prop where
  set : U = insert j (insert k (triple z v w))
  one : ∀ a ∈ U, d a = 1
  zj : M.Y.Adj z j
  zk : M.Y.Adj z k
  jk : M.Y.Adj j k
  zv : M.Y.Adj z v
  zw : M.Y.Adj z w
  vw : M.Y.Adj v w
  jv : ¬ M.Y.Adj j v
  jw : ¬ M.Y.Adj j w
  kv : ¬ M.Y.Adj k v
  kw : ¬ M.Y.Adj k w
  njv : j ≠ v
  njw : j ≠ w
  nkv : k ≠ v
  nkw : k ≠ w

private lemma Bow.swap (c : Bow M d U z j k v w) : Bow M d U z k j v w :=
  ⟨c.set.trans (insert_comm _ _ _),c.one,c.zk,c.zj,c.jk.symm,c.zv,c.zw,c.vw,
    c.kv,c.kw,c.jv,c.jw,c.nkv,c.nkw,c.njv,c.njw⟩

private lemma Bow.flip (c : Bow M d U z j k v w) : Bow M d U z v w j k :=
  ⟨by rw [c.set]; ext; simp only [triple,mem_insert,mem_singleton]; tauto,
    c.one,c.zv,c.zw,c.vw,c.zj,c.zk,c.jk,mt Adj.symm c.jv,mt Adj.symm c.kv,
    mt Adj.symm c.jw,mt Adj.symm c.kw,c.njv.symm,c.nkv.symm,c.njw.symm,c.nkw.symm⟩

private lemma Bow.jmem (c : Bow M d U z j k v w) : j ∈ U := by rw [c.set]; simp
private lemma Bow.zmem (c : Bow M d U z j k v w) : z ∈ U := by rw [c.set]; simp [triple]

private lemma Bow.erase (c : Bow M d U z j k v w) :
    U.erase j = insert k (triple z v w) := by
  rw [c.set,erase_insert (by simp [triple,c.jk.ne,c.zj.ne.symm,c.njv,c.njw])]

private lemma Bow.triConn (c : Bow M d U z j k v w) : (subG M (triple z v w)).Connected :=
  connInsert (pairBlock c.vw (c.one _ c.flip.jmem)
    (c.one _ c.flip.swap.jmem)).conn (mem_insert_self _ _) c.zv

private lemma Bow.triSize (c : Bow M d U z j k v w) : (triple z v w).card = 3 := by
  simp [triple,c.zv.ne,c.zw.ne,c.vw.ne]

private lemma Bow.block4 (c : Bow M d U z j k v w) : Block M d (U.erase j) := by
  refine ⟨?_,?_,fun a ha => c.one a (mem_of_mem_erase ha)⟩
  · rw [c.erase]
    exact connInsert c.triConn (mem_insert_self _ _) c.zk.symm
  · rw [c.erase,card_insert_of_notMem (by simp [triple,c.zk.ne.symm,c.nkv,c.nkw]),c.triSize]
    decide

private lemma Bow.block (c : Bow M d U z j k v w) : Block M d U := by
  have e := connInsert c.block4.conn (mem_erase.mpr ⟨c.zj.ne,c.zmem⟩) c.zj.symm
  rw [insert_erase c.jmem] at e
  exact ⟨e,c.block4.size.trans (card_le_card (erase_subset _ _)),c.one⟩

private lemma Bow.floor (c : Bow M d U z j k v w) (p : Patch M S q d)
    (ha : T ⊆ S) (ht : U.erase j ⊆ T) : 16 ≤ pot M d T := by
  rw [c.erase] at ht
  obtain ⟨hk,h⟩ := insert_subset_iff.mp ht
  have htri : triple z v w ⊆ U := by
    rw [c.set]; exact (subset_insert _ _).trans (subset_insert _ _)
  apply leaf p c.triConn (fun a ha => c.one a (htri ha))
    (show k ∉ triple z v w by simp [triple,c.zk.ne.symm,c.nkv,c.nkw])
    (mem_insert_self _ _) (c.one k c.swap.jmem) _ (k := 12) _ T ha h hk
  · intro a ha
    simp only [triple,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · simp [c.zk.symm]
    · simp [c.kv,c.zv.ne.symm]
    · simp [c.kw,c.zw.ne.symm]
  · intro A ha hu
    exact (p.floor A ha).2 (c.triSize ▸ card_le_card hu)

private lemma Bow.deg (c : Bow M d U z j k v w) : (neigh M U j).card = 2 := by
  rw [c.set]
  simp [neigh,triple,filter_insert,filter_singleton,c.jk,c.zj.symm,c.jv,c.jw,c.zk.ne.symm]

private lemma Bow.out (c : Bow M d U z j k v w) (p : Patch M S q d)
    (m : MinSet M S U d 0) (hi : i ∈ S) (hn : i ∉ U) : q i ≤ 5 :=
  m.out p (lt_of_lt_of_le (by have := c.block.size; omega : 0 < U.card)
    (card_le_card m.sub)) hi hn

private lemma Bow.cap (c : Bow M d U z j k v w) (p : Patch M S q d)
    (m : MinSet M S U d 0) (he : pot M d S ≤ 17) : q j ≤ 7 := by
  have hj := m.sub c.jmem
  have hh := c.floor p (erase_subset j S) (erase_subset_erase _ m.sub)
  rw [potErase p hj] at hh
  omega

private lemma Bow.compare (c : Bow M d U z j k v w) (p : Patch M S q d)
    (m : MinSet M S U d 0) (he : pot M d S ≤ 17) (hu : u ∈ U) (e : M.Y.Adj j u) :
    q u ≤ q j := by
  by_contra! hl
  obtain ⟨A,ha,hU,h1⟩ := singleTest p c.block4 ((erase_subset _ _).trans m.sub)
    (mem_erase.mpr ⟨e.ne.symm,hu⟩) (m.sub c.jmem) (notMem_erase _ _) e
    (fun v hv hn nv => (c.out p m hv (fun h => hn (mem_erase.mpr ⟨nv,h⟩))).trans (by decide)) hl
  have := c.floor p (ha.trans (erase_subset _ _)) hU
  omega

private lemma Bow.contact (c : Bow M d U z j k v w) (p : Patch M S q d)
    (m : MinSet M S U d 0) (he : pot M d S ≤ 17)
    (hu : u ∈ U) (e : M.Y.Adj j u) (hi : i ∈ extN M S U u)
    (hlo : 2 ≤ q i + q j) (hhi : q i + q j ≤ 10 + q u) : M.Y.Adj j i := by
  obtain ⟨hi,hni,ei⟩ := memExt.mp hi
  by_contra hn
  obtain ⟨A,ha,hU,h1,_⟩ := pairTest p c.block4 ((erase_subset _ _).trans m.sub)
    (mem_erase.mpr ⟨e.ne.symm,hu⟩) (m.sub c.jmem) hi (notMem_erase _ _)
    (fun h => hni (mem_of_mem_erase h)) (fun e => hni (e ▸ c.jmem)) hn e ei
    (fun v hv hn => .inl (by
      by_cases e : v = j
      · rw [e]; exact c.cap p m he
      · exact (c.out p m hv (fun h => hn (mem_erase.mpr ⟨e,h⟩))).trans (by decide))) (by omega)
  have := c.floor p (ha.trans ((erase_subset _ _).trans (erase_subset _ _))) hU
  omega


private noncomputable abbrev wing (M : LoadedMinFailure D) (S U : Finset M.Vert)
    (j k : M.Vert) := insert k (insert j (extN M S U j))

private lemma wingNumber {l a : ℕ} (h : l + a = 11) (ha : a ≤ 7) (hl : l ≤ 8)
    (he : (l.choose 2 : ℤ) + l * (a : ℤ) - 6 * l ≤ 5) : a = 3 := by
  have h4 : 4 ≤ l := by omega
  interval_cases l <;> norm_num [Nat.choose] at he <;> omega

private lemma Bow.wing (c : Bow M d U z j k v w) (p : Patch M S q d)
    (m : MinSet M S U d 0) (he : pot M d S ≤ 17) :
    q j = 3 ∧ q z ≤ 3 ∧ (LeafPath.wing M S U j k).card = 8 ∧
    LeafPath.wing M S U j k ⊆ S ∧ M.Y.IsClique (LeafPath.wing M S U j k : Set M.Vert) ∧
    (∀ i ∈ LeafPath.wing M S U j k, 3 ≤ q i) ∧
    triple z v w ⊆ S \ LeafPath.wing M S U j k ∧
    pot M d (S \ LeafPath.wing M S U j k) ≤ 13 := by
  let E := extN M S U j
  let C := LeafPath.wing M S U j k
  have hj := c.jmem
  have hk := c.swap.jmem
  have hz := c.zmem
  obtain ⟨hq,hcl⟩ := boundary p c.block m
    (card_pos.mpr ⟨j,m.sub hj⟩) hj (.inl (Nat.zero_le _)) (.inl (Nat.zero_le _))
  have h1 := extCard p m.sub hj (c.one _ hj)
  rw [c.deg] at h1
  change E.card + 2 + q j = 11 at h1
  have hjE : j ∉ E := fun e => (memExt.mp e).2.1 hj
  have hkE : k ∉ insert j E := fun e => (memExt.mp
    ((mem_insert.mp e).resolve_left c.jk.ne.symm)).2.1 hk
  have h2 := cliqueBound M _ (closedClique hcl)
  rw [card_insert_of_notMem hjE] at h2
  have h3 : q j ≤ q k := c.swap.compare p m he hj c.jk.symm
  have h4 : q k ≤ q j := c.compare p m he hk c.jk
  have h5 := c.compare p m he hz c.zj.symm
  have h6 (i) (hi : i ∈ insert j E) : M.Y.Adj k i := by
    rcases mem_insert.mp hi with rfl|hi
    · exact c.jk.symm
    have h := hq i hi
    have := c.out p m (memExt.mp hi).1 (memExt.mp hi).2.1
    exact c.swap.contact p m he hj c.jk.symm hi (by omega) (by omega)
  have cl : M.Y.IsClique (C : Set M.Vert) := by
    intro a ha0 b hb0 hab
    rcases mem_insert.mp ha0 with rfl|ha <;> rcases mem_insert.mp hb0 with rfl|hb
    · contradiction
    · exact h6 _ hb
    · exact (h6 _ ha).symm
    · exact closedClique hcl ha hb hab
  have hC : C ⊆ S := insert_subset (m.sub hk)
    (insert_subset (m.sub hj) (fun _ h => (memExt.mp h).1))
  have hqC : ∀ i ∈ C, q j ≤ q i := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact h3
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    · exact hq _ hi
  have hT : triple z v w ⊆ S \ C := by
    intro a ha
    have haU : a ∈ U := by rw [c.set]; exact mem_insert_of_mem (mem_insert_of_mem ha)
    refine mem_sdiff.mpr ⟨m.sub haU,fun e => ?_⟩
    have hn : a ≠ k ∧ a ≠ j := by
      simp only [triple,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact ⟨c.zk.ne,c.zj.ne⟩
      · exact ⟨c.nkv.symm,c.njv.symm⟩
      · exact ⟨c.nkw.symm,c.njw.symm⟩
    exact (memExt.mp ((mem_insert.mp ((mem_insert.mp e).resolve_left hn.1)).resolve_left hn.2)).2.1 haU
  have ht := (p.floor _ (show S \ C ⊆ S from sdiff_subset)).2 (c.triSize ▸ card_le_card hT)
  have hcost := cliqueCost p hC cl hqC
  have hl : C.card + q j = 11 := by
    change (insert k (insert j E)).card + _ = _
    rw [card_insert_of_notMem hkE,card_insert_of_notMem hjE]
    omega
  have h8 := cliqueBound M _ cl
  have ha := wingNumber hl (c.cap p m he) h8 (by omega)
  have hh := costFour hl (by omega) h8
  exact ⟨ha,by omega,show C.card = 8 by omega,hC,cl,fun i hi => ha ▸ hqC i hi,hT,
    show pot M d (S \ C) ≤ 13 by omega⟩

private lemma Bow.central (c : Bow M d U z j k v w) (p : Patch M S q d)
    (m : MinSet M S U d 0) (he : pot M d S ≤ 17)
    (hi : i ∈ extN M S U z) : M.Y.Adj j i := by
  have h := (c.wing p m he).1
  have := c.out p m (memExt.mp hi).1 (memExt.mp hi).2.1
  exact c.contact p m he c.zmem c.zj.symm hi (by omega) (by omega)


set_option maxHeartbeats 800000 in
private lemma bowImpossible (c : Bow M d U z j k v w) (p : Patch M S q d)
    (m : MinSet M S U d 0) (he : pot M d S ≤ 17) : False := by
  let C := wing M S U j k
  let E := extN M S U z
  obtain ⟨hj,hz,h8,hC,cl,hq,hT,hl⟩ := c.wing p m he
  change C ⊆ S at hC
  change C.card = 8 at h8
  change pot M d (S \ C) ≤ 13 at hl
  have hE : E ⊆ C := by
    intro a ha
    exact mem_insert_of_mem (mem_insert_of_mem (memExt.mpr
      ⟨(memExt.mp ha).1,(memExt.mp ha).2.1,(c.central p m he ha).symm⟩))
  have h4 : 4 ≤ E.card := by
    have h := extCard p m.sub c.zmem (c.one z c.zmem)
    change E.card + (neigh M U z).card + q z = 11 at h
    have h5 : U.card = 5 := by
      rw [c.set,card_insert_of_notMem (by simp [triple,c.jk.ne,c.zj.ne.symm,c.njv,c.njw]),
        card_insert_of_notMem (by simp [triple,c.zk.ne.symm,c.nkv,c.nkw]),c.triSize]
    have := degUpper c.zmem
    omega
  have hn : (neigh M (S \ C) z).card ≤ 2 := by
    have sub : neigh M (S \ C) z ⊆ {v,w} := by
      intro a ha
      obtain ⟨ha,e⟩ := mem_filter.mp ha
      obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
      have hau : a ∈ U := by
        by_contra h
        exact hn (hE (memExt.mpr ⟨ha,h,e.symm⟩))
      rw [c.set] at hau
      rcases mem_insert.mp hau with rfl|h
      · exact (hn (mem_insert_of_mem (mem_insert_self _ _))).elim
      rcases mem_insert.mp h with rfl|h
      · exact (hn (mem_insert_self _ _)).elim
      exact (mem_insert.mp h).resolve_left e.ne.symm
    exact (card_le_card sub).trans (card_pair c.vw.ne).le
  have hzT : z ∈ S \ C := hT (mem_insert_self _ _)
  have hd := potInsert (M := M) d (notMem_erase z (S \ C))
  rw [insert_erase hzT,c.one _ c.zmem] at hd
  have hdeg := card_le_card (filter_subset_filter (M.Y.Adj z) (erase_subset z (S \ C)))
  change (neigh M ((S \ C).erase z) z).card ≤ (neigh M (S \ C) z).card at hdeg
  have h11 : S.card ≤ 11 := by
    by_contra! hh
    have h3 : 3 ≤ ((S \ C).erase z).card := by
      rw [card_erase_of_mem hzT,card_sdiff_of_subset hC]
      omega
    have h12 := (p.floor _ ((erase_subset z (S \ C)).trans sdiff_subset)).2 h3
    omega
  have low : ∃ i ∈ E, q i ≤ 3 := by
    by_contra! hh
    have h := addedCost p hC cl hq hE hh
    have hf := (p.floor _ (show S \ C ⊆ S from sdiff_subset)).2 (c.triSize ▸ card_le_card hT)
    change (C.card.choose 2 : ℤ) + C.card * (3 : ℤ) - 6 * C.card + E.card ≤
      pot M d S - pot M d (S \ C) at h
    rw [h8] at h
    norm_num [Nat.choose] at h
    omega
  obtain ⟨i,hi,hqi⟩ := low
  have hiS := (memExt.mp hi).1
  have di := p.eq i hiS
  unfold dem at di
  have hu := degUpper hiS
  have hv := c.flip.jmem
  have hw := c.flip.swap.jmem
  have hk := c.swap.jmem
  exact bowPay p z j k v w i (m.sub c.zmem) (m.sub c.jmem) (m.sub hk)
    (m.sub hv) (m.sub hw) hiS (c.one _ c.zmem).le (c.one _ c.jmem).le
    ((c.one _ hk).le.trans (by decide)) (c.one _ hv).le ((c.one _ hw).le.trans (by decide))
    (by omega) c.njv c.njw c.nkv c.nkw c.zj c.zk c.zv c.zw (memExt.mp hi).2.2.symm
    c.jk c.jv c.jw (c.central p m he hi) c.kv c.kw (c.swap.central p m he hi)
    c.vw (c.flip.central p m he hi) (c.flip.swap.central p m he hi)

private lemma bowBound (p : Patch M S q d) (c : Bow M d U z j k v w) (h : U ⊆ S) :
    18 ≤ pot M d S := by
  by_contra! hh
  obtain ⟨T,_,b,p',m,hl⟩ := minBlock p c.block h Subset.rfl h
  exact bowImpossible c p' m (by omega)

end
end LeafPath
open LeafPath

/-- **Lemma: $+4$ Potential Per Induced Residual
    Unit Leaf and Two-Mark Restriction at Excess $\le 18$.** -/
theorem residual_unit_leaf_potential {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    -- (1) Single induced c-unit leaf attachment raises every containing subset's potential by +4:
    (∀ (R : ProperChargedRestriction M) (U₀ : Finset R.FVert) (D₀ : ℤ) (v u₀ : R.FVert),
      U₀.Nonempty →
      (R.F.induce (U₀ : Set R.FVert)).Connected →
      (∀ u ∈ U₀, R.IsCUnit u) →
      D₀ ≤ R.piPot U₀ →
      (∀ A : Finset R.FVert, U₀ ⊆ A → D₀ ≤ R.piPot A) →
      v ∉ U₀ → u₀ ∈ U₀ → R.IsCUnit v →
      (∀ u ∈ U₀, R.F.Adj v u ↔ u = u₀) →
      ∀ A : Finset R.FVert, U₀ ⊆ A → v ∈ A → D₀ + 4 ≤ R.piPot A) ∧
    -- (2) Induced c-unit tree U forces piPot(A) >= 4|U| + 1:
    (∀ (R : ProperChargedRestriction M) (U A : Finset R.FVert),
      U.Nonempty → U ⊆ A →
      (R.F.induce (U : Set R.FVert)).Connected →
      inducedEdges R.F U + 1 = U.card →
      (∀ u ∈ U, R.IsCUnit u) →
      4 * (U.card : ℤ) + 1 ≤ R.piPot A) ∧
    -- (3) Omitting isolated unit x and two nonadjacent neighbors i, j yields H <= 18:
    (∀ (x i j : M.Vert),
      M.IsIsolatedUnit x → i ≠ j → ¬ M.Y.Adj i j → M.Y.Adj x i → M.Y.Adj x j →
      ∃ R : ProperChargedRestriction M,
        R.H = M.excess + 7 - ((M.load i : ℤ) + (M.load j : ℤ)) ∧
        R.H ≤ 18 ∧
        (∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ i ∧ u ≠ j) ∧
        ∀ u : R.FVert,
          R.charge u = M.load u.1 +
            (by classical exact (if M.Y.Adj i u.1 then 1 else 0) + (if M.Y.Adj j u.1 then 1 else 0))) := by
  classical
  refine ⟨?_,?_,twoMark M⟩
  · intro R U k v u _ hc hd _ hk hv hu he ha A hA hvA
    rw [← liftPot]
    apply leaf (original R) (U := liftS R U) (v := v.val) (u := u.val)
      ((flatSub M R.fVerts U (liftS R U) (fun _ => mem_map)).connected_iff.mp hc)
      _ (mt liftMem.mp hv) (liftMem.mpr hu) ((deq R v).trans he) _ _ _
      (liftSub R A) (map_subset_map.mpr hA) (liftMem.mpr hvA)
    · intro w hw0
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hw0
      exact (deq R w).trans (hd _ hw)
    · intro w hw0
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hw0
      exact (ha w hw).trans Subtype.ext_iff
    · intro B hb hU
      let C := univ.filter (fun w : R.FVert => w.val ∈ B)
      have hC : liftS R C = B := by
        ext w
        constructor
        · intro hw0
          obtain ⟨w,hw,rfl⟩ := mem_map.mp hw0
          exact (mem_filter.mp hw).2
        · exact fun hw => mem_map.mpr ⟨⟨w,hb hw⟩,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
      rw [← hC,liftPot]
      exact hk C fun w hw => mem_filter.mpr ⟨mem_univ _,hU (liftMem.mpr hw)⟩
  · intro R U A hn hu hc he hd
    let f := flatSub M R.fVerts U (liftS R U) (fun _ => mem_map)
    rw [← liftPot,← show (liftS R U).card = U.card from card_map _]
    refine treeBound (original R) _ hn.map (f.connected_iff.mp hc) ?_ ?_ _
      (liftSub R A) (map_subset_map.mpr hu)
    · rw [show inducedEdges M.Y (liftS R U) = inducedEdges R.F U from
        (Nat.card_congr f.mapEdgeSet).symm,card_map]
      exact he
    · intro w hw0
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hw0
      exact (deq R w).trans (hd _ hw)

/-- **Lemma: Positively Charged Unit
    Triangles and Excess $\ge 18$ for Two Unit Triangles Sharing a Vertex.** -/
theorem two_unit_triangles_excess_ge_eighteen {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    (∀ (R : ProperChargedRestriction M) (O : Finset R.FVert),
      O.card = 3 → R.F.IsClique (O : Set R.FVert) →
      (∀ o ∈ O, R.IsCUnit o ∧ 1 ≤ R.charge o) →
      (R.H = 12 → ¬ ∃ w : R.FVert, w ∉ O ∧ ∀ o ∈ O, ¬ R.F.Adj w o) ∧
      (R.H ≤ 13 →
        2 ≤ Nat.card { w : R.FVert // w ∉ O ∧ ∀ o ∈ O, ¬ R.F.Adj w o } →
        ∀ o ∈ O, R.charge o = 2 ∧
          Nat.card { u : R.FVert // u ∉ O ∧ R.F.Adj o u } = 7 ∧
          R.F.IsClique { u : R.FVert | u ∉ O ∧ R.F.Adj o u })) ∧
    (∀ (R : ProperChargedRestriction M) (z j k v w : R.FVert),
      ([z, j, k, v, w] : List R.FVert).Nodup →
      R.IsCUnit z → R.IsCUnit j → R.IsCUnit k → R.IsCUnit v → R.IsCUnit w →
      R.F.Adj z j → R.F.Adj z k → R.F.Adj j k →
      R.F.Adj z v → R.F.Adj z w → R.F.Adj v w →
      ¬ R.F.Adj j v → ¬ R.F.Adj j w → ¬ R.F.Adj k v → ¬ R.F.Adj k w →
      18 ≤ R.H) := by
  classical
  constructor
  · intro R O hc ht hd
    let U := liftS R O
    have hu : U.card = 3 := (card_map _).trans hc
    have cl : M.Y.IsClique (U : Set M.Vert) := by
      intro a ha b hb hab
      obtain ⟨a,h1,rfl⟩ := mem_map.mp ha
      obtain ⟨b,h2,rfl⟩ := mem_map.mp hb
      exact ht h1 h2 (fun h => hab (congrArg Subtype.val h))
    have one (v) (hv : v ∈ U) : demands R v = 1 := by
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      exact (deq R w).trans (hd w hw).1
    let W := {w : R.FVert // w ∉ O ∧ ∀ o ∈ O, ¬ R.F.Adj w o}
    have aux (x y : W) (e : x ≠ y ∨ R.H ≤ 12) (hH : R.H ≤ 13) (o) (ho : o ∈ O) :=
      triExterior (original R) (liftSub R O) hu (liftMem.mpr ho) one cl
        ((originalH R).le.trans hH) (by rw [qeq]; exact (hd o ho).2)
        x.val.property y.val.property (mt liftMem.mp x.property.1) (mt liftMem.mp y.property.1)
        (x.property.2 o ho) (y.property.2 o ho)
        (e.imp (fun h he => h (Subtype.ext (Subtype.ext he))) ((originalH R).le.trans ·))
    constructor
    · rintro h ⟨x,hx,he⟩
      obtain ⟨o,ho⟩ := card_pos.mp (show 0 < O.card by omega)
      have hh := (aux ⟨x,hx,he⟩ ⟨x,hx,he⟩ (.inr h.le) (by omega) o ho).1
      rw [originalH] at hh
      omega
    · intro hH hw o ho
      rw [Nat.card_eq_fintype_card] at hw
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hw
      obtain ⟨x,y,hxy⟩ := exists_pair_ne W
      obtain ⟨_,hq,hn,hcl⟩ := aux x y (.inl hxy) hH o ho
      have mem (v : R.FVert) :
          v.val ∈ extN M R.fVerts U o.val ↔ v ∉ O ∧ R.F.Adj o v := by
        rw [memExt,and_iff_right v.property,adj_comm]
        exact and_congr (not_congr liftMem) Iff.rfl
      refine ⟨(qeq R o).symm.trans hq,?_,fun a ha b hb he =>
        hcl ((mem a).mpr ha) ((mem b).mpr hb) (fun h => he (Subtype.ext h))⟩
      rw [← hn,← Nat.card_eq_finsetCard]
      exact Nat.card_congr ⟨fun v => ⟨v.val.val,(mem _).mpr v.property⟩,
        fun v => ⟨⟨v.val,(memExt.mp v.property).1⟩,(mem _).mp v.property⟩,
        fun _ => rfl,fun _ => rfl⟩
  · intro R z j k v w hn hz hj hk hv hw ezj ezk ejk ezv ezw evw ejv ejw ekv ekw
    let U := insert j.val (insert k.val (triple z.val v.val w.val))
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    have hU : U ⊆ R.fVerts :=
      insert_subset j.property (insert_subset k.property (insert_subset z.property
        (insert_subset v.property (singleton_subset_iff.mpr w.property))))
    rw [← originalH]
    refine bowBound (original R) (z := z.val) (j := j.val) (k := k.val) (v := v.val)
      (w := w.val) ⟨rfl,?_,ezj,ezk,ejk,ezv,ezw,evw,ejv,ejw,ekv,ekw,
        fun e => hn.2.1.2.1 (Subtype.ext e),fun e => hn.2.1.2.2 (Subtype.ext e),
        fun e => hn.2.2.1.1 (Subtype.ext e),fun e => hn.2.2.1.2 (Subtype.ext e)⟩ hU
    intro a ha
    simp only [triple,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · exact (deq R j).trans hj
    · exact (deq R k).trans hk
    · exact (deq R z).trans hz
    · exact (deq R v).trans hv
    · exact (deq R w).trans hw

/-- **Lemma: Charge Thresholds on an Induced
    Three-Vertex Residual Unit Path at Excess $\le 14, 15, 16$.** -/
theorem three_unit_path_charge_thresholds {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M)
    (hCard : 4 ≤ R.fVerts.card)
    (v y t : R.FVert)
    (hv : R.IsCUnit v) (hy : R.IsCUnit y) (ht : R.IsCUnit t)
    (hPath : IsInducedPath R.F [v, y, t]) :
    (R.H ≤ 14 →
      R.charge v = 0 ∧ R.charge y = 0 ∧ R.charge t = 0 ∧
      ∀ w : R.FVert, w ≠ v → w ≠ y → w ≠ t →
        1 + ((by classical exact
          (if R.F.Adj w v then 1 else 0) +
          (if R.F.Adj w y then 1 else 0) +
          (if R.F.Adj w t then 1 else 0)) : ℤ) ≤ R.cDemand w) ∧
    (R.H ≤ 15 →
      R.charge v ≤ 1 ∧ R.charge t ≤ 1 ∧ (2 ≤ R.charge y → R.charge v = 0 ∧ R.charge t = 0)) ∧
    (R.H ≤ 16 →
      (∀ u : R.FVert, R.IsCUnit u → ¬ (R.F.Adj u v ∧ R.F.Adj u y) ∧ ¬ (R.F.Adj u y ∧ R.F.Adj u t)) →
      min (R.charge v) (R.charge y) ≤ 1 ∧ min (R.charge y) (R.charge t) ≤ 1) := by
  classical
  have c := toChain R v y t hv hy ht hPath
  have aux (v y t : R.FVert) (c : Chain M (demands R) v.val y.val t.val)
      (he : R.H ≤ 16)
      (hf : R.H ≤ 15 ∨ Free M R.fVerts (demands R) v.val y.val t.val ∧ 2 ≤ R.charge y) :
      13 + 2 * (R.charge v : ℤ) ≤ R.H ∧ (R.H ≤ 14 → R.charge y = 0) ∧
        (R.H ≤ 15 → 2 ≤ R.charge y → R.charge v = 0) := by
    have h := endBound (original R) c
      (insert_subset v.property (insert_subset y.property (singleton_subset_iff.mpr t.property)))
      hCard ((originalH R).le.trans he) (by rw [originalH,qeq]; exact hf)
    rwa [originalH,qeq,qeq] at h
  refine ⟨fun h => ?_,fun h => ?_,fun h hf => ?_⟩
  · have a := aux v y t c (by omega) (.inl (by omega))
    have b := aux t y v c.rev (by omega) (.inl (by omega))
    exact ⟨by omega,a.2.1 h,by omega,extResult R v y t c (by omega)⟩
  · have a := aux v y t c (by omega) (.inl h)
    have b := aux t y v c.rev (by omega) (.inl h)
    exact ⟨by omega,by omega,fun e => ⟨a.2.2 h e,b.2.2 h e⟩⟩
  · by_cases e : 2 ≤ R.charge y
    · have f : Free M R.fVerts (demands R) v.val y.val t.val := by
        intro w hw hd
        exact hf ⟨w,hw⟩ ((deq R ⟨w,hw⟩).symm.trans hd)
      have a := aux v y t c h (.inr ⟨f,e⟩)
      have b := aux t y v c.rev h (.inr ⟨fun w hw hd =>
        ⟨fun ⟨a,b⟩ => (f w hw hd).2 ⟨b,a⟩,fun ⟨a,b⟩ => (f w hw hd).1 ⟨b,a⟩⟩,e⟩)
      omega
    · omega

/-- **Lemma: Strict Exterior Demand off an Induced
    Three-Vertex Residual Unit Path at Excess $\le 15$.** -/
theorem three_unit_path_strict_exterior_fifteen {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M)
    (hH : R.H ≤ 15)
    (v y t : R.FVert)
    (hv : R.IsCUnit v) (hy : R.IsCUnit y) (ht : R.IsCUnit t)
    (hPath : IsInducedPath R.F [v, y, t]) :
    ∀ s : R.FVert, s ≠ v → s ≠ y → s ≠ t →
      1 + ((by classical exact
        (if R.F.Adj s v then 1 else 0) +
        (if R.F.Adj s y then 1 else 0) +
        (if R.F.Adj s t then 1 else 0)) : ℤ) ≤ R.cDemand s := by
  exact extResult R v y t (toChain R v y t hv hy ht hPath) hH

end EarthMoon
