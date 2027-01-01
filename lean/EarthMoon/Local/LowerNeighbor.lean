import EarthMoon.Polynomial.Master
import EarthMoon.Polynomial.Merging
import EarthMoon.Polynomial.CappedRing
import EarthMoon.Polynomial.LoadedMin
import EarthMoon.Local.UnitConnections
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Lower-Neighbor Deletion and Nine-Center Residual Unit Triangles

Main declarations:
- `EarthMoon.lower_neighbor_release`
- `EarthMoon.lower_neighbor_triangle_nine_centers`
-/

namespace EarthMoon

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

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

private lemma demandDrop {x y : M.Vert}
    (R : ProperChargedRestriction M)
    (hv : ∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y)
    (hq : ∀ u : R.FVert, R.charge u = M.load u.1 + (if M.Y.Adj y u.1 then 1 else 0))
    (hxy : M.Y.Adj x y) (u : R.FVert) :
    M.demand u.val = R.cDemand u + (if M.Y.Adj x u.val then 1 else 0) := by
  classical
  have h : (univ : Finset M.Vert) = insert x (insert y R.fVerts) := by
    ext z
    simp only [mem_univ, mem_insert, hv]
    tauto
  unfold LoadedMinFailure.demand ProperChargedRestriction.cDemand ProperChargedRestriction.F
  rw [degSub, degAll, h, neighInsert _ _ _ _ (by simp [hv,hxy.ne]),
    neighInsert _ _ _ _ (by simp [hv]), hq]
  split_ifs <;> omega

private lemma oldImpossible (x a b c : M.Vert) (hx : M.IsIsolatedUnit x)
    (ha : M.IsUnitVert a) (hax : a ≠ x)
    (hb : M.IsUnitVert b ∨ M.IsDoubleVert b ∧ M.Y.Adj x b)
    (hc : M.IsUnitVert c ∨ M.IsDoubleVert c ∧ M.Y.Adj x c)
    (hab : M.Y.Adj a b) (hac : M.Y.Adj a c) (hbc : M.Y.Adj b c) : False := by
  classical
  rcases hb with hb|⟨hb,hxb⟩ <;> rcases hc with hc|⟨hc,hxc⟩
  · have h := (unit_sites_matching M).1 a ha
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff] at h
    exact hbc.ne (congrArg Subtype.val (h ⟨b,hb,hab⟩ ⟨c,hc,hac⟩))
  · exact (short_clique_boundary M).2 a b ha hb hab |>.1 c hc ⟨hac,hbc⟩
  · exact (short_clique_boundary M).2 a c ha hc hac |>.1 b hb ⟨hab,hbc.symm⟩
  · have h := common_double_clique_lt_demand_sum M x a hax.symm (hx.2 a ha) {b,c}
      (by simp only [mem_insert,mem_singleton]; rintro w (rfl|rfl)
          · exact ⟨hb,hxb,hab⟩
          · exact ⟨hc,hxc,hac⟩)
      (by simp [hbc])
    simp [hbc.ne, show M.demand x = 1 from hx.1, show M.demand a = 1 from ha] at h

private lemma allDoubles {x : M.Vert} (hx : M.IsIsolatedUnit x)
    (R : ProperChargedRestriction M) (hn : x ∉ R.fVerts)
    (hd : ∀ u : R.FVert, M.demand u.val = R.cDemand u +
      (if M.Y.Adj x u.val then 1 else 0))
    (U : Finset R.FVert) (hc : 3 ≤ U.card)
    (hu : ∀ u ∈ U, R.IsCUnit u) (ht : R.F.IsClique (U : Set R.FVert)) :
    ∀ u ∈ U, M.IsDoubleVert u.1 ∧ M.Y.Adj x u.1 := by
  classical
  have cases' (u) (h : u ∈ U) : M.IsUnitVert u.val ∨ M.IsDoubleVert u.val ∧ M.Y.Adj x u.val := by
    have e := hd u
    rw [show R.cDemand u = 1 from hu u h] at e
    split at e
    · exact Or.inr ⟨e, by assumption⟩
    · exact Or.inl e
  intro u h
  refine (cases' u h).resolve_left fun ho => ?_
  obtain ⟨b,hb,c,hc',hne⟩ := one_lt_card.mp
    (show 1 < (U.erase u).card by rw [card_erase_of_mem h]; omega)
  obtain ⟨hbu,hb'⟩ := mem_erase.mp hb
  obtain ⟨hcu,hc''⟩ := mem_erase.mp hc'
  exact oldImpossible M x u.val b.val c.val hx ho (fun h => hn (h ▸ u.property))
    (cases' b hb') (cases' c hc'') (ht h hb' hbu.symm) (ht h hc'' hcu.symm)
    (ht hb' hc'' hne)

private lemma edgeBound {x : M.Vert} (hx : M.IsIsolatedUnit x)
    (R : ProperChargedRestriction M) (hn : 4 ≤ R.fVerts.card) (hH : R.H = 12)
    (hnx : x ∉ R.fVerts)
    (hd : ∀ u : R.FVert, M.demand u.val = R.cDemand u +
      (if M.Y.Adj x u.val then 1 else 0)) :
    ∀ u v : R.FVert, R.IsCUnit u → R.IsCUnit v → R.F.Adj u v →
      R.charge u ≤ 1 ∧ R.charge v ≤ 1 := by
  classical
  apply ((master_short_token_and_clique_release M).2.2.1 R hn hH).1
  rintro ⟨he,ht,hu⟩
  have hd := allDoubles M hx R hnx hd univ (by rw [card_univ,Fintype.card_coe,he]; decide)
    (fun u _ => hu u) (by simpa using ht)
  have hk : M.Y.IsClique (R.fVerts : Set M.Vert) :=
    fun a ha b hb hne => ht (Set.mem_univ (⟨a,ha⟩ : R.FVert))
      (Set.mem_univ (⟨b,hb⟩ : R.FVert)) (fun e => hne (congrArg Subtype.val e))
  have h := cliqueBound M (insert x R.fVerts) (by
    rw [coe_insert]
    exact hk.insert (fun b hb _ => (hd ⟨b,hb⟩ (mem_univ _)).2))
  rw [card_insert_of_notMem hnx,he] at h
  contradiction

private lemma lowerSize {x y : M.Vert} (hxy : M.Y.Adj x y)
    (R : ProperChargedRestriction M)
    (hv : ∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y) :
    4 ≤ R.fVerts.card := by
  classical
  have h : (univ : Finset M.Vert) = insert x (insert y R.fVerts) := by
    ext z
    simp only [mem_univ, mem_insert, hv]
    tauto
  have e := sizeUniv M
  rw [h, card_insert_of_notMem (by simp [hv,hxy.ne]), card_insert_of_notMem (by simp [hv])] at e
  have := sizeY M
  omega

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
    (hd : ∀ v ∈ S, dem M S q v ≤ M.demand v) (v : (S : Set M.Vert)) :
    q v.val + deg (subG M S) v ≤ deg D v.val.val := by
  have hh := hd v.val v.property
  rw [← demDegree M q S v, LoadedMinFailure.demand] at hh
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
    (hs : S.card < M.verts.card) (hq : ∀ v ∈ S, q v ≤ 9)
    (hd : ∀ v ∈ S, dem M S q v ≤ M.demand v) (hf : failsOn M S q) :
    ∃ Z ⊆ S, 3 ≤ Z.card ∧ 12 ≤ over M q Z := by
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
    have := hq v.val (hz' v.property)
    unfold a
    omega
  rw [he] at ht
  let R : ProperChargedRestriction M := {
    fVerts := Z
    proper := lt_of_le_of_lt (card_le_card hz') hs
    charge := fun v => q v.val
    charge_le_ten := fun v => le_trans (hq v.val (hz' v.property)) (by decide)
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
    have := hq u (hz' hu)
    change 1 ≤ dem M Z q u at hp
    unfold dem at hp
    omega
  refine ⟨Z,hz',hc,?_⟩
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
  cap : ∀ v ∈ S, q v ≤ 9
  bound : ∀ v ∈ S, d v ≤ M.demand v
  pos : ∀ v ∈ S, 1 ≤ d v
  eq : ∀ v ∈ S, dem M S q v = d v
  np : NoPay M S d

variable {M} {S : Finset M.Vert} {q : M.Vert → ℕ} {d : M.Vert → ℤ}

private noncomputable def Patch.restrict (p : Patch M S q d) : ProperChargedRestriction M where
  fVerts := S
  proper := p.small
  charge := fun v => q v.1
  charge_le_ten := fun v => (p.cap _ v.2).trans (by decide)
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

private lemma Patch.fail (p : Patch M S q d) (hS : S.Nonempty) : failsOn M S q :=
  ((master_charged_restriction_floor M).2 p.restrict).1 hS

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

private lemma Patch.shrink (p : Patch M S q d) (T : Finset M.Vert) (ht : T ⊆ S)
    (hc : 4 ≤ T.card) (he : pot M d T = 12) :
    ∃ Q, Patch M T Q d ∧ ∀ v ∈ T, Q v ≤ 6 := by
  classical
  let Q := fun v => q v + ((neigh M S v).card - (neigh M T v).card)
  have eq (v) (hv : v ∈ T) : dem M T Q v = d v := by
    have := p.eq v (ht hv)
    have h : (neigh M T v).card ≤ (neigh M S v).card :=
      card_le_card (filter_subset_filter _ ht)
    unfold dem at *
    unfold Q
    omega
  have hb (v) (hv : v ∈ T) : Q v ≤ 6 := by
    have hi := (p.floor (T.erase v) ((erase_subset _ _).trans ht)).2
      (by rw [card_erase_of_mem hv]; omega)
    have hr : (neigh M (T.erase v) v).card = (neigh M T v).card := by
      have e := neighInsert M (T.erase v) v v (notMem_erase _ _)
      simpa [insert_erase hv] using e.symm
    have hi' := eq v hv
    unfold dem at hi'
    unfold pot at hi he
    have hed := edgeInsert M (T.erase v) v (notMem_erase _ _)
    rw [insert_erase hv,hr] at hed
    have hs := add_sum_erase T d hv
    rw [card_erase_of_mem hv] at hi
    omega
  exact ⟨Q,⟨lt_of_le_of_lt (card_le_card ht) p.small, fun v hv => (hb v hv).trans (by decide),
    fun v hv => p.bound v (ht hv),fun v hv => p.pos v (ht hv),eq,noPaySub M p.np ht⟩,hb⟩

private lemma deleteOne (hf : failsOn M S q) (hc : ∀ v ∈ S, q v ≤ 9)
    (r : M.Vert) (hr : r ∈ S) (K : Finset M.Vert) (_hk : K ⊆ S)
    (ht : M.Y.IsClique (K : Set M.Vert))
    (he : ∀ v ∈ K, M.Y.Adj r v ∧ q r < q v) :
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
  have ha : (subG M S).Adj a w.val ↔ M.Y.Adj r w.val.val := Iff.rfl
  simp only [hw,ha,boost]
  by_cases hk' : w.val.val ∈ K
  · simp [hk',(he _ hk').1]
  · simp only [hk',not_false_eq_true,and_true,↓reduceIte]
    split_ifs <;> omega

private lemma cascade (hf : failsOn M S q) (hc : ∀ v ∈ S, q v ≤ 10)
    (U : Finset M.Vert) (hu : U ⊆ S) (ht : M.Y.IsClique (U : Set M.Vert))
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
    rw [connected_iff]
    refine ⟨fun u v => ?_,⟨⟨a,ha⟩⟩⟩
    by_cases h : u = v
    · exact h ▸ Reachable.rfl
    · apply Adj.reachable
      exact ht ((hw _).mp u.property) ((hw _).mp v.property)
        (fun e => h (Subtype.ext (Subtype.ext e)))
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

private lemma pairFail (hf : failsOn M S q) (hc : ∀ v ∈ S, q v ≤ 6)
    (hr : r ∈ S) (hs : s ∈ S) (hu : u ∈ S)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hr' : M.Y.Adj r u) (hs' : M.Y.Adj s u)
    (hl : q r + q s ≤ 10) :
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
  have h := mergedSimple (subG M S) (fun v => 10 - q v.val) hf a b c hab hn hr' hs'
    (show 10 - q u ≤ 10 - q r + (10 - q s) by omega) (fun v => 10 - Q (f v)) (by
      intro v
      have hv := hc (f v) v.val.val.property
      have he : v.val.val = c ↔ f v = u := Subtype.ext_iff
      have h1 : (subG M S).Adj a v.val.val ↔ M.Y.Adj r (f v) := Iff.rfl
      have h2 : (subG M S).Adj b v.val.val ↔ M.Y.Adj s (f v) := Iff.rfl
      simp only [he,h1,h2,Q,boost]
      change _ = 10 - q (f v)
      by_cases hv' : f v = u
      · simp [hv',hr',hs']
        have := hc u hu
        omega
      · simp only [hv',↓reduceIte]
        split_ifs <;> omega)
  refine failIso e (fun v => 10 - Q (f v)) _ (fun _ => rfl) ?_
  convert! h using 1

/-! ### Minimal restrictions containing the triangle

Choose a least-cardinality restriction of potential 12 containing `U` and at least
one other vertex. A vertex outside `U` has charge at most five, since charge six
would allow its removal without changing the potential. -/

private structure Tight (M : LoadedMinFailure D) (S U : Finset M.Vert)
    (q : M.Vert → ℕ) (d : M.Vert → ℤ) : Prop extends Patch M S q d where
  size : 4 ≤ S.card
  sub : U ⊆ S
  three : U.card = 3
  tri : M.Y.IsClique (U : Set M.Vert)
  one : ∀ v ∈ U, d v = 1
  six : ∀ v ∈ S, q v ≤ 6
  eq12 : pot M d S = 12
  minimal : ∀ A ⊆ S, U ⊆ A → 4 ≤ A.card → pot M d A = 12 → S.card ≤ A.card

private lemma tightExists (p : Patch M S q d) (hs : 4 ≤ S.card) (he : over M q S = 12)
    (hu : U ⊆ S) (hc : U.card = 3) (ht : M.Y.IsClique (U : Set M.Vert))
    (hd : ∀ u ∈ U, d u = 1) :
    ∃ T ⊆ S, ∃ Q, Tight M T U Q d := by
  classical
  let L := S.powerset.filter fun A => U ⊆ A ∧ 4 ≤ A.card ∧ pot M d A = 12
  have h : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hu,hs,p.total.trans he⟩
  obtain ⟨T,hT,hm⟩ := exists_min_image L Finset.card ⟨S,h⟩
  obtain ⟨hT,hu',hc',he'⟩ := mem_filter.mp hT
  have hs' := mem_powerset.mp hT
  obtain ⟨Q,p',hb⟩ := p.shrink T hs' hc' he'
  exact ⟨T,hs',Q,p',hc',hu',hc,ht,hd,hb,he',fun A ha h1 h2 h3 =>
    hm A (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans hs'),h1,h2,h3⟩)⟩

private lemma Tight.excess (p : Tight M S U q d) : over M q S = 12 :=
  p.toPatch.total.symm.trans p.eq12

private lemma Tight.outside (p : Tight M S U q d) (hr : r ∈ S) (hn : r ∉ U) :
    q r ≤ 5 := by
  classical
  have hc := p.size
  have hs := p.sub
  have ht : U ⊆ S.erase r := by
    intro v hv
    exact mem_erase.mpr ⟨fun e => hn (e ▸ hv),hs hv⟩
  have hh : S.card ≠ 4 := by
    intro h
    have hp'' : 1 ≤ dem M S q r := (p.pos _ hr).trans (p.eq _ hr).ge
    have hle : neigh M S r ⊆ S.erase r := fun v hv =>
      mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
    have hl := card_le_card hle
    rw [card_erase_of_mem hr,h] at hl
    have := p.six r hr
    unfold dem at hp''
    omega
  have h4 : 4 ≤ (S.erase r).card := by rw [card_erase_of_mem hr]; omega
  have he := p.toPatch.potEq _ (erase_subset r S)
  rw [show S \ S.erase r = {r} by ext v; by_cases e : v = r <;> simp [e,hr],p.excess] at he
  have hz : over M q {r} = (q r : ℤ) - 6 := by
    have h := overInsert M q ∅ r (notMem_empty _)
    simpa [over,emptyEdges M] using h
  have hb := p.six r hr
  by_contra h
  have hm := p.minimal _ (erase_subset r S) ht h4 (by omega)
  rw [card_erase_of_mem hr] at hm
  omega

private lemma overMono {Q : M.Vert → ℕ} (h : ∀ v ∈ S, q v ≤ Q v) :
    over M q S ≤ over M Q S := by
  unfold over
  have hh : (∑ v ∈ S, (q v : ℤ)) ≤ ∑ v ∈ S, (Q v : ℤ) :=
    sum_le_sum (fun v hv => Int.ofNat_le.mpr (h v hv))
  omega

-- A failure after releasing U gives a witness Z. Its complement in the twice-deleted
-- graph has potential at most 12 and contains U, so minimality makes it exactly U.
-- Thus neither mark has positive charge and every remaining charge is forced.
private lemma Tight.pairTest (p : Tight M S U q d)
    (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (hrU : r ∉ U) (hsU : s ∉ U) (Q : M.Vert → ℕ)
    (hle : ∀ v, Q v ≤ boost M (boost M q r) s v)
    {W : Finset M.Vert} (hw : W ⊆ ((S.erase r).erase s) \ U)
    (hf : failsOn M W Q) :
    q r = 0 ∧ q s = 0 ∧
      ∀ v ∈ S, v ≠ r → v ≠ s → v ∉ U → v ∈ W ∧ Q v = boost M (boost M q r) s v := by
  classical
  let T := (S.erase r).erase s
  have hTS : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hs' := mem_erase.mpr ⟨hrs.symm,hs⟩
  have hu : U ⊆ T := by
    intro v hv
    exact mem_erase.mpr ⟨fun e => hsU (e ▸ hv),
      mem_erase.mpr ⟨fun e => hrU (e ▸ hv),p.sub hv⟩⟩
  let b := boost M (boost M q r) s
  have hb : over M b T = 24 - q r - q s := by
    have he : boost M q r s = q s := by simp [boost,hn]
    unfold T b
    rw [overErase hs',overErase hr,p.excess,he]
    omega
  have hd (v) (hv : v ∈ T) : dem M T b v = d v := by
    unfold T b
    rw [demErase hs',demErase hr,p.eq v (hTS hv)]
  have hsub : W ⊆ T := hw.trans sdiff_subset
  have hq (v) (hv : v ∈ W) : Q v ≤ 9 := by
    have := p.six _ (hTS (hsub hv))
    have hh := hle v
    unfold boost at hh
    split_ifs at hh <;> omega
  have hd' (v) (hv : v ∈ W) : dem M W Q v ≤ M.demand v := by
    have hp := (hd v (hsub hv)).le.trans (p.bound _ (hTS (hsub hv)))
    refine (demMono M Q hsub v).trans (le_trans ?_ hp)
    unfold dem
    have : Q v ≤ b v := hle v
    omega
  obtain ⟨Z,hZ,hc,hz⟩ := witness M W Q
    (lt_of_le_of_lt (card_le_card (hsub.trans hTS)) p.small) hq hd' hf
  have hzT := hZ.trans hsub
  have hzU : U ⊆ T \ Z := fun v hv =>
    mem_sdiff.mpr ⟨hu hv,fun h => (mem_sdiff.mp (hw (hZ h))).2 hv⟩
  have h3 := card_le_card hzU
  rw [p.three] at h3
  have hp := (p.toPatch.floor (T \ Z) (sdiff_subset.trans hTS)).2 h3
  have he := potComplement M b T (T \ Z) sdiff_subset
  rw [show T \ (T \ Z) = Z by ext v; simp only [mem_sdiff]; exact
        ⟨fun h => by tauto,fun h => ⟨hzT h,fun e => e.2 h⟩⟩,hb] at he
  have hd'' : pot M (dem M T b) (T \ Z) = pot M d (T \ Z) := by
    unfold pot
    rw [sum_congr (s₁ := T \ Z) (f := dem M T b) (g := d) rfl
      (fun v hv => hd v (mem_sdiff.mp hv).1)]
  rw [hd''] at he
  have hle' : over M Q Z ≤ over M b Z := overMono (fun v _ => hle v)
  have heq : T \ Z = U := by
    apply Eq.symm
    apply eq_of_subset_of_card_le hzU
    rw [p.three]
    by_contra hh
    have hm := p.minimal _ (sdiff_subset.trans hTS) hzU (by omega) (by omega)
    have hl := (card_le_card (show T \ Z ⊆ T from sdiff_subset)).trans
      (card_le_card (erase_subset s (S.erase r)))
    rw [card_erase_of_mem hr] at hl
    omega
  refine ⟨by omega,by omega,?_⟩
  intro v hv hvr hvs hvU
  have hvT : v ∈ T := mem_erase.mpr ⟨hvs,mem_erase.mpr ⟨hvr,hv⟩⟩
  have hvZ : v ∈ Z := by
    by_contra h
    exact hvU (heq ▸ (show v ∈ T \ Z from mem_sdiff.mpr ⟨hvT,h⟩))
  refine ⟨hZ hvZ,?_⟩
  by_contra hh
  have lt : (∑ w ∈ Z, (Q w : ℤ)) < ∑ w ∈ Z, (b w : ℤ) := by
    exact sum_lt_sum (fun w _ => Int.ofNat_le.mpr (hle w))
      ⟨v,hvZ,Int.ofNat_lt.mpr (lt_of_le_of_ne (hle v) hh)⟩
  unfold over at hz he hle'
  omega

private lemma Tight.release (p : Tight M S U q d)
    (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≠ s)
    (hrU : r ∉ U) (hsU : s ∉ U) (hu : u ∈ U) (Q : M.Vert → ℕ)
    (hle : ∀ v, Q v ≤ boost M (boost M q r) s v)
    (hlt : Q u < boost M (boost M q r) s u)
    (hf : failsOn M ((S.erase r).erase s) Q) :
    failsOn M (((S.erase r).erase s) \ U) Q := by
  classical
  have hs' := mem_erase.mpr ⟨hrs.symm,hs⟩
  have sub : U ⊆ (S.erase r).erase s := fun v hv =>
    mem_erase.mpr ⟨fun e => hsU (e ▸ hv),
      mem_erase.mpr ⟨fun e => hrU (e ▸ hv),p.sub hv⟩⟩
  have hd (v) (hv : v ∈ U) :
      dem M ((S.erase r).erase s) (boost M (boost M q r) s) v = 1 := by
    rw [demErase hs',demErase hr,p.eq v (p.sub hv),p.one _ hv]
  apply cascade hf _ U sub p.tri
  · intro v hv
    have he := hd v hv
    have := hle v
    unfold dem at *
    omega
  · refine ⟨u,hu,?_⟩
    have he := hd u hu
    unfold dem at *
    omega
  · intro v hv
    have := p.six v (mem_of_mem_erase (mem_of_mem_erase hv))
    have h := hle v
    unfold boost at h
    split_ifs at h <;> omega

private lemma Tight.test (p : Tight M S U q d)
    (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (hrU : r ∉ U) (hsU : s ∉ U) (hu : u ∈ U) (Q : M.Vert → ℕ)
    (hle : ∀ v, Q v ≤ boost M (boost M q r) s v)
    (hlt : Q u < boost M (boost M q r) s u)
    (hf : failsOn M ((S.erase r).erase s) Q) :
    q r = 0 ∧ q s = 0 ∧
      ∀ v ∈ S, v ≠ r → v ≠ s → v ∉ U → v ∈ (S.erase r).erase s \ U ∧ Q v = boost M (boost M q r) s v := by
  exact p.pairTest hr hs hrs hn hrU hsU Q hle Subset.rfl
    (p.release hr hs hrs hrU hsU hu Q hle hlt hf)

private lemma Tight.pairZero (p : Tight M S U q d)
    (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (hrU : r ∉ U) (hsU : s ∉ U) (hu : u ∈ U)
    (hr' : M.Y.Adj r u) (hs' : M.Y.Adj s u) : q r = 0 ∧ q s = 0 := by
  have hf := pairFail (p.toPatch.fail ⟨r, hr⟩) p.six hr hs (p.sub hu) hrs hn hr' hs'
    (by have := p.outside hr hrU; have := p.outside hs hsU; omega)
  have h := p.test hr hs hrs hn hrU hsU hu _ (fun _ => Nat.sub_le _ _)
    (by simp [boost,hr',hs']) hf
  exact ⟨h.1,h.2.1⟩

private lemma Tight.noExtra (p : Tight M S U q d)
    (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (hrU : r ∉ U) (hsU : s ∉ U) (hu : u ∈ U)
    (hr' : M.Y.Adj r u) (hs' : M.Y.Adj s u)
    (v : M.Vert) (hv : v ∈ S) (hvU : v ∉ U) (hrv : M.Y.Adj r v) :
    q v = 0 ∧ ¬ (M.Y.Adj s v ∧ M.Y.Adj u v) := by
  classical
  obtain ⟨ar,as'⟩ := p.pairZero hr hs hrs hn hrU hsU hu hr' hs'
  have hvs : v ≠ s := fun e => hn (e ▸ hrv)
  have hvu : v ≠ u := fun e => hvU (e.symm ▸ hu)
  have hs0 := mem_erase.mpr ⟨hrs.symm,hs⟩
  have hu0 := mem_erase.mpr ⟨hr'.ne.symm,p.sub hu⟩
  have aux (K L : Finset M.Vert) (hk : K ⊆ S) (hl : L ⊆ S.erase r)
      (hK : M.Y.IsClique (K : Set M.Vert)) (hL : M.Y.IsClique (L : Set M.Vert))
      (ke : ∀ w ∈ K, M.Y.Adj r w ∧ q r < q w)
      (le : ∀ w ∈ L, M.Y.Adj s w ∧ M.Y.Adj r w ∧ w ∉ K)
      (ul : u ∈ L) (vk : v ∈ K ∨ v ∈ L) : False := by
    let b := fun w => boost M q r w - if w ∈ K then 1 else 0
    have hf : failsOn M (S.erase r) b :=
      deleteOne (p.toPatch.fail ⟨r, hr⟩) (fun w hw => (p.six w hw).trans (by decide)) r hr K hk hK ke
    have hb (w) (hw : w ∈ S.erase r) : b w ≤ 9 := by
      have := p.six _ (mem_of_mem_erase hw)
      unfold b boost
      split_ifs <;> omega
    have el (w) (hw : w ∈ L) : M.Y.Adj s w ∧ b s < b w := by
      obtain ⟨a,c,e⟩ := le w hw
      refine ⟨a,?_⟩
      simp [b,boost,as',hn,e,c]
    have hf' := deleteOne hf hb s hs0 L hl hL el
    have hle (w) : boost M b s w - (if w ∈ L then 1 else 0) ≤
        boost M (boost M q r) s w :=
      (Nat.sub_le _ _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)
    have hlt (w) (hw : w ∈ K ∨ w ∈ L) :
        boost M b s w - (if w ∈ L then 1 else 0) < boost M (boost M q r) s w := by
      have ha := hw.elim (fun h => (ke w h).1) (fun h => (le w h).2.1)
      simp only [b,boost,ha,↓reduceIte]
      split_ifs <;> first | omega | tauto
    exact (hlt v vk).ne ((p.test hr hs hrs hn hrU hsU hu _ hle (hlt u (.inr ul)) hf').2.2
      v hv hrv.ne.symm hvs hvU).2
  constructor
  · by_contra h
    exact aux {v} {u} (singleton_subset_iff.mpr hv) (singleton_subset_iff.mpr hu0)
      (by simp) (by simp) (by simp [hrv,ar,Nat.pos_of_ne_zero h])
      (by simp [hs',hr',hvu.symm]) (by simp) (by simp)
  · rintro ⟨hsv,huv⟩
    exact aux ∅ {u,v} (empty_subset _) (insert_subset hu0 (singleton_subset_iff.mpr (mem_erase.mpr ⟨hrv.ne.symm,hv⟩)))
      (by simp) (by simp [huv]) (by simp) (by simp [hs',hr',hsv,hrv]) (by simp) (by simp)

private lemma patchH (p : Patch M S q d) : p.restrict.H = over M q S := by
  unfold ProperChargedRestriction.H over
  rw [← sum_attach S (fun v => (q v : ℤ))]
  rfl

private lemma Patch.compare (p : Patch M S q d) (he : over M q S = 12)
    (hu : U ⊆ S) (hc : 2 ≤ U.card) (ht : M.Y.IsClique (U : Set M.Vert))
    (ho : ∀ v ∈ U, d v = 1) (h : u ∈ U) (hr : r ∈ S) (hn : r ∉ U)
    (had : M.Y.Adj r u) : q u ≤ q r := by
  classical
  by_contra! hlt
  have hS : U ⊆ S.erase r := fun v hv => mem_erase.mpr ⟨fun e => hn (e ▸ hv),hu hv⟩
  let Q := fun v => boost M q r v - if v ∈ ({u} : Finset M.Vert) then 1 else 0
  have hf : failsOn M (S.erase r) Q :=
    deleteOne (p.fail ⟨r, hr⟩) p.cap r hr {u} (singleton_subset_iff.mpr (hu h)) (by simp)
      (by simp [had,hlt])
  have hq (v) (hv : v ∈ S.erase r) : Q v ≤ 10 := by
    have := p.cap _ (mem_of_mem_erase hv)
    unfold Q boost
    split_ifs <;> omega
  have hd (v) (hv : v ∈ U) : dem M (S.erase r) Q v ≤ 1 := by
    have hx := demErase (M := M) (q := q) hr v
    rw [p.eq _ (hu hv),ho _ hv] at hx
    unfold dem at *
    unfold Q
    omega
  have hd0 : dem M (S.erase r) Q u ≤ 0 := by
    have hx := demErase (M := M) (q := q) hr u
    rw [p.eq _ (hu h),ho _ h] at hx
    unfold dem at *
    simp [Q,boost,had] at *
    omega
  have hf' := cascade hf hq U hS ht hd ⟨u,h,hd0⟩
  let T := S.erase r \ U
  have hTS : T ⊆ S := sdiff_subset.trans (erase_subset _ _)
  have hq' (v) (hv : v ∈ T) : Q v ≤ 9 := by
    have h6 : q v ≤ 6 := by
      by_cases h4 : 4 ≤ S.card
      · have h1 := (((master_charged_restriction_floor M).2 p.restrict).2.2 h4
          ⟨v,hTS hv⟩).2
        rw [patchH p,he] at h1
        change (q v : ℤ) ≤ _ at h1
        omega
      have hu' : U ⊆ (S.erase r).erase v := fun a ha =>
        mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ ha),hS ha⟩
      have hh := card_le_card hu'
      rw [card_erase_of_mem (mem_sdiff.mp hv).1,card_erase_of_mem hr] at hh
      omega
    unfold Q boost
    split_ifs <;> omega
  have hd' (v) (hv : v ∈ T) : dem M T Q v ≤ M.demand v := by
    refine (demMono M Q sdiff_subset v).trans ?_
    have hx := demErase (M := M) (q := q) hr v
    rw [p.eq _ (hTS hv)] at hx
    have := p.bound v (hTS hv)
    unfold dem at *
    unfold Q
    omega
  obtain ⟨Z,hZ,_,hz⟩ := witness M T Q
    (lt_of_le_of_lt (card_le_card hTS) p.small) hq' hd' hf'
  have hzr : r ∉ Z := fun h => (mem_erase.mp (mem_sdiff.mp (hZ h)).1).1 rfl
  have hi : insert r Z ⊆ S := insert_subset hr (hZ.trans hTS)
  have hu' : U ⊆ S \ insert r Z := fun v hv =>
    mem_sdiff.mpr ⟨hu hv,fun e => (mem_insert.mp e).elim (fun e => hn (e ▸ hv))
      (fun h => (mem_sdiff.mp (hZ h)).2 hv)⟩
  have h9 : 9 ≤ pot M d (S \ insert r Z) := by
    have h2 := hc.trans (card_le_card hu')
    have hp := p.floor _ (show S \ insert r Z ⊆ S from sdiff_subset)
    rcases h2.eq_or_lt with e|e
    · exact hp.1 e.symm
    · exact (show (9 : ℤ) ≤ 12 by decide).trans (hp.2 e)
  rw [p.potEq _ sdiff_subset,Finset.sdiff_sdiff_eq_self hi,he,overInsert _ _ _ _ hzr] at h9
  have hm : over M Q Z ≤ over M (boost M q r) Z := overMono (fun _ _ => Nat.sub_le _ _)
  omega

private lemma nonedge {A : Finset M.Vert} (ht : ¬ M.Y.IsClique (A : Set M.Vert)) :
    ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ ¬ M.Y.Adj r s := by
  unfold SimpleGraph.IsClique Set.Pairwise at ht
  push Not at ht
  exact ht

private lemma Tight.exterior (p : Tight M S U q d)
    (hx : M.IsIsolatedUnit x) (hn : x ∉ S)
    (hd : ∀ v ∈ S, M.demand v = d v + if M.Y.Adj x v then 1 else 0)
    (hu : u ∈ U) :
    let A := neigh M S u \ U
    q u = 0 ∧ A.card = 9 ∧ (∀ a ∈ A, q a = 0) ∧
    (∀ a ∈ A, ∀ v ∈ S, v ∉ U → M.Y.Adj a v → q v = 0) ∧
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ c → M.Y.Adj a b → M.Y.Adj b c → M.Y.Adj a c) := by
  classical
  intro A
  let R := p.toPatch.restrict
  have he (v : R.FVert) : R.cDemand v = d v.val :=
    (demDegree M q S v).trans (p.eq _ v.property)
  have hb := edgeBound M hx R p.size ((patchH p.toPatch).trans p.excess) hn
    (fun v => by rw [he]; exact hd _ v.property)
  have h1 : q u ≤ 1 := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (U.erase u).card by
      rw [card_erase_of_mem hu,p.three]; decide)
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    exact (hb ⟨u,p.sub hu⟩ ⟨v,p.sub hv⟩ ((he _).trans (p.one _ hu))
      ((he _).trans (p.one _ hv)) (p.tri hu hv hne.symm)).1
  have hA (a) (ha : a ∈ A) : a ∈ S ∧ a ∉ U ∧ M.Y.Adj a u :=
    ⟨(mem_filter.mp (mem_sdiff.mp ha).1).1,(mem_sdiff.mp ha).2,
      (mem_filter.mp (mem_sdiff.mp ha).1).2.symm⟩
  have h9 : A.card + q u = 9 := by
    have hs : U.erase u ⊆ neigh M S u := fun v hv =>
      mem_filter.mpr ⟨p.sub (mem_erase.mp hv).2,p.tri hu (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm⟩
    have e : A = neigh M S u \ U.erase u := by
      ext v
      by_cases h : v = u <;> simp [A,neigh,h]
    have hh := (p.eq _ (p.sub hu)).trans (p.one _ hu)
    unfold dem at hh
    rw [e,card_sdiff_of_subset hs,card_erase_of_mem hu,p.three]
    omega
  have hncl : ¬ M.Y.IsClique (A : Set M.Vert) := by
    intro h
    have hh := cliqueBound M (insert u A) (by
      rw [coe_insert]
      exact h.insert fun a ha _ => (hA a ha).2.2.symm)
    rw [card_insert_of_notMem (by simp [A,hu])] at hh
    omega
  obtain ⟨r,hr,s,hs,hrs,hnrs⟩ := nonedge hncl
  have pair (a) (ha : a ∈ A) (b) (hb : b ∈ A) (hne : a ≠ b) (hn : ¬ M.Y.Adj a b) :=
    p.pairZero (hA a ha).1 (hA b hb).1 hne hn (hA a ha).2.1 (hA b hb).2.1 hu
      (hA a ha).2.2 (hA b hb).2.2
  have extra (a) (ha : a ∈ A) (b) (hb : b ∈ A) (hne : a ≠ b) (hn : ¬ M.Y.Adj a b) :=
    p.noExtra (hA a ha).1 (hA b hb).1 hne hn (hA a ha).2.1 (hA b hb).2.1 hu
      (hA a ha).2.2 (hA b hb).2.2
  have h0 := p.toPatch.compare p.excess p.sub (by rw [p.three]; decide)
    p.tri p.one hu (hA r hr).1 (hA r hr).2.1 (hA r hr).2.2
  have hr0 := (pair r hr s hs hrs hnrs).1
  have htr (a) (ha : a ∈ A) (b) (hb : b ∈ A) (c) (hc : c ∈ A)
      (hne : a ≠ c) (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) : M.Y.Adj a c := by
    by_contra h
    exact (extra a ha c hc hne h b (hA b hb).1 (hA b hb).2.1 hab).2
      ⟨hbc.symm,(hA b hb).2.2.symm⟩
  refine ⟨by omega,by omega,?_,?_,htr⟩
  · intro a ha
    by_cases h : r = a
    · exact h ▸ hr0
    by_cases e : M.Y.Adj r a
    · exact (extra r hr s hs hrs hnrs a (hA a ha).1 (hA a ha).2.1 e).1
    exact (pair r hr a ha h e).2
  · intro a ha v hv hv' had
    by_cases e : a = r
    · subst a; exact (extra r hr s hs hrs hnrs v hv hv' had).1
    by_cases h : M.Y.Adj a r
    · by_cases e' : a = s
      · subst a; exact (hnrs h.symm).elim
      exact (extra a ha s hs e' (fun g => hnrs (htr r hr a ha s hs hrs h.symm g))
        v hv hv' had).1
    exact (extra a ha r hr e h v hv hv' had).1

private lemma Tight.center (p : Tight M S U q d)
    (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (hrU : r ∉ U) (hsU : s ∉ U) (hu : u ∈ U)
    (hr' : M.Y.Adj r u) (hs' : M.Y.Adj s u)
    (v : M.Vert) (hv : v ∈ S) (hvU : v ∉ U) (hvr : v ≠ r) (hvs : v ≠ s)
    (ha : ∀ w ∈ U, M.Y.Adj v w) : 4 ≤ d v := by
  classical
  let T := (S.erase r).erase s
  let Q := fun z => boost M (boost M q r) s z - if z = u then 1 else 0
  have le (w) : Q w ≤ boost M (boost M q r) s w := Nat.sub_le _ _
  have hf : failsOn M T Q := pairFail (p.toPatch.fail ⟨r, hr⟩) p.six hr hs (p.sub hu)
    hrs hn hr' hs' (by have := p.outside hr hrU; have := p.outside hs hsU; omega)
  have hg := p.release hr hs hrs hrU hsU hu Q le (by simp [Q,boost,hr',hs']) hf
  have hv' : v ∈ T \ U :=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvs,mem_erase.mpr ⟨hvr,hv⟩⟩,hvU⟩
  have hsub : U ⊆ neigh M T v := by
    intro w hw
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hsU (e ▸ hw),
      mem_erase.mpr ⟨fun e => hrU (e ▸ hw),p.sub hw⟩⟩,ha w hw⟩
  by_contra! h
  have hz : dem M (T \ U) Q v ≤ 0 := by
    have hd : dem M T (boost M (boost M q r) s) v = d v := by
      rw [demErase (mem_erase.mpr ⟨hrs.symm,hs⟩),demErase hr,p.eq _ hv]
    have he : neigh M (T \ U) v = neigh M T v \ U := by
      ext z; simp [neigh,and_assoc,and_comm]
    have := card_le_card hsub
    rw [p.three] at this
    have hh := le v
    unfold dem at hd ⊢
    rw [he,card_sdiff_of_subset hsub,p.three]
    omega
  have hc (w) (hw : w ∈ T \ U) : Q w ≤ 10 := by
    have := p.six _ (mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp hw).1))
    have hh := le w
    unfold boost at hh
    split_ifs at hh <;> omega
  have h2 := cascade hg hc {v} (singleton_subset_iff.mpr hv') (by simp)
    (by simpa using hz.trans (show (0 : ℤ) ≤ 1 by decide)) ⟨v,mem_singleton_self _,hz⟩
  have h3 := (p.pairTest hr hs hrs hn hrU hsU Q le sdiff_subset h2).2.2 v hv hvr hvs hvU
  exact (mem_sdiff.mp h3.1).2 (mem_singleton_self _)

private noncomputable def residualD (M : LoadedMinFailure D) (x v : M.Vert) : ℤ :=
  M.demand v - (if M.Y.Adj x v then 1 else 0)

private lemma residualPatch {y : M.Vert} (hxy : M.Y.Adj x y)
    (R : ProperChargedRestriction M)
    (hv : ∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y)
    (hq : ∀ u : R.FVert, R.charge u = M.load u.1 + (if M.Y.Adj y u.1 then 1 else 0)) :
    Patch M R.fVerts (boost M M.load y) (residualD M x) := by
  have he (u : R.FVert) : R.cDemand u = residualD M x u.val := by
    unfold residualD
    rw [demandDrop M R hv hq hxy u,add_sub_cancel_right]
  refine ⟨R.proper,?_,?_,?_,?_,?_⟩
  · intro v _
    have := loadBound M v
    unfold boost
    split <;> omega
  · intro v _
    unfold residualD
    split <;> omega
  · intro v h
    exact (he ⟨v,h⟩) ▸ (show 1 ≤ R.cDemand ⟨v,h⟩ from R.pos_demands _)
  · intro v h
    rw [← demDegree M _ _ ⟨v,h⟩]
    have hh := he ⟨v,h⟩
    unfold ProperChargedRestriction.cDemand at hh
    rw [hq] at hh
    exact hh
  · have hh := show ∀ A, ¬ PaysDemands R.F A R.cDemand from R.nonpaying
    rw [show R.cDemand = (fun v => residualD M x v.val) from funext he] at hh
    exact hh

private lemma residualExists {y : M.Vert} (hx : M.IsIsolatedUnit x) (hxy : M.Y.Adj x y)
    (hl : M.load y < M.load x) :
    ∃ S : Finset M.Vert, (∀ v, v ∈ S ↔ v ≠ x ∧ v ≠ y) ∧ 4 ≤ S.card ∧
    Patch M S (boost M M.load y) (residualD M x) ∧ over M (boost M M.load y) S = 12 := by
  obtain ⟨_,_,_,R,hH,hv,hq⟩ := (master_short_token_and_clique_release M).2.1 x y hx hxy hl
  refine ⟨R.fVerts,hv,lowerSize M hxy R hv,residualPatch hxy R hv hq,?_⟩
  unfold over
  rw [← sum_attach R.fVerts (fun v => ((boost M M.load y) v : ℤ))]
  unfold ProperChargedRestriction.H at hH
  simp_rw [hq] at hH
  exact hH

private structure Triangle (M : LoadedMinFailure D) (x : M.Vert) (U : Finset M.Vert) : Prop where
  three : U.card = 3
  tri : M.Y.IsClique (U : Set M.Vert)
  dbl : ∀ u ∈ U, M.IsDoubleVert u
  adj : ∀ u ∈ U, M.Y.Adj x u

private lemma Triangle.tight (t : Triangle M x U)
    {y : M.Vert} (hx : M.IsIsolatedUnit x) (hxy : M.Y.Adj x y) (hl : M.load y < M.load x)
    (hy : y ∉ U) :
    ∃ S : Finset M.Vert, ∃ q, Tight M S U q (residualD M x) ∧ x ∉ S ∧ y ∉ S ∧
      ∀ v ∈ S, q v = 0 → M.load v = 0 ∧ ¬ M.Y.Adj y v ∧
        ∀ w, M.Y.Adj v w → w = x ∨ w ∈ S := by
  classical
  obtain ⟨B,hb,h4,p,he⟩ := residualExists hx hxy hl
  have sub : U ⊆ B := fun u hu => (hb u).mpr ⟨(t.adj _ hu).ne.symm,fun e => hy (e ▸ hu)⟩
  obtain ⟨T,ht,Q,hT⟩ := tightExists p h4 he sub t.three t.tri
    (fun u hu => by simp [residualD,t.adj _ hu,show M.demand u = 2 from t.dbl u hu])
  have hn : x ∉ T := fun h => ((hb _).mp (ht h)).1 rfl
  refine ⟨T,Q,hT,hn,fun h => ((hb _).mp (ht h)).2 rfl,?_⟩
  intro v hv hq
  have hd := hT.eq _ hv
  unfold dem residualD LoadedMinFailure.demand at hd
  rw [degAll, hq] at hd
  have ss : neigh M (insert x T) v ⊆ neigh M univ v :=
    filter_subset_filter _ (subset_univ _)
  have hc := card_le_card ss
  rw [neighInsert _ _ _ _ hn] at hc
  have eq : neigh M (insert x T) v = neigh M univ v := by
    apply eq_of_subset_of_card_le ss
    rw [neighInsert _ _ _ _ hn]
    split_ifs at * <;> omega
  have all (w) (hw : M.Y.Adj v w) : w = x ∨ w ∈ T := by
    have h : w ∈ neigh M (insert x T) v := eq.symm ▸ mem_filter.mpr ⟨mem_univ _,hw⟩
    exact mem_insert.mp (mem_filter.mp h).1
  refine ⟨?_,fun h => ((all _ h.symm).resolve_left hxy.ne.symm) |>
    fun h => ((hb _).mp (ht h)).2 rfl,all⟩
  split_ifs at hd hc <;> omega

private lemma Triangle.zero (t : Triangle M x U)
    {y : M.Vert} (hx : M.IsIsolatedUnit x) (hxy : M.Y.Adj x y) (hl : M.load y < M.load x)
    (hy : y ∉ U) (hu : u ∈ U) : M.load u = 0 ∧ ¬ M.Y.Adj y u := by
  obtain ⟨T,Q,p,hn,_,hb⟩ := t.tight hx hxy hl hy
  have he := p.exterior hx hn (fun v _ => (sub_add_cancel _ _).symm) hu
  have h := hb _ (p.sub hu) he.1
  exact ⟨h.1,h.2.1⟩

-- Use v as the lower neighbor instead of y. The other two triangle vertices form
-- a unit edge with charge one. Comparing with a forces adjacency to v.
private lemma Triangle.common (t : Triangle M x U) (hx : M.IsIsolatedUnit x)
    (h0 : ∀ v ∈ U, M.load v = 0) (hl : 0 < M.load x)
    (hu : u ∈ U) {a : M.Vert} (ha : a ∉ U) (hax : a ≠ x)
    (had : M.Y.Adj a u) (hla : M.load a = 0) : ∀ v ∈ U, M.Y.Adj a v := by
  classical
  intro v hv
  by_cases e : v = u
  · exact e.symm ▸ had
  obtain ⟨S,hs,_,p,he⟩ := residualExists hx (t.adj v hv) (by rw [h0 _ hv]; exact hl)
  have hsub : U.erase v ⊆ S := by
    intro w hw
    exact (hs w).mpr ⟨(t.adj w (mem_erase.mp hw).2).ne.symm,(mem_erase.mp hw).1⟩
  have hb := p.compare he hsub (by rw [card_erase_of_mem hv,t.three])
    (fun _ hw _ hw' h => t.tri (mem_of_mem_erase hw) (mem_of_mem_erase hw') h)
    (fun w hw => by
      have hh := mem_of_mem_erase hw
      simp [residualD,t.adj _ hh,show M.demand w = 2 from t.dbl w hh])
    (mem_erase.mpr ⟨Ne.symm e,hu⟩) ((hs a).mpr ⟨hax,fun h => ha (h.symm ▸ hv)⟩)
    (fun h => ha (mem_of_mem_erase h)) had
  by_contra h
  simp [boost,h0 _ hu,hla,t.tri hv hu e,show ¬ M.Y.Adj v a from mt Adj.symm h] at hb

private structure Exterior (M : LoadedMinFailure D) (x y : M.Vert)
    (U A : Finset M.Vert) : Prop where
  nine : A.card = 9
  miss : ∀ a ∈ A, a ≠ x ∧ a ≠ y ∧ a ∉ U ∧ ¬ M.Y.Adj x a ∧ ¬ M.Y.Adj y a
  zero : ∀ v ∈ U, M.load v = 0
  common : ∀ a ∈ A, ∀ v ∈ U, M.Y.Adj a v
  exactN : ∀ v ∈ U, ∀ w ∉ U, M.Y.Adj v w ↔ w = x ∨ w ∈ A
  high : ∀ a ∈ A, 4 ≤ M.demand a ∧ M.load a = 0 ∧ ∀ w, M.Y.Adj a w → M.load w = 0
  clique : ∀ K : Finset M.Vert, K ⊆ A → M.Y.IsClique (K : Set M.Vert) → K.card ≤ 5
  trans : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ c → M.Y.Adj a b → M.Y.Adj b c → M.Y.Adj a c

private lemma Triangle.exterior (t : Triangle M x U)
    {y : M.Vert} (hx : M.IsIsolatedUnit x) (hxy : M.Y.Adj x y) (hl : M.load y < M.load x)
    (hy : y ∉ U) : ∃ A, Exterior M x y U A := by
  classical
  obtain ⟨T,Q,p,hn,hyT,hb⟩ := t.tight hx hxy hl hy
  have he (v) (hv : v ∈ U) := p.exterior hx hn (fun w _ => (sub_add_cancel _ _).symm) hv
  have h0 (v) (hv : v ∈ U) := hb _ (p.sub hv) (he v hv).1
  have hz (v) (hv : v ∈ U) := (h0 v hv).1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by rw [t.three]; decide)
  let A := neigh M T u \ U
  have ha (a) (h : a ∈ A) : a ∈ T ∧ a ∉ U ∧ M.Y.Adj a u :=
    ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2,
      (mem_filter.mp (mem_sdiff.mp h).1).2.symm⟩
  obtain ⟨_,h9,hq,hw,htr⟩ := he u hu
  have hp (a) (h : a ∈ A) := hb _ (ha a h).1 (hq a h)
  have hc (a) (h : a ∈ A) := t.common hx hz (by omega) hu (ha a h).2.1
    (fun e => hn (e ▸ (ha a h).1)) (ha a h).2.2 (hp a h).1
  have hna (a) (h : a ∈ A) : ¬ M.Y.Adj x a := by
    intro e
    exact (t.zero hx e (by rw [(hp _ h).1]; omega) (ha a h).2.1 hu).2 (ha a h).2.2
  have hk (K : Finset M.Vert) (h : K ⊆ A) (ht : M.Y.IsClique (K : Set M.Vert)) :
      K.card ≤ 5 := by
    have hh : M.Y.IsClique (↑(K ∪ U) : Set M.Vert) := by
      intro a h1 b h2 hn
      rcases mem_union.mp h1 with h1|h1 <;> rcases mem_union.mp h2 with h2|h2
      · exact ht h1 h2 hn
      · exact hc _ (h h1) _ h2
      · exact (hc _ (h h2) _ h1).symm
      · exact t.tri h1 h2 hn
    have h8 := cliqueBound M _ hh
    rw [card_union_of_disjoint (disjoint_left.mpr fun a h1 => (ha a (h h1)).2.1),t.three] at h8
    omega
  refine ⟨A,h9,fun a h => ⟨fun e => hn (e ▸ (ha a h).1),fun e => hyT (e ▸ (ha a h).1),
    (ha a h).2.1,hna a h,(hp a h).2.1⟩,hz,hc,?_,?_,hk,htr⟩
  · intro v hv w hw
    constructor
    · intro e
      rcases (h0 v hv).2.2 w e with h|h
      · exact .inl h
      have hw0 := hb _ h ((he v hv).2.2.1 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,e⟩,hw⟩))
      have hu' := t.common hx hz (by omega) hv hw (fun e => hn (e ▸ h)) e.symm hw0.1 u hu
      exact .inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,hu'.symm⟩,hw⟩)
    · rintro (rfl|h)
      · exact (t.adj _ hv).symm
      exact (hc _ h _ hv).symm
  · intro a h
    refine ⟨?_,(hp a h).1,?_⟩
    · obtain ⟨r,hr,s,hs,hrs,hnrs⟩ := nonedge (M := M) (A := A.erase a) (fun e => by
        have hh := hk _ (erase_subset a A) e
        rw [card_erase_of_mem h,show A.card = 9 from h9] at hh
        omega)
      obtain ⟨hra,hr⟩ := mem_erase.mp hr
      obtain ⟨hsa,hs⟩ := mem_erase.mp hs
      have hh := p.center (ha r hr).1 (ha s hs).1 hrs hnrs (ha r hr).2.1 (ha s hs).2.1 hu
        (ha r hr).2.2 (ha s hs).2.2 a (ha a h).1 (ha a h).2.1 hra.symm hsa.symm (hc a h)
      simpa [residualD,hna a h] using hh
    · intro w e
      rcases (hp a h).2.2 w e with rfl|h'
      · exact (hna _ h e.symm).elim
      by_cases hu' : w ∈ U
      · exact hz _ hu'
      exact (hb w h' (hw a h w h' hu' e)).1

private noncomputable def liftSet (R : ProperChargedRestriction M) (U : Finset R.FVert) :=
  U.map ⟨Subtype.val,Subtype.val_injective⟩

private lemma liftedTriangle {y : M.Vert} (hx : M.IsIsolatedUnit x) (hxy : M.Y.Adj x y)
    (R : ProperChargedRestriction M)
    (hv : ∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y)
    (hq : ∀ u : R.FVert, R.charge u = M.load u.1 + (if M.Y.Adj y u.1 then 1 else 0))
    (W : Finset R.FVert) (hc : W.card = 3)
    (hu : ∀ u ∈ W, R.IsCUnit u) (ht : R.F.IsClique (W : Set R.FVert)) :
    Triangle M x (liftSet R W) ∧ y ∉ liftSet R W := by
  have hh := allDoubles M hx R (by simp [hv]) (demandDrop M R hv hq hxy) W hc.ge hu ht
  have h (u) (h : u ∈ liftSet R W) : M.IsDoubleVert u ∧ M.Y.Adj x u ∧ u ≠ y := by
    obtain ⟨v,hv',rfl⟩ := mem_map.mp h
    exact ⟨(hh v hv').1,(hh v hv').2,((hv v.val).mp v.property).2⟩
  refine ⟨⟨by simpa [liftSet] using hc,?_, fun u hu => (h u hu).1,
    fun u hu => (h u hu).2.1⟩,fun hy => (h y hy).2.2 rfl⟩
  intro a ha b hb hne
  obtain ⟨v,hv',rfl⟩ := mem_map.mp ha
  obtain ⟨w,hw',rfl⟩ := mem_map.mp hb
  exact ht hv' hw' (fun e => hne (congrArg Subtype.val e))

/-! ### Bounding the load at the isolated unit -/

private lemma noPayOfFail (hf : failsOn M S q) (hc : S.card < M.verts.card)
    (hq : ∀ v ∈ S, q v ≤ 9) (hd : ∀ v ∈ S, dem M S q v ≤ M.demand v)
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
    obtain ⟨Z,hz,_,h12⟩ := witness M (S \ W) q (lt_of_le_of_lt (card_le_card h1) hc)
      (fun v hv => hq v (h1 hv)) (fun v hv =>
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

private lemma overExempt (K : Finset M.Vert) (hk : K ⊆ S) (hp : ∀ v ∈ K, 1 ≤ q v) :
    over M (fun v => q v - if v ∈ K then 1 else 0) S =
      over M q S - (K.card : ℤ) := by
  classical
  have h : (∑ v ∈ S, ((q v - if v ∈ K then 1 else 0 : ℕ) : ℤ)) =
      (∑ v ∈ S, (q v : ℤ)) - (K.card : ℤ) := by
    have he : (K.card : ℤ) = ∑ v ∈ S, if v ∈ K then (1 : ℤ) else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hk,sum_const]
      simp
    rw [he,← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    by_cases h : v ∈ K
    · have := hp v h
      simp [h]; omega
    · simp [h]
  unfold over
  rw [h]
  omega

-- Delete x first. The nonadjacent marks r and s miss x, so each can exempt all
-- three triangle vertices in turn. The first exemption gives a nonpaying restriction
-- and the second releases the triangle. Its complement then violates the floor.
private lemma Triangle.loadBoundAt (t : Triangle M x U) {A : Finset M.Vert} {y : M.Vert}
    (E : Exterior M x y U A) (hex : M.excess = 11) : M.load x ≤ 2 := by
  classical
  by_contra! hl
  obtain ⟨r,hr,s,hs,hrs,hn⟩ := nonedge (M := M) (A := A)
    (fun h => by have := E.clique A Subset.rfl h; rw [E.nine] at this; omega)
  let X := (univ : Finset M.Vert).erase x
  let B := X.erase r
  let P := boost M M.load x
  let Q := fun v => boost M P r v - if v ∈ U then 1 else 0
  have hrx := (E.miss r hr).1
  have hsx := (E.miss s hs).1
  have hxr := (E.miss r hr).2.2.2.1
  have hxs := (E.miss s hs).2.2.2.1
  have hrX : r ∈ X := mem_erase.mpr ⟨hrx,mem_univ _⟩
  have hsB : s ∈ B := mem_erase.mpr ⟨hrs.symm,mem_erase.mpr ⟨hsx,mem_univ _⟩⟩
  have hrU := (E.miss r hr).2.2.1
  have hsU := (E.miss s hs).2.2.1
  have hu : U ⊆ B := fun v hv =>
    mem_erase.mpr ⟨fun e => hrU (e ▸ hv),mem_erase.mpr ⟨(t.adj _ hv).ne.symm,mem_univ _⟩⟩
  have hcX (v) (_ : v ∈ X) : P v ≤ 9 := by
    have := loadBound M v
    unfold P boost
    split <;> omega
  have hfX : failsOn M X P := by
    have h := deleteOne (failAll M) (fun v _ => (loadBound M v).trans (by decide))
      x (mem_univ _) ∅ (empty_subset _) (by simp) (by simp)
    simpa [X,P] using h
  have hfB : failsOn M B Q := by
    apply deleteOne hfX hcX r hrX U (hu.trans (erase_subset _ _)) t.tri
    intro v hv
    exact ⟨E.common _ hr _ hv, by simp [P,boost,t.adj _ hv,(E.high r hr).2.1,hxr]⟩
  have hcB (v) (_ : v ∈ B) : Q v ≤ 7 := by
    have := loadBound M v
    unfold Q P boost
    split_ifs <;> omega
  have hc (v) (hv : v ∈ B) := (hcB v hv).trans (by decide : 7 ≤ 9)
  have hnB : B.card < M.verts.card := by
    unfold B X
    rw [card_erase_of_mem hrX,card_erase_of_mem (mem_univ _),sizeUniv]
    have := sizeY M
    omega
  have hd (v) : dem M B Q v = M.demand v - if v ∈ U then 1 else 0 := by
    have h : dem M B (boost M P r) v = M.demand v := by
      unfold B P X
      rw [demErase hrX,demErase (mem_univ x)]
      unfold dem LoadedMinFailure.demand
      rw [degAll]
    rw [← h]
    by_cases hv : v ∈ U
    · simp [Q,dem,boost,E.common _ hr _ hv,hv]; omega
    · simp [Q,hv,dem]
  have hd1 (v) (_ : v ∈ B) : 1 ≤ dem M B Q v := by
    rw [hd]
    have h := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).1
    split
    · rw [show M.demand v = 2 from t.dbl v (by assumption)]; decide
    · omega
  have hd2 (v) (_ : v ∈ B) : dem M B Q v ≤ M.demand v := by
    rw [hd]; split <;> omega
  have hsmall (Z : Finset M.Vert) (hZ : Z ⊆ B) (h2 : Z.card + 2 ≤ B.card) :
      over M Q Z ≤ 11 := by
    have hrZ : r ∉ Z := fun h => (mem_erase.mp (hZ h)).1 rfl
    have hxZ : x ∉ insert r Z := fun h => (mem_insert.mp h).elim hrx.symm
      (fun h => (mem_erase.mp (mem_of_mem_erase (hZ h))).1 rfl)
    have hmc := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M)
    let W := (univ : Finset M.Vert) \ insert x (insert r Z)
    have hw : 2 ≤ W.card ∧ W.card < M.verts.card := by
      unfold W
      rw [card_sdiff_of_subset (subset_univ _),sizeUniv,card_insert_of_notMem hxZ,
        card_insert_of_notMem hrZ]
      unfold B X at h2
      rw [card_erase_of_mem hrX,card_erase_of_mem (mem_univ _),sizeUniv] at h2
      omega
    have hp := hmc.2.2.2.2.2.2.1 W (card_pos.mp (by omega)) hw.2
    have hh : over M M.load (insert x (insert r Z)) = M.excess - M.potential W :=
      hmc.2.2.2.2.2.2.2 _
    rw [overInsert _ _ _ _ hxZ,overInsert _ _ _ _ hrZ] at hh
    have hm : over M Q Z ≤ over M (boost M P r) Z := overMono (fun _ _ => Nat.sub_le _ _)
    unfold P at hm
    unfold excessCapK at hp
    omega
  have p : Patch M B Q (dem M B Q) :=
    ⟨hnB,hc,hd2,hd1,fun _ _ => rfl,noPayOfFail hfB hnB hc hd2 hd1 hsmall⟩
  have heB : over M Q B ≤ 17 := by
    unfold Q
    rw [overExempt _ hu (by
      intro v hv; simp [boost,E.common _ hr _ hv]),t.three]
    unfold B P X
    rw [overErase hrX,overErase (mem_univ x),overAll,hex]
    omega
  have h0 : Q s = 0 := by simp [Q,P,boost,hsU,hxs,hn,(E.high s hs).2.1]
  have h1 (v) (hv : v ∈ U) : Q v = 1 := by
    simp [Q,P,boost,t.adj _ hv,E.common _ hr _ hv,E.zero _ hv,hv]
  let F := B.erase s
  let Q' := fun v => boost M Q s v - if v ∈ U then 1 else 0
  have hfF : failsOn M F Q' :=
    deleteOne hfB hc s hsB U hu t.tri
      (fun v hv => ⟨E.common _ hs _ hv,by rw [h0,h1 v hv]; decide⟩)
  have huF : U ⊆ F := fun v hv => mem_erase.mpr ⟨fun e => hsU (e ▸ hv),hu hv⟩
  have hcF (v) (hv : v ∈ F) : Q' v ≤ 9 := by
    have := hcB _ (mem_of_mem_erase hv)
    unfold Q' boost
    split_ifs <;> omega
  have hdF (v) (hv : v ∈ U) : dem M F Q' v ≤ 0 := by
    have h := demErase (M := M) (q := Q) hsB v
    rw [hd,ite_eq_left hv,show M.demand v = 2 from t.dbl v hv] at h
    simp [dem,boost,E.common _ hs _ hv,h1 _ hv] at h
    simp [F,dem,Q',boost,E.common _ hs _ hv,h1 _ hv,hv]
    omega
  obtain ⟨u,hu'⟩ := card_pos.mp (show 0 < U.card by rw [t.three]; decide)
  have hfT := cascade hfF (fun v hv => (hcF v hv).trans (by decide)) U huF t.tri
    (fun v hv => (hdF v hv).trans (by decide)) ⟨u,hu',hdF _ hu'⟩
  have ht : F \ U ⊆ B := sdiff_subset.trans (erase_subset _ _)
  have hdT (v) (hv : v ∈ F \ U) : dem M (F \ U) Q' v ≤ M.demand v := by
    refine (demMono M Q' sdiff_subset v).trans (le_trans ?_ (hd2 v (ht hv)))
    rw [← demErase hsB]
    unfold dem F Q'
    omega
  obtain ⟨Z,hz,_,h12⟩ := witness M _ Q'
    (lt_of_le_of_lt (card_le_card ht) hnB) (fun v hv => hcF v (mem_sdiff.mp hv).1) hdT hfT
  have hsZ : s ∉ Z := fun h => (mem_erase.mp (mem_sdiff.mp (hz h)).1).1 rfl
  have hU : U ⊆ B \ insert s Z := fun v hv => mem_sdiff.mpr ⟨hu hv,fun h =>
    (mem_insert.mp h).elim (fun e => hsU (e ▸ hv)) (fun h => (mem_sdiff.mp (hz h)).2 hv)⟩
  have hh := (p.floor _ (show B \ insert s Z ⊆ B from sdiff_subset)).2
    (t.three ▸ card_le_card hU)
  rw [p.potEq _ sdiff_subset,Finset.sdiff_sdiff_eq_self (insert_subset hsB (hz.trans ht)),
    overInsert _ _ _ _ hsZ] at hh
  have hm : over M Q' Z ≤ over M (boost M Q s) Z := overMono (fun _ _ => Nat.sub_le _ _)
  omega

end

section
variable {A : Type*} [Fintype A] {G J : SimpleGraph A}

private lemma edgeCard (G : SimpleGraph A) [Fintype G.edgeSet] :
    numEdges G = G.edgeFinset.card := by
  rw [numEdges,Nat.card_eq_fintype_card,edgeFinset_card]

/-! ### Excluding two saturated planar layers

In a triangulation the rotation at a vertex visits every neighbor, and consecutive
neighbors are adjacent. We use these facts in both layers under equality in Euler's
bound. -/

private structure Wheel (G : SimpleGraph A) where
  rot : Equiv.Perm G.Dart
  src : ∀ d : G.Dart, (rot d).fst = d.fst
  next : ∀ d : G.Dart, G.Adj d.snd (rot d).snd
  cyc : ∀ d e : G.Dart, d.fst = e.fst → rot.SameCycle d e
  min : ∀ v : A, 3 ≤ deg G v

private lemma wheelOfTri (T : SphereTriangulation A) : Nonempty (Wheel T.graph) := by
  refine ⟨T.map.rot,T.map.rot_fst,?_,T.map.rot_single_cycle,
    ((exists_sphereTriangulation_completion.1 T).2.2.1)⟩
  intro d
  let φ := (dartSymmEquiv T.graph).trans T.map.rot
  have e (a : T.graph.Dart) : (φ a).fst = a.snd := T.map.rot_fst a.symm
  have h : φ (φ (φ d.symm)) = d.symm := T.facePerm_cubed d.symm
  have h1 : (φ (φ d.symm)).snd = d.snd := (e _).symm.trans (congrArg (fun d : T.graph.Dart => d.fst) h)
  have h2 : (φ (φ d.symm)).fst = (T.map.rot d).snd := by
    rw [e]
    rfl
  have h3 := (φ (φ d.symm)).adj.symm
  rw [h1,h2] at h3
  exact h3

private lemma wheelMax (G : SimpleGraph A) (hp : IsPlanar G)
    (hn : 4 ≤ Fintype.card A) (he : numEdges G + 6 = 3 * Fintype.card A) :
    Nonempty (Wheel G) := by
  classical
  obtain ⟨T,ht⟩ := exists_sphereTriangulation_completion.2 G hn hp
  have hh := (exists_sphereTriangulation_completion.1 T).1
  have h : G = T.graph := edgeFinset_inj.mp (eq_of_subset_of_card_le (edgeFinset_mono ht)
    (by rw [← edgeCard,← edgeCard]; omega))
  rw [h]
  exact wheelOfTri T

private lemma wheelLayers (h : IsBiplanar G) (hn : 4 ≤ Fintype.card A)
    (he : 6 * (Fintype.card A : ℤ) - 12 - (numEdges G : ℤ) < 1)
    {u x : A} (hx : G.Adj u x) :
    ∃ H J : SimpleGraph A, Nonempty (Wheel H) ∧ Nonempty (Wheel J) ∧ IsPlanar J ∧
      Disjoint H J ∧ H ⊔ J = G ∧ H.Adj u x := by
  classical
  obtain ⟨H,J,hH,hJ,hd,hs⟩ := h
  have ha := biplanar_edge_bound.1 H (by omega) hH
  have hb := biplanar_edge_bound.1 J (by omega) hJ
  have hh : numEdges G = numEdges H + numEdges J := by
    rw [← hs,edgeCard,edgeCard,edgeCard,edgeFinset_sup,
      card_union_of_disjoint (disjoint_edgeFinset.mpr hd)]
  have h1 := wheelMax H hH hn (by omega)
  have h2 := wheelMax J hJ hn (by omega)
  rw [← hs] at hx
  rcases hx with hx|hx
  · exact ⟨H,J,h1,h2,hJ,hd,hs,hx⟩
  · exact ⟨J,H,h2,h1,hH,hd.symm,(sup_comm ..).trans hs,hx⟩

private lemma Wheel.walk (W : Wheel G) (d : G.Dart) (P : G.Dart → Prop) (hd : P d)
    (hs : ∀ e : G.Dart, e.fst = d.fst → P e → P (W.rot e))
    (e : G.Dart) (he : e.fst = d.fst) : P e := by
  obtain ⟨n,hn⟩ := (W.cyc d e he.symm).exists_nat_pow_eq
  have h (m : ℕ) : ((W.rot ^ m) d).fst = d.fst ∧ P ((W.rot ^ m) d) := by
    induction m with
    | zero => exact ⟨rfl,hd⟩
    | succ m ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact ⟨(W.src _).trans ih.1,hs _ ih.1 ih.2⟩
  exact hn ▸ (h n).2

private lemma Wheel.prevSrc (W : Wheel G) (d : G.Dart) : (W.rot.symm d).fst = d.fst := by
  simpa using (W.src (W.rot.symm d)).symm

private lemma Wheel.distinct (W : Wheel G) (d : G.Dart) :
    (W.rot d).snd ≠ (W.rot.symm d).snd := by
  classical
  intro h
  have e : W.rot d = W.rot.symm d :=
    Dart.ext _ _ (Prod.ext ((W.src d).trans (W.prevSrc d).symm) h)
  have h2 : W.rot (W.rot d) = d := by rw [e,W.rot.apply_symm_apply]
  have hs : G.neighborFinset d.fst ⊆ {d.snd,(W.rot d).snd} := by
    intro v hv
    let w : G.Dart := ⟨(d.fst,v),(G.mem_neighborFinset _ _).mp hv⟩
    have hm := W.walk d (fun z => z = d ∨ z = W.rot d) (.inl rfl)
      (by rintro z _ (rfl|rfl) <;> simp [h2]) w rfl
    exact mem_insert.mpr (hm.imp (congrArg (fun a : G.Dart => a.snd))
      (fun h => mem_singleton.mpr (congrArg (fun a : G.Dart => a.snd) h)))
  have hl := card_le_card hs
  have hh := W.min d.fst
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at hh
  have := card_insert_le d.snd ({(W.rot d).snd} : Finset A)
  rw [card_singleton] at this
  omega

private lemma noK33 (hp : IsPlanar G) (U B : Finset A) (hu : U.card = 3) (hb : 3 ≤ B.card)
    (h : ∀ u ∈ U, ∀ b ∈ B, G.Adj u b) : False := by
  classical
  let K := completeBipartiteGraph ↥U ↥B
  let f : ↥U ⊕ ↥B → A := Sum.elim Subtype.val Subtype.val
  have hi : Function.Injective f := by
    rintro (u|b) (v|c) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact ((h _ u.property _ c.property).ne he).elim
    · exact ((h _ v.property _ b.property).ne he.symm).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have hm : IsBranchSetMinor K G := by
    refine ⟨fun v => {f v},fun _ => Set.singleton_nonempty _,?_,?_,?_⟩
    · intro u v e
      exact Set.disjoint_singleton.mpr (hi.ne e)
    · intro u
      rw [connected_iff]
      exact ⟨fun a b => by rw [Subsingleton.elim a b],
        ⟨⟨f u,rfl⟩⟩⟩
    · intro u v e
      refine ⟨f u,rfl,f v,rfl,?_⟩
      cases u <;> cases v
      · simp [K] at e
      · exact h _ (Subtype.property _) _ (Subtype.property _)
      · exact (h _ (Subtype.property _) _ (Subtype.property _)).symm
      · simp [K] at e
  have hk := isPlanar_induce_and_deleteEdges.2.2.2.1 K G hm hp
  have hc : K.Colorable 2 := by simpa using (CompleteBipartiteGraph.bicoloring ↥U ↥B).colorable
  have hn : Fintype.card (↥U ⊕ ↥B) = 3 + B.card := by simp [hu]
  have hh := biplanar_edge_bound.2.1 K (by omega) hk hc
  let g : ↥U × ↥B → K.edgeSet := fun p => ⟨s(Sum.inl p.1,Sum.inr p.2),by simp [K]⟩
  have hg : Function.Injective g := by
    intro a b e
    have he : s(Sum.inl a.1,Sum.inr a.2) = s(Sum.inl b.1,Sum.inr b.2) := congrArg Subtype.val e
    simpa [Sym2.eq_iff,Prod.ext_iff] using he
  have he : Nat.card (↥U × ↥B) ≤ numEdges K := Nat.card_le_card_of_injective _ hg
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,hu] at he
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x y u : M.Vert} {U A : Finset M.Vert} {G H : SimpleGraph M.Vert}

private lemma Exterior.join (E : Exterior M x y U A) {a b c : M.Vert}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (h : a = b ∨ M.Y.Adj a b)
    (h' : b = c ∨ M.Y.Adj b c) : a = c ∨ M.Y.Adj a c := by
  rcases h with rfl|h
  · exact h'
  rcases h' with rfl|h'
  · exact .inr h
  exact or_iff_not_imp_left.mpr fun e => E.trans a ha b hb c hc e h h'

private lemma Exterior.atX (E : Exterior M x y U A) (t : Triangle M x U)
    (W : Wheel G) (hg : G ≤ M.Y) (hu : u ∈ U) (hux : G.Adj u x) :
    let d : G.Dart := ⟨(u,x),hux⟩
    U.erase u = {(W.rot d).snd, (W.rot.symm d).snd} := by
  classical
  intro d
  have hm (v) (huv : G.Adj u v) (hxv : G.Adj x v) : v ∈ U.erase u := by
    refine mem_erase.mpr ⟨huv.ne.symm,?_⟩
    by_contra h
    have hv := ((E.exactN _ hu _ h).mp (hg huv)).resolve_left hxv.ne.symm
    exact (E.miss _ hv).2.2.2.1 (hg hxv)
  have hw (e : G.Dart) (he : e.fst = d.fst) : G.Adj u e.snd := by
    change G.Adj d.fst _
    rw [← he]
    exact e.adj
  have hp := hm _ (hw _ (W.src d)) (W.next d)
  have hq := hm _ (hw _ (W.prevSrc d)) (by
    have h := (W.next (W.rot.symm d)).symm
    rw [W.rot.apply_symm_apply] at h
    exact h)
  symm
  apply eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq))
  rw [card_erase_of_mem hu,t.three,card_insert_of_notMem (by simp [W.distinct d]),
    card_singleton]

private lemma Exterior.spokes (E : Exterior M x y U A) (t : Triangle M x U)
    (W : Wheel G) (hg : G ≤ M.Y) (hu : u ∈ U) (hux : G.Adj u x) :
    ∀ v ∈ U, u ≠ v → G.Adj u v ∧ G.Adj x v := by
  classical
  intro v hv hne
  let d : G.Dart := ⟨(u,x),hux⟩
  have hv' := mem_erase.mpr ⟨hne.symm,hv⟩
  rw [E.atX t W hg hu hux] at hv'
  rcases mem_insert.mp hv' with h|h
  · rw [h]
    have h1 := (W.rot d).adj
    rw [W.src d] at h1
    exact ⟨h1,W.next d⟩
  · rw [mem_singleton.mp h]
    have h1 := (W.rot.symm d).adj
    rw [W.prevSrc d] at h1
    have h2 := (W.next (W.rot.symm d)).symm
    rw [W.rot.apply_symm_apply] at h2
    exact ⟨h1,h2⟩

private lemma Exterior.secondClique (E : Exterior M x y U A)
    (W : Wheel H) (hh : H ≤ M.Y) (hN : ∀ v, H.Adj u v → v ∈ A) :
    M.Y.IsClique (↑(A.filter (H.Adj u)) : Set M.Vert) := by
  intro a ha b hb hn
  obtain ⟨ha,hua⟩ := mem_filter.mp ha
  obtain ⟨hb,hub⟩ := mem_filter.mp hb
  let d : H.Dart := ⟨(u,a),hua⟩
  have h := W.walk d (fun e => a = e.snd ∨ M.Y.Adj a e.snd) (.inl rfl)
    (by
      intro e he h
      have h1 := e.adj
      have h2 := (W.rot e).adj
      rw [he] at h1
      rw [W.src,he] at h2
      exact E.join ha (hN _ h1) (hN _ h2) h (.inr (hh (W.next e))))
    ⟨(u,b),hub⟩ rfl
  exact h.resolve_left hn

-- The two darts flanking ux at u point to the other two vertices of U.
-- The rest of the rotation runs through A. Its vertices form one clique and
-- each end touches one of the flanking vertices.
private lemma Exterior.firstFan (E : Exterior M x y U A) (t : Triangle M x U)
    (W : Wheel G) (hg : G ≤ M.Y) (hu : u ∈ U) (hux : G.Adj u x)
    (hn : (A.filter (G.Adj u)).Nonempty) :
    M.Y.IsClique (↑(A.filter (G.Adj u)) : Set M.Vert) ∧
    ∀ v ∈ U, u ≠ v → ∃ a ∈ A, G.Adj u a ∧ G.Adj v a := by
  classical
  let d : G.Dart := ⟨(u,x),hux⟩
  let p := W.rot d
  let q := W.rot.symm d
  have hp : p.fst = d.fst := W.src d
  have hq : q.fst = d.fst := W.prevSrc d
  have hqd : W.rot q = d := W.rot.apply_symm_apply d
  have hU : U.erase u = {p.snd,q.snd} := E.atX t W hg hu hux
  have he (e : G.Dart) (hf : e.fst = d.fst) : G.Adj u e.snd := by
    change G.Adj d.fst _
    rw [← hf]
    exact e.adj
  have hd : d.snd ∉ A := fun h => (E.miss _ h).1 rfl
  have hp' : p.snd ∉ A := fun h => (E.miss _ h).2.2.1
    (mem_of_mem_erase (show p.snd ∈ U.erase u by rw [hU]; simp))
  have hq' : q.snd ∉ A := fun h => (E.miss _ h).2.2.1
    (mem_of_mem_erase (show q.snd ∈ U.erase u by rw [hU]; simp))
  have cases' (e : G.Dart) (hf : e.fst = d.fst) (hn : e.snd ∉ A) :
      e = d ∨ e = p ∨ e = q := by
    by_cases hc : e.snd ∈ U
    · have h := mem_erase.mpr ⟨(he e hf).ne.symm,hc⟩
      rw [hU] at h
      rcases mem_insert.mp h with h|h
      · exact .inr (.inl (Dart.ext _ _ (Prod.ext (hf.trans hp.symm) h)))
      · exact .inr (.inr (Dart.ext _ _ (Prod.ext (hf.trans hq.symm) (mem_singleton.mp h))))
    exact .inl (Dart.ext _ _ (Prod.ext hf (((E.exactN _ hu _ hc).mp (hg (he e hf))).resolve_right hn)))
  let a := (W.rot p).snd
  have ha : a ∈ A := by
    by_contra h
    obtain ⟨b,hb⟩ := hn
    obtain ⟨hb,hub⟩ := mem_filter.mp hb
    have h1 := W.walk d (fun e => e.snd ∉ A) hd (by
      intro e hf hh
      rcases cases' e hf hh with rfl|rfl|rfl
      · exact hp'
      · exact h
      · rw [hqd]; exact hd) ⟨(u,b),hub⟩ rfl
    exact h1 hb
  have hb : (W.rot.symm q).snd ∈ A := by
    by_contra h
    have h1 : (W.rot.symm q).fst = d.fst := (W.prevSrc _).trans hq
    have h2 := W.rot.apply_symm_apply q
    rcases cases' _ h1 h with h3|h3|h3 <;> rw [h3] at h2
    · exact W.distinct d (congrArg (fun e : G.Dart => e.snd) h2)
    · exact hq' (h2 ▸ ha)
    · exact (W.next q).ne (congrArg (fun e : G.Dart => e.snd) h2.symm)
  have related (v) (hv : v ∈ A) (huv : G.Adj u v) : a = v ∨ M.Y.Adj a v := by
    have hh := W.walk d (fun e => e.snd ∈ A → a = e.snd ∨ M.Y.Adj a e.snd)
      (fun h => (hd h).elim) (by
        intro e hf hi h
        by_cases h' : e.snd ∈ A
        · exact E.join ha h' h (hi h') (.inr (hg (W.next e)))
        rcases cases' e hf h' with rfl|rfl|rfl
        · exact (hp' h).elim
        · exact .inl rfl
        · rw [hqd] at h; exact (hd h).elim) ⟨(u,v),huv⟩ rfl
    exact hh hv
  constructor
  · intro b hb c hc hne
    obtain ⟨hb,hub⟩ := mem_filter.mp hb
    obtain ⟨hc,huc⟩ := mem_filter.mp hc
    exact (E.join hb ha hc ((related b hb hub).imp Eq.symm Adj.symm)
      (related c hc huc)).resolve_left hne
  · intro v hv hne
    have h := mem_erase.mpr ⟨hne.symm,hv⟩
    rw [hU] at h
    rcases mem_insert.mp h with h|h
    · rw [h]
      exact ⟨a,ha,he _ ((W.src p).trans hp),W.next p⟩
    · rw [mem_singleton.mp h]
      have hh := (W.next (W.rot.symm q)).symm
      rw [W.rot.apply_symm_apply] at hh
      exact ⟨_,hb,he _ ((W.prevSrc q).trans hq),hh⟩

-- The first-layer fans intersect pairwise and the second-layer neighborhoods
-- are cliques. Since A has no induced three-vertex path, the second layer must
-- use the same clique at every triangle vertex, contradicting the bipartite bound.
private lemma Exterior.slack (E : Exterior M x y U A) (t : Triangle M x U) :
    1 ≤ 6 * (M.verts.card : ℤ) - 12 - (numEdges M.Y : ℤ) := by
  classical
  by_contra! h
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by rw [t.three]; decide)
  have hn : Fintype.card M.Vert = M.verts.card := Fintype.card_coe _
  rw [← hn] at h
  obtain ⟨G,H,⟨W⟩,⟨J⟩,hp,hd,hs,hux⟩ :=
    wheelLayers (bipY M) (by rw [hn]; have := sizeY M; omega) h (t.adj u hu).symm
  have hg : G ≤ M.Y := hs ▸ le_sup_left
  have hh : H ≤ M.Y := hs ▸ le_sup_right
  have gx (v) (hv : v ∈ U) : G.Adj v x := by
    by_cases e : u = v
    · exact e ▸ hux
    exact (E.spokes t W hg hu hux v hv e).2.symm
  have hN (v) (hv : v ∈ U) (w) (hw : H.Adj v w) : w ∈ A := by
    have hng : ¬ G.Adj v w := fun hg => SimpleGraph.disjoint_left.mp hd v w hg hw
    have hwu : w ∉ U := fun h => hng (E.spokes t W hg hv (gx _ hv) w h hw.ne).1
    exact ((E.exactN v hv w hwu).mp (hh hw)).resolve_left (fun e => hng (e.symm ▸ gx v hv))
  let B := fun v => A.filter (G.Adj v)
  let C := fun v => A.filter (H.Adj v)
  have cover (v) (hv : v ∈ U) (a) (ha : a ∈ A) : G.Adj v a ∨ H.Adj v a := by
    have h := (E.common _ ha _ hv).symm
    rwa [← hs] at h
  have cnt (v) (hv : v ∈ U) : (B v).card + (C v).card = 9 := by
    have hu' : B v ∪ C v = A := by
      ext a
      simp only [B,C,mem_union,mem_filter]
      exact ⟨fun h => h.elim And.left And.left,fun h =>
        (cover _ hv _ h).imp (And.intro h) (And.intro h)⟩
    have hd' : Disjoint (B v) (C v) := Finset.disjoint_left.mpr fun a h1 h2 =>
      SimpleGraph.disjoint_left.mp hd v a (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [← card_union_of_disjoint hd',hu',E.nine]
  have hc (v) (hv : v ∈ U) : M.Y.IsClique (↑(C v) : Set M.Vert) :=
    E.secondClique J hh (hN v hv)
  have fan (v) (hv : v ∈ U) :=
    E.firstFan t W hg hv (gx v hv) (card_pos.mp (by
      have h5 := E.clique _ (filter_subset _ _) (hc v hv)
      have := cnt v hv
      change (C v).card ≤ 5 at h5
      change 0 < (B v).card
      omega))
  have hb (v) (hv : v ∈ U) : M.Y.IsClique (↑(B v) : Set M.Vert) := (fan v hv).1
  have split (v) (hv : v ∈ U) (a) (ha : a ∈ B v) (b) (hb' : b ∈ C v) :
      ¬ M.Y.Adj a b := by
    intro e
    have chain (c) (hc' : c ∈ A) : a = c ∨ M.Y.Adj a c := by
      rcases cover _ hv _ hc' with h|h
      · exact or_iff_not_imp_left.mpr fun hn => hb v hv ha (mem_filter.mpr ⟨hc',h⟩) hn
      · exact E.join (mem_filter.mp ha).1 (mem_filter.mp hb').1 hc' (.inr e)
          (or_iff_not_imp_left.mpr fun hn => hc v hv hb' (mem_filter.mpr ⟨hc',h⟩) hn)
    have hk : M.Y.IsClique (A : Set M.Vert) := fun c h1 d h2 hn =>
      (E.join h1 (mem_filter.mp ha).1 h2 ((chain c h1).imp Eq.symm Adj.symm)
        (chain d h2)).resolve_left hn
    have := E.clique A Subset.rfl hk
    rw [E.nine] at this
    omega
  have h5 := E.clique _ (filter_subset _ _) (hb u hu)
  change (B u).card ≤ 5 at h5
  apply noK33 hp U (C u) t.three (by have := cnt u hu; omega)
  intro v hv b hb'
  obtain ⟨hba,hbu⟩ := mem_filter.mp hb'
  by_cases hne : u = v
  · exact hne ▸ hbu
  obtain ⟨a,ha,hua,hva⟩ := (fan u hu).2 v hv hne
  rcases cover v hv b hba with h|h
  · have hne : a ≠ b := fun e => SimpleGraph.disjoint_left.mp hd u b (e ▸ hua) hbu
    exact (split u hu a (mem_filter.mpr ⟨ha,hua⟩) b hb'
      (hb v hv (mem_filter.mpr ⟨ha,hva⟩) (mem_filter.mpr ⟨hba,h⟩) hne)).elim
  exact h

private lemma Exterior.counts (E : Exterior M x y U A) (t : Triangle M x U)
    (hex : M.excess = 11) :
    20 ≤ M.units.card ∧ 18 ≤ (∑ z ∈ M.centers, (M.demand z - 2)) := by
  classical
  have hA : A ⊆ M.centers := by
    intro a ha
    have := (E.high a ha).1
    exact mem_filter.mpr ⟨mem_univ _,show 3 ≤ M.demand a by omega⟩
  have hc : 18 ≤ (∑ z ∈ M.centers, (M.demand z - 2)) := by
    calc
      (18 : ℤ) = ∑ _a ∈ A, (2 : ℤ) := by rw [sum_const,E.nine]; decide
      _ ≤ ∑ a ∈ A, (M.demand a - 2) := sum_le_sum fun a ha => by
        have := (E.high a ha).1
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hA (fun v hv _ => by
        have h : 3 ≤ M.demand v := (mem_filter.mp hv).2
        omega)
  refine ⟨?_,hc⟩
  have hsum : (∑ v : M.Vert, (M.demand v - 2)) =
      (∑ v ∈ M.centers, (M.demand v - 2)) - (M.units.card : ℤ) := by
    unfold LoadedMinFailure.centers LoadedMinFailure.units
    rw [sum_filter,card_filter,Nat.cast_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    have h := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).1
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.IsCenterVert
    split_ifs <;> omega
  have hd : dem M univ M.load = M.demand := by
    funext v; unfold dem LoadedMinFailure.demand; rw [degAll]
  have he := potFull M M.load univ
  rw [hd,overAll,hex] at he
  have he' : inducedEdges M.Y univ = numEdges M.Y := by
    have h := overAll M
    unfold over LoadedMinFailure.excess at h
    rw [sizeUniv] at h
    omega
  unfold pot at he
  rw [sizeUniv,he'] at he
  rw [sum_sub_distrib,sum_const,sizeUniv,nsmul_eq_mul] at hsum
  have := E.slack t
  omega

end

/-- **Lemma: Lower-Neighbor Release at an
    Isolated Unit.** -/
theorem lower_neighbor_release {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x y : M.Vert)
    (hx : M.IsIsolatedUnit x) (hxy : M.Y.Adj x y) (hLoad : M.load y < M.load x) :
    M.excess = 11 ∧ M.load y = 0 ∧
    (∀ w : M.Vert, M.Y.Adj x w → 0 < M.load w → ¬ M.Y.Adj y w) ∧
    ∃ R : ProperChargedRestriction M,
      R.H = 12 ∧
      (∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y) ∧
      (∀ u : R.FVert, R.charge u = M.load u.1 + (by classical exact if M.Y.Adj y u.1 then 1 else 0)) ∧
      (∀ u v : R.FVert, R.IsCUnit u → R.IsCUnit v → R.F.Adj u v →
        R.charge u ≤ 1 ∧ R.charge v ≤ 1) ∧
      (∀ U : Finset R.FVert, U.card = 3 → (∀ u ∈ U, R.IsCUnit u) → R.F.IsClique (U : Set R.FVert) →
        (∀ u ∈ U, M.IsDoubleVert u.1 ∧ M.Y.Adj x u.1 ∧ R.charge u = 0) ∧
        3 ≤ Nat.card { z : R.FVert // z ∉ U ∧ R.charge z = 0 ∧ ∀ u ∈ U, R.F.Adj z u }) := by
  classical
  obtain ⟨hex,hy,sep,R,hH,hv,hq⟩ :=
    (master_short_token_and_clique_release M).2.1 x y hx hxy hLoad
  refine ⟨hex,hy,sep,R,hH,hv,hq,edgeBound M hx R (lowerSize M hxy R hv) hH
    (by simp [hv]) (demandDrop M R hv hq hxy),?_⟩
  intro U hc hu ht
  obtain ⟨t,hny⟩ := liftedTriangle hx hxy R hv hq U hc hu ht
  obtain ⟨A,hA⟩ := t.exterior hx hxy hLoad hny
  have lift (u) (h : u ∈ U) : u.val ∈ liftSet R U := mem_map.mpr ⟨u,h,rfl⟩
  constructor
  · intro u h
    obtain ⟨h0,hn⟩ := t.zero hx hxy hLoad hny (lift u h)
    exact ⟨t.dbl _ (lift u h),t.adj _ (lift u h),by simp [hq,hn,h0]⟩
  · let B := { z : R.FVert // z ∉ U ∧ R.charge z = 0 ∧ ∀ u ∈ U, R.F.Adj z u }
    let f : ↥A → B := fun a => by
      obtain ⟨hnx,hny',hn,_,hna⟩ := hA.miss a.val a.property
      let z : R.FVert := ⟨a.val,(hv a.val).mpr ⟨hnx,hny'⟩⟩
      refine ⟨z,fun h => hn (lift z h),?_,fun u h => hA.common _ a.property _ (lift u h)⟩
      simp [hq,z,hna,(hA.high a.val a.property).2.1]
    have hi : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun b : B => b.val.val) h)
    have hle := Nat.card_le_card_of_injective f hi
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,hA.nine] at hle
    exact le_trans (by decide : 3 ≤ 9) hle

/-- **Lemma: Identical Nine-Center
    Exterior and Load Bound for a Lower-Neighbor Residual Unit Triangle.** -/
theorem lower_neighbor_triangle_nine_centers {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x y : M.Vert)
    (hx : M.IsIsolatedUnit x) (hxy : M.Y.Adj x y) (hLoad : M.load y < M.load x)
    (R : ProperChargedRestriction M)
    (hVerts : ∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y)
    (hCharge : ∀ u : R.FVert, R.charge u = M.load u.1 + (by classical exact if M.Y.Adj y u.1 then 1 else 0))
    (U : Finset R.FVert) (hCard : U.card = 3)
    (hCUnits : ∀ u ∈ U, R.IsCUnit u) (hTri : R.F.IsClique (U : Set R.FVert)) :
    M.load x ≤ 2 ∧
    20 ≤ M.units.card ∧
    18 ≤ (∑ z ∈ M.centers, (M.demand z - 2)) ∧
    1 ≤ 6 * (M.verts.card : ℤ) - 12 - (numEdges M.Y : ℤ) ∧
    ∃ A : Finset M.Vert,
      A.card = 9 ∧
      x ∉ A ∧ y ∉ A ∧ (∀ a ∈ A, ¬ M.Y.Adj x a) ∧
      (∀ u ∈ U, M.IsDoubleVert u.1 ∧ M.load u.1 = 0 ∧
        ∀ w : M.Vert, w ∉ U.map ⟨Subtype.val, Subtype.val_injective⟩ →
          (M.Y.Adj u.1 w ↔ w = x ∨ w ∈ A)) ∧
      (∀ a ∈ A, 4 ≤ M.demand a ∧ M.load a = 0 ∧ ∀ w : M.Vert, M.Y.Adj a w → M.load w = 0) ∧
      (∀ K : Finset M.Vert, (∀ v ∈ K, v ∈ A) → M.Y.IsClique (K : Set M.Vert) → K.card ≤ 5) := by
  classical
  obtain ⟨t,hy⟩ := liftedTriangle hx hxy R hVerts hCharge U hCard hCUnits hTri
  obtain ⟨A,hA⟩ := t.exterior hx hxy hLoad hy
  have he := ((master_short_token_and_clique_release M).2.1 x y hx hxy hLoad).1
  obtain ⟨hu,hc⟩ := hA.counts t he
  refine ⟨t.loadBoundAt hA he,hu,hc,hA.slack t,A,hA.nine,fun h => (hA.miss x h).1 rfl,
    fun h => (hA.miss y h).2.1 rfl,fun a h => (hA.miss a h).2.2.2.1,?_,hA.high,
    fun K h => hA.clique K (fun v hv => h v hv)⟩
  intro v hv
  have h : v.val ∈ liftSet R U := mem_map.mpr ⟨v,hv,rfl⟩
  exact ⟨t.dbl _ h,hA.zero _ h,hA.exactN _ h⟩

end EarthMoon
