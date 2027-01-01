import EarthMoon.Allocation.Base
import EarthMoon.Local.CrowdedLowAndFourPath
import EarthMoon.Local.DoubleLinks

/-!
# Four- and Five-Center Owners and Low-Center Gap Separation

Main declarations:
- `EarthMoon.mated_four_five_with_triangle_coverage`
- `EarthMoon.mated_four_five_triangle_free_coverage`
- `EarthMoon.low_center_exclusive_raises_and_gap_separation`
- `EarthMoon.remaining_four_five_center_orders_coverage`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

open Finset

-- The private rotation facts in Allocation.Base are needed here at individual darts.
namespace TwoLayerCompletion

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (C : TwoLayerCompletion M)

-- Rotation facts from Regions.Base, used here to distinguish the two sides of a spoke.
private lemma srcFace (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ d).fst = d.snd :=
  (C.tri ℓ).map.rot_fst d.symm

private lemma cubeFace (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d)) = d :=
  (C.tri ℓ).facePerm_cubed d

private lemma endFace (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ (C.facePerm ℓ d)).snd = d.fst := by
  rw [← srcFace, cubeFace]

-- A two-cycle at a vertex would exhaust its rotation and force degree at most two.
private lemma noSwap {W : Type*} [Fintype W] (T : SphereTriangulation W)
    (a b : T.graph.Dart) (ha : T.map.rot a = b) (hb : T.map.rot b = a) : False := by
  classical
  have orbit (n : ℕ) : (T.map.rot ^ n) a = a ∨ (T.map.rot ^ n) a = b := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · rw [h, ha]; exact Or.inr rfl
      · rw [h, hb]; exact Or.inl rfl
  have sub : T.graph.neighborFinset a.fst ⊆ ({a.snd, b.snd} : Finset W) := by
    intro w hw
    let d : T.graph.Dart := ⟨(a.fst, w), (T.graph.mem_neighborFinset _ _).mp hw⟩
    obtain ⟨n, hn⟩ := (T.map.rot_single_cycle a d rfl).exists_nat_pow_eq
    have h := orbit n
    rw [hn] at h
    exact mem_insert.mpr (h.imp (congrArg (fun e : T.graph.Dart => e.snd))
      (fun e => mem_singleton.mpr (congrArg (fun e : T.graph.Dart => e.snd) e)))
  have h := card_le_card sub
  rw [card_neighborFinset_eq_degree] at h
  have hmin := (exists_sphereTriangulation_completion.1 T).2.2.1 a.fst
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hmin
  have := card_insert_le a.snd ({b.snd} : Finset W)
  rw [card_singleton] at this
  omega

private lemma neOpp (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ d).snd ≠ (C.facePerm ℓ d.symm).snd := by
  intro heq
  have hd : C.facePerm ℓ (C.facePerm ℓ d.symm) = (C.facePerm ℓ d).symm := by
    apply Dart.ext
    apply Prod.ext
    · exact (C.srcFace ℓ _).trans heq.symm
    · exact (C.endFace ℓ _).trans (C.srcFace ℓ d).symm
  apply noSwap (C.tri ℓ) d.symm (C.facePerm ℓ d) rfl
  have h := C.cubeFace ℓ d.symm
  rw [hd] at h
  change (C.tri ℓ).map.rot (C.facePerm ℓ d).symm.symm = _ at h
  rwa [Dart.symm_symm] at h

lemma subY (ℓ : Fin 2) : C.layerGraph ℓ ≤ M.Y := by
  rw [← C.layers_sup]
  fin_cases ℓ
  · exact le_sup_left
  · exact le_sup_right

variable (ℓ : Fin 2) (x : M.Vert)

noncomputable def spokes : Finset (C.tri ℓ).graph.Dart :=
  univ.filter fun d => d.fst = x ∧ (C.layerGraph ℓ).Adj d.fst d.snd

noncomputable def corners : Finset (C.tri ℓ).graph.Dart :=
  univ.filter fun d => d.fst = x ∧ C.IsWhollyOriginalDart ℓ d

private lemma cornerSub : C.corners ℓ x ⊆ C.spokes ℓ x := by
  intro d hd
  obtain ⟨_, he, ho⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_univ _, he, ho.1⟩

private lemma spokeBij (P : M.Vert → Prop) [DecidablePred P] :
    Set.BijOn (fun d : (C.tri ℓ).graph.Dart => d.snd)
      (↑((C.spokes ℓ x).filter fun d => P d.snd))
      (↑((C.layerGraph ℓ).neighborFinset x |>.filter P)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨hd, hp⟩ := mem_filter.mp hd
    obtain ⟨_, he, h⟩ := mem_filter.mp hd
    rw [he] at h
    exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr h, hp⟩
  · intro d hd e he h
    exact Dart.ext _ _ (Prod.ext (((mem_filter.mp (mem_filter.mp hd).1).2.1).trans
      (mem_filter.mp (mem_filter.mp he).1).2.1.symm) h)
  · intro y hy
    obtain ⟨hy, hp⟩ := mem_filter.mp hy
    have h := (mem_neighborFinset _ _ _).mp hy
    exact ⟨⟨(x,y), C.layer_le_tri ℓ h⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl, h⟩, hp⟩, rfl⟩

private lemma lost :
    (C.spokes ℓ x).card - (C.corners ℓ x).card = C.fLayer ℓ x := by
  classical
  have h := card_eq_of_equiv (C.spokeBij ℓ x (fun _ => True)).equiv
  simp at h
  unfold fLayer whollyOriginalFacesAt
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, h]
  simp [corners, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma prevEq (d : (C.tri ℓ).graph.Dart) :
    (C.tri ℓ).map.rot.symm d = (C.facePerm ℓ (C.facePerm ℓ d)).symm := by
  apply (C.tri ℓ).map.rot.injective
  rw [Equiv.apply_symm_apply]
  exact (C.cubeFace ℓ d).symm

private lemma prevSub :
    (C.corners ℓ x).image (C.tri ℓ).map.rot.symm ⊆ C.spokes ℓ x := by
  rintro e he
  obtain ⟨d, hd, rfl⟩ := mem_image.mp he
  obtain ⟨_, he, ho⟩ := mem_filter.mp hd
  rw [C.prevEq]
  exact mem_filter.mpr ⟨mem_univ _, (C.endFace ℓ d).trans he, ho.2.2.symm⟩

end TwoLayerCompletion
namespace TwoLayerCompletion

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (C : TwoLayerCompletion M) {x : M.Vert}

lemma fullOrder (hc : C.IsClosedUnit x) (ℓ : Fin 2) :
    C.corners ℓ x = C.spokes ℓ x ∧
    (C.corners ℓ x).image (C.tri ℓ).map.rot.symm = C.spokes ℓ x := by
  have h := hc.2.1
  unfold f at h
  have h0 : C.fLayer ℓ x = 0 := by fin_cases ℓ <;> simp <;> omega
  have le := Nat.sub_eq_zero_iff_le.mp ((C.lost ℓ x).trans h0)
  refine ⟨eq_of_subset_of_card_le (C.cornerSub ℓ x) le,
    eq_of_subset_of_card_le (C.prevSub ℓ x) ?_⟩
  rwa [card_image_of_injective _ (Equiv.injective _)]

end TwoLayerCompletion

namespace Owners

-- Local versions of the marked restriction and transport tools from Local.DoubleLinks.
section
open MvPolynomial
variable {A B : Type*} [Fintype A] [Fintype B]

private noncomputable def orientation (G : SimpleGraph A) : EdgeOrientation G := by
  have h (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y),he⟩,rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

private lemma signProd {E R : Type*} [Fintype E] [CommRing R]
    (f g : E → R) (h : ∀ e, f e = g e ∨ f e = -g e) :
    (∏ e, f e) = ∏ e, g e ∨ (∏ e, f e) = -(∏ e, g e) := by
  classical
  induction (Finset.univ : Finset E) using Finset.induction_on with
  | empty => simp
  | @insert e t he ih =>
    rw [Finset.prod_insert he, Finset.prod_insert he]
    rcases h e with h' | h' <;> rcases ih with ih | ih <;> simp [h', ih]

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V}

lemma degAll (G : SimpleGraph V) (x : V) :
    (Finset.univ.filter (G.Adj x)).card = deg G x := by
  classical
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

omit [Fintype V] in
private lemma degSet (G : SimpleGraph V) (s : Finset V) (x : {v // v ∈ s}) :
    deg (G.induce (s : Set V)) x = (s.filter (G.Adj x.val)).card := by
  classical
  let e : (G.induce (s : Set V)).neighborSet x ≃ {u : V // u ∈ s.filter (G.Adj x.val)} :=
    { toFun := fun y => ⟨y.val.val,Finset.mem_filter.mpr ⟨y.val.property,y.property⟩⟩
      invFun := fun y => ⟨⟨y.val,(Finset.mem_filter.mp y.property).1⟩,
          (Finset.mem_filter.mp y.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [deg, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma hand (G : SimpleGraph V) :
    ∑ u, deg G u = 2 * numEdges G := by
  classical
  simp only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    ← edgeFinset_card, sum_degrees_eq_twice_card_edges]

private lemma doubleEdges (G : SimpleGraph V) (s : Finset V) :
    2 * inducedEdges G s = ∑ v ∈ s, (s.filter (G.Adj v)).card := by
  classical
  change 2 * numEdges (G.induce (s : Set V)) = _
  rw [← hand,
    Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl (fun x _ => degSet G s x)

private lemma addEdges [DecidableEq V] (G : SimpleGraph V) (s : Finset V) (x : V) (hx : x ∉ s) :
    inducedEdges G (insert x s) = inducedEdges G s + (s.filter (G.Adj x)).card := by
  classical
  have e := doubleEdges G (insert x s)
  rw [Finset.sum_insert hx, Finset.filter_insert, ite_eq_right (G.loopless.irrefl x)] at e
  have hs : ∑ v ∈ s, ((insert x s).filter (G.Adj v)).card =
      2 * inducedEdges G s + (s.filter (G.Adj x)).card := by
    rw [doubleEdges, Finset.card_filter (G.Adj x), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.filter_insert]
    by_cases h : G.Adj v x
    · rw [ite_eq_left h, ite_eq_left h.symm, Finset.card_insert_of_notMem (by simp [hx])]
    · rw [ite_eq_right h, ite_eq_right (mt Adj.symm h),add_zero]
  omega

private lemma hPot {M : LoadedMinFailure D} (R : ProperChargedRestriction M) :
    R.H = R.piPot Finset.univ := by
  classical
  have hn : Fintype.card R.FVert = R.fVerts.card := Fintype.card_coe _
  have h := hand R.F
  have he := doubleEdges R.F Finset.univ
  simp_rw [degAll] at he
  have hi : inducedEdges R.F Finset.univ = numEdges R.F := by omega
  have hh : ∑ u, (deg R.F u : ℤ) = 2 * (numEdges R.F : ℤ) := by exact_mod_cast h
  simp only [ProperChargedRestriction.piPot, ProperChargedRestriction.H,
    ProperChargedRestriction.cDemand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, hi, hh]
  omega

lemma bounds (M : LoadedMinFailure D) :
    9 ≤ M.verts.card ∧ M.excess ≤ 11 ∧
    ∀ v : M.Vert, 1 ≤ M.demand v ∧ M.load v ≤ 5 := by
  obtain ⟨h,_,k,l,_⟩ := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  exact ⟨h,k,fun v => ⟨(l v).1,(l v).2.2⟩⟩
end
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma potInsert (x : M.Vert) (F : Finset M.Vert) (hx : x ∉ F) :
    M.potential (insert x F) = M.potential F + 4 + M.demand x -
      (F.filter (M.Y.Adj x)).card := by
  classical
  unfold LoadedMinFailure.potential
  rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx, addEdges M.Y F x hx]
  omega

private lemma outsideDegree (F B : Finset M.Vert) (hc : ∀ w, w ∈ F ↔ w ∉ B)
    (v : {v // v ∈ F}) :
    deg (M.Y.induce (F : Set M.Vert)) v + (B.filter (M.Y.Adj v.val)).card = deg M.Y v.val := by
  classical
  rw [degSet, ← degAll]
  have hu : F ∪ B = Finset.univ := by ext; simp [hc]; tauto
  have hd : Disjoint F B := Finset.disjoint_left.mpr (fun a h => (hc a).mp h)
  rw [← hu, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]

private lemma smallClique (K : Finset M.Vert) (h : M.Y.IsClique (K : Set M.Vert)) :
    K.card ≤ 8 := by
  classical
  let f : M.Vert ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map (f := f)]
  apply not_isBiplanar_completeGraph_nine.2.2 D M.isBiplanar_D
  intro a ha b hb ne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
  exact h hu hv (fun e => ne (congrArg f e))

private lemma closedNotClique (x : M.Vert) (hx : M.IsUnitVert x)
    (hmin : ∀ v : M.Vert, M.Y.Adj x v → M.load x ≤ M.load v)
    (K : Finset M.Vert) (hk : ∀ v, v ∈ K ↔ v = x ∨ M.Y.Adj x v)
    (hc : M.Y.IsClique (K : Set M.Vert)) : False := by
  classical
  have ha : K = insert x (Finset.univ.filter (M.Y.Adj x)) := by ext; simp [hk]
  have hs : K.card + M.load x = 12 := by
    rw [ha,Finset.card_insert_of_notMem (by simp),degAll]
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
    omega
  have h8 := smallClique M K hc
  have h7 := ((bounds M).2.2 x).2
  have hl : K.card * M.load x ≤ ∑ v ∈ K, M.load v := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro v hv
    rcases (hk v).mp hv with h|h
    · rw [h]
    · exact hmin _ h
  have eq : 2 * inducedEdges M.Y K = K.card * (K.card - 1) := by
    rw [doubleEdges, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl ?_
    intro v hv
    have he : K.filter (M.Y.Adj v) = K.erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.2.ne',h.1⟩,fun h => ⟨h.2,hc hv h.2 h.1.symm⟩⟩
    rw [he,Finset.card_erase_of_mem hv]
  have hb := M.subset_budget K
  change inducedEdges M.Y K + (∑ v ∈ K, M.load v) ≤ 6 * K.card + excessCapK K.card at hb
  unfold excessCapK at hb
  rcases (show K.card = 7 ∨ K.card = 8 by omega) with e|e <;>
    rw [e] at eq hl <;> omega

end

section
open MvPolynomial
variable {A B : Type*} [Fintype A] [Fintype B]

private lemma isoRow {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H)
    (ω : EdgeOrientation G) (η : EdgeOrientation H) (t : A →₀ ℕ) :
    (graphPolynomial G ω).coeff t ≠ 0 ↔ (graphPolynomial H η).coeff (t.mapDomain f) ≠ 0 := by
  classical
  let p (e : G.edgeSet) : MvPolynomial B ℚ :=
    X (f (ω.chooseDart e).fst) - X (f (ω.chooseDart e).snd)
  let q (e : H.edgeSet) : MvPolynomial B ℚ :=
    X (η.chooseDart e).fst - X (η.chooseDart e).snd
  have eq := signProd (fun e => q (f.mapEdgeSet e)) p (by
    intro e
    have he : s((η.chooseDart (f.mapEdgeSet e)).fst,(η.chooseDart (f.mapEdgeSet e)).snd) =
        s(f (ω.chooseDart e).fst,f (ω.chooseDart e).snd) :=
      (η.edge_eq _).trans (congrArg (Sym2.map f) (ω.edge_eq e).symm)
    rcases Sym2.eq_iff.mp he with ⟨u,v⟩|⟨u,v⟩ <;> simp only [p,q,u,v,neg_sub,or_true,true_or])
  have hp : (∏ e, p e) = rename f (graphPolynomial G ω) := by
    simp [p,graphPolynomial]
  rw [Fintype.prod_equiv f.mapEdgeSet _ q (fun _ => rfl),hp] at eq
  change _ ↔ (∏ e, q e).coeff (t.mapDomain f) ≠ 0
  rcases eq with eq|eq <;> rw [eq] <;> simp [coeff_rename_mapDomain f f.injective]

private lemma failIso {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H)
    {a : A → ℕ} {b : B → ℕ} (h : GraphCapFails H b) (ha : ∀ i, a i = b (f i)) :
    GraphCapFails G a := by
  classical
  intro ω t ht
  let η := orientation H
  have hh := h η (t.mapDomain f) (by
    intro v
    obtain ⟨i,rfl⟩ := f.surjective v
    rw [Finsupp.mapDomain_apply_of_injective f.injective,← ha]
    exact ht i)
  by_contra hn
  exact ((isoRow f ω η t).mp hn) hh

private lemma survived {G : SimpleGraph A} {a : A → ℕ} (h : ¬ GraphCapFails G a) :
    GraphCapSurvivesInt G (fun v => (a v : ℤ)) := by
  classical
  unfold GraphCapFails CapFails at h
  push Not at h
  obtain ⟨ω,t,ht,hn⟩ := h
  refine ⟨fun _ => by simp,fun η => ⟨t,fun v => Int.ofNat_le.mpr (ht _),?_⟩⟩
  obtain ⟨ε,hε,e⟩ := capFails_iff_coeff_zero.1 G ω η
  rw [e]
  rcases hε with rfl|rfl <;> simp [hn]
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private def failed (F : Finset M.Vert) (q : M.Vert → ℕ) :=
  GraphCapFails (M.Y.induce (F : Set M.Vert)) (fun v => 10 - q v.val)

private lemma initial : failed M Finset.univ M.load := by
  classical
  let f : M.Y.induce (↑(Finset.univ : Finset M.Vert) : Set M.Vert) ≃g M.Y :=
    { toFun := Subtype.val
      invFun := fun a => ⟨a,Finset.mem_univ a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact failIso f M.fails_loaded_caps (fun _ => rfl)

private noncomputable def bump (q : M.Vert → ℕ) (v : M.Vert) (E : Finset M.Vert) (u : M.Vert) :=
  q u + if M.Y.Adj v u ∧ u ∉ E then 1 else 0

private lemma cutFail (F : Finset M.Vert) (q : M.Vert → ℕ)
    (v : M.Vert) (E : Finset M.Vert) (hf : failed M F q) (hv : v ∈ F)
    (hq : ∀ w, q w ≤ 9) (hc : M.Y.IsClique (E : Set M.Vert))
    (he : ∀ w ∈ E, M.Y.Adj v w ∧ q v < q w) :
    failed M (F.erase v) (bump M q v E) := by
  classical
  let G := M.Y.induce (F : Set M.Vert)
  let i : {w // w ∈ F} := ⟨v,hv⟩
  let S : Finset {w // w ∈ F} := Finset.univ.filter (fun w => w.val ∈ E)
  have hm (w) : w ∈ S ↔ w.val ∈ E := by simp [S]
  have hvS : i ∉ S := fun h => (he _ ((hm i).mp h)).1.ne rfl
  have cl : G.IsClique (S : Set _) := by
    intro a ha b hb hn
    exact hc ((hm a).mp ha) ((hm b).mp hb) (fun e => hn (Subtype.ext e))
  have h := (master_short_token_and_clique_release M).1 F (fun w => 10 - q w.val)
    i S hf hvS cl (by
      intro w hw
      obtain ⟨ha,hl⟩ := he _ ((hm w).mp hw)
      exact ⟨ha,by change 10 - q w.val < 10 - q v; have := hq v; omega⟩)
  let T : Set {w // w ∈ F} := {w | w ≠ i}
  let f : M.Y.induce (↑(F.erase v) : Set M.Vert) ≃g G.induce T :=
    { toFun := fun a => ⟨⟨a.val,(Finset.mem_erase.mp a.property).2⟩,
        fun e => (Finset.mem_erase.mp a.property).1 (congrArg Subtype.val e)⟩
      invFun := fun b => ⟨b.val.val,Finset.mem_erase.mpr
        ⟨fun e => b.property (Subtype.ext e),b.val.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  apply failIso f (b := fun w => 10 - bump M q v E w.val.val) _ (fun _ => rfl)
  intro ω t ht
  have calcq (w : T) :
      ((10 - bump M q v E w.val.val : ℕ) : ℤ) =
      ((10 - q w.val.val : ℕ) : ℤ) - if G.Adj i w.val ∧ w.val ∉ S then 1 else 0 := by
    have := hq w.val.val
    simp only [bump,hm]
    change ((10 - (q w.val.val + if M.Y.Adj v w.val.val ∧ w.val.val ∉ E then 1 else 0) : ℕ) : ℤ) =
      _ - if M.Y.Adj v w.val.val ∧ w.val.val ∉ E then 1 else 0
    split <;> omega
  rcases h ω with ⟨w,hw⟩ | h
  · have hh := calcq w
    exact False.elim ((not_lt_of_ge ((Int.natCast_nonneg _).trans_eq hh)) hw)
  · exact h _ (fun w => (Int.ofNat_le.mpr (ht w)).trans_eq (calcq w))

-- Minimize inside the failed charged graph. Proper induced subgraphs now
-- survive, so cut gluing supplies positive demands and nonpayment.
private lemma minimalFailed (F : Finset M.Vert) (q : M.Vert → ℕ) (hf : failed M F q)
    (hlt : F.card < M.verts.card) (l : ℕ) (hl : l ≤ 9) (hq : ∀ v, q v ≤ l)
    (hdeg : ∀ v ∈ F, q v + (F.filter (M.Y.Adj v)).card ≤ deg D v.val) :
    ∃ R : ProperChargedRestriction M, R.fVerts ⊆ F ∧ (∀ v : R.FVert, R.charge v = q v.val) ∧
      12 ≤ R.H ∧ 12 - l ≤ R.fVerts.card := by
  classical
  let L := F.powerset.filter (fun s => failed M s q)
  have hm (s) : s ∈ L ↔ s ⊆ F ∧ failed M s q := by simp [L]
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image L Finset.card ⟨F,(hm _).mpr ⟨by rfl,hf⟩⟩
  obtain ⟨hs,hf'⟩ := (hm S).mp hS
  let G := M.Y.induce (S : Set M.Vert)
  let a (v : {v // v ∈ S}) := 10 - q v.val
  have proper (U : Finset {v // v ∈ S}) (hu : U.card < Fintype.card {v // v ∈ S}) :
      GraphCapSurvivesInt (G.induce (U : Set _)) (fun u => (a u.val : ℤ)) := by
    apply survived
    intro h
    let g : {v // v ∈ S} ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
    let T := U.map g
    have ts (v) (hv : v ∈ T) : v ∈ S := by
      obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
      exact w.property
    let f : M.Y.induce (T : Set M.Vert) ≃g G.induce (U : Set _) :=
      { toFun := fun v => ⟨⟨v.val,ts _ v.property⟩,by
          obtain ⟨w,hw,e⟩ := Finset.mem_map.mp v.property
          exact (show w = ⟨v.val,ts _ v.property⟩ from Subtype.ext e) ▸ hw⟩
        invFun := fun w => ⟨w.val.val,Finset.mem_map.mpr ⟨w.val,w.property,rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have ht : failed M T q := failIso f h (fun _ => rfl)
    have le := hmin T ((hm T).mpr ⟨fun v hv => hs (ts v hv),ht⟩)
    rw [Fintype.card_coe] at hu
    unfold T at le
    rw [Finset.card_map] at le
    omega
  obtain ⟨hp,hn⟩ := (reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hf',proper⟩
  have eq : (fun v => (deg G v : ℤ) - (a v : ℤ)) =
      (fun v => (deg G v : ℤ) + q v.val - 10) := by
    funext v
    have := hq v.val
    unfold a
    omega
  rw [eq] at hn
  have hpos (v) : 1 ≤ (deg G v : ℤ) + q v.val - 10 := by
    have := hp v
    have := hq v.val
    unfold a at *
    omega
  let R : ProperChargedRestriction M :=
    { fVerts := S
      proper := lt_of_le_of_lt (Finset.card_le_card hs) hlt
      charge := fun v => q v.val
      charge_le_ten := fun v => (hq _).trans (by omega)
      charge_le_deg_loss := fun v => by
        rw [degSet]
        exact le_trans (Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset_filter _ hs)) _)
          (hdeg _ (hs v.property))
      pos_demands := hpos
      nonpaying := hn }
  have ne : S.Nonempty := by
    by_contra h
    have : IsEmpty {v // v ∈ S} := ⟨fun v => h ⟨_,v.property⟩⟩
    have : IsEmpty G.edgeSet := ⟨fun e => isEmptyElim ((orientation G).chooseDart e).fst⟩
    have hh := hf' (orientation G) 0 (by simp)
    have he : graphPolynomial G (orientation G) = 1 := by
      unfold graphPolynomial
      exact Fintype.prod_empty _
    change (graphPolynomial G (orientation G)).coeff 0 = 0 at hh
    simp [he] at hh
  obtain ⟨w,hw⟩ := ne
  have hc : 12 - l ≤ S.card := by
    have h := hpos ⟨w,hw⟩
    unfold G at h
    rw [degSet] at h
    have lt : (S.filter (M.Y.Adj w)).card < S.card :=
      lt_of_le_of_lt (Finset.card_le_card (show S.filter (M.Y.Adj w) ⊆ S.erase w from
        fun a ha => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2.ne',(Finset.mem_filter.mp ha).1⟩))
        (Finset.card_erase_lt_of_mem hw)
    have := hq w
    dsimp only at h
    omega
  refine ⟨R,hs,fun _ => rfl,?_,hc⟩
  rw [hPot]
  apply ((master_charged_restriction_floor M).2 R).2.1 _ |>.2.2.1
  rw [Finset.card_univ,Fintype.card_coe]
  change 3 ≤ S.card
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma unionEdges [DecidableEq V] (S B : Finset V) (hd : Disjoint S B) :
    inducedEdges D (S ∪ B) = inducedEdges D S + inducedEdges D B +
       ∑ w ∈ S, (B.filter (D.Adj w)).card := by
  classical
  have eq := doubleEdges D (S ∪ B)
  have h (w : V) : ((S ∪ B).filter (D.Adj w)).card =
      (S.filter (D.Adj w)).card + (B.filter (D.Adj w)).card := by
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
  simp_rw [h] at eq
  rw [Finset.sum_union hd,Finset.sum_add_distrib, Finset.sum_add_distrib,← doubleEdges,
    ← doubleEdges] at eq
  have cross : ∑ w ∈ S, (B.filter (D.Adj w)).card = ∑ w ∈ B, (S.filter (D.Adj w)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [adj_comm]
  omega

noncomputable def markedQ (B E : Finset M.Vert) (v : M.Vert) :=
  M.load v + (B.filter (M.Y.Adj v)).card - (if v ∈ E then 1 else 0)

-- B is the mark set and E the vertices exempted once. Keep the smallest
-- failing restriction and call the remaining unmarked vertices A.
-- Its excess bound charges the full potential of A against the marks.
private lemma markedCore (B E : Finset M.Vert) (hb : B.Nonempty) (hb3 : B.card ≤ 3)
    (hf : failed M (Finset.univ \ B) (markedQ M B E))
    (he : ∀ v ∈ E, ∃ w ∈ B, M.Y.Adj v w) :
    ∃ (R : ProperChargedRestriction M) (A : Finset M.Vert),
      (∀ v, v ∈ R.fVerts ↔ v ∉ B ∧ v ∉ A) ∧ (∀ v ∈ A, v ∉ B) ∧
      (∀ v : R.FVert, R.charge v = markedQ M B E v.val) ∧
      (∀ v : R.FVert, R.charge v ≤ 8) ∧
      (∀ v : R.FVert, R.cDemand v = M.demand v.val -
        (A.filter (M.Y.Adj v.val)).card - if v.val ∈ E then 1 else 0) ∧
      12 ≤ R.H ∧ 4 ≤ R.fVerts.card ∧
      R.H ≤ 11 + 6 * (B.card : ℤ) - (∑ b ∈ B, (M.load b : ℤ)) -
        M.potential A - ((R.fVerts.filter (· ∈ E)).card : ℤ) := by
  classical
  let F := Finset.univ \ B
  have mem (v) : v ∈ F ↔ v ∉ B := by simp [F]
  have lt : F.card < M.verts.card := by
    obtain ⟨v,hv⟩ := hb
    simpa only [Fintype.card_coe] using Finset.card_lt_univ_of_notMem
      (show v ∉ F from fun h => (mem v).mp h hv)
  have bound (v) : markedQ M B E v ≤ 8 := by
    have := ((bounds M).2.2 v).2
    have := Finset.card_filter_le B (M.Y.Adj v)
    unfold markedQ
    omega
  have hdeg (v) (hv : v ∈ F) :
      markedQ M B E v + (F.filter (M.Y.Adj v)).card ≤ deg D v.val := by
    have h := outsideDegree M F B mem ⟨v,hv⟩
    rw [degSet] at h
    have h' : M.load v + deg M.Y v ≤ deg D v.val := M.load_le_deg_loss v
    dsimp only at h
    unfold markedQ
    omega
  obtain ⟨R,sub,q,hl,hs⟩ := minimalFailed M F _ hf lt 8 (by decide) bound hdeg
  let S := R.fVerts
  let A := Finset.univ \ (S ∪ B)
  have hb' (v) (h : v ∈ S) := (mem v).mp (sub h)
  have ma (v) : v ∈ A ↔ v ∉ S ∧ v ∉ B := by simp [A,not_or]
  have ms (v) : v ∈ S ↔ v ∉ B ∧ v ∉ A := by
    rw [ma]
    exact ⟨fun h => ⟨hb' _ h,fun a => a.1 h⟩, fun h => by_contra fun hn => h.2 ⟨hn,h.1⟩⟩
  have hd : Disjoint S B := Finset.disjoint_left.mpr hb'
  have heq (v : R.FVert) : (R.charge v : ℤ) = (M.load v.val : ℤ) +
      (B.filter (M.Y.Adj v.val)).card - (if v.val ∈ E then 1 else 0) := by
    rw [q,markedQ]
    split
    next h =>
      obtain ⟨w,hw,ha⟩ := he _ h
      have := Finset.card_pos.mpr (show (B.filter (M.Y.Adj v.val)).Nonempty from
        ⟨w,Finset.mem_filter.mpr ⟨hw,ha⟩⟩)
      omega
    next => omega
  refine ⟨R,A,ms,fun _ h => ((ma _).mp h).2,q,fun v => (q v).trans_le (bound _),?_,hl,hs,?_⟩
  · intro v
    have h := outsideDegree M S (A ∪ B) (by intro w; simp [ms w,not_or,and_comm]) v
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun w hw => ((ma w).mp hw).2
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (dis.mono (Finset.filter_subset ..) (Finset.filter_subset ..))] at h
    change deg R.F v + _ = _ at h
    have := heq v
    unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
    omega
  · have ht := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2 (S ∪ B)
    rw [unionEdges S B hd,Finset.card_union_of_disjoint hd,Finset.sum_union hd] at ht
    have sum : ∑ v : R.FVert, (R.charge v : ℤ) =
        (∑ v ∈ S, (M.load v : ℤ)) + ((∑ v ∈ S, (B.filter (M.Y.Adj v)).card : ℕ) : ℤ) -
        ((S.filter (· ∈ E)).card : ℤ) := by
      simp_rw [heq]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.card_filter (· ∈ E),
        Nat.cast_sum,Nat.cast_sum]
      simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      congr 1
      · congr 1 <;> symm <;> apply Finset.sum_subtype <;> exact fun _ => Iff.rfl
      · symm; apply Finset.sum_subtype; exact fun _ => Iff.rfl
    unfold ProperChargedRestriction.H
    rw [sum]
    change (inducedEdges M.Y S : ℤ) + _ - 6 * (S.card : ℤ) ≤ _ - _ - M.potential A - _
    have := (bounds M).2.1
    unfold A S at *
    omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma markStep (B E : Finset M.Vert) (r : M.Vert) (hr : r ∉ B)
    (hc : B.card ≤ 2)
    (hf : failed M (Finset.univ \ B) (markedQ M B ∅))
    (cl : M.Y.IsClique (E : Set M.Vert))
    (he : ∀ v ∈ E, M.Y.Adj r v ∧ markedQ M B ∅ r < markedQ M B ∅ v) :
    failed M (Finset.univ \ insert r B) (markedQ M (insert r B) E) := by
  classical
  have h := cutFail M _ _ r E hf (by simp [hr]) (by
    intro w
    have := ((bounds M).2.2 w).2
    have := Finset.card_filter_le B (M.Y.Adj w)
    simp only [markedQ,Finset.notMem_empty,↓reduceIte]
    omega) cl he
  have eq : Finset.univ \ insert r B = (Finset.univ \ B).erase r := by ext; simp [not_or]
  have qe : markedQ M (insert r B) E = bump M (markedQ M B ∅) r E := by
    funext w
    rw [markedQ,Finset.filter_insert,bump,markedQ]
    by_cases hw : w ∈ E
    · have ha := (he _ hw).1.symm
      simp [ha,hw,Finset.card_insert_of_notMem (show r ∉ B.filter (M.Y.Adj w) by simp [hr])]
    by_cases ha : M.Y.Adj r w
    · simp [ha,ha.symm,hw,Finset.card_insert_of_notMem (show r ∉ B.filter (M.Y.Adj w) by simp [hr]),
        Nat.add_assoc]
    · simp [ha,mt Adj.symm ha,hw]
  rw [eq,qe]
  exact h

private lemma firstMark (t : M.Vert) :
    failed M (Finset.univ \ {t}) (markedQ M {t} ∅) := by
  classical
  apply markStep M ∅ ∅ t (by simp) (by simp) _ (by simp) (by simp)
  simpa [show markedQ M ∅ ∅ = M.load from by ext; simp [markedQ]] using initial M

private lemma ordinaryFloor (A : Finset M.Vert) (t : M.Vert) (ht : t ∉ A) (hc : 2 ≤ A.card) :
    9 ≤ M.potential A ∧ (3 ≤ A.card → 12 ≤ M.potential A) := by
  have hl : A.card < M.verts.card := by
    simpa only [Fintype.card_coe] using Finset.card_lt_univ_of_notMem ht
  have hp := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
    A (Finset.card_pos.mp (by omega)) hl
  unfold excessCapK at hp
  omega

private lemma releaseThree (u j k : M.Vert) (hu : M.IsUnitVert u)
    (hj : M.IsDoubleVert j) (hk : M.IsUnitVert k ∨ M.IsDoubleVert k ∧ M.Y.Adj u k)
    (huj : M.Y.Adj u j) (huk : u ≠ k) (hjk : M.Y.Adj j k)
    (R : ProperChargedRestriction M) (A B E : Finset M.Vert)
    (hm : ∀ v, v ∈ R.fVerts ↔ v ∉ B ∧ v ∉ A)
    (hd : ∀ v : R.FVert, R.cDemand v = M.demand v.val -
        (A.filter (M.Y.Adj v.val)).card - if v.val ∈ E then 1 else 0)
    (ub : u ∉ B) (jb : j ∉ B) (kb : k ∉ B) (ue : u ∈ E) (je : j ∈ E) :
    u ∈ A ∧ j ∈ A ∧ k ∈ A ∧ 3 ≤ A.card := by
  classical
  have h (v) (hb : v ∉ B) (hn : v ∉ A) :
      1 ≤ M.demand v - (A.filter (M.Y.Adj v)).card - if v ∈ E then 1 else 0 := by
    let w : R.FVert := ⟨v,(hm v).mpr ⟨hb,hn⟩⟩
    exact le_trans (R.pos_demands w) (le_of_eq (hd w))
  have au : u ∈ A := by
    by_contra hn
    have := h u ub hn
    rw [show M.demand u = 1 from hu,ite_eq_left ue] at this
    omega
  have aj : j ∈ A := by
    by_contra hn
    have hh := h j jb hn
    rw [show M.demand j = 2 from hj,ite_eq_left je] at hh
    have := Finset.card_pos.mpr (show (A.filter (M.Y.Adj j)).Nonempty from
      ⟨u,Finset.mem_filter.mpr ⟨au,huj.symm⟩⟩)
    omega
  have ak : k ∈ A := by
    by_contra hn
    have hh := h k kb hn
    rcases hk with hk|⟨hk,uk⟩
    · rw [show M.demand k = 1 from hk] at hh
      have := Finset.card_pos.mpr (show (A.filter (M.Y.Adj k)).Nonempty from
        ⟨j,Finset.mem_filter.mpr ⟨aj,hjk.symm⟩⟩)
      split at hh <;> omega
    rw [show M.demand k = 2 from hk] at hh
    have := Finset.one_lt_card.mpr (show ∃ a ∈ A.filter (M.Y.Adj k),
        ∃ b ∈ A.filter (M.Y.Adj k), a ≠ b from
      ⟨u,Finset.mem_filter.mpr ⟨au,uk.symm⟩,j,Finset.mem_filter.mpr ⟨aj,hjk.symm⟩,huj.ne⟩)
    split at hh <;> omega
  have h3 : ({u,j,k} : Finset M.Vert) ⊆ A := by intro v hv; simp at hv; rcases hv with rfl|rfl|rfl <;> assumption
  exact ⟨au,aj,ak,by simpa [huj.ne,huk,hjk.ne] using Finset.card_le_card h3⟩

end
section
open MvPolynomial Finset
variable {A : Type*} [Fintype A]
-- Use the simple-to-multigraph translation from LowerNeighbor, allowing
-- suppression at an arbitrary common clique.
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
    (r s : A) (U : Finset A) (hrs : r ≠ s) (hn : ¬ G.Adj r s) (hu : ∀ u ∈ U, G.Adj r u ∧ G.Adj s u) (cl : G.IsClique U)
    (hl : ∀ u ∈ U, a u ≤ a r + a s) :
    let B := {v : A // v ≠ r}
    let z : B := ⟨s,hrs.symm⟩
    let C := {v : B // v ≠ z}
    ∀ b : C → ℕ, (∀ v, b v +
      ((if G.Adj r v.val.val then 1 else 0) + (if G.Adj s v.val.val then 1 else 0) -
        (if v.val.val ∈ U then 1 else 0)) = a v.val.val) →
    GraphCapFails ((G.induce {v | v ≠ r}).induce {v | v ≠ z}) b := by
  classical
  intro B z C b hb
  let L := max (max (a r) (a s)) (U.sup a)
  have hL : L ≤ a r + a s := by simp [L,Finset.sup_le_iff]; exact hl
  have h' := clique_merge_and_cyclic_omissions.1 (simpleMulti G) a r s U
    (toMulti G a h) hrs (by simp [simpleMulti,hn]) (fun h => (hu _ h).1.ne rfl) (fun h => (hu _ h).2.ne rfl)
    (fun w hw => by simp [simpleMulti,(hu _ hw).1,(hu _ hw).2]) hL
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
    by_cases huv : v.1.1 ∈ U ∧ w.1.1 ∈ U
    · have edge := cl huv.1 huv.2 (fun h => e (Subtype.ext h))
      simp [e,hv,hw,huv,simpleMulti,edge]
    simp [e,hv,hw,huv,simpleMulti]
  · intro v
    have hv : v.1.1 ≠ s := fun h => v.property (Subtype.ext h)
    have he : z ≠ v.val := v.property.symm
    have hz : z.val = s := rfl
    have hh := hb v
    by_cases h : v.val.val ∈ U <;> simp [he,hz,hv,a',simpleMulti,h] at hh ⊢ <;> exact hh

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma mergeCharge (r s : M.Vert) (E : Finset M.Vert) (rs : r ≠ s)
    (he : ∀ v ∈ E, M.Y.Adj r v ∧ M.Y.Adj s v) (v : M.Vert) :
    10 - markedQ M {r,s} E v +
      ((if M.Y.Adj r v then 1 else 0) + (if M.Y.Adj s v then 1 else 0) -
        (if v ∈ E then 1 else 0)) = M.cap v := by
  have := ((bounds M).2.2 v).2
  simp only [markedQ,Finset.card_filter,Finset.sum_pair rs,
    adj_comm (u := v) (v := r),adj_comm (u := v) (v := s),LoadedMinFailure.cap]
  by_cases h : v ∈ E
  · simp only [h,(he _ h).1,(he _ h).2,↓reduceIte]; omega
  simp only [h,↓reduceIte]
  split <;> split <;> omega

private lemma mergedFlat {A : Type*} [Fintype A]
    (J : SimpleGraph A) (a Q : A → ℕ) (hf : GraphCapFails J a)
    (r s : A) (E : Finset A) (rs : r ≠ s) (hn : ¬ J.Adj r s)
    (he : ∀ v ∈ E, J.Adj r v ∧ J.Adj s v) (cl : J.IsClique E)
    (hl : ∀ v ∈ E, a v ≤ a r + a s)
    (hc : ∀ v, 10 - Q v + ((if J.Adj r v then 1 else 0) + (if J.Adj s v then 1 else 0) -
        (if v ∈ E then 1 else 0)) = a v) :
    ∀ F : Finset A, (∀ w, w ∈ F ↔ w ≠ r ∧ w ≠ s) →
      GraphCapFails (J.induce (F : Set A)) (fun w => 10 - Q w.val) := by
  classical
  intro F mem
  let T := {v : A // v ≠ r}
  let i : T := ⟨s,rs.symm⟩
  let G := (J.induce {v | v ≠ r}).induce {v | v ≠ i}
  let e : J.induce (F : Set A) ≃g G :=
    { toFun := fun w => ⟨⟨w.val,((mem _).mp w.property).1⟩,
        fun h => ((mem _).mp w.property).2 (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨v.val.val,(mem _).mpr ⟨v.val.property,fun h => v.property (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine failIso e (b := fun w => 10 - Q w.val.val) ?_ (fun _ => rfl)
  refine mergedSimple J a hf r s E rs hn he cl hl (fun w => 10 - Q w.val.val) ?_
  exact fun w => hc w.val.val

set_option maxHeartbeats 500000 in
private lemma mergeFail (r s : M.Vert) (E : Finset M.Vert)
    (rs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (he : ∀ v ∈ E, M.Y.Adj r v ∧ M.Y.Adj s v) (cl : M.Y.IsClique E) :
    failed M (Finset.univ \ {r,s}) (markedQ M {r,s} E) := by
  classical
  have hc := mergeCharge M r s E rs he
  have hl : ∀ v ∈ E, M.cap v ≤ M.cap r + M.cap s := by
    intro v _
    have := ((bounds M).2.2 r).2
    have := ((bounds M).2.2 s).2
    unfold LoadedMinFailure.cap
    omega
  have hf := mergedFlat M.Y M.cap (markedQ M {r,s} E) M.fails_loaded_caps r s E rs hn he cl hl (by
    intro v
    specialize hc v
    by_cases g : v ∈ E <;> simpa only [g,↓reduceIte] using hc)
  exact hf _ (by simp [not_or])
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert}

lemma nonunit {v : M.Vert} (h : M.IsDoubleVert v) : ¬ M.IsUnitVert v := by
  unfold LoadedMinFailure.IsDoubleVert at h
  unfold LoadedMinFailure.IsUnitVert
  omega

lemma unitUnique (hx : M.IsUnitVert x) {u v : M.Vert}
    (hu : M.IsUnitVert u) (hv : M.IsUnitVert v) (xu : M.Y.Adj x u) (xv : M.Y.Adj x v) :
    u = v := by
  classical
  have h := (unit_sites_matching M).1 x hx
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at h
  exact congrArg Subtype.val (h.elim ⟨u,hu,xu⟩ ⟨v,hv,xv⟩)

private def Heavy (M : LoadedMinFailure D) (x : M.Vert) :=
  (M.IsMatedUnit x ∧ M.load x = 1) ∨ (M.IsIsolatedUnit x ∧ 3 ≤ M.load x)

noncomputable def outside (M : LoadedMinFailure D) (x : M.Vert) :=
  univ.filter fun v => M.Y.Adj x v ∧ ¬ M.IsUnitVert v

lemma out {v : M.Vert} : v ∈ outside M x ↔ M.Y.Adj x v ∧ ¬ M.IsUnitVert v := by
  simp [outside]

lemma mateSize (hm : M.IsMatedUnit x) : 9 ≤ (outside M x).card := by
  classical
  have h := (unit_edge_loads_le_one M).2.1 x hm
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  simpa [outside, and_comm] using h

lemma orderSize (C : TwoLayerCompletion M)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ)) :
    (outside M x).card + 5 ≤ M.verts.card := by
  classical
  have hl := (unit_deficit_identity M).2 C |>.1
  have hc : (M.centers.card : ℤ) ≤ C.centerBudget := by
    unfold TwoLayerCompletion.centerBudget
    calc
      _ = ∑ _ ∈ M.centers, (1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun z hz => by
        have h : 3 ≤ M.demand z := (mem_filter.mp hz).2
        omega
  have := card_filter_le M.centers (M.Y.Adj x)
  have := (bounds M).2.1
  have dis : Disjoint (outside M x) M.units := disjoint_left.mpr fun _ h k =>
    (out.mp h).2 (mem_filter.mp k).2
  have le := card_le_univ (outside M x ∪ M.units)
  rw [card_union_of_disjoint dis, Fintype.card_coe] at le
  simp at h45
  omega

lemma manyDoubles
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ)) :
    (outside M x).card ≤ (M.doubles.filter (M.Y.Adj x)).card + 5 := by
  classical
  have sub : outside M x ⊆ M.doubles.filter (M.Y.Adj x) ∪ M.centers.filter (M.Y.Adj x) := by
    intro v hv
    obtain ⟨ha,hn⟩ := out.mp hv
    have := ((bounds M).2.2 v).1
    unfold LoadedMinFailure.IsUnitVert at hn
    simp [LoadedMinFailure.doubles,LoadedMinFailure.centers,LoadedMinFailure.IsDoubleVert,
      LoadedMinFailure.IsCenterVert,ha]
    omega
  simp at h45
  have := (card_le_card sub).trans (card_union_le ..)
  omega

-- The two marks leave excess at most twelve. Suppression at an additional
-- common neighbor is therefore impossible, and a charged unit edge is forbidden.
private lemma heavyMarks (C : TwoLayerCompletion M) (hx : M.IsUnitVert x)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    (high : Heavy M x) (least : ∀ v ∈ outside M x, M.load x ≤ M.load v)
    {r s : M.Vert} (hr : r ∈ outside M x) (hs : s ∈ outside M x)
    (rs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (E : Finset M.Vert) (xe : x ∈ E) (cl : M.Y.IsClique E)
    (he : ∀ v ∈ E, M.Y.Adj r v ∧ M.Y.Adj s v) :
    M.load x ≤ 3 ∧ (∀ v ∈ E, v = x ∨ M.IsUnitVert v) ∧
    (∀ a b, M.IsDoubleVert a → M.IsDoubleVert b → M.Y.Adj x a → M.Y.Adj x b →
      M.Y.Adj a b → M.Y.Adj r a → a ≠ s → b ≠ r → b ≠ s → False) := by
  classical
  obtain ⟨xr,nr⟩ := out.mp hr
  obtain ⟨xs,ns⟩ := out.mp hs
  obtain ⟨R,A,mem,off,q,_,d,lo,_,hi⟩ := markedCore M {r,s} E (by simp)
    (by simp [rs]) (mergeFail M r s E rs hn he cl)
    (fun v hv => ⟨r,by simp,(he _ hv).1.symm⟩)
  rw [card_insert_of_notMem (by simp [rs]),card_singleton,sum_pair rs] at hi
  have pos (v) (h : v ∈ R.fVerts) :
      1 ≤ M.demand v - (A.filter (M.Y.Adj v)).card - if v ∈ E then 1 else 0 :=
    le_trans (R.pos_demands ⟨v,h⟩) (d ⟨v,h⟩).le
  have xa : x ∈ A := by
    by_contra h
    have := pos x ((mem _).mpr ⟨by simp [xr.ne,xs.ne],h⟩)
    rw [ite_eq_left xe, show M.demand x = 1 from hx] at this
    omega
  have mate (y) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y) : y ∈ A := by
    by_contra h
    have hp := pos y ((mem _).mpr ⟨by
      simp [show y ≠ r from fun e => nr (e ▸ hy),show y ≠ s from fun e => ns (e ▸ hy)],h⟩)
    have hc := card_pos.mpr (show (A.filter (M.Y.Adj y)).Nonempty from
      ⟨x,mem_filter.mpr ⟨xa,xy.symm⟩⟩)
    rw [show M.demand y = 1 from hy] at hp
    split at hp <;> omega
  have ra : r ∉ A := fun h => off _ h (by simp)
  have pr := least r hr
  have ps := least s hs
  have lim : M.load x ≤ 3 := by
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
      A ⟨x,xa⟩ (by
        have h := card_lt_univ_of_notMem ra
        rwa [Fintype.card_coe] at h)
    have c := card_pos.mpr (show A.Nonempty from ⟨x,xa⟩)
    unfold excessCapK at this
    omega
  refine ⟨lim,?_⟩
  have shape : R.H = 12 ∧ (R.fVerts.filter (· ∈ E)).card = 0 ∧ A.card ≤ 2 ∧
      ∀ v ∈ A, v = x ∨ (M.IsUnitVert v ∧ M.Y.Adj x v) := by
    rcases high with ⟨⟨_,y,hy,xy⟩,g⟩ | ⟨_,g⟩
    · have ya := mate y hy xy
      have c := one_lt_card.mpr ⟨x,xa,y,ya,xy.ne⟩
      obtain ⟨f,l⟩ := ordinaryFloor M A r ra c
      refine ⟨by omega,by omega,by omega,?_⟩
      have eq : ({x,y} : Finset M.Vert) = A := eq_of_subset_of_card_le
        (insert_subset xa (singleton_subset_iff.mpr ya)) (by simp [xy.ne]; omega)
      rw [← eq]
      simp [hy,xy]
    · have c : A.card = 1 := by
        have := card_pos.mpr (show A.Nonempty from ⟨x,xa⟩)
        by_contra h
        have := (ordinaryFloor M A r ra (by omega)).1
        omega
      have eq : A = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr xa) (by simp [c])).symm
      have f : 5 ≤ M.potential A := by
        have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
          A ⟨x,xa⟩ (by have := (bounds M).1; omega)
        unfold excessCapK at this
        omega
      refine ⟨by omega,by omega,by omega,?_⟩
      simp [eq]
  obtain ⟨hH,hE,ca,hA⟩ := shape
  have noE (v) (hv : v ∈ R.fVerts) : v ∉ E := fun e =>
    (not_lt_of_ge hE.le) (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩)
  constructor
  · intro v hv
    have va : v ∈ A := by
      by_contra h
      exact noE v ((mem _).mpr ⟨by simp [(he v hv).1.ne',(he v hv).2.ne'],h⟩) hv
    exact (hA v va).imp_right And.left
  intro a b ha hb xa' xb ab rA as' br bs
  have keep (v) (dv : M.IsDoubleVert v) (xv : M.Y.Adj x v) (vr : v ≠ r) (vs : v ≠ s) :
      ∃ h : v ∈ R.fVerts, R.IsCUnit ⟨v,h⟩ := by
    have hv := (mem v).mpr ⟨by simp [vr,vs], fun h =>
      nonunit dv ((hA v h).elim (fun e => e.symm ▸ hx) And.left)⟩
    refine ⟨hv,?_⟩
    have hp := pos v hv
    have hc := card_pos.mpr (show (A.filter (M.Y.Adj v)).Nonempty from
      ⟨x,mem_filter.mpr ⟨xa,xv.symm⟩⟩)
    unfold ProperChargedRestriction.IsCUnit
    rw [d]
    dsimp
    change M.demand v = 2 at dv
    split_ifs at hp ⊢ <;> omega
  obtain ⟨ma,ua⟩ := keep a ha xa' rA.ne' as'
  obtain ⟨mb,ub⟩ := keep b hb xb br bs
  have large : 9 ≤ R.fVerts.card := by
    have sub : univ ⊆ R.fVerts ∪ (A ∪ {r,s}) := by
      intro v _
      simp [mem,not_or]
      tauto
    have l := card_le_card sub
    rw [card_univ,Fintype.card_coe] at l
    have := card_union_le R.fVerts (A ∪ {r,s})
    have h := card_union_le A ({r,s} : Finset M.Vert)
    rw [show ({r,s} : Finset M.Vert).card = 2 by simp [rs]] at h
    have := orderSize C h45
    rcases high with ⟨hm,_⟩|⟨iso,_⟩
    · have := mateSize hm
      omega
    have s : univ.filter (M.Y.Adj x) ⊆ outside M x :=
      fun v hv => out.mpr ⟨(mem_filter.mp hv).2,fun u => iso.2 v u (mem_filter.mp hv).2⟩
    have n := card_le_card s
    rw [degAll] at n
    have d := iso.1
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at d
    omega
  have edge := ((excess_thirteen_no_unit_k8_and_edge_charge M R large (by omega)).2 hH).1
    _ _ ua ub ab |>.1
  rw [q] at edge
  have pa := least a (out.mpr ⟨xa',nonunit ha⟩)
  have hpos : 1 ≤ M.load x := by rcases high with ⟨_,g⟩ | ⟨_,g⟩ <;> omega
  simp only [markedQ,noE _ ma,↓reduceIte,card_filter,sum_pair rs,rA.symm] at edge
  split_ifs at edge <;> omega
end

end Owners

namespace TwoLayerCompletion
open Owners
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  (C : TwoLayerCompletion M) {x : M.Vert}

lemma rotStep (hc : C.IsClosedUnit x) (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart)
    (hd : d ∈ C.spokes ℓ x) :
    (C.tri ℓ).map.rot d ∈ C.spokes ℓ x ∧ M.Y.Adj d.snd ((C.tri ℓ).map.rot d).snd := by
  have he : (C.tri ℓ).map.rot d ∈ C.corners ℓ x := by
    rw [← (C.fullOrder hc ℓ).2] at hd
    obtain ⟨e,he,eq⟩ := mem_image.mp hd
    rwa [← eq, Equiv.apply_symm_apply]
  refine ⟨C.cornerSub _ _ he,?_⟩
  have hh := (mem_filter.mp he).2.2.2.1
  rw [C.srcFace] at hh
  change (C.layerGraph ℓ).Adj (C.facePerm ℓ d.symm).snd
    (C.facePerm ℓ (C.facePerm ℓ d.symm)).snd at hh
  rw [C.endFace] at hh
  exact C.subY ℓ hh.symm

private lemma flanks (hc : C.IsClosedUnit x) (ℓ : Fin 2) {v : M.Vert}
    (h : (C.layerGraph ℓ).Adj x v) :
    ∃ a b, a ≠ b ∧ (C.layerGraph ℓ).Adj x a ∧ (C.layerGraph ℓ).Adj x b ∧
      M.Y.Adj v a ∧ M.Y.Adj v b := by
  let d : (C.tri ℓ).graph.Dart := ⟨(x,v), C.layer_le_tri ℓ h⟩
  have hd : d ∈ C.spokes ℓ x := mem_filter.mpr ⟨mem_univ _,rfl,h⟩
  have ho := (mem_filter.mp ((C.fullOrder hc ℓ).1.symm ▸ hd :
    d ∈ C.corners ℓ x)).2.2
  obtain ⟨hn,hb⟩ := C.rotStep hc ℓ d hd
  have ha := ho.2.1
  rw [C.srcFace] at ha
  have ht := ho.2.2
  rw [C.endFace,C.srcFace] at ht
  obtain ⟨_,eq,hn'⟩ := mem_filter.mp hn
  rw [eq] at hn'
  exact ⟨_,_,C.neOpp ℓ d,ht.symm,hn',C.subY ℓ ha,hb⟩

private lemma layerOf {v : M.Vert} (h : M.Y.Adj x v) :
    ∃ ℓ, (C.layerGraph ℓ).Adj x v := by
  rw [← C.layers_sup, sup_adj] at h
  exact h.elim (fun e => ⟨0,e⟩) (fun e => ⟨1,e⟩)

-- If two consecutive doubles can only see each other and z on the
-- link, their entire cyclic order is confined to these three vertices.
private lemma trapped (hc : C.IsClosedUnit x) (ℓ : Fin 2) {w a z : M.Vert}
    (hw : (C.layerGraph ℓ).Adj x w) (ha : (C.layerGraph ℓ).Adj x a)
    (nw : ∀ v, M.Y.Adj x v → M.Y.Adj w v → v = a ∨ v = z)
    (na : ∀ v, M.Y.Adj x v → M.Y.Adj a v → v = w ∨ v = z)
    {v : M.Vert} (hv : (C.layerGraph ℓ).Adj x v) : v = w ∨ v = a ∨ v = z := by
  let T := C.tri ℓ
  let W : T.graph.Dart := ⟨(x,w),C.layer_le_tri _ hw⟩
  let A : T.graph.Dart := ⟨(x,a),C.layer_le_tri _ ha⟩
  have sw : W ∈ C.spokes ℓ x := mem_filter.mpr ⟨mem_univ _,rfl,hw⟩
  have sa : A ∈ C.spokes ℓ x := mem_filter.mpr ⟨mem_univ _,rfl,ha⟩
  have adj (d) (hd : d ∈ C.spokes ℓ x) : M.Y.Adj x d.snd := by
    obtain ⟨_,e,h⟩ := mem_filter.mp hd
    rw [← e]; exact C.subY _ h
  have prev (d) (hd : d ∈ C.spokes ℓ x) :
      ∃ e ∈ C.spokes ℓ x, T.map.rot e = d ∧ M.Y.Adj d.snd e.snd := by
    have h := C.prevSub ℓ x (mem_image_of_mem (C.tri ℓ).map.rot.symm
      ((C.fullOrder hc ℓ).1.symm ▸ hd : d ∈ C.corners ℓ x))
    have hj := (C.rotStep hc ℓ _ h).2
    rw [Equiv.apply_symm_apply] at hj
    exact ⟨_,h,Equiv.apply_symm_apply ..,hj.symm⟩
  have step (d) (hd : d ∈ C.spokes ℓ x) (dz : d.snd = z) :
      (T.map.rot d).snd = w ∨ (T.map.rot d).snd = a := by
    obtain ⟨e,he,ew,we⟩ := prev W sw
    obtain ⟨f,hf,fa,af⟩ := prev A sa
    have eq {i j} (hi : i ∈ C.spokes ℓ x) (hj : j ∈ C.spokes ℓ x) (e : i.snd = j.snd) : i = j :=
      Dart.ext i j (Prod.ext ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm) e)
    rcases nw _ (adj e he) we with ea|ez
    · rcases na _ (adj f hf) af with fw|fz
      · rw [eq he sa ea] at ew
        rw [eq hf sw fw] at fa
        exact (noSwap T A W ew fa).elim
      rw [eq hd hf (dz.trans fz.symm),fa]
      exact .inr rfl
    rw [eq hd he (dz.trans ez.symm),ew]
    exact .inl rfl
  let V' : T.graph.Dart := ⟨(x,v),C.layer_le_tri _ hv⟩
  obtain ⟨n,hn⟩ := (T.map.rot_single_cycle W V' rfl).exists_nat_pow_eq
  have walk (m : ℕ) : let d := (T.map.rot ^ m) W
      d ∈ C.spokes ℓ x ∧ (d.snd = w ∨ d.snd = a ∨ d.snd = z) := by
    induction m with
    | zero => exact ⟨sw,.inl rfl⟩
    | succ m ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      obtain ⟨he,hj⟩ := C.rotStep hc ℓ _ ih.1
      refine ⟨he,?_⟩
      rcases ih.2 with h|h|h
      · rw [h] at hj
        exact .inr (nw _ (adj _ he) hj)
      · rw [h] at hj
        exact (na _ (adj _ he) hj).imp_right Or.inr
      exact (step _ ih.1 h).imp_right Or.inl
  have h := walk n
  rw [hn] at h
  exact h.2

-- A single missing vertex in a cyclic order leaves a connected path.
private lemma sameLayer (hc : C.IsClosedUnit x) (ℓ : Fin 2)
    (trans : ∀ {a b c}, (C.layerGraph ℓ).Adj x b → a ∈ outside M x → b ∈ outside M x → c ∈ outside M x →
      M.Y.Adj a b → M.Y.Adj b c → a ≠ c → M.Y.Adj a c)
    {a b : M.Vert} (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (na : ¬ M.IsUnitVert a) (nb : ¬ M.IsUnitVert b) (ne : a ≠ b) : M.Y.Adj a b := by
  classical
  let T := C.tri ℓ
  let D₀ := C.spokes ℓ x
  let v (u : M.Vert) (h : (C.layerGraph ℓ).Adj x u) : T.graph.Dart :=
    ⟨(x,u), C.layer_le_tri ℓ h⟩
  have vm (u) (h) : v u h ∈ D₀ := mem_filter.mpr ⟨mem_univ _,rfl,h⟩
  have src (d) (hd : d ∈ D₀) : d.fst = x := (mem_filter.mp hd).2.1
  have lay (d) (hd : d ∈ D₀) : (C.layerGraph ℓ).Adj x d.snd := by
    rw [← src d hd]; exact (mem_filter.mp hd).2.2
  have adj (d) (hd : d ∈ D₀) := C.subY ℓ (lay d hd)
  obtain ⟨d,hd,nd,reset⟩ : ∃ d ∈ D₀, ¬ M.IsUnitVert d.snd ∧
      ∀ e ∈ D₀, M.IsUnitVert e.snd → T.map.rot e = d := by
    by_cases h : ∃ e ∈ D₀, M.IsUnitVert e.snd
    · obtain ⟨e,he,ue⟩ := h
      obtain ⟨hm,hj⟩ := C.rotStep hc ℓ e he
      refine ⟨_,hm,fun u => hj.ne (unitUnique hc.1 ue u (adj _ he) (adj _ hm)),?_⟩
      intro f hf uf
      exact congrArg T.map.rot (Dart.ext _ _ (Prod.ext ((src _ hf).trans (src _ he).symm)
        (unitUnique hc.1 uf ue (adj _ hf) (adj _ he))))
    exact ⟨_,vm a ha,na,fun e he u => (h ⟨e,he,u⟩).elim⟩
  have od := out.mpr ⟨adj _ hd,nd⟩
  have visit (n : ℕ) :
      let e := (T.map.rot ^ n) d
      e ∈ D₀ ∧ (¬ M.IsUnitVert e.snd → d.snd = e.snd ∨ M.Y.Adj d.snd e.snd) := by
    induction n with
    | zero => exact ⟨hd,fun _ => Or.inl rfl⟩
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      let e := (T.map.rot ^ n) d
      obtain ⟨hm,hj⟩ := C.rotStep hc ℓ e ih.1
      refine ⟨hm,fun hn => ?_⟩
      by_cases hu : M.IsUnitVert e.snd
      · exact Or.inl (congrArg (fun w : T.graph.Dart => w.snd) (reset e ih.1 hu).symm)
      rcases ih.2 hu with eq | h
      · exact Or.inr (eq.symm ▸ hj)
      exact or_iff_not_imp_left.mpr (trans (lay e ih.1) od (out.mpr ⟨adj e ih.1,hu⟩)
        (out.mpr ⟨adj _ hm,hn⟩) h hj)
  have reach (u) (h : (C.layerGraph ℓ).Adj x u) (nu : ¬ M.IsUnitVert u) :
      d.snd = u ∨ M.Y.Adj d.snd u := by
    obtain ⟨n,hn⟩ := (T.map.rot_single_cycle d (v u h) (src _ hd)).exists_nat_pow_eq
    have hv := visit n
    rw [hn] at hv
    exact hv.2 nu
  rcases reach a ha na with e|e
  · exact e ▸ (reach b hb nb).resolve_left (fun h => ne (e.symm.trans h))
  rcases reach b hb nb with f|f
  · exact f ▸ e.symm
  exact trans (lay d hd) (out.mpr ⟨C.subY _ ha,na⟩) od (out.mpr ⟨C.subY _ hb,nb⟩) e.symm f ne

end TwoLayerCompletion
namespace Owners

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert}

-- A positive mated load and an isolated local minimum of at least three
-- give the same obstruction. The nonunit part of each link lies in a clique,
-- but the two links together contain at least three doubles and no double edge.
private lemma tooHeavy (C : TwoLayerCompletion M) (hc : C.IsClosedUnit x)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    (high : Heavy M x) (least : ∀ v ∈ outside M x, M.load x ≤ M.load v) : False := by
  classical
  have notCl : ¬ M.Y.IsClique (outside M x : Set M.Vert) := by
    rcases high with ⟨hm,_⟩ | ⟨hi,g⟩
    · have h := mateSize hm
      exact fun cl => by have := smallClique M _ cl; omega
    have eq : outside M x = univ.filter (M.Y.Adj x) := by
      ext u
      rw [out,mem_filter]
      exact ⟨fun h => ⟨mem_univ _,h.1⟩,fun h => ⟨h.2,fun a => hi.2 u a h.2⟩⟩
    intro cl
    apply closedNotClique M x hi.1 (fun v hv => least v (out.mpr ⟨hv,fun h => hi.2 v h hv⟩))
      (insert x (outside M x)) (by simp [eq])
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exact (ne rfl).elim
    · exact (out.mp hv).1
    · exact (out.mp hu).1.symm
    · exact cl hu hv ne
  have big : 8 ≤ (outside M x).card := by
    obtain ⟨r,hr,t,ht,rt,hn⟩ : ∃ r ∈ outside M x, ∃ t ∈ outside M x, r ≠ t ∧ ¬ M.Y.Adj r t := by
      by_contra! h
      exact notCl (fun {u} hu {v} hv ne => h u hu v hv ne)
    have l := (heavyMarks C hc.1 h45 high least hr ht rt hn {x} (by simp) (by simp)
      (by simpa using And.intro (out.mp hr).1.symm (out.mp ht).1.symm)).1
    rcases high with ⟨hm,_⟩|⟨iso,_⟩
    · exact le_trans (by decide) (mateSize hm)
    have s : univ.filter (M.Y.Adj x) ⊆ outside M x :=
      fun v hv => out.mpr ⟨(mem_filter.mp hv).2,fun u => iso.2 v u (mem_filter.mp hv).2⟩
    refine le_trans ?_ (card_le_card s)
    rw [degAll]
    have d := iso.1
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at d
    omega
  have trans {a b c} (ha : a ∈ outside M x) (hb : b ∈ outside M x) (hc' : c ∈ outside M x)
      (ab : M.Y.Adj a b) (bc : M.Y.Adj b c) (ne : a ≠ c) : M.Y.Adj a c := by
    by_contra hn
    have xb := (out.mp hb).1
    have h := (heavyMarks C hc.1 h45 high least ha hc' ne hn {x,b}
      (by simp) (by simp [xb]) (by
        intro v hv
        simp at hv
        rcases hv with rfl|rfl
        · exact ⟨(out.mp ha).1.symm,(out.mp hc').1.symm⟩
        · exact ⟨ab,bc.symm⟩)).2.1 b (by simp)
    exact (out.mp hb).2 (h.resolve_left xb.ne')
  let W := M.doubles.filter (M.Y.Adj x)
  have info (v) (hv : v ∈ W) : M.IsDoubleVert v ∧ M.Y.Adj x v :=
    ⟨(mem_filter.mp (mem_filter.mp hv).1).2,(mem_filter.mp hv).2⟩
  have indep (a) (ma : a ∈ W) (b) (mb : b ∈ W) (ab : M.Y.Adj a b) : False := by
    obtain ⟨da,xa⟩ := info a ma
    obtain ⟨db,xb⟩ := info b mb
    have oa := out.mpr ⟨xa,nonunit da⟩
    have ob := out.mpr ⟨xb,nonunit db⟩
    obtain ⟨ℓ,hℓ⟩ := C.layerOf xa
    obtain ⟨i,j,ij,xi,xj,ai,aj⟩ := C.flanks hc ℓ hℓ
    obtain ⟨r,xr,ar,br⟩ : ∃ r, M.Y.Adj x r ∧ M.Y.Adj a r ∧ b ≠ r := by
      by_cases e : b = i
      · exact ⟨j,C.subY _ xj,aj,e.symm ▸ ij⟩
      exact ⟨i,C.subY _ xi,ai,e⟩
    have or' : r ∈ outside M x := out.mpr ⟨xr,fun ur =>
      ((short_clique_boundary M).2 x r hc.1 ur xr).1 a da ⟨xa,ar.symm⟩⟩
    have rb := trans or' oa ob ar.symm ab br.symm
    obtain ⟨s,hs,rs,hn⟩ : ∃ s ∈ outside M x, r ≠ s ∧ ¬ M.Y.Adj r s := by
      by_contra! h
      apply notCl
      intro u hu v hv ne
      by_cases e : r = u
      · exact e ▸ h v hv (e.symm ▸ ne)
      by_cases f : r = v
      · exact f ▸ (h u hu e).symm
      exact trans hu or' hv (h u hu e).symm (h v hv f) ne
    exact (heavyMarks C hc.1 h45 high least or' hs rs hn {x} (by simp) (by simp)
      (by simpa using And.intro xr.symm (out.mp hs).1.symm)).2.2 a b da db xa xb ab ar.symm
      (fun e => hn (e ▸ ar.symm)) br (fun e => hn (e ▸ rb))
  have bound (ℓ : Fin 2) : (W.filter ((C.layerGraph ℓ).Adj x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ma,xa⟩ := mem_filter.mp ha
    obtain ⟨mb,xb⟩ := mem_filter.mp hb
    by_contra ne
    exact indep a ma b mb (C.sameLayer hc ℓ (fun _ => trans) xa xb
      (nonunit (info a ma).1) (nonunit (info b mb).1) ne)
  have sub : W ⊆ W.filter ((C.layerGraph 0).Adj x) ∪ W.filter ((C.layerGraph 1).Adj x) := by
    intro a ha
    have h := (info a ha).2
    rw [← C.layers_sup,sup_adj] at h
    simpa [ha] using h
  have count := (card_le_card sub).trans (card_union_le ..)
  have n : (outside M x).card ≤ W.card + 5 := manyDoubles h45
  have := bound 0
  have := bound 1
  omega

private lemma mateZero (C : TwoLayerCompletion M) (hc : C.IsClosedUnit x) (hm : M.IsMatedUnit x)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ)) : M.load x = 0 := by
  obtain ⟨y,hy,xy⟩ := hm.2
  have := ((unit_edge_loads_le_one M).1 x y hm.1 hy xy).1
  by_contra hn
  have g : M.load x = 1 := by omega
  apply tooHeavy C hc h45 (.inl ⟨hm,g⟩)
  intro v hv
  rw [g]
  exact ((short_clique_boundary M).2 x y hm.1 hy xy).2 g v
    (fun e => (out.mp hv).2 (e.symm ▸ hy)) (out.mp hv).1

private lemma bothLayers (C : TwoLayerCompletion M) (hc : C.IsClosedUnit x)
    (hi : M.IsIsolatedUnit x) (least : ∀ v, M.Y.Adj x v → M.load x ≤ M.load v)
    (g : 2 ≤ M.load x) (ℓ : Fin 2) : ∃ z ∈ M.centers, (C.layerGraph ℓ).Adj x z := by
  classical
  by_contra! h
  have allD (v) (hv : (C.layerGraph ℓ).Adj x v) : M.IsDoubleVert v := by
    have nu : M.demand v ≠ 1 := fun e => hi.2 v e (C.subY _ hv)
    have nc : ¬ 3 ≤ M.demand v := fun e => h v (mem_filter.mpr ⟨mem_univ _,e⟩) hv
    have := ((bounds M).2.2 v).1
    unfold LoadedMinFailure.IsDoubleVert
    omega
  have hpos : 0 < deg (C.layerGraph ℓ) x := by
    fin_cases ℓ
    · exact hc.2.2.1
    · exact hc.2.2.2
  rw [← degAll] at hpos
  obtain ⟨v,hv⟩ := card_pos.mp hpos
  have xv := (mem_filter.mp hv).2
  obtain ⟨a,b,ne,xa,xb,va,vb⟩ := C.flanks hc ℓ xv
  have hcard := local_min_load_two_double_matching M x hi g least v (allD _ xv) (C.subY _ xv)
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at hcard
  exact ne (congrArg Subtype.val (hcard.elim ⟨a,allD _ xa,C.subY _ xa,va⟩
    ⟨b,allD _ xb,C.subY _ xb,vb⟩))
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert}

variable (M) in
private lemma liftPot (R : ProperChargedRestriction M) (F : Finset M.Vert) (sub : F ⊆ R.fVerts)
    (c : M.Vert → ℤ) (hc : ∀ v : R.FVert, R.cDemand v = c v.val) :
    let U := Finset.univ.filter (fun v : R.FVert => v.val ∈ F)
    U.card = F.card ∧ R.piPot U =
      4 * (F.card : ℤ) + (∑ v ∈ F, c v) - (inducedEdges M.Y F : ℤ) := by
  classical
  intro U
  let g : R.FVert ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
  have m : U.map g = F := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
      exact (Finset.mem_filter.mp hv).2
    · intro hw
      exact Finset.mem_map.mpr ⟨⟨w,sub hw⟩,by simp [U,hw],rfl⟩
  have cu : U.card = F.card := by rw [← m,Finset.card_map]
  have edge : inducedEdges R.F U = inducedEdges M.Y F := by
    have e := doubleEdges M.Y F
    rw [← m,Finset.sum_map] at e
    have hh (w : R.FVert) : ((U.map g).filter (M.Y.Adj (g w))).card =
        (U.filter (R.F.Adj w)).card := by
      rw [Finset.filter_map,Finset.card_map]
      rfl
    simp_rw [hh] at e
    rw [m,← doubleEdges] at e
    omega
  refine ⟨cu,?_⟩
  rw [ProperChargedRestriction.piPot,cu,edge]
  simp_rw [hc]
  rw [← m, Finset.sum_map]
  rfl

private lemma mateResidual {r t y : M.Vert} (hx : M.IsUnitVert x)
    (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) (xr : M.Y.Adj x r) (xt : M.Y.Adj x t)
    (nr : ¬ M.IsUnitVert r) (nt : ¬ M.IsUnitVert t) :
    ∃ R : ProperChargedRestriction M,
      (∀ v, v ∈ R.fVerts ↔ v ≠ x ∧ v ≠ y ∧ v ≠ r ∧ v ≠ t) ∧
      (∀ a b c : R.FVert, R.IsCUnit a → R.IsCUnit b → R.IsCUnit c →
        IsInducedPath R.F [a,b,c] → ¬ M.Y.Adj r a.val ∧ ¬ M.Y.Adj r b.val) ∧
      (∀ v : R.FVert, R.cDemand v = M.demand v.val -
        (if M.Y.Adj x v.val then 1 else 0) - if M.Y.Adj y v.val then 1 else 0) := by
  classical
  obtain ⟨R,_,_,hi,m,q,_⟩ :=
    matched_unit_pair_path_endpoints_zero M x y r t hx hy xy nr nt rt nrt xr xt
  refine ⟨R,m,?_,fun v => ?_⟩
  · intro a b c ha hb hc hp
    have sub : univ ⊆ R.fVerts ∪ ({x,y,r,t} : Finset M.Vert) := by
      intro v _
      simp [m]
      tauto
    have l := (card_le_card sub).trans (card_union_le ..)
    rw [card_univ,Fintype.card_coe] at l
    have h4 : ({x,y,r,t} : Finset M.Vert).card ≤ 4 := by
      exact (card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))))
    have := (bounds M).1
    obtain ⟨za,zb,_⟩ :=
      (three_unit_path_charge_thresholds M R (by omega) a b c ha hb hc hp).1 hi
    rw [q] at za zb
    exact ⟨fun ra => by rw [ite_eq_left ra] at za; omega,
      fun rb => by rw [ite_eq_left rb] at zb; omega⟩
  have eq := outsideDegree M R.fVerts {x,y,r,t} (by simp [m,not_or]) v
  have yr : y ≠ r := fun e => nr (e ▸ hy)
  have yt : y ≠ t := fun e => nt (e ▸ hy)
  rw [card_filter, sum_insert (by simp [xy.ne,xr.ne,xt.ne]), sum_insert (by simp [yr,yt]),
    sum_pair rt, adj_comm (u := v.val) (v := x), adj_comm (u := v.val) (v := y),
    adj_comm (u := v.val) (v := r), adj_comm (u := v.val) (v := t)] at eq
  change deg R.F v + _ = _ at eq
  unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
  rw [q]
  by_cases e : M.Y.Adj x v.val <;> by_cases f : M.Y.Adj y v.val <;>
    simp only [e,f,↓reduceIte] at eq ⊢ <;> omega

-- Removing the unit edge contributes nine to the potential. Two further
-- vertices in the residual restriction contribute at least nine more.
private lemma mateFloor {r t y : M.Vert} (hx : M.IsUnitVert x)
    (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) (xr : M.Y.Adj x r) (xt : M.Y.Adj x t)
    (nr : ¬ M.IsUnitVert r) (nt : ¬ M.IsUnitVert t)
    (A : Finset M.Vert) (xa : x ∈ A) (ya : y ∈ A) (ra : r ∉ A) (ta : t ∉ A)
    (sz : 4 ≤ A.card) : 18 ≤ M.potential A := by
  classical
  obtain ⟨R,m,_,d⟩ := mateResidual hx hy xy rt nrt xr xt nr nt
  let S := A.erase x
  let F := S.erase y
  have sub : F ⊆ R.fVerts := by
    intro v hv
    simp only [F,S,mem_erase] at hv
    exact (m v).mpr ⟨hv.2.1,hv.1,fun e => ra (e ▸ hv.2.2),fun e => ta (e ▸ hv.2.2)⟩
  let U := univ.filter (fun v : R.FVert => v.val ∈ F)
  obtain ⟨cs,he⟩ := liftPot M R F sub (fun v => M.demand v -
    (if M.Y.Adj x v then 1 else 0) - if M.Y.Adj y v then 1 else 0) d
  change U.card = _ at cs
  change R.piPot U = _ at he
  have eq (z : M.Vert) : (∑ v ∈ F, (if M.Y.Adj z v then (1 : ℤ) else 0)) =
      (F.filter (M.Y.Adj z)).card := by rw [Finset.sum_boole]
  rw [sum_sub_distrib,sum_sub_distrib,eq,eq] at he
  have fl := ((master_charged_restriction_floor M).2 R).2.1 U
  have step := potInsert M x S (by simp [S])
  rw [show insert x S = A from insert_erase xa,show M.demand x = 1 from hx] at step
  have ss : S.card = A.card - 1 := card_erase_of_mem xa
  have ny : y ∉ F := by simp [F]
  have ys : y ∈ S := mem_erase.mpr ⟨xy.ne',ya⟩
  have fs : insert y F = S := insert_erase ys
  have cf : F.card = S.card - 1 := card_erase_of_mem ys
  have p := potInsert M y F ny
  rw [fs,show M.demand y = 1 from hy] at p
  have q : (S.filter (M.Y.Adj x)).card = (F.filter (M.Y.Adj x)).card + 1 := by
    rw [← fs,filter_insert,ite_eq_left xy,card_insert_of_notMem (by simp [ny])]
  unfold LoadedMinFailure.potential at p step ⊢
  have := fl.2.1
  have := fl.2.2.1
  omega

-- Successive constants at s and t make the clique {x,j} exempt at r.
-- After releasing the mate and j, k releases too, either as a unit
-- adjacent to j or as a double adjacent to both j and x.
private lemma mateExterior (hm : M.IsMatedUnit x) {r j k s t : M.Vert}
    (nr : ¬ M.IsUnitVert r) (dj : M.IsDoubleVert j)
    (dk : M.IsUnitVert k ∨ M.IsDoubleVert k ∧ M.Y.Adj x k)
    (nt : ¬ M.IsUnitVert t) (xr : M.Y.Adj x r) (xj : M.Y.Adj x j) (xk : x ≠ k)
    (xt : M.Y.Adj x t) (rj : M.Y.Adj r j) (rk : r ≠ k) (jk : M.Y.Adj j k)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) (jt : j ≠ t) (kt : k ≠ t)
    (hs : ¬ M.Y.Adj x s) (sj : M.Y.Adj s j) (rs : r ≠ s)
    (ks : k ≠ s) (zr : M.load r = 0) : M.Y.Adj r s := by
  classical
  by_contra nrs
  obtain ⟨hx,y,hy,xy⟩ := hm
  have st : s ≠ t := fun e => hs (e.symm ▸ xt)
  let B : Finset M.Vert := {r,s,t}
  let E : Finset M.Vert := {x,j}
  have fst := markStep M {t} ∅ s (by simp [st]) (by simp) (firstMark M t) (by simp) (by simp)
  have hf : failed M (univ \ B) (markedQ M B E) := by
    apply markStep M {s,t} E r (by simp [rs,rt]) (by simp [st]) fst (by simp [E,xj])
    intro w hw
    have zero : markedQ M {s,t} ∅ r = 0 := by
      simp [markedQ,card_filter,-sum_boole,st,zr,nrs,nrt]
    rw [zero]
    simp [E] at hw
    rcases hw with rfl|rfl
    · exact ⟨xr.symm,by simp [markedQ,card_filter,-sum_boole,st,xt,hs]⟩
    · exact ⟨rj,by simp [markedQ,card_filter,-sum_boole,st,sj.symm]⟩
  obtain ⟨R,A,m,off,_,_,d,lo,_,hi⟩ := markedCore M B E (by simp [B])
    (by simp [B,rs,rt,st]) hf (by
      intro v hv
      refine ⟨r,by simp [B],?_⟩
      simp [E] at hv
      rcases hv with rfl|rfl <;> first | exact xr | exact rj.symm)
  have xs' : x ≠ s := by
    intro e
    exact nrs (e ▸ xr.symm)
  have js : j ≠ s := sj.ne'
  obtain ⟨xa,ja,ka,c⟩ := releaseThree M x j k hx dj dk xj xk jk R A B E m d
    (by simp [B,xr.ne,xs',xt.ne]) (by simp [B,rj.ne',js,jt])
    (by simp [B,rk.symm,ks,kt]) (by simp [E]) (by simp [E])
  have yr : y ≠ r := fun e => nr (e ▸ hy)
  have yt : y ≠ t := fun e => nt (e ▸ hy)
  have ys : y ≠ s := fun e => hs (e ▸ xy)
  have ya : y ∈ A := by
    by_contra hn
    let v : R.FVert := ⟨y,(m y).mpr ⟨by simp [B,yr,ys,yt],hn⟩⟩
    have h := le_trans (R.pos_demands v) (d v).le
    have hc := card_pos.mpr (show (A.filter (M.Y.Adj y)).Nonempty from
      ⟨x,mem_filter.mpr ⟨xa,xy.symm⟩⟩)
    simp only [v,show M.demand y = 1 from hy] at h
    have he : 1 ≤ 1 - ((A.filter (M.Y.Adj y)).card : ℤ) - if y ∈ E then 1 else 0 := h
    split at he <;> omega
  have sub : ({x,y,j,k} : Finset M.Vert) ⊆ A :=
    insert_subset xa (insert_subset ya (insert_subset ja (singleton_subset_iff.mpr ka)))
  have yj : y ≠ j := fun e => nonunit dj (e ▸ hy)
  have yk : y ≠ k := by
    intro e
    exact ((short_clique_boundary M).2 x y hx hy xy).1 j dj ⟨xj,e.symm ▸ jk.symm⟩
  have sz := card_le_card sub
  rw [show ({x,y,j,k} : Finset M.Vert).card = 4 by simp [xy.ne,xj.ne,xk,yj,yk,jk.ne]] at sz
  have := mateFloor hx hy xy rt nrt xr xt (nr) (nt) A xa ya
    (fun h => off _ h (by simp [B])) (fun h => off _ h (by simp [B])) sz
  rw [show B.card = 3 by simp [B,rs,rt,st]] at hi
  rw [show B = {r,s,t} from rfl,sum_insert (by simp [rs,rt]),sum_pair st] at hi
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert}

private lemma pathThree {W : Type*} {G : SimpleGraph W} {a b c : W}
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c) (miss : ¬ G.Adj a c) :
    IsInducedPath G [a,b,c] := by
  refine ⟨by simp [ab.ne,bc.ne,ac],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ab,bc,ab.symm,bc.symm,miss,mt Adj.symm miss]

private lemma sharedPath (hm : M.IsMatedUnit x) {w a r t : M.Vert}
    (dw : M.IsDoubleVert w) (da : M.IsDoubleVert a)
    (xw : M.Y.Adj x w) (xa : M.Y.Adj x a) (wa : M.Y.Adj w a)
    (hr : r ∈ outside M x) (ht : t ∈ outside M x)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) (wr : w ≠ r) (wt : w ≠ t)
    (ar : a ≠ r) (at' : a ≠ t)
    {u : M.Vert} (hu : M.IsUnitVert u) (wu : M.Y.Adj w u) (ux : u ≠ x) :
    ¬ M.Y.Adj r a := by
  classical
  obtain ⟨hx,y,hy,xy⟩ := hm
  obtain ⟨xr,nr⟩ := out.mp hr
  obtain ⟨xt,nt⟩ := out.mp ht
  have ny (v) (dv : M.IsDoubleVert v) (xv : M.Y.Adj x v) : ¬ M.Y.Adj y v :=
    fun yv => ((short_clique_boundary M).2 x y hx hy xy).1 v dv ⟨xv,yv⟩
  have uy : u ≠ y := fun e => ny w dw xw (e ▸ wu.symm)
  have nxu : ¬ M.Y.Adj x u := fun h => uy (unitUnique hx hu hy h xy)
  have nyu : ¬ M.Y.Adj y u := fun h => ux (unitUnique hy hu hx h xy.symm)
  have au : ¬ M.Y.Adj a u := by
    intro h
    have e := common_double_clique_lt_demand_sum M x u (Ne.symm ux) nxu {w,a} (by
      intro v hv
      simp at hv
      rcases hv with rfl|rfl
      · exact ⟨dw,xw,wu.symm⟩
      · exact ⟨da,xa,h.symm⟩) (by simp [wa])
    simp [wa.ne,show M.demand x = 1 from hx,show M.demand u = 1 from hu] at e
  obtain ⟨R,m,zero,d⟩ := mateResidual hx hy xy rt nrt xr xt nr nt
  have keep (v) (dv : M.IsDoubleVert v) (xv : M.Y.Adj x v) (vr : v ≠ r) (vt : v ≠ t) :
      ∃ h : v ∈ R.fVerts, R.IsCUnit ⟨v,h⟩ := by
    refine ⟨(m v).mpr ⟨xv.ne',fun e => nonunit dv (e.symm ▸ hy),vr,vt⟩,?_⟩
    unfold ProperChargedRestriction.IsCUnit
    rw [d]
    simp [xv,ny v dv xv,show M.demand v = 2 from dv]
  obtain ⟨ma,ca⟩ := keep a da xa ar at'
  obtain ⟨mw,cw⟩ := keep w dw xw wr wt
  have mu := (m u).mpr ⟨ux,uy,fun e => nr (e ▸ hu),fun e => nt (e ▸ hu)⟩
  have cu : R.IsCUnit ⟨u,mu⟩ := by
    unfold ProperChargedRestriction.IsCUnit
    rw [d]
    simp [nxu,nyu,show M.demand u = 1 from hu]
  exact (zero _ _ _ ca cw cu (pathThree wa.symm wu
    (fun e => nonunit da ((show u = a from (congrArg Subtype.val e).symm) ▸ hu)) au)).1

-- Mark a common neighbor of the double pair and a nonneighbor of that mark.
-- A second unit at w would give an induced path with a charged endpoint.
lemma privatePair (hm : M.IsMatedUnit x) {w a r t : M.Vert}
    (dw : M.IsDoubleVert w) (da : M.IsDoubleVert a)
    (xw : M.Y.Adj x w) (xa : M.Y.Adj x a) (wa : M.Y.Adj w a)
    (hr : r ∈ outside M x) (ht : t ∈ outside M x)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) (rw : M.Y.Adj r w) (ra : M.Y.Adj r a) :
    M.IsPrivateTo w x := by
  intro u hu
  refine ⟨fun wu => ?_,fun e => e.symm ▸ xw.symm⟩
  by_contra ux
  exact (sharedPath hm dw da xw xa wa hr ht rt nrt rw.ne' (fun e => nrt (e ▸ rw))
    ra.ne' (fun e => nrt (e ▸ ra)) hu wu ux) ra

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert}

-- At a mated unit, the neighbors common to x and a double w form a clique.
lemma commonClique (hm : M.IsMatedUnit x) {w : M.Vert}
    (hw : M.IsDoubleVert w) (xw : M.Y.Adj x w) :
    M.Y.IsClique {v | M.Y.Adj x v ∧ M.Y.Adj w v} := by
  intro a ha b hb ne
  by_contra hn
  have iso := (master_nonedge_merger_suppression M x w a b ∅ hm.1 hw xw ne hn
    ha.1 hb.1 ha.2 hb.2 (by simp) (by simp)).1
  obtain ⟨y,hy,xy⟩ := hm.2
  exact iso.2 y hy xy

private lemma mateMatching (hm : M.IsMatedUnit x)
    (free : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert))
    {w : M.Vert} (hw : M.IsDoubleVert w) (xw : M.Y.Adj x w) :
    Nat.card {v : M.Vert // M.IsDoubleVert v ∧ M.Y.Adj x v ∧ M.Y.Adj w v} ≤ 1 := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton]
  constructor
  rintro ⟨a,da,xa,wa⟩ ⟨b,db,xb,wb⟩
  apply Subtype.ext
  change a = b
  by_contra ne
  have ab := commonClique hm hw xw ⟨xa,wa⟩ ⟨xb,wb⟩ ne
  apply free
  refine ⟨{w,a,b}, by simp [wa.ne,wb.ne,ne],?_,?_⟩
  · intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl <;> exact ⟨by assumption,by assumption⟩
  · simp [wa,wb,ab]

-- Step 2. If the pair has a nonprivate member, each touching
-- center is adjacent to every other vertex of the nonunit neighborhood.
private lemma universalOfSharedPair (hm : M.IsMatedUnit x) {w a : M.Vert}
    (hw : M.IsDoubleVert w) (xw : M.Y.Adj x w) (shared : ¬ M.IsPrivateTo w x)
    (da : M.IsDoubleVert a) (xa : M.Y.Adj x a) (wa : M.Y.Adj w a)
    (r : M.Vert) (cr : M.IsCenterVert r) (xr : M.Y.Adj x r)
    (touch : M.Y.Adj r w ∨ M.Y.Adj r a) :
    ∀ t ∈ outside M x, r ≠ t → M.Y.Adj r t := by
  have nr : ¬ M.IsUnitVert r := by
    unfold LoadedMinFailure.IsCenterVert at cr
    unfold LoadedMinFailure.IsUnitVert
    omega
  have diff (v) (dv : M.IsDoubleVert v) : r ≠ v := by
    rintro rfl
    unfold LoadedMinFailure.IsCenterVert at cr
    unfold LoadedMinFailure.IsDoubleVert at dv
    omega
  have both : M.Y.Adj r w ∧ M.Y.Adj r a := by
    rcases touch with h|h
    · exact ⟨h,commonClique hm hw xw ⟨xr,h.symm⟩ ⟨xa,wa⟩ (diff a da)⟩
    exact ⟨commonClique hm da xa ⟨xr,h.symm⟩ ⟨xw,wa.symm⟩ (diff w hw),h⟩
  intro t ht rt
  by_contra miss
  exact shared (privatePair hm hw da xw xa wa (out.mpr ⟨xr,nr⟩) ht rt miss both.1 both.2)
private lemma pathFloor (R : ProperChargedRestriction M) (a w u : R.FVert)
    (ca : R.IsCUnit a) (cw : R.IsCUnit w) (cu : R.IsCUnit u)
    (wa : R.F.Adj w a) (wu : R.F.Adj w u) (au : a ≠ u) (miss : ¬ R.F.Adj a u) :
    13 ≤ R.H := by
  classical
  let K : Finset R.FVert := {w,a}
  have eq : (K : Set R.FVert) = {w,a} := by ext; simp [K]
  have floor (S) (hs : K ⊆ S) : 9 ≤ R.piPot S := by
    have sz := card_le_card hs
    rw [show K.card = 2 by simp [K,wa.ne]] at sz
    obtain ⟨_,two,three,_⟩ := ((master_charged_restriction_floor M).2 R).2.1 S
    omega
  rw [hPot]
  refine (residual_unit_leaf_potential M).1 R K 9 u w (by simp [K])
    (by rw [eq]; exact induce_pair_connected_of_adj wa) ?_ (floor _ Subset.rfl) floor
    (by simp [K,wu.ne',au.symm]) (by simp [K]) cu ?_ univ (subset_univ _) (mem_univ _)
  · intro v hv
    simp [K] at hv
    rcases hv with rfl|rfl <;> assumption
  · intro v hv
    simp [K] at hv
    rcases hv with rfl|rfl
    · simp [wu.symm]
    simp [mt Adj.symm miss,wa.ne']

-- Merge nonadjacent marks at a mated unit. Both original units drop
-- out, and each further exemption lowers the available excess by one.
set_option maxHeartbeats 600000 in
lemma exemptUnits (hm : M.IsMatedUnit x) {r t : M.Vert}
    (hr : r ∈ outside M x) (ht : t ∈ outside M x)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t)
    (E : Finset M.Vert) (xe : x ∈ E) (cl : M.Y.IsClique E)
    (see : ∀ v ∈ E, M.Y.Adj r v ∧ M.Y.Adj t v)
    (non : ∀ v ∈ E, v ≠ x → ¬ M.IsUnitVert v) :
    ∃ R : ProperChargedRestriction M,
      R.H + M.load r + M.load t + E.card ≤ 15 ∧
      M.verts.card ≤ R.fVerts.card + 4 ∧
      (∀ v : R.FVert, R.charge v = markedQ M {r,t} E v.val) ∧
      (∀ v, M.IsDoubleVert v → M.Y.Adj x v → v ≠ r → v ≠ t →
        ∃ h : v ∈ R.fVerts, R.IsCUnit ⟨v,h⟩) ∧
      (∀ v, M.IsUnitVert v → v ≠ x → ¬ M.Y.Adj x v →
        ∃ h : v ∈ R.fVerts, R.IsCUnit ⟨v,h⟩) := by
  classical
  obtain ⟨hx,y,hy,xy⟩ := hm
  obtain ⟨xr,nr⟩ := out.mp hr
  obtain ⟨xt,nt⟩ := out.mp ht
  obtain ⟨R,A,mem,off,q,_,d,lo,_,hi⟩ := markedCore M {r,t} E (by simp)
    (by simp [rt]) (mergeFail M r t E rt nrt see cl)
    (fun v hv => ⟨r,by simp,(see _ hv).1.symm⟩)
  rw [card_insert_of_notMem (by simp [rt]),card_singleton,sum_pair rt] at hi
  have pos (v) (h : v ∈ R.fVerts) :
      1 ≤ M.demand v - (A.filter (M.Y.Adj v)).card - if v ∈ E then 1 else 0 :=
    le_trans (R.pos_demands ⟨v,h⟩) (d ⟨v,h⟩).le
  have inX : x ∈ A := by
    by_contra h
    have := pos x ((mem _).mpr ⟨by simp [xr.ne,xt.ne],h⟩)
    rw [ite_eq_left xe, show M.demand x = 1 from hx] at this
    omega
  have mate (y) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y) : y ∈ A := by
    by_contra h
    have hp := pos y ((mem _).mpr ⟨by
      simp [show y ≠ r from fun e => nr (e ▸ hy),show y ≠ t from fun e => nt (e ▸ hy)],h⟩)
    have hc := card_pos.mpr (show (A.filter (M.Y.Adj y)).Nonempty from
      ⟨x,mem_filter.mpr ⟨inX,xy.symm⟩⟩)
    rw [show M.demand y = 1 from hy] at hp
    split at hp <;> omega
  have ra : r ∉ A := fun h => off _ h (by simp)
  have ya := mate y hy xy
  obtain ⟨floor,large⟩ := ordinaryFloor M A r ra (one_lt_card.mpr ⟨x,inX,y,ya,xy.ne⟩)
  have eq : A = {x,y} := (eq_of_subset_of_card_le
    (insert_subset inX (singleton_subset_iff.mpr ya)) (by simp [xy.ne]; omega)).symm
  have kept (v) (nv : ¬ M.IsUnitVert v) (vr : v ≠ r) (vt : v ≠ t) : v ∈ R.fVerts :=
    (mem _).mpr ⟨by simp [vr,vt],by simp [eq,show v ≠ x from fun e => nv (e.symm ▸ hx),
      show v ≠ y from fun e => nv (e.symm ▸ hy)]⟩
  have sub : E.erase x ⊆ R.fVerts.filter (· ∈ E) := by
    intro v hv
    obtain ⟨vx,ve⟩ := mem_erase.mp hv
    exact mem_filter.mpr ⟨kept v (non v ve vx) (see v ve).1.ne' (see v ve).2.ne',ve⟩
  have count := card_le_card sub
  rw [card_erase_of_mem xe] at count
  have size : M.verts.card ≤ R.fVerts.card + 4 := by
    have cover : univ ⊆ R.fVerts ∪ (A ∪ {r,t}) := by
      intro v _
      simp [mem,not_or]
      tauto
    have l := (card_le_card cover).trans (card_union_le ..)
    rw [card_univ,Fintype.card_coe] at l
    have h := card_union_le A ({r,t} : Finset M.Vert)
    have := card_le_two (a := r) (b := t)
    omega
  have keep (v) (dv : M.IsDoubleVert v) (xv : M.Y.Adj x v) (vr : v ≠ r) (vs : v ≠ t) :
      ∃ h : v ∈ R.fVerts, R.IsCUnit ⟨v,h⟩ := by
    have hv := kept v (nonunit dv) vr vs
    refine ⟨hv,?_⟩
    have hp := pos v hv
    have hc := card_pos.mpr (show (A.filter (M.Y.Adj v)).Nonempty from
      ⟨x,mem_filter.mpr ⟨inX,xv.symm⟩⟩)
    unfold ProperChargedRestriction.IsCUnit
    rw [d]
    dsimp
    change M.demand v = 2 at dv
    split_ifs at hp ⊢ <;> omega
  have other (v) (uv : M.IsUnitVert v) (vx : v ≠ x) (xv : ¬ M.Y.Adj x v) :
      ∃ h : v ∈ R.fVerts, R.IsCUnit ⟨v,h⟩ := by
    have vy : v ≠ y := fun e => xv (e.symm ▸ xy)
    have mv := (mem v).mpr ⟨by simp [show v ≠ r from fun e => nr (e ▸ uv),
      show v ≠ t from fun e => nt (e ▸ uv)],by simp [eq,vx,vy]⟩
    refine ⟨mv,?_⟩
    have hp := pos v mv
    unfold ProperChargedRestriction.IsCUnit
    rw [d]
    dsimp
    change M.demand v = 1 at uv
    split_ifs at hp ⊢ <;> omega
  exact ⟨R,by omega,size,q,keep,other⟩

-- Two additional exemptions leave excess at most twelve, too little for a path.
set_option maxHeartbeats 600000 in
private lemma twoExemptPath (hm : M.IsMatedUnit x) {w a u r t z b : M.Vert}
    (dw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
    (ea : (M.IsDoubleVert a ∧ M.Y.Adj x a) ∨ (M.IsUnitVert a ∧ a ≠ x ∧ ¬ M.Y.Adj x a))
    (hu : M.IsUnitVert u) (ux : u ≠ x) (xu : ¬ M.Y.Adj x u)
    (wa : M.Y.Adj w a) (wu : M.Y.Adj w u ∨ M.Y.Adj a u) (au : a ≠ u)
    (tri : ¬ (M.Y.Adj w u ∧ M.Y.Adj a u))
    (hr : r ∈ outside M x) (ht : t ∈ outside M x)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) (wr : w ≠ r) (wt : w ≠ t)
    (ar : a ≠ r) (at' : a ≠ t)
    (hz : z ∈ outside M x) (hb : b ∈ outside M x) (zb : M.Y.Adj z b)
    (rz : M.Y.Adj r z) (tz : M.Y.Adj t z) (rb : M.Y.Adj r b) (tb : M.Y.Adj t b) :
    False := by
  classical
  obtain ⟨hx,y,hy,xy⟩ := hm
  obtain ⟨xr,nr⟩ := out.mp hr
  obtain ⟨xt,nt⟩ := out.mp ht
  obtain ⟨xz,nz⟩ := out.mp hz
  obtain ⟨xb,nb⟩ := out.mp hb
  let E : Finset M.Vert := {x,z,b}
  have xe : x ∈ E := by simp [E]
  have see (v) (hv : v ∈ E) : M.Y.Adj r v ∧ M.Y.Adj t v := by
    simp [E] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨xr.symm,xt.symm⟩
    · exact ⟨rz,tz⟩
    exact ⟨rb,tb⟩
  have non (v) (hv : v ∈ E) (vx : v ≠ x) : ¬ M.IsUnitVert v := by
    simp [E,vx] at hv
    rcases hv with rfl|rfl <;> assumption
  obtain ⟨R,hi,_,_,keep,other⟩ :=
    exemptUnits ⟨hx,y,hy,xy⟩ hr ht rt nrt E xe (by simp [E,xz,xb,zb]) see non
  rw [show E.card = 3 by simp [E,xz.ne,xb.ne,zb.ne]] at hi
  obtain ⟨ma,ca⟩ : ∃ h : a ∈ R.fVerts, R.IsCUnit ⟨a,h⟩ := by
    rcases ea with ⟨da,xa⟩|⟨ua,ax,na⟩
    · exact keep a da xa ar at'
    exact other a ua ax na
  obtain ⟨mw,cw⟩ := keep w dw xw wr wt
  obtain ⟨mu,cu⟩ := other u hu ux xu
  have low : R.H ≤ 12 := by omega
  rcases wu with h|h
  · exact (by decide : ¬ (13 : ℤ) ≤ 12) ((pathFloor R _ _ _ ca cw cu wa h
      (fun e => au (congrArg Subtype.val e)) (fun e => tri ⟨h,e⟩)).trans low)
  exact (by decide : ¬ (13 : ℤ) ≤ 12) ((pathFloor R _ _ _ cw ca cu wa.symm h
    (fun e => nonunit dw ((show u = w from (congrArg Subtype.val e).symm) ▸ hu))
    (fun e => tri ⟨e,h⟩)).trans low)

private lemma twoExempt (hm : M.IsMatedUnit x) {w a r t z b : M.Vert}
    (dw : M.IsDoubleVert w) (da : M.IsDoubleVert a)
    (xw : M.Y.Adj x w) (xa : M.Y.Adj x a) (wa : M.Y.Adj w a)
    (hr : r ∈ outside M x) (ht : t ∈ outside M x)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) (wr : w ≠ r) (wt : w ≠ t)
    (ar : a ≠ r) (at' : a ≠ t)
    (hz : z ∈ outside M x) (hb : b ∈ outside M x) (zb : M.Y.Adj z b)
    (rz : M.Y.Adj r z) (tz : M.Y.Adj t z) (rb : M.Y.Adj r b) (tb : M.Y.Adj t b) :
    M.IsPrivateTo w x := by
  obtain ⟨hx,y,hy,xy⟩ := hm
  have hm : M.IsMatedUnit x := ⟨hx,y,hy,xy⟩
  intro u hu
  refine ⟨fun wu => ?_,fun e => e.symm ▸ xw.symm⟩
  by_contra ux
  have ny (v) (dv : M.IsDoubleVert v) (xv : M.Y.Adj x v) : ¬ M.Y.Adj y v :=
    fun yv => ((short_clique_boundary M).2 x y hx hy xy).1 v dv ⟨xv,yv⟩
  have uy : u ≠ y := fun e => ny w dw xw (e ▸ wu.symm)
  have nxu : ¬ M.Y.Adj x u := fun h => uy (unitUnique hx hu hy h xy)
  have nyu : ¬ M.Y.Adj y u := fun h => ux (unitUnique hy hu hx h xy.symm)
  have au : ¬ M.Y.Adj a u := by
    intro h
    have e := common_double_clique_lt_demand_sum M x u (Ne.symm ux) nxu {w,a} (by
      intro v hv
      simp at hv
      rcases hv with rfl|rfl
      · exact ⟨dw,xw,wu.symm⟩
      · exact ⟨da,xa,h.symm⟩) (by simp [wa])
    simp [wa.ne,show M.demand x = 1 from hx,show M.demand u = 1 from hu] at e
  exact twoExemptPath hm dw xw (.inl ⟨da,xa⟩) hu ux nxu wa (.inl wu)
    (fun e => nonunit da (e.symm ▸ hu)) (fun h => au h.2) hr ht rt nrt wr wt ar at'
    hz hb zb rz tz rb tb

private lemma spareMarks (hm : M.IsMatedUnit x) (zero : M.load x = 0)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    (free : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert))
    (w a : M.Vert) :
    ∃ r ∈ outside M x, ∃ t ∈ outside M x, r ≠ t ∧ ¬ M.Y.Adj r t ∧
      w ≠ r ∧ w ≠ t ∧ a ≠ r ∧ a ≠ t ∧ M.IsDoubleVert r ∧ M.IsDoubleVert t := by
  classical
  obtain ⟨hx,y,hy,xy⟩ := hm
  have sub : univ.filter (M.Y.Adj x) ⊆ insert y (outside M x) := by
    intro v hv
    have xv := (mem_filter.mp hv).2
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
      out.mpr ⟨xv,fun h => ne (unitUnique hx h hy xv xy)⟩)
  have sz := (card_le_card sub).trans (card_insert_le ..)
  rw [degAll] at sz
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
  let S := M.doubles.filter (M.Y.Adj x) \ {w,a}
  have hS : 3 ≤ S.card := by
    have := manyDoubles h45
    have : ({w,a} : Finset M.Vert).card ≤ 2 := card_le_two
    have := le_card_sdiff ({w,a} : Finset M.Vert) (M.doubles.filter (M.Y.Adj x))
    unfold S
    omega
  have info (v) (hv : v ∈ S) : v ∈ outside M x ∧ w ≠ v ∧ a ≠ v ∧ M.IsDoubleVert v := by
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    obtain ⟨d,xv⟩ := mem_filter.mp h
    have dv : M.IsDoubleVert v := (mem_filter.mp d).2
    exact ⟨out.mpr ⟨xv,nonunit dv⟩,fun e => n (by simp [e]),fun e => n (by simp [e]),dv⟩
  obtain ⟨r,hr,t,ht,rt,miss⟩ : ∃ r ∈ S, ∃ t ∈ S, r ≠ t ∧ ¬ M.Y.Adj r t := by
    by_contra! h
    obtain ⟨K,hk,ck⟩ := exists_subset_card_eq hS
    exact free ⟨K,ck,fun v hv => ⟨(info v (hk hv)).2.2.2,(out.mp (info v (hk hv)).1).1⟩,
      fun {_} hi {_} hj ne => h _ (hk hi) _ (hk hj) ne⟩
  obtain ⟨hr,wr,ar,dr⟩ := info r hr
  obtain ⟨ht,wt,at',dt⟩ := info t ht
  exact ⟨r,hr,t,ht,rt,miss,wr,wt,ar,at',dr,dt⟩

set_option maxHeartbeats 800000 in
private lemma pairPrivacy (C : TwoLayerCompletion M) (hc : C.IsClosedUnit x)
    (hm : M.IsMatedUnit x) (zero : M.load x = 0)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    (free : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert))
    {w a : M.Vert} (dw : M.IsDoubleVert w) (da : M.IsDoubleVert a)
    (xw : M.Y.Adj x w) (xa : M.Y.Adj x a) (wa : M.Y.Adj w a) : M.IsPrivateTo w x := by
  classical
  by_contra shared
  obtain ⟨r,hr,t,ht,rt,miss,wr,wt,ar,at',dr,dt⟩ := spareMarks hm zero h45 free w a
  have touch (v) (xv : M.Y.Adj x v) (wv : M.Y.Adj w v) (av : a ≠ v) :
      M.IsCenterVert v := by
    have nv : ¬ M.IsUnitVert v := fun uv =>
      ((short_clique_boundary M).2 x v hm.1 uv xv).1 w dw ⟨xw,wv.symm⟩
    have nd : ¬ M.IsDoubleVert v := by
      intro dv
      have h := mateMatching hm free dw xw
      rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at h
      exact av (congrArg Subtype.val (h.elim ⟨a,da,xa,wa⟩ ⟨v,dv,xv,wv⟩))
    have := ((bounds M).2.2 v).1
    unfold LoadedMinFailure.IsUnitVert at nv
    unfold LoadedMinFailure.IsDoubleVert at nd
    unfold LoadedMinFailure.IsCenterVert
    omega
  obtain ⟨ℓ,hℓ⟩ := C.layerOf xw
  obtain ⟨i,j,ij,xi,xj,wi,wj⟩ := C.flanks hc ℓ hℓ
  obtain ⟨z,lz,wz,az⟩ : ∃ z, (C.layerGraph ℓ).Adj x z ∧ M.Y.Adj w z ∧ a ≠ z := by
    by_cases e : a = i
    · exact ⟨j,xj,wj,e.symm ▸ ij⟩
    exact ⟨i,xi,wi,e⟩
  have xz := C.subY _ lz
  have cz := touch z xz wz az
  have diff {v} (dv : M.IsDoubleVert v) (b) (cb : M.IsCenterVert b) : b ≠ v := by
    rintro rfl
    unfold LoadedMinFailure.IsCenterVert at cb
    unfold LoadedMinFailure.IsDoubleVert at dv
    omega
  have mem {v} (cv : M.IsCenterVert v) (xv : M.Y.Adj x v) : v ∈ outside M x := by
    refine out.mpr ⟨xv,?_⟩
    unfold LoadedMinFailure.IsCenterVert at cv
    unfold LoadedMinFailure.IsUnitVert
    omega
  have hz := mem cz xz
  have allZ := universalOfSharedPair hm dw xw shared da xa wa z cz xz (.inl wz.symm)
  have nw (v) (xv : M.Y.Adj x v) (wv : M.Y.Adj w v) : v = a ∨ v = z := by
    by_cases e : a = v
    · exact .inl e.symm
    right
    by_contra ne
    have cv := touch v xv wv e
    have hv := mem cv xv
    have allV := universalOfSharedPair hm dw xw shared da xa wa v cv xv (.inl wv.symm)
    exact shared (twoExempt hm dw da xw xa wa hr ht rt miss wr wt ar at' hz hv
      (allZ _ hv (Ne.symm ne)) (allZ _ hr (diff dr _ cz)).symm (allZ _ ht (diff dt _ cz)).symm
      (allV _ hr (diff dr _ cv)).symm (allV _ ht (diff dt _ cv)).symm)
  have na (v) (xv : M.Y.Adj x v) (av : M.Y.Adj a v) : v = w ∨ v = z := by
    by_cases e : w = v
    · exact .inl e.symm
    exact .inr ((nw v xv (commonClique hm da xa ⟨xw,wa.symm⟩ ⟨xv,av⟩ e)).resolve_left av.ne')
  have la : (C.layerGraph ℓ).Adj x a := by
    rcases nw _ (C.subY _ xi) wi with e|e
    · exact e ▸ xi
    rcases nw _ (C.subY _ xj) wj with f|f
    · exact f ▸ xj
    exact (ij (e.trans f.symm)).elim
  let k : Fin 2 := 1 - ℓ
  have other (v) (xv : M.Y.Adj x v) (wv : w ≠ v) (av : a ≠ v) (dv : M.IsDoubleVert v) :
      (C.layerGraph k).Adj x v := by
    have no : ¬ (C.layerGraph ℓ).Adj x v := by
      intro lv
      rcases C.trapped hc ℓ hℓ la nw na lv with e|e|e
      · exact wv e.symm
      · exact av e.symm
      exact diff dv _ cz e.symm
    obtain ⟨m,lm⟩ := C.layerOf xv
    have ne : m ≠ ℓ := fun e => no (e ▸ lm)
    have eq : m = k := by unfold k; revert ne; fin_cases m <;> fin_cases ℓ <;> decide
    exact eq ▸ lm
  have off (b) (lb : (C.layerGraph k).Adj x b) (l : (C.layerGraph ℓ).Adj x b) : False := by
    have dis := C.layers_disjoint
    rw [SimpleGraph.disjoint_left] at dis
    unfold k at lb
    fin_cases ℓ
    · exact dis x b l lb
    · exact dis x b lb l
  apply miss
  refine C.sameLayer hc k ?_ (other r (out.mp hr).1 wr ar dr)
    (other t (out.mp ht).1 wt at' dt) (nonunit dr) (nonunit dt) rt
  intro p b q lb hp hb hq pb bq pq
  by_contra bad
  have bz : b ≠ z := fun e => off b lb (e.symm ▸ lz)
  have bw : b ≠ w := fun e => off b lb (e.symm ▸ hℓ)
  have ba : b ≠ a := fun e => off b lb (e.symm ▸ la)
  have diff' (v) (_hv : v ∈ outside M x) (vb : M.Y.Adj v b) : w ≠ v ∧ a ≠ v :=
    ⟨fun e => bz ((nw _ (out.mp hb).1 (e.symm ▸ vb)).resolve_left ba),
      fun e => bz ((na _ (out.mp hb).1 (e.symm ▸ vb)).resolve_left bw)⟩
  have zp : z ≠ p := fun e => bad (e ▸ allZ _ hq (e.symm ▸ pq))
  have zq : z ≠ q := fun e => bad (e ▸ (allZ _ hp (e.symm ▸ pq.symm)).symm)
  exact shared (twoExempt hm dw da xw xa wa hp hq pq bad (diff' p hp pb).1
    (diff' q hq bq.symm).1 (diff' p hp pb).2 (diff' q hq bq.symm).2 hz hb
    (allZ _ hb bz.symm) (allZ _ hp zp).symm (allZ _ hq zq).symm pb bq.symm)

def Paired (M : LoadedMinFailure D) (x v : M.Vert) :=
  M.IsDoubleVert v ∧ M.Y.Adj x v ∧
    ∃ a, M.IsDoubleVert a ∧ M.Y.Adj x a ∧ M.Y.Adj v a

lemma pairedCount (C : TwoLayerCompletion M) (hc : C.IsClosedUnit x)
    (hm : M.IsMatedUnit x) (zero : M.load x = 0)
    (free : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert)) :
    22 ≤ 4 * (M.centers.filter (M.Y.Adj x)).card + (univ.filter (Paired M x)).card := by
  classical
  let P (v : M.Vert) := M.IsCenterVert v
  let Q (v : M.Vert) := ¬ P v ∧ ¬ Paired M x v
  have low {v} (h : ¬ P v) : M.IsUnitVert v ∨ M.IsDoubleVert v := by
    have := ((bounds M).2.2 v).1
    change ¬ 3 ≤ M.demand v at h
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.IsDoubleVert
    omega
  have side {v a} (xv : M.Y.Adj x v) (xa : M.Y.Adj x a) (va : M.Y.Adj v a)
      (nv : ¬ P v) (na : ¬ P a) : M.IsDoubleVert v ∧ M.IsDoubleVert a ∧ ¬ Q v := by
    have ds : M.IsDoubleVert v ∧ M.IsDoubleVert a := by
      rcases low nv with uv|dv <;> rcases low na with ua|da
      · exact (va.ne (unitUnique hm.1 uv ua xv xa)).elim
      · exact (((short_clique_boundary M).2 x v hm.1 uv xv).1 a da ⟨xa,va⟩).elim
      · exact (((short_clique_boundary M).2 x a hm.1 ua xa).1 v dv ⟨xv,va.symm⟩).elim
      exact ⟨dv,da⟩
    exact ⟨ds.1,ds.2,fun h => h.2 ⟨ds.1,xv,a,ds.2,xa,va⟩⟩
  have nP (v) (h : Q v) : ¬ P v := h.1
  let n (ℓ : Fin 2) (p : M.Vert → Prop) := ((C.layerGraph ℓ).neighborFinset x |>.filter p).card
  have layer (ℓ : Fin 2) : n ℓ (fun _ => True) + n ℓ Q ≤ 3 * n ℓ P := by
    let S := C.spokes ℓ x
    let T := C.tri ℓ
    let R := T.map.rot
    let Z := S.filter fun d => P d.snd
    let L := S.filter fun d => ¬ P d.snd
    let A := L.filter fun d => P (R d).snd
    let B := L.filter fun d => P (R.symm d).snd
    have prev (d) (hd : d ∈ S) : R.symm d ∈ S :=
      C.prevSub ℓ x (mem_image_of_mem _ ((C.fullOrder hc ℓ).1.symm ▸ hd : d ∈ C.corners ℓ x))
    have one : A.card ≤ Z.card := card_le_card_of_injOn R (by
      intro d hd
      obtain ⟨h,g⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(C.rotStep hc ℓ d (mem_filter.mp h).1).1,g⟩) R.injective.injOn
    have two : B.card ≤ Z.card := card_le_card_of_injOn R.symm (by
      intro d hd
      obtain ⟨h,g⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨prev d (mem_filter.mp h).1,g⟩) R.symm.injective.injOn
    have adj (d) (hd : d ∈ S) : M.Y.Adj x d.snd := by
      obtain ⟨_,e,h⟩ := mem_filter.mp hd
      rw [← e]; exact C.subY _ h
    have cover (d) (hd : d ∈ L) : d ∈ A ∪ B ∧ (Q d.snd → d ∈ A ∩ B) := by
      obtain ⟨hs,lo⟩ := mem_filter.mp hd
      have next := C.rotStep hc ℓ d hs
      have hp := prev d hs
      have back := (C.rotStep hc ℓ _ hp).2.symm
      rw [Equiv.apply_symm_apply] at back
      have f := side (adj _ hs) (adj _ next.1) next.2 lo
      have g := side (adj _ hs) (adj _ hp) back lo
      constructor
      · by_contra hn
        have i : ¬ P (R d).snd := fun h => hn (mem_union_left _ (mem_filter.mpr ⟨hd,h⟩))
        have j : ¬ P (R.symm d).snd := fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hd,h⟩))
        have h := mateMatching hm free (f i).1 (adj _ hs)
        rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at h
        have eq : (R d).snd = (R.symm d).snd := congrArg Subtype.val
          (h.elim ⟨_,(f i).2.1,adj _ next.1,next.2⟩ ⟨_,(g j).2.1,adj _ hp,back⟩)
        have e : R d = R.symm d := Dart.ext _ _ (Prod.ext
          ((mem_filter.mp next.1).2.1.trans (mem_filter.mp hp).2.1.symm) eq)
        exact TwoLayerCompletion.noSwap T d (R d) rfl (by
          change R (R d) = d
          rw [e,Equiv.apply_symm_apply])
      intro hq
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hd,by_contra fun h => (f h).2.2 hq⟩,
        mem_filter.mpr ⟨hd,by_contra fun h => (g h).2.2 hq⟩⟩
    have h := card_le_card (show L ⊆ A ∪ B from fun d hd => (cover d hd).1)
    have k := card_le_card (show (S.filter fun d => Q d.snd) ⊆ A ∩ B from fun d hd =>
      (cover d (mem_filter.mpr ⟨(mem_filter.mp hd).1,nP _ (mem_filter.mp hd).2⟩)).2 (mem_filter.mp hd).2)
    have cnt (p : M.Vert → Prop) : (S.filter fun d => p d.snd).card = n ℓ p :=
      card_eq_of_equiv (C.spokeBij ℓ x p).equiv
    have hS := cnt (fun _ => True)
    simp only [filter_true] at hS
    have hZ : Z.card = n ℓ P := cnt P
    have hL : Z.card + L.card = S.card := card_filter_add_card_filter_not ..
    have eqQ : (S.filter fun d => Q d.snd).card = n ℓ Q := by
      refine Eq.trans ?_ (cnt Q)
      apply congrArg Finset.card
      ext; simp
    have := card_union_add_card_inter A B
    omega
  have total (p : M.Vert → Prop) :
      n 0 p + n 1 p = ((univ.filter (M.Y.Adj x)).filter p).card := by
    unfold n
    rw [← card_union_of_disjoint]
    · congr 1
      ext v
      simp [← C.layers_sup,sup_adj,or_and_right]
    apply Finset.disjoint_left.mpr
    intro v h k
    exact SimpleGraph.disjoint_left.mp C.layers_disjoint x v
      ((mem_neighborFinset ..).mp (mem_filter.mp h).1)
      ((mem_neighborFinset ..).mp (mem_filter.mp k).1)
  have h := total (fun _ => True)
  simp only [filter_true,degAll] at h
  have hQ := total Q
  let N := univ.filter (M.Y.Adj x)
  have sub : N ⊆ (N.filter Q ∪ N.filter P) ∪ univ.filter (Paired M x) := by
    intro v hv
    simp [hv,Q]; tauto
  have l := (card_le_card sub).trans (card_union_le ..)
  have k := card_union_le (N.filter Q) (N.filter P)
  unfold N at l k
  rw [degAll] at l
  have qn : (N.filter Q).card = n 0 Q + n 1 Q := by rw [hQ]; congr 2
  rw [qn] at k
  have hP := total P
  erw [← hP] at k
  erw [show (univ.filter (M.Y.Adj x)).filter P = M.centers.filter (M.Y.Adj x) by
    ext v; simp [P,LoadedMinFailure.centers,and_comm]] at hP
  have := layer 0
  have := layer 1
  have hx := hm.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
  omega

-- If w has no partner, a second unit at w must be isolated.
set_option maxHeartbeats 600000 in
private lemma secondIsolated (C : TwoLayerCompletion M) (hc : C.IsClosedUnit x)
    (hm : M.IsMatedUnit x) (zero : M.load x = 0)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    (free : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert))
    {w a : M.Vert} (dw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
    (single : ∀ v, M.IsDoubleVert v → M.Y.Adj x v → ¬ M.Y.Adj w v)
    (ha : M.IsUnitVert a) (ax : a ≠ x) (wa : M.Y.Adj w a) :
    M.IsIsolatedUnit a ∧ ∀ u, M.IsUnitVert u → M.Y.Adj w u → u = x ∨ u = a := by
  classical
  obtain ⟨y,hy,xy⟩ := hm.2
  have ny : ¬ M.Y.Adj w y := fun wy =>
    ((short_clique_boundary M).2 x y hm.1 hy xy).1 w dw ⟨xw,wy.symm⟩
  have ay : a ≠ y := fun e => ny (e ▸ wa)
  have nxa : ¬ M.Y.Adj x a := fun h => ay (unitUnique hm.1 ha hy h xy)
  have nya : ¬ M.Y.Adj y a := fun h => ax (unitUnique hy ha hm.1 h xy.symm)
  have no (u) (hu : M.IsUnitVert u) (ux : u ≠ x) (au : a ≠ u)
      (touch : M.Y.Adj w u ∨ M.Y.Adj a u) : False := by
    have uy : u ≠ y := by
      rintro rfl
      exact touch.elim ny (mt Adj.symm nya)
    have nxu : ¬ M.Y.Adj x u := fun h => uy (unitUnique hm.1 hu hy h xy)
    have nyu : ¬ M.Y.Adj y u := fun h => ux (unitUnique hy hu hm.1 h xy.symm)
    have tri : ¬ (M.Y.Adj w u ∧ M.Y.Adj a u) := fun h =>
      ((short_clique_boundary M).2 a u ha hu h.2).1 w dw ⟨wa.symm,h.1.symm⟩
    have far (v) (xv : M.Y.Adj x v) (wv : M.Y.Adj w v) : v ∈ outside M x ∧ ¬ M.IsDoubleVert v :=
      ⟨out.mpr ⟨xv,fun hv => ny ((unitUnique hm.1 hv hy xv xy) ▸ wv)⟩,fun dv => single v dv xv wv⟩
    have allV (v) (xv : M.Y.Adj x v) (wv : M.Y.Adj w v) (t) (ht : t ∈ outside M x)
        (vt : v ≠ t) : M.Y.Adj v t := by
      by_contra miss
      have nv := (out.mp (far v xv wv).1).2
      obtain ⟨xt,nt⟩ := out.mp ht
      obtain ⟨R,m,low,d⟩ := mateResidual hm.1 hy xy vt miss xv xt nv nt
      have keep (b) (hb : M.IsUnitVert b) (bx : b ≠ x) (by' : b ≠ y)
          (xb : ¬ M.Y.Adj x b) (yb : ¬ M.Y.Adj y b) :
          ∃ h : b ∈ R.fVerts, R.IsCUnit ⟨b,h⟩ := by
        refine ⟨(m b).mpr ⟨bx,by',fun e => nv (e ▸ hb),fun e => nt (e ▸ hb)⟩,?_⟩
        unfold ProperChargedRestriction.IsCUnit
        rw [d]
        simp [xb,yb,show M.demand b = 1 from hb]
      obtain ⟨ma,ca⟩ := keep a ha ax ay nxa nya
      obtain ⟨mu,cu⟩ := keep u hu ux uy nxu nyu
      have mw := (m w).mpr ⟨xw.ne',fun e => nonunit dw (e.symm ▸ hy),wv.ne,
        fun e => miss (e ▸ wv.symm)⟩
      have cw : R.IsCUnit ⟨w,mw⟩ := by
        unfold ProperChargedRestriction.IsCUnit
        rw [d]
        simp [xw,mt Adj.symm ny,show M.demand w = 2 from dw]
      rcases touch with h|h
      · have p := pathThree (show R.F.Adj ⟨a,ma⟩ ⟨w,mw⟩ from wa.symm)
          (show R.F.Adj _ ⟨u,mu⟩ from h) (fun e => au (congrArg Subtype.val e)) (fun e => tri ⟨h,e⟩)
        exact (low _ _ _ ca cw cu p).2 wv.symm
      exact (low _ _ _ cw ca cu (pathThree wa h
        (fun e => nonunit dw ((show u = w from (congrArg Subtype.val e).symm) ▸ hu))
        (fun e => tri ⟨e,h⟩))).1 wv.symm
    obtain ⟨ℓ,hl⟩ := C.layerOf xw
    obtain ⟨z,b,zb,xz,xb,wz,wb⟩ := C.flanks hc ℓ hl
    have z' := C.subY _ xz
    have b' := C.subY _ xb
    obtain ⟨hz,nz⟩ := far _ z' wz
    obtain ⟨hb,nb⟩ := far _ b' wb
    obtain ⟨r,hr,t,ht,rt,miss,wr,wt,ar,at',dr,dt⟩ := spareMarks hm zero h45 free w a
    have az := allV z z' wz
    have ab := allV b b' wb
    exact twoExemptPath hm dw xw (.inr ⟨ha,ax,nxa⟩) hu ux nxu wa touch au tri
      hr ht rt miss wr wt ar at' hz hb (az _ hb zb)
      (az _ hr (fun e => nz (e.symm ▸ dr))).symm (az _ ht (fun e => nz (e.symm ▸ dt))).symm
      (ab _ hr (fun e => nb (e.symm ▸ dr))).symm (ab _ ht (fun e => nb (e.symm ▸ dt))).symm
  exact ⟨⟨ha,fun u hu au => no u hu (fun e => nxa (e ▸ au.symm)) au.ne (.inr au)⟩,
    fun u hu wu => or_iff_not_imp_left.mpr fun ux => by_contra fun ne =>
      no u hu ux (Ne.symm ne) (.inl wu)⟩

-- The second unit and the singleton survive as a unit edge. Their
-- charges include any incident marks, with a sharper bound at excess 12.
private lemma sharedCharges (C : TwoLayerCompletion M) (hm : M.IsMatedUnit x)
    (zero : M.load x = 0)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    {w u r t : M.Vert} (dw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
    (hu : M.IsIsolatedUnit u) (ux : u ≠ x) (wu : M.Y.Adj w u)
    (hr : r ∈ outside M x) (ht : t ∈ outside M x)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) (wr : w ≠ r) (wt : w ≠ t)
    (E : Finset M.Vert) (xe : x ∈ E) (cl : M.Y.IsClique E)
    (see : ∀ v ∈ E, M.Y.Adj r v ∧ M.Y.Adj t v)
    (non : ∀ v ∈ E, v ≠ x → ¬ M.IsUnitVert v) :
    ∀ v ∈ ({w,u} : Finset M.Vert),
      M.load v + (({r,t} : Finset M.Vert).filter (M.Y.Adj v)).card ≤
        if 3 ≤ E.card + M.load r + M.load t then 1 else 2 := by
  classical
  obtain ⟨R,hi,size,q,keep,other⟩ := exemptUnits hm hr ht rt nrt E xe cl see non
  obtain ⟨mw,cw⟩ := keep w dw xw wr wt
  obtain ⟨mu,cu⟩ := other u hu.1 ux (mt Adj.symm (hu.2 _ hm.1))
  have large : 11 ≤ R.fVerts.card := by
    obtain ⟨hx,y,hy,xy⟩ := hm
    have sub : univ.filter (M.Y.Adj x) ⊆ insert y (outside M x) := by
      intro v hv
      have xv := (mem_filter.mp hv).2
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
        out.mpr ⟨xv,fun h => ne (unitUnique hx h hy xv xy)⟩)
    have sz := (card_le_card sub).trans (card_insert_le ..)
    rw [degAll] at sz
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
    have := orderSize C h45
    omega
  have bound (a b : R.FVert) (ca : R.IsCUnit a) (cb : R.IsCUnit b)
      (ab : R.F.Adj a b) (na : a.val ∉ E) :
      M.load a.val + (({r,t} : Finset M.Vert).filter (M.Y.Adj a.val)).card ≤
        if 3 ≤ E.card + M.load r + M.load t then 1 else 2 := by
    have one := card_pos.mpr (show E.Nonempty from ⟨x,xe⟩)
    have charge : R.charge a = M.load a.val +
        (({r,t} : Finset M.Vert).filter (M.Y.Adj a.val)).card := by
      rw [q]; simp [markedQ,na]
    rw [← charge]
    split
    · have lo := ((master_charged_restriction_floor M).2 R).2.1 univ |>.2.2.1
      rw [← hPot,card_univ,Fintype.card_coe] at lo
      have low := lo (by omega)
      exact (((master_short_token_and_clique_release M).2.2.1 R (by omega) (by omega)).1
        (fun h => by have := h.1; omega) a b ca cb ab).1
    have weak (v : R.FVert) : R.charge v ≤ 7 := by
      rw [q]
      have := ((bounds M).2.2 v.val).2
      have c := (card_filter_le ({r,t} : Finset M.Vert) (M.Y.Adj v.val)).trans card_le_two
      unfold markedQ
      omega
    by_contra! high
    apply (not_le.mpr high)
    apply ((master_short_token_and_clique_release M).2.2.2 R (by omega) weak a b ca cb ab).1
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    have sub : univ ⊆ insert a ((univ.filter (R.F.Adj a)) ∪
        univ.filter (fun v => v ≠ a ∧ ¬ R.F.Adj a v)) := by
      intro v _
      simp; tauto
    have l := (card_le_card sub).trans (card_insert_le ..)
    have p := card_union_le (univ.filter (R.F.Adj a))
      (univ.filter (fun v => v ≠ a ∧ ¬ R.F.Adj a v))
    rw [card_univ,Fintype.card_coe] at l
    rw [degAll] at p
    change R.fVerts.card ≤ _ at l
    unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand at ca
    omega
  intro v hv
  simp at hv
  rcases hv with rfl|rfl
  · exact bound _ _ cw cu wu (fun e => nrt (commonClique hm dw xw
      ⟨(out.mp hr).1,(see _ e).1.symm⟩ ⟨(out.mp ht).1,(see _ e).2.symm⟩ rt))
  exact bound _ _ cu cw wu.symm (fun e => non _ e ux hu.1)

-- If a flank misses a nonunit neighbor, use it as a mark. Otherwise
-- both flanks are available as extra exemptions for two spare marks.
private lemma sharedLoads (C : TwoLayerCompletion M) (hm : M.IsMatedUnit x)
    (zero : M.load x = 0)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    (free : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert))
    {w u z b : M.Vert} (dw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
    (hu : M.IsIsolatedUnit u) (ux : u ≠ x) (wu : M.Y.Adj w u)
    (zb : M.Y.Adj z b)
    (flanks : ∀ v ∈ ({z,b} : Finset M.Vert),
      M.IsCenterVert v ∧ M.Y.Adj x v ∧ M.Y.Adj w v) :
    M.load w ≤ 1 ∧ M.load u ≤ 2 := by
  classical
  have charges {r t : M.Vert} := sharedCharges (r := r) (t := t) C hm zero h45 dw xw hu ux wu
  have non (v) (hv : v ∈ ({z,b} : Finset M.Vert)) :
      ¬ M.IsUnitVert v ∧ ¬ M.IsDoubleVert v := by
    have h := (flanks v hv).1
    unfold LoadedMinFailure.IsCenterVert at h
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.IsDoubleVert
    omega
  by_cases all : ∀ v ∈ ({z,b} : Finset M.Vert), ∀ t ∈ outside M x, v ≠ t → M.Y.Adj v t
  · obtain ⟨r,hr,t,ht,rt,miss,wr,wt,_,_,dr,dt⟩ := spareMarks hm zero h45 free w w
    have xz := (flanks z (by simp)).2.1
    have xb := (flanks b (by simp)).2.1
    have see (v) (hv : v ∈ ({x,z,b} : Finset M.Vert)) : M.Y.Adj r v ∧ M.Y.Adj t v := by
      rcases mem_insert.mp hv with rfl|hv
      · exact ⟨(out.mp hr).1.symm,(out.mp ht).1.symm⟩
      exact ⟨(all v hv r hr (fun e => (non v hv).2 (e.symm ▸ dr))).symm,
        (all v hv t ht (fun e => (non v hv).2 (e.symm ▸ dt))).symm⟩
    have h := charges hr ht rt miss wr wt {x,z,b} (by simp) (by simp [xz,xb,zb]) see
      (fun v hv ne => (non v ((mem_insert.mp hv).resolve_left ne)).1)
    rw [show ({x,z,b} : Finset M.Vert).card = 3 by simp [xz.ne,xb.ne,zb.ne],
      ite_eq_left (by omega)] at h
    have := h w (by simp)
    have := h u (by simp)
    omega
  push Not at all
  obtain ⟨v,hv,t,ht,vt,miss⟩ := all
  obtain ⟨_,xv,wv⟩ := flanks v hv
  have h := charges (out.mpr ⟨xv,(non _ hv).1⟩) ht vt miss wv.ne
    (fun e => miss (e ▸ wv.symm)) {x} (by simp) (by simp)
    (by simp [xv.symm,(out.mp ht).1.symm]) (by simp)
  have hw := h w (by simp)
  have hu' := h u (by simp)
  have : 0 < (({v,t} : Finset M.Vert).filter (M.Y.Adj w)).card :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨by simp,wv⟩⟩
  split_ifs at hw hu' <;> omega

-- A second double joining the same units would create a residual
-- three-unit path. Mark a flank and a missing neighbor, or exempt
-- both flanks if their only possible exception is the second double.
set_option maxHeartbeats 550000 in
private lemma uniqueBridge (hm : M.IsMatedUnit x)
    (zero : M.load x = 0)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    (free : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert))
    {w u z b : M.Vert} (dw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
    (hu : M.IsIsolatedUnit u) (ux : u ≠ x) (wu : M.Y.Adj w u)
    (single : ∀ v, M.IsDoubleVert v → M.Y.Adj x v → ¬ M.Y.Adj w v)
    (zb : M.Y.Adj z b)
    (flanks : ∀ v ∈ ({z,b} : Finset M.Vert),
      M.IsCenterVert v ∧ M.Y.Adj x v ∧ M.Y.Adj w v)
    (a : M.Vert) (da : M.IsDoubleVert a) (xa : M.Y.Adj x a) (ua : M.Y.Adj u a) :
    a = w := by
  classical
  by_contra ne
  have na := single a da xa
  have info (v) (hv : v ∈ ({z,b} : Finset M.Vert)) :
      ¬ M.IsUnitVert v ∧ ¬ M.IsDoubleVert v := by
    have h := (flanks v hv).1
    unfold LoadedMinFailure.IsCenterVert at h
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.IsDoubleVert
    omega
  have universal (v) (hv : v ∈ ({z,b} : Finset M.Vert)) (t)
      (ht : t ∈ outside M x) (vt : v ≠ t) (at' : a ≠ t) : M.Y.Adj v t := by
    by_contra miss
    obtain ⟨_,xv,wv⟩ := flanks v hv
    obtain ⟨nv,nd⟩ := info _ hv
    obtain ⟨xt,nt⟩ := out.mp ht
    obtain ⟨y,hy,xy⟩ := hm.2
    obtain ⟨R,m,low,d⟩ := mateResidual hm.1 hy xy vt miss xv xt nv nt
    have keep (j) (dj : M.IsDoubleVert j) (xj : M.Y.Adj x j) (jt : j ≠ t) :
        ∃ h : j ∈ R.fVerts, R.IsCUnit ⟨j,h⟩ := by
      refine ⟨(m _).mpr ⟨xj.ne',fun e => nonunit dj (e.symm ▸ hy),
        fun e => nd (e ▸ dj),jt⟩,?_⟩
      have ny : ¬ M.Y.Adj y j := fun yj =>
        ((short_clique_boundary M).2 x y hm.1 hy xy).1 j dj ⟨xj,yj⟩
      unfold ProperChargedRestriction.IsCUnit
      rw [d]
      simp [xj,ny,show M.demand j = 2 from dj]
    obtain ⟨mw,cw⟩ := keep w dw xw (fun e => miss (e ▸ wv.symm))
    obtain ⟨ma,ca⟩ := keep a da xa at'
    have mu := (m u).mpr ⟨ux,fun e => hu.2 _ hm.1 (e ▸ xy.symm),
      fun e => nv (e ▸ hu.1),fun e => nt (e ▸ hu.1)⟩
    have cu : R.IsCUnit ⟨u,mu⟩ := by
      unfold ProperChargedRestriction.IsCUnit
      rw [d]
      simp [mt Adj.symm (hu.2 x hm.1),mt Adj.symm (hu.2 y hy),show M.demand u = 1 from hu.1]
    exact (low _ _ _ cw cu ca
      (pathThree wu ua (fun e => ne (congrArg Subtype.val e.symm)) na)).1 wv.symm
  obtain ⟨r,hr,t,ht,rt,miss,wr,wt,ar,at',dr,dt⟩ := spareMarks hm zero h45 free w a
  let E : Finset M.Vert := {x,z,b}
  have xz := (flanks z (by simp)).2.1
  have xb := (flanks b (by simp)).2.1
  have see (v) (hv : v ∈ E) : M.Y.Adj r v ∧ M.Y.Adj t v := by
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨(out.mp hr).1.symm,(out.mp ht).1.symm⟩
    exact ⟨(universal v hv r hr (fun e => (info v hv).2 (e.symm ▸ dr)) ar).symm,
      (universal v hv t ht (fun e => (info v hv).2 (e.symm ▸ dt)) at').symm⟩
  obtain ⟨R,hi,_,_,keep,other⟩ := exemptUnits hm hr ht rt miss E (by simp [E])
    (by simp [E,xz,xb,zb]) see (fun v hv vx => (info v ((mem_insert.mp hv).resolve_left vx)).1)
  obtain ⟨mw,cw⟩ := keep w dw xw wr wt
  obtain ⟨ma,ca⟩ := keep a da xa ar at'
  obtain ⟨mu,cu⟩ := other u hu.1 ux (mt Adj.symm (hu.2 x hm.1))
  have := pathFloor R _ _ _ cw cu ca wu.symm ua (fun e => ne (congrArg Subtype.val e.symm)) na
  rw [show E.card = 3 by simp [E,xz.ne,xb.ne,zb.ne]] at hi
  omega

-- At an unloaded center common to x and w, missing a nonunit neighbor
-- of x forces contact with the entire exterior of w except its other unit.
private lemma singletonFlanks (C : TwoLayerCompletion M) (hc : C.IsClosedUnit x)
    (hm : M.IsMatedUnit x) {w u : M.Vert}
    (dw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
    (single : ∀ v, M.IsDoubleVert v → M.Y.Adj x v → ¬ M.Y.Adj w v)
    (hu : M.IsUnitVert u) (ux : u ≠ x) (wu : M.Y.Adj w u) :
    ∃ z b, M.Y.Adj z b ∧ ∀ r ∈ ({z,b} : Finset M.Vert),
      M.IsCenterVert r ∧ M.Y.Adj x r ∧ M.Y.Adj w r ∧
        (M.load r = 0 → (∀ t ∈ outside M x, r ≠ t → M.Y.Adj r t) ∨
          ∀ s, M.Y.Adj w s → s ≠ r → s ≠ u → M.Y.Adj r s) := by
  classical
  obtain ⟨ℓ,lw⟩ := C.layerOf xw
  obtain ⟨z,b,zb,lz,lb,wz,wb⟩ := C.flanks hc ℓ lw
  have xz := C.subY _ lz
  have xb := C.subY _ lb
  refine ⟨z,b,commonClique hm dw xw ⟨xz,wz⟩ ⟨xb,wb⟩ zb,?_⟩
  intro r hr
  obtain ⟨xr,wr⟩ : M.Y.Adj x r ∧ M.Y.Adj w r := by
    simp at hr
    rcases hr with rfl|rfl
    · exact ⟨xz,wz⟩
    exact ⟨xb,wb⟩
  have nr : ¬ M.IsUnitVert r :=
    fun h => ((short_clique_boundary M).2 x r hm.1 h xr).1 w dw ⟨xw,wr.symm⟩
  refine ⟨?_,xr,wr,fun zero => ?_⟩
  · have := ((bounds M).2.2 r).1
    have nd : ¬ M.IsDoubleVert r := fun h => single _ h xr wr
    unfold LoadedMinFailure.IsUnitVert at nr
    unfold LoadedMinFailure.IsDoubleVert at nd
    unfold LoadedMinFailure.IsCenterVert
    omega
  by_cases all : ∀ t ∈ outside M x, r ≠ t → M.Y.Adj r t
  · exact .inl all
  push Not at all
  obtain ⟨t,ht,rt,miss⟩ := all
  obtain ⟨xt,nt⟩ := out.mp ht
  right
  intro s ws sr su
  by_cases xs : M.Y.Adj x s
  · exact commonClique hm dw xw ⟨xr,wr⟩ ⟨xs,ws⟩ sr.symm
  exact mateExterior hm nr dw (.inl hu) nt xr xw ux.symm xt wr.symm
    (fun e => nr (e.symm ▸ hu)) wu rt miss (fun e => miss (e ▸ wr.symm))
    (fun e => nt (e ▸ hu)) xs ws.symm sr.symm su.symm zero

-- If u has larger load than the shared double, deleting w can
-- exempt u. A second unloaded mark missing w could then exempt x,
-- which would release three units on only two marks.
set_option maxHeartbeats 450000 in
private lemma sharedStrict (hm : M.IsMatedUnit x)
    {w u t : M.Vert} (dw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
    (hu : M.IsIsolatedUnit u) (ux : u ≠ x) (wu : M.Y.Adj w u)
    (high : M.load w < M.load u) (ht : t ∈ outside M x)
    (wt : w ≠ t) (miss : ¬ M.Y.Adj w t) : 1 ≤ M.load t := by
  classical
  by_contra! low
  obtain ⟨hx,y,hy,xy⟩ := hm
  obtain ⟨xt,nt⟩ := out.mp ht
  have yw : y ≠ w := fun e => nonunit dw (e ▸ hy)
  have yt : y ≠ t := fun e => nt (e ▸ hy)
  have uy : u ≠ y := fun e => hu.2 x hx (e ▸ xy.symm)
  have ut : u ≠ t := fun e => nt (e ▸ hu.1)
  let q := bump M M.load w {u}
  have h := cutFail M univ M.load w {u} (initial M) (mem_univ _)
    (fun v => (((bounds M).2.2 v).2.trans (by decide))) (by simp) (by simp [wu,high])
  have cap (v) : q v ≤ 9 := by
    have := ((bounds M).2.2 v).2
    unfold q bump
    split <;> omega
  have h' := cutFail M (univ.erase w) q t {x} h (by simp [wt.symm]) cap (by simp) (by
    simp [q,bump,miss,xw.symm,xt.symm,ux.symm]
    omega)
  have eq : bump M q t {x} = markedQ M {w,t} {u,x} := by
    funext v
    simp only [q,bump,markedQ,card_filter,sum_pair wt,mem_insert,mem_singleton]
    by_cases a : v = x
    · subst v
      simp [xw,xw.symm,xt,ux.symm]
    by_cases b : v = u
    · subst v
      simp only [wu,wu.symm,ux,↓reduceIte,adj_comm (u := t) (v := u)]
      split <;> simp_all only [↓reduceIte,true_or,not_false_eq_true,and_true]
      omega
    simp [a,b,adj_comm (u := w) (v := v),adj_comm (u := t) (v := v),Nat.add_assoc]
  rw [eq,show (univ.erase w).erase t = univ \ {w,t} by ext; simp [not_or,and_comm]] at h'
  obtain ⟨R,A,m,off,_,_,d,lo,_,hi⟩ := markedCore M {w,t} {u,x} (by simp)
    (by simp [wt]) h' (by
      intro v hv
      simp at hv
      rcases hv with rfl|rfl
      · exact ⟨w,by simp,wu.symm⟩
      exact ⟨w,by simp,xw⟩)
  have dropped (v) (hv : M.IsUnitVert v) (vw : v ≠ w) (vt : v ≠ t)
      (e : v ∈ ({u,x} : Finset M.Vert) ∨ ∃ s ∈ A, M.Y.Adj v s) : v ∈ A := by
    by_contra hn
    let a : R.FVert := ⟨v,(m v).mpr ⟨by simp [vw,vt],hn⟩⟩
    have p := le_trans (R.pos_demands a) (d a).le
    simp only [a,show M.demand v = 1 from hv] at p
    rcases e with e|⟨s,hs,vs⟩
    · rw [ite_eq_left e] at p; omega
    have := card_pos.mpr (show (A.filter (M.Y.Adj v)).Nonempty from
      ⟨s,mem_filter.mpr ⟨hs,vs⟩⟩)
    change 1 ≤ (1 : ℤ) - ((A.filter (M.Y.Adj v)).card : ℤ) - (if v ∈ ({u,x} : Finset M.Vert) then 1 else 0) at p
    split at p <;> omega
  have xa := dropped x hx xw.ne xt.ne (by simp)
  have ya := dropped y hy yw yt (.inr ⟨x,xa,xy.symm⟩)
  have ua := dropped u hu.1 wu.ne' ut (by simp)
  have size := card_le_card (show ({u,x,y} : Finset M.Vert) ⊆ A from
    insert_subset ua (insert_subset xa (singleton_subset_iff.mpr ya)))
  simp [ux,uy,xy.ne] at size
  have := (ordinaryFloor M A w (fun h => off _ h (by simp)) (by omega)).2 size
  rw [show ({w,t} : Finset M.Vert).card = 2 by simp [wt],sum_pair wt] at hi
  omega

-- Deleting the isolated unit at any other lower neighbor would leave
-- w, x and the mate of x as a path of residual units at excess twelve.
private lemma secondLoad (hm : M.IsMatedUnit x) {u w : M.Vert}
    (hu : M.IsIsolatedUnit u) (ux : u ≠ x) (dw : M.IsDoubleVert w)
    (xw : M.Y.Adj x w) (uw : M.Y.Adj u w) :
    ∀ v, M.Y.Adj u v → v ≠ w → M.load u ≤ M.load v := by
  classical
  intro v uv vw
  by_contra! low
  obtain ⟨_,_,_,R,hH,m,q⟩ :=
    (master_short_token_and_clique_release M).2.1 u v hu uv low
  obtain ⟨hx,y,hy,xy⟩ := hm
  have c (s) (su : s ≠ u) (sv : s ≠ v)
      (d : M.demand s = 1 + if M.Y.Adj u s then 1 else 0) :
      ∃ h : s ∈ R.fVerts, R.IsCUnit ⟨s,h⟩ := by
    let t : R.FVert := ⟨s,(m s).mpr ⟨su,sv⟩⟩
    refine ⟨t.property,?_⟩
    have eq := outsideDegree M R.fVerts {u,v} (by simp [m,not_or]) t
    rw [card_filter,sum_pair uv.ne,adj_comm (u := t.val) (v := u),
      adj_comm (u := t.val) (v := v)] at eq
    change deg R.F t + _ = _ at eq
    change R.cDemand t = 1
    unfold ProperChargedRestriction.cDemand
    rw [q]
    change M.demand t.val = 1 + if M.Y.Adj u t.val then 1 else 0 at d
    unfold LoadedMinFailure.demand at d
    split_ifs at eq d ⊢ <;> omega
  have unit (s) (us : M.IsUnitVert s) (su : s ≠ u) :=
    c s su (fun e => hu.2 s us (e.symm ▸ uv))
      (by simp [hu.2 s us,show M.demand s = 1 from us])
  obtain ⟨mx,cx⟩ := unit x hx ux.symm
  obtain ⟨my,cy⟩ := unit y hy (fun e => hu.2 x hx (e ▸ xy.symm))
  obtain ⟨mw,cw⟩ := c w uw.ne' vw.symm (by simp [uw,show M.demand w = 2 from dw])
  have miss : ¬ M.Y.Adj y w :=
    fun h => ((short_clique_boundary M).2 x y hx hy xy).1 w dw ⟨xw,h⟩
  have := pathFloor R _ _ _ cy cx cw xy xw
    (fun e => nonunit dw ((show y = w from congrArg Subtype.val e) ▸ hy)) miss
  omega

private lemma fourTree (R : ProperChargedRestriction M) (a b c e : R.FVert)
    (ca : R.IsCUnit a) (cb : R.IsCUnit b) (cc : R.IsCUnit c) (ce : R.IsCUnit e)
    (ab : R.F.Adj a b) (bc : R.F.Adj b c) (ec : R.F.Adj c e)
    (ac : a ≠ c) (ae : a ≠ e) (be : b ≠ e)
    (nac : ¬ R.F.Adj a c) (nae : ¬ R.F.Adj a e) (nbe : ¬ R.F.Adj b e) :
    17 ≤ R.H := by
  classical
  have add (v w : R.FVert) (S : Finset R.FVert) (ws : w ∈ S) (vw : R.F.Adj v w)
      (conn : (R.F.induce (S : Set R.FVert)).Connected) :
      (R.F.induce (↑(insert v S : Finset R.FVert) : Set R.FVert)).Connected := by
    rw [show (↑(insert v S : Finset R.FVert) : Set R.FVert) = {v} ∪ (S : Set R.FVert)
        by ext; simp]
    have h : (R.F.induce {v}).Preconnected := fun i j =>
      (Subsingleton.elim i j) ▸ Reachable.rfl
    exact connected_induce_union h conn.preconnected (Set.mem_singleton v) ws vw
  let T : Finset R.FVert := {a,b,c,e}
  have conn : (R.F.induce (T : Set R.FVert)).Connected := by
    apply add a b _ (by simp) ab
    apply add b c _ (by simp) bc
    rw [show (↑({c,e} : Finset R.FVert) : Set R.FVert) = {c,e} by ext; simp]
    exact induce_pair_connected_of_adj ec
  have sz : T.card = 4 := by simp [T,ab.ne,bc.ne,ec.ne,ac,ae,be]
  have h := doubleEdges R.F T
  simp [T,ab.ne,bc.ne,ec.ne,ac,ae,be,card_filter,-sum_boole,ab,bc,ec,ab.symm,bc.symm,
    ec.symm,nac,nae,nbe,mt Adj.symm nac,mt Adj.symm nae,mt Adj.symm nbe] at h
  have h' : inducedEdges R.F T + 1 = T.card := by rw [sz]; unfold T; omega
  have := (residual_unit_leaf_potential M).2.1 R T univ (by simp [T])
    (subset_univ _) conn h' (by simp [T,ca,cb,cc,ce])
  rw [← hPot,sz] at this
  omega

-- A lower-load exterior neighbor would allow deletion with a single
-- exemption at w. The four vertices then form a residual unit tree.
set_option maxHeartbeats 600000 in
private lemma sharedExteriorLoad (hm : M.IsMatedUnit x) {w u r : M.Vert}
    (dw : M.IsDoubleVert w) (xw : M.Y.Adj x w) (hu : M.IsIsolatedUnit u)
    (ux : u ≠ x) (wu : M.Y.Adj w u) (wr : M.Y.Adj w r) (nr : ¬ M.IsUnitVert r) :
    M.load w ≤ M.load r := by
  classical
  by_contra! low
  have hf : failed M (univ \ {r}) (markedQ M {r} {w}) := by
    apply markStep M ∅ {w} r (by simp) (by simp) _ (by simp)
    · simp [markedQ,wr.symm,low]
    simpa [show markedQ M ∅ ∅ = M.load from by ext; simp [markedQ]] using initial M
  obtain ⟨R,A,m,off,_,_,d,lo,_,hi⟩ := markedCore M {r} {w} (by simp)
    (by simp) hf (by simp [wr])
  rw [card_singleton,sum_singleton] at hi
  have ra : r ∉ A := fun h => off _ h (by simp)
  have small : A.card ≤ 1 := by
    by_contra! h
    have := (ordinaryFloor M A r ra h).1
    omega
  obtain ⟨hx,y,hy,xy⟩ := hm
  have yw : ¬ M.Y.Adj y w := fun e =>
    ((short_clique_boundary M).2 x y hx hy xy).1 w dw ⟨xw,e⟩
  have wa : w ∉ A := by
    intro h
    have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr h)
      (show A.card ≤ ({w} : Finset M.Vert).card by simpa using small)
    rw [← eq] at hi
    have e := doubleEdges M.Y {w}
    simp [filter_singleton] at e
    simp [LoadedMinFailure.potential,show M.demand w = 2 from dw] at hi
    omega
  have mw := (m w).mpr ⟨by simp [wr.ne],wa⟩
  have keep (v) (hv : v ∈ R.fVerts)
      (hd : M.demand v = 1 + if v = w then 1 else 0) :
      R.IsCUnit ⟨v,hv⟩ ∧ ∀ a, M.Y.Adj v a → a ∉ A := by
    let i : R.FVert := ⟨v,hv⟩
    have p : 1 ≤ R.cDemand i := R.pos_demands i
    rw [d] at p
    change R.cDemand i = 1 ∧ _
    rw [d]
    simp only [i,hd,mem_singleton] at p ⊢
    constructor
    · omega
    intro a va ha
    have := card_pos.mpr (show (A.filter (M.Y.Adj v)).Nonempty from
      ⟨a,mem_filter.mpr ⟨ha,va⟩⟩)
    change 1 ≤ (1 + if v = w then (1 : ℤ) else 0) - ((A.filter (M.Y.Adj v)).card : ℤ) - (if v = w then 1 else 0) at p
    omega
  obtain ⟨cw,kw⟩ := keep w mw (by simp [show M.demand w = 2 from dw])
  have unit (v) (uv : M.IsUnitVert v) (va : v ∉ A) :=
    keep v ((m v).mpr ⟨by simp [show v ≠ r from fun e => nr (e ▸ uv)],va⟩)
      (by simp [show v ≠ w from fun e => nonunit dw (e ▸ uv),show M.demand v = 1 from uv])
  obtain ⟨cx,kx⟩ := unit x hx (kw x xw.symm)
  have cy := (unit y hy (kx y xy)).1
  have cu := (unit u hu.1 (kw u wu)).1
  have high := fourTree R _ _ _ _ cy cx cw cu xy.symm xw wu
    (fun h => nonunit dw ((show y = w from congrArg Subtype.val h) ▸ hy))
    (fun h => hu.2 x hx ((show y = u from congrArg Subtype.val h) ▸ xy.symm))
    (fun h => ux (congrArg Subtype.val h.symm)) yw (mt Adj.symm (hu.2 y hy))
    (mt Adj.symm (hu.2 x hx))
  have ne := card_pos.mpr (show (R.fVerts.filter (· ∈ ({w} : Finset M.Vert))).Nonempty from
    ⟨w,mem_filter.mpr ⟨mw,by simp⟩⟩)
  by_cases h : A = ∅
  · have e := doubleEdges M.Y ∅
    simp at e
    rw [show M.potential A = 0 by simp [h,LoadedMinFailure.potential,e]] at hi
    omega
  have lt : A.card < M.verts.card := by
    simpa only [Fintype.card_coe] using card_lt_univ_of_notMem ra
  have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
    A (ne_empty_iff_nonempty.mp h) lt
  omega

private lemma markedPairCost (C : TwoLayerCompletion M) (hm : M.IsMatedUnit x)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    {a b r t : M.Vert} (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (ab : M.Y.Adj a b)
    (hr : r ∈ outside M x) (ht : t ∈ outside M x) (rt : r ≠ t) (miss : ¬ M.Y.Adj r t)
    (ra : M.Y.Adj r a) (br : b ≠ r) (bt : b ≠ t) (pa : 1 ≤ M.load a)
    (E : Finset M.Vert) (xe : x ∈ E) (cl : M.Y.IsClique E)
    (see : ∀ v ∈ E, M.Y.Adj r v ∧ M.Y.Adj t v)
    (non : ∀ v ∈ E, v ≠ x → ¬ M.IsUnitVert v) :
    E.card + M.load r + M.load t ≤ 2 := by
  classical
  obtain ⟨R,hi,size,q,keep,_⟩ := exemptUnits hm hr ht rt miss E xe cl see non
  obtain ⟨ma,ca⟩ := keep a da xa ra.ne' (fun e => miss (e ▸ ra))
  obtain ⟨mb,cb⟩ := keep b db xb br bt
  have na : a ∉ E := fun h => miss (commonClique hm da xa
    ⟨(out.mp hr).1,ra.symm⟩ ⟨(out.mp ht).1,(see a h).2.symm⟩ rt)
  have := mateSize hm
  have := orderSize C h45
  by_contra! high
  have l := ((master_charged_restriction_floor M).2 R).2.1 univ |>.2.2.1
  rw [← hPot,card_univ,Fintype.card_coe] at l
  have p := l (by omega)
  have le := (((master_short_token_and_clique_release M).2.2.1 R (by omega) (by omega)).1
    (fun h => by have := h.1; omega) _ _ ca cb ab).1
  rw [q] at le
  simp only [markedQ,na,↓reduceIte,card_filter,sum_pair rt,ra.symm] at le
  omega

private lemma centerFlank (C : TwoLayerCompletion M) (hc : C.IsClosedUnit x)
    (hm : M.IsMatedUnit x) {a b : M.Vert}
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (xa : M.Y.Adj x a)
    (xb : M.Y.Adj x b) (ab : M.Y.Adj a b)
    (free : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert)) :
    ∃ r ∈ outside M x, M.Y.Adj r a ∧ r ≠ b ∧ ¬ M.IsDoubleVert r := by
  classical
  obtain ⟨ℓ,hl⟩ := C.layerOf xa
  obtain ⟨i,j,ij,xi,xj,ai,aj⟩ := C.flanks hc ℓ hl
  obtain ⟨r,xr,ar,rb⟩ : ∃ r, M.Y.Adj x r ∧ M.Y.Adj a r ∧ r ≠ b := by
    by_cases e : i = b
    · exact ⟨j,C.subY _ xj,aj,e ▸ ij.symm⟩
    exact ⟨i,C.subY _ xi,ai,e⟩
  refine ⟨r,out.mpr ⟨xr,fun ur =>
    ((short_clique_boundary M).2 x r hm.1 ur xr).1 a da ⟨xa,ar.symm⟩⟩,ar.symm,rb,?_⟩
  intro dr
  have h := mateMatching hm free da xa
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at h
  exact rb (congrArg Subtype.val (h.elim ⟨r,dr,xr,ar⟩ ⟨b,db,xb,ab⟩))

set_option maxHeartbeats 800000 in
private lemma noRaisedSecond (C : TwoLayerCompletion M) (hc : C.IsClosedUnit x)
    (hm : M.IsMatedUnit x) (zero : M.load x = 0)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    (free : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert))
    {w u : M.Vert} (dw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
    (single : ∀ v, M.IsDoubleVert v → M.Y.Adj x v → ¬ M.Y.Adj w v)
    (hu : M.IsIsolatedUnit u) (ux : u ≠ x) (wu : M.Y.Adj w u) :
    M.load u ≤ M.load w := by
  classical
  by_contra! high
  have raise := fun t (ht : t ∈ outside M x) => sharedStrict hm dw xw hu ux wu high ht
  have apart (a t) (da : M.IsDoubleVert a) (dt : M.IsDoubleVert t)
      (xa : M.Y.Adj x a) (xt : M.Y.Adj x t) (wa : w ≠ a) (wt : w ≠ t)
      (ne : a ≠ t) (miss : ¬ M.Y.Adj a t) (v) (hv : v ∈ outside M x)
      (av : M.Y.Adj a v) (tv : M.Y.Adj t v) : False := by
    have ha := out.mpr ⟨xa,nonunit da⟩
    have ht := out.mpr ⟨xt,nonunit dt⟩
    obtain ⟨xv,nv⟩ := out.mp hv
    obtain ⟨R,hi,size,_⟩ := exemptUnits hm ha ht ne miss {x,v} (by simp)
      (by simp [xv]) (by simp [xa.symm,xt.symm,av,tv]) (by simp [nv])
    have l := ((master_charged_restriction_floor M).2 R).2.1 univ |>.2.2.1
    rw [← hPot,card_univ,Fintype.card_coe] at l
    have := mateSize hm
    have := orderSize C h45
    have := l (by omega)
    have := raise _ ha wa (single a da xa)
    have := raise _ ht wt (single t dt xt)
    rw [show ({x,v} : Finset M.Vert).card = 2 by simp [xv.ne]] at hi
    omega
  have block (a b t) (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
      (dt : M.IsDoubleVert t) (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
      (xt : M.Y.Adj x t) (ab : M.Y.Adj a b) (ta : t ≠ a) (tb : t ≠ b) (wt : w ≠ t) :
      ∃ r ∈ outside M x, M.Y.Adj r a ∧ M.Y.Adj w r ∧
        ∀ v ∈ outside M x, M.Y.Adj t v → ¬ M.Y.Adj w v := by
    have wa : w ≠ a := fun e => single b db xb (e.symm ▸ ab)
    have nt : ¬ M.Y.Adj a t := by
      intro e
      have h := mateMatching hm free da xa
      rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at h
      exact tb (congrArg Subtype.val (h.elim ⟨t,dt,xt,e⟩ ⟨b,db,xb,ab⟩))
    obtain ⟨r,hr,ra,rb,nd⟩ := centerFlank C hc hm da db xa xb ab free
    have ht := out.mpr ⟨xt,nonunit dt⟩
    have miss : ¬ M.Y.Adj r t := fun e =>
      apart a t da dt xa xt wa wt ta.symm nt r hr ra.symm e.symm
    have rt : r ≠ t := fun e => nd (e.symm ▸ dt)
    have pa := raise a (out.mpr ⟨xa,nonunit da⟩) wa (single a da xa)
    have pt := raise t ht wt (single t dt xt)
    have cost := markedPairCost C hm h45 da db xa xb ab hr ht rt miss ra rb.symm tb.symm pa
    have xr := (out.mp hr).1
    have wr : M.Y.Adj w r := by
      by_contra h
      have := raise r hr (fun e => nd (e ▸ dw)) h
      have := cost {x} (by simp) (by simp) (by simp [xr.symm,xt.symm]) (by simp)
      rw [card_singleton] at this
      omega
    refine ⟨r,hr,ra,wr,?_⟩
    intro v hv tv wv
    obtain ⟨xv,nv⟩ := out.mp hv
    have rv := commonClique hm dw xw ⟨xr,wr⟩ ⟨xv,wv⟩ (fun e => miss (e.symm ▸ tv.symm))
    have := cost {x,v} (by simp) (by simp [xv]) (by simp [xr.symm,xt.symm,rv,tv]) (by simp [nv])
    rw [show ({x,v} : Finset M.Vert).card = 2 by simp [xv.ne]] at this
    omega
  have n := pairedCount C hc hm zero free
  have le : (M.centers.filter (M.Y.Adj x)).card ≤ 5 := by simp at h45; omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (univ.filter (Paired M x)).card by omega)
  obtain ⟨da,xa,b,db,xb,ab⟩ := (mem_filter.mp ha).2
  have wa : w ≠ a := fun e => single b db xb (e.symm ▸ ab)
  have wb : w ≠ b := fun e => single a da xa (e.symm ▸ ab.symm)
  let S := M.doubles.filter (M.Y.Adj x) \ {w,a,b}
  have sz : 2 ≤ S.card := by
    obtain ⟨y,hy,xy⟩ := hm.2
    have sub : univ.filter (M.Y.Adj x) ⊆ insert y (outside M x) := by
      intro v hv
      have xv := (mem_filter.mp hv).2
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
        out.mpr ⟨xv,fun h => ne (unitUnique hm.1 h hy xv xy)⟩)
    have l := (card_le_card sub).trans (card_insert_le ..)
    rw [degAll] at l
    have d := hm.1
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at d
    have := manyDoubles h45
    have := le_card_sdiff ({w,a,b} : Finset M.Vert) (M.doubles.filter (M.Y.Adj x))
    rw [show ({w,a,b} : Finset M.Vert).card = 3 by simp [wa,wb,ab.ne]] at this
    unfold S
    omega
  have info (t) (ht : t ∈ S) : M.IsDoubleVert t ∧ M.Y.Adj x t ∧ w ≠ t ∧
      ∀ v ∈ outside M x, M.Y.Adj t v → ¬ M.Y.Adj w v := by
    obtain ⟨h,g⟩ := mem_sdiff.mp ht
    obtain ⟨mt,xt⟩ := mem_filter.mp h
    have dt : M.IsDoubleVert t := (mem_filter.mp mt).2
    simp only [mem_insert,mem_singleton,not_or] at g
    exact ⟨dt,xt,(Ne.symm g.1),(block a b t da db dt xa xb xt ab g.2.1 g.2.2 (Ne.symm g.1)).choose_spec.2.2.2⟩
  have iso (t) (ht : t ∈ S) (j) (dj : M.IsDoubleVert j) (xj : M.Y.Adj x j) :
      ¬ M.Y.Adj t j := by
    intro tj
    obtain ⟨dt,xt,wt,far⟩ := info t ht
    obtain ⟨v,dv,xv,tv,jv,wv⟩ : ∃ v, M.IsDoubleVert v ∧ M.Y.Adj x v ∧ t ≠ v ∧ j ≠ v ∧ w ≠ v := by
      have g := (mem_sdiff.mp ht).2
      by_cases e : a = j
      · exact ⟨b,db,xb,fun h => g (by simp [h]),e ▸ ab.ne,wb⟩
      exact ⟨a,da,xa,fun h => g (by simp [h]),Ne.symm e,wa⟩
    obtain ⟨r,hr,rt,wr,_⟩ := block t j v dt dj dv xt xj xv tj tv.symm jv.symm wv
    exact far r hr rt.symm wr

  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp sz
  obtain ⟨di,xi,wi,fi⟩ := info i hi
  obtain ⟨dj,xj,wj,fj⟩ := info j hj
  let Z := M.centers.filter (M.Y.Adj x)
  let A (v) := Z.filter (M.Y.Adj v)
  have two (v) (dv : M.IsDoubleVert v) (xv : M.Y.Adj x v)
      (hv : ∀ t, M.IsDoubleVert t → M.Y.Adj x t → ¬ M.Y.Adj v t) : 2 ≤ (A v).card := by
    obtain ⟨ℓ,hl⟩ := C.layerOf xv
    obtain ⟨r,s,rs,xr,xs,vr,vs⟩ := C.flanks hc ℓ hl
    have mem (z) (xz : M.Y.Adj x z) (vz : M.Y.Adj v z) : z ∈ A v := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,xz⟩,vz⟩
      have nu : M.demand z ≠ 1 := fun uz =>
        ((short_clique_boundary M).2 x z hm.1 uz xz).1 v dv ⟨xv,vz.symm⟩
      have nd : M.demand z ≠ 2 := fun dz => hv z dz xz vz
      have := ((bounds M).2.2 z).1
      unfold LoadedMinFailure.IsCenterVert
      omega
    exact one_lt_card.mpr ⟨r,mem _ (C.subY _ xr) vr,s,mem _ (C.subY _ xs) vs,rs⟩
  have outZ (v) (hv : v ∈ Z) : v ∈ outside M x := by
    obtain ⟨hz,xv⟩ := mem_filter.mp hv
    have : 3 ≤ M.demand v := (mem_filter.mp hz).2
    exact out.mpr ⟨xv,by unfold LoadedMinFailure.IsUnitVert; omega⟩
  have dis : Disjoint (A i) (A j) := disjoint_left.mpr fun v h k =>
    apart i j di dj xi xj wi wj ij (iso i hi j dj xj) v (outZ v (mem_filter.mp h).1)
      (mem_filter.mp h).2 (mem_filter.mp k).2
  have dis' : Disjoint (A i ∪ A j) (A w) := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    have o := outZ v (mem_filter.mp h).1
    exact (mem_union.mp hv).elim (fun e => fi v o (mem_filter.mp e).2 (mem_filter.mp h).2)
      (fun e => fj v o (mem_filter.mp e).2 (mem_filter.mp h).2)
  have sub (v) : A v ⊆ Z := filter_subset ..
  have l := card_le_card (union_subset (union_subset (sub i) (sub j)) (sub w))
  rw [card_union_of_disjoint dis',card_union_of_disjoint dis] at l
  have := two i di xi (iso i hi)
  have := two j dj xj (iso j hj)
  have := two w dw xw single
  change Z.card ≤ 5 at le
  omega

end

end Owners
open Owners

/-- **Lemma: Unrestricted Coverage of Mated
    Closed Four- and Five-Center Owners Having a Double Triangle.** -/
theorem mated_four_five_with_triangle_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (hxClosed : C.IsClosedUnit x) (hxMated : M.IsMatedUnit x)
    (hFourFive : (M.centers.filter (M.Y.Adj x)).card ∈ ({4, 5} : Finset ℕ))
    (K : Finset M.Vert) (hCard : K.card = 3)
    (hSub : ∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w)
    (hTri : M.Y.IsClique (K : Set M.Vert)) :
    (∀ w ∈ K, M.IsPrivateTo w x) ∧
    ((∀ w ∈ K, M.load w = 0) →
      ∃ T_K : Finset M.Vert, T_K.card = 9 ∧ T_K ⊆ M.centers ∧
        ∀ w ∈ K, ∀ z ∈ T_K, M.Y.Adj w z) ∧
    ((∃ w ∈ K, 1 ≤ M.load w) → M.load x = 0) := by
  classical
  obtain ⟨touch,_,shared⟩ :=
    shared_double_triangle_isolated_units M x hxMated.1 K hCard hSub hTri
  obtain ⟨y,hy,xy⟩ := hxMated.2
  refine ⟨?_,?_,fun _ => mateZero C hxClosed hxMated hFourFive⟩
  · intro w hw u hu
    refine ⟨fun h => ?_,fun e => e.symm ▸ (hSub _ hw).2.symm⟩
    by_contra ne
    exact (shared u hu ne ⟨w,hw,h.symm⟩).1.2 y hy xy
  intro zero
  obtain ⟨t,ht,tk⟩ : ∃ t ∈ M.doubles.filter (M.Y.Adj x), t ∉ K := by
    by_contra! h
    have le := card_le_card (show M.doubles.filter (M.Y.Adj x) ⊆ K from fun v hv => h v hv)
    have := manyDoubles hFourFive
    have := mateSize hxMated
    omega
  obtain ⟨mt,xt⟩ := mem_filter.mp ht
  have dt : M.IsDoubleVert t := (mem_filter.mp mt).2
  have miss (r) (hr : r ∈ K) : ¬ M.Y.Adj r t := by
    intro h
    have c := (touch t tk xt ⟨r,hr,h.symm⟩).1
    unfold LoadedMinFailure.IsCenterVert at c
    unfold LoadedMinFailure.IsDoubleVert at dt
    omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < K.card by omega)
  let T := univ.filter fun v => M.Y.Adj j v ∧ v ≠ x ∧ v ∉ K
  have complete (s) (hs : s ∈ T) : ∀ r ∈ K, M.Y.Adj r s := by
    obtain ⟨_,js,sx,sk⟩ := mem_filter.mp hs
    intro r hr
    by_cases xs : M.Y.Adj x s
    · exact ((touch s sk xs ⟨j,hj,js.symm⟩).2 r hr).symm
    by_cases e : r = j
    · exact e.symm ▸ js
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((K.erase j).erase r).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨e,hr⟩),card_erase_of_mem hj,hCard]
      decide)
    obtain ⟨kr,hk⟩ := mem_erase.mp hk
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    exact mateExterior hxMated (nonunit (hSub _ hr).1) (hSub _ hj).1 (.inr (hSub _ hk)) (nonunit dt)
      (hSub _ hr).2 (hSub _ hj).2 (hSub _ hk).2.ne xt (hTri hr hj e)
      kr.symm (hTri hj hk kj.symm) (fun h => tk (h ▸ hr)) (miss r hr)
      (fun h => tk (h ▸ hj)) (fun h => tk (h ▸ hk)) xs js.symm (fun h => sk (h ▸ hr))
      (fun h => sk (h ▸ hk)) (zero _ hr)
  refine ⟨T,?_,?_,fun r hr s hs => complete s hs r hr⟩
  · have nx : x ∉ K := fun h => (hSub _ h).2.ne rfl
    have eq : T = (univ.filter (M.Y.Adj j)) \ insert x (K.erase j) := by
      ext s
      by_cases e : s = j
      · simp [T,e]
      simp [T,e,not_or]
    have sub : insert x (K.erase j) ⊆ univ.filter (M.Y.Adj j) := by
      intro v hv
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hv with rfl|h
      · exact (hSub _ hj).2.symm
      exact hTri hj (mem_erase.mp h).2 (mem_erase.mp h).1.symm
    rw [eq,card_sdiff_of_subset sub,card_insert_of_notMem (by simp [nx]),
      card_erase_of_mem hj,hCard,degAll]
    have h := (hSub _ hj).1
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at h
    rw [zero _ hj] at h
    omega
  intro s hs
  obtain ⟨_,js,sx,sk⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases xs : M.Y.Adj x s
  · exact (touch s sk xs ⟨j,hj,js.symm⟩).1
  have h := common_double_clique_lt_demand_sum M x s sx.symm xs K (fun r hr =>
    ⟨(hSub _ hr).1,(hSub _ hr).2,(complete s hs r hr).symm⟩) hTri
  rw [hCard,show M.demand x = 1 from hxMated.1] at h
  unfold LoadedMinFailure.IsCenterVert
  omega

-- The only remaining obstruction to privacy is a singleton in a five-center
-- link. Record the restrictions on both its owners and its two center flanks.
private lemma sharedSingletonConditions {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (hxClosed : C.IsClosedUnit x) (hxMated : M.IsMatedUnit x)
    (hFourFive : (M.centers.filter (M.Y.Adj x)).card ∈ ({4, 5} : Finset ℕ))
    (hTriFree : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert))
    (w : M.Vert) (hw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
    (shared : ¬ M.IsPrivateTo w x) :
    (M.centers.filter (M.Y.Adj x)).card = 5 ∧
    (∀ a, M.IsDoubleVert a → M.Y.Adj x a → ¬ M.Y.Adj w a) ∧
    M.load w ≤ 1 ∧ (∀ v, M.Y.Adj w v → ¬ M.IsUnitVert v → M.load w ≤ M.load v) ∧
    ∃ u, M.IsIsolatedUnit u ∧ u ≠ x ∧ M.Y.Adj w u ∧
      (∀ v, M.IsUnitVert v → M.Y.Adj w v → v = x ∨ v = u) ∧
      (∀ v, M.Y.Adj u v → M.load u ≤ M.load v) ∧
      (∀ a, M.IsDoubleVert a → M.Y.Adj x a → M.Y.Adj u a → a = w) ∧
      M.Y.IsClique {v | M.Y.Adj u v ∧ M.Y.Adj w v} ∧
      ∃ z b, M.Y.Adj z b ∧ ∀ r ∈ ({z,b} : Finset M.Vert),
        M.IsCenterVert r ∧ M.Y.Adj x r ∧ M.Y.Adj w r ∧
          (M.load r = 0 → (∀ t ∈ outside M x, r ≠ t → M.Y.Adj r t) ∨
            ∀ s, M.Y.Adj w s → s ≠ r → s ≠ u → M.Y.Adj r s) := by
  classical
  have zero := mateZero C hxClosed hxMated hFourFive
  have single (a) (da : M.IsDoubleVert a) (xa : M.Y.Adj x a) : ¬ M.Y.Adj w a :=
    fun wa => shared (pairPrivacy C hxClosed hxMated zero hFourFive hTriFree hw da xw xa wa)
  have count := pairedCount C hxClosed hxMated zero hTriFree
  have five : (M.centers.filter (M.Y.Adj x)).card = 5 := by
    obtain ⟨y,hy,xy⟩ := hxMated.2
    let P := univ.filter (Paired M x)
    let Z := M.centers.filter (M.Y.Adj x)
    have info (v) (hv : v ∈ P) := (mem_filter.mp hv).2
    have cen (v) (hv : v ∈ Z) : 3 ≤ M.demand v := (mem_filter.mp (mem_filter.mp hv).1).2
    have dis : Disjoint P Z := by
      apply Finset.disjoint_left.mpr
      intro v hv vz
      have h : M.demand v = 2 := (info v hv).1
      have := cen v vz
      omega
    have yw : y ≠ w := fun e => nonunit hw (e ▸ hy)
    have ny : y ∉ P ∪ Z := by
      intro h
      rcases mem_union.mp h with h|h
      · exact nonunit (info y h).1 hy
      have := cen y h
      unfold LoadedMinFailure.IsUnitVert at hy
      omega
    have nw : w ∉ insert y (P ∪ Z) := by
      intro h
      rcases mem_union.mp ((mem_insert.mp h).resolve_left yw.symm) with h|h
      · obtain ⟨a,da,xa,wa⟩ := (info w h).2.2
        exact single a da xa wa
      have := cen w h
      unfold LoadedMinFailure.IsDoubleVert at hw
      omega
    have sub : insert w (insert y (P ∪ Z)) ⊆ univ.filter (M.Y.Adj x) := by
      refine insert_subset (mem_filter.mpr ⟨mem_univ _,xw⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ _,xy⟩) (union_subset ?_ ?_))
      · exact fun v hv => mem_filter.mpr ⟨mem_univ _,(info v hv).2.1⟩
      exact fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    have size := card_le_card sub
    rw [card_insert_of_notMem nw,card_insert_of_notMem ny,card_union_of_disjoint dis,degAll] at size
    have d := hxMated.1
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at d
    unfold P Z at size
    simp at hFourFive
    omega
  obtain ⟨u,hu,ux,wu⟩ : ∃ u, M.IsUnitVert u ∧ u ≠ x ∧ M.Y.Adj w u := by
    by_contra! h
    exact shared fun v hv => ⟨fun e => by_contra fun ne => h v hv ne e,fun e => e.symm ▸ xw.symm⟩
  obtain ⟨iso,unique⟩ := secondIsolated C hxClosed hxMated zero hFourFive hTriFree hw xw single hu ux wu
  have least := secondLoad hxMated iso ux hw xw wu.symm
  obtain ⟨z,b,zb,flanks⟩ := singletonFlanks C hxClosed hxMated hw xw single hu ux wu
  obtain ⟨light,_⟩ := sharedLoads C hxMated zero hFourFive hTriFree hw xw iso ux wu zb
    (fun v hv => ⟨(flanks v hv).1,(flanks v hv).2.1,(flanks v hv).2.2.1⟩)
  have le := noRaisedSecond C hxClosed hxMated zero hFourFive hTriFree hw xw single iso ux wu
  have localMin (v) (uv : M.Y.Adj u v) : M.load u ≤ M.load v := by
    by_cases e : v = w
    · exact e.symm ▸ le
    exact least v uv e
  have exterior (v) (wv : M.Y.Adj w v) (nv : ¬ M.IsUnitVert v) :=
    sharedExteriorLoad hxMated hw xw iso ux wu wv nv
  have bridge := uniqueBridge hxMated zero hFourFive hTriFree hw xw iso ux wu single zb
    (fun v hv => ⟨(flanks v hv).1,(flanks v hv).2.1,(flanks v hv).2.2.1⟩)
  have otherClique : M.Y.IsClique {v | M.Y.Adj u v ∧ M.Y.Adj w v} := by
    intro r hr t ht rt
    by_contra miss
    obtain ⟨_,_,_,R,_,_,_,m,q,_⟩ :=
      master_nonedge_merger_suppression M u w r t ∅ hu hw wu.symm rt miss
        hr.1 ht.1 hr.2 ht.2 (by simp) (by simp)
    have xu := iso.2 x hxMated.1
    have xr : x ≠ r := fun e => xu (e.symm ▸ hr.1)
    have xt : x ≠ t := fun e => xu (e.symm ▸ ht.1)
    let i : R.FVert := ⟨x,(m x).mpr ⟨ux.symm,xw.ne,xr,xt⟩⟩
    have eq := outsideDegree M R.fVerts {u,w,r,t} (by simp [m,not_or]) i
    rw [card_filter, sum_insert (by simp [wu.ne',hr.1.ne,ht.1.ne]),
      sum_insert (by simp [hr.2.ne,ht.2.ne]),sum_pair rt,
      adj_comm (u := i.val) (v := r),adj_comm (u := i.val) (v := t)] at eq
    change deg R.F i + _ = _ at eq
    have p : 1 ≤ R.cDemand i := R.pos_demands i
    unfold ProperChargedRestriction.cDemand at p
    rw [q] at p
    have d : M.demand i.val = 1 := hxMated.1
    unfold LoadedMinFailure.demand at d
    simp only [show i.val = x from rfl,xw,mt Adj.symm xu,notMem_empty,↓reduceIte] at p d eq
    split_ifs at eq p <;> omega
  exact ⟨five,single,light,exterior,u,iso,ux,wu,unique,localMin,bridge,otherClique,z,b,zb,flanks⟩

/-- **Lemma: Unrestricted Coverage of
    Triangle-Free Mated Closed Four- and Five-Center Owners.** -/
theorem mated_four_five_triangle_free_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (hxClosed : C.IsClosedUnit x) (hxMated : M.IsMatedUnit x)
    (hFourFive : (M.centers.filter (M.Y.Adj x)).card ∈ ({4, 5} : Finset ℕ))
    (hTriFree : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert)) :
    M.load x = 0 ∧
    ∀ w : M.Vert, M.IsDoubleVert w → M.Y.Adj x w →
      ((∃ w' : M.Vert, M.IsDoubleVert w' ∧ M.Y.Adj x w' ∧ M.Y.Adj w w') → M.IsPrivateTo w x) ∧
      Nat.card { w' : M.Vert // M.IsDoubleVert w' ∧ M.Y.Adj x w' ∧ M.Y.Adj w w' } ≤ 1 := by
  classical
  have zero := mateZero C hxClosed hxMated hFourFive
  refine ⟨zero, fun w hw xw => ⟨?_, mateMatching hxMated hTriFree hw xw⟩⟩
  rintro ⟨a, ha, xa, wa⟩
  exact pairPrivacy C hxClosed hxMated zero hFourFive hTriFree hw ha xw xa wa

/-- **Lemma: Low-Center Exclusive
    $1/2$ Raises, $(A, B) = (1, 5)$ Exclusion, and Tight-Overrun Broken Double-Flanked Sector.** -/
theorem low_center_exclusive_raises_and_gap_separation {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) (z : M.Vert) (hz : M.IsLowCenter z) :
    -- (1) At l_z >= 6 and p_z = 0, no isolated unloaded unit x at z can claim a Rule-2 raise
    --     (two exclusive common doubles at z), ruling out (A, B) = (1, 5):
    (M.load z = 0 → 6 ≤ M.unitDeg z →
      ∀ x a b : M.Vert,
        M.IsIsolatedUnit x → M.load x = 0 → M.Y.Adj z x →
        M.IsDoubleVert a → M.IsDoubleVert b → a ≠ b →
        M.Y.Adj x a → M.Y.Adj x b → M.Y.Adj z a → M.Y.Adj z b →
        ¬ (M.IsExclusiveAt z a x ∧ M.IsExclusiveAt z b x)) ∧
    -- (2) At l_z >= 4, every tight overrun beyond 12 sixth-points is <= 1/6, occurs only at
    --     p_z = 0 with l_z in {4, 5, 6}, and produces a broken double-flanked sector at z:
    (4 ≤ M.unitDeg z →
      ∀ A B C_one d : ℕ,
        (M.unitDeg z = 4 → A ≤ 4 ∧ d + 2 * A ≤ 9 - M.load z) →
        (5 ≤ M.unitDeg z → A + B + C_one ≤ M.unitDeg z ∧
          2 * (3 * A + 2 * B + C_one) + C_one + 2 * d ≤ 26 - 2 * M.load z) →
        (M.unitDeg z ≥ 6 → A = 0) →
        (((if M.unitDeg z = 4 then (8 + A : ℕ) else 3 * A + 2 * B + C_one) : ℚ) / 6 +
          (d : ℚ) / 16 ≤ 2 + (1 : ℚ) / 6)) := by
  constructor
  · intro _ h x a b hx hp hzx
    exact (double_with_unit_edge_and_leaves_potential M).2 x z a b hx hp hz hzx.symm h
  intro hl A B C_one d h4 h5 _
  have bound : 8 * (if M.unitDeg z = 4 then (8 + A : ℕ) else 3*A + 2*B + C_one) + 3*d ≤ 104 := by
    split
    next e => obtain ⟨_, _⟩ := h4 e; omega
    next e => have := (h5 (by omega)).2; omega
  have q : (8 : ℚ) * ↑(if M.unitDeg z = 4 then (8 + A : ℕ) else 3*A + 2*B + C_one) +
      3 * d ≤ 104 := by exact_mod_cast bound
  push_cast at q ⊢
  linarith only [q]

/-- **Lemma: Locally Minimal Isolated Closed
    Four- and Five-Center Owners Have $p_x \le 2$ and Receive Full Coverage $\ge 2$.** -/
theorem remaining_four_five_center_orders_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (hxClosed : C.IsClosedUnit x) (hxIso : M.IsIsolatedUnit x)
    (hFourFive : (M.centers.filter (M.Y.Adj x)).card ∈ ({4, 5} : Finset ℕ))
    (hMin : ∀ v : M.Vert, M.Y.Adj x v → M.load x ≤ M.load v) :
    M.load x ≤ 2 ∧
    ((M.centers.filter (M.Y.Adj x)).card = 4 →
      (∃ ℓ : Fin 2, ∀ z ∈ M.centers.filter (M.Y.Adj x), (C.layerGraph ℓ).Adj x z) →
      M.load x ≤ 1) := by
  constructor
  · by_contra! hg
    exact tooHeavy C hxClosed hFourFive (.inr ⟨hxIso,hg⟩) (fun v hv => hMin v (out.mp hv).1)
  rintro _ ⟨ℓ,hℓ⟩
  by_contra! hg
  have clash (i : Fin 2) (hi : i ≠ ℓ) : False := by
    obtain ⟨z,hz,xz⟩ := bothLayers C hxClosed hxIso hMin hg i
    have e := hℓ z (mem_filter.mpr ⟨hz,C.subY _ xz⟩)
    have hd := C.layers_disjoint
    rw [SimpleGraph.disjoint_left] at hd
    fin_cases i <;> fin_cases ℓ <;> first | exact hi rfl | exact hd x z xz e | exact hd x z e xz
  fin_cases ℓ
  · exact clash 1 (by decide)
  · exact clash 0 (by decide)

end EarthMoon
