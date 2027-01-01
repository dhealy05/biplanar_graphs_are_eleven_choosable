import EarthMoon.Local.LowerNeighbor
import EarthMoon.Local.DoubleLinks
import EarthMoon.Local.LeafAndPath
import EarthMoon.Local.ExcessTwelveThirteen

/-!
# Double-Triangle Exclusivity, Private Triangle Members, and Charged Unit Edges

Main declarations:
- `EarthMoon.shared_double_triangle_isolated_units`
- `EarthMoon.double_triangle_spokes_exclusive_le_four`
- `EarthMoon.double_triangle_two_private_members`
- `EarthMoon.charged_unit_edge_four_active_neighbors`
-/

namespace EarthMoon

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

namespace DoubleTri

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

private lemma path3 {W : Type*} {G : SimpleGraph W} {a b c : W}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) (hn : ¬ G.Adj a c) :
    IsInducedPath G [a,b,c] := by
  refine ⟨by simp [hab.ne,hac,hbc.ne], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hab,hab.symm,hbc,hbc.symm,hn,show ¬ G.Adj c a from mt Adj.symm hn]

private lemma dropPair {x i j : M.Vert} (R : ProperChargedRestriction M)
    (hv : ∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ i ∧ u ≠ j)
    (hq : ∀ u : R.FVert, R.charge u = M.load u.1 +
      ((if M.Y.Adj i u.1 then 1 else 0) + (if M.Y.Adj j u.1 then 1 else 0)))
    (hxi : M.Y.Adj x i) (hxj : M.Y.Adj x j) (hij : i ≠ j) :
    4 ≤ R.fVerts.card ∧ ∀ u : R.FVert,
      M.demand u.val = R.cDemand u + (if M.Y.Adj x u.val then 1 else 0) := by
  classical
  have h : (univ : Finset M.Vert) = insert x (insert i (insert j R.fVerts)) := by
    ext z
    simp only [mem_univ, mem_insert, hv]
    tauto
  have hx : x ∉ insert i (insert j R.fVerts) := by simp [hv,hxi.ne,hxj.ne]
  have hi : i ∉ insert j R.fVerts := by simp [hv,hij]
  have hj : j ∉ R.fVerts := by simp [hv]
  constructor
  · have e := sizeUniv M
    rw [h, card_insert_of_notMem hx, card_insert_of_notMem hi,card_insert_of_notMem hj] at e
    have := sizeY M
    omega
  intro u
  unfold LoadedMinFailure.demand ProperChargedRestriction.cDemand ProperChargedRestriction.F
  rw [degSub, degAll, h, neighInsert _ _ _ _ hx, neighInsert _ _ _ _ hi,
    neighInsert _ _ _ _ hj, hq]
  split_ifs <;> omega

private lemma dropMate {x m i j : M.Vert} (R : ProperChargedRestriction M)
    (hv : ∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ m ∧ u ≠ i ∧ u ≠ j)
    (hq : ∀ u : R.FVert, R.charge u = M.load u.1 +
      ((if M.Y.Adj i u.1 then 1 else 0) + (if M.Y.Adj j u.1 then 1 else 0)))
    (hxi : M.Y.Adj x i) (hxj : M.Y.Adj x j) (hij : i ≠ j)
    (hxm : M.Y.Adj x m) (hmi : m ≠ i) (hmj : m ≠ j) (u : R.FVert) :
    M.demand u.val = R.cDemand u + (if M.Y.Adj x u.val then 1 else 0) +
      (if M.Y.Adj m u.val then 1 else 0) := by
  classical
  have h : (univ : Finset M.Vert) = insert x (insert m (insert i (insert j R.fVerts))) := by
    ext z
    simp only [mem_univ, mem_insert, hv]
    tauto
  unfold LoadedMinFailure.demand ProperChargedRestriction.cDemand ProperChargedRestriction.F
  rw [degSub, degAll, h, neighInsert _ _ _ _ (by simp [hv,hxi.ne,hxj.ne,hxm.ne]),
    neighInsert _ _ _ _ (by simp [hv,hmi,hmj]),neighInsert _ _ _ _ (by simp [hv,hij]),
    neighInsert _ _ _ _ (by simp [hv]), hq]
  split_ifs <;> omega

private structure Tri (x : M.Vert) (A : Finset M.Vert) : Prop where
  unit : M.IsUnitVert x
  card : A.card = 3
  sub : ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj x w
  tri : M.Y.IsClique (A : Set M.Vert)

end
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x y a b c : M.Vert} {A : Finset M.Vert} (t : Tri M x A)
include t

private lemma Tri.out : x ∉ A := fun h => (t.sub x h).2.ne rfl

private lemma Tri.center {r : M.Vert} (hr : r ∉ A) (hxr : M.Y.Adj x r)
    (h : ∃ w ∈ A, M.Y.Adj r w) : M.IsCenterVert r ∧ ∀ w ∈ A, M.Y.Adj r w := by
  classical
  obtain ⟨u,hu,hru⟩ := h
  obtain ⟨du,xu⟩ := t.sub u hu
  have all (v) (hv : v ∈ A) : M.Y.Adj r v := by
    by_contra hn
    have huv : u ≠ v := by rintro rfl; contradiction
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((A.erase u).erase v).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm,hv⟩),card_erase_of_mem hu,t.card]; decide)
    obtain ⟨hwv,hw⟩ := mem_erase.mp hw
    obtain ⟨hwu,hw⟩ := mem_erase.mp hw
    have he := master_nonedge_merger_suppression M x u r v ∅ t.unit du xu
      (ne_of_mem_of_not_mem hv hr).symm hn hxr (t.sub v hv).2 hru.symm (t.tri hu hv huv)
      (by simp) (by simp)
    exact he.2.2.1 w (ne_of_mem_of_not_mem hw hr) hwv (t.sub w hw).1
      ⟨(t.sub w hw).2,t.tri hu hw hwu.symm⟩
  refine ⟨?_,all⟩
  have nr : ¬ M.IsUnitVert r := fun h' =>
    ((short_clique_boundary M).2 x r t.unit h' hxr).1 u du ⟨xu,hru⟩
  have nd : ¬ M.IsDoubleVert r := by
    intro h'
    have k := unit_double_neighbors_clique_le_three M x t.unit (insert r A)
      (by intro w hw; rcases mem_insert.mp hw with rfl|h; exact ⟨h',hxr⟩; exact t.sub w h) (by rw [coe_insert]; exact t.tri.insert fun w hw _ => all w hw)
    rw [card_insert_of_notMem hr,t.card] at k
    contradiction
  have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 r).1
  unfold LoadedMinFailure.IsCenterVert
  unfold LoadedMinFailure.IsUnitVert at nr
  unfold LoadedMinFailure.IsDoubleVert at nd
  omega

private lemma Tri.link (r s : M.Vert) (hr : r ∉ A) (hs : s ∉ A)
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (ra : ∀ w ∈ A, M.Y.Adj r w) (sa : ∀ w ∈ A, M.Y.Adj s w) (hne : r ≠ s) :
    M.Y.Adj r s := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (by rw [t.card]; decide : 1 < A.card)
  by_contra hn
  have h := master_nonedge_merger_suppression M x u r s ∅ t.unit (t.sub u hu).1 (t.sub u hu).2
    hne hn xr xs (ra u hu).symm (sa u hu).symm (by simp) (by simp)
  exact h.2.2.1 v (ne_of_mem_of_not_mem hv hr) (ne_of_mem_of_not_mem hv hs)
    (t.sub v hv).1 ⟨(t.sub v hv).2,t.tri hu hv huv⟩

private lemma Tri.exterior :
    Nat.card { z : M.Vert // z ∉ A ∧ M.Y.Adj x z ∧ ∃ w ∈ A, M.Y.Adj z w } ≤ 4 ∧
      M.Y.IsClique { z : M.Vert | z ∉ A ∧ M.Y.Adj x z ∧ ∃ w ∈ A, M.Y.Adj z w } := by
  classical
  let P := fun z => z ∉ A ∧ M.Y.Adj x z ∧ ∃ w ∈ A, M.Y.Adj z w
  have k : M.Y.IsClique {z | P z} := fun r hr s hs e => t.link r s hr.1 hs.1 hr.2.1 hs.2.1
    (t.center hr.1 hr.2.1 hr.2.2).2 (t.center hs.1 hs.2.1 hs.2.2).2 e
  refine ⟨?_,k⟩
  let B := univ.filter P
  have p (u) (h : u ∈ B) : P u := (mem_filter.mp h).2
  have ab : M.Y.IsClique (↑(A ∪ B) : Set M.Vert) := by
    intro u hu v hv e
    rcases mem_union.mp hu with h|h <;> rcases mem_union.mp hv with g|g
    · exact t.tri h g e
    · obtain ⟨n,a,b⟩ := p v g
      exact ((t.center n a b).2 u h).symm
    · obtain ⟨n,a,b⟩ := p u h
      exact (t.center n a b).2 v g
    · exact k (p u h) (p v g) e
  have l (u) (h : u ∈ A ∪ B) : M.Y.Adj x u := (mem_union.mp h).elim
    (fun g => (t.sub _ g).2) (fun g => (p u g).2.1)
  have H := cliqueBound M (insert x (A ∪ B)) (by
    rw [coe_insert]; exact ab.insert fun u hu _ => l u hu)
  rw [card_insert_of_notMem (fun h => (l x h).ne rfl),
    card_union_of_disjoint (disjoint_left.mpr fun _ h g => (p _ g).1 h),t.card] at H
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  change B.card ≤ 4
  omega

private lemma Tri.remote
    (hc : 8 ≤ Nat.card {v : M.Vert // ¬M.IsUnitVert v ∧ M.Y.Adj x v}) :
    ∃ r : M.Vert, ¬M.IsUnitVert r ∧ M.Y.Adj x r ∧ r ∉ A ∧ ∀ u ∈ A, ¬M.Y.Adj r u := by
  classical
  by_contra! hf
  have he := t.exterior.1
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at he hc
  have H := card_le_card (show (univ.filter fun v => ¬M.IsUnitVert v ∧ M.Y.Adj x v) ⊆
      A ∪ (univ.filter fun z => z ∉ A ∧ M.Y.Adj x z ∧ ∃ w ∈ A, M.Y.Adj z w) by
    intro v hv
    obtain ⟨_,n,h⟩ := mem_filter.mp hv
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun g =>
      mem_filter.mpr ⟨mem_univ _,g,h,hf v n h g⟩))
  have := H.trans (card_union_le _ _)
  rw [t.card] at this
  omega

private lemma Tri.two (ha : a ∈ A) :
    ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨b,hb,c,hc,e⟩ := one_lt_card.mp (show 1 < (A.erase a).card by
    rw [card_erase_of_mem ha,t.card]; decide)
  exact ⟨b,mem_of_mem_erase hb,c,mem_of_mem_erase hc,(mem_erase.mp hb).1.symm,
    (mem_erase.mp hc).1.symm,e⟩

private lemma Tri.noUnit (ha : a ∈ A) : ¬M.IsUnitVert a := by
  have d : M.demand a = 2 := (t.sub a ha).1
  simp [LoadedMinFailure.IsUnitVert,d]

private lemma Tri.miss (hy : M.IsUnitVert y) (ha : a ∈ A) (hya : M.Y.Adj y a) :
    ¬M.Y.Adj x y := fun e =>
  ((short_clique_boundary M).2 x y t.unit hy e).1 a (t.sub a ha).1 ⟨(t.sub a ha).2,hya⟩

private lemma Tri.only (hy : M.IsUnitVert y) (hne : y ≠ x)
    (ha : a ∈ A) (hya : M.Y.Adj y a) (hb : b ∈ A) (hab : a ≠ b) : ¬ M.Y.Adj y b := by
  classical
  intro hyb
  have h := common_double_clique_lt_demand_sum M x y hne.symm (t.miss hy ha hya) {a,b}
    (by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact ⟨(t.sub _ ha).1,(t.sub _ ha).2,hya⟩
      · exact ⟨(t.sub _ hb).1,(t.sub _ hb).2,hyb⟩)
    (by simp [t.tri ha hb hab])
  simp [hab,show M.demand x = 1 from t.unit,show M.demand y = 1 from hy] at h

private lemma Tri.iso (hy : M.IsUnitVert y) (hne : y ≠ x)
    (ha : a ∈ A) (hya : M.Y.Adj y a) : M.IsIsolatedUnit x := by
  classical
  refine ⟨t.unit,fun m hm hxm => ?_⟩
  obtain ⟨b,hb,c,hc,hab,hac,hbc⟩ := t.two ha
  obtain ⟨r,nr,xr,hr,miss⟩ := t.remote
    (le_trans (by decide) ((unit_edge_loads_le_one M).2.1 x ⟨t.unit,m,hm,hxm⟩))
  have mb : m ≠ b := fun e => t.noUnit hb (e ▸ hm)
  have mr : m ≠ r := fun e => nr (e ▸ hm)
  have br := ne_of_mem_of_not_mem hb hr
  have xb := (t.sub b hb).2
  obtain ⟨R,_,_,_,hv,hq,hp⟩ := matched_unit_pair_path_endpoints_zero M x m b r
    t.unit hm hxm (t.noUnit hb) nr br (mt Adj.symm (miss b hb)) xb xr
  have hd := dropMate M R hv hq xb xr br hxm mb mr
  have mk (w) (hw : w ∈ A) (hwb : w ≠ b) : ∃ v : R.FVert, v.val = w ∧ R.IsCUnit v := by
    have xw := (t.sub _ hw).2
    have mw := t.miss hm hw
    have hn : ¬ M.Y.Adj m w := fun h => mw h hxm
    let v : R.FVert := ⟨w,(hv w).mpr ⟨xw.ne.symm,fun e => t.noUnit hw (e.symm ▸ hm),
      hwb,ne_of_mem_of_not_mem hw hr⟩⟩
    have h := hd v
    change M.demand w = _ + (if M.Y.Adj x w then _ else _) + (if M.Y.Adj m w then _ else _) at h
    simp only [xw,hn,↓reduceIte,show M.demand w = 2 from (t.sub _ hw).1] at h
    exact ⟨v,rfl,show R.cDemand v = 1 by omega⟩
  obtain ⟨u,rfl,hu⟩ := mk a ha hab
  obtain ⟨v,rfl,hv'⟩ := mk c hc hbc.symm
  have xy := t.miss hy ha hya
  have ym : y ≠ m := by rintro rfl; contradiction
  have my : ¬ M.Y.Adj m y := by
    intro e
    have h := (unit_sites_matching M).1 m hm
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff] at h
    exact hne (congrArg Subtype.val (h ⟨y,hy,e⟩ ⟨x,t.unit,hxm.symm⟩))
  let l : R.FVert := ⟨y,(hv y).mpr ⟨hne,ym,fun e => t.noUnit hb (e ▸ hy),fun e => nr (e ▸ hy)⟩⟩
  have hl : R.IsCUnit l := by
    have h := hd l
    simp only [l,xy,my,↓reduceIte,show M.demand y = 1 from hy] at h
    exact show R.cDemand l = 1 by simpa [l] using h.symm
  have path := path3 (G := R.F) (a := l) (b := u) (c := v) hya (t.tri ha hc hac)
    (fun e => t.noUnit hc ((show y = v.val from congrArg Subtype.val e) ▸ hy))
    (t.only hy hne ha hya hc hac)
  have h := (hp l u v hl hu hv' path).2
  rw [hq,ite_eq_left (t.tri hb hc hbc)] at h
  omega

private lemma Tri.minLoad (hx : M.IsIsolatedUnit x) (hy : M.IsUnitVert y) (hne : y ≠ x)
    (ha : a ∈ A) (hya : M.Y.Adj y a) (s : M.Vert) (xs : M.Y.Adj x s) :
    M.load x ≤ M.load s := by
  classical
  by_contra! hl
  obtain ⟨b,hb,c,hc,hab,hac,hbc⟩ := t.two ha
  have aux (r w : M.Vert) (xr : M.Y.Adj x r) (lr : M.load r < M.load x)
      (ar : a ≠ r) (hw : w ∈ A) (aw : a ≠ w) (wr : w ≠ r) : False := by
    obtain ⟨_,_,_,R,hH,hv,hq,_⟩ := lower_neighbor_release M x r hx xr lr
    have hd := demandDrop M R hv hq xr
    have yr : y ≠ r := by rintro rfl; exact hx.2 _ hy xr
    let l : R.FVert := ⟨y,(hv _).mpr ⟨hne,yr⟩⟩
    let u : R.FVert := ⟨a,(hv _).mpr ⟨(t.sub a ha).2.ne.symm,ar⟩⟩
    let v : R.FVert := ⟨w,(hv _).mpr ⟨(t.sub w hw).2.ne.symm,wr⟩⟩
    have hl' : R.IsCUnit l := by
      simpa [ProperChargedRestriction.IsCUnit,l,hx.2 _ hy,show M.demand y = 1 from hy]
        using (hd l).symm
    have hu : R.IsCUnit u := by
      simpa [show ∀ n : ℤ, n + 1 = 2 ↔ n = 1 by omega,ProperChargedRestriction.IsCUnit,u,(t.sub _ ha).2,show M.demand a = 2 from
        (t.sub _ ha).1] using (hd u).symm
    have hv' : R.IsCUnit v := by
      simpa [show ∀ n : ℤ, n + 1 = 2 ↔ n = 1 by omega,ProperChargedRestriction.IsCUnit,v,(t.sub _ hw).2,show M.demand w = 2 from
        (t.sub _ hw).1] using (hd v).symm
    exact t.only hy hne ha hya hw aw ((excess_twelve_unit_cliques_and_double_indep M R hH).1
      l u v hl' hu hv' (fun e => t.noUnit hw ((show y = w from congrArg Subtype.val e) ▸ hy))
      hya (t.tri ha hw aw))
  by_cases e : a = s
  · subst s
    have h := (lower_neighbor_release M x a hx xs hl).2.2.1 b (t.sub _ hb).2
    exact aux b c (t.sub _ hb).2 (by
      have : ¬0 < M.load b := fun l => h l (t.tri ha hb hab)
      omega) hab hc hac hbc.symm
  by_cases g : b = s
  · exact aux s c xs hl e hc hac (g ▸ hbc.symm)
  exact aux s b xs hl e hb hab g

private lemma Tri.zero (hx : M.IsIsolatedUnit x) (hy : M.IsUnitVert y) (hne : y ≠ x)
    (ha : a ∈ A) (hya : M.Y.Adj y a) : M.load x = 0 := by
  classical
  by_contra hn
  obtain ⟨b,hb,c,hc,hab,hac,hbc⟩ := t.two ha
  have hmin := t.minLoad hx hy hne ha hya
  have hl : M.load x ≤ 1 := by
    by_contra! h
    have k := local_min_load_two_double_matching M x hx h hmin a (t.sub _ ha).1 (t.sub _ ha).2
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff] at k
    exact hbc (congrArg Subtype.val (k ⟨b,(t.sub _ hb).1,(t.sub _ hb).2,t.tri ha hb hab⟩
      ⟨c,(t.sub _ hc).1,(t.sub _ hc).2,t.tri ha hc hac⟩))
  obtain ⟨r,_,xr,hr,miss⟩ := t.remote (by
    have he : {v : M.Vert // ¬M.IsUnitVert v ∧ M.Y.Adj x v} ≃ M.Y.neighborSet x :=
      ⟨fun v => ⟨v.val,v.2.2⟩,fun v => ⟨v.val,fun h => hx.2 v.val h v.property,v.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr he]
    change 8 ≤ deg M.Y x
    have h := hx.1
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at h
    omega)
  have br := ne_of_mem_of_not_mem hb hr
  have xb := (t.sub b hb).2
  obtain ⟨R,hH,_,hv,hq⟩ := (residual_unit_leaf_potential M).2.2 x b r hx br
    (mt Adj.symm (miss b hb)) xb xr
  obtain ⟨h4,hd⟩ := dropPair M R hv hq xb xr br
  have h16 : R.H ≤ 16 := by
    have := hmin b xb
    have := hmin r xr
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1
    omega
  have mk (w) (hw : w ∈ A) (hwb : w ≠ b) :
      ∃ v : R.FVert, v.val = w ∧ R.IsCUnit v ∧ 2 ≤ R.charge v := by
    have xw := (t.sub _ hw).2
    let v : R.FVert := ⟨w,(hv w).mpr ⟨xw.ne.symm,hwb,ne_of_mem_of_not_mem hw hr⟩⟩
    refine ⟨v,rfl,?_,?_⟩
    · simpa [show ∀ n : ℤ, n + 1 = 2 ↔ n = 1 by omega,ProperChargedRestriction.IsCUnit,v,xw,show M.demand w = 2 from
        (t.sub _ hw).1] using (hd v).symm
    · have := hmin w xw
      simp only [hq,v,t.tri hb hw hwb.symm,↓reduceIte]
      omega
  obtain ⟨u,rfl,hu,qu⟩ := mk a ha hab
  obtain ⟨v,rfl,hw,qv⟩ := mk c hc hbc.symm
  have yr : y ≠ r := by rintro rfl; exact hx.2 _ hy xr
  let l : R.FVert := ⟨y,(hv _).mpr ⟨hne,fun e => t.noUnit hb (e ▸ hy),yr⟩⟩
  have hl' : R.IsCUnit l := by
    simpa [ProperChargedRestriction.IsCUnit,l,hx.2 _ hy,show M.demand y = 1 from hy]
      using (hd l).symm
  have path := path3 (G := R.F) (a := l) (b := u) (c := v) hya (t.tri ha hc hac)
    (fun e => t.noUnit hc ((show y = v.val from congrArg Subtype.val e) ▸ hy))
    (t.only hy hne ha hya hc hac)
  have k := (three_unit_path_charge_thresholds M R h4 l u v hl' hu hw path).2.2 h16
  suffices hh : ∀ w : R.FVert, R.IsCUnit w → ¬(R.F.Adj w l ∧ R.F.Adj w u) ∧
      ¬(R.F.Adj w u ∧ R.F.Adj w v) by
    have := (k hh).2
    omega
  intro w cw
  have d := hd w
  rw [show R.cDemand w = 1 from cw] at d
  have wx := ((hv w.val).mp w.property).1
  by_cases xw : M.Y.Adj x w.val
  · have dw : M.IsDoubleVert w.val := by simpa [xw,LoadedMinFailure.IsDoubleVert,LoadedMinFailure.IsUnitVert] using d
    have mem (g : R.F.Adj w u) : w.val ∈ A := by
      by_contra out
      have e := (t.center out xw ⟨_,ha,g⟩).1
      unfold LoadedMinFailure.IsCenterVert at e
      unfold LoadedMinFailure.IsDoubleVert at dw
      omega
    constructor
    · rintro ⟨f,g⟩
      exact t.only hy hne ha hya (mem g)
        (fun e => g.ne (Subtype.ext e.symm)) (Adj.symm (G := M.Y) f)
    · rintro ⟨f,g⟩
      have sub : ({u.val,v.val,b,w.val} : Finset M.Vert) ⊆ A := by
        simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨ha,hc,hb,mem f⟩
      have e := card_le_card sub
      have uw : u.val ≠ w.val := fun e => f.ne (Subtype.ext e.symm)
      have vw : v.val ≠ w.val := fun e => g.ne (Subtype.ext e.symm)
      simp [hac,hab,hbc.symm,uw,vw,((hv w.val).mp w.property).2.1.symm,t.card] at e
  · have uw : M.IsUnitVert w.val := by simpa [xw,LoadedMinFailure.IsDoubleVert,LoadedMinFailure.IsUnitVert] using d
    constructor
    · rintro ⟨f,g⟩
      exact ((short_clique_boundary M).2 w.val y uw hy f).1 _ (t.sub _ ha).1 ⟨g,hya⟩
    · rintro ⟨f,g⟩
      exact t.only uw wx ha f hc hac g

private lemma Tri.mateMiss (hx : M.IsIsolatedUnit x) (hy : M.IsUnitVert y) (hne : y ≠ x)
    (ha : a ∈ A) (hya : M.Y.Adj y a) {m : M.Vert} (hm : M.IsUnitVert m) (ym : M.Y.Adj y m)
    (hb : b ∈ A) : ¬ M.Y.Adj m b := by
  classical
  intro mb
  by_cases ab : a = b
  · subst b
    exact ((short_clique_boundary M).2 y m hy hm ym).1 a (t.sub _ ha).1 ⟨hya,mb⟩
  let G := M.Y.induce (M.units : Set M.Vert)
  let X : ↥M.units := ⟨x,by simpa only [LoadedMinFailure.units,mem_filter,mem_univ,true_and]
    using t.unit⟩
  let Y : ↥M.units := ⟨y,by simpa only [LoadedMinFailure.units,mem_filter,mem_univ,true_and]
    using hy⟩
  let Z : ↥M.units := ⟨m,by simpa only [LoadedMinFailure.units,mem_filter,mem_univ,true_and]
    using hm⟩
  have k := double_pair_unit_connections_le_two M a b (t.sub _ ha).1 (t.sub _ hb).1 ab
  dsimp only at k
  rw [ite_eq_left (t.tri ha hb ab),Nat.card_eq_fintype_card] at k
  have h := Fintype.card_le_one_iff.mp (Nat.le_of_add_le_add_left (show 1 + _ ≤ 1 + 1 from k))
  have e : G.connectedComponentMk X = G.connectedComponentMk Y :=
    congrArg Subtype.val (h ⟨_,⟨X,rfl,(t.sub _ ha).2.symm⟩,⟨X,rfl,(t.sub _ hb).2.symm⟩⟩
      ⟨_,⟨Y,rfl,hya.symm⟩,⟨Z,ConnectedComponent.sound
        (Adj.reachable (G := G) (u := Z) (v := Y) ym.symm),mb.symm⟩⟩)
  have iso : ∀ z, G.Reachable X z → X = z := by
    intro z hz
    rw [reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => rfl
    | @tail v w _ f ih =>
      subst v
      exact False.elim (hx.2 _ (mem_filter.mp w.property).2 f)
  exact hne (congrArg Subtype.val (iso Y (ConnectedComponent.exact e)).symm)

end

section
variable {V : Type*} [Fintype V]


private theorem deg_ind (G : SimpleGraph V) (S : Finset V) (v : ↥S) :
    deg (G.induce (S : Set V)) v = degIn G S v := by
  apply Nat.card_congr
  exact ⟨fun w => ⟨w.1.1, w.1.2, w.2⟩, fun w => ⟨⟨w.1,w.2.1⟩, w.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem deg_univ (G : SimpleGraph V) (v : V) : degIn G univ v = deg G v :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_right (mem_univ _))

private theorem handshake (G : SimpleGraph V) :
    ∑ v, deg G v = 2 * numEdges G := by
  simpa only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    edgeFinset_card] using G.sum_degrees_eq_twice_card_edges

private theorem handshake_in (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, degIn G S v = 2 * inducedEdges G S := by
  rw [sum_subtype S (p := fun v => v ∈ S) (fun _ => Iff.rfl)]
  have h := handshake (G.induce (S : Set V))
  simp only [deg_ind] at h
  exact h

private theorem edges_univ (G : SimpleGraph V) : inducedEdges G univ = numEdges G := by
  have h := handshake_in G univ
  simp only [deg_univ, handshake] at h
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}

private lemma total (R : ProperChargedRestriction M) : R.piPot univ = R.H := by
  have eq : (∑ v, (deg R.F v : ℤ)) = 2 * (numEdges R.F : ℤ) := by
    exact_mod_cast handshake R.F
  have sz : Fintype.card R.FVert = R.fVerts.card := Fintype.card_coe _
  simp only [ProperChargedRestriction.piPot,ProperChargedRestriction.cDemand,
    ProperChargedRestriction.H,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,sz,edges_univ,eq]
  omega

private lemma noTwoLeaves (R : ProperChargedRestriction M) (hH : R.H ≤ 18)
    (U : Finset R.FVert) (hc : U.card = 3) (ht : R.F.IsClique (U : Set R.FVert))
    (hu : ∀ u ∈ U, R.IsCUnit u) (l r a b : R.FVert)
    (hl : R.IsCUnit l) (hr : R.IsCUnit r) (nl : l ∉ U) (nr : r ∉ insert l U)
    (ha : a ∈ U) (hb : b ∈ insert l U)
    (el : ∀ u ∈ U, R.F.Adj l u ↔ u = a)
    (er : ∀ u ∈ insert l U, R.F.Adj r u ↔ u = b) : False := by
  classical
  have conn : (R.F.induce (U : Set R.FVert)).Connected := by
    rw [connected_iff]
    refine ⟨fun u v => ?_,⟨⟨a,ha⟩⟩⟩
    by_cases h : u = v
    · exact h ▸ Reachable.rfl
    exact Adj.reachable (ht u.property v.property (fun e => h (Subtype.ext e)))
  have fl (T : Finset R.FVert) (h : U ⊆ T) : 12 ≤ R.piPot T :=
    (((master_charged_restriction_floor M).2 R).2.1 T).2.2.1 (hc ▸ card_le_card h)
  have first := (residual_unit_leaf_potential M).1 R U 12 l a ⟨a,ha⟩ conn hu
    (fl U Subset.rfl) fl nl ha hl el
  have conn' : (R.F.induce (↑(insert l U) : Set R.FVert)).Connected := by
    rw [coe_insert,← Set.singleton_union]
    exact connected_induce_union (fun i j => by
      have : i = j := Subsingleton.elim _ _
      exact this ▸ Reachable.rfl) conn.preconnected (Set.mem_singleton l) ha ((el a ha).2 rfl)
  have fl' (T : Finset R.FVert) (h : insert l U ⊆ T) : 16 ≤ R.piPot T :=
    first T (insert_subset_iff.mp h).2 (insert_subset_iff.mp h).1
  have second := (residual_unit_leaf_potential M).1 R (insert l U) 16 r b
    ⟨b,hb⟩ conn' (by
      intro v hv
      rcases mem_insert.mp hv with h|h
      · exact h.symm ▸ hl
      exact hu _ h) (fl' _ Subset.rfl) fl' nr hb hr er univ (subset_univ _) (mem_univ _)
  rw [total] at second
  omega

variable {x y a : M.Vert} {A : Finset M.Vert} (t : Tri M x A)
include t

private lemma Tri.nonedge (h0 : M.load x = 0) :
    ∃ i j : M.Vert, i ∉ A ∧ j ∉ A ∧ i ≠ j ∧ M.Y.Adj x i ∧ M.Y.Adj x j ∧ ¬ M.Y.Adj i j := by
  classical
  let N := neigh M univ x
  have h : N.card = 11 := by
    have hx := t.unit
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
    rw [degAll,h0] at hx
    unfold N
    omega
  have e (u) (hu : u ∈ N \ A) : M.Y.Adj x u := (mem_filter.mp (mem_sdiff.mp hu).1).2
  by_contra! hn
  have c : M.Y.IsClique (↑(N \ A) : Set M.Vert) := by
    intro i hi j hj ij
    exact hn i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 ij (e i hi) (e j hj)
  have k := cliqueBound M (insert x (N \ A))
    (by rw [coe_insert]; exact c.insert (fun u hu _ => e u hu))
  rw [card_insert_of_notMem (fun g => (e x g).ne rfl),
    card_sdiff_of_subset (show A ⊆ N from fun u hu =>
      mem_filter.mpr ⟨mem_univ _,(t.sub _ hu).2⟩),h,t.card] at k
  contradiction

private lemma Tri.leaf (hx : M.IsIsolatedUnit x) (hy : M.IsUnitVert y) (hne : y ≠ x)
    (ha : a ∈ A) (hya : M.Y.Adj y a)
    (hNonEdge : ∃ i j : M.Vert, i ∉ A ∧ j ∉ A ∧ i ≠ j ∧
      M.Y.Adj x i ∧ M.Y.Adj x j ∧ ¬ M.Y.Adj i j) :
    M.IsIsolatedUnit y ∧
    ∀ y' : M.Vert, M.IsUnitVert y' → y' ≠ x → (∃ w ∈ A, M.Y.Adj y' w) → y' = y := by
  classical
  obtain ⟨i,j,ni,nj,ij,xi,xj,nij⟩ := hNonEdge
  obtain ⟨R,_,hH,hv,hq⟩ := (residual_unit_leaf_potential M).2.2 x i j hx ij nij xi xj
  have hd := (dropPair M R hv hq xi xj ij).2
  let U := univ.filter fun v : R.FVert => v.val ∈ A
  have mem (v : R.FVert) : v ∈ U ↔ v.val ∈ A := by simp [U]
  have lift (v) (h : v ∈ A) : v ∈ R.fVerts :=
    (hv v).mpr ⟨(t.sub _ h).2.ne.symm,ne_of_mem_of_not_mem h ni,ne_of_mem_of_not_mem h nj⟩
  have hc : U.card = 3 := by
    rw [← t.card]
    exact card_bij (fun v _ => v.val) (fun _ h => (mem _).mp h)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v h => ⟨⟨v,lift v h⟩,(mem _).mpr h,rfl⟩)
  have ht : R.F.IsClique (U : Set R.FVert) := fun u h v k e =>
    t.tri ((mem u).mp h) ((mem v).mp k) (fun g => e (Subtype.ext g))
  have hu (v) (h : v ∈ U) : R.IsCUnit v := by
    obtain ⟨d,g⟩ := t.sub _ ((mem v).mp h)
    have e := hd v
    rw [ite_eq_left g,show M.demand v.val = 2 from d] at e
    exact show R.cDemand v = 1 by omega
  have old (v) (h : M.IsUnitVert v) (e : v ≠ x) :
      ∃ w : R.FVert, w.val = v ∧ R.IsCUnit w ∧ w ∉ U := by
    let w : R.FVert := ⟨v,(hv v).mpr ⟨e,fun g => hx.2 i (g ▸ h) xi,fun g => hx.2 j (g ▸ h) xj⟩⟩
    refine ⟨w,rfl,?_,fun k => t.noUnit ((mem w).mp k) h⟩
    simpa [w,hx.2 _ h,ProperChargedRestriction.IsCUnit,show M.demand v = 1 from h]
      using (hd w).symm
  let a' : R.FVert := ⟨a,lift a ha⟩
  obtain ⟨l,rfl,hl,nl⟩ := old y hy hne
  have el (u) (h : u ∈ U) : R.F.Adj l u ↔ u = a' := by
    refine ⟨fun f => Subtype.ext (show u.val = a from ?_),by rintro rfl; exact hya⟩
    exact by_contra fun e => t.only hy hne ha hya ((mem _).mp h) (Ne.symm e) f
  have no := noTwoLeaves R hH U hc ht hu l
  have iso : M.IsIsolatedUnit l.val := by
    refine ⟨hy,fun m hm ym => ?_⟩
    have mx : m ≠ x := fun e => hx.2 _ hy (e ▸ ym.symm)
    obtain ⟨r,rfl,hr,nr⟩ := old m hm mx
    apply no r a' l hl hr nl _ ((mem _).mpr ha) (mem_insert_self _ _) el
    · intro u h
      rcases mem_insert.mp h with e|e
      · subst u
        exact iff_of_true ym.symm rfl
      exact iff_of_false (t.mateMiss hx hy hne ha hya hm ym ((mem u).mp e))
        (ne_of_mem_of_not_mem e nl)
    · exact fun h => (mem_insert.mp h).elim
        (fun e => ym.ne (congrArg Subtype.val e.symm)) nr
  refine ⟨iso,?_⟩
  rintro z hz zx ⟨b,hb,zb⟩
  by_contra ne
  obtain ⟨r,rfl,hr,nr⟩ := old z hz zx
  let b' : R.FVert := ⟨b,lift b hb⟩
  refine no r a' b' hl hr nl (fun h => (mem_insert.mp h).elim
    (fun e => ne (congrArg Subtype.val e)) nr) ((mem _).mpr ha)
    (mem_insert_of_mem ((mem _).mpr hb)) el ?_
  intro u h
  rcases mem_insert.mp h with e|e
  · subst u
    exact iff_of_false (fun g => iso.2 r.val hz (Adj.symm (G := R.F) g))
      (ne_of_mem_of_not_mem ((mem b').mpr hb) nl).symm
  refine ⟨fun f => Subtype.ext (show u.val = b from ?_),by rintro rfl; exact zb⟩
  exact by_contra fun g => t.only hz zx hb zb ((mem _).mp e) (Ne.symm g) f

end
end DoubleTri

open DoubleTri

/-- **Lemma: Shared Double Triangles Force
    Unloaded Isolated Units Touching at Most One Triangle Vertex.** -/
theorem shared_double_triangle_isolated_units {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x : M.Vert) (hx : M.IsUnitVert x)
    (A : Finset M.Vert) (hCard : A.card = 3)
    (hSub : ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj x w)
    (hTri : M.Y.IsClique (A : Set M.Vert)) :
    (∀ z : M.Vert, z ∉ A → M.Y.Adj x z → (∃ w ∈ A, M.Y.Adj z w) →
      M.IsCenterVert z ∧ ∀ w ∈ A, M.Y.Adj z w) ∧
    (Nat.card { z : M.Vert // z ∉ A ∧ M.Y.Adj x z ∧ ∃ w ∈ A, M.Y.Adj z w } ≤ 4 ∧
      M.Y.IsClique { z : M.Vert | z ∉ A ∧ M.Y.Adj x z ∧ ∃ w ∈ A, M.Y.Adj z w }) ∧
    (∀ y : M.Vert, M.IsUnitVert y → y ≠ x → (∃ w ∈ A, M.Y.Adj y w) →
      M.IsIsolatedUnit x ∧ M.load x = 0 ∧ M.IsIsolatedUnit y ∧
      (A.filter (M.Y.Adj y)).card = 1 ∧
      ∀ y' : M.Vert, M.IsUnitVert y' → y' ≠ x → (∃ w ∈ A, M.Y.Adj y' w) → y' = y) := by
  classical
  have t : Tri M x A := ⟨hx,hCard,hSub,hTri⟩
  refine ⟨fun _ => t.center,t.exterior,?_⟩
  rintro y hy hne ⟨a,ha,hya⟩
  have iso := t.iso hy hne ha hya
  have zero := t.zero iso hy hne ha hya
  obtain ⟨iy,uniq⟩ := t.leaf iso hy hne ha hya (t.nonedge zero)
  refine ⟨iso,zero,iy,card_eq_one.mpr ⟨a,?_⟩,uniq⟩
  ext w
  rw [mem_filter,mem_singleton]
  exact ⟨fun h => by_contra fun e => t.only hy hne ha hya h.1 (Ne.symm e) h.2,
    by rintro rfl; exact ⟨ha,hya⟩⟩


/-- **Lemma: At Least Two Private Members
    in Every Double Triangle at an Isolated Unit With an Exterior Nonedge.** -/
theorem double_triangle_two_private_members {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x : M.Vert) (hx : M.IsIsolatedUnit x)
    (A : Finset M.Vert) (hCard : A.card = 3)
    (hSub : ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj x w)
    (hTri : M.Y.IsClique (A : Set M.Vert))
    (hNonEdge : ∃ i j : M.Vert, i ∉ A ∧ j ∉ A ∧ i ≠ j ∧
      M.Y.Adj x i ∧ M.Y.Adj x j ∧ ¬ M.Y.Adj i j) :
    2 ≤ (A.filter (fun w => M.IsPrivateTo w x)).card := by
  classical
  have t : Tri M x A := ⟨hx.1,hCard,hSub,hTri⟩
  by_cases h : ∃ y, M.IsUnitVert y ∧ y ≠ x ∧ ∃ a ∈ A, M.Y.Adj y a
  · obtain ⟨y,hy,hne,a,ha,hya⟩ := h
    have uniq := (t.leaf hx hy hne ha hya hNonEdge).2
    have sub : A.erase a ⊆ A.filter (fun w => M.IsPrivateTo w x) := by
      intro w hw
      obtain ⟨wa,hw⟩ := mem_erase.mp hw
      refine mem_filter.mpr ⟨hw,fun u hu => ⟨fun e => ?_,by rintro rfl; exact (hSub w hw).2.symm⟩⟩
      by_contra ux
      have uy := uniq u hu ux ⟨w,hw,e.symm⟩
      subst u
      exact t.only hy hne ha hya hw wa.symm e.symm
    exact le_trans (by rw [card_erase_of_mem ha,hCard]) (card_le_card sub)
  · have sub : A ⊆ A.filter (fun w => M.IsPrivateTo w x) := by
      intro w hw
      refine mem_filter.mpr ⟨hw,fun u hu => ⟨fun e => ?_,by rintro rfl; exact (hSub w hw).2.symm⟩⟩
      exact by_contra fun ux => h ⟨u,hu,ux,w,hw,e.symm⟩
    exact le_trans (by rw [hCard]; decide) (card_le_card sub)

namespace DoubleTri

/-! The following local versions of the induced graph transport and charge identities
from LowerNeighbor keep the positive-demand witness as well as the excess bound. -/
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

private noncomputable def ceiling (v : M.Vert) : ℤ := (deg D v.val : ℤ) - 10

private lemma demandLe (v : M.Vert) : M.demand v ≤ ceiling M v := by
  have h : M.load v + deg M.Y v ≤ deg D v.val := M.load_le_deg_loss _
  unfold ceiling LoadedMinFailure.demand
  omega

private lemma degLoss (q : M.Vert → ℕ) (S : Finset M.Vert)
    (hd : ∀ v ∈ S, dem M S q v ≤ ceiling M v) (v : (S : Set M.Vert)) :
    q v.val + deg (subG M S) v ≤ deg D v.val.val := by
  have hh := hd v.val v.property
  rw [← demDegree M q S v, ceiling] at hh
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
    (hd : ∀ v ∈ S, dem M S q v ≤ ceiling M v) (hf : failsOn M S q) :
    ∃ Z ⊆ S, 3 ≤ Z.card ∧ (∀ v ∈ Z, 1 ≤ dem M Z q v) ∧ 12 ≤ over M q Z ∧
      ∀ U : Finset ↥Z, ¬PaysDemands (subG M Z) U (fun v => dem M Z q v.val) := by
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
  refine ⟨Z,hz',hc,fun v hv => ?_,?_,?_⟩
  · rw [← demDegree M _ _ ⟨v,hv⟩]
    exact R.pos_demands ⟨v,hv⟩
  · rw [← potFull]
    exact (floorR M R q (fun _ => rfl) Z Subset.rfl).2 hc
  · erw [show (fun v : ↥Z => dem M Z q v.val) =
        (fun v : ↥Z => (deg (subG M Z) v : ℤ) + q v.val - 10) from
          funext fun v => (demDegree M q Z v).symm]
    exact ht.2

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
  bound : ∀ v ∈ S, d v ≤ ceiling M v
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

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {S U : Finset M.Vert} {q : M.Vert → ℕ} {d : M.Vert → ℤ}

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


end

/-! ### Keep the merged vertex until all identifications have been made -/
section
universe u
variable {V : Type u} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}

private def Hub (M : LoadedMinFailure D) (S : Finset M.Vert) (q m : M.Vert → ℕ) (L : ℕ) :=
  ∃ (B : Type u) (_ : Fintype B) (G : MultiGraph B) (z : B) (f : B → M.Vert) (a : B → ℕ),
    multiGraphCapFails G (fun v => (a v : ℤ)) ∧ L ≤ a z ∧
    (∀ v, v ∈ S ↔ ∃ w, w ≠ z ∧ f w = v) ∧
    (∀ v w, v ≠ z → w ≠ z → f v = f w → v = w) ∧
    (∀ v, v ≠ z → a v = 10 - q (f v) ∧ G.mult z v = m (f v)) ∧
    (∀ v w, v ≠ z → w ≠ z → G.mult v w = if M.Y.Adj (f v) (f w) then 1 else 0)

private noncomputable def inc (M : LoadedMinFailure D) (r v : M.Vert) : ℕ :=
  if M.Y.Adj r v then 1 else 0

variable {S K : Finset M.Vert} {q m : M.Vert → ℕ} {r s : M.Vert} {L : ℕ}

private lemma hubStart (hf : failsOn M S q) (hs : s ∈ S) :
    Hub M (S.erase s) q (inc M s) (10 - q s) := by
  classical
  let z : ↥S := ⟨s,hs⟩
  refine ⟨↥S,inferInstance,simpleMulti (subG M S),z,Subtype.val,fun w => 10 - q w.val,
    toMulti _ _ hf,le_rfl,?_,fun _ _ _ _ h => Subtype.ext h,fun _ _ => ⟨rfl,rfl⟩,
    fun _ _ _ _ => rfl⟩
  intro v
  constructor
  · intro h
    exact ⟨⟨v,mem_of_mem_erase h⟩,fun e => (mem_erase.mp h).1 (congrArg Subtype.val e),rfl⟩
  · rintro ⟨w,h,rfl⟩
    exact mem_erase.mpr ⟨fun e => h (Subtype.ext e),w.property⟩

private lemma Hub.merge (h : Hub M S q m L) (hr : r ∈ S) (hn : m r = 0)
    (hk : M.Y.IsClique (K : Set M.Vert)) (ht : ∀ v ∈ K, M.Y.Adj r v ∧ 1 ≤ m v)
    {L' : ℕ} (hl : L' ≤ L) (hr' : L' ≤ 10 - q r)
    (hk' : ∀ v ∈ K, L' + (10 - q v) ≤ L + (10 - q r)) :
    Hub M (S.erase r) q (fun v => boost M m r v - if v ∈ K then 1 else 0) L' := by
  classical
  obtain ⟨B,inst,G,z,f,a,hf,hL,hS,hi,he,hg⟩ := h
  obtain ⟨x,hxz,hx⟩ := (hS r).mp hr
  let Y := univ.filter fun v => v ≠ z ∧ f v ∈ K
  have hy (v) : v ∈ Y ↔ v ≠ z ∧ f v ∈ K := by simp [Y]
  have hxy : x ∉ Y := fun h => (ht _ ((hy _).mp h).2).1.ne hx.symm
  have hzy : z ∉ Y := fun h => ((hy _).mp h).1 rfl
  have ax : a x = 10 - q r := by rw [(he _ hxz).1,hx]
  let H := max (max (a x) (a z)) (Y.sup a)
  have cap : L' + H ≤ a x + a z := by
    have e : Y.sup a ≤ a x + a z - L' := by
      apply Finset.sup_le
      intro v hv
      obtain ⟨nv,hv⟩ := (hy v).mp hv
      rw [(he v nv).1]
      have := hk' _ hv
      omega
    unfold H
    omega
  have h' := clique_merge_and_cyclic_omissions.1 G a x z Y hf hxz
    (by rw [G.symm,(he x hxz).2,hx,hn]) hxy hzy (by
      intro v hv
      obtain ⟨nv,hv⟩ := (hy v).mp hv
      rw [hg x v hxz nv,(he v nv).2,hx,ite_eq_left (ht _ hv).1]
      exact ⟨le_rfl,(ht _ hv).2⟩) (show H ≤ a x + a z by omega)
  let B' := {v : B // v ≠ x}
  let z' : B' := ⟨z,hxz.symm⟩
  let a' : B' → ℕ := fun v => if v.val = z then a x + a z - H else a v.val
  have ea : (fun v : B' => if v.val = z then ((a x + a z - H : ℕ) : ℤ) else (a v.val : ℤ)) =
      (fun v => (a' v : ℤ)) := by
    funext v
    unfold a'
    split <;> rfl
  dsimp only at h'
  erw [ea] at h'
  refine ⟨B',inferInstance,_,z',fun v => f v.val,a',h',?_,?_,?_,?_,?_⟩
  · change L' ≤ if z = z then _ else _
    rw [ite_eq_left rfl]
    omega
  · intro v
    constructor
    · intro h
      obtain ⟨w,nw,rfl⟩ := (hS v).mp (mem_of_mem_erase h)
      exact ⟨⟨w,fun e => (mem_erase.mp h).1 (e ▸ hx)⟩,
        fun e => nw (congrArg Subtype.val e),rfl⟩
    · rintro ⟨w,nw,rfl⟩
      have ne : w.val ≠ z := fun e => nw (Subtype.ext e)
      exact mem_erase.mpr ⟨fun e => w.property (hi _ _ ne hxz (e.trans hx.symm)),
        (hS _).mpr ⟨_,ne,rfl⟩⟩
  · exact fun v w nv nw e => Subtype.ext (hi _ _ (fun e => nv (Subtype.ext e))
      (fun e => nw (Subtype.ext e)) e)
  · intro v nv
    have vz : v.val ≠ z := fun e => nv (Subtype.ext e)
    have zy : z'.val = z := rfl
    simp only [a',nv.symm,zy,↓reduceIte,(he _ vz).1,(he _ vz).2,hg _ _ hxz vz,hx,hy,
      ne_eq,vz,not_false_eq_true,true_and,boost]
    split <;> omega
  · intro v w nv nw
    have vz : v.val ≠ z := fun e => nv (Subtype.ext e)
    have wz : w.val ≠ z := fun e => nw (Subtype.ext e)
    by_cases e : v = w
    · subst w; simp
    simp only [e,vz,wz,↓reduceIte,hg _ _ vz wz,hy]
    split
    · next h =>
      rw [ite_eq_left (hk h.1.2 h.2.2 (fun h => e (Subtype.ext (hi _ _ vz wz h))))]
      rfl
    · rfl

private lemma Hub.extractEither (h : Hub M S q m L) (p : M.Vert → ℕ)
    (hk : M.Y.IsClique (K : Set M.Vert)) (ht :
      (∀ v ∈ K, 10 - q v ≤ L ∧ 2 ≤ m v) ∨ (∀ v ∈ K, 10 - q v < L ∧ 1 ≤ m v))
    (hc : ∀ v ∈ S, q v + m v ≤ 10)
    (hp : ∀ v ∈ S, p v = q v + (m v - if v ∈ K then 1 else 0)) :
    failsOn M S p := by
  classical
  obtain ⟨B,inst,G,z,f,a,hf,hL,hS,hi,he,hg⟩ := h
  let Y := univ.filter fun v => v ≠ z ∧ f v ∈ K
  have hy (v) : v ∈ Y ↔ v ≠ z ∧ f v ∈ K := by simp [Y]
  have h' := clique_merge_and_cyclic_omissions.2.1 G a z Y hf
    (fun h => ((hy _).mp h).1 rfl) (by
      intro v hv w hw ne
      obtain ⟨nv,hv⟩ := (hy v).mp hv
      obtain ⟨nw,hw⟩ := (hy w).mp hw
      rw [hg _ _ nv nw,ite_eq_left (hk hv hw (fun g => ne (hi v w nv nw g)))])
    (by
      rcases ht with ht | ht
      · left
        intro v hv
        obtain ⟨nv,hv⟩ := (hy v).mp hv
        rw [(he v nv).1,(he v nv).2]
        exact ⟨(ht _ hv).1.trans hL,(ht _ hv).2⟩
      · right
        intro v hv
        obtain ⟨nv,hv⟩ := (hy v).mp hv
        rw [(he v nv).1,(he v nv).2]
        exact ⟨(ht _ hv).1.trans_le hL,(ht _ hv).2⟩)
  let A := {v : B // v ≠ z}
  let J := M.Y.comap (fun v : A => f v.val)
  let e := flatIso M J S (fun v => f v.val)
    (fun v w h => Subtype.ext (hi _ _ v.property w.property h)) (fun _ _ => Iff.rfl)
    (by intro v; simpa [A] using hS v)
  let g : MultiGraph A := {
    mult := fun u v => G.mult u.1 v.1
    symm := fun u v => G.symm _ _
    loopless := fun u => G.loopless _ }
  have eg : g = simpleMulti J := by
    have em : ∀ u v : A, g.mult u v = (simpleMulti J).mult u v :=
      fun u v => hg _ _ u.property v.property
    cases hh : simpleMulti J with
    | mk m' s l =>
      rw [hh] at em
      have eq : (fun u v : A => G.mult u.val v.val) = m' := funext fun u => funext (em u)
      subst m'
      rfl
  refine failIso e (fun v => 10 - p (f v.val)) _ (fun _ => rfl) (fromMulti _ _ ?_)
  rw [← eg]
  change multiGraphCapFails g (fun v => (a v.1 : ℤ) - if v.1 ∈ Y
    then ((G.mult z v.1 - 1 : ℕ) : ℤ) else (G.mult z v.1 : ℤ)) at h'
  convert h' using 1
  funext v
  have h := (hS _).mpr ⟨v.val,v.property,rfl⟩
  have := hc _ h
  rw [(he _ v.property).1,(he _ v.property).2,hp _ h]
  simp only [hy,and_iff_right v.property]
  split_ifs <;> omega

private lemma Hub.extract (h : Hub M S q m L) (p : M.Vert → ℕ)
    (hk : M.Y.IsClique (K : Set M.Vert)) (ht : ∀ v ∈ K, 10 - q v ≤ L ∧ 2 ≤ m v)
    (hc : ∀ v ∈ S, q v + m v ≤ 10)
    (hp : ∀ v ∈ S, p v = q v + (m v - if v ∈ K then 1 else 0)) :
    failsOn M S p := by
  exact h.extractEither p hk (.inl ht) hc hp

private lemma Hub.finish (h : Hub M S q m L) (hc : ∀ v ∈ S, q v + m v ≤ 10) :
    failsOn M S (fun v => q v + m v) :=
  h.extract _ (K := ∅) (by simp) (by simp) hc (by simp)

end

section Four
set_option maxHeartbeats 800000
open MvPolynomial
variable {A : Type*} [Fintype A]

omit [Fintype A] in
private theorem diamondRow (a b c d : A) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) (k : Prop) [Decidable k] :
    ∃ t : A →₀ ℕ, ((X a - X c) * (X a - X d) * (X b - X c) * (X b - X d) *
      (if k then X c - X d else 1) : MvPolynomial A ℚ).coeff t ≠ 0 ∧ (∀ i, 1 ≤ t i) ∧ (k → 2 ≤ t c) := by
  classical
  have eq (m n : A →₀ ℕ) : m = n ↔ m a = n a ∧ m b = n b ∧ m c = n c ∧ m d = n d := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      ext i
      rcases all i with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c (if k then 2 else 1) +
    Finsupp.single d 1,?_,?_,?_⟩
  · by_cases h : k <;>
      simp only [h,ite_true,ite_false,mul_one,mul_sub,sub_mul, X,monomial_mul_monomial,
        AddMonoidAlgebra.coeff_sub_apply,coeff_monomial] <;>
      norm_num [eq,Finsupp.single_apply,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  · intro i
    rcases all i with rfl|rfl|rfl|rfl <;> simp [Finsupp.single_apply] <;> split_ifs <;> omega

  · intro hk
    simp [hk,ac,bc,cd.symm]

private theorem diamondPay (G : SimpleGraph A) (a b c d : A) (ab : a ≠ b) (cd : c ≠ d)
    (ac : G.Adj a c) (ad : G.Adj a d) (bc : G.Adj b c) (bd : G.Adj b d)
    (miss : ¬G.Adj a b) (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (ω : EdgeOrientation G) :
    ∃ t : A →₀ ℕ, (graphPolynomial G ω).coeff t ≠ 0 ∧ (∀ i, 1 ≤ t i) ∧ (G.Adj c d → 2 ≤ t c) := by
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
  obtain ⟨t,hn,ht⟩ := diamondRow a b c d ab ac.ne ad.ne bc.ne bd.ne cd all (G.Adj c d)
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


section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {S U Z : Finset M.Vert} {q p : M.Vert → ℕ} {d : M.Vert → ℤ}

private lemma overMono (h : ∀ v ∈ S, p v ≤ q v) :
    over M p S ≤ over M q S := by
  unfold over
  have hh : (∑ v ∈ S, (p v : ℤ)) ≤ ∑ v ∈ S, (q v : ℤ) :=
    sum_le_sum (fun v hv => Int.ofNat_le.mpr (h v hv))
  omega

private structure Block (M : LoadedMinFailure D) (S U Z : Finset M.Vert)
    (p q : M.Vert → ℕ) (d : M.Vert → ℤ) : Prop where
  sub : U ⊆ S
  mem : ∀ v, v ∈ Z ↔ v ∈ S ∧ v ∉ U
  bound : pot M d U + 12 ≤ over M q S
  drop : ∀ v ∈ Z, dem M Z p v + (neigh M U v).card + (q v : ℤ) = d v + p v
  pos : ∀ v ∈ Z, 1 ≤ dem M Z p v
  le : ∀ v ∈ S, p v ≤ q v
  np : NoPay M Z (dem M Z p)
  floorZ : 12 ≤ over M p Z

private lemma block (hs : S.card < M.verts.card) (hc : ∀ v ∈ S, p v ≤ 9)
    (hd : ∀ v ∈ S, dem M S q v = d v) (hb : ∀ v ∈ S, d v ≤ ceiling M v)
    (hle : ∀ v ∈ S, p v ≤ q v) (hf : failsOn M S p) :
    ∃ U Z, Block M S U Z p q d := by
  classical
  obtain ⟨Z,hZ,_,hp,ho,hn⟩ := witness M S p hs hc (by
    intro v hv
    have := hle v hv
    have := hd v hv
    have := hb v hv
    unfold dem at *
    omega) hf
  refine ⟨S \ Z,Z,sdiff_subset,?_,?_,?_,hp,hle,hn,ho⟩
  · intro v
    simp only [mem_sdiff]
    exact ⟨fun h => ⟨hZ h,fun k => k.2 h⟩,fun h => by_contra fun g => h.2 ⟨h.1,g⟩⟩
  · have h := potComplement M q S (S \ Z) sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hZ] at h
    have e : pot M d (S \ Z) = pot M (dem M S q) (S \ Z) := by
      unfold pot
      rw [sum_congr (s₁ := S \ Z) (f := dem M S q) (g := d) rfl
        (fun v hv => hd v (mem_sdiff.mp hv).1)]
    have := overMono (M := M) (S := Z) (fun v hv => hle v (hZ hv))
    omega
  · intro v hv
    have h := hd v (hZ hv)
    have e : (neigh M (S \ Z) v).card + (neigh M Z v).card = (neigh M S v).card := by
      unfold neigh
      rw [show (S \ Z).filter (M.Y.Adj v) = S.filter (M.Y.Adj v) \ Z.filter (M.Y.Adj v)
        by ext; simp only [mem_filter,mem_sdiff]; tauto,
        card_sdiff_add_card_eq_card (filter_subset_filter _ hZ)]
    unfold dem at *
    omega

private lemma Block.force (k : Block M S U Z p q d) {v : M.Vert} (hv : v ∈ S)
    {T : Finset M.Vert} (ht : T ⊆ U) (he : ∀ i ∈ T, M.Y.Adj v i)
    (h : d v + p v ≤ (q v : ℤ) + T.card) : v ∈ U := by
  by_contra g
  have hz := (k.mem v).mpr ⟨hv,g⟩
  have := k.drop v hz
  have := k.pos v hz
  have := card_le_card (show T ⊆ neigh M U v from fun i hi => mem_filter.mpr ⟨ht hi,he i hi⟩)
  omega

private lemma Block.root (k : Block M S U Z p q d) {v : M.Vert} (hv : v ∈ S)
    (h : d v + p v ≤ (q v : ℤ)) : v ∈ U :=
  k.force hv (empty_subset _) (by simp) (by simpa using h)

private lemma Block.spread (k : Block M S U Z p q d) {v i : M.Vert} (hv : v ∈ S)
    (h : d v = 1) (hi : i ∈ U) (e : M.Y.Adj v i) : v ∈ U :=
  k.force hv (singleton_subset_iff.mpr hi) (by simpa) (by
    rw [h,card_singleton]
    have := k.le v hv
    omega)

private lemma Block.two (k : Block M S U Z p q d) {v i j : M.Vert} (hv : v ∈ S)
    (h : d v ≤ 2) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (e : M.Y.Adj v i) (f : M.Y.Adj v j) : v ∈ U :=
  k.force hv (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [e,f]) (by
    rw [card_pair ne]
    have := k.le v hv
    omega)

private lemma noDiamond (np : NoPay M Z d) {a b c z : M.Vert}
    (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z) (hz : z ∈ Z)
    (ac : M.Y.Adj a c) (az : M.Y.Adj a z) (bc : M.Y.Adj b c)
    (bz : M.Y.Adj b z) (cz : M.Y.Adj c z) (ab : a ≠ b) (hn : ¬M.Y.Adj a b)
    (da : d a ≤ 1) (db : d b ≤ 1) (dc : d c ≤ 1) (dz : d z ≤ 2) : False := by
  classical
  let A : ↥Z := ⟨a,ha⟩
  let B : ↥Z := ⟨b,hb⟩
  let C : ↥Z := ⟨z,hz⟩
  let D' : ↥Z := ⟨c,hc⟩
  let W : Finset ↥Z := {A,B,C,D'}
  let i : ↥W := ⟨A,by simp [W]⟩
  let j : ↥W := ⟨B,by simp [W]⟩
  let k : ↥W := ⟨C,by simp [W]⟩
  let l : ↥W := ⟨D',by simp [W]⟩
  have all (v : ↥W) : v = i ∨ v = j ∨ v = k ∨ v = l := by
    simp only [Subtype.ext_iff,i,j,k,l]
    simpa only [W,mem_insert,mem_singleton,Subtype.ext_iff] using v.property
  refine np W ⟨⟨A,i.property⟩,fun ω => ?_⟩
  obtain ⟨α,h,h1,h2⟩ := diamondPay ((subG M Z).induce (W : Set ↥Z)) i j k l
    (fun e => ab (congrArg (fun v : ↥W => v.val.val) e))
    (fun e => cz.ne.symm (congrArg (fun v : ↥W => v.val.val) e)) az ac bz bc hn all ω
  refine ⟨α,h,fun v => ?_⟩
  have := h1 v
  rcases all v with rfl|rfl|rfl|rfl
  · exact da.trans (by omega)
  · exact db.trans (by omega)
  · exact dz.trans (by have := h2 cz.symm; omega)
  · exact dc.trans (by omega)

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x y a b c z r s : M.Vert} {A S U Z : Finset M.Vert} {p q : M.Vert → ℕ}

private noncomputable abbrev cut (M : LoadedMinFailure D) (b r : M.Vert) :=
  ((univ : Finset M.Vert).erase b).erase r

private noncomputable abbrev q2 (M : LoadedMinFailure D) (b r : M.Vert) :=
  boost M (boost M M.load b) r

private noncomputable def residualD (M : LoadedMinFailure D) (x v : M.Vert) : ℤ :=
  M.demand v - (if M.Y.Adj x v then 1 else 0)

private lemma removed {w : M.Vert} (hw : w ∈ S) (v : M.Vert) :
    dem M (S.erase w) q v = dem M S q v - (if M.Y.Adj w v then 1 else 0) := by
  have h := neighInsert M (S.erase w) v w (notMem_erase _ _)
  rw [insert_erase hw] at h
  unfold dem
  rw [h]
  split_ifs <;> omega

private lemma cutInfo (br : b ≠ r) (n : ¬M.Y.Adj b r) :
    (cut M b r).card < M.verts.card ∧
    (∀ v, dem M (cut M b r) (q2 M b r) v = M.demand v) ∧
    over M (q2 M b r) (cut M b r) ≤ 23 - M.load b - M.load r ∧
    (∀ v, q2 M b r v ≤ 7) := by
  classical
  have h := mem_erase.mpr ⟨br.symm,mem_univ r⟩
  refine ⟨?_,?_,?_,?_⟩
  · unfold cut
    rw [card_erase_of_mem h,card_erase_of_mem (mem_univ _),sizeUniv]
    have := sizeY M
    omega
  · intro v
    unfold cut q2
    rw [demErase h,demErase (mem_univ _),LoadedMinFailure.demand,degAll]
    rfl
  · unfold cut q2
    rw [overErase h,overErase (mem_univ _),overAll,show boost M M.load b r = M.load r by
      simp [boost,n]]
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1
    omega
  · intro v
    have := loadBound M v
    unfold q2 boost
    split_ifs <;> omega

private lemma cutPatch (hx : M.IsIsolatedUnit x) (xb : M.Y.Adj x b)
    (xr : M.Y.Adj x r) (br : b ≠ r) (n : ¬ M.Y.Adj b r) :
    Patch M ((cut M b r).erase x) (q2 M b r) (residualD M x) ∧
    over M (q2 M b r) ((cut M b r).erase x) ≤ 18 - M.load b - M.load r := by
  classical
  obtain ⟨R,hH,_,hv,hq⟩ := (residual_unit_leaf_potential M).2.2 x b r hx br n xb xr
  have e : (cut M b r).erase x = R.fVerts := by ext; simp [cut,hv,and_comm]
  rw [e]
  have he (u : R.FVert) : R.cDemand u = residualD M x u.val := by
    unfold residualD
    rw [(dropPair M R hv hq xb xr br).2 u,add_sub_cancel_right]
  have eq (u : R.FVert) : R.charge u = q2 M b r u.val := by rw [hq]; simp [q2,boost,add_assoc]
  constructor
  · refine ⟨R.proper,fun v _ => ((cutInfo br n).2.2.2 v).trans (by decide),?_,?_,?_,?_⟩
    · intro v _
      apply le_trans _ (demandLe M v)
      unfold residualD
      split <;> omega
    · intro v h
      exact (he ⟨v,h⟩) ▸ (show 1 ≤ R.cDemand ⟨v,h⟩ from R.pos_demands _)
    · intro v h
      rw [← demDegree M _ _ ⟨v,h⟩]
      have hh := he ⟨v,h⟩
      unfold ProperChargedRestriction.cDemand at hh
      rw [eq] at hh
      exact hh
    · have hh := show ∀ A, ¬ PaysDemands R.F A R.cDemand from R.nonpaying
      rw [show R.cDemand = (fun v => residualD M x v.val) from funext he] at hh
      exact hh
  · have hh : R.H = over M (q2 M b r) R.fVerts := by
      unfold ProperChargedRestriction.H over
      rw [← sum_attach R.fVerts (fun v => (q2 M b r v : ℤ))]
      simp only [eq]
      rfl
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1
    omega

private lemma cutHub (br : b ≠ r) (n : ¬M.Y.Adj b r)
    (k : M.Y.IsClique (A : Set M.Vert)) (h : ∀ w ∈ A, M.Y.Adj b w ∧ M.Y.Adj r w) :
    Hub M (cut M b r) M.load
      (fun v => boost M (inc M b) r v - if v ∈ A then 1 else 0) (10 - M.load b - M.load r) := by
  have lb := loadBound M b
  have lr := loadBound M r
  refine (hubStart (failAll M) (mem_univ b)).merge (mem_erase.mpr ⟨br.symm,mem_univ r⟩)
    (by simp [inc,n]) k ?_ (by omega) (by omega) (by intros; omega)
  intro v hv
  exact ⟨(h v hv).2,by simp [inc,(h v hv).1]⟩

private lemma cutBlock (br : b ≠ r) (n : ¬M.Y.Adj b r)
    (k : M.Y.IsClique (A : Set M.Vert)) (h : ∀ w ∈ A, M.Y.Adj b w ∧ M.Y.Adj r w) :
    ∃ U Z p, Block M (cut M b r) U Z p (q2 M b r) M.demand ∧
      ∀ w ∈ A, p w < q2 M b r w := by
  have hub := cutHub br n k h
  have f := hub.finish (by
    intro v _
    have := loadBound M v
    unfold boost inc
    split_ifs <;> omega)
  obtain ⟨hs,hd,_,hc⟩ := cutInfo br n
  obtain ⟨U,Z,g⟩ := block hs (by
    intro v _
    have := loadBound M v
    unfold boost inc
    split_ifs <;> omega) (fun v _ => hd v) (fun v _ => demandLe M v)
    (by intro v _; unfold q2 boost inc; split_ifs <;> omega) f
  refine ⟨U,Z,_,g,fun w hw => ?_⟩
  simp [inc,q2,boost,hw,(h w hw).1,(h w hw).2]

private lemma cutSmall (br : b ≠ r) (n : ¬M.Y.Adj b r)
    (k : Block M (cut M b r) U Z p (q2 M b r) M.demand) : U.card ≤ 2 := by
  by_contra! h
  have lt := (card_le_card k.sub).trans_lt (cutInfo br n).1
  have f := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
    U (card_pos.mp (by omega)) lt
  change (excessCapK U.card : ℤ) < pot M M.demand U at f
  unfold excessCapK at f
  have := (cutInfo br n).2.2.1
  have := k.bound
  omega

private lemma three {i j w : M.Vert} (hi : i ∈ U) (hj : j ∈ U) (hw : w ∈ U)
    (ij : i ≠ j) (iw : i ≠ w) (jw : j ≠ w) : 3 ≤ U.card := by
  have h := card_le_card (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hw)))
  simpa [ij,iw,jw] using h

private lemma Block.oneBound {d : M.Vert → ℤ} (k : Block M S U Z p q d)
    {v i : M.Vert} (hv : v ∈ Z) (hi : i ∈ U) (e : M.Y.Adj v i) :
    dem M Z p v + 1 + q v ≤ d v + p v := by
  have := k.drop v hv
  have := card_pos.mpr (show (neigh M U v).Nonempty from ⟨i,mem_filter.mpr ⟨hi,e⟩⟩)
  omega

private lemma potUnit (hx : M.IsUnitVert x) (hu : x ∈ U) :
    pot M M.demand U = 5 + pot M (residualD M x) (U.erase x) := by
  classical
  have h := edgeInsert M (U.erase x) x (notMem_erase _ _)
  rw [insert_erase hu,neigh,card_filter] at h
  have e := add_sum_erase U M.demand hu
  rw [show M.demand x = 1 from hx] at e
  unfold pot residualD
  rw [card_erase_of_mem hu,sum_sub_distrib]
  have n := card_pos.mpr (show U.Nonempty from ⟨x,hu⟩)
  simp only [h,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  omega

end


section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x y a b c z r s : M.Vert} {A S U Z : Finset M.Vert} {p q : M.Vert → ℕ} {d : M.Vert → ℤ}

/-! ### Potential bounds for a triangle with one attached unit

A restriction of potential at most fifteen can be charged at the omitted contacts.
The path through the attachment then forces the third triangle vertex to have
demand at least three. This gives the potential floor of sixteen for the leaf. -/

private lemma Patch.trim (P : Patch M S q d) (T : Finset M.Vert) (ht : T ⊆ S)
    (hc : 4 ≤ T.card) (he : pot M d T ≤ 15) :
    ∃ Q, Patch M T Q d ∧ ∀ v ∈ T, q v ≤ Q v := by
  classical
  let Q := fun v => q v + ((neigh M S v).card - (neigh M T v).card)
  have eq (v) (hv : v ∈ T) : dem M T Q v = d v := by
    have := P.eq v (ht hv)
    have h : (neigh M T v).card ≤ (neigh M S v).card :=
      card_le_card (filter_subset_filter _ ht)
    unfold dem at *
    unfold Q
    omega
  have hb (v) (hv : v ∈ T) : Q v ≤ 9 := by
    have hi := (P.floor (T.erase v) ((erase_subset _ _).trans ht)).2
      (by rw [card_erase_of_mem hv]; omega)
    have h := eq v hv
    unfold dem at h
    unfold pot at hi he
    have hed := edgeInsert M (T.erase v) v (notMem_erase _ _)
    have hh := neighInsert M (T.erase v) v v (notMem_erase _ _)
    simp [insert_erase hv] at hh
    rw [insert_erase hv,← hh] at hed
    have hs := add_sum_erase T d hv
    rw [card_erase_of_mem hv] at hi
    omega
  exact ⟨Q,⟨lt_of_le_of_lt (card_le_card ht) P.small,hb,
    fun v hv => P.bound v (ht hv),fun v hv => P.pos v (ht hv),eq,noPaySub M P.np ht⟩,
    fun v _ => Nat.le_add_right ..⟩

private lemma Patch.path (P : Patch M S q d) (hs : 4 ≤ S.card)
    (hy : y ∈ S) (ha : a ∈ S) (hc : c ∈ S)
    (dy : d y = 1) (da : d a = 1) (dc : d c = 1)
    (ya : M.Y.Adj y a) (ac : M.Y.Adj a c) (yc : y ≠ c) (ny : ¬M.Y.Adj y c) :
    (over M q S ≤ 14 → q c = 0) ∧ (over M q S ≤ 15 → q y ≤ 1 ∧
      ∀ b ∈ S, M.Y.Adj b a → M.Y.Adj b c → b ≠ y → 3 ≤ d b) := by
  let R := P.restrict
  have e (v : R.FVert) : R.cDemand v = d v.val :=
    (demDegree M q S v).trans (P.eq _ v.property)
  let i : R.FVert := ⟨y,hy⟩
  let j : R.FVert := ⟨a,ha⟩
  let l : R.FVert := ⟨c,hc⟩
  have path := path3 (G := R.F) (a := i) (b := j) (c := l) ya ac
    (fun g => yc (congrArg Subtype.val g)) ny
  have k := three_unit_path_charge_thresholds M R hs i j l ((e _).trans dy)
    ((e _).trans da) ((e _).trans dc) path
  refine ⟨fun h => (k.1 ((patchH P).le.trans h)).2.2.1,fun h =>
    ⟨(k.2.1 ((patchH P).le.trans h)).1,?_⟩⟩
  intro b hb ba bc by'
  let t : R.FVert := ⟨b,hb⟩
  have g := three_unit_path_strict_exterior_fifteen M R ((patchH P).le.trans h) i j l
    ((e _).trans dy) ((e _).trans da) ((e _).trans dc) path t
    (fun g => by' (congrArg Subtype.val g)) (fun g => ba.ne (congrArg Subtype.val g))
    (fun g => bc.ne (congrArg Subtype.val g))
  rw [ite_eq_left (show R.F.Adj t j from ba),ite_eq_left (show R.F.Adj t l from bc),e] at g
  change 3 ≤ d t.val
  split at g <;> omega

private lemma Patch.one (P : Patch M S q d) (cap : ∀ v ∈ S, q v ≤ 8)
    (hy : y ∈ S) (dy : d y = 1) (hr : r ∈ S) (yr : M.Y.Adj y r) (lt : q r < q y) :
    ∃ U Z p, Block M (S.erase r) U Z p (boost M q r) d ∧ y ∈ U ∧
      pot M d U + 12 ≤ over M q S + 6 - q r := by
  have hf := deleteOne (P.fail ⟨r, hr⟩) P.cap r hr {y} (by simpa) (by simp)
    (by simp [yr.symm,lt])
  obtain ⟨U,Z,k⟩ := block ((card_le_card (erase_subset r S)).trans_lt P.small)
    (by intro v hv; have := cap v (mem_of_mem_erase hv); unfold boost; split_ifs <;> omega)
    (fun v hv => (demErase hr v).trans (P.eq v (mem_of_mem_erase hv)))
    (fun v hv => P.bound v (mem_of_mem_erase hv)) (fun _ _ => Nat.sub_le ..) hf
  refine ⟨U,Z,_,k,k.root (mem_erase.mpr ⟨yr.ne,hy⟩) ?_,?_⟩
  · simp [boost,dy,yr.symm]; omega
  · rw [← overErase hr]; exact k.bound

private lemma Patch.pair (P : Patch M S q d) (cap : ∀ v ∈ S, q v ≤ 7)
    (hy : y ∈ S) (dy : d y = 1) (hr : r ∈ S) (hs : s ∈ S)
    (yr : M.Y.Adj y r) (ys : M.Y.Adj y s) (rs : r ≠ s) (n : ¬ M.Y.Adj r s)
    (l : q r + q s ≤ 10 + q y) :
    ∃ U Z p, Block M ((S.erase r).erase s) U Z p (boost M (boost M q r) s) d ∧ y ∈ U ∧
      pot M d U + 12 ≤ over M q S + 12 - q r - q s ∧
      ∀ v, v ≠ y → p v = boost M (boost M q r) s v := by
  have h := mem_erase.mpr ⟨rs.symm,hs⟩
  have hub := (hubStart (P.fail ⟨r, hr⟩) hr).merge h (by simp [inc,n]) (K := {y}) (by simp)
    (by simp [inc,yr.symm,ys.symm]) (L' := 0) (by omega) (by omega)
    (by simp; omega)
  have hf := hub.finish (by
    intro v hv
    have := cap v (mem_of_mem_erase (mem_of_mem_erase hv))
    unfold boost inc
    split_ifs <;> omega)
  have sub : (S.erase r).erase s ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨U,Z,k⟩ := block ((card_le_card sub).trans_lt P.small)
    (by intro v hv; have := cap v (sub hv); unfold boost inc; split_ifs <;> omega)
    (q := boost M (boost M q r) s) (by
      intro v hv
      rw [demErase h,demErase hr,P.eq v (sub hv)])
    (fun v hv => P.bound v (sub hv))
    (by intro v _; unfold boost inc; split_ifs <;> omega) hf
  refine ⟨U,Z,_,k,k.root (mem_erase.mpr ⟨ys.ne,mem_erase.mpr ⟨yr.ne,hy⟩⟩) ?_,?_,?_⟩
  · simp [boost,inc,dy,yr.symm,ys.symm]; omega
  · have := k.bound
    rw [overErase h,overErase hr,show boost M q r s = q s by simp [boost,n]] at this
    omega
  · intro v hv
    simp [boost,inc,hv,add_assoc]


private lemma four {u v w t : M.Vert} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (ht : t ∈ S) (uv : u ≠ v) (uw : u ≠ w) (ut : u ≠ t)
    (vw : v ≠ w) (vt : v ≠ t) (wt : w ≠ t) : 4 ≤ S.card := by
  have h := card_le_card (insert_subset hu (insert_subset hv (insert_subset hw
    (singleton_subset_iff.mpr ht))))
  simpa [uv,uw,ut,vw,vt,wt] using h

private lemma Patch.erase (P : Patch M S q d) (hr : r ∈ S)
    (cap : ∀ v ∈ S, q v ≤ 8) : Patch M (S.erase r) (boost M q r) d := by
  have h := erase_subset r S
  refine ⟨(card_le_card h).trans_lt P.small,?_,fun v hv => P.bound _ (h hv),
    fun v hv => P.pos _ (h hv),fun v hv => (demErase hr v).trans (P.eq _ (h hv)),
    noPaySub M P.np h⟩
  intro v hv
  have := cap v (h hv)
  unfold boost
  split <;> omega

private structure Leaf (M : LoadedMinFailure D) (S A : Finset M.Vert) (d : M.Vert → ℤ)
    (y a : M.Vert) : Prop where
  sub : A ⊆ S
  card : A.card = 3
  tri : M.Y.IsClique (A : Set M.Vert)
  one : ∀ w ∈ A, d w = 1
  mem : y ∈ S
  unit : d y = 1
  out : y ∉ A
  base : a ∈ A
  edge : M.Y.Adj y a
  only : ∀ b ∈ A, a ≠ b → ¬ M.Y.Adj y b

variable (l : Leaf M S A d y a)
include l

private lemma Leaf.floor (P : Patch M S q d) (hU : U ⊆ S) (hu : A ⊆ U) (hy : y ∈ U) :
    16 ≤ pot M d U := by
  by_contra! low
  have sz := card_le_card (insert_subset hy hu)
  rw [card_insert_of_notMem l.out,l.card] at sz
  obtain ⟨Q,B,_⟩ := P.trim U hU sz (by omega)
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp (show 1 < (A.erase a).card by
    rw [card_erase_of_mem l.base,l.card]; decide)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  have k := (B.path sz hy (hu l.base) (hu hc) l.unit (l.one _ l.base) (l.one _ hc)
    l.edge (l.tri l.base hc ca.symm) (ne_of_mem_of_not_mem hc l.out).symm
    (l.only _ hc ca.symm)).2 (by rw [← B.total]; omega)
  have h := k.2 b (hu hb) (l.tri hb l.base ba) (l.tri hb hc bc) (ne_of_mem_of_not_mem hb l.out)
  rw [l.one b hb] at h
  contradiction

private lemma Leaf.lower (P : Patch M S q d) (cap : ∀ v ∈ S, q v ≤ 8)
    (H : over M q S ≤ 17) (hr : r ∈ S) (nr : r ∉ A) (yr : M.Y.Adj y r) :
    q y ≤ q r := by
  by_contra! h
  obtain ⟨U,Z,p,k,h',e⟩ := P.one cap l.mem l.unit hr yr h
  have ha := k.spread (mem_erase.mpr ⟨ne_of_mem_of_not_mem l.base nr,l.sub l.base⟩)
    (l.one _ l.base) h' l.edge.symm
  have h16 := l.floor P (k.sub.trans (erase_subset _ _)) (by
    intro v hv
    by_cases g : v = a
    · exact g.symm ▸ ha
    exact k.spread (mem_erase.mpr ⟨ne_of_mem_of_not_mem hv nr,l.sub hv⟩)
      (l.one _ hv) ha (l.tri hv l.base g)) h'
  omega

private lemma Leaf.escape (P : Patch M S q d) (cap : ∀ v ∈ S, q v ≤ 7)
    (H : over M q S ≤ 17) (qy : 2 ≤ q y)
    (hr : r ∈ S) (nr : r ∉ A) (yr : M.Y.Adj y r)
    (hs : s ∈ S) (ns : s ∉ A) (ys : M.Y.Adj y s)
    (rs : r ≠ s) (n : ¬ M.Y.Adj r s) :
    11 + q y ≤ q r + q s := by
  by_contra! h
  have cap' := fun v hv => (cap v hv).trans (by decide : 7 ≤ 8)
  have := l.lower P cap' H hr nr yr
  have := l.lower P cap' H hs ns ys
  obtain ⟨U,Z,p,k,h',e,_⟩ := P.pair cap l.mem l.unit hr hs yr ys rs n (by omega)
  have sub : A ⊆ (S.erase r).erase s := fun _ hv =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem hv ns,mem_erase.mpr ⟨ne_of_mem_of_not_mem hv nr,l.sub hv⟩⟩
  have ha := k.spread (sub l.base) (l.one _ l.base) h' l.edge.symm
  have h16 := l.floor P ((k.sub.trans (erase_subset _ _)).trans (erase_subset _ _)) (by
    intro v hv
    by_cases g : v = a
    · exact g.symm ▸ ha
    exact k.spread (sub hv) (l.one _ hv) ha (l.tri hv l.base g)) h'
  omega


private lemma Leaf.ceiling (P : Patch M S q d) (cap : ∀ v ∈ S, q v ≤ 8)
    (H : over M q S ≤ 16) (qy : q y = 4) : ∀ v ∈ S, q v ≤ 7 := by
  intro v hv
  by_contra! bad
  by_cases h : v = y
  · subst v; omega
  by_cases va : v = a
  · subst v
    obtain ⟨U,Z,p,k,ha,e⟩ := P.one cap hv (l.one _ l.base) l.mem l.edge.symm (by omega)
    have hu : A ⊆ U := by
      intro w hw
      by_cases g : w = a
      · exact g.symm ▸ ha
      exact k.spread (mem_erase.mpr ⟨ne_of_mem_of_not_mem hw l.out,l.sub hw⟩)
        (l.one _ hw) ha (l.tri hw l.base g)
    have := (P.floor U (k.sub.trans (erase_subset _ _))).2 (l.card ▸ card_le_card hu)
    omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((A.erase a).erase v).card by
    by_cases e : v ∈ A.erase a
    · rw [card_erase_of_mem e,card_erase_of_mem l.base,l.card]; decide
    rw [erase_eq_of_notMem e,card_erase_of_mem l.base,l.card]; decide)
  obtain ⟨cv,hc⟩ := mem_erase.mp hc
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  have sz : 4 ≤ (S.erase v).card := by
    have hh := P.eq y l.mem
    rw [l.unit] at hh
    have := card_le_card (filter_subset (M.Y.Adj y) S)
    rw [card_erase_of_mem hv]
    unfold dem neigh at hh
    omega
  have E := P.erase hv cap
  have k := (E.path sz (mem_erase.mpr ⟨Ne.symm h,l.mem⟩)
    (mem_erase.mpr ⟨Ne.symm va,l.sub l.base⟩) (mem_erase.mpr ⟨cv,l.sub hc⟩)
    l.unit (l.one _ l.base) (l.one _ hc) l.edge (l.tri l.base hc ca.symm)
    (ne_of_mem_of_not_mem hc l.out).symm (l.only _ hc ca.symm)).2
    (by rw [overErase hv]; omega)
  have := k.1
  unfold boost at this
  omega

omit l in
private lemma cliqueCost (ht : M.Y.IsClique (U : Set M.Vert)) {m : ℕ}
    (lo : ∀ v ∈ U, m ≤ q v) :
    (U.card : ℤ) * ((U.card : ℤ) - 1 + 2 * m - 12) ≤ 2 * over M q U := by
  classical
  have he := handshake_in M.Y U
  have hd (v) (hv : v ∈ U) : degIn M.Y U v = U.card - 1 := by
    rw [degIn,Nat.card_eq_fintype_card,Fintype.card_subtype,← card_erase_of_mem hv]
    congr 1
    ext w
    simp only [mem_filter,mem_erase,mem_univ,true_and]
    exact ⟨fun h => ⟨h.2.ne.symm,h.1⟩,fun h => ⟨h.2,ht hv h.2 h.1.symm⟩⟩
  rw [sum_congr rfl hd,sum_const,smul_eq_mul] at he
  have hs : (U.card : ℤ) * m ≤ ∑ v ∈ U, (q v : ℤ) := by
    simpa using sum_le_sum (s := U) (f := fun _ => (m : ℤ)) (g := fun v => (q v : ℤ))
      (fun v hv => Int.ofNat_le.mpr (lo v hv))
  have hn := congrArg (Nat.cast : ℕ → ℤ) he
  push_cast at hn
  unfold over
  have hl : (U.card : ℤ) * ((U.card : ℤ) - 1) ≤ 2 * inducedEdges M.Y U := by
    rw [← hn]
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  linarith

private lemma Leaf.impossible (P : Patch M S q d) (cap : ∀ v ∈ S, q v ≤ 8)
    (H : over M q S ≤ 16) (qy : q y = 4) : False := by
  have cap' := l.ceiling P cap H qy
  let K := (neigh M S y).erase a
  have mem (u) (hu : u ∈ K) : u ∈ S ∧ u ∉ A ∧ M.Y.Adj y u := by
    obtain ⟨ne,h⟩ := mem_erase.mp hu
    obtain ⟨h,g⟩ := mem_filter.mp h
    exact ⟨h,fun hh => l.only u hh ne.symm g,g⟩
  have hc : K.card = 6 := by
    have h := P.eq y l.mem
    rw [l.unit] at h
    unfold K
    rw [card_erase_of_mem (mem_filter.mpr ⟨l.sub l.base,l.edge⟩)]
    unfold dem neigh at h
    omega
  have ht : M.Y.IsClique (K : Set M.Vert) := by
    intro r hr s hs ne
    obtain ⟨i,j,k⟩ := mem _ hr
    obtain ⟨u,v,w⟩ := mem _ hs
    by_contra n
    have := l.escape P cap' (by omega) (by omega) i j k u v w ne n
    have := cap' _ i
    have := cap' _ u
    omega
  have cost := cliqueCost (U := insert y K) (q := q) (m := 4) (by
    rw [coe_insert]; exact ht.insert fun v hv _ => (mem v hv).2.2) (by
    intro v hv
    rcases mem_insert.mp hv with e|g
    · subst v; omega
    obtain ⟨i,j,k⟩ := mem v g
    exact qy ▸ l.lower P cap (by omega) i j k)
  rw [card_insert_of_notMem (fun h => (mem y h).2.2.ne rfl),hc] at cost
  have sub : insert y K ⊆ S := insert_subset l.mem fun v hv => (mem v hv).1
  have hs : A ⊆ S \ insert y K := fun v hv => mem_sdiff.mpr ⟨l.sub hv,fun h =>
    (mem_insert.mp h).elim (ne_of_mem_of_not_mem hv l.out) (fun g => (mem _ g).2.1 hv)⟩
  have f := (P.floor _ sdiff_subset).2 (l.card ▸ card_le_card hs)
  rw [P.potEq _ sdiff_subset,Finset.sdiff_sdiff_eq_self sub] at f
  norm_num at cost
  omega


private lemma Leaf.clique (P : Patch M S q d) (cap : ∀ v ∈ S, q v ≤ 7)
    (capA : ∀ v ∈ A, q v ≤ 6) (H : over M q S ≤ 17) (qy : 2 ≤ q y)
    (hr : r ∈ S) (nr : r ∉ A) (yr : M.Y.Adj y r)
    (hs : s ∈ S) (ns : s ∉ A) (ys : M.Y.Adj y s) (rs : r ≠ s) :
    M.Y.Adj r s := by
  by_contra n
  have h := l.escape P cap H qy hr nr yr hs ns ys rs n
  have hs' := mem_erase.mpr ⟨rs.symm,hs⟩
  let T := (S.erase r).erase s
  let Q := boost M (boost M q r) s
  have P' : Patch M T Q d := (P.erase hr (fun v hv => (cap _ hv).trans (by decide))).erase
    hs' (by
      intro v hv
      have := cap _ (mem_of_mem_erase hv)
      unfold boost
      split <;> omega)
  have hH : over M Q T = over M q S + 12 - q r - q s := by
    unfold T Q
    rw [overErase hs',overErase hr,show boost M q r s = q s by simp [boost,n]]
    omega
  have L : Leaf M T A d y a := { l with
    sub := fun v hv => mem_erase.mpr ⟨ne_of_mem_of_not_mem hv ns,
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hv nr,l.sub hv⟩⟩
    mem := mem_erase.mpr ⟨ys.ne,mem_erase.mpr ⟨yr.ne,l.mem⟩⟩ }
  have f := L.floor P' Subset.rfl L.sub L.mem
  rw [P'.total] at f
  apply L.impossible P' _ (by omega) (by simp [Q,boost,yr.symm,ys.symm]; omega)
  intro v hv
  by_cases g : v ∈ A
  · have := capA _ g
    unfold Q boost
    split_ifs <;> omega
  by_cases vy : v = y
  · subst v
    simp [Q,boost,yr.symm,ys.symm]; omega
  have lo := L.floor P' (erase_subset v T)
    (fun w hw => mem_erase.mpr ⟨ne_of_mem_of_not_mem hw g,L.sub hw⟩)
    (mem_erase.mpr ⟨Ne.symm vy,L.mem⟩)
  rw [P'.potEq _ (erase_subset _ _),show T \ T.erase v = {v} by ext u; by_cases e : u = v <;> simp [e,hv]] at lo
  unfold over at lo hH H
  rw [sum_singleton,card_singleton] at lo
  omega

omit l in
private lemma cutMem : a ∈ cut M b r ↔ a ≠ r ∧ a ≠ b := by simp [cut]

omit l in
private lemma Tri.common (t : Tri M x A) (hx : M.IsIsolatedUnit x)
    (hy : M.IsUnitVert y) (yx : y ≠ x) (ha : a ∈ A) (ya : M.Y.Adj y a)
    (nz : z ∉ A) (nr : r ∉ A) (xz : M.Y.Adj x z) (xr : M.Y.Adj x r)
    (yz : M.Y.Adj y z) (yr : M.Y.Adj y r) (zr : z ≠ r) (n : ¬M.Y.Adj z r)
    (miss : ∀ w ∈ A, ¬M.Y.Adj r w) :
    M.load y ≤ 1 ∧ ∀ u v : M.Vert, u ≠ z → u ≠ r → u ≠ a → v ≠ z → v ≠ r → v ≠ a →
      M.Y.Adj y u → M.Y.Adj y v → u ≠ v → M.Y.Adj u v := by
  have strict : M.load y < M.load z + M.load r := by
    by_contra! h
    have hub := cutHub zr n (A := {x}) (by simp) (by simp [xz.symm,xr.symm])
    let p := fun v => M.load v + ((boost M (inc M z) r v - if v ∈ ({x} : Finset M.Vert)
      then 1 else 0) - if v ∈ ({y} : Finset M.Vert) then 1 else 0)
    have f := hub.extract p (K := {y}) (by simp)
      (by simp [yx,inc,boost,yz.symm,yr.symm]; omega)
      (by intro v _; have := loadBound M v; unfold boost inc; split_ifs <;> omega)
      (fun _ _ => rfl)
    obtain ⟨hs,hd,_,hc⟩ := cutInfo zr n
    have le (v) (_ : v ∈ cut M z r) : p v ≤ q2 M z r v := by
      unfold p q2 boost inc
      split_ifs <;> omega
    obtain ⟨U,Z,k⟩ := block hs (fun v hv => (le v hv).trans ((hc v).trans (by decide)))
      (fun v _ => hd v) (fun v _ => demandLe M v) le f
    have ux := k.root (cutMem.mpr ⟨xr.ne,xz.ne⟩) (by
      simp [p,q2,boost,inc,xz.symm,xr.symm,Ne.symm yx,show M.demand x = 1 from hx.1]; omega)
    have uy := k.root (cutMem.mpr ⟨yr.ne,yz.ne⟩) (by
      simp [p,q2,boost,inc,yz.symm,yr.symm,yx,show M.demand y = 1 from hy]; omega)
    have xa := (t.sub a ha).2
    have ua := k.two (cutMem.mpr ⟨ne_of_mem_of_not_mem ha nr,ne_of_mem_of_not_mem ha nz⟩)
      (show M.demand a = 2 from (t.sub a ha).1).le ux uy yx.symm xa.symm ya.symm
    have := three ux uy ua yx.symm xa.ne ya.ne
    have := cutSmall zr n k
    omega
  obtain ⟨P,H⟩ := cutPatch hx xz xr zr n
  have l : Leaf M ((cut M z r).erase x) A (residualD M x) y a := by
    refine ⟨fun v hv => mem_erase.mpr ⟨(t.sub _ hv).2.ne.symm,cutMem.mpr
      ⟨ne_of_mem_of_not_mem hv nr,ne_of_mem_of_not_mem hv nz⟩⟩,t.card,t.tri,?_,
      mem_erase.mpr ⟨yx,cutMem.mpr ⟨yr.ne,yz.ne⟩⟩,?_,fun h => t.noUnit h hy,ha,ya,
      fun _ hv ne => t.only hy yx ha ya hv ne⟩
    · intro v hv
      simp [residualD,(t.sub _ hv).2,show M.demand v = 2 from (t.sub _ hv).1]
    · simp [residualD,hx.2 _ hy,show M.demand y = 1 from hy]
  have f := l.floor P Subset.rfl l.sub l.mem
  rw [P.total] at f
  refine ⟨by omega,?_⟩
  intro u v uz ur ua vz vr va yu yv uv
  have aux (w : M.Vert) (wz : w ≠ z) (wr : w ≠ r) (wa : w ≠ a) (yw : M.Y.Adj y w) :
      w ∈ (cut M z r).erase x ∧ w ∉ A :=
    ⟨mem_erase.mpr ⟨fun g => hx.2 y hy (g ▸ yw.symm),cutMem.mpr ⟨wr,wz⟩⟩,
      fun h => t.only hy yx ha ya h wa.symm yw⟩
  obtain ⟨hu,nu⟩ := aux u uz ur ua yu
  obtain ⟨hv,nv⟩ := aux v vz vr va yv
  apply l.clique P (fun w _ => (cutInfo zr n).2.2.2 w) _ (by omega)
    (by simp [q2,boost,yz.symm,yr.symm]) hu nu yu hv nv yv uv
  intro w hw
  have := loadBound M w
  simp only [q2,boost,miss w hw,↓reduceIte]
  split <;> omega

end


section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x y a b c z r s : M.Vert} {A S U Z : Finset M.Vert} {p q : M.Vert → ℕ} {d : M.Vert → ℤ}

private lemma Patch.squeeze (P : Patch M S q d) (hu : U ⊆ S) (ny : y ∉ U) (hy : y ∈ S)
    (ha : a ∈ U) (hc : c ∈ U) (hz : z ∈ U) (ya : M.Y.Adj y a) (yz : M.Y.Adj y z)
    (az : a ≠ z) (cz : c ≠ z) (ac : M.Y.Adj a c) (yc : y ≠ c) (n : ¬ M.Y.Adj y c)
    (dy : d y = 1) (da : d a = 1) (dc : d c = 1) : 13 ≤ pot M d U := by
  by_contra! bad
  have h := three ha hc hz ac.ne az cz
  have i := edgeInsert M U y ny
  have sz := card_le_card (show ({a,z} : Finset M.Vert) ⊆ neigh M U y by
    simp [insert_subset_iff,singleton_subset_iff,neigh,ha,hz,ya,yz])
  rw [card_pair az] at sz
  have eq : pot M d (insert y U) = pot M d U + 5 - (neigh M U y).card := by
    unfold pot
    rw [sum_insert ny,card_insert_of_notMem ny,dy,i]
    omega
  have h4 : 4 ≤ (insert y U).card := by rw [card_insert_of_notMem ny]; omega
  obtain ⟨Q,B,_⟩ := P.trim _ (insert_subset hy hu) h4 (by omega)
  have H := (B.path h4 (mem_insert_self _ _) (mem_insert_of_mem ha) (mem_insert_of_mem hc)
    dy da dc ya ac yc n)
  have e := B.eq y (mem_insert_self _ _)
  unfold dem at e
  rw [neighInsert _ _ _ _ ny,dy,ite_eq_right (M.Y.loopless.irrefl _)] at e
  have lo := (B.floor _ Subset.rfl).2 (by omega : 3 ≤ (insert y U).card)
  have := (H.2 (by rw [← B.total]; omega)).1
  omega

private lemma tripleBlock (ya : M.Y.Adj y a) (ba : M.Y.Adj b a) (yz : M.Y.Adj y z)
    (bz : M.Y.Adj b z) (az : M.Y.Adj a z) (xb : M.Y.Adj x b) (xr : M.Y.Adj x r)
    (xa : x ≠ a) (xz : x ≠ z) (yb : y ≠ b) (nyb : ¬M.Y.Adj y b)
    (br : b ≠ r) (nbr : ¬M.Y.Adj b r) (yr : y ≠ r) (nyr : ¬M.Y.Adj y r)
    (l : M.load b + M.load r ≤ 3) :
    ∃ U Z p, Block M ((cut M b r).erase y) U Z p (boost M (q2 M b r) y) M.demand ∧
      ∀ w ∈ ({x,a,z} : Finset M.Vert), p w < boost M (q2 M b r) y w := by
  have hub := cutHub yb nyb (A := {a,z}) (by simp [az]) (by simp [ya,ba,yz,bz])
  have ly := loadBound M y
  have h := hub.merge (cutMem.mpr ⟨br.symm,yr.symm⟩)
    (by simp [boost,inc,nyr,nbr]) (K := {x}) (by simp)
    (by simp [xr.symm,boost,inc,xb.symm,xa,xz])
    (L' := 0) (by omega) (by omega) (by intros; omega)
  have f := h.finish (by
    intro v _
    have := loadBound M v
    simp only [boost,inc]
    split_ifs <;> omega)
  have e : (cut M y b).erase r = (cut M b r).erase y := by
    ext v; simp only [mem_erase]; tauto
  rw [e] at f
  obtain ⟨hs,hd,_,hc⟩ := cutInfo br nbr
  have mem := cutMem.mpr ⟨yr,yb⟩
  obtain ⟨U,Z,k⟩ := block ((card_le_card (erase_subset _ _)).trans_lt hs)
    (by intro v _; have := loadBound M v; simp only [boost,inc]; split_ifs <;> omega)
    (q := boost M (q2 M b r) y) (by intro v _; rw [demErase mem,hd])
    (fun v _ => demandLe M v) (by intro v _; simp only [q2,boost,inc]; split_ifs <;> omega) f
  refine ⟨U,Z,_,k,?_⟩
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl <;> simp [q2,boost,inc,ya,ba,yz,bz,xb.symm,xr.symm] <;>
    split_ifs <;> omega


private lemma Tri.contacts (t : Tri M x A) (hx : M.IsIsolatedUnit x)
    (hy : M.IsUnitVert y) (yx : y ≠ x) (ha : a ∈ A) (ya : M.Y.Adj y a)
    (nz : z ∉ A) (xz : M.Y.Adj x z) (yz : M.Y.Adj y z)
    (all : ∀ w ∈ A, M.Y.Adj z w) (dz : M.demand z ≤ 4)
    (nr : r ∉ A) (xr : M.Y.Adj x r) (miss : ∀ w ∈ A, ¬M.Y.Adj r w) :
    ¬ M.Y.Adj z r ∧ M.Y.Adj y r := by
  obtain ⟨b,hb,c,hc,ab,ac,bc⟩ := t.two ha
  have br := ne_of_mem_of_not_mem hb nr
  have n := mt Adj.symm (miss b hb)
  have xb := (t.sub _ hb).2
  have xa := (t.sub _ ha).2
  have xc := (t.sub _ hc).2
  have za := all _ ha
  have zc := all _ hc
  have zb := all _ hb
  have az := ne_of_mem_of_not_mem ha nz
  have cz := ne_of_mem_of_not_mem hc nz
  have yr : y ≠ r := fun e => hx.2 _ (e ▸ hy) xr
  have zr : z ≠ r := fun e => miss a ha (e ▸ za)
  have yb : y ≠ b := fun e => t.noUnit hb (e ▸ hy)
  have yc : y ≠ c := fun e => t.noUnit hc (e ▸ hy)
  have nyc := t.only hy yx ha ya hc ac
  have eac := t.tri ha hc ac
  obtain ⟨P,H⟩ := cutPatch hx xb xr br n
  have my := cutMem.mpr ⟨yr,yb⟩
  have ma := cutMem.mpr ⟨ne_of_mem_of_not_mem ha nr,ab⟩
  have mc := cutMem.mpr ⟨ne_of_mem_of_not_mem hc nr,bc.symm⟩
  have mz := cutMem.mpr ⟨zr,zb.ne⟩
  have sy := mem_erase.mpr ⟨yx,my⟩
  have sa := mem_erase.mpr ⟨xa.ne.symm,ma⟩
  have sc := mem_erase.mpr ⟨xc.ne.symm,mc⟩
  have sz := mem_erase.mpr ⟨xz.ne.symm,mz⟩
  have dy : residualD M x y = 1 := by simp [residualD,hx.2 _ hy,show M.demand y = 1 from hy]
  have da : residualD M x a = 1 := by simp [residualD,xa,show M.demand a = 2 from (t.sub _ ha).1]
  have dc : residualD M x c = 1 := by simp [residualD,xc,show M.demand c = 2 from (t.sub _ hc).1]
  have dz4 : M.demand z = 4 := by
    by_contra e
    exact noDiamond P.np sy sc sa sz ya yz eac.symm zc.symm za.symm yc nyc dy.le dc.le da.le
      (by simp [residualD,xz]; omega)
  have mx := cutMem.mpr ⟨xr.ne,xb.ne⟩
  have dx : M.demand x = 1 := hx.1
  have dA : M.demand a = 2 := (t.sub _ ha).1
  have dC : M.demand c = 2 := (t.sub _ hc).1
  have dY : M.demand y = 1 := hy
  constructor
  · intro e
    obtain ⟨U,Z,p,k,lo⟩ := cutBlock br n (A := {x,z}) (by simp [xz])
      (by simp [xb.symm,xr.symm,zb.symm,e.symm])
    have ux := k.root mx (by have := lo x (by simp); omega)
    have small := cutSmall br n k
    have ay : a ∉ U := fun g => by
      have := three ux g (k.spread my dY g ya) xa.ne yx.symm ya.ne.symm
      omega
    have uy : y ∉ U := fun g => ay (k.two ma dA.le ux g yx.symm xa.symm ya.symm)
    have uc : c ∉ U := fun g => ay (k.two ma dA.le ux g xc.ne xa.symm eac)
    have uz : z ∉ U := by
      intro g
      have := k.two ma dA.le ux g xz.ne xa.symm za.symm
      contradiction
    have zy := (k.mem _).mpr ⟨my,uy⟩
    have za' := (k.mem _).mpr ⟨ma,ay⟩
    have zc' := (k.mem _).mpr ⟨mc,uc⟩
    have zz := (k.mem _).mpr ⟨mz,uz⟩
    exact noDiamond k.np zy zc' za' zz ya yz eac.symm zc.symm za.symm yc nyc
      (by have := k.drop _ zy; have := k.le _ my; omega)
      (by have := k.oneBound zc' ux xc.symm; have := k.le _ mc; omega)
      (by have := k.oneBound za' ux xa.symm; have := k.le _ ma; omega)
      (by have := k.oneBound zz ux xz.symm; have := lo z (by simp); omega)
  · by_contra nyr
    have l : M.load b + M.load r ≤ 3 := by
      by_contra! g
      have h := (P.path (four sy sa sc sz ya.ne yc yz.ne ac az cz)
        sy sa sc dy da dc ya eac yc nyc).1 (by omega)
      simp [q2,boost,t.tri hb hc bc] at h
    obtain ⟨U,Z,p,k,lo⟩ := tripleBlock ya (t.tri hb ha ab.symm) yz zb.symm za.symm
      xb xr xa.ne xz.ne yb (t.only hy yx ha ya hb ab) br n yr nyr l
    have ux := k.root (mem_erase.mpr ⟨yx.symm,mx⟩) (by have := lo x (by simp); omega)
    have ua := k.force (mem_erase.mpr ⟨ya.ne.symm,ma⟩) (singleton_subset_iff.mpr ux)
      (by simp [xa.symm]) (by rw [card_singleton]; have := lo a (by simp); omega)
    have uc := k.two (mem_erase.mpr ⟨yc.symm,mc⟩) dC.le ux ua xa.ne xc.symm eac.symm
    have uz := k.force (mem_erase.mpr ⟨yz.ne.symm,mz⟩)
      (insert_subset ux (insert_subset ua (singleton_subset_iff.mpr uc)))
      (by simp [xz.symm,za,zc]) (by
        simp only [card_insert_of_notMem (show x ∉ ({a,c} : Finset M.Vert) by simp [xa.ne,xc.ne]),
          card_pair ac]
        have := lo z (by simp)
        omega)
    have h := P.squeeze (U := U.erase x)
      (fun _ hv => mem_erase.mpr ⟨(mem_erase.mp hv).1,mem_of_mem_erase (k.sub (mem_of_mem_erase hv))⟩)
      (fun hv => (mem_erase.mp (k.sub (mem_of_mem_erase hv))).1 rfl) sy
      (mem_erase.mpr ⟨xa.ne.symm,ua⟩) (mem_erase.mpr ⟨xc.ne.symm,uc⟩)
      (mem_erase.mpr ⟨xz.ne.symm,uz⟩) ya yz az cz eac yc nyc dy da dc
    have h' := k.bound
    rw [overErase my,potUnit hx.1 ux] at h'
    have := (cutInfo br n).2.2.1
    omega

end

end DoubleTri
/-- **Lemma: Double-Triangle Spoke
    Exclusivity at Centers of Demand at Most Four.** -/
theorem double_triangle_spokes_exclusive_le_four {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x z : M.Vert) (hx : M.IsUnitVert x)
    (hz : M.IsCenterVert z) (hxz : M.Y.Adj x z)
    (A : Finset M.Vert) (hCard : A.card = 3)
    (hSub : ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj x w)
    (hTri : M.Y.IsClique (A : Set M.Vert))
    (hTouch : ∃ w ∈ A, M.Y.Adj z w) :
    (∀ w ∈ A, M.Y.Adj z w) ∧
    ((∃ y : M.Vert, M.IsUnitVert y ∧ y ≠ x ∧ M.Y.Adj z y ∧ ∃ w ∈ A, M.Y.Adj y w) →
      5 ≤ M.demand z) ∧
    (M.demand z ≤ 4 → ∀ w ∈ A, M.IsExclusiveAt z w x) := by
  classical
  have t : Tri M x A := ⟨hx,hCard,hSub,hTri⟩
  have nz : z ∉ A := by
    intro h
    have : M.demand z = 2 := (hSub z h).1
    unfold LoadedMinFailure.IsCenterVert at hz
    omega
  have all := (t.center nz hxz hTouch).2
  suffices claim : ∀ y : M.Vert, M.IsUnitVert y → y ≠ x → M.Y.Adj z y →
      ∀ a ∈ A, M.Y.Adj y a → 5 ≤ M.demand z by
    refine ⟨all,?_,?_⟩
    · rintro ⟨y,hy,e,f,a,h,g⟩
      exact claim y hy e f a h g
    · intro l a ha y hy zy
      refine ⟨fun g => ?_,by rintro rfl; exact (hSub a ha).2.symm⟩
      exact by_contra fun ne => (by have := claim y hy ne zy a ha g.symm; omega)
  intro y hy yx zy a ha ya
  by_contra! dz
  have iso := t.iso hy yx ha ya
  have zero := t.zero iso hy yx ha ya
  have findR (u v : M.Vert) :
      ∃ r : M.Vert, r ∉ A ∧ M.Y.Adj x r ∧ (∀ w ∈ A, ¬ M.Y.Adj r w) ∧ u ≠ r ∧ v ≠ r := by
    by_contra! hn
    have h := t.exterior.1
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    let B := univ.filter fun r => r ∉ A ∧ M.Y.Adj x r ∧ ∃ w ∈ A, M.Y.Adj r w
    have sub : neigh M univ x ⊆ insert u (insert v (A ∪ B)) := by
      intro r hr
      obtain ⟨_,xr⟩ := mem_filter.mp hr
      by_cases ru : r = u
      · exact mem_insert.mpr (.inl ru)
      by_cases rv : r = v
      · exact mem_insert_of_mem (mem_insert.mpr (.inl rv))
      refine mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (or_iff_not_imp_left.mpr
        fun g => mem_filter.mpr ⟨mem_univ _,g,xr,?_⟩)))
      by_contra! miss
      exact rv (hn r g xr miss (Ne.symm ru)).symm
    have k := card_le_card sub
    have := card_insert_le u (insert v (A ∪ B))
    have := card_insert_le v (A ∪ B)
    have := card_union_le A B
    change B.card ≤ 4 at h
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
    rw [degAll] at hx
    omega
  have common (u v : M.Vert) : M.load y ≤ 1 ∧ (u ≠ z → u ≠ a → v ≠ z → v ≠ a →
      M.Y.Adj y u → M.Y.Adj y v → u ≠ v → M.Y.Adj u v) := by
    obtain ⟨r,nr,xr,miss,ur,vr⟩ := findR u v
    obtain ⟨n,yr⟩ := t.contacts iso hy yx ha ya nz hxz zy.symm all (by omega) nr xr miss
    have k := t.common iso hy yx ha ya nz nr hxz xr zy.symm yr
      (fun e => miss a ha (e ▸ all a ha)) n miss
    exact And.intro k.1 (show u ≠ z → u ≠ a → v ≠ z → v ≠ a →
      M.Y.Adj y u → M.Y.Adj y v → u ≠ v → M.Y.Adj u v from
      fun uz ua vz va => k.2 u v uz ur ua vz vr va)
  let K := ((neigh M univ y).erase z).erase a
  have mem (v) (hv : v ∈ K) : v ≠ a ∧ v ≠ z ∧ M.Y.Adj y v :=
    ⟨(mem_erase.mp hv).1,(mem_erase.mp (mem_of_mem_erase hv)).1,
      (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2⟩
  have cl : M.Y.IsClique (K : Set M.Vert) := by
    intro u hu v hv
    obtain ⟨ua,uz,yu⟩ := mem u hu
    obtain ⟨va,vz,yv⟩ := mem v hv
    exact (common u v).2 uz ua vz va yu yv
  have k := cliqueBound M (insert y K) (by
    rw [coe_insert]; exact cl.insert fun v hv _ => (mem v hv).2.2)
  rw [card_insert_of_notMem (fun g => (mem y g).2.2.ne rfl)] at k
  unfold K at k
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne_of_mem_of_not_mem ha nz,
    mem_filter.mpr ⟨mem_univ _,ya⟩⟩),card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,zy.symm⟩)] at k
  have := (common x x).1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hy
  rw [degAll] at hy
  unfold neigh at hy
  omega


namespace DoubleTri
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x y a b c z r s : M.Vert} {A S U Z : Finset M.Vert} {p q : M.Vert → ℕ} {d : M.Vert → ℤ}

/-! ### Charged edges and exterior cliques

The slack above the parabolic potential bound counts excess demand and missing
edges twice. Counting vertices outside a unit component excludes orders nine
and ten at excess at most thirteen whenever a unit edge is present. -/

private lemma Patch.dem (P : Patch M S q d) (v : P.restrict.FVert) :
    P.restrict.cDemand v = d v.val :=
  (demDegree M q S v).trans (P.eq _ v.property)

private lemma initial (R : ProperChargedRestriction M) (hn : 9 ≤ R.fVerts.card)
    (hh : R.H ≤ 14) :
    ∃ q d, Patch M R.fVerts q d ∧ over M q R.fVerts = R.H ∧
      ∀ v : R.FVert, q v.val = R.charge v ∧ d v.val = R.cDemand v := by
  let q := fun v => if h : v ∈ R.fVerts then R.charge ⟨v,h⟩ else 0
  have e (v : R.FVert) : q v.val = R.charge v := by simp [q,v.property]
  let d := dem M R.fVerts q
  have f (v : R.FVert) : d v.val = R.cDemand v := by
    unfold d
    rw [← demDegree M _ _ v,e]
    rfl
  refine ⟨q,d,⟨R.proper,?_,?_,?_,fun _ _ => rfl,?_⟩,?_,fun v => ⟨e v,f v⟩⟩
  · intro v hv
    have := (((master_charged_restriction_floor M).2 R).2.2 (by omega) ⟨v,hv⟩).2
    rw [show q v = _ from e ⟨v,hv⟩]
    omega
  · intro v hv
    have := R.charge_le_deg_loss ⟨v,hv⟩
    change R.charge ⟨v,hv⟩ + deg (M.Y.induce (R.fVerts : Set M.Vert)) ⟨v,hv⟩ ≤ deg D v.val at this
    rw [show d v = _ from f ⟨v,hv⟩]
    unfold ceiling ProperChargedRestriction.cDemand ProperChargedRestriction.F
    omega
  · intro v hv
    rw [show d v = _ from f ⟨v,hv⟩]
    exact R.pos_demands _
  · have h : ∀ U, ¬ PaysDemands R.F U R.cDemand := R.nonpaying
    rw [show R.cDemand = (fun v => d v.val) from (funext f).symm] at h
    exact h
  · unfold over ProperChargedRestriction.H
    rw [← sum_attach R.fVerts (fun v => (q v : ℤ))]
    simp only [e]
    rfl

private noncomputable def slack (M : LoadedMinFailure D) (d : M.Vert → ℤ) (T : Finset M.Vert) :=
  2 * pot M d T - (T.card : ℤ) * (11 - T.card)

private lemma slackStep (ha : a ∉ A) :
    slack M d (insert a A) = slack M d A +
      2 * (d a - 1 + (A.card : ℤ) - (neigh M A a).card) := by
  unfold slack pot
  rw [edgeInsert _ _ _ ha,card_insert_of_notMem ha,sum_insert ha]
  push_cast
  ring

private lemma slackBound (pos : ∀ v ∈ S, 1 ≤ d v) : 0 ≤ slack M d S := by
  induction S using Finset.induction_on with
  | empty => simp [slack,pot,emptyEdges M]
  | @insert v S hv ih =>
    rw [slackStep hv]
    have := pos v (mem_insert_self _ _)
    have := card_le_card (show neigh M S v ⊆ S from filter_subset _ _)
    specialize ih (fun w hw => pos _ (mem_insert_of_mem hw))
    omega

private lemma slackExtras (pos : ∀ v ∈ S, 1 ≤ d v) (h : A ⊆ S)
    {E : Finset M.Vert} (cost : ∀ v ∈ S, v ∉ A → v ∉ E →
      1 ≤ d v - 1 + (A.card : ℤ) - (neigh M A v).card) :
    2 * ((S.card : ℤ) - A.card - E.card) + slack M d A ≤ slack M d S := by
  have aux (T : Finset M.Vert) (ht : T ⊆ S) (at' : A ⊆ T) :
      2 * ((T.card : ℤ) - A.card - (T ∩ E).card) + slack M d A ≤ slack M d T := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases eq : A = T
      · rw [← eq]
        omega
      obtain ⟨v,hv,va⟩ := Finset.exists_of_ssubset (show A ⊂ T from
        ⟨at',fun g => eq (Subset.antisymm at' g)⟩)
      have ha : A ⊆ T.erase v := fun w hw => mem_erase.mpr ⟨ne_of_mem_of_not_mem hw va,at' hw⟩
      specialize ih _ (erase_ssubset hv) ((erase_subset _ _).trans ht) ha
      have vt := ht hv
      conv_lhs => rw [← insert_erase (show v ∈ T from hv)]
      conv_rhs => rw [← insert_erase (show v ∈ T from hv)]
      have hne := notMem_erase v T
      generalize T.erase v = B at ha ih hne ⊢
      rw [slackStep hne,card_insert_of_notMem hne]
      by_cases e : v ∈ E
      · rw [insert_inter_of_mem e,card_insert_of_notMem (fun g => hne (mem_inter.mp g).1)]
        have := pos _ vt
        have := card_le_card (show neigh M B v ⊆ B from filter_subset _ _)
        omega
      rw [insert_inter_of_notMem e]
      have := cost v vt (fun g => hne (ha g)) e
      have le := card_le_card (show B.filter (M.Y.Adj v) \ A.filter (M.Y.Adj v) ⊆ B \ A by
        intro w hw
        simp only [mem_sdiff,mem_filter] at hw ⊢
        tauto)
      rw [card_sdiff_of_subset (filter_subset_filter _ ha),card_sdiff_of_subset ha] at le
      have := card_le_card ha
      unfold neigh at *
      omega
  have := aux S Subset.rfl h
  have := card_le_card (inter_subset_right (s₁ := S) (s₂ := E))
  omega


private lemma Patch.component (P : Patch M S q d) (hs : 9 ≤ S.card)
    (H : over M q S ≤ 13) (ha : a ∈ S) (hb : b ∈ S)
    (da : d a = 1) (db : d b = 1) (ab : M.Y.Adj a b) :
    ∃ A ⊆ S, a ∈ A ∧ b ∈ A ∧ A.card ≤ 3 ∧
      ∀ v ∈ S, d v = 1 → v ∉ A → ∀ u ∈ A, ¬ M.Y.Adj v u := by
  let R := P.restrict
  let G := R.F.induce (R.cUnits : Set R.FVert)
  have lift (v) (hv : v ∈ S) (dv : d v = 1) : (⟨v,hv⟩ : R.FVert) ∈ R.cUnits :=
    mem_filter.mpr ⟨mem_univ _,(P.dem _).trans dv⟩
  let i : ↥R.cUnits := ⟨⟨a,ha⟩,lift _ ha da⟩
  let j : ↥R.cUnits := ⟨⟨b,hb⟩,lift _ hb db⟩
  let C := G.connectedComponentMk i
  let W := {v : ↥R.cUnits // G.connectedComponentMk v = C}
  let f := fun w : W => w.val.val.val
  let A := univ.image f
  have mem (v : M.Vert) : v ∈ A ↔ ∃ w : W, f w = v := by simp [A]
  refine ⟨A,?_,(mem a).mpr ⟨⟨i,rfl⟩,rfl⟩,
    (mem b).mpr ⟨⟨j,ConnectedComponent.sound (Adj.reachable (G := G) (u := j) (v := i)
      ab.symm)⟩,rfl⟩,?_,?_⟩
  · intro v hv
    obtain ⟨w,rfl⟩ := (mem _).mp hv
    exact w.val.val.property
  · have k : Nat.card W ≤ 3 := (excess_thirteen_unit_component_le_three M R hs
      ((patchH P).le.trans H)).1 C
    exact card_image_le.trans (by rw [card_univ,← Nat.card_eq_fintype_card]; exact k)
  · intro v hv dv nv u hu e
    obtain ⟨w,rfl⟩ := (mem _).mp hu
    let l : ↥R.cUnits := ⟨⟨v,hv⟩,lift _ hv dv⟩
    exact nv ((mem _).mpr ⟨⟨l,(ConnectedComponent.sound
      (Adj.reachable (G := G) (u := l) (v := w.val) e)).trans w.property⟩,rfl⟩)

private lemma slackLarge (M : LoadedMinFailure D) (S : Finset M.Vert) (h : 8 ≤ S.card) :
    2 * ((S.card : ℤ) - 8) ≤ slack M (fun _ => 1) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases eq : S.card = 8
    · simpa [eq] using (slackBound (M := M) (d := fun _ => 1) (S := S) (fun _ _ => le_rfl))
    have n : ¬M.Y.IsClique (S : Set M.Vert) := fun k => eq (le_antisymm (cliqueBound M S k) h)
    unfold SimpleGraph.IsClique Set.Pairwise at n
    push Not at n
    obtain ⟨u,hu,v,hv,uv,n⟩ := n
    change u ∈ S at hu
    have hv' := mem_erase.mpr ⟨uv.symm,show v ∈ S from hv⟩
    have ht := card_le_card (show neigh M (S.erase u) u ⊆ (S.erase u).erase v by
      intro w hw
      exact mem_erase.mpr ⟨fun e => n (e ▸ (mem_filter.mp hw).2),(mem_filter.mp hw).1⟩)
    specialize ih _ (erase_ssubset hu) (by rw [card_erase_of_mem hu]; omega)
    have e := slackStep (M := M) (d := fun _ => 1) (notMem_erase u S)
    rw [insert_erase hu,card_erase_of_mem hu] at e
    rw [card_erase_of_mem hv',card_erase_of_mem hu] at ht
    rw [card_erase_of_mem hu] at ih
    omega

private lemma Patch.large (P : Patch M S q d) (hs : 9 ≤ S.card)
    (H : over M q S ≤ 13) (ha : a ∈ S) (hb : b ∈ S)
    (da : d a = 1) (db : d b = 1) (ab : M.Y.Adj a b) :
    11 ≤ S.card := by
  obtain ⟨A,sub,ha,hb,k,miss⟩ := P.component hs H ha hb da db ab
  have lo := card_le_card (insert_subset ha (singleton_subset_iff.mpr hb))
  rw [card_pair ab.ne] at lo
  have extra (T) (ht : T ⊆ S) (at' : A ⊆ T) :
      2 * ((S.card : ℤ) - T.card) + slack M d T ≤ slack M d S := by
    simpa using slackExtras P.pos ht (M := M) (E := ∅) (by
      intro v hv nv _
      have := P.pos v hv
      have := card_le_card (show neigh M T v ⊆ T from filter_subset _ _)
      by_cases e : d v = 1
      · have := card_le_card (show neigh M T v ⊆ T.erase a from fun w hw =>
          mem_erase.mpr ⟨fun g => miss v hv e (fun i => nv (at' i)) a ha
            (g ▸ (mem_filter.mp hw).2),(mem_filter.mp hw).1⟩)
        rw [card_erase_of_mem (at' ha)] at this
        have := card_le_card at'
        omega
      omega)
  by_contra! tooSmall
  have sl : 2 * ((S.card : ℤ) - 3) + 2 * ((S.card : ℤ) - 8) ≤ slack M d S := by
    by_cases ex : ∃ v ∈ S, v ∉ A ∧ d v = 1
    · obtain ⟨v,hv,nv,e⟩ := ex
      have h := extra _ (insert_subset hv sub) (subset_insert _ _)
      rw [slackStep nv,card_insert_of_notMem nv,e,
        show neigh M A v = ∅ from filter_eq_empty_iff.mpr (miss v hv e nv),card_empty] at h
      have := slackBound (M := M) (d := d) (S := A) (fun v hv => P.pos _ (sub hv))
      omega
    have base := slackLarge M S (by omega)
    have ls : (S.card : ℤ) + (S.card - A.card : ℕ) ≤ ∑ v ∈ S, d v := by
      have su := sum_le_sum (s := S) (f := fun v => (1 : ℤ) + if v ∉ A then 1 else 0)
        (g := d) (by
          intro v hv
          have := P.pos v hv
          split
          · next h => have : d v ≠ 1 := fun e => ex ⟨v,hv,h,e⟩
                      omega
          omega)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter,sum_const,nsmul_eq_mul,
        mul_one,show S.filter (fun v => v ∉ A) = S \ A by ext; simp,card_sdiff_of_subset sub] at su
      exact su
    unfold slack pot at *
    rw [sum_const,nsmul_eq_mul,mul_one] at base
    omega
  unfold slack at sl
  rw [P.total] at sl
  interval_cases S.card <;> norm_num at sl <;> omega

private lemma Patch.light (P : Patch M S q d) (hs : 9 ≤ S.card)
    (H : over M q S ≤ 13) (ha : a ∈ S) (hb : b ∈ S)
    (da : d a = 1) (db : d b = 1) (ab : M.Y.Adj a b) : q a ≤ 2 := by
  have sz := P.large hs H ha hb da db ab
  let R := P.restrict
  have cap (v : R.FVert) : R.charge v ≤ 7 := by
    have := (((master_charged_restriction_floor M).2 R).2.2 (by
      change 4 ≤ S.card; omega) v).2
    have hh : R.H ≤ 13 := (patchH P).le.trans H
    omega
  let u : R.FVert := ⟨a,ha⟩
  let v : R.FVert := ⟨b,hb⟩
  by_contra! heavy
  apply heavy.not_ge
  refine ((master_short_token_and_clique_release M).2.2.2 R
    ((patchH P).le.trans (by omega)) cap u v ((P.dem _).trans da) ((P.dem _).trans db) ab).1 ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  by_contra! bad
  have e := P.eq a ha
  rw [da] at e
  have g : Fintype.card R.FVert = S.card := Fintype.card_coe _
  have card : (univ.filter (R.F.Adj u)).card = (neigh M S a).card := by
    have he : deg R.F u = (neigh M S a).card := degSub M S u
    simpa [deg,neighborSet,Nat.card_eq_fintype_card,Fintype.card_subtype] using he
  have h := card_le_card (show (univ : Finset R.FVert) ⊆ insert u
      ((univ.filter (R.F.Adj u)) ∪ (univ.filter fun w => w ≠ u ∧ ¬ R.F.Adj u w)) by
    intro w _
    simp; tauto)
  rw [card_univ,g] at h
  have := card_insert_le u ((univ.filter (R.F.Adj u)) ∪
    (univ.filter fun w => w ≠ u ∧ ¬ R.F.Adj u w))
  have := card_union_le (univ.filter (R.F.Adj u)) (univ.filter fun w => w ≠ u ∧ ¬ R.F.Adj u w)
  unfold DoubleTri.dem at e
  omega


private lemma Patch.capBound (P : Patch M S q d) (hs : 4 ≤ S.card)
    (v) (hv : v ∈ S) : (q v : ℤ) ≤ over M q S - 6 := by
  rw [← patchH P]
  exact (((master_charged_restriction_floor M).2 P.restrict).2.2 hs ⟨v,hv⟩).2

private lemma Patch.choose (P : Patch M S q d) (hs : 9 ≤ S.card)
    (sub : A ⊆ S) (hc : A.card = 3)
    (few : ∃ E : Finset M.Vert, E.card ≤ 2 ∧ ∀ v ∈ S, v ∉ A → d v = 1 →
      (∀ w ∈ A, M.Y.Adj v w) → v ∈ E)
    (H : over M q S ≤ 14) :
    ∃ T Q, Patch M T Q d ∧ T ⊆ S ∧ A ⊆ T ∧ 9 ≤ T.card ∧
      over M Q T ≤ over M q S ∧ (∀ v ∈ T, q v ≤ Q v) ∧
      ∀ v ∈ T, v ∉ A → Q v ≤ 5 := by
  let L := S.powerset.filter fun T => A ⊆ T ∧ 5 ≤ T.card ∧ pot M d T ≤ over M q S
  obtain ⟨T,hT,hmin⟩ := exists_min_image L Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,sub,by omega,P.total.le⟩⟩
  obtain ⟨hT,hA,h5,ht⟩ := mem_filter.mp hT
  have ts := mem_powerset.mp hT
  have h9 : 9 ≤ T.card := by
    obtain ⟨E,hE,he⟩ := few
    have pos := fun v (hv : v ∈ T) => P.pos v (ts hv)
    have h := slackExtras (M := M) pos hA (E := E) (by
      intro v hv nv ne
      have := pos _ hv
      have s : neigh M A v ⊆ A := filter_subset _ _
      have := card_le_card s
      by_contra! bad
      have e := eq_of_subset_of_card_le s (by omega)
      exact ne (he v (ts hv) nv (by omega) (fun w hw =>
        (mem_filter.mp (show w ∈ neigh M A v from e.symm ▸ hw)).2)))
    have := slackBound (M := M) (S := A) (d := d) (fun v hv => P.pos _ (sub hv))
    have := slackBound (M := M) pos
    unfold slack at *
    by_contra! low
    interval_cases T.card <;> norm_num at * <;> omega
  obtain ⟨Q,B,le⟩ := P.trim T ts (by omega) (by omega)
  refine ⟨T,Q,B,ts,hA,h9,B.total.symm.le.trans ht,le,?_⟩
  intro v hv nv
  have h : over M q S < pot M d (T.erase v) := by
    by_contra! hn
    exact (card_erase_lt_of_mem hv).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans ts),fun w hw =>
        mem_erase.mpr ⟨ne_of_mem_of_not_mem hw nv,hA hw⟩,by rw [card_erase_of_mem hv]; omega,hn⟩))
  have he := B.eq v hv
  unfold DoubleTri.dem at he
  have hi := edgeInsert M (T.erase v) v (notMem_erase _ _)
  have hn := neighInsert M (T.erase v) v v (notMem_erase _ _)
  simp [insert_erase hv] at hn
  rw [insert_erase hv,← hn] at hi
  unfold pot at ht h
  rw [card_erase_of_mem hv] at h
  have := add_sum_erase T d hv
  omega

private lemma Patch.compare (P : Patch M S q d) (hs : 9 ≤ S.card) (H : over M q S ≤ 14)
    (ha : a ∈ S) (hb : b ∈ S) (da : d a = 1) (db : d b = 1)
    (ab : M.Y.Adj a b) (hr : r ∈ S) (ar : M.Y.Adj a r) (br : b ≠ r) :
    q a ≤ q r := by
  by_contra! g
  obtain ⟨U,Z,p,k,h,e⟩ := P.one (by
    intro v hv
    have := P.capBound (by omega) v hv
    omega) ha da hr ar g
  have u := k.spread (mem_erase.mpr ⟨br,hb⟩) db h ab.symm
  have hh := card_le_card (insert_subset h (singleton_subset_iff.mpr u))
  rw [card_pair ab.ne] at hh
  have f := P.floor U (k.sub.trans (erase_subset _ _))
  by_cases hi : U.card = 2
  · have := f.1 hi
    omega
  have := f.2 (by omega)
  omega

/-- A unit edge in a triangle in the minimum restriction. The third vertex may
have demand two at excess at most thirteen. -/
private structure Site (M : LoadedMinFailure D) (S : Finset M.Vert) (q : M.Vert → ℕ)
    (d : M.Vert → ℤ) (a b c : M.Vert) : Prop where
  P : Patch M S q d
  size : 9 ≤ S.card
  H : over M q S ≤ 14
  ma : a ∈ S
  mb : b ∈ S
  mc : c ∈ S
  da : d a = 1
  db : d b = 1
  dc : d c ≤ 2
  ab : M.Y.Adj a b
  ac : M.Y.Adj a c
  bc : M.Y.Adj b c
  one : 1 ≤ q a
  caseH : over M q S ≤ 13 ∨ (d c = 1 ∧ 2 ≤ q a)
  off : ∀ v ∈ S, v ≠ a → v ≠ b → v ≠ c → q v ≤ 5

private noncomputable abbrev outside (M : LoadedMinFailure D) (S : Finset M.Vert)
    (a b c : M.Vert) := ((neigh M S a).erase b).erase c

variable (t : Site M S q d a b c)
include t

private lemma Site.card : (outside M S a b c).card + q a = 9 := by
  have h := t.P.eq _ t.ma
  rw [t.da] at h
  unfold DoubleTri.dem at h
  unfold outside
  rw [card_erase_of_mem (mem_erase.mpr ⟨t.bc.ne.symm,mem_filter.mpr ⟨t.mc,t.ac⟩⟩),
    card_erase_of_mem (mem_filter.mpr ⟨t.mb,t.ab⟩)]
  unfold neigh at h
  have := t.P.cap a t.ma
  omega

omit t in
private lemma outMem : r ∈ outside M S a b c ↔
    r ∈ S ∧ M.Y.Adj a r ∧ r ≠ b ∧ r ≠ c := by
  simp only [outside,neigh,mem_erase,mem_filter]; tauto

private lemma Site.side (hr : r ∈ outside M S a b c) : q a ≤ q r ∧ q r ≤ 5 := by
  obtain ⟨h,e,f,g⟩ := outMem.mp hr
  exact ⟨t.P.compare t.size t.H t.ma t.mb t.da t.db t.ab h e f.symm,
    t.off r h e.ne.symm f g⟩

private lemma Site.charges :
    q a ≤ 5 ∧ q a ≤ q c ∧ (d c = 1 → q b = q a ∧ q c = q a) ∧ ∀ v ∈ S, q v ≤ 7 := by
  have h := t.H
  have size := t.size
  have low := t.P.compare size h t.ma t.mb t.da t.db t.ab t.mc t.ac t.bc.ne
  have eq (e : d c = 1) : q b = q a ∧ q c = q a := by
    have := t.P.compare size h t.ma t.mc t.da e t.ac t.mb t.ab t.bc.ne.symm
    have := t.P.compare size h t.mb t.mc t.db e t.bc t.ma t.ab.symm t.ac.ne.symm
    have := t.P.compare size h t.mc t.mb e t.db t.bc.symm t.ma t.ac.symm t.ab.ne.symm
    omega
  have bound := t.P.capBound (by omega) a t.ma
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (outside M S a b c).card by have := t.card; omega)
  have top := (t.side hr).1.trans (t.side hr).2
  refine ⟨top,low,eq,?_⟩
  intro v hv
  rcases t.caseH with e|⟨e,_⟩
  · have := t.P.capBound (by omega) v hv
    omega
  obtain ⟨i,j⟩ := eq e
  by_cases va : v = a
  · subst v; omega
  by_cases vb : v = b
  · subst v; omega
  by_cases vc : v = c
  · subst v; omega
  exact (t.off v hv va vb vc).trans (by decide)


private lemma Site.clique : M.Y.IsClique (outside M S a b c : Set M.Vert) := by
  intro r hr s hs rs
  by_contra n
  obtain ⟨lr,ur⟩ := t.side hr
  obtain ⟨ls,us⟩ := t.side hs
  obtain ⟨mr,ar,rb,rc⟩ := outMem.mp hr
  obtain ⟨ms,as',sb,sc⟩ := outMem.mp hs
  obtain ⟨U,Z,p,k,ua,h,_⟩ := t.P.pair t.charges.2.2.2 t.ma t.da mr ms ar as' rs n (by omega)
  have ub := k.spread (mem_erase.mpr ⟨sb.symm,mem_erase.mpr ⟨rb.symm,t.mb⟩⟩) t.db ua t.ab.symm
  have uc := k.two (mem_erase.mpr ⟨sc.symm,mem_erase.mpr ⟨rc.symm,t.mc⟩⟩) t.dc
    ua ub t.ab.ne t.ac.symm t.bc.symm
  have := (t.P.floor U ((k.sub.trans (erase_subset _ _)).trans (erase_subset _ _))).2
    (three ua ub uc t.ab.ne t.ac.ne t.bc.ne)
  have := t.one
  have := t.H
  rcases t.caseH with h|⟨_,h⟩ <;> omega

private lemma Site.range : 2 ≤ q a ∧ q a ≤ 3 := by
  let K := insert a (outside M S a b c)
  have cl : M.Y.IsClique (K : Set M.Vert) := by
    unfold K
    rw [coe_insert]
    exact t.clique.insert fun w hw _ => (outMem.mp hw).2.1
  have n := cliqueBound M K cl
  have hc : K.card + q a = 10 := by
    rw [show K.card = (outside M S a b c).card + 1 from
      card_insert_of_notMem (fun g => (outMem.mp g).2.1.ne rfl)]
    have := t.card
    omega
  refine ⟨by omega,?_⟩
  by_contra! bad
  have h := t.size
  have sub : K ⊆ S := insert_subset t.ma fun v hv => (outMem.mp hv).1
  have cost := cliqueCost (q := q) (m := q a) cl (by
    intro v hv
    rcases mem_insert.mp hv with e|g
    · rw [e]
    exact (t.side g).1)
  have f := (t.P.floor (S \ K) sdiff_subset).2 (by
    rw [card_sdiff_of_subset sub]; omega)
  rw [t.P.potEq _ sdiff_subset,Finset.sdiff_sdiff_eq_self sub] at f
  have := t.H
  have := t.charges.1
  interval_cases q a <;> interval_cases K.card <;> norm_num at * <;> omega

private lemma Site.swap (dc : d c = 1) : Site M S q d a c b :=
  ⟨t.P,t.size,t.H,t.ma,t.mc,t.mb,t.da,dc,(by rw [t.db]; decide),t.ac,t.ab,t.bc.symm,t.one,
    Or.inr ⟨t.db,t.range.1⟩,fun v h va vc vb => t.off _ h va vb vc⟩

private lemma Site.gap :
    (∃ r ∈ outside M S a b c, ¬ M.Y.Adj r c) ∨
    (d c = 1 ∧ ∃ r ∈ outside M S a b c, ¬ M.Y.Adj r b) := by
  by_contra! bad
  obtain ⟨all,other⟩ := bad
  let K := outside M S a b c
  have za : a ∉ K := fun h => (outMem.mp h).2.1.ne rfl
  have zb : b ∉ K := fun h => (outMem.mp h).2.2.1 rfl
  have zc : c ∉ K := fun h => (outMem.mp h).2.2.2 rfl
  have h : M.Y.IsClique (↑(insert a (insert c K)) : Set M.Vert) := by
    rw [coe_insert,coe_insert]
    apply (t.clique.insert (fun v hv _ => (all v hv).symm)).insert
    intro v hv _
    rcases Set.mem_insert_iff.mp hv with rfl|g
    · exact t.ac
    exact (outMem.mp g).2.1
  have e := t.card
  change K.card + q a = 9 at e
  have k := cliqueBound M _ h
  rw [card_insert_of_notMem (by simp [t.ac.ne,za]),card_insert_of_notMem zc] at k
  have dc : d c = 1 := by
    rcases t.caseH with g|g
    · have := t.P.light t.size g t.ma t.mb t.da t.db t.ab
      omega
    exact g.1
  have l := cliqueBound M (insert b (insert a (insert c K))) (by
    rw [coe_insert]
    apply h.insert
    intro v hv _
    rcases mem_insert.mp hv with rfl|g
    · exact t.ab.symm
    rcases mem_insert.mp g with rfl|g
    · exact t.bc
    exact (other dc v g).symm)
  rw [card_insert_of_notMem (by simp [t.ab.ne.symm,t.bc.ne,zb]),
    card_insert_of_notMem (by simp [t.ac.ne,za]),card_insert_of_notMem zc] at l
  have := t.range.2
  omega


omit t in
private lemma Block.upper (k : Block M S U Z p q d)
    (eq : ∀ v ∈ S, dem M S q v = d v) :
    pot M d U + over M p Z ≤ over M q S := by
  have hz : S \ U = Z := by ext v; exact mem_sdiff.trans (k.mem v).symm
  have h := potComplement M q S U k.sub
  rw [hz] at h
  have e : pot M d U = pot M (dem M S q) U := by
    unfold pot
    rw [sum_congr (s₁ := U) (f := dem M S q) (g := d) rfl (fun v hv => eq v (k.sub hv))]
  have := overMono (p := p) (q := q) (M := M) (S := Z) (fun v hv => k.le _ ((k.mem _).mp hv).1)
  omega

-- Merging a missing pair releases exactly the two unit endpoints. The
-- six remaining exterior vertices each gain at least one unit of charge.
private lemma Site.residual (hr : r ∈ outside M S a b c) (n : ¬ M.Y.Adj r c) :
    q a = 2 ∧ q c ≤ 3 ∧ ∃ Z p, Patch M Z p (dem M Z p) ∧ over M p Z ≤ 13 ∧
      S.card ≤ Z.card + 4 ∧ ∀ v ∈ (outside M S a b c).erase r,
        v ∈ Z ∧ 3 ≤ p v ∧ dem M Z p v + 1 ≤ d v ∧ (M.Y.Adj b v → 3 ≤ d v) := by
  have H := t.H
  obtain ⟨_,low,_,cap⟩ := t.charges
  obtain ⟨lr,ur⟩ := t.side hr
  have qa := t.range.1
  obtain ⟨mr,ar,rb,rc⟩ := outMem.mp hr
  obtain ⟨U,Z,p,k,ua,h,hp⟩ := t.P.pair cap t.ma t.da mr t.mc ar t.ac rc n
    (by have := cap _ t.mc; omega)
  have ub := k.spread (mem_erase.mpr ⟨t.bc.ne,mem_erase.mpr ⟨rb.symm,t.mb⟩⟩) t.db ua t.ab.symm
  have sub := (k.sub.trans (erase_subset _ _)).trans (erase_subset _ _)
  have hh := card_le_card (insert_subset ua (singleton_subset_iff.mpr ub))
  rw [card_pair t.ab.ne] at hh
  have u2 : U.card = 2 := by
    by_contra g
    have := (t.P.floor U sub).2 (by omega)
    omega
  have f := (t.P.floor U sub).1 u2
  have eu : U = {a,b} := (eq_of_subset_of_card_le (insert_subset ua
    (singleton_subset_iff.mpr ub)) (by rw [u2,card_pair t.ab.ne])).symm
  have sz : Z ⊆ S := fun v hv => mem_of_mem_erase (mem_of_mem_erase ((k.mem v).mp hv).1)
  have hc := mem_erase.mpr ⟨rc.symm,t.mc⟩
  have up := k.upper (by
    intro v hv
    rw [demErase hc,demErase mr,t.P.eq _ (mem_of_mem_erase (mem_of_mem_erase hv))])
  rw [overErase hc,overErase mr,show boost M q r c = q c by simp [boost,n]] at up
  refine ⟨by omega,by omega,Z,p,⟨(card_le_card sz).trans_lt t.P.small,?_,?_,k.pos,fun _ _ => rfl,k.np⟩,
    by omega,?_,?_⟩
  · intro v hv
    have := cap v (sz hv)
    have := k.le v ((k.mem v).mp hv).1
    unfold boost at *
    split_ifs at * <;> omega
  · intro v hv
    have := k.drop v hv
    have := k.le v ((k.mem v).mp hv).1
    have := t.P.bound _ (sz hv)
    omega
  · have e : Z = ((S.erase r).erase c) \ U := by ext; exact (k.mem _).trans mem_sdiff.symm
    rw [e,card_sdiff_of_subset k.sub,card_erase_of_mem hc,card_erase_of_mem mr]
    omega
  intro v hv
  obtain ⟨vr,hv⟩ := mem_erase.mp hv
  obtain ⟨vs,av,vb,vc⟩ := outMem.mp hv
  have vz := (k.mem v).mpr ⟨mem_erase.mpr ⟨vc,mem_erase.mpr ⟨vr,vs⟩⟩,
    by simp [eu,av.ne.symm,vb]⟩
  have e := hp v av.ne.symm
  have d' := k.drop v vz
  have := k.pos v vz
  have := k.oneBound vz ua av.symm
  refine ⟨vz,?_,by omega,fun bv => ?_⟩
  · rw [e]
    have := (t.side hv).1
    simp only [boost,t.clique hr hv vr.symm,↓reduceIte]
    omega
  · have hc' : neigh M U v = U := filter_eq_self.mpr (by
      rw [eu]
      simp [av.symm,bv.symm])
    rw [hc',u2] at d'
    omega


omit t in
private lemma Block.savings (k : Block M S U Z p q d)
    (eq : ∀ v ∈ S, dem M S q v = d v) (ha : A ⊆ Z)
    (save : ∀ v ∈ A, p v < q v) :
    pot M d U + 12 + A.card ≤ over M q S := by
  have hz : S \ U = Z := by ext v; exact mem_sdiff.trans (k.mem v).symm
  have h := potComplement M q S U k.sub
  rw [hz] at h
  have e : pot M d U = pot M (dem M S q) U := by
    unfold pot
    rw [sum_congr (s₁ := U) (f := dem M S q) (g := d) rfl (fun v hv => eq v (k.sub hv))]
  have l : ∑ v ∈ Z, ((p v : ℤ) + if v ∈ A then 1 else 0) ≤ ∑ v ∈ Z, (q v : ℤ) := by
    apply sum_le_sum
    intro v hv
    split
    · next g => have := save v g; omega
    · have := k.le v ((k.mem _).mp hv).1; omega
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha] at l
  simp only [sum_const,nsmul_eq_mul,mul_one] at l
  have := k.floorZ
  unfold over at *
  omega

-- Every additional common neighbor in the exterior clique allows another
-- omission in the merger, using one unit of the remaining excess.
private lemma Site.commonCost (hr : r ∈ outside M S a b c) (n : ¬ M.Y.Adj r c) :
    9 + (q r : ℤ) + q c + ((outside M S a b c).filter (M.Y.Adj c)).card ≤ over M q S := by
  let A := (outside M S a b c).filter (M.Y.Adj c)
  obtain ⟨mr,ar,rb,rc⟩ := outMem.mp hr
  have hc := mem_erase.mpr ⟨rc.symm,t.mc⟩
  have qa := t.range.1
  obtain ⟨_,low,_,cap⟩ := t.charges
  obtain ⟨lr,ur⟩ := t.side hr
  have uc := cap _ t.mc
  have good (v) (hv : v ∈ insert a A) : M.Y.Adj r v ∧ M.Y.Adj c v ∧ q a ≤ q v := by
    rcases mem_insert.mp hv with e|g
    · subst v; exact ⟨ar.symm,t.ac.symm,le_rfl⟩
    obtain ⟨hv,cv⟩ := mem_filter.mp g
    exact ⟨t.clique hr hv (fun e => n (e.symm ▸ cv.symm)),cv,(t.side hv).1⟩
  have cl : M.Y.IsClique (↑(insert a A) : Set M.Vert) := by
    rw [coe_insert]
    have k : M.Y.IsClique (A : Set M.Vert) := fun _ h _ g => t.clique
      (mem_filter.mp h).1 (mem_filter.mp g).1
    exact k.insert fun v hv _ => (outMem.mp (mem_filter.mp hv).1).2.1
  have hub := (hubStart (t.P.fail ⟨r, mr⟩) mr).merge hc (by simp [inc,n]) cl
    (by intro v hv; exact ⟨(good v hv).2.1, by simp [inc,(good v hv).1]⟩)
    (L' := 0) (by omega) (by omega) (by intro v hv; have := (good v hv).2.2; omega)
  have sub : (S.erase r).erase c ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hf := hub.finish (by
    intro v hv
    have := cap v (sub hv)
    unfold boost inc
    split_ifs <;> omega)
  have eq (v) (hv : v ∈ (S.erase r).erase c) :
      dem M ((S.erase r).erase c) (boost M (boost M q r) c) v = d v := by
    rw [demErase hc,demErase mr,t.P.eq v (sub hv)]
  obtain ⟨U,Z,k⟩ := block ((card_le_card sub).trans_lt t.P.small)
    (by intro v hv; have := cap v (sub hv); unfold boost inc; split_ifs <;> omega)
    eq (fun v hv => t.P.bound v (sub hv))
    (by intro v _; unfold boost inc; split_ifs <;> omega) hf
  let p := fun v => q v + (boost M (inc M r) c v - if v ∈ insert a A then 1 else 0)
  have save (v) (hv : v ∈ insert a A) : p v < boost M (boost M q r) c v := by
    simp only [p,boost,inc,hv,(good v hv).1,(good v hv).2.1,↓reduceIte]
    omega
  have ua := k.root (mem_erase.mpr ⟨t.ac.ne,mem_erase.mpr ⟨ar.ne,t.ma⟩⟩)
    (by simp [t.da,boost,inc,t.ac.symm,ar.symm]; omega)
  have ub := k.spread (mem_erase.mpr ⟨t.bc.ne,mem_erase.mpr ⟨rb.symm,t.mb⟩⟩) t.db ua t.ab.symm
  have h := k.bound
  have H := t.H
  have er : boost M q r c = q c := by simp [boost,n]
  rw [overErase hc,overErase mr,er] at h
  have hh := card_le_card (insert_subset ua (singleton_subset_iff.mpr ub))
  rw [card_pair t.ab.ne] at hh
  have u2 : U.card = 2 := by
    by_contra g
    have := (t.P.floor U (k.sub.trans sub)).2 (by omega)
    omega
  have f := (t.P.floor U (k.sub.trans sub)).1 u2
  have eu : U = {a,b} := (eq_of_subset_of_card_le (insert_subset ua
    (singleton_subset_iff.mpr ub)) (by rw [u2,card_pair t.ab.ne])).symm
  have az : A ⊆ Z := by
    intro v hv
    obtain ⟨m,cv⟩ := mem_filter.mp hv
    obtain ⟨vs,av,vb,vc⟩ := outMem.mp m
    have vr : v ≠ r := fun e => n (e ▸ cv.symm)
    exact (k.mem _).mpr ⟨mem_erase.mpr ⟨vc,mem_erase.mpr ⟨vr,vs⟩⟩,
      by simp [eu,av.ne.symm,vb]⟩
  have l := k.savings eq az (fun v hv => save _ (mem_insert_of_mem hv))
  rw [overErase hc,overErase mr,er] at l
  change 9 + (q r : ℤ) + q c + A.card ≤ over M q S
  omega

private lemma Site.commonBound (hr : r ∈ outside M S a b c) (n : ¬ M.Y.Adj r c) :
    ((outside M S a b c).filter (M.Y.Adj c)).card ≤ 1 := by
  have := t.commonCost hr n
  have := t.charges.2.1
  have := t.range.1
  have := (t.side hr).1
  have := t.H
  omega

private lemma Site.count (hr : r ∈ outside M S a b c) (n : ¬ M.Y.Adj r c) :
    (outside M S a b c).card = 7 ∧
    4 ≤ ((outside M S a b c).filter fun v => 3 ≤ d v).card := by
  obtain ⟨qa,_,Z,p,B,H,sz,good⟩ := t.residual hr n
  let K := outside M S a b c
  have k7 : K.card = 7 := by have := t.card; unfold K; omega
  refine ⟨k7,?_⟩
  let L := (K.erase r).filter fun v => ¬ 3 ≤ d v
  suffices h : L.card ≤ 2 by
    have e := card_filter_add_card_filter_not (s := K.erase r) (fun v => 3 ≤ d v)
    rw [card_erase_of_mem hr,k7] at e
    have := card_le_card (filter_subset_filter (fun v => 3 ≤ d v) (erase_subset r K))
    change 4 ≤ (K.filter fun v => 3 ≤ d v).card
    unfold L at h
    omega
  by_cases big : 9 ≤ Z.card
  · suffices L.card ≤ 1 from this.trans (by decide)
    apply card_le_one.mpr
    intro v hv w hw
    by_contra ne
    obtain ⟨hv,dv⟩ := mem_filter.mp hv
    obtain ⟨hw,dw⟩ := mem_filter.mp hw
    obtain ⟨vz,vp,dv',_⟩ := good _ hv
    obtain ⟨wz,wp,dw',_⟩ := good _ hw
    have := B.pos _ vz
    have := B.pos _ wz
    have := B.light big H vz wz (by omega) (by omega) (t.clique (mem_of_mem_erase hv)
      (mem_of_mem_erase hw) ne)
    omega
  have qb : q b ≤ 2 := by
    rcases t.caseH with h|⟨e,_⟩
    · exact t.P.light t.size h t.mb t.ma t.db t.da t.ab.symm
    rw [(t.charges.2.2.1 e).1,qa]
  have hd := t.P.eq b t.mb
  rw [t.db] at hd
  unfold DoubleTri.dem at hd
  have sub : insert b (neigh M S b) ⊆ S := insert_subset t.mb (filter_subset _ _)
  have h := card_le_card (show L ⊆ S \ insert b (neigh M S b) by
    intro v hv
    obtain ⟨hv,lo⟩ := mem_filter.mp hv
    obtain ⟨vs,_,vb,_⟩ := outMem.mp (mem_of_mem_erase hv)
    exact mem_sdiff.mpr ⟨vs,fun g => (mem_insert.mp g).elim vb
      (fun e => lo ((good _ hv).2.2.2 (mem_filter.mp e).2))⟩)
  rw [card_sdiff_of_subset sub,card_insert_of_notMem (by simp [neigh])] at h
  omega


private lemma Site.big (hr : r ∈ outside M S a b c) (n : ¬ M.Y.Adj r c) :
    13 ≤ S.card := by
  let K := outside M S a b c
  have k7 : K.card = 7 := (t.count hr n).1
  have qc := (t.residual hr n).2.1
  have common : (K.filter (M.Y.Adj c)).card ≤ 1 := t.commonBound hr n
  have big : 13 ≤ S.card := by
    have hd := t.P.eq c t.mc
    have := t.P.pos _ t.mc
    unfold DoubleTri.dem at hd
    have hs : K ⊆ S := fun _ hv => (outMem.mp hv).1
    have sub := card_le_card (union_subset hs (show neigh M S c ⊆ S from filter_subset _ _))
    have eq : K ∩ neigh M S c = K.filter (M.Y.Adj c) := by
      ext v
      simp only [mem_inter,neigh,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs h.1,h.2⟩⟩
    have e := card_union_add_card_inter K (neigh M S c)
    rw [eq] at e
    omega
  exact big

private lemma Site.lightMark (hr : r ∈ outside M S a b c) (n : ¬ M.Y.Adj r c) :
    ∃ s ∈ outside M S a b c, ¬ M.Y.Adj s c ∧ q s = 2 := by
  have cost := t.commonCost hr n
  have top := t.H
  have qa := (t.residual hr n).1
  have low := t.charges.2.1
  have lr := (t.side hr).1
  by_cases e : q r = 2
  · exact ⟨r,hr,n,e⟩
  let K := outside M S a b c
  have miss (v) (hv : v ∈ K) : ¬ M.Y.Adj v c := by
    intro h
    have := card_pos.mpr (show ((outside M S a b c).filter (M.Y.Adj c)).Nonempty from
      ⟨v,mem_filter.mpr ⟨hv,h.symm⟩⟩)
    omega
  by_contra! bad
  have k7 : K.card = 7 := (t.count hr n).1
  have k := cliqueCost (q := q) (m := 3) t.clique (by
    intro v hv
    have := bad v hv (miss v hv)
    have := (t.side hv).1
    omega)
  change (K.card : ℤ) * (K.card - (1 : ℤ) + 2 * (3 : ℕ) - 12) ≤ 2 * over M q K at k
  rw [k7] at k
  norm_num at k
  have sub : insert a K ⊆ S := insert_subset t.ma fun v hv => (outMem.mp hv).1
  have na : a ∉ K := fun h => (outMem.mp h).2.1.ne rfl
  have sz := t.big hr n
  have f := (t.P.floor (S \ insert a K) sdiff_subset).2 (by
    rw [card_sdiff_of_subset sub,card_insert_of_notMem na,k7]; omega)
  rw [t.P.potEq _ sdiff_subset,Finset.sdiff_sdiff_eq_self sub] at f
  have eq : over M q (insert a K) = over M q K + 3 := by
    have ha : neigh M K a = K := filter_eq_self.mpr fun v hv => (outMem.mp hv).2.1
    unfold over
    rw [edgeInsert _ _ _ na,ha,sum_insert na,card_insert_of_notMem na,k7,qa]
    omega
  omega

private lemma Site.strictCost (hr : r ∈ outside M S a b c) (n : ¬ M.Y.Adj r c)
    (qr : q r = 2) :
    9 + (q r : ℤ) + q c + ((outside M S a b c).filter fun v => 2 < q v).card ≤ over M q S := by
  let A := (outside M S a b c).filter fun v => 2 < q v
  obtain ⟨mr,ar,rb,rc⟩ := outMem.mp hr
  have hc := mem_erase.mpr ⟨rc.symm,t.mc⟩
  have qa := (t.residual hr n).1
  obtain ⟨_,low,_,cap⟩ := t.charges
  have qc : q c = 2 := by
    rcases t.caseH with h|h
    · have := t.commonCost hr n; omega
    exact (t.charges.2.2.1 h.1).2.trans qa
  have cl : M.Y.IsClique (A : Set M.Vert) := fun _ h _ g => t.clique
    (mem_filter.mp h).1 (mem_filter.mp g).1
  have hub := (hubStart (t.P.fail ⟨r, mr⟩) mr).merge hc (by simp [inc,n]) (K := {a}) (by simp)
    (by simp [inc,ar.symm,t.ac.symm]) (L' := 8) (by omega) (by omega) (by simp; omega)
  let p := fun v => q v + ((boost M (inc M r) c v - if v ∈ ({a} : Finset _) then 1 else 0) -
    if v ∈ A then 1 else 0)
  have good (v) (hv : v ∈ A) : M.Y.Adj r v ∧ v ≠ a ∧ 2 < q v := by
    obtain ⟨m,h⟩ := mem_filter.mp hv
    exact ⟨t.clique hr m (by rintro rfl; omega),(outMem.mp m).2.1.ne.symm,h⟩
  have hf := hub.extractEither p cl (Or.inr (by
    intro v hv
    obtain ⟨rv,va,h⟩ := good _ hv
    simp [inc,boost,rv,va]
    omega)) (by
      intro v hv
      have := cap v (mem_of_mem_erase (mem_of_mem_erase hv))
      unfold boost inc
      split_ifs <;> omega) (fun _ _ => rfl)
  have sub : (S.erase r).erase c ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have eq (v) (hv : v ∈ (S.erase r).erase c) :
      dem M ((S.erase r).erase c) (boost M (boost M q r) c) v = d v := by
    rw [demErase hc,demErase mr,t.P.eq v (sub hv)]
  have le (v) (_ : v ∈ (S.erase r).erase c) : p v ≤ boost M (boost M q r) c v := by
    unfold p boost inc
    omega
  obtain ⟨U,Z,k⟩ := block ((card_le_card sub).trans_lt t.P.small)
    (by intro v hv; have := cap v (sub hv); have := le v hv; unfold boost at *; split_ifs at * <;> omega)
    eq (fun v hv => t.P.bound v (sub hv)) le hf
  have save (v) (hv : v ∈ A) : p v < boost M (boost M q r) c v := by
    obtain ⟨rv,va,h⟩ := good _ hv
    simp only [p,boost,inc,mem_singleton,va,hv,rv,↓reduceIte]
    omega
  have na : a ∉ A := fun h => (outMem.mp (mem_filter.mp h).1).2.1.ne rfl
  have ua := k.root (mem_erase.mpr ⟨t.ac.ne,mem_erase.mpr ⟨ar.ne,t.ma⟩⟩)
    (by simp [p,t.da,boost,inc,t.ac.symm,ar.symm,na]; omega)
  have ub := k.spread (mem_erase.mpr ⟨t.bc.ne,mem_erase.mpr ⟨rb.symm,t.mb⟩⟩) t.db ua t.ab.symm
  have h := k.bound
  have H := t.H
  have er : boost M q r c = q c := by simp [boost,n]
  rw [overErase hc,overErase mr,er] at h
  have hh := card_le_card (insert_subset ua (singleton_subset_iff.mpr ub))
  rw [card_pair t.ab.ne] at hh
  have u2 : U.card = 2 := by
    by_contra g
    have := (t.P.floor U (k.sub.trans sub)).2 (by omega)
    omega
  have f := (t.P.floor U (k.sub.trans sub)).1 u2
  have eu : U = {a,b} := (eq_of_subset_of_card_le (insert_subset ua
    (singleton_subset_iff.mpr ub)) (by rw [u2,card_pair t.ab.ne])).symm
  have az : A ⊆ Z := by
    intro v hv
    obtain ⟨m,high⟩ := mem_filter.mp hv
    obtain ⟨vs,av,vb,vc⟩ := outMem.mp m
    have vr : v ≠ r := by rintro rfl; omega
    exact (k.mem _).mpr ⟨mem_erase.mpr ⟨vc,mem_erase.mpr ⟨vr,vs⟩⟩,
      by simp [eu,av.ne.symm,vb]⟩
  have l := k.savings eq az (fun v hv => save _ hv)
  rw [overErase hc,overErase mr,er] at l
  change 9 + (q r : ℤ) + q c + A.card ≤ over M q S
  omega

private lemma Site.six (hr : r ∈ outside M S a b c) (n : ¬ M.Y.Adj r c) :
    (outside M S a b c).card = 7 ∧
    6 ≤ ((outside M S a b c).filter fun v => 3 ≤ d v).card := by
  let K := outside M S a b c
  have k7 : K.card = 7 := (t.count hr n).1
  have common : (K.filter (M.Y.Adj c)).card ≤ 1 := t.commonBound hr n
  have big := t.big hr n
  refine ⟨k7,?_⟩
  suffices (K.filter fun v => ¬ 3 ≤ d v).card ≤ 1 by
    have := card_filter_add_card_filter_not (s := K) (fun v => 3 ≤ d v)
    change 6 ≤ (K.filter fun v => 3 ≤ d v).card
    omega
  apply card_le_one.mpr
  intro u hu v hv
  by_contra ne
  obtain ⟨mu,du⟩ := mem_filter.mp hu
  obtain ⟨mv,dv⟩ := mem_filter.mp hv
  obtain ⟨s,ms⟩ := Finset.exists_of_ssubset (show insert u (insert v (K.filter (M.Y.Adj c))) ⊂ K from
    ⟨insert_subset mu (insert_subset mv (filter_subset _ _)),fun l => by
      have := card_le_card l
      have := card_insert_le u (insert v (K.filter (M.Y.Adj c)))
      have := card_insert_le v (K.filter (M.Y.Adj c))
      omega⟩)
  obtain ⟨ms,ns⟩ := ms
  simp only [mem_insert,mem_filter,ms,true_and,not_or] at ns
  obtain ⟨_,_,Z,p,B,H,sz,good⟩ := t.residual ms (mt Adj.symm ns.2.2)
  obtain ⟨uz,up,ud,_⟩ := good _ (mem_erase.mpr ⟨Ne.symm ns.1,mu⟩)
  obtain ⟨vz,vp,vd,_⟩ := good _ (mem_erase.mpr ⟨Ne.symm ns.2.1,mv⟩)
  have := B.pos _ uz
  have := B.pos _ vz
  have := B.light (by omega) H uz vz (by omega) (by omega) (t.clique mu mv ne)
  omega

private lemma Site.sideCost :
    13 + (((outside M S a b c).filter fun v => 2 < q v).card : ℤ) ≤ over M q S := by
  rcases t.gap with ⟨r,hr,n⟩|⟨dc,r,hr,n⟩
  · obtain ⟨s,hs,ns,qs⟩ := t.lightMark hr n
    have := t.strictCost hs ns qs
    have := t.charges.2.1
    have := t.range.1
    omega
  have e : outside M S a b c = outside M S a c b := by
    ext; simp only [outMem]; tauto
  rw [e] at hr ⊢
  obtain ⟨s,hs,ns,qs⟩ := (t.swap dc).lightMark hr n
  have := (t.swap dc).strictCost hs ns qs
  have := (t.swap dc).charges.2.1
  have := t.range.1
  omega

private lemma Site.result :
    (outside M S a b c).card = 7 ∧
    6 ≤ ((outside M S a b c).filter fun v => 3 ≤ d v).card := by
  rcases t.gap with ⟨r,hr,n⟩|⟨dc,r,hr,n⟩
  · exact t.six hr n
  have e : outside M S a b c = outside M S a c b := by
    ext; simp only [outMem]; tauto
  rw [e] at hr ⊢
  exact (t.swap dc).six hr n

end


-- The contact identity from DoubleLinks, specialized here to charged restrictions.
namespace Contact

private lemma signProd {E R : Type*} [Fintype E] [CommRing R]
    (f g : E → R) (h : ∀ e, f e = g e ∨ f e = -g e) :
    (∏ e, f e) = ∏ e, g e ∨ (∏ e, f e) = -(∏ e, g e) := by
  classical
  induction (Finset.univ : Finset E) using Finset.induction_on with
  | empty => simp
  | @insert e t he ih =>
    rw [Finset.prod_insert he, Finset.prod_insert he]
    rcases h e with h' | h' <;> rcases ih with ih | ih <;> simp [h', ih]


private lemma degreeEq {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    (univ.filter (G.Adj x)).card = deg G x := by
  classical
  simp [deg, Nat.card_eq_fintype_card, neighborSet, Fintype.card_subtype]

section
open Polynomial
variable {R : Type*} [CommRing R]

-- The vanishing coefficients of (X − Y) F(X) G(Y) z identify consecutive entries
-- on each diagonal. Its endpoints compare the two monic products.
private lemma diagProd (F G : R[X]) (a b : ℕ) (lt : b < a)
    (fd : F.natDegree ≤ a) (gd : G.natDegree ≤ b)
    (fa : F.coeff a = 1) (gb : G.coeff b = 1)
    (z : R)
    (zero : ∀ i ≤ a, ∀ j ≤ b,
      (((X - C X) * ((F.map (C : R →+* R[X])) * C (G * C z))).coeff i).coeff j = 0) :
    F * C z = X ^ (a-b) * (G * C z) := by
  have e (i j) (hi : i < a) (hj : j < b) :
      F.coeff i * (G * C z).coeff (j+1) = F.coeff (i+1) * (G * C z).coeff j := by
    have h := zero (i+1) hi (j+1) hj
    simpa [-map_mul,sub_mul,coeff_X_mul,coeff_C_mul,coeff_mul_C,coeff_map,sub_eq_zero] using h
  have e0 (i) (hi : i < a) : F.coeff i * (G * C z).coeff 0 = 0 := by
    have h := zero (i+1) hi 0 (Nat.zero_le _)
    simpa [-map_mul,sub_mul,coeff_X_mul,coeff_C_mul,coeff_mul_C,coeff_map] using h
  have step (i j) (hi : i ≤ a) (hj : j ≤ b) :
      F.coeff i * (G * C z).coeff j =
        if a ≤ i+j then (G * C z).coeff (i+j-a) else 0 := by
    induction j generalizing i with
    | zero =>
      by_cases h : i = a
      · simp [h,fa]
      · simpa [show ¬a ≤ i by omega] using e0 i (by omega)
    | succ j ih =>
      by_cases h : i = a
      · simp [h,fa]
      rw [e _ _ (by omega) (by omega),ih _ (by omega) (by omega),show i+1+j = i+(j+1) by omega]
  ext i
  rw [coeff_mul_C,coeff_X_pow_mul']
  by_cases hi : i ≤ a
  · have h := step i b hi le_rfl
    simp only [coeff_mul_C,gb,one_mul,show a ≤ i+b ↔ a-b ≤ i by omega,show i+b-a=i-(a-b) by omega] at h
    simpa only [coeff_mul_C] using h
  · rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree < i by omega),
      ite_eq_left (by omega),coeff_mul_C,coeff_eq_zero_of_natDegree_lt (show G.natDegree < i-(a-b) by omega)]
end

section
open Polynomial
variable {A R : Type*} [CommRing R] [Algebra ℚ R]

private lemma vanishEval [Fintype A] (a : A → ℕ) (x y : A) (v : A → R[X][X])
    (hx : v x = X) (hy : v y = C X)
    (hz : ∀ w, w ≠ x → w ≠ y → v w ^ (a w + 1) = 0)
    (P : MvPolynomial A ℚ) (hf : CapFails a P) :
    ∀ i ≤ a x, ∀ j ≤ a y, (((MvPolynomial.aeval v) P).coeff i).coeff j = 0 := by
  have hp := (capFails_iff_coeff_zero.2.1 a P).mpr hf
  clear hf
  unfold cappedIdeal at hp
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => intro i hi j hj; simp [h i hi j hj,k i hi j hj]
  | mem u hu =>
    obtain ⟨w,rfl⟩ := hu
    intro i hi j hj
    rw [map_pow,MvPolynomial.aeval_X]
    by_cases e : w = x
    · subst w; simp [hx,coeff_X_pow,show i ≠ a x + 1 by omega]
    by_cases d : w = y
    · subst w; rw [hy,← map_pow,coeff_C]; split <;> simp [coeff_X_pow,show j ≠ a y + 1 by omega]
    simp [hz w e d]
  | smul r p _ h =>
    intro i hi j hj
    rw [smul_eq_mul,map_mul,coeff_mul,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro n hn
    have := Finset.mem_antidiagonal.mp hm
    have := Finset.mem_antidiagonal.mp hn
    rw [h m.2 (by omega) n.2 (by omega),mul_zero]

end

section
variable {A B : Type*} [Fintype A] [Fintype B]
-- Split off all edges incident to the one missing vertex, up to anyOrient sign.
private lemma evalStar {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ↪g H) (x : B) (hx : x ∉ Set.range f)
    (full : ∀ y, y ≠ x → y ∈ Set.range f)
    (ω : EdgeOrientation G) (η : EdgeOrientation H)
    {R : Type*} [CommRing R] [Algebra ℚ R] (v : B → R) :
    let p := (MvPolynomial.aeval v) (graphPolynomial H η)
    let q := (∏ a : {a : A // H.Adj x (f a)}, (v x - v (f a.val))) *
        (MvPolynomial.aeval (v ∘ f)) (graphPolynomial G ω)
    p = q ∨ p = -q := by
  classical
  let S := {a : A // H.Adj x (f a)}
  let j : S → H.edgeSet := fun a => ⟨s(f a.val, x), a.property.symm⟩
  let e : G.edgeSet ⊕ S → H.edgeSet := Sum.elim f.mapEdgeSet j
  have en (a : G.edgeSet) : x ∉ (f.mapEdgeSet a).val := by
    rcases a with ⟨a,h⟩
    induction a using Sym2.ind with
    | _ y z =>
      change x ∉ s(f y,f z)
      rintro h'
      rcases Sym2.mem_iff.mp h' with h'|h'
      · exact hx ⟨y,h'.symm⟩
      · exact hx ⟨z,h'.symm⟩
  have ej (a : S) : x ∈ (j a).val := Sym2.mem_mk_right _ _
  have bij : Function.Bijective e := by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (f.mapEdgeSet.injective h)
      · exact (en a ((show f.mapEdgeSet a = j b from h).symm ▸ ej b)).elim
      · exact (en b ((show j a = f.mapEdgeSet b from h) ▸ ej a)).elim
      · have eq : s(f a.val,x) = s(f b.val,x) := congrArg Subtype.val h
        exact congrArg Sum.inr (Subtype.ext (f.injective (by rcases Sym2.eq_iff.mp eq with h|h; exact h.1; exact h.1.trans h.2)))
    · rintro ⟨p,h⟩
      induction p using Sym2.ind with
      | _ y z =>
        change H.Adj y z at h
        by_cases hy : y = x
        · subst y
          obtain ⟨a,rfl⟩ := full z h.ne'
          exact ⟨.inr ⟨a,h⟩,Subtype.ext Sym2.eq_swap⟩
        obtain ⟨a,rfl⟩ := full y hy
        by_cases hz : z = x
        · subst z
          exact ⟨.inr ⟨a,h.symm⟩,rfl⟩
        obtain ⟨b,rfl⟩ := full z hz
        exact ⟨.inl ⟨s(a,b),f.map_rel_iff.mp h⟩,rfl⟩
  let p (d : H.edgeSet) := v (η.chooseDart d).fst - v (η.chooseDart d).snd
  let q : G.edgeSet ⊕ S → R :=
    Sum.elim (fun a => v (f (ω.chooseDart a).fst) - v (f (ω.chooseDart a).snd)) (fun a => v x - v (f a.val))
  have cmp (d : H.edgeSet) (a b : B) (hd : d.val = s(a,b)) :
      p d = v a - v b ∨ p d = -(v a - v b) := by
    rcases Sym2.eq_iff.mp ((η.edge_eq d).trans hd) with ⟨h,l⟩|⟨h,l⟩ <;>
      simp [p,h,l,neg_sub]
  have signs := signProd (fun a => p (e a)) q (by
    rintro (d | d)
    · exact cmp (f.mapEdgeSet d) (f (ω.chooseDart d).fst) (f (ω.chooseDart d).snd)
        (congrArg (Sym2.map f) (ω.edge_eq d).symm)
    · exact cmp (j d) x (f d.val) Sym2.eq_swap)
  rw [Fintype.prod_equiv (Equiv.ofBijective e bij) (fun a => p (e a)) p (fun _ => rfl),
    Fintype.prod_sum_type,mul_comm] at signs
  simp only [graphPolynomial,map_prod,map_sub,MvPolynomial.aeval_X]
  exact signs
end

section
open Polynomial
variable {A : Type*} [Fintype A]

private lemma signMul {R : Type*} [CommRing R] {a b c d : R}
    (h : a = b * c ∨ a = -(b * c)) (k : c = d ∨ c = -d) :
    a = b * d ∨ a = -(b * d) := by
  rcases h with h|h <;> rcases k with k|k <;> simp [h,k]

-- Work over the capped exterior algebra. Cancel the common monic factors
-- before evaluating the positive degree difference at zero.
set_option maxHeartbeats 600000 in
private lemma contactAux (G : SimpleGraph A) (a : A → ℕ) (x y : A) (xy : G.Adj x y)
    (hf : GraphCapFails G a) (px : deg G x = a x + 1) (py : deg G y = a y + 1)
    (lt : a y < a x)
    (E : Finset A) (em : ∀ i, i ∈ E ↔ i ≠ x ∧ i ≠ y)
    (K : Finset ↥E) (ck : ∀ i ∈ K, G.Adj x i.val ∧ G.Adj y i.val)
    {R : Type*} [CommRing R] [Algebra ℚ R] (z : ↥E → R)
    (nil : ∀ i, z i ^ (a i.val + 1) = 0)
    (ω : EdgeOrientation (G.induce (E : Set A))) :
    (∏ w ∈ (Finset.univ.filter (fun w : ↥E => G.Adj x w.val)) \ K, z w) *
      MvPolynomial.aeval z (graphPolynomial (G.induce (E : Set A)) ω) = 0 := by
  classical
  let H := G.induce (E : Set A)
  let T := {v : A // v ≠ x}
  let J := G.induce {v | v ≠ x}
  let j : T := ⟨y,xy.ne'⟩
  let f : J ↪g G := { toFun := Subtype.val, inj' := Subtype.val_injective, map_rel_iff' := Iff.rfl }
  let g : H ↪g J :=
    { toFun := fun w => ⟨w.val,((em _).mp w.property).1⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun w : T => w.val) h)
      map_rel_iff' := Iff.rfl }
  let v (i : A) : R[X][X] :=
    if hi : i ∈ E then C (C (z ⟨i,hi⟩)) else if i = x then X else C X
  have vx : v x = X := by simp [v,em]
  have vy : v y = C X := by simp [v,em,xy.ne']
  have ve (w : ↥E) : v w.val = C (C (z w)) := by simp [v,w.property]
  have hz (w) (wx : w ≠ x) (wy : w ≠ y) : v w ^ (a w + 1) = 0 := by
    let u : ↥E := ⟨w,(em _).mpr ⟨wx,wy⟩⟩
    rw [show v w = _ from ve u,← map_pow,← map_pow,show z u ^ (a w + 1) = 0 from ?_,map_zero,map_zero]
    exact nil u
  let N (u : A) := Finset.univ.filter (fun w : ↥E => G.Adj u w.val)
  let L (S : Finset ↥E) : R[X] := ∏ i ∈ S, (X - C (z i))
  have mono (S) : (L S).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have card (u w) (e : u = x ∧ w = y ∨ u = y ∧ w = x) (uw : G.Adj u w)
      (d : deg G u = a u + 1) : (N u).card = a u := by
    let h : ↥E ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
    have eq : Finset.univ.filter (G.Adj u) = insert w ((N u).map h) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_map]
      constructor
      · intro hi
        by_cases iw : i = w
        · exact Or.inl iw
        have ie : i ∈ E := (em _).mpr (by have := hi.ne'; grind)
        exact Or.inr ⟨⟨i,ie⟩,by simp [N,hi],rfl⟩
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact uw
        exact (Finset.mem_filter.mp hi).2
    have wn : w ∉ (N u).map h := by
      intro hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
      have := (em _).mp i.property
      change u = x ∧ i.val = y ∨ u = y ∧ i.val = x at e
      tauto
    have := congrArg Finset.card eq
    rw [degreeEq,Finset.card_insert_of_notMem wn,Finset.card_map] at this
    omega
  have nx := card x y (Or.inl ⟨rfl,rfl⟩) xy px
  have ny := card y x (Or.inr ⟨rfl,rfl⟩) xy.symm py
  let P := graphPolynomial H ω
  let p := MvPolynomial.aeval z P
  have vanish : L (N x) * C p = X ^ (a x-a y) * (L (N y) * C p) := by
    by_cases nt : Nontrivial R
    case neg =>
      have := not_nontrivial_iff_subsingleton.mp nt
      exact Subsingleton.elim _ _
    have dn (S) : (L S).natDegree = S.card := by
      unfold L
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp
    have dx := (dn _).trans nx
    have dy := (dn _).trans ny
    apply diagProd _ _ _ _ lt dx.le dy.le (dx ▸ (mono _).coeff_natDegree) (dy ▸ (mono _).coeff_natDegree)
    have es := evalStar f x (by rintro ⟨u,h⟩; exact u.property h)
      (fun w hw => ⟨⟨w,hw⟩,rfl⟩) (anyOrient J) (anyOrient G) v
    have et := evalStar g j (by
      rintro ⟨u,h⟩; exact ((em _).mp u.property).2 (congrArg Subtype.val h)) (by
      intro w hw
      exact ⟨⟨w.val,(em _).mpr ⟨w.property,fun e => hw (Subtype.ext e)⟩⟩,rfl⟩) ω (anyOrient J) (v ∘ f)
    have first : (∏ w : {i : T // G.Adj x (f i)}, (v x - v (f w.val))) =
        (X - C X) * (L (N x)).map C := by
      unfold L
      rw [vx,Polynomial.map_prod]
      symm
      let U := {i : T // G.Adj x (f i)}
      let u : U := ⟨j,xy⟩
      rw [← Finset.mul_prod_erase _ (fun w : U => X - v (f w.val)) (Finset.mem_univ u)]
      congr 1
      · rw [show f u.val = y from rfl,vy]
      refine Finset.prod_bij (fun w hw => (⟨g w,(Finset.mem_filter.mp hw).2⟩ : U)) ?_ ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_erase.mpr ⟨fun e => ((em _).mp w.property).2
          (congrArg (fun i : U => i.val.val) e),Finset.mem_univ _⟩
      · exact fun _ _ _ _ e => Subtype.ext (congrArg (fun i : U => i.val.val) e)
      · intro w hw
        have wy : w.val.val ≠ y := fun e => (Finset.mem_erase.mp hw).1 (Subtype.ext (Subtype.ext e))
        exact ⟨⟨w.val.val,(em _).mpr ⟨w.val.property,wy⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property⟩,rfl⟩
      · intro w _
        simp [show f (g w) = w.val from rfl,ve]
    have second : (∏ w : {i : ↥E // J.Adj j (g i)}, ((v ∘ f) j - (v ∘ f) (g w.val))) =
        C (L (N y)) := by
      unfold L
      erw [map_prod,Finset.prod_subtype (N y) (p := fun i => J.Adj j (g i))
        (by intro i; simp [N]; rfl)]
      exact Finset.prod_congr rfl fun w _ => by
        change v y - v w.val.val = _
        rw [vy,ve,map_sub]
    have final : MvPolynomial.aeval ((v ∘ f) ∘ g) P = C (C p) := by
      simp only [P,graphPolynomial,map_prod,map_sub,MvPolynomial.aeval_X,Function.comp_apply,
        show ∀ w, f (g w) = w.val from fun _ => rfl,ve,p]
    have h := vanishEval a x y v vx vy hz _ (hf (anyOrient G))
    dsimp only at es et
    erw [first] at es
    erw [second,show MvPolynomial.aeval ((v ∘ f) ∘ g) (graphPolynomial H ω) = _ from final] at et
    intro i hi k hk
    specialize h i hi k hk
    have es' : MvPolynomial.aeval v (graphPolynomial G (anyOrient G)) =
        (X - C X) * ((L (N x)).map C * C (L (N y) * C p)) ∨
        MvPolynomial.aeval v (graphPolynomial G (anyOrient G)) =
        -((X - C X) * ((L (N x)).map C * C (L (N y) * C p))) := by
      rw [map_mul C (L (N y)) (C p)]
      rw [← mul_assoc (X - C X)]
      exact signMul es et
    rcases es' with e|e
    · rw [e] at h; exact h
    · rw [e,coeff_neg,coeff_neg,neg_eq_zero] at h; exact h
  let S := N x \ K
  have factor (U : Finset ↥E) (h : K ⊆ U) : L U = L K * L (U \ K) := by
    unfold L
    erw [mul_comm,Finset.prod_sdiff h]
  rw [factor (N x) (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ck _ hw).1⟩),
    factor (N y) (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ck _ hw).2⟩),
    mul_assoc,mul_assoc (L K),mul_left_comm _ (L K)] at vanish
  have h := (mono K).isRegular.1 vanish
  have r := congrArg (Polynomial.eval 0) h
  have hh : (∏ w ∈ S, -z w) * p = 0 := by
    simpa [L,S,eval_prod,zero_pow (show a x - a y ≠ 0 by omega)] using r
  have h0 : (∏ w ∈ S, z w) * p = 0 := by
    erw [Finset.prod_neg,mul_assoc] at hh
    exact (IsUnit.mul_right_eq_zero (isUnit_one.neg.pow _)).mp hh
  exact h0

-- Transfer the product identity to a failure with one extra charge at
-- each exterior neighbor of x outside K.
private lemma contact (G : SimpleGraph A) (a : A → ℕ) (x y : A) (xy : G.Adj x y)
    (hf : GraphCapFails G a) (px : deg G x = a x + 1) (py : deg G y = a y + 1)
    (lt : a y < a x) (pos : ∀ i, 1 ≤ a i)
    (E : Finset A) (em : ∀ i, i ∈ E ↔ i ≠ x ∧ i ≠ y)
    (K : Finset ↥E) (ck : ∀ i ∈ K, G.Adj x i.val ∧ G.Adj y i.val) :
    GraphCapFails (G.induce (E : Set A)) (fun w =>
      a w.val - if G.Adj x w.val ∧ w ∉ K then 1 else 0) := by
  classical
  let H := G.induce (E : Set A)
  let b (w : ↥E) := a w.val
  let I := cappedIdeal b
  let R := MvPolynomial ↥E ℚ ⧸ I
  let m := Ideal.Quotient.mkₐ ℚ I
  let z (i : ↥E) : R := m (MvPolynomial.X i)
  let N (u : A) := Finset.univ.filter (fun w : ↥E => G.Adj u w.val)
  intro ω t ht
  let P := graphPolynomial H ω
  let p := m P
  let S := N x \ K
  have h0 : (∏ w ∈ S, z w) * p = 0 := by
    have h := contactAux G a x y xy hf px py lt E em K ck z (by
      intro u
      unfold z
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨u,rfl⟩)) ω
    have he : MvPolynomial.aeval z = m := by ext; simp [z]
    rw [he] at h
    exact h
  let l := ∑ w ∈ S, Finsupp.single w (1 : ℕ)
  have mon : (∏ w ∈ S, (MvPolynomial.X w : MvPolynomial ↥E ℚ)) = MvPolynomial.monomial l 1 := by
    unfold l
    induction S using Finset.induction_on with
    | empty => simp
    | @insert w s hw ih =>
      rw [Finset.prod_insert hw,Finset.sum_insert hw,ih,MvPolynomial.X,MvPolynomial.monomial_mul_monomial,one_mul]
  have mem : MvPolynomial.monomial l 1 * P ∈ I := by
    rw [← mon]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul,map_prod]
    exact h0
  have he := (capFails_iff_coeff_zero.2.1 b _).mp mem (l+t) (by
    intro w
    have eq : l w = if w ∈ S then 1 else 0 := by
      simp [l,Finsupp.single_apply]
    rw [add_apply,eq]
    have := pos w.val
    have hw := ht w
    simp only [S,N,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,b]
    dsimp only at hw
    split <;> split at hw <;> first | contradiction | omega)
  rw [MvPolynomial.coeff_monomial_mul,one_mul] at he
  exact he
end

end Contact

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {a b c r : M.Vert} {S : Finset M.Vert} {q : M.Vert → ℕ} {d : M.Vert → ℤ}

-- A unit edge with unequal charges. Cancel the factor corresponding to the
-- common neighbor c before taking the constant term of the longer product.
private lemma Patch.contactFail (P : Patch M S q d)
    (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S)
    (ab : M.Y.Adj a b) (ac : M.Y.Adj a c) (bc : M.Y.Adj b c)
    (da : d a = 1) (db : d b = 1) (lt : q b < q a) :
    failsOn M ((S.erase a).erase b) (fun v => if v = c then q v else boost M q b v) := by
  let i : ↥S := ⟨a,ma⟩
  let j : ↥S := ⟨b,mb⟩
  let E := univ.filter fun u : ↥S => u ≠ j ∧ u ≠ i
  have em (v : ↥S) : v ∈ E ↔ v ≠ j ∧ v ≠ i := by simp [E]
  let k : ↥E := ⟨⟨c,mc⟩,(em _).mpr ⟨fun h => bc.ne.symm (congrArg Subtype.val h),
    fun h => ac.ne.symm (congrArg Subtype.val h)⟩⟩
  have hh (v : ↥S) (hv : d v.val = 1) : deg (subG M S) v = 10 - q v.val + 1 := by
    have := demDegree M q S v
    rw [P.eq _ v.property,hv] at this
    have := P.cap v.val v.property
    omega
  have h := Contact.contact (subG M S) (fun v => 10 - q v.val) j i ab.symm (P.fail ⟨c, mc⟩)
    (hh j db) (hh i da) (by have := P.cap _ ma; dsimp [i,j]; omega)
    (by intro v; have := P.cap _ v.property; omega) E em {k}
    (by intro v hv; rw [mem_singleton.mp hv]; exact ⟨bc,ac⟩)
  let T := (S.erase a).erase b
  let e := flatSub M S E T (by
    intro v
    constructor
    · intro hv
      obtain ⟨vb,hv⟩ := mem_erase.mp hv
      obtain ⟨va,m⟩ := mem_erase.mp hv
      exact ⟨⟨v,m⟩,(em _).mpr ⟨fun g => vb (congrArg Subtype.val g),
        fun g => va (congrArg Subtype.val g)⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨vb,va⟩ := (em u).mp hu
      exact mem_erase.mpr ⟨fun g => vb (Subtype.ext g),mem_erase.mpr
        ⟨fun g => va (Subtype.ext g),u.property⟩⟩)
  refine failIso e _ _ ?_ h
  intro v
  change _ = 10 - (if v.val.val = c then q v.val.val else boost M q b v.val.val)
  simp only [mem_singleton,Subtype.ext_iff,show (subG M S).Adj j v.val ↔ M.Y.Adj b v.val.val
    from Iff.rfl,show k.val.val = c from rfl,boost]
  split_ifs <;> first | omega | tauto

private lemma Patch.shortContact (P : Patch M S q d)
    (ma : a ∈ S) (mb : b ∈ S) (mc : c ∈ S)
    (ab : M.Y.Adj a b) (ac : M.Y.Adj a c) (bc : M.Y.Adj b c)
    (da : d a = 1) (db : d b = 1) (dc : d c = 2) (lt : q b < q a)
    (cap : ∀ v ∈ S, q v ≤ 8) (cost : over M q S ≤ 12 + q a + q b)
    (small : q a ≤ 3) : False := by
  have hf := P.contactFail ma mb mc ab ac bc da db lt
  let T := (S.erase a).erase b
  let p := fun v => if v = c then q v else boost M q b v
  let Q := boost M (boost M q a) b
  have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have m := mem_erase.mpr ⟨ab.ne.symm,mb⟩
  have eq (v) (hv : v ∈ T) : DoubleTri.dem M T Q v = d v := by
    unfold T Q
    rw [demErase m,demErase ma,P.eq _ (sub hv)]
  have up : over M Q T ≤ 23 := by
    unfold T Q
    rw [overErase m,overErase ma,show boost M q a b = q b + 1 by simp [boost,ab]]
    omega
  have lim (v) (hv : v ∈ T) : p v ≤ 9 := by
    have := cap v (sub hv)
    unfold p boost
    split_ifs <;> omega
  obtain ⟨U,Z,k⟩ := block ((card_le_card sub).trans_lt P.small) lim eq
    (fun v hv => P.bound v (sub hv)) (by intro v _; unfold p Q boost; split_ifs <;> omega) hf
  have uc : c ∈ U := k.root (mem_erase.mpr ⟨bc.ne.symm,mem_erase.mpr ⟨ac.ne.symm,mc⟩⟩) (by
    simp [Q,p,dc,boost,ac,bc]; omega)
  have bound := k.bound
  have us := k.sub.trans sub
  have top : U.card ≤ 2 := by
    by_contra! g
    have := (P.floor U us).2 g
    omega
  let K := outside M S a b c
  have big : 6 ≤ K.card := by
    have e := P.eq a ma
    rw [da] at e
    unfold DoubleTri.dem neigh at e
    unfold K outside
    rw [card_erase_of_mem (mem_erase.mpr ⟨bc.ne.symm,mem_filter.mpr ⟨mc,ac⟩⟩),
      card_erase_of_mem (mem_filter.mpr ⟨mb,ab⟩)]
    omega
  have h : K \ (U.erase c) ⊆ Z := by
    intro v hv
    obtain ⟨g,n⟩ := mem_sdiff.mp hv
    obtain ⟨vs,av,vb,vc⟩ := outMem.mp g
    exact (k.mem _).mpr ⟨mem_erase.mpr ⟨vb,mem_erase.mpr ⟨av.ne.symm,vs⟩⟩,
      fun i => n (mem_erase.mpr ⟨vc,i⟩)⟩
  have save := k.savings eq h (by
    intro v hv
    obtain ⟨_,av,_,vc⟩ := outMem.mp (mem_sdiff.mp hv).1
    simp [Q,p,boost,av,vc])
  have card := le_card_sdiff (s := U.erase c) (t := K)
  rw [card_erase_of_mem uc] at card
  by_cases two : U.card = 2
  · have := (P.floor U us).1 two
    omega
  have single : U = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr uc)
    (by rw [card_singleton]; omega)).symm
  have pu : pot M d U = 6 := by
    rw [single,pot,show inducedEdges M.Y {c} = 0 by
      simpa [neigh,emptyEdges] using edgeInsert M ∅ c (by simp)]
    simp [dc]
  omega

private lemma Site.notDouble (t : Site M S q d a b c) (dc : d c = 2) : False := by
  have H : over M q S ≤ 13 := t.caseH.resolve_right (by omega)
  have qa : q a = 2 := by
    have := t.result.1
    have := t.card
    omega
  have qb := t.P.light t.size H t.mb t.ma t.db t.da t.ab.symm
  have cap := t.charges.2.2.2
  by_cases lt : q b < q a
  · exact t.P.shortContact t.ma t.mb t.mc t.ab t.ac t.bc t.da t.db dc lt
      (fun v hv => (cap v hv).trans (by decide)) (by omega) (by omega)
  have miss : ∃ r ∈ outside M S a b c, ¬ M.Y.Adj b r := by
    by_contra! full
    let K := outside M S a b c
    have cl : M.Y.IsClique (↑(insert a (insert b K)) : Set M.Vert) := by
      rw [coe_insert,coe_insert]
      apply (t.clique.insert (fun v hv _ => full v hv)).insert
      intro v hv _
      rcases Set.mem_insert_iff.mp hv with rfl|g
      · exact t.ab
      exact (outMem.mp g).2.1
    have k := cliqueBound M _ cl
    have na : a ∉ K := fun h => (outMem.mp h).2.1.ne rfl
    have nb : b ∉ K := fun h => (outMem.mp h).2.2.1 rfl
    rw [card_insert_of_notMem (by simp [t.ab.ne,na]),card_insert_of_notMem nb,
      show K.card = 7 from t.result.1] at k
    contradiction
  obtain ⟨r,hr,n⟩ := miss
  obtain ⟨mr,ar,rb,rc⟩ := outMem.mp hr
  have P := t.P.erase mr (fun v hv => (cap v hv).trans (by decide))
  have ea : boost M q r a = 3 := by simp [boost,ar.symm,qa]
  have eb : boost M q r b = 2 := by simp [boost,mt Adj.symm n]; omega
  have qr := (t.side hr).1
  exact P.shortContact (mem_erase.mpr ⟨ar.ne,t.ma⟩) (mem_erase.mpr ⟨rb.symm,t.mb⟩)
    (mem_erase.mpr ⟨rc.symm,t.mc⟩) t.ab t.ac t.bc t.da t.db dc (by omega)
    (by intro v hv; have := cap _ (mem_of_mem_erase hv); unfold boost; split <;> omega)
    (by rw [overErase mr]; omega) ea.le

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  (R : ProperChargedRestriction M)

private lemma chargeEdge (hn : 9 ≤ R.fVerts.card) (H : R.H ≤ 13)
    (a b : R.FVert) (ha : R.IsCUnit a) (hb : R.IsCUnit b) (ab : R.F.Adj a b) :
    R.charge a ≤ 2 ∧ R.charge b ≤ 2 := by
  obtain ⟨q,d,P,h,e⟩ := initial R hn (by omega)
  have da := (e a).2.trans ha
  have db := (e b).2.trans hb
  rw [← (e a).1,← (e b).1]
  exact ⟨P.light hn (h.le.trans H) a.property b.property da db ab,
    P.light hn (h.le.trans H) b.property a.property db da ab.symm⟩

private lemma exteriorSeven (hn : 9 ≤ R.fVerts.card) (H : R.H ≤ 14)
    (a b c : R.FVert) (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hc : R.cDemand c ≤ 2)
    (ab : R.F.Adj a b) (ac : R.F.Adj a c) (bc : R.F.Adj b c)
    (qa : 1 ≤ R.charge a)
    (casesH : R.H ≤ 13 ∨ (R.IsCUnit c ∧ 2 ≤ R.charge a ∧
      Nat.card { v : R.FVert // v ∉ ({a,b,c} : Finset R.FVert) ∧ R.IsCUnit v ∧
        ∀ u ∈ ({a,b,c} : Finset R.FVert), R.F.Adj v u } ≤ 2)) :
    R.cDemand c = 1 ∧
    ∃ S : Finset R.FVert, S.card = 7 ∧ R.F.IsClique (S : Set R.FVert) ∧
      (∀ s ∈ S, s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ R.F.Adj a s) ∧
      6 ≤ (S.filter (fun s => 3 ≤ R.cDemand s)).card ∧
      13 + ((S.filter fun v => 2 < R.charge v).card : ℤ) ≤ R.H := by
  classical
  obtain ⟨q,d,P,h,e⟩ := initial R hn H
  have da := (e a).2.trans ha
  have db := (e b).2.trans hb
  have dc := (e c).2.le.trans hc
  let A : Finset M.Vert := {a.val,b.val,c.val}
  have ij : M.Y.Adj a.val b.val := ab
  have ik : M.Y.Adj a.val c.val := ac
  have jk : M.Y.Adj b.val c.val := bc
  have card : A.card = 3 := by simp [A,ij.ne,ik.ne,jk.ne]
  have sub : A ⊆ R.fVerts := insert_subset a.property
    (insert_subset b.property (singleton_subset_iff.mpr c.property))
  have few : ∃ E : Finset M.Vert, E.card ≤ 2 ∧ ∀ v ∈ R.fVerts, v ∉ A → d v = 1 →
      (∀ w ∈ A, M.Y.Adj v w) → v ∈ E := by
    rcases casesH with g|⟨_,_,l⟩
    · obtain ⟨B,_,ma,_,size,miss⟩ := P.component hn (h.le.trans g) a.property b.property da db ij
      refine ⟨B.erase a.val,by rw [card_erase_of_mem ma]; omega,?_⟩
      intro v hv nv dv va
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem (show a.val ∈ A by simp [A]) nv |>.symm,
        by_contra fun i => miss v hv dv i a.val ma (va _ (by simp [A]))⟩
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at l
    let B := univ.filter fun v : R.FVert => v ∉ ({a,b,c} : Finset R.FVert) ∧ R.IsCUnit v ∧
      ∀ u ∈ ({a,b,c} : Finset R.FVert), R.F.Adj v u
    refine ⟨B.image Subtype.val,card_image_le.trans l,?_⟩
    intro v hv nv dv va
    let w : R.FVert := ⟨v,hv⟩
    refine mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,?_,(e w).2.symm.trans dv,?_⟩,rfl⟩
    · simpa only [A,w,mem_insert,mem_singleton,Subtype.ext_iff] using nv
    intro u hu
    exact va u.val (by simpa only [A,mem_insert,mem_singleton,Subtype.ext_iff] using hu)
  obtain ⟨T,Q,B,ts,at',sz,top,le,off⟩ := P.choose hn sub card few (h.le.trans H)
  have ma := at' (show a.val ∈ A by simp [A])
  have mb := at' (show b.val ∈ A by simp [A])
  have mc := at' (show c.val ∈ A by simp [A])
  have hi := top.trans h.le
  have la := (e a).1.symm.le.trans (le _ ma)
  have t : Site M T Q d a.val b.val c.val :=
    ⟨B,sz,hi.trans H,ma,mb,mc,da,db,dc,ij,ik,jk,qa.trans la,
      casesH.imp (fun g => hi.trans g) (fun g => ⟨(e c).2.trans g.1,g.2.1.trans la⟩),
      fun v hv va vb vc => off v hv (by simp [A,va,vb,vc])⟩
  have pos := B.pos _ mc
  have nd : d c.val ≠ 2 := t.notDouble
  refine ⟨(e c).2.symm.trans (by omega),?_⟩
  let K := outside M T a.val b.val c.val
  let S := univ.filter fun v : R.FVert => v.val ∈ K
  have mem (v : R.FVert) : v ∈ S ↔ v.val ∈ K := by simp [S]
  have lift (v) (hv : v ∈ K) : v ∈ R.fVerts := ts (outMem.mp hv).1
  obtain ⟨k7,k6⟩ := t.result
  refine ⟨S,?_,fun u hu v hv ne =>
    t.clique ((mem _).mp hu) ((mem _).mp hv) (fun h => ne (Subtype.ext h)),?_,?_,?_⟩
  · rw [← k7]
    exact card_bij (fun v _ => v.val) (fun _ h => (mem _).mp h)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v,lift v hv⟩,(mem _).mpr hv,rfl⟩)
  · intro v hv
    obtain ⟨_,av,vb,vc⟩ := outMem.mp ((mem v).mp hv)
    exact ⟨fun g => av.ne.symm (congrArg Subtype.val g),fun g => vb (congrArg Subtype.val g),
      fun g => vc (congrArg Subtype.val g),av⟩
  · refine k6.trans (le_of_eq (card_bij (fun v hv =>
      (⟨v,lift v (mem_filter.mp hv).1⟩ : R.FVert)) ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_))
    · intro v hv
      obtain ⟨m,l⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem _).mpr m,l.trans (e _).2.le⟩
    intro v hv
    obtain ⟨m,l⟩ := mem_filter.mp hv
    exact ⟨v.val,mem_filter.mpr ⟨(mem _).mp m,l.trans (e _).2.symm.le⟩,rfl⟩
  · have hsub : (S.filter fun v => 2 < R.charge v).image Subtype.val ⊆
        K.filter fun v => 2 < Q v := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨m,high⟩ := mem_filter.mp hw
      have wk := (mem w).mp m
      exact mem_filter.mpr ⟨wk,high.trans_le ((e w).1.symm.le.trans (le _ (outMem.mp wk).1))⟩
    have l := card_le_card hsub
    rw [card_image_of_injective _ Subtype.val_injective] at l
    have cost := t.sideCost.trans hi
    unfold K at l
    omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  (R : ProperChargedRestriction M)

private lemma triangleSeven (hn : 9 ≤ R.fVerts.card) (H : R.H ≤ 14)
    (C : Finset R.FVert) (card : C.card = 3) (units : ∀ u ∈ C, R.IsCUnit u)
    (tri : R.F.IsClique (C : Set R.FVert)) (high : ∀ u ∈ C, 2 ≤ R.charge u)
    (few : Nat.card { v : R.FVert // v ∉ C ∧ R.IsCUnit v ∧ ∀ u ∈ C, R.F.Adj v u } ≤ 2)
    (a : R.FVert) (ha : a ∈ C) :
    ∃ S : Finset R.FVert, S.card = 7 ∧ R.F.IsClique (S : Set R.FVert) ∧
      (∀ s ∈ S, s ∉ C ∧ R.F.Adj a s) ∧ 6 ≤ (S.filter fun s => 3 ≤ R.cDemand s).card ∧
      13 + ((S.filter fun v => 2 < R.charge v).card : ℤ) ≤ R.H := by
  classical
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp (show 1 < (C.erase a).card by
    rw [card_erase_of_mem ha,card]; decide)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  have eq : C = {a,b,c} := (eq_of_subset_of_card_le
    (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    (by simp [ba.symm,ca.symm,bc,card])).symm
  have qa := high a ha
  have dc := units c hc
  obtain ⟨_,S,sz,cl,mem,count⟩ := exteriorSeven R hn H a b c (units a ha) (units b hb)
    ((show R.cDemand c = 1 from dc).le.trans (by decide))
    (tri ha hb ba.symm) (tri ha hc ca.symm) (tri hb hc bc) (by omega)
    (Or.inr ⟨dc,qa,by rw [← eq]; exact few⟩)
  refine ⟨S,sz,cl,fun v hv => ?_,count⟩
  obtain ⟨va,vb,vc,e⟩ := mem v hv
  exact ⟨by simp [eq,va,vb,vc],e⟩


private lemma unitRoot (a : R.FVert) (ha : M.IsUnitVert a.val) (S : Finset R.FVert)
    (sz : S.card = 7) (cl : R.F.IsClique (S : Set R.FVert))
    (side : ∀ v ∈ S, R.F.Adj a v) :
    4 ≤ (S.filter fun v => M.IsCenterVert v.val).card := by
  classical
  let L := S.filter fun v => ¬ M.IsCenterVert v.val
  suffices L.card ≤ 3 by
    have k := card_filter_add_card_filter_not (s := S) (fun v => M.IsCenterVert v.val)
    unfold L at this
    omega
  have double (v) (hv : v ∈ L) (nv : ¬ M.IsUnitVert v.val) : M.IsDoubleVert v.val := by
    have := (mem_filter.mp hv).2
    have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v.val).1
    unfold LoadedMinFailure.IsCenterVert LoadedMinFailure.IsUnitVert at *
    unfold LoadedMinFailure.IsDoubleVert
    omega
  by_cases g : ∃ v ∈ L, M.IsUnitVert v.val
  · obtain ⟨v,hv,uv⟩ := g
    have av := side v (mem_filter.mp hv).1
    have unit (w) (hw : w ∈ L) : M.IsUnitVert w.val := by
      by_contra nw
      have ne : v ≠ w := by rintro rfl; contradiction
      exact ((short_clique_boundary M).2 a.val v.val ha uv av).1 w.val (double w hw nw)
        ⟨side w (mem_filter.mp hw).1,cl (mem_filter.mp hv).1 (mem_filter.mp hw).1 ne⟩
    have k := (unit_sites_matching M).1 a.val ha
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff] at k
    suffices L.card ≤ 1 by omega
    apply card_le_one.mpr
    intro w hw u hu
    have hh := k ⟨w.val,unit _ hw,side w (mem_filter.mp hw).1⟩
      ⟨u.val,unit _ hu,side u (mem_filter.mp hu).1⟩
    exact Subtype.ext (Subtype.mk.inj hh)
  have k := unit_double_neighbors_clique_le_three M a.val ha (L.image Subtype.val) (by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ⟨double _ hv (fun h => g ⟨v,hv,h⟩),side v (mem_filter.mp hv).1⟩) (by
    intro w hw u hu ne
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hu
    exact cl (mem_filter.mp hv).1 (mem_filter.mp hl).1 (fun e => ne (congrArg Subtype.val e)))
  rwa [card_image_of_injective _ Subtype.val_injective] at k

private lemma threeExcesses (S : Finset R.FVert)
    (six : 6 ≤ (S.filter fun v => 3 ≤ R.cDemand v).card)
    (few : ¬ 4 ≤ (S.filter fun v => M.IsCenterVert v.val).card) :
    3 ≤ (S.filter fun v => 3 ≤ R.cDemand v ∧ ¬ M.IsCenterVert v.val).card := by
  let L := S.filter fun v => 3 ≤ R.cDemand v ∧ ¬ M.IsCenterVert v.val
  change 3 ≤ L.card
  have g := card_le_card (show (S.filter fun v => 3 ≤ R.cDemand v) ⊆
      (S.filter fun v => M.IsCenterVert v.val) ∪ L by
    intro v hv
    obtain ⟨m,h⟩ := mem_filter.mp hv
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun f =>
      mem_filter.mpr ⟨m,h,fun c => f (mem_filter.mpr ⟨m,c⟩)⟩))
  have := g.trans (card_union_le _ _)
  omega

private lemma excessPair (S : Finset R.FVert) (cl : R.F.IsClique (S : Set R.FVert))
    (six : 6 ≤ (S.filter fun v => 3 ≤ R.cDemand v).card)
    (few : ¬ 4 ≤ (S.filter fun v => M.IsCenterVert v.val).card) :
    ∃ u ∈ S, ∃ v ∈ S, R.F.Adj u v ∧ M.IsDoubleVert u.val ∧ M.IsDoubleVert v.val ∧
      3 ≤ R.cDemand u ∧ 3 ≤ R.cDemand v := by
  classical
  let L := S.filter fun v => 3 ≤ R.cDemand v ∧ ¬ M.IsCenterVert v.val
  have l3 : 3 ≤ L.card := threeExcesses R S six few
  let W := L.filter fun v => M.IsDoubleVert v.val
  have two : 1 < W.card := by
    have u (v) (hv : v ∈ L) (hn : ¬ M.IsDoubleVert v.val) : M.IsUnitVert v.val := by
      have := (mem_filter.mp hv).2.2
      have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v.val).1
      unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.IsCenterVert at *
      unfold LoadedMinFailure.IsUnitVert
      omega
    by_contra! h
    have k := card_filter_add_card_filter_not (s := L) (fun v => M.IsDoubleVert v.val)
    unfold W at h
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp
      (show 1 < (L.filter fun v => ¬ M.IsDoubleVert v.val).card by omega)
    obtain ⟨li,ni⟩ := mem_filter.mp hi
    obtain ⟨lj,nj⟩ := mem_filter.mp hj
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((L.erase i).erase j).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,lj⟩),card_erase_of_mem li]; omega)
    obtain ⟨wj,hw⟩ := mem_erase.mp hw
    obtain ⟨wi,lw⟩ := mem_erase.mp hw
    have e (x) (hx : x ∈ L) (y) (hy : y ∈ L) (xy : x ≠ y) : M.Y.Adj x.val y.val :=
      cl (mem_filter.mp hx).1 (mem_filter.mp hy).1 xy
    by_cases dw : M.IsDoubleVert w.val
    · exact ((short_clique_boundary M).2 i.val j.val (u _ li ni) (u _ lj nj) (e i li j lj ij)).1
        w.val dw ⟨e i li w lw wi.symm,e j lj w lw wj.symm⟩
    have f := (unit_sites_matching M).1 i.val (u _ li ni)
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff] at f
    have hh := f ⟨_,u _ lw dw,e i li w lw wi.symm⟩
      ⟨_,u _ lj nj,e i li j lj ij⟩
    exact wj (Subtype.ext (Subtype.mk.inj hh))
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp two
  obtain ⟨li,di⟩ := mem_filter.mp hi
  obtain ⟨lj,dj⟩ := mem_filter.mp hj
  obtain ⟨mi,ci,_⟩ := mem_filter.mp li
  obtain ⟨mj,cj,_⟩ := mem_filter.mp lj
  exact ⟨i,mi,j,mj,cl mi mj ij,di,dj,ci,cj⟩

-- A strict excess on three members requires a deficit somewhere else.
-- Indeed the two potentials on R differ by at most two in this direction.
private lemma demandDeficit (hn : 9 ≤ R.fVerts.card) (H : R.H ≤ 14)
    (S : Finset R.FVert) (six : 6 ≤ (S.filter fun v => 3 ≤ R.cDemand v).card)
    (few : ¬ 4 ≤ (S.filter fun v => M.IsCenterVert v.val).card) :
    ∃ w : R.FVert, R.cDemand w < M.demand w.val := by
  classical
  by_contra! le
  have f := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
    R.fVerts (card_pos.mp (by omega)) R.proper
  change (excessCapK R.fVerts.card : ℤ) < pot M M.demand R.fVerts at f
  unfold excessCapK at f
  have g := total R
  have size : (univ : Finset R.FVert).card = R.fVerts.card := by
    rw [card_univ,Fintype.card_coe]
  have edge : inducedEdges R.F univ = inducedEdges M.Y R.fVerts := edges_univ R.F
  unfold ProperChargedRestriction.piPot at g
  rw [size,edge] at g
  unfold pot at f
  rw [← sum_attach R.fVerts M.demand] at f
  change _ < 4 * (R.fVerts.card : ℤ) + (∑ v : R.FVert, M.demand v.val) -
    (inducedEdges M.Y R.fVerts : ℤ) at f
  let L := S.filter fun v => 3 ≤ R.cDemand v ∧ ¬ M.IsCenterVert v.val
  have l3 : 3 ≤ L.card := threeExcesses R S six few
  have k : ∑ v : R.FVert, (M.demand v.val + if v ∈ L then 1 else 0) ≤
      ∑ v : R.FVert, R.cDemand v := by
    apply sum_le_sum
    intro v _
    split
    · next h =>
      obtain ⟨_,u,w⟩ := mem_filter.mp h
      unfold LoadedMinFailure.IsCenterVert at w
      omega
    · simpa using le v
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at k
  simp only [sum_const,nsmul_eq_mul,mul_one] at k
  omega

-- At most one vertex of the exterior clique can have charge above two.
-- If transfer fails, one of the two adjacent original doubles therefore
-- has charge exactly two and loses at most one neighbor on restriction.
private lemma lightDouble (hn : 9 ≤ R.fVerts.card) (H : R.H ≤ 14)
    (C : Finset R.FVert) (card : C.card = 3) (units : ∀ u ∈ C, R.IsCUnit u)
    (tri : R.F.IsClique (C : Set R.FVert)) (a : R.FVert) (ma : a ∈ C)
    (qa : 2 ≤ R.charge a) (S : Finset R.FVert)
    (mem : ∀ v ∈ S, v ∉ C ∧ R.F.Adj a v)
    (cost : 13 + ((S.filter fun v => 2 < R.charge v).card : ℤ) ≤ R.H)
    (u v : R.FVert) (hu : u ∈ S) (hv : v ∈ S) (uv : R.F.Adj u v)
    (du : M.IsDoubleVert u.val) (dv : M.IsDoubleVert v.val)
    (cu : 3 ≤ R.cDemand u) (cv : 3 ≤ R.cDemand v) :
    R.charge a = 2 ∧ ∃ w ∈ S, M.IsDoubleVert w.val ∧ R.charge w = 2 ∧
      ((R.cDemand w = 4 ∧ M.load w.val = 0 ∧ deg R.F w = deg M.Y w.val) ∨
       (R.cDemand w = 3 ∧ M.load w.val = 1 ∧ deg R.F w = deg M.Y w.val) ∨
       (R.cDemand w = 3 ∧ M.load w.val = 0 ∧ deg R.F w + 1 = deg M.Y w.val)) := by
  classical
  have light : R.charge u ≤ 2 ∨ R.charge v ≤ 2 := by
    by_contra! g
    have k : (S.filter fun v => 2 < R.charge v).card ≤ 1 := by omega
    exact uv.ne (card_le_one.mp k u (mem_filter.mpr ⟨hu,g.1⟩) v (mem_filter.mpr ⟨hv,g.2⟩))
  obtain ⟨w,hw,dw,cw,qw⟩ : ∃ w ∈ S, M.IsDoubleVert w.val ∧ 3 ≤ R.cDemand w ∧
      R.charge w ≤ 2 := light.elim (fun l => ⟨u,hu,du,cu,l⟩) (fun l => ⟨v,hv,dv,cv,l⟩)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (C.erase a).card by
    rw [card_erase_of_mem ma,card]; decide)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨q,d,P,h,e⟩ := initial R hn H
  have lower := P.compare hn (h.le.trans H) a.property b.property
    ((e a).2.trans (units a ma)) ((e b).2.trans (units b hb)) (tri ma hb ba.symm)
    w.property (mem w hw).2 (fun eq => (mem w hw).1 ((Subtype.ext eq : b = w) ▸ hb))
  rw [(e a).1,(e w).1] at lower
  have degLe : deg R.F w ≤ deg M.Y w.val := by
    rw [ProperChargedRestriction.F,degSub,degAll]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  refine ⟨by omega,w,hw,dw,by omega,?_⟩
  unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at dw
  unfold ProperChargedRestriction.cDemand at cw ⊢
  omega

-- Lowering the charge of a side vertex of charge two makes the
-- charge comparison at the root impossible. Hence a payment must appear.
private lemma sideShort (hn : 9 ≤ R.fVerts.card) (H : R.H ≤ 14)
    (a b r : R.FVert) (ha : R.IsCUnit a) (hb : R.IsCUnit b)
    (ab : R.F.Adj a b) (ar : R.F.Adj a r) (br : b ≠ r)
    (qa : R.charge a = 2) (qr : R.charge r = 2) (dr : 3 ≤ R.cDemand r) :
    ∃ U : Finset R.FVert, ∃ h : r ∈ U, HasShortRow R.F U ⟨r,h⟩ 1 R.cDemand := by
  classical
  let δ := fun v : R.FVert => if v = r then 1 else (0 : ℤ)
  let d := fun v => R.cDemand v - δ v
  have pay : ∃ U, PaysDemands R.F U d := by
    by_contra! np
    let Q := fun v : R.FVert => R.charge v - (if v = r then 1 else 0)
    have eq (v : R.FVert) : (deg R.F v : ℤ) + Q v - 10 = d v := by
      unfold d δ Q ProperChargedRestriction.cDemand
      by_cases e : v = r <;> simp only [e,↓reduceIte] <;> omega
    let T : ProperChargedRestriction M := {
      fVerts := R.fVerts
      proper := R.proper
      charge := Q
      charge_le_ten := fun v => (Nat.sub_le ..).trans (R.charge_le_ten v)
      charge_le_deg_loss := fun v =>
        (Nat.add_le_add_right (Nat.sub_le ..) _).trans (R.charge_le_deg_loss v)
      pos_demands := by
        intro v
        erw [eq]
        by_cases e : v = r
        · simp [d,δ,e]; omega
        simpa [d,δ,e,ProperChargedRestriction.cDemand,ProperChargedRestriction.F] using R.pos_demands v
      nonpaying := by
        erw [show (fun v : R.FVert => (deg R.F v : ℤ) + Q v - 10) = d from funext eq]
        exact np }
    have th : T.H ≤ 14 := by
      have k : (∑ v : R.FVert, (Q v : ℤ)) ≤ ∑ v : R.FVert, (R.charge v : ℤ) :=
        sum_le_sum fun v _ => Int.ofNat_le.mpr (Nat.sub_le ..)
      change (numEdges R.F : ℤ) + (∑ v : R.FVert, (Q v : ℤ)) - 6 * R.fVerts.card ≤ 14
      unfold ProperChargedRestriction.H at H
      omega
    obtain ⟨p,f,P,h,e⟩ := initial T hn th
    have fa : f a.val = 1 := (e a).2.trans ((eq a).trans (by
      simpa [d,δ,ar.ne] using (show R.cDemand a = 1 from ha)))
    have fb : f b.val = 1 := (e b).2.trans ((eq b).trans (by
      simpa [d,δ,br] using (show R.cDemand b = 1 from hb)))
    have lt := P.compare hn (h.le.trans th) a.property b.property fa fb ab r.property ar
      (fun g => br (Subtype.ext g))
    rw [(e a).1,(e r).1] at lt
    change Q a ≤ Q r at lt
    simp [Q,qa,qr,ar.ne] at lt
  obtain ⟨U,nU,pay⟩ := pay
  have np0 : ¬ PaysDemands R.F U R.cDemand := R.nonpaying _
  have hr : r ∈ U := by
    by_contra no
    refine np0 ⟨nU,fun ω => ?_⟩
    obtain ⟨t,h,ht⟩ := pay ω
    exact ⟨t,h,fun j => by
      simpa [d,δ,ne_of_mem_of_not_mem j.property no,ProperChargedRestriction.cDemand] using ht j⟩
  refine ⟨U,hr,fun ω => ?_⟩
  obtain ⟨t,h,ht⟩ := pay ω
  let i : ↥U := ⟨r,hr⟩
  have off (j : ↥U) (n : j ≠ i) : R.cDemand j.val ≤ (t j : ℤ) := by
    have e : j.val ≠ r := fun e => n (Subtype.ext e)
    simpa [d,δ,e] using ht j
  refine ⟨t,h,?_,off⟩
  have low : R.cDemand r - 1 ≤ (t i : ℤ) := by simpa [d,δ,i] using ht i
  change (t i : ℤ) = R.cDemand r - 1
  by_contra n
  refine np0 ⟨nU,fun o => ?_⟩
  obtain ⟨ε,he,g⟩ := capFails_iff_coeff_zero.1 _ ω o
  refine ⟨t,by rw [g]; rcases he with rfl|rfl <;> simp [h],fun j => ?_⟩
  by_cases e : j = i
  · subst j
    exact show R.cDemand r ≤ (t i : ℤ) from by omega
  exact off j e

open MvPolynomial in
-- A one-short row at an overcharged vertex already meets its original
-- demand. Some other member of the same row must miss its original demand.
private lemma shortDeficit (U : Finset R.FVert) (r : R.FVert) (mr : r ∈ U)
    (h : HasShortRow R.F U ⟨r,mr⟩ 1 R.cDemand)
    (hr : M.demand r.val < R.cDemand r) :
    ∃ w ∈ U, R.cDemand w < M.demand w.val := by
  classical
  by_contra! le
  let f : R.FVert ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
  let T := U.map f
  let e := flatSub M R.fVerts U T (fun _ => mem_map)
  apply ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.1 T
  refine ⟨⟨_,mem_map.mpr ⟨_,mr,rfl⟩⟩,fun ω => ?_⟩
  obtain ⟨o,ho⟩ := polyIso e.symm ω
  obtain ⟨t,ht,eq,off⟩ := h o
  refine ⟨t.mapDomain e,?_,?_⟩
  · erw [ho] at ht
    have he : rename e (rename e.symm (graphPolynomial _ ω)) = graphPolynomial _ ω := by
      rw [rename_rename,show (⇑e ∘ ⇑e.symm) = id by funext x; exact e.apply_symm_apply x,rename_id]
      rfl
    erw [← he,coeff_rename_mapDomain _ e.injective]
    exact ht
  · intro j
    obtain ⟨v,rfl⟩ := e.surjective j
    rw [Finsupp.mapDomain_apply_of_injective e.injective]
    change M.demand v.val.val ≤ (t v : ℤ)
    by_cases g : v = (⟨r,mr⟩ : ↥U)
    · subst v
      rw [eq]
      exact Int.le_sub_one_of_lt hr
    exact (le _ v.property).trans (off _ g)

-- Only original doubles of charge two and degree at least eleven in F
-- need a transfer test. At such a vertex an excess must be accompanied
-- by a deficit in a one-short row.
private lemma triangleTransfer (hn : 9 ≤ R.fVerts.card) (H : R.H ≤ 14)
    (C : Finset R.FVert) (card : C.card = 3) (unit : ∀ u ∈ C, R.IsCUnit u)
    (tri : R.F.IsClique (C : Set R.FVert)) (high : ∀ u ∈ C, 2 ≤ R.charge u)
    (a : R.FVert) (ma : a ∈ C)
    (S : Finset R.FVert) (sz : S.card = 7) (cl : R.F.IsClique (S : Set R.FVert))
    (mem : ∀ v ∈ S, v ∉ C ∧ R.F.Adj a v)
    (six : 6 ≤ (S.filter fun v => 3 ≤ R.cDemand v).card)
    (cost : 13 + ((S.filter fun v => 2 < R.charge v).card : ℤ) ≤ R.H)
    (few : ¬ 4 ≤ (S.filter fun s => M.IsCenterVert s.val).card) :
    ¬ M.IsUnitVert a.val ∧ R.charge a = 2 ∧
    ∃ l ∈ S, M.IsDoubleVert l.val ∧ R.charge l = 2 ∧
      11 ≤ deg R.F l ∧ deg M.Y l.val ≤ 12 ∧ M.load l.val ≤ 1 ∧
      M.load l.val + deg M.Y l.val < deg D l.val.val ∧
      ∃ U : Finset R.FVert, ∃ ml : l ∈ U, HasShortRow R.F U ⟨l,ml⟩ 1 R.cDemand ∧
        ∃ z ∈ U, z ≠ l ∧ R.cDemand z < M.demand z.val := by
  classical
  have side (v) (hv : v ∈ S) := (mem v hv).2
  obtain ⟨u,hu,v,hv,uv,du,dv,cu,cv⟩ := excessPair R S cl six few
  obtain ⟨qa,l,hl,dl,ql,casesL⟩ :=
    lightDouble R hn H C card unit tri a ma (high a ma) S mem cost u v hu hv uv du dv cu cv
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (C.erase a).card by
    rw [card_erase_of_mem ma,card]; decide)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨U,ml,short⟩ := sideShort R hn H a b l (unit _ ma) (unit _ hb)
    (tri ma hb ba.symm) (side _ hl) (ne_of_mem_of_not_mem hb (mem l hl).1) qa ql (by omega)
  have ex : M.demand l.val < R.cDemand l := by rw [show M.demand l.val = 2 from dl]; omega
  obtain ⟨z,mz,deficit⟩ := shortDeficit R U l ml short ex
  refine ⟨fun ha => few (unitRoot R a ha S sz cl side),qa,l,hl,dl,ql,?_,?_,?_,?_,
    U,ml,short,z,mz,fun e => ex.not_ge (e ▸ deficit.le),deficit⟩
  all_goals
    have hr : R.charge l + deg R.F l ≤ deg D l.val.val := R.charge_le_deg_loss l
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at dl
    unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand at ex
    omega

private lemma centerCount (S : Finset R.FVert)
    (hd : ∀ v : R.FVert, R.cDemand v ≤ M.demand v.val)
    (h : 4 ≤ (S.filter fun v => 3 ≤ R.cDemand v).card) :
    4 ≤ (S.filter fun v => M.IsCenterVert v.val).card := by
  refine h.trans (card_le_card fun v hv => ?_)
  obtain ⟨m,g⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨m,g.trans (hd v)⟩

end

/-- Transfer residual centers to the original graph under the inherited charge ceiling. -/
private theorem chargedWithInheritedBound {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M) (hCard : 9 ≤ R.fVerts.card)
    (bound : ∀ v : R.FVert, R.charge v + deg R.F v ≤ M.load v.val + deg M.Y v.val) :
    (R.H ≤ 13 → ∀ a b' : R.FVert, R.IsCUnit a → R.IsCUnit b' → R.F.Adj a b' →
      R.charge a ≤ 2 ∧ R.charge b' ≤ 2) ∧
    (R.H ≤ 13 → ∀ a b' w : R.FVert,
      R.IsCUnit a → R.IsCUnit b' → R.IsCDouble w →
      R.F.Adj a b' → R.F.Adj a w → R.F.Adj b' w → 1 ≤ R.charge a →
      ∃ S : Finset R.FVert,
        S.card = 7 ∧ R.F.IsClique (S : Set R.FVert) ∧
        (∀ s ∈ S, s ≠ a ∧ s ≠ b' ∧ s ≠ w ∧ R.F.Adj a s) ∧
        4 ≤ (S.filter (fun s => M.IsCenterVert s.1)).card) ∧
    (R.H ≤ 14 → ∀ C : Finset R.FVert,
      C.card = 3 → (∀ u ∈ C, R.IsCUnit u) → R.F.IsClique (C : Set R.FVert) →
      (∀ u ∈ C, 2 ≤ R.charge u) →
      (Nat.card { v : R.FVert // v ∉ C ∧ R.IsCUnit v ∧ ∀ u ∈ C, R.F.Adj v u } ≤ 2) →
      ∀ u ∈ C, ∃ S : Finset R.FVert,
        S.card = 7 ∧ R.F.IsClique (S : Set R.FVert) ∧
        (∀ s ∈ S, s ∉ C ∧ R.F.Adj u s) ∧
        4 ≤ (S.filter (fun s => M.IsCenterVert s.1)).card) := by
  refine ⟨chargeEdge R hCard,?_⟩
  suffices hd : ∀ v : R.FVert, R.cDemand v ≤ M.demand v.val by
    constructor
    · intro H a b w ha hb hw ab aw bw qa
      obtain ⟨_,S,sz,cl,mem,k⟩ := exteriorSeven R hCard (by omega) a b w ha hb
        (show R.cDemand w = 2 from hw).le ab aw bw qa (.inl H)
      exact ⟨S,sz,cl,mem,centerCount R S hd (le_trans (by decide) k.1)⟩
    · intro H C sz unit cl high few a ha
      obtain ⟨S,sz,cl,mem,k⟩ := triangleSeven R hCard H C sz unit cl high few a ha
      exact ⟨S,sz,cl,mem,centerCount R S hd (le_trans (by decide) k.1)⟩
  intro v
  have := bound v
  unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
  omega

end DoubleTri

/-- **Lemma: Positively Charged Residual
    Unit Edges and Triangles Produce Four Pairwise-Adjacent Active Centers.** -/
theorem charged_unit_edge_four_active_neighbors {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M) (hCard : 9 ≤ R.fVerts.card) :
    (R.H ≤ 13 → ∀ a b' : R.FVert, R.IsCUnit a → R.IsCUnit b' → R.F.Adj a b' →
      R.charge a ≤ 2 ∧ R.charge b' ≤ 2) ∧
    (R.H ≤ 13 → ∀ a b' w : R.FVert,
      R.IsCUnit a → R.IsCUnit b' → R.IsCDouble w →
      R.F.Adj a b' → R.F.Adj a w → R.F.Adj b' w → 1 ≤ R.charge a →
      ∃ S : Finset R.FVert,
        S.card = 7 ∧ R.F.IsClique (S : Set R.FVert) ∧
        (∀ s ∈ S, s ≠ a ∧ s ≠ b' ∧ s ≠ w ∧ R.F.Adj a s) ∧
        4 ≤ (S.filter (fun s => M.IsCenterVert s.1)).card) ∧
    ((∀ v : R.FVert, R.cDemand v ≤ M.demand v.1) →
      R.H ≤ 14 → ∀ C : Finset R.FVert,
        C.card = 3 → (∀ u ∈ C, R.IsCUnit u) → R.F.IsClique (C : Set R.FVert) →
        (∀ u ∈ C, 2 ≤ R.charge u) →
        (Nat.card { v : R.FVert // v ∉ C ∧ R.IsCUnit v ∧ ∀ u ∈ C, R.F.Adj v u } ≤ 2) →
        ∀ u ∈ C, ∃ S : Finset R.FVert,
          S.card = 7 ∧ R.F.IsClique (S : Set R.FVert) ∧
          (∀ s ∈ S, s ∉ C ∧ R.F.Adj u s) ∧
          4 ≤ (S.filter (fun s => M.IsCenterVert s.1)).card) := by
  classical
  refine ⟨DoubleTri.chargeEdge R hCard, ?_, ?_⟩
  · intro H a b w ha hb hw ab aw bw qa
    have one := (DoubleTri.exteriorSeven R hCard (by omega) a b w ha hb
      (show R.cDemand w = 2 from hw).le ab aw bw qa (.inl H)).1
    unfold ProperChargedRestriction.IsCDouble at hw
    omega
  · intro hDem
    exact (DoubleTri.chargedWithInheritedBound M R hCard (fun v => by
      have := hDem v
      unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand at this
      omega)).2.2

end EarthMoon
