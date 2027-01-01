import EarthMoon.Allocation.IsolatedPrices
import EarthMoon.Allocation.PoorPairs

/-!
# Prices in the presence of a lower-load neighbor

Apply the charge computation from LowerNeighbor to the same restriction
that supplies the excess-twelve edge bounds.
-/

namespace EarthMoon.OwnerAccounts.Lower
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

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

end

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x y z w a b c : M.Vert} {i : Fin 2}

structure Drop (M : LoadedMinFailure D) (x y : M.Vert)
    (R : ProperChargedRestriction M) : Prop where
  xy : M.Y.Adj x y
  lt : M.load y < M.load x
  H : R.H = 12
  mem : ∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y
  charge : ∀ u : R.FVert, R.charge u = M.load u.1 + (if M.Y.Adj y u.1 then 1 else 0)
  edge : ∀ u v : R.FVert, R.IsCUnit u → R.IsCUnit v → R.F.Adj u v →
    R.charge u ≤ 1 ∧ R.charge v ≤ 1

lemma drop_at (s : Short P x) (e : M.Y.Adj x y) (l : M.load y < M.load x) :
    ∃ R, Drop M x y R := by
  obtain ⟨_,_,_,R,h,m,q,b,_⟩ := lower_neighbor_release M x y s.iso e l
  exact ⟨R,e,l,h,m,q,b⟩


variable {R : ProperChargedRestriction M}

lemma Drop.no_tri (h : Drop M x y R) (s : Short P x) (U : Finset R.FVert)
    (n : U.card = 3) (u : ∀ a ∈ U, R.IsCUnit a) (cl : R.F.IsClique (U : Set R.FVert)) : False := by
  obtain ⟨_,_,_,_,T,t,_,_,_,d,c,_⟩ := lower_neighbor_triangle_nine_centers M x y
    s.iso h.xy h.lt R h.mem h.charge U n u cl
  let f : R.FVert ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
  refine s.no_nine (U.map f) T (by rw [card_map,n]) t ?_ ?_ ?_
  · intro z hz
    have := (c z hz).1
    exact mem_filter.mpr ⟨mem_univ _,show 3 ≤ M.demand z by omega⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    refine ⟨(d a ha).1,fun b hb => ?_⟩
    have e : b ∉ U.map f := by
      intro e
      obtain ⟨j,hj,rfl⟩ := mem_map.mp e
      exact Owners.nonunit (d j hj).1 hb
    have no : b ∉ T := by
      intro k
      have l := (c b k).1
      change M.demand b = 1 at hb
      omega
    exact ((d a ha).2.2 b e).trans (or_iff_left no)
  · intro v hv z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    refine ((d a ha).2.2 z ?_).mpr (.inr hz)
    intro e
    obtain ⟨j,hj,rfl⟩ := mem_map.mp e
    have k : 4 ≤ M.demand j.val := (c _ hz).1
    have l : M.demand j.val = 2 := (d j hj).1
    omega

lemma Drop.matching (h : Drop M x y R) (s : Short P x) (a b c : R.FVert)
    (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hc : R.IsCUnit c)
    (ab : R.F.Adj a b) (ac : R.F.Adj a c) : b = c := by
  by_contra ne
  have bc := (excess_twelve_unit_cliques_and_double_indep M R h.H).1 b a c hb ha hc ne ab.symm ac
  apply h.no_tri s {a,b,c} (by simp [ab.ne,ac.ne,ne])
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  · intro i hi j hj nij
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact (nij rfl).elim | assumption | exact ab.symm | exact ac.symm | exact bc.symm


abbrev Near (M : LoadedMinFailure D) (x a : M.Vert) := M.IsDoubleVert a ∧ M.Y.Adj x a

structure Split (P : PreliminaryClassification C) (x : M.Vert) : Prop extends Short P x where
  both : ∀ i, ∃ z ∈ M.centers, (C.layerGraph i).Adj x z
  zero : ∃ y ∈ neighbors M x, M.load y < M.load x

lemma Drop.unit (h : Drop M x y R) {u : R.FVert} (hu : Near M x u.val) : R.IsCUnit u := by
  have t := demandDrop M R h.mem h.charge h.xy u
  rw [ite_eq_left hu.2,show M.demand u.val = 2 from hu.1] at t
  change R.cDemand u = 1
  omega

lemma away (ha : Near M x a) (hy : y ∈ neighbors M x) : a ≠ y := by
  rintro rfl
  have : 3 ≤ M.demand a := (center_neighbor hy).1
  have : M.demand a = 2 := ha.1
  omega

lemma Split.matched (s : Split P x) (ha : Near M x a) (hb : Near M x b)
    (hc : Near M x c) (ab : M.Y.Adj a b) (ac : M.Y.Adj a c) : b = c := by
  obtain ⟨y,hy,p⟩ := s.zero
  obtain ⟨R,h⟩ := drop_at s.toShort (center_neighbor hy).2 p
  let f (w) (hw : Near M x w) : R.FVert := ⟨w,(h.mem w).mpr ⟨hw.2.ne',away hw hy⟩⟩
  exact congrArg Subtype.val (h.matching s.toShort (f _ ha) (f _ hb) (f _ hc)
    (h.unit ha) (h.unit hb) (h.unit hc) ab ac)

lemma Split.pair (s : Split P x) (ha : Near M x a) (hb : Near M x b)
    (ab : M.Y.Adj a b) : M.load a ≤ 1 ∧ M.IsPrivateTo a x := by
  obtain ⟨y,hy,p⟩ := s.zero
  obtain ⟨R,h⟩ := drop_at s.toShort (center_neighbor hy).2 p
  let A : R.FVert := ⟨a,(h.mem a).mpr ⟨ha.2.ne',away ha hy⟩⟩
  let B : R.FVert := ⟨b,(h.mem b).mpr ⟨hb.2.ne',away hb hy⟩⟩
  have ua : R.IsCUnit A := h.unit ha
  have ub : R.IsCUnit B := h.unit hb
  have k : M.load a ≤ 1 := (Nat.le_add_right _ _).trans
    ((h.charge A) ▸ (h.edge A B ua ub ab).1)
  refine ⟨k,fun v hv => ⟨fun e => ?_,by rintro rfl; exact ha.2.symm⟩⟩
  by_contra ne
  have nv : v ≠ y := fun he => s.iso.2 y (he ▸ hv) (center_neighbor hy).2
  let U : R.FVert := ⟨v,(h.mem v).mpr ⟨ne,nv⟩⟩
  have uv : R.IsCUnit U := by
    have g := demandDrop M R h.mem h.charge h.xy U
    rw [ite_eq_right (s.iso.2 v hv),show M.demand U.val = 1 from hv] at g
    exact (by simpa only [add_zero] using g.symm : R.cDemand U = 1)
  have eq : b = v := congrArg Subtype.val (h.matching s.toShort A B U ua ub uv ab e)
  exact Owners.nonunit hb.1 (eq.symm ▸ hv)


lemma Split.no_dbl_flank (s : Split P x) (hz : z ∈ cheap P x) (h : w ∈ flanks C x z)
    (dw : M.IsDoubleVert w) : False := by
  obtain ⟨n,q⟩ := mem_filter.mp hz
  obtain ⟨lo,l,_⟩ := s.toShort.poor n q
  obtain ⟨y,hy,p⟩ := s.zero
  obtain ⟨_,e⟩ := flank_info h
  obtain ⟨i,hi⟩ := (flank_mem C x z w).mp h
  have r := s.three
  have t := s.five
  have b := ((lower_neighbor_split_one_reservation C).1 x y s.iso s.closed
    (by simp only [mem_insert,mem_singleton]; unfold neighbors at r t; omega)
    (center_neighbor hy).2 p).2 s.both z (mem_filter.mp n).1 w (mem_filter.mpr ⟨mem_univ _,dw⟩)
    e.1.symm e.2.1.symm (by fin_cases i; exact .inl hi; exact .inr hi)
  change M.demand z = 3 at lo
  omega

lemma Split.flank_center (s : Split P x) (hz : z ∈ cheap P x) (h : w ∈ flanks C x z) :
    w ∈ neighbors M x := by
  have xw := (flank_info h).2.2.1.symm
  have a : M.demand w ≠ 1 := fun d => s.iso.2 w d xw
  have b : M.demand w ≠ 2 := s.no_dbl_flank hz h
  have c := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 w).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,show 3 ≤ M.demand w by omega⟩,xw⟩


lemma link_layer {j : Fin 2} (h : (C.origLink j x).Adj a b) : (C.layerGraph j).Adj x a := by
  by_contra ne
  have k := link_degree_bound C x a j
  rw [ite_eq_right ne,deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at k
  have t := card_pos.mpr (show ((C.origLink j x).neighborFinset a).Nonempty from
    ⟨b,(mem_neighborFinset _ _ _).mpr h⟩)
  omega

lemma same_layer (e : (C.layerGraph i).Adj x a) (f : b ∈ flanks C x a) :
    (C.layerGraph i).Adj x b := by
  obtain ⟨j,h⟩ := (flank_mem C x a b).mp f
  have d := SimpleGraph.disjoint_left.mp C.layers_disjoint x a
  have u := link_layer h
  have v := link_layer h.symm
  fin_cases i <;> fin_cases j <;> first | exact v | exact (d e u).elim | exact (d u e).elim

lemma symm_flank (f : b ∈ flanks C x a) : a ∈ flanks C x b := by
  obtain ⟨i,h⟩ := (flank_mem C x a b).mp f
  exact (flank_mem C x b a).mpr ⟨i,h.symm⟩

lemma kind (s : Short P x) (e : M.Y.Adj x w) : w ∈ neighbors M x ∨ Near M x w := by
  have a : M.demand w ≠ 1 := fun t => s.iso.2 _ t e
  have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 w).1
  by_cases h : 3 ≤ M.demand w
  · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,e⟩)
  · exact .inr ⟨show M.demand w = 2 by omega,e⟩

lemma two_flanks (s : Short P x) (e : M.Y.Adj x w) :
    ∃ a b, a ≠ b ∧ flanks C x w = {a,b} :=
  card_eq_two.mp ((flank_card C x w).trans (full_spoke s.closed e))

lemma Split.gap_bound (s : Split P x) (h : Near M x a) :
    ∃ z ∈ neighbors M x, z ∈ flanks C x a ∧ z ∉ cheap P x := by
  obtain ⟨u,v,ne,t⟩ := two_flanks s.toShort h.2
  have au : u ∈ flanks C x a := by simp [t]
  have av : v ∈ flanks C x a := by simp [t]
  have k : ∃ z ∈ neighbors M x, z ∈ flanks C x a := by
    rcases kind s.toShort (flank_info au).2.2.1.symm with n|n
    · exact ⟨_,n,au⟩
    rcases kind s.toShort (flank_info av).2.2.1.symm with m|m
    · exact ⟨_,m,av⟩
    exact (ne (s.matched h n m (flank_info au).1 (flank_info av).1)).elim
  obtain ⟨z,n,f⟩ := k
  exact ⟨z,n,f,fun e => s.no_dbl_flank e (symm_flank f) h.1⟩

noncomputable abbrev doubles (M : LoadedMinFailure D) (x : M.Vert) := M.doubles.filter (M.Y.Adj x)


lemma near_iff : w ∈ doubles M x ↔ Near M x w := by
  simp [doubles,LoadedMinFailure.doubles,Near]

lemma Split.choose_layer (s : Split P x) :
    ∃ i z, z ∈ neighbors M x ∧ (C.layerGraph i).Adj x z ∧
      (∀ v ∈ neighbors M x, (C.layerGraph i).Adj x v → v ∉ cheap P x → v = z) ∧
      ∃ a, Near M x a ∧ (C.layerGraph i).Adj x a := by
  have n := s.toShort.cheap_card
  have r := s.three
  have t := s.five
  have p := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 x).2.2
  have d : (doubles M x).card + (neighbors M x).card + M.load x = 11 := PoorPairs.double_count s.iso
  by_cases h : (neighbors M x).card = 5
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (doubles M x).card by omega)
    obtain ⟨z,hz,f,u⟩ := s.gap_bound (near_iff.mp ha)
    obtain ⟨i,e⟩ := TriangleSides.layer_of C (near_iff.mp ha).2
    refine ⟨i,z,hz,same_layer e f,?_,a,near_iff.mp ha,e⟩
    intro v hv _ m
    have j := card_sdiff_add_card_eq_card (show cheap P x ⊆ neighbors M x from filter_subset _ _)
    exact card_le_one.mp (by omega : (neighbors M x \ cheap P x).card ≤ 1)
      _ (mem_sdiff.mpr ⟨hv,m⟩) _ (mem_sdiff.mpr ⟨hz,u⟩)
  have aux (i j : Fin 2) (ne : i ≠ j) (h : (neighbors M x).card ≤
      ((neighbors M x).filter ((C.layerGraph i).Adj x)).card + 1) :
      ∃ z, z ∈ neighbors M x ∧ (C.layerGraph j).Adj x z ∧
      (∀ v ∈ neighbors M x, (C.layerGraph j).Adj x v → v ∉ cheap P x → v = z) ∧
      ∃ a, Near M x a ∧ (C.layerGraph j).Adj x a := by
    obtain ⟨z,hz,e⟩ := s.both j
    have m : z ∈ neighbors M x := mem_filter.mpr ⟨hz,C.subY _ e⟩
    let N := (neighbors M x).filter ((C.layerGraph i).Adj x)
    have k := card_sdiff_add_card_eq_card (show N ⊆ neighbors M x from filter_subset _ _)
    have mem (v) (hv : v ∈ neighbors M x) (ev : (C.layerGraph j).Adj x v) :
        v ∈ neighbors M x \ N := by
      refine mem_sdiff.mpr ⟨hv,fun g => ?_⟩
      have ei := (mem_filter.mp g).2
      have b := SimpleGraph.disjoint_left.mp C.layers_disjoint x v
      fin_cases i <;> fin_cases j <;> first | exact ne rfl | exact b ei ev | exact b ev ei
    change _ ≤ N.card + 1 at h
    have uniq (v) (hv : v ∈ neighbors M x) (ev : (C.layerGraph j).Adj x v) :=
      card_le_one.mp (by omega : (neighbors M x \ N).card ≤ 1) _ (mem v hv ev) _ (mem z m e)
    refine ⟨z,m,e,fun v hv ev _ => uniq v hv ev,?_⟩
    obtain ⟨a,b,_,f⟩ := two_flanks s.toShort (C.subY _ e)
    have az : a ∈ flanks C x z := by simp [f]
    have j' := same_layer e az
    exact ⟨a,(kind s.toShort (C.subY _ j')).resolve_left
      (fun h => (flank_info az).1.ne (uniq a h j').symm),j'⟩

  by_cases f : (neighbors M x).card = 4
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (cheap P x).card by omega)
    have nz := (mem_filter.mp hz).1
    obtain ⟨i,e⟩ := TriangleSides.layer_of C (center_neighbor nz).2
    have sub : insert z (flanks C x z) ⊆ (neighbors M x).filter ((C.layerGraph i).Adj x) := by
      refine insert_subset (mem_filter.mpr ⟨nz,e⟩) ?_
      exact fun w hw => mem_filter.mpr ⟨s.flank_center hz hw,same_layer e hw⟩
    have count := card_le_card sub
    rw [card_insert_of_notMem (fun g => (flank_info g).1.ne rfl),flank_card,
      (s.toShort.full nz).1] at count
    exact ⟨1-i,aux i (1-i) (by fin_cases i <;> decide) (by omega)⟩
  have sub : neighbors M x ⊆ ((neighbors M x).filter ((C.layerGraph 0).Adj x)) ∪
      ((neighbors M x).filter ((C.layerGraph 1).Adj x)) := by
    intro z hz
    have e := (center_neighbor hz).2
    rw [← C.layers_sup,sup_adj] at e
    simp [hz,e]
  have k := (card_le_card sub).trans (card_union_le _ _)
  by_cases a : 2 ≤ ((neighbors M x).filter ((C.layerGraph 0).Adj x)).card
  · exact ⟨1,aux 0 1 (by decide) (by omega)⟩
  · exact ⟨0,aux 1 0 (by decide) (by omega)⟩


lemma Split.triple (s : Split P x) :
    ∃ i z a b, z ∈ neighbors M x ∧ Near M x a ∧ Near M x b ∧ M.Y.Adj a b ∧
      M.Y.Adj z a ∧ M.Y.Adj z b ∧
      ∀ v, (C.layerGraph i).Adj x v ↔ v ∈ ({z,a,b} : Finset M.Vert) := by
  obtain ⟨i,z,n,e,only,a,ha,xa⟩ := s.choose_layer
  have flank {u v} (hu : Near M x u) (xu : (C.layerGraph i).Adj x u)
      (f : v ∈ flanks C x u) (ne : v ≠ z) : Near M x v := by
    refine (kind s.toShort (flank_info f).2.2.1.symm).resolve_left ?_
    intro hv
    exact ne (only v hv (same_layer xu f) (fun h => s.no_dbl_flank h (symm_flank f) hu.1))
  have see {u} (hu : Near M x u) (xu : (C.layerGraph i).Adj x u) : z ∈ flanks C x u := by
    obtain ⟨v,m,f,q⟩ := s.gap_bound hu
    exact only v m (same_layer xu f) q ▸ f
  have az := see ha xa
  obtain ⟨b,ba,bz⟩ : ∃ b ∈ flanks C x a, b ≠ z := by
    obtain ⟨u,v,h,g⟩ := two_flanks s.toShort ha.2
    by_cases k : v = z
    · exact ⟨u,by simp [g],k ▸ h⟩
    · exact ⟨v,by simp [g],k⟩
  have hb := flank ha xa ba bz
  have xb := same_layer xa ba
  have bf := see hb xb
  have ab := (flank_info ba).1
  have za := (flank_info az).1.symm
  have zb := (flank_info bf).1.symm
  let T : Finset M.Vert := {z,a,b}
  have eq {u r t} (h : M.Y.Adj x u) (ne : r ≠ t)
      (hr : r ∈ flanks C x u) (ht : t ∈ flanks C x u) :
      flanks C x u = {r,t} :=
    (eq_of_subset_of_card_le (insert_subset hr (singleton_subset_iff.mpr ht))
      (by rw [flank_card,full_spoke s.closed h,card_pair ne])).symm
  have stay (u) (hu : u ∈ T) : flanks C x u ⊆ T := by
    simp only [T,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · rw [eq (C.subY _ e) ab.ne (symm_flank az) (symm_flank bf)]
      simp [T]
    · rw [eq ha.2 zb.ne az ba]
      simp [T,insert_subset_iff]
    · rw [eq hb.2 za.ne bf (symm_flank ba)]
      simp [T,insert_subset_iff]

  refine ⟨i,z,a,b,n,ha,hb,ab,za,zb,fun v => ⟨fun xv => ?_,?_⟩⟩
  · let L := C.tri i
    let d : L.graph.Dart := ⟨(x,z),C.layer_le_tri _ e⟩
    let u : L.graph.Dart := ⟨(x,v),C.layer_le_tri _ xv⟩
    have walk (j : ℕ) : let g := (L.map.rot ^ j) d
        g ∈ C.spokes i x ∧ g.snd ∈ T := by
      induction j with
      | zero => exact ⟨mem_filter.mpr ⟨mem_univ _,rfl,e⟩,mem_insert_self ..⟩
      | succ j ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        let g := (L.map.rot ^ j) d
        have r := (C.rotStep s.closed i g ih.1).1
        refine ⟨r,stay g.snd ih.2 ((flank_mem C _ _ _).mpr ⟨i,?_⟩)⟩
        have p := TriangleSides.face_link C i (L.map.rot g)
          (mem_filter.mp (show L.map.rot g ∈ C.corners i x from (C.fullOrder s.closed i).1.symm ▸ r)).2.2
        have k : (C.facePerm i (L.map.rot g)).snd = g.snd := by
          have src (w : L.graph.Dart) : (C.facePerm i w).fst = w.snd := L.map.rot_fst w.symm
          change (C.facePerm i (C.facePerm i g.symm)).snd = g.snd
          rw [← src,show C.facePerm i (C.facePerm i (C.facePerm i g.symm)) = g.symm
             from L.facePerm_cubed g.symm]
          rfl
        rw [(mem_filter.mp r).2.1,k] at p
        exact p.symm
    obtain ⟨j,hj⟩ := (L.map.rot_single_cycle d u rfl).exists_nat_pow_eq
    have h := (walk j).2
    rw [hj] at h
    exact h
  · intro h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption


structure Lone (P : PreliminaryClassification C) (x : M.Vert) (i : Fin 2)
    (z a b : M.Vert) : Prop extends Split P x where
  nz : z ∈ neighbors M x
  ha : Near M x a
  hb : Near M x b
  ab : M.Y.Adj a b
  za : M.Y.Adj z a
  zb : M.Y.Adj z b
  cycle : ∀ v, (C.layerGraph i).Adj x v ↔ v ∈ ({z,a,b} : Finset M.Vert)

namespace Lone

variable (h : Lone P x i z a b)
include h

noncomputable abbrev outer (M : LoadedMinFailure D) (x a b : M.Vert) :=
  doubles M x \ {a,b}

lemma count : (outer M x a b).card + (neighbors M x).card + M.load x = 9 := by
  have k := PoorPairs.double_count h.iso
  have sub : ({a,b} : Finset _) ⊆ doubles M x :=
    insert_subset (near_iff.mpr h.ha) (singleton_subset_iff.mpr (near_iff.mpr h.hb))
  have r := card_sdiff_add_card_eq_card sub
  rw [card_pair h.ab.ne] at r
  change (doubles M x).card + (neighbors M x).card + _ = _ at k
  unfold outer
  omega

lemma opp (e : M.Y.Adj x w) (wz : w ≠ z) (wa : w ≠ a) (wb : w ≠ b) :
    (C.layerGraph (1-i)).Adj x w := by
  have n : ¬ (C.layerGraph i).Adj x w := by simp [h.cycle,wz,wa,wb]
  rw [← C.layers_sup,sup_adj] at e
  fin_cases i
  · exact e.resolve_left n
  · exact e.resolve_right n

lemma other (e : (C.layerGraph (1-i)).Adj x w) : w ∉ ({z,a,b} : Finset M.Vert) := by
  intro g
  have t := (h.cycle _).mpr g
  have r := SimpleGraph.disjoint_left.mp C.layers_disjoint x w
  fin_cases i
  · exact r t e
  · exact r e t

lemma layer (k : w ∈ outer M x a b) : (C.layerGraph (1-i)).Adj x w := by
  obtain ⟨d,n⟩ := mem_sdiff.mp k
  have u := near_iff.mp d
  exact h.opp u.2 (away u h.nz) (fun e => n (by simp [e])) (fun e => n (by simp [e]))

lemma not_cheap : z ∉ cheap P x := by
  intro q
  obtain ⟨w,v,ne,g⟩ := two_flanks h.toShort (center_neighbor h.nz).2
  have f : w ∈ flanks C x z := by simp [g]
  have hz := (h.cycle z).mpr (by simp)
  have k := (h.cycle _).mp (same_layer hz f)
  have m := h.flank_center q f
  simp only [mem_insert,mem_singleton] at k
  rcases k with rfl|rfl|rfl
  · exact (flank_info f).1.ne rfl
  · exact away h.ha m rfl
  · exact away h.hb m rfl


noncomputable abbrev good (P : PreliminaryClassification C) (x z : M.Vert) :=
  (neighbors M x).erase z \ cheap P x

lemma good_card : (good P x z).card + (cheap P x).card + 1 = (neighbors M x).card := by
  have sub : cheap P x ⊆ (neighbors M x).erase z := by
    intro v hv
    exact mem_erase.mpr ⟨fun e => h.not_cheap (e ▸ hv),(mem_filter.mp hv).1⟩
  rw [good,card_sdiff_add_card_eq_card sub,card_erase_add_one h.nz]

lemma upper {u} (hu : u ∈ good P x z) :
    (flanks C x u ∩ outer M x a b).card ≤ if (neighbors M x).card = 4 then 1 else 2 := by
  have bound := (flank_card C x u).le.trans (spoke_bound C x u)
  split
  · next eq =>
    obtain ⟨n,m⟩ := mem_sdiff.mp hu
    obtain ⟨uz,nu⟩ := mem_erase.mp n
    have j := h.toShort.cheap_card
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (cheap P x).card by omega)
    have nw := (mem_filter.mp hw).1
    have wz : w ≠ z := fun e => h.not_cheap (e ▸ hw)
    have ow := h.opp (center_neighbor nw).2 wz (away h.ha nw).symm (away h.hb nw).symm
    have f : flanks C x w = ((neighbors M x).erase z).erase w := by
      apply eq_of_subset_of_card_le
      · intro v hv
        exact mem_erase.mpr ⟨(flank_info hv).1.ne',mem_erase.mpr
          ⟨fun e => h.other (same_layer ow hv) (by simp [e]),h.flank_center hw hv⟩⟩
      · rw [flank_card,(h.toShort.full nw).1,card_erase_of_mem (mem_erase.mpr ⟨wz,nw⟩),
          card_erase_of_mem h.nz,eq]
    have k : w ∈ flanks C x u := symm_flank (by
      rw [f]
      exact mem_erase.mpr ⟨fun e => m (e.symm ▸ hw),mem_erase.mpr ⟨uz,nu⟩⟩)
    have g : flanks C x u ∩ outer M x a b ⊆ (flanks C x u).erase w := by
      intro v hv
      obtain ⟨f,t⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨fun e => away (near_iff.mp (mem_sdiff.mp t).1) nw e,f⟩
    exact (card_le_card g).trans (by rw [card_erase_of_mem k]; omega)
  · exact (card_le_card inter_subset_left).trans bound


lemma double_count (k : ℕ)
    (lo : ∀ w ∈ outer M x a b, k ≤ (flanks C x w ∩ good P x z).card) :
    k * (outer M x a b).card ≤
      (good P x z).card * (if (neighbors M x).card = 4 then 1 else 2) := by
  have l := sum_le_sum lo
  have u := sum_le_sum (fun v hv => h.upper hv)
  have eq : (∑ w ∈ outer M x a b, (flanks C x w ∩ good P x z).card) =
      ∑ v ∈ good P x z, (flanks C x v ∩ outer M x a b).card := by
    simp only [inter_comm (flanks C x _) _,← filter_mem_eq_inter,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    simp only [show v ∈ flanks C x w ↔ w ∈ flanks C x v from ⟨symm_flank,symm_flank⟩]
  rw [sum_const,smul_eq_mul,mul_comm,eq] at l
  rw [sum_const,smul_eq_mul] at u
  exact l.trans u

lemma load : 2 ≤ M.load x ∧ ((neighbors M x).card = 4 → 3 ≤ M.load x) := by
  have d := h.double_count 1 (by
    intro w hw
    obtain ⟨t,n,f,q⟩ := h.gap_bound (near_iff.mp (mem_sdiff.mp hw).1)
    have ne : t ≠ z := fun e => h.other (same_layer (h.layer hw) f) (by simp [e])
    exact card_pos.mpr ⟨t,mem_inter.mpr ⟨f,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,n⟩,q⟩⟩⟩)
  have c := h.count
  have g := h.good_card
  have s := h.toShort.cheap_card
  have := h.three
  have := h.five
  split_ifs at d <;> omega

lemma outer_pair (l : M.load x ≤ 3) :
    ∃ w ∈ outer M x a b, ∃ t, Near M x t ∧ M.Y.Adj w t := by
  by_contra! hn
  have d := h.double_count 2 (by
    intro w hw
    have u := near_iff.mp (mem_sdiff.mp hw).1
    have sub : flanks C x w ⊆ good P x z := by
      intro v hv
      obtain ⟨wv,_,vw,_⟩ := flank_info hv
      have n := (kind h.toShort vw.symm).resolve_right (fun y => hn w hw v y wv)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e =>
        h.other (same_layer (h.layer hw) hv) (by simp [e]),n⟩,
        fun t => h.no_dbl_flank t (symm_flank hv) u.1⟩
    rw [inter_eq_left.mpr sub,flank_card,full_spoke h.closed u.2])
  have c := h.count
  have g := h.good_card
  have s := h.toShort.cheap_card
  have := h.three
  have := h.five
  split_ifs at d <;> omega


end Lone

private lemma totalPot (R : ProperChargedRestriction M) : R.piPot univ = R.H := by
  classical
  let e : R.F.induce (↑(univ : Finset R.FVert) : Set R.FVert) ≃g R.F :=
    { Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun v => ⟨⟨v,mem_univ _⟩,rfl⟩⟩ with
      map_rel_iff' := Iff.rfl }
  have h : inducedEdges R.F univ = numEdges R.F := Nat.card_congr e.mapEdgeSet
  have hd : ∑ i, deg R.F i = 2 * numEdges R.F := by
    simpa only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
      card_edgeSet] using R.F.sum_degrees_eq_twice_card_edges
  have hc : Fintype.card R.FVert = R.fVerts.card := Fintype.card_coe _
  simp only [ProperChargedRestriction.piPot, ProperChargedRestriction.H,
    ProperChargedRestriction.cDemand, sum_sub_distrib, sum_add_distrib, sum_const,
    nsmul_eq_mul, card_univ, h, ← Nat.cast_sum, hd, hc]
  omega

private theorem clique_edges (G : SimpleGraph V) (C : Finset V) (hc : G.IsClique (C : Set V)) :
    inducedEdges G C = C.card.choose 2 := by
  have he : G.induce (C : Set V) = ⊤ := by
    ext x y
    exact ⟨fun h => h.ne, fun h => hc x.2 y.2 (fun e => h (Subtype.ext e))⟩
  unfold inducedEdges
  rw [he, Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  have eq : Fintype.card (↑C : Set V) = C.card := Fintype.card_coe C
  rw [eq]

lemma heavy_forbidden (_s : Short P x) (S : Finset M.Vert) (n : S.card + M.load x = 9)
    (m : 4 ≤ M.load x)
    (E : ∀ u ∈ S, M.load x ≤ M.load u) (cl : M.Y.IsClique (S : Set M.Vert)) : False := by
  obtain ⟨v,_,upper,load,_,_,pot,eq⟩ := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have l := (load x).2.2
  have c := card_sdiff_of_subset (subset_univ S)
  rw [card_univ,Fintype.card_coe] at c
  have g := pot (univ \ S) (card_pos.mp (by omega)) (by omega)
  simp only [excessCapK] at g
  have d := eq S
  rw [clique_edges _ _ cl] at d
  have b := sum_le_sum (s := S) (f := fun _ => (M.load x : ℤ))
    (g := fun y => (M.load y : ℤ)) (fun y h => Int.ofNat_le.mpr (E y h))
  rw [sum_const,nsmul_eq_mul] at b
  have k : S.card = 4 ∨ S.card = 5 := by omega
  have p : 12 ≤ M.potential (univ \ S) := by omega
  have le : (M.load x : ℤ) + S.card = 9 := by omega
  rcases k with k|k <;> rw [k] at b d le <;> norm_num only [Nat.choose] at b d le <;>
    linarith only [p,upper,b,d,le]

lemma heavy_clique (s : Short P x) (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (pa : 4 ≤ M.load a) (pb : 4 ≤ M.load b) (ne : a ≠ b) : M.Y.Adj a b := by
  by_contra e
  obtain ⟨R,H,_,mem,_⟩ := (residual_unit_leaf_potential M).2.2 x a b s.iso ne e xa xb
  have sub : (univ : Finset M.Vert) ⊆ R.fVerts ∪ {x,a,b} := by
    intro y _
    simp only [mem_union,mem_insert,mem_singleton,mem]
    tauto
  have k := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_coe,show ({x,a,b} : Finset M.Vert).card = 3 by
    simp [xa.ne,xb.ne,ne]] at k
  have v := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
  have u := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1
  have p := (((master_charged_restriction_floor M).2 R).2.1 univ).2.2.1
    (by rw [card_univ,Fintype.card_coe]; omega)
  rw [totalPot] at p
  omega


namespace Lone

variable (h : Lone P x i z a b)
include h

lemma zero_at {v : M.Vert} (e : M.Y.Adj x v) (lt : M.load v < M.load x)
    (j : Fin 2) (xv : (C.layerGraph j).Adj x v) :
    ∀ w, (C.layerGraph j).Adj x w → M.load w = 0 := by
  intro w xw
  let t := C.tri j
  let d : t.graph.Dart := ⟨(x,v),C.layer_le_tri j xv⟩
  let g : t.graph.Dart := ⟨(x,w),C.layer_le_tri j xw⟩
  obtain ⟨k,hk⟩ := (t.map.rot_single_cycle d g rfl).exists_nat_pow_eq
  have step (n : ℕ) : let u := (t.map.rot ^ n) d
      u ∈ C.spokes j x ∧ M.load u.snd = 0 := by
    induction n with
    | zero => exact ⟨mem_filter.mpr ⟨mem_univ _,rfl,xv⟩,
        (lower_neighbor_release M x v h.iso e lt).2.1⟩
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      obtain ⟨s,r⟩ := C.rotStep h.closed j _ ih.1
      have edge (f) (m : f ∈ C.spokes j x) : M.Y.Adj x f.snd := by
        obtain ⟨_,k,u⟩ := mem_filter.mp m
        exact k ▸ C.subY _ u
      refine ⟨s,?_⟩
      by_contra! q
      have t' := ih.2
      exact (lower_neighbor_release M x _ h.iso (edge _ ih.1)
        (t'.trans_lt (by omega))).2.2.1 _ (edge _ s) (Nat.pos_of_ne_zero q) r
  have p := (step k).2
  rw [hk] at p
  exact p

lemma zero_all (v) (xv : M.Y.Adj x v) : M.load v = 0 := by
  by_cases t : (C.layerGraph i).Adj x v
  · exact h.zero_at h.ha.2 ((h.pair h.ha h.hb h.ab).1.trans_lt h.load.1)
      i ((h.cycle a).mpr (by simp)) v t
  have opp : (C.layerGraph (1-i)).Adj x v := by
    rw [← C.layers_sup,sup_adj] at xv
    fin_cases i
    · exact xv.resolve_left t
    · exact xv.resolve_right t
  by_cases g : M.load x ≤ 3
  · obtain ⟨w,m,t,u,e⟩ := h.outer_pair g
    have w' := near_iff.mp (mem_sdiff.mp m).1
    exact h.zero_at w'.2 ((h.pair w' u e).1.trans_lt h.load.1) _ (h.layer m) v opp

  by_contra e
  let S := insert x (NFinset M.Y x \ {z,a,b})
  have k (u) (hu : u ∈ S) : u = x ∨ (C.layerGraph (1-i)).Adj x u := by
    rcases mem_insert.mp hu with e|e
    · exact .inl e
    obtain ⟨m,n⟩ := mem_sdiff.mp e
    simp only [mem_insert,mem_singleton,not_or] at n
    exact .inr (h.opp ((mem_neighborFinset _ _ _).mp m) n.1 n.2.1 n.2.2)
  have high (u) (hu : u ∈ S) : M.load x ≤ M.load u := by
    rcases k u hu with rfl|r
    · exact le_rfl
    exact le_of_not_gt fun t => e (h.zero_at (C.subY _ r) t _ r v opp)
  apply heavy_forbidden h.toShort S _ (by omega) high
  · intro u hu w hw ne
    have p := high u hu
    have q := high w hw
    rcases k _ hu with rfl|r <;> rcases k _ hw with rfl|t
    · exact (ne rfl).elim
    · exact C.subY _ t
    · exact (C.subY _ r).symm
    · exact heavy_clique h.toShort (C.subY _ r) (C.subY _ t) (by omega) (by omega) ne
  · have sub : ({z,a,b} : Finset M.Vert) ⊆ NFinset M.Y x := by
      intro u hu
      exact (mem_neighborFinset _ _ _).mpr (C.subY _ ((h.cycle u).mpr hu))
    have dx : (NFinset M.Y x).card + M.load x = 11 := by
      have h' := h.iso.1
      change (deg M.Y x : ℤ) + M.load x - 10 = 1 at h'
      rw [NFinset, card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card]
      unfold deg at h'
      omega
    unfold S
    rw [card_insert_of_notMem (by simp [NFinset]),
      card_sdiff_of_subset sub,show ({z,a,b} : Finset M.Vert).card = 3 by
      simp [h.za.ne,h.zb.ne,h.ab.ne]]
    have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 x).2.2
    omega

lemma high : M.IsHighCenter z := by
  obtain ⟨y,m,g⟩ := h.both (1-i)
  have p : M.load y < M.load x := by rw [h.zero_all _ (C.subY _ g)]; have := h.load; omega
  obtain ⟨R,r⟩ := drop_at h.toShort (C.subY _ g) p
  have u := h.other g
  simp only [mem_insert,mem_singleton,not_or] at u
  have xz := (center_neighbor h.nz).2
  let Z : R.FVert := ⟨z,(r.mem z).mpr ⟨xz.ne',Ne.symm u.1⟩⟩
  let A : R.FVert := ⟨a,(r.mem a).mpr ⟨h.ha.2.ne',Ne.symm u.2.1⟩⟩
  let B : R.FVert := ⟨b,(r.mem b).mpr ⟨h.hb.2.ne',Ne.symm u.2.2⟩⟩
  have dz : 3 ≤ M.demand z := (center_neighbor h.nz).1
  change 4 ≤ M.demand z
  by_contra! l
  have d : R.IsCDouble Z := by
    have k := demandDrop M R r.mem r.charge r.xy Z
    change M.demand z = R.cDemand Z + (if M.Y.Adj x z then 1 else 0) at k
    rw [ite_eq_left xz] at k
    change R.cDemand Z = 2
    omega
  exact (excess_twelve_unit_cliques_and_double_indep M R r.H).2 Z A B d
    (r.unit h.ha) (r.unit h.hb) h.za h.zb h.ab

lemma price_one : 1 ≤ price P z x := by
  have p := (h.pair h.ha h.hb h.ab).2
  have q := (h.pair h.hb h.ha h.ab.symm).2
  have e := (center_neighbor h.nz).2
  have r : (x,z) ∈ reserveList P := mem_filter.mpr ⟨mem_univ _,
    ⟨h.iso,h.load.1,h.high,h.zero_all,e,a,b,h.ha.1,h.hb.1,h.ab,p,q,h.za,h.zb⟩,h.path,h.tri⟩
  have u := whole_halves C h.iso.1 e {a,b} (by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨h.ha.1,h.za,.inl p⟩
    · exact ⟨h.hb.1,h.zb,.inl q⟩)
  rw [card_pair h.ab.ne] at u
  have k : (6:ℚ) ≤ centerHalves C z x := by
    exact_mod_cast (show 6 ≤ centerHalves C z x by omega)
  have l : 4 ≤ M.demand z := h.high
  simp only [price,l,↓reduceIte,fourPrice,r]
  split_ifs <;> linarith


lemma impossible : False := by
  have k := h.toShort.bonus {z} (singleton_subset_iff.mpr h.nz)
  rw [sum_singleton] at k
  have t : (neighbors M x).card < 4 := by
    exact_mod_cast (show ((neighbors M x).card : ℚ) < 4 by linarith only [k,h.price_one])
  have n : (neighbors M x).card = 3 := by have := h.three; omega
  have none : cheap P x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have nw := (mem_filter.mp hw).1
    have wz : w ≠ z := fun e => h.not_cheap (e ▸ hw)
    have e := h.opp (center_neighbor nw).2 wz (away h.ha nw).symm (away h.hb nw).symm
    have sub : insert w (flanks C x w) ⊆ (neighbors M x).erase z := by
      refine insert_subset (mem_erase.mpr ⟨wz,nw⟩) (fun y hy => ?_)
      exact mem_erase.mpr ⟨fun t => h.other (same_layer e hy) (by simp [t]),h.flank_center hw hy⟩
    have u := card_le_card sub
    rw [card_erase_of_mem h.nz,n,card_insert_of_notMem (fun f => (flank_info f).1.ne rfl),
      flank_card,(h.toShort.full nw).1] at u
    omega
  have r : (∑ _w ∈ (neighbors M x).erase z, (1/2:ℚ)) ≤
      ∑ w ∈ (neighbors M x).erase z, price P w x := by
    apply sum_le_sum
    intro w hw
    exact le_of_not_gt fun q => (notMem_empty w) (none ▸
      (mem_filter.mpr ⟨(mem_erase.mp hw).2,q⟩ : w ∈ cheap P x))
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem h.nz,n] at r
  norm_num at r
  have u := sum_le_sum_of_subset_of_nonneg (f := fun w => price P w x)
    (show neighbors M x ⊆ M.centers from filter_subset _ _) (fun _ _ _ => price_nonneg _ _ _)
  rw [← add_sum_erase _ _ h.nz] at u
  linarith only [r,u,h.price_one,h.lt]

end Lone

lemma Split.impossible (s : Split P x) : False := by
  obtain ⟨i,z,a,b,m,ha,hb,ab,za,zb,c⟩ := s.triple
  exact Lone.impossible (show Lone P x i z a b from ⟨s,m,ha,hb,ab,za,zb,c⟩)

end EarthMoon.OwnerAccounts.Lower
