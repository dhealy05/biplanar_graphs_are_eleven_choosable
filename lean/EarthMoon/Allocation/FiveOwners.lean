import EarthMoon.Allocation.PoorPairs
import EarthMoon.Allocation.IsolatedPrices

/-!

Take the four centers with the smallest offers. Traversing a link after
deleting the fifth center puts all of its doubles in one double component,
since each of the four designated centers has a clique of common neighbors.
Two adjacent designated centers force their block to meet at most one double.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x z v a b w t d : M.Vert} {i j : Fin 2}

namespace Five

private lemma same_layer (xa : (C.layerGraph i).Adj x a)
    (xa' : (C.layerGraph j).Adj x a) : i = j := by
  have hd := SimpleGraph.disjoint_left.mp C.layers_disjoint (x := x) (y := a)
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hd xa xa').elim | exact (hd xa' xa).elim

lemma flank_layer (xa : (C.layerGraph i).Adj x a) (h : b ∈ flanks C x a) :
    (C.layerGraph i).Adj x b ∧ M.Y.Adj a b ∧ a ∈ flanks C x b := by
  obtain ⟨j,hj⟩ := (flank_mem C _ _ _).mp h
  have edge {u v} (l : (C.origLink j x).Adj u v) : (C.layerGraph j).Adj x u := by
    have p := card_pos.mpr (show ((C.origLink j x).neighborFinset u).Nonempty from
      ⟨v,(mem_neighborFinset _ _ _).mpr l⟩)
    rw [card_neighborFinset_eq_degree,← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] at p
    have le := link_degree_bound C x u j
    change 0 < deg (C.origLink j x) u at p
    split at le
    · assumption
    · omega
  obtain rfl := same_layer xa (edge hj)
  exact ⟨edge hj.symm,(turn_corner C _ _ _ _ hj).1,(flank_mem C _ _ _).mpr ⟨_,hj.symm⟩⟩

/-- In the cyclic order of one layer two spokes can be joined while avoiding
    a given third spoke. State connectedness as propagation of a predicate. -/
lemma walk (hc : C.IsClosedUnit x) (v : M.Vert) (A : M.Vert → Prop)
    (step : ∀ u t, (C.layerGraph i).Adj x u → (C.layerGraph i).Adj x t →
      u ≠ v → t ≠ v → M.Y.Adj u t → A u → A t)
    (xa : (C.layerGraph i).Adj x a) (xb : (C.layerGraph i).Adj x b)
    (av : a ≠ v) (bv : b ≠ v) (pa : A a) : A b := by
  classical
  let T := C.tri i
  let B := C.spokes i x
  let dart (u : M.Vert) (h : (C.layerGraph i).Adj x u) : T.graph.Dart :=
    ⟨(x,u),C.layer_le_tri _ h⟩
  have mem (u) (hu) : dart u hu ∈ B := mem_filter.mpr ⟨mem_univ _,rfl,hu⟩
  have src (d) (h : d ∈ B) : d.fst = x := (mem_filter.mp h).2.1
  have out (d) (h : d ∈ B) : (C.layerGraph i).Adj x d.snd := by
    rw [← src d h]
    exact (mem_filter.mp h).2.2
  obtain ⟨d,hd,reset⟩ : ∃ d ∈ B, ∀ e ∈ B, e.snd = v → T.map.rot e = d := by
    by_cases e : (C.layerGraph i).Adj x v
    · refine ⟨_,(C.rotStep hc i _ (mem v e)).1,fun f hf eq => ?_⟩
      exact congrArg T.map.rot (Dart.ext _ _ (Prod.ext (src f hf) eq))
    exact ⟨_,mem a xa,fun f hf eq => (e (eq ▸ out f hf)).elim⟩
  have visit (k : ℕ) :
      let e := (T.map.rot ^ k) d
      e ∈ B ∧ (e.snd ≠ v → (A e.snd ↔ A d.snd)) := by
    induction k with
    | zero => exact ⟨hd,fun _ => Iff.rfl⟩
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      let e := (T.map.rot ^ k) d
      obtain ⟨hm,hj⟩ := C.rotStep hc i e ih.1
      refine ⟨hm,fun hn => ?_⟩
      by_cases h : e.snd = v
      · change A (T.map.rot e).snd ↔ _
        rw [reset e ih.1 h]
      exact Iff.trans ⟨step _ _ (out _ hm) (out _ ih.1) hn h hj.symm,
        step _ _ (out _ ih.1) (out _ hm) h hn hj⟩ (ih.2 h)
  have reach (u) (h : (C.layerGraph i).Adj x u) (uv : u ≠ v) : A u ↔ A d.snd := by
    obtain ⟨n,hn⟩ := (T.map.rot_single_cycle d (dart u h) (src _ hd)).exists_nat_pow_eq
    have r := visit n
    rw [hn] at r
    exact r.2 uv
  exact (reach b xb bv).mpr ((reach a xa av).mp pa)

/-- A double next to two crowded low centers of the owner cannot also see
    a neighbor which misses one of them. The two marks leave the other center
    in a residual unit component of size at least four. -/
lemma no_exit (hx : M.IsIsolatedUnit x) (hz : M.IsLowCenter z)
    (ht : M.IsLowCenter t) (lt : 4 ≤ M.unitDeg t) (dx : DX M x w)
    (xz : M.Y.Adj x z) (xt : M.Y.Adj x t) (xd : M.Y.Adj x d)
    (zt : M.Y.Adj z t) (wz : M.Y.Adj w z) (wt : M.Y.Adj w t)
    (wd : M.Y.Adj w d) (zd : z ≠ d) (no : ¬ M.Y.Adj z d) : False := by
  classical
  obtain ⟨l,R,hH,_,mem,q,_⟩ := unit_double_two_mark_deletion M x w z d
    hx.1 dx.1 dx.2 zd no xz xd wz wd
  have len : 13 ≤ M.verts.card := by
    have n := degree_lt_card_verts (G := M.Y) z
    rw [Fintype.card_coe,←card_neighborSet_eq_degree,←Nat.card_eq_fintype_card] at n
    change deg M.Y z < M.verts.card at n
    unfold LoadedMinFailure.IsLowCenter LoadedMinFailure.demand at hz
    omega
  have size := four_size R mem len
  have dem (u : R.FVert) := four_demand R dx.2 zd xz xd wz.ne wd.ne mem u (q u)
  let N := NFinset M.Y t ∩ M.units
  let A := insert t (N.erase x)
  have sub (u) (hu : u ∈ A) : u ∈ R.fVerts := by
    apply (mem _).mpr
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨xt.ne',wt.ne',zt.ne',fun e => no (e ▸ zt)⟩
    obtain ⟨ux,hu⟩ := mem_erase.mp hu
    have unit : M.IsUnitVert u := (mem_filter.mp (mem_inter.mp hu).2).2
    exact ⟨ux,fun e => hx.2 u unit (e.symm ▸ dx.2),
      fun e => hx.2 u unit (e.symm ▸ xz),fun e => hx.2 u unit (e.symm ▸ xd)⟩
  have cu (u : R.FVert) (hu : u.val ∈ A) : R.IsCUnit u := by
    have h := dem u
    unfold ProperChargedRestriction.IsCUnit
    rcases mem_insert.mp hu with eq|hu
    · rw [h,eq,show M.demand t = 3 from ht]
      simp [bit,xt,wt]
    · have du : M.demand u.val = 1 := (mem_filter.mp (mem_inter.mp (mem_erase.mp hu).2).2).2
      rw [du] at h
      have := R.pos_demands u
      change 1 ≤ R.cDemand u at this
      omega
  let G := R.F.induce (R.cUnits : Set R.FVert)
  let F (u) (hu : u ∈ A) : ↥R.cUnits :=
    ⟨⟨u,sub u hu⟩,mem_filter.mpr ⟨mem_univ _,cu _ hu⟩⟩
  let T := F t (mem_insert_self _ _)
  let B := {u : ↥R.cUnits // G.connectedComponentMk u = G.connectedComponentMk T}
  have eq (u) (hu : u ∈ A) : G.connectedComponentMk (F u hu) = G.connectedComponentMk T := by
    rcases mem_insert.mp hu with rfl|hn
    · rfl
    exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := G)
      ((mem_neighborFinset _ _ _).mp (mem_inter.mp (mem_erase.mp hn).2).1).symm
  let f : ↥A → B := fun u => ⟨F u.val u.property,eq _ u.property⟩
  have upper := (Nat.card_le_card_of_injective f (fun i j e =>
    Subtype.ext (congrArg (fun k : B => k.val.val.val) e))).trans
      ((excess_thirteen_unit_component_le_three M R size (by omega)).1 _)
  have xn : x ∈ N := mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xt.symm,
    mem_filter.mpr ⟨mem_univ _,hx.1⟩⟩
  have tn : t ∉ N.erase x := fun e =>
    ((mem_neighborFinset _ _ _).mp (mem_inter.mp (mem_erase.mp e).2).1).ne rfl
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at upper
  unfold A at upper
  rw [card_insert_of_notMem tn,card_erase_of_mem xn] at upper
  change 4 ≤ N.card at lt
  omega

private structure Designated (P : PreliminaryClassification C) (x v : M.Vert) : Prop where
  short : Short P x
  size : (neighbors M x).card = 5
  least : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y
  last : v ∈ neighbors M x
  other : ∀ y ∈ neighbors M x, y ≠ v → y ∈ cheap P x

private lemma designate (s : Short P x) (n : (neighbors M x).card = 5)
    (m : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y) :
    ∃ v, Designated P x v := by
  let A := neighbors M x \ cheap P x
  have c : A.card ≤ 1 := by
    have u : A.card + (cheap P x).card = (neighbors M x).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have := s.cheap_card
    omega
  by_cases a : A.Nonempty
  · obtain ⟨v,hv⟩ := a
    exact ⟨v,s,n,m,(mem_sdiff.mp hv).1,fun w hw ne =>
      by_contra fun h => ne (card_le_one.mp c w (mem_sdiff.mpr ⟨hw,h⟩) v hv)⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (neighbors M x).card by omega)
  exact ⟨v,s,n,m,hv,fun w hw _ => by_contra fun h => a ⟨w,mem_sdiff.mpr ⟨hw,h⟩⟩⟩

private noncomputable abbrev doubles (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  M.doubles.filter ((C.layerGraph i).Adj x)

private lemma dx (h : w ∈ doubles C x i) : DX M x w :=
  ⟨(mem_filter.mp (mem_filter.mp h).1).2, C.subY _ (mem_filter.mp h).2⟩

private lemma center_ne (ha : DX M x a) (hb : b ∈ neighbors M x) : a ≠ b := by
  rintro rfl
  have u : M.demand a = 2 := ha.1
  have l : 3 ≤ M.demand a := (center_neighbor hb).1
  omega

private lemma kind (s : Short P x) (xa : M.Y.Adj x a) :
    DX M x a ∨ a ∈ neighbors M x := by
  by_cases h : M.demand a = 2
  · exact .inl ⟨h,xa⟩
  have l := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 a).1
  have u : M.demand a ≠ 1 := fun e => s.iso.2 a e xa
  have c : 3 ≤ M.demand a := by omega
  exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,c⟩,xa⟩)

private lemma Designated.cap (h : Designated P x v) : M.load x ≤ 2 :=
  (remaining_four_five_center_orders_coverage C x h.short.closed h.short.iso
    (by rw [show (M.centers.filter (M.Y.Adj x)).card = 5 from h.size]; decide) h.least).1

private lemma Designated.small (h : Designated P x v) (z) (hz : z ∈ cheap P x) :
    M.IsLowCenter z ∧ 4 ≤ M.unitDeg z ∧ (claims M z x).card ≤ 1 := by
  obtain ⟨hz,q⟩ := mem_filter.mp hz
  obtain ⟨lo,l,f⟩ := h.short.poor hz q
  exact ⟨lo,l,f (h.least z (center_neighbor hz).2)⟩

private lemma Designated.unique (h : Designated P x v) (hz : z ∈ cheap P x)
    (ha : DX M x a) (hb : DX M x b) (za : M.Y.Adj z a) (zb : M.Y.Adj z b) : a = b := by
  obtain ⟨lo,l,f⟩ := h.small z hz
  have hn : (M.centers.filter (M.Y.Adj x)).card = 5 := h.size
  have pp := poor_pair h.short.closed h.short.iso (by rw [hn]; decide) h.least
    lo (center_neighbor (mem_filter.mp hz).1).2.symm l f (by
      intro _
      have := h.short.cheap_card
      have := h.size
      obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((cheap P x).erase z).card by
        rw [card_erase_of_mem hz]; omega)
      obtain ⟨ne,ht⟩ := mem_erase.mp ht
      exact ⟨t,(h.small t ht).1,(center_neighbor (mem_filter.mp ht).1).2.symm,ne,
        (h.small t ht).2.2⟩)
  exact card_le_one.mp pp a (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha.1⟩,ha.2,za⟩)
    b (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb.1⟩,hb.2,zb⟩)

/-- On a layer with two doubles, no two designated centers can share an edge
    at a designated spoke of the layer. -/
private lemma Designated.separated (h : Designated P x v) (l : 2 ≤ (doubles C x i).card)
    (xz : (C.layerGraph i).Adj x z) (hz : z ∈ cheap P x) (zv : z ≠ v)
    (ht : t ∈ cheap P x) (zt : M.Y.Adj z t) : False := by
  have cl := h.short.poor_clique hz
  have xt := (center_neighbor (mem_filter.mp ht).1).2
  let A := fun w => w = z ∨ M.Y.Adj z w
  have step (w d) (xw : (C.layerGraph i).Adj x w) (xd : (C.layerGraph i).Adj x d)
      (wv : w ≠ v) (_ : d ≠ v) (wd : M.Y.Adj w d) (pw : A w) : A d := by
    refine or_iff_not_imp_left.mpr fun dz => ?_
    rcases pw with rfl|zw
    · exact wd
    have xw := C.subY _ xw
    have xd := C.subY _ xd
    rcases kind h.short xw with dw | cw
    · have wt := cl ⟨xw,zw⟩ ⟨xt,zt⟩ (center_ne dw (mem_filter.mp ht).1)
      exact by_contra (no_exit h.short.iso (h.small z hz).1 (h.small t ht).1
        (h.small t ht).2.1 dw (C.subY _ xz) xt xd zt zw.symm wt wd (Ne.symm dz))
    exact h.short.poor_clique (h.other w cw wv) ⟨C.subY _ xz,zw.symm⟩ ⟨xd,wd⟩ (Ne.symm dz)
  have adj (a) (ha : a ∈ doubles C x i) : M.Y.Adj z a := by
    have e := walk h.short.closed v A step xz (mem_filter.mp ha).2 zv
      (center_ne (dx ha) h.last) (.inl rfl)
    exact e.resolve_left (center_ne (dx ha) (mem_filter.mp hz).1)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp l
  exact ne (h.unique hz (dx ha) (dx hb) (adj a ha) (adj b hb))

/-- Every designated center of a layer with at least two doubles flanks the
    one remaining center. -/
private lemma Designated.flanks_last (h : Designated P x v) (l : 2 ≤ (doubles C x i).card)
    (xz : (C.layerGraph i).Adj x z) (hz : z ∈ neighbors M x) (zv : z ≠ v) :
    z ∈ flanks C x v ∧ (C.layerGraph i).Adj x v := by
  have ch := h.other z hz zv
  have size : (flanks C x z).card = 2 := (flank_card ..).trans (h.short.full hz).1
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (flanks C x z).card by omega)
  have f (w) (hw : w ∈ flanks C x z) :
      (DX M x w ∧ M.Y.Adj z w) ∨ (z ∈ flanks C x v ∧ (C.layerGraph i).Adj x v) := by
    obtain ⟨xw,zw,h'⟩ := flank_layer xz hw
    rcases kind h.short (C.subY _ xw) with dw|cw
    · exact .inl ⟨dw,zw⟩
    by_cases wv : w = v
    · subst w; exact .inr ⟨h',xw⟩
    exact (h.separated l xz ch zv (h.other w cw wv) zw).elim
  rcases f a ha with ⟨da,za⟩ | e
  · rcases f b hb with ⟨db,zb⟩ | e
    · exact (ne (h.unique ch da db za zb)).elim
    exact e
  exact e

/-- Through centers with clique neighborhoods, a predicate on doubles
    propagated by double edges reaches the whole layer. -/
private lemma Designated.propagate (h : Designated P x v) (A : M.Vert → Prop)
    (step : ∀ u w, DX M x u → DX M x w → M.Y.Adj u w → A u → A w)
    (ha : a ∈ doubles C x i) (hb : b ∈ doubles C x i) (pa : A a) : A b := by
  let B := fun u => ∀ w, DX M x w → (u = w ∨ M.Y.Adj u w) → A w
  have seed (u) (hu : DX M x u) (pu : A u) : B u := by
    rintro w hw (rfl | uw)
    · exact pu
    exact step u w hu hw uw pu
  have go (u t) (xu : (C.layerGraph i).Adj x u) (xt : (C.layerGraph i).Adj x t)
      (_ : u ≠ v) (tv : t ≠ v) (ut : M.Y.Adj u t) (bu : B u) : B t := by
    rcases kind h.short (C.subY _ xt) with dt|ct
    · exact seed t dt (bu t dt (.inr ut))
    intro w dw tw
    rcases tw with rfl | tw
    · exact (center_ne dw ct rfl).elim
    exact bu w dw (or_iff_not_imp_left.mpr fun uw =>
      h.short.poor_clique (h.other t ct tv) ⟨C.subY _ xu,ut.symm⟩ ⟨dw.2,tw⟩ uw)
  exact walk h.short.closed v B go (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (center_ne (dx ha) h.last) (center_ne (dx hb) h.last)
    (seed a (dx ha) pa) b (dx hb) (.inl rfl)

private lemma Designated.loaded_clique (h : Designated P x v) (g : 1 ≤ M.load x) (i : Fin 2) :
    M.Y.IsClique (doubles C x i : Set M.Vert) := by
  intro a ha b hb ab
  have xa := dx ha
  let A := fun u => a = u ∨ M.Y.Adj a u
  have step (u w) (du : DX M x u) (dw : DX M x w) (uw : M.Y.Adj u w) (pu : A u) : A w := by
    rcases pu with rfl | au
    · exact .inr uw
    refine or_iff_not_imp_left.mpr fun aw => by_contra fun miss => ?_
    have := (unit_double_two_mark_deletion M x u a w h.short.iso.1 du.1 du.2 aw miss
      xa.2 dw.2 au.symm uw).1
    have := h.least a xa.2
    have := h.least w dw.2
    omega
  exact (h.propagate A step ha hb (.inl rfl)).resolve_left ab

private lemma Designated.loaded_bound (h : Designated P x v) (g : 1 ≤ M.load x) (i : Fin 2) :
    (doubles C x i).card + M.load x ≤ 4 := by
  have cl := h.loaded_clique g i
  have k := unit_double_neighbors_clique_le_three M x h.short.iso.1
    (doubles C x i) (fun _ hw => dx hw) cl
  have := h.cap
  by_contra! hn
  obtain ⟨u,hu,w,hw,b,hb,uw,ub,wb⟩ := two_lt_card.mp
    (show 2 < (doubles C x i).card by omega)
  have hd := local_min_load_two_double_matching M x h.short.iso (by omega)
    h.least u (dx hu).1 (dx hu).2
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at hd
  exact wb (congrArg Subtype.val (hd.elim
    ⟨w,(dx hw).1,(dx hw).2,cl hu hw uw⟩ ⟨b,(dx hb).1,(dx hb).2,cl hu hb ub⟩))

private lemma Designated.four (h : Designated P x v) (i : Fin 2)
    : (doubles C x i).card ≤ 4 := by
  classical
  by_contra! l
  let X := {w | M.IsDoubleVert w ∧ M.Y.Adj x w}
  let G := M.Y.induce X
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (doubles C x i).card by omega)
  let K := G.connectedComponentMk ⟨r,dx hr⟩
  let A := fun w => ∃ hw : w ∈ X, G.connectedComponentMk ⟨w,hw⟩ = K
  let S := univ.filter A
  have step (u w) (_ : DX M x u) (dw : DX M x w) (uw : M.Y.Adj u w) (au : A u) : A w := by
    obtain ⟨hu,e⟩ := au
    exact ⟨dw,(ConnectedComponent.connectedComponentMk_eq_of_adj (G := G)
      (v := ⟨w,dw⟩) (w := ⟨u,hu⟩) uw.symm).trans e⟩
  have sub : doubles C x i ⊆ S := fun w hw =>
    mem_filter.mpr ⟨mem_univ _,h.propagate A step hr hw ⟨dx hr,rfl⟩⟩
  have le := card_le_card sub
  have k : (S.card ≤ 3 ∧ M.Y.IsClique (S : Set M.Vert)) ∨
      (∃ a b c, S = {a,b,c} ∧ IsInducedPath M.Y [a,b,c]) ∨
      (∃ a b c d, S = {a,b,c,d} ∧ IsInducedPath M.Y [a,b,c,d]) :=
    (unit_double_neighbors_small_components M).2 x h.short.iso.1 K
  rcases k with ⟨k,_⟩ | ⟨a,b,c,k,_⟩ | ⟨a,b,c,d,k,_⟩
  · omega
  · have b : S.card ≤ 3 := by
      rw [k]
      exact (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))
    omega
  · have u : S.card ≤ 4 := by
      rw [k]
      exact (card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))))
    omega

private lemma Designated.layer_bound (h : Designated P x v) (i : Fin 2) :
    (doubles C x i).card + M.load x ≤ 4 := by
  by_cases g : 1 ≤ M.load x
  · exact h.loaded_bound g i
  by_contra! n
  have := h.four i
  omega

private lemma Designated.many (h : Designated P x v) (i : Fin 2) :
    2 ≤ (doubles C x i).card := by
  have sub : M.doubles.filter (M.Y.Adj x) ⊆ doubles C x 0 ∪ doubles C x 1 := by
    intro u hu
    obtain ⟨du,xu⟩ := mem_filter.mp hu
    rw [← C.layers_sup, sup_adj] at xu
    exact mem_union.mpr (xu.imp (fun e => mem_filter.mpr ⟨du,e⟩)
      (fun e => mem_filter.mpr ⟨du,e⟩))
  have count := (card_le_card sub).trans (card_union_le ..)
  have all := PoorPairs.double_count h.short.iso
  have n : (M.centers.filter (M.Y.Adj x)).card = 5 := h.size
  have := h.layer_bound 0
  have := h.layer_bound 1
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] <;> omega

private lemma Designated.impossible (h : Designated P x v) : False := by
  have sub : (neighbors M x).erase v ⊆ flanks C x v := by
    intro z hz
    obtain ⟨zv,cz⟩ := mem_erase.mp hz
    obtain ⟨i,xz⟩ := TriangleSides.layer_of C (center_neighbor cz).2
    exact (h.flanks_last (h.many i) xz cz zv).1
  have k := card_le_card sub
  rw [card_erase_of_mem h.last,h.size,flank_card,(h.short.full h.last).1] at k
  omega

end Five

/-- At a locally minimum closed isolated owner with five center neighbors,
    failure of coverage would require four designated centers. Each of the
    two layers has at least two doubles, so all four centers would have to
    flank the same spoke. -/
theorem Short.five_min (s : Short P x) (n : (neighbors M x).card = 5)
    (m : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y) : False := by
  obtain ⟨v,h⟩ := Five.designate s n m
  exact h.impossible


end EarthMoon.OwnerAccounts
