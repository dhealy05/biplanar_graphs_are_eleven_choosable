import EarthMoon.Allocation.FiveOwners

/-!
# Closed four-center owners at a local load minimum of one

Call a vertex of the link simple if its neighborhood within the link is
a clique. All doubles and all centers offering less than half are simple.
A layer with at most two nonsimple vertices is covered, away from these
vertices, by two cliques. If all three nonsimple vertices are on one
layer, the two lower offers force two isolated doubles after a two-vertex
deletion, leaving no room for the rest of the layer.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x y z a b w t u v : M.Vert} {i j : Fin 2}

namespace FourOne

private structure Local (P : PreliminaryClassification C) (x : M.Vert) : Prop where
  s : Short P x
  size : (neighbors M x).card = 4
  least : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y
  pos : M.load x = 1

private lemma Local.iso (h : Local P x) : M.IsIsolatedUnit x := h.s.iso

private def Simple (M : LoadedMinFailure D) (x z : M.Vert) : Prop :=
  M.Y.IsClique {w | M.Y.Adj x w ∧ M.Y.Adj z w}

private lemma Local.double (h : Local P x) (da : DX M x a) : Simple M x a := by
  intro b hb c hc bc
  by_contra n
  have := (unit_double_two_mark_deletion M x a b c h.iso.1 da.1 da.2 bc n
    hb.1 hc.1 hb.2 hc.2).1
  have := h.pos
  have := h.least _ hb.1
  have := h.least _ hc.1
  omega

private lemma Local.cheap_le (h : Local P x) (hz : z ∈ cheap P x)
    (da : DX M x a) (db : DX M x b) (za : M.Y.Adj z a) (zb : M.Y.Adj z b) : a = b := by
  obtain ⟨hz,p⟩ := mem_filter.mp hz
  have xz := (center_neighbor hz).2
  obtain ⟨lo,l,f⟩ := h.s.poor hz p
  have n : (M.centers.filter (M.Y.Adj x)).card = 4 := h.size
  have pp := poor_pair h.s.closed h.iso (by rw [n]; decide) h.least lo xz.symm l
    (f (h.least _ xz)) (by omega)
  exact card_le_one.mp pp a (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,da.1⟩,da.2,za⟩)
    b (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,db.1⟩,db.2,zb⟩)

private lemma ne_center (ha : DX M x a) (hb : b ∈ neighbors M x) : a ≠ b := by
  rintro rfl
  have u : M.demand a = 2 := ha.1
  have l : 3 ≤ M.demand a := (center_neighbor hb).1
  omega

private lemma degAll (G : SimpleGraph V) (x : V) :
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
private lemma outsideDegree (F B : Finset M.Vert) (hc : ∀ w, w ∈ F ↔ w ∉ B)
    (v : {v // v ∈ F}) :
    deg (M.Y.induce (F : Set M.Vert)) v + (B.filter (M.Y.Adj v.val)).card = deg M.Y v.val := by
  classical
  rw [degSet, ← degAll]
  have hu : F ∪ B = Finset.univ := by ext; simp [hc]; tauto
  have hd : Disjoint F B := Finset.disjoint_left.mpr (fun a h => (hc a).mp h)
  rw [← hu, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]

private lemma residual_demand {k : M.Vert} (R : ProperChargedRestriction M)
    (xz : M.Y.Adj x z) (xk : M.Y.Adj x k) (zk : z ≠ k)
    (hv : ∀ u, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ z ∧ u ≠ k)
    (hq : ∀ i : R.FVert, R.charge i = M.load i.val +
      ((if M.Y.Adj z i.val then 1 else 0) + (if M.Y.Adj k i.val then 1 else 0)))
    (v : R.FVert) :
    R.cDemand v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0) := by
  have he : ∀ w, w ∈ R.fVerts ↔ w ∉ ({x,z,k} : Finset M.Vert) := by
    intro w
    simp [hv]
  have h := outsideDegree R.fVerts {x,z,k} he v
  rw [card_filter,sum_insert (by simp [xz.ne,xk.ne]),sum_insert
    (show z ∉ ({k} : Finset M.Vert) by simp [zk]),sum_singleton] at h
  change deg R.F v + _ = _ at h
  unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
  rw [hq]
  rw [adj_comm (u := v.val) (v := x),adj_comm (u := v.val) (v := z),
    adj_comm (u := v.val) (v := k)] at h
  split_ifs at * <;> omega

private lemma path3 {U : Type*} (G : SimpleGraph U) (a b c : U)
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c) (na : ¬G.Adj a c) :
    IsInducedPath G [a,b,c] := by
  refine ⟨by simp [ab.ne,bc.ne,ac],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ab,bc,ab.symm,bc.symm,na,
    show ¬G.Adj c a from fun e => na e.symm]

private lemma Local.noClaw {c : M.Vert} (h : Local P x)
    (xz : M.Y.Adj x z) (dz : M.demand z = 4) (nc : (claims M z x).card < 2)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (dc : M.IsDoubleVert c)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (xc : M.Y.Adj x c)
    (ab : M.Y.Adj a b) (ac : M.Y.Adj a c) (bc : b ≠ c) : ¬M.Y.Adj z a := by
  intro za
  have edge : M.Y.Adj b c := by
    by_contra n
    have := (unit_double_two_mark_deletion M x a b c h.iso.1 da xa bc n xb xc ab ac).1
    have := h.pos
    have := h.least _ xb
    have := h.least _ xc
    omega
  let K : Finset M.Vert := {a,b,c}
  have card : K.card = 3 := by simp [K,ab.ne,ac.ne,bc]
  have sub : ∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w := by
    intro w hw
    simp only [K,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨da,xa⟩
    · exact ⟨db,xb⟩
    · exact ⟨dc,xc⟩
  have cl : M.Y.IsClique (K : Set M.Vert) := by
    intro u hu v hv ne
    simp only [K,mem_coe,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | exact ab.symm | exact ac.symm | exact edge.symm
  obtain ⟨t,_,e⟩ := double_triangle_spokes_exclusive_le_four M x z h.iso.1
    (show 3 ≤ M.demand z by omega) xz K card sub cl ⟨a,by simp [K],za⟩
  have bnd : K ⊆ claims M z x := fun w hw =>
    mem_claims.mpr ⟨t _ hw,(sub _ hw).1,.inr ⟨xz.symm,e dz.le _ hw⟩⟩
  have := card_le_card bnd
  omega

private lemma pair_private_aux {u : M.Vert} (hi : M.IsIsolatedUnit x)
    (du : M.IsUnitVert u) (ne : u ≠ x)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (ab : M.Y.Adj a b) (au : M.Y.Adj a u) : ¬ M.Y.Adj b u := by
  intro bu
  have t := common_double_clique_lt_demand_sum M x u ne.symm
    (hi.2 _ du) {a,b} (by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨da,xa,au.symm⟩
      · obtain rfl := mem_singleton.mp hw
        exact ⟨db,xb,bu.symm⟩) (by
      intro r hr s hs rs
      simp only [mem_coe,mem_insert,mem_singleton] at hr hs
      rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;>
        first | exact (rs rfl).elim | exact ab | exact ab.symm)
  rw [card_pair ab.ne,show M.demand x = 1 from hi.1,show M.demand u = 1 from du] at t
  norm_num at t

private lemma Local.pair_private {k : M.Vert} (h : Local P x)
    (xz : M.Y.Adj x z) (dz : M.demand z = 4) (nc : (claims M z x).card < 2)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (dk : M.IsDoubleVert k)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (xk : M.Y.Adj x k)
    (ab : M.Y.Adj a b) (za : M.Y.Adj z a) (zb : M.Y.Adj z b)
    (nk : ¬ M.Y.Adj z k) : M.IsPrivateTo a x := by
  intro u hu
  refine ⟨fun au => ?_,by rintro rfl; exact xa.symm⟩
  by_contra ne
  have un := h.iso.2 _ hu
  have nb := pair_private_aux h.iso hu ne da db xa xb ab au
  have kz : z ≠ k := fun e => by
    have : M.demand z = 2 := e.symm ▸ dk
    omega
  obtain ⟨R,hH,_,hv,hq⟩ := (residual_unit_leaf_potential M).2.2 x z k h.iso kz nk xz xk
  have h16 : R.H ≤ 16 := by
    have he := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1
    have := h.pos
    have := h.least _ xz
    have := h.least _ xk
    omega
  have hc : 4 ≤ R.fVerts.card := by
    have he : R.fVerts = univ \ {x,z,k} := by ext; simp [hv]
    rw [he,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe]
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
    rw [show ({x,z,k} : Finset M.Vert).card = 3 by simp [xz.ne,xk.ne,kz]]
    omega
  have ex := residual_demand R xz xk kz hv hq
  have ua : M.demand u = 1 := hu
  have ak : M.demand k = 2 := dk
  let A : R.FVert := ⟨a,(hv a).mpr ⟨xa.ne',za.ne',fun e => nk (e ▸ za)⟩⟩
  let B : R.FVert := ⟨b,(hv b).mpr ⟨xb.ne',zb.ne',fun e => nk (e ▸ zb)⟩⟩
  let U : R.FVert := ⟨u,(hv u).mpr ⟨ne,fun e => by rw [e] at ua; omega,
    fun e => by rw [e] at ua; omega⟩⟩
  have ca : R.IsCUnit A := by
    change R.cDemand A = 1
    simpa [A,xa,show M.demand a = 2 from da] using ex A
  have cb : R.IsCUnit B := by
    change R.cDemand B = 1
    simpa [B,xb,show M.demand b = 2 from db] using ex B
  have cu : R.IsCUnit U := by
    change R.cDemand U = 1
    simpa [U,un,ua] using ex U
  have ha : 2 ≤ R.charge A := by
    rw [hq]
    simp only [A,za,↓reduceIte]
    have := h.pos
    have := h.least _ xa
    omega
  have hb : 2 ≤ R.charge B := by
    rw [hq]
    simp only [B,zb,↓reduceIte]
    have := h.pos
    have := h.least _ xb
    omega
  have path := path3 R.F B A U ab.symm au (by
    intro e
    have k : b = u := congrArg Subtype.val e
    have : M.demand b = 2 := db
    rw [k] at this
    omega) nb
  have k := (three_unit_path_charge_thresholds M R hc B A U cb ca cu path).2.2 h16
  suffices free : ∀ v : R.FVert, R.IsCUnit v →
      ¬ (R.F.Adj v B ∧ R.F.Adj v A) ∧ ¬ (R.F.Adj v A ∧ R.F.Adj v U) by
    have := (k free).1
    omega
  intro v cv
  change R.cDemand v = 1 at cv
  rw [ex] at cv
  by_cases xv : M.Y.Adj x v.val
  · have dv : M.IsDoubleVert v.val := by
      rw [ite_eq_left xv] at cv
      change M.demand v.val = 2
      omega
    have eq : M.Y.Adj a v.val → b = v.val := by
      intro av
      by_contra n
      exact h.noClaw xz dz nc da db dv xa xb xv ab av n za
    constructor
    · rintro ⟨vb,va⟩
      exact vb.ne' (Subtype.ext (eq va.symm))
    · rintro ⟨va,vu⟩
      exact nb ((eq va.symm).symm ▸ show M.Y.Adj v.val u from vu)
  · have uv : M.IsUnitVert v.val := by
      rw [ite_eq_right xv] at cv
      change M.demand v.val = 1
      omega
    constructor
    · rintro ⟨vb,va⟩
      exact pair_private_aux h.iso uv ((hv _).mp v.property).1 da db xa xb ab va.symm vb.symm
    · rintro ⟨va,vu⟩
      exact ((short_clique_boundary M).2 v.val u uv hu vu).1 a da ⟨va,au.symm⟩

private lemma Local.four_price (h : Local P x) (hz : z ∈ neighbors M x)
    (p : price P z x < 2/3) (hi : 4 ≤ M.demand z) :
    7/12 ≤ price P z x ∧ M.demand z = 4 ∧ (claims M z x).card < 2 := by
  have xz := (center_neighbor hz).2
  have b : 4 ≤ centerHalves C z x := by
    have e := flank_halves C h.iso.1 xz
    rw [(h.s.full hz).1,(h.s.full hz).2] at e
    omega
  have r : (4:ℚ) ≤ centerHalves C z x := by exact_mod_cast b
  have d : M.demand z = 4 := by
    by_contra ne
    linarith only [r,(high_price P x z hi).2 (by omega),p]
  have l := h.least z xz
  have := h.pos
  have a : x ∈ raisedSpokes C z := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,h.iso.1⟩,b,by omega⟩
  refine ⟨?_,d,?_⟩
  · simp only [price,d,le_refl,↓reduceIte,fourPrice,a]
    split <;> linarith only [r]
  · have le := whole_halves C h.iso.1 xz (claims M z x) (fun w hw => by
      obtain ⟨zw,dw,o⟩ := mem_claims.mp hw
      exact ⟨dw,zw,o⟩)
    by_contra! k
    have h6 : (6 : ℚ) ≤ centerHalves C z x := by
      exact_mod_cast (show 6 ≤ centerHalves C z x by omega)
    linarith only [h6,(high_price P x z hi).1,p]

private lemma Local.mark (h : Local P x) (hz : z ∈ neighbors M x)
    (p : price P z x < 2/3) (lo : M.IsLowCenter z)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (za : M.Y.Adj z a)
    (zb : M.Y.Adj z b) (ab : a ≠ b) (miss : ¬ M.Y.Adj a b)
    (dw : DX M x w) (zw : M.Y.Adj z w) (wa : w ≠ a) (wb : w ≠ b) : False := by
  have nu (y) (xy : M.Y.Adj x y) : ¬ M.IsUnitVert y := fun e => h.iso.2 y e xy
  have xz := (center_neighbor hz).2
  obtain ⟨_,k⟩ := (attached_leaf_zero_charge_and_low_common_pair M).2 x z a b h.iso.1 lo
    xz (nu a xa) (nu b xb) ab miss xa xb za zb
  have ux : x ∈ NFinset M.Y z ∩ M.units :=
    mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,h.iso.1⟩⟩
  have le : M.unitDeg z ≤ 2 := by
    rcases k with h'|h'
    · let U := (NFinset M.Y z ∩ M.units).erase x
      have unit (u) (hu : u ∈ U) : M.IsUnitVert u :=
        (mem_filter.mp (mem_inter.mp (mem_erase.mp hu).2).2).2
      have bound : (insert w U).card ≤ 2 := by
        refine (card_le_card ?_).trans h'
        intro u hu
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases mem_insert.mp hu with rfl|e
        · exact ⟨by simp [wa,wb,dw.2.ne'],.inr ⟨dw.1,zw,dw.2⟩⟩
        · have au : u ≠ a := fun k => nu a xa (k ▸ unit u e)
          have bu : u ≠ b := fun k => nu b xb (k ▸ unit u e)
          exact ⟨by simp [au,bu,(mem_erase.mp e).1],.inl ⟨unit u e,
            (mem_neighborFinset _ _ _).mp (mem_inter.mp (mem_erase.mp e).2).1⟩⟩
      rw [card_insert_of_notMem (fun hw => nu w dw.2 (unit _ hw))] at bound
      unfold U at bound
      rw [card_erase_of_mem ux] at bound
      unfold LoadedMinFailure.unitDeg
      omega
    · exact h'.2.1.le.trans (by decide)
  have pos : 0 < M.unitDeg z := card_pos.mpr ⟨x,ux⟩
  have r : 4 ≤ lowSixths C z x := by
    rcases (show M.unitDeg z = 1 ∨ M.unitDeg z = 2 by omega) with h1 | h2
    · simp only [lowSixths,h1,↓reduceIte]; split <;> decide
    · simp [lowSixths,h2,(h.s.full hz).1,(h.s.full hz).2]
  have r' : (4:ℚ) ≤ lowSixths C z x := by exact_mod_cast r
  linarith only [r',(h.s.low hz lo).1,p]

private lemma Local.low_pair (h : Local P x) (hz : z ∈ neighbors M x)
    (p : price P z x < 2/3) (lo : M.IsLowCenter z) (ns : ¬ Simple M x z)
    (da : DX M x a) (db : DX M x b) (za : M.Y.Adj z a) (zb : M.Y.Adj z b)
    (ab : M.Y.Adj a b) : False := by
  apply ns
  intro u hu w hw uw
  by_contra no
  have e (k) (dk : DX M x k) (zk : M.Y.Adj z k) : k = u ∨ k = w :=
    or_iff_not_imp_left.mpr (fun ku => by_contra
      (h.mark hz p lo hu.1 hw.1 hu.2 hw.2 uw no dk zk ku))
  have := e a da za
  have := e b db zb
  grind [Adj.symm]

section
open TwoLayerCompletion TriangleSides

private lemma move (hc : C.IsClosedUnit x) (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart)
    (hd : d ∈ spokes C ℓ x) :
    (C.tri ℓ).map.rot d ∈ spokes C ℓ x ∧
      (C.origLink ℓ x).Adj d.snd ((C.tri ℓ).map.rot d).snd := by
  have hs := (rotStep C hc ℓ d hd).1
  have h := (mem_filter.mp ((fullOrder C hc ℓ).1.symm ▸ hs :
    (C.tri ℓ).map.rot d ∈ corners C ℓ x)).2
  have m := face_link C ℓ _ h.2
  rw [h.1] at m
  have e : (C.facePerm ℓ ((C.tri ℓ).map.rot d)).snd = d.snd := by
    change (C.facePerm ℓ (C.facePerm ℓ d.symm)).snd = d.symm.fst
    have r := (C.tri ℓ).map.rot_fst (C.facePerm ℓ (C.facePerm ℓ d.symm)).symm
    change (C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d.symm))).fst =
      (C.facePerm ℓ (C.facePerm ℓ d.symm)).snd at r
    rw [show C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d.symm)) = d.symm from
      (C.tri ℓ).facePerm_cubed _] at r
    exact r.symm
  rw [e] at m
  exact ⟨hs,m.symm⟩

private lemma walk (hc : C.IsClosedUnit x) (v : M.Vert) (A : M.Vert → Prop)
    (step : ∀ u t, (C.layerGraph i).Adj x u → (C.layerGraph i).Adj x t →
      u ≠ v → t ≠ v → (C.origLink i x).Adj u t → A u → A t)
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
      obtain ⟨hm,hj⟩ := move hc i e ih.1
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

end

private noncomputable abbrev Dbl (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  M.doubles.filter ((C.layerGraph i).Adj x)

private noncomputable abbrev Core (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  (neighbors M x).filter fun w => (C.layerGraph i).Adj x w ∧ ¬ Simple M x w

private noncomputable abbrev Shell (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  univ.filter fun w => (C.layerGraph i).Adj x w ∧ Simple M x w

private lemma core_mem (h : z ∈ Core C x i) :
    z ∈ neighbors M x ∧ (C.layerGraph i).Adj x z ∧ ¬ Simple M x z := mem_filter.mp h

private lemma shell_mem (h : z ∈ Shell C x i) :
    (C.layerGraph i).Adj x z ∧ Simple M x z := (mem_filter.mp h).2

private lemma dbl_mem (h : z ∈ Dbl C x i) :
    DX M x z ∧ (C.layerGraph i).Adj x z :=
  ⟨⟨(mem_filter.mp (mem_filter.mp h).1).2, C.subY _ (mem_filter.mp h).2⟩,(mem_filter.mp h).2⟩

private lemma Local.kind (h : Local P x) (xa : (C.layerGraph i).Adj x a) :
    a ∈ Dbl C x i ∨ a ∈ neighbors M x := by
  by_cases e : M.demand a = 2
  · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,xa⟩)
  have l := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 a).1
  have u : M.demand a ≠ 1 := fun e => h.iso.2 a e (C.subY _ xa)
  have c : 3 ≤ M.demand a := by omega
  exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,c⟩,C.subY _ xa⟩)

private lemma Local.out (h : Local P x) (xa : (C.layerGraph i).Adj x a)
    (n : a ∉ Core C x i) : a ∈ Shell C x i := by
  refine mem_filter.mpr ⟨mem_univ _,xa,?_⟩
  rcases h.kind xa with d|c
  · exact h.double (dbl_mem d).1
  exact by_contra fun ns => n (mem_filter.mpr ⟨c,xa,ns⟩)

private lemma Local.sub (h : Local P x) (i : Fin 2) : Dbl C x i ⊆ Shell C x i :=
  fun _ ha => mem_filter.mpr ⟨mem_univ _,(dbl_mem ha).2,h.double (dbl_mem ha).1⟩

private lemma Local.has_cheap (h : Local P x) : (cheap P x).Nonempty := by
  have := h.s.cheap_card
  have := h.size
  exact card_pos.mp (by omega)

private lemma Local.noncheap (h : Local P x) (hz : z ∈ Core C x i) : 1/2 ≤ price P z x := by
  by_contra! n
  exact (core_mem hz).2.2 (h.s.poor_clique (mem_filter.mpr ⟨(core_mem hz).1,n⟩))

private lemma distinct_layers (ij : i ≠ j) (xa : (C.layerGraph i).Adj x a) :
    ¬ (C.layerGraph j).Adj x a := by
  intro xb
  have d := SimpleGraph.disjoint_left.mp C.layers_disjoint (x := x) (y := a)
  fin_cases i <;> fin_cases j <;> first | exact ij rfl | exact d xa xb | exact d xb xa

private lemma Local.degrees (h : Local P x) (ij : i ≠ j) :
    (Dbl C x i).card + (Dbl C x j).card = 6 ∧
    (Core C x i).card + (Core C x j).card ≤ 3 := by
  have d : Disjoint (Dbl C x i) (Dbl C x j) := disjoint_left.mpr fun _ a b =>
    distinct_layers ij (dbl_mem a).2 (dbl_mem b).2
  have c : Disjoint (Core C x i) (Core C x j) := disjoint_left.mpr fun _ a b =>
    distinct_layers ij (core_mem a).2.1 (core_mem b).2.1
  rw [←card_union_of_disjoint d,←card_union_of_disjoint c]
  constructor
  · have e : Dbl C x i ∪ Dbl C x j = M.doubles.filter (M.Y.Adj x) := by
      ext a
      rw [mem_filter,mem_union]
      constructor
      · rintro (e|e) <;> exact ⟨(mem_filter.mp e).1,(dbl_mem e).1.2⟩
      rintro ⟨ha,xa⟩
      obtain ⟨k,hk⟩ := TriangleSides.layer_of C xa
      have : k = i ∨ k = j := by omega
      rcases this with rfl|rfl
      · exact .inl (mem_filter.mpr ⟨ha,hk⟩)
      · exact .inr (mem_filter.mpr ⟨ha,hk⟩)
    rw [e]
    have n : (M.centers.filter (M.Y.Adj x)).card = 4 := h.size
    have := PoorPairs.double_count h.iso
    have := h.pos
    omega
  · obtain ⟨z,hz⟩ := h.has_cheap
    have sub : Core C x i ∪ Core C x j ⊆ (neighbors M x).erase z := by
      intro a ha
      rcases mem_union.mp ha with e|e <;>
        exact mem_erase.mpr ⟨fun k => (core_mem e).2.2 (k.symm ▸ h.s.poor_clique hz),
          (core_mem e).1⟩
    exact (card_le_card sub).trans (by rw [card_erase_of_mem (mem_filter.mp hz).1,h.size])

private lemma Local.sparse (h : Local P x) (l : (Core C x i).card ≤ 1) :
    M.Y.IsClique (Shell C x i : Set M.Vert) := by
  obtain ⟨r,nr,unique⟩ : ∃ r, r ∉ Shell C x i ∧ ∀ u ∈ Core C x i, u = r := by
    by_cases e : (Core C x i).Nonempty
    · obtain ⟨r,hr⟩ := e
      exact ⟨r,fun h => (core_mem hr).2.2 (shell_mem h).2,
        fun u hu => card_le_one.mp l u hu r hr⟩
    exact ⟨x,fun h => (shell_mem h).1.ne rfl,fun u hu => (e ⟨u,hu⟩).elim⟩
  intro a ha b hb ab
  let A := fun u => a = u ∨ M.Y.Adj a u
  have step (u t) (xu : (C.layerGraph i).Adj x u) (xt : (C.layerGraph i).Adj x t)
      (ur : u ≠ r) (_ : t ≠ r) (ut : M.Y.Adj u t) (p : A u) : A t := by
    rcases p with rfl|au
    · exact .inr ut
    have m := h.out xu (fun e => ur (unique _ e))
    exact or_iff_not_imp_left.mpr ((shell_mem m).2
      ⟨C.subY _ (shell_mem ha).1,au.symm⟩ ⟨C.subY _ xt,ut⟩)
  exact (Five.walk h.s.closed r A step (shell_mem ha).1 (shell_mem hb).1
    (fun e => nr (e ▸ ha)) (fun e => nr (e ▸ hb)) (.inl rfl)).resolve_left ab

private lemma Local.cover (h : Local P x) (l : (Core C x i).card = 2)
    (ht : t ∈ Core C x i) :
    (∀ d ∈ Dbl C x i, M.Y.Adj t d) ∧
    ∃ A B : Finset M.Vert, M.Y.IsClique (A : Set M.Vert) ∧ M.Y.IsClique (B : Set M.Vert) ∧
      Shell C x i ⊆ A ∪ B := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((Core C x i).erase t).card by
    rw [card_erase_of_mem ht,l]; decide)
  have vt := (mem_erase.mp hv).1
  have hv' := (mem_erase.mp hv).2
  have simple (u) (xu : (C.layerGraph i).Adj x u) (ut : u ≠ t) (uv : u ≠ v) :
      u ∈ Shell C x i := by
    apply h.out xu
    intro hu
    exact uv (card_le_one.mp (show ((Core C x i).erase t).card ≤ 1 by
      rw [card_erase_of_mem ht,l]) u (mem_erase.mpr ⟨ut,hu⟩) v hv)
  let A := fun r => (Shell C x i).filter (fun a => r ∈ Shell C x i ∧ (r = a ∨ M.Y.Adj r a))
  have clique (r) : M.Y.IsClique (A r : Set M.Vert) := by
    intro a ha b hb ab
    obtain ⟨sa,sr,rpa⟩ := mem_filter.mp ha
    obtain ⟨sb,_,rpb⟩ := mem_filter.mp hb
    rcases rpa with rfl|ra
    · exact rpb.resolve_left ab
    rcases rpb with rfl|rb
    · exact ra.symm
    exact (shell_mem sr).2 ⟨C.subY _ (shell_mem sa).1,ra⟩ ⟨C.subY _ (shell_mem sb).1,rb⟩ ab
  have xt := (core_mem ht).2.1
  let B := fun w => w = t ∨ ∃ r ∈ flanks C x t, w ∈ A r
  have step (u w) (xu : (C.layerGraph i).Adj x u) (xw : (C.layerGraph i).Adj x w)
      (uv : u ≠ v) (wv : w ≠ v) (uw : (C.origLink i x).Adj u w) (p : B u) : B w := by
    refine or_iff_not_imp_left.mpr fun wt => ?_
    have sw := simple w xw wt wv
    rcases p with rfl | ⟨r,hr,hu⟩
    · exact ⟨w,(flank_mem C _ _ _).mpr ⟨_,uw⟩,mem_filter.mpr ⟨sw,sw,.inl rfl⟩⟩
    obtain ⟨su,sr,rpu⟩ := mem_filter.mp hu
    refine ⟨r,hr,mem_filter.mpr ⟨sw,sr,?_⟩⟩
    have e := (turn_corner C _ _ _ _ uw).1
    rcases rpu with rfl|ru
    · exact .inr e
    exact or_iff_not_imp_left.mpr ((shell_mem su).2
      ⟨C.subY _ (shell_mem sr).1,ru.symm⟩ ⟨C.subY _ xw,e⟩)
  have all (w) (hw : w ∈ Shell C x i) : ∃ r ∈ flanks C x t, w ∈ A r := by
    have wv : w ≠ v := fun e => (core_mem hv').2.2 (e ▸ (shell_mem hw).2)
    have wt : w ≠ t := fun e => (core_mem ht).2.2 (e ▸ (shell_mem hw).2)
    exact (walk h.s.closed v B step xt (shell_mem hw).1 vt.symm wv (.inl rfl)).resolve_left wt
  constructor
  · intro d hd
    obtain ⟨r,hr,rd⟩ := all d (h.sub _ hd)
    have tr := (Five.flank_layer xt hr).2.1
    obtain ⟨_,sr,e⟩ := mem_filter.mp rd
    rcases e with rfl|rd
    · exact tr
    exact (shell_mem sr).2 ⟨C.subY _ xt,tr.symm⟩ ⟨(dbl_mem hd).1.2,rd⟩
      (ne_center (dbl_mem hd).1 (core_mem ht).1).symm
  · obtain ⟨a,b,_,ab⟩ := card_eq_two.mp
      ((flank_card C x t).trans (h.s.full (core_mem ht).1).1)
    refine ⟨A a,A b,clique _,clique _,?_⟩
    intro w hw
    obtain ⟨r,hr,e⟩ := all w hw
    rw [ab,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact mem_union_left _ e
    · exact mem_union_right _ e

private lemma Local.sparse_bound (h : Local P x) (l : (Core C x i).card ≤ 1) :
    (Dbl C x i).card ≤ 3 ∧
    ∀ z ∈ cheap P x, (C.layerGraph i).Adj x z → (Dbl C x i).card ≤ 1 := by
  have cl := h.sparse l
  refine ⟨unit_double_neighbors_clique_le_three M x h.iso.1 _ (fun _ e => (dbl_mem e).1)
    (fun a ha b hb => cl (h.sub i ha) (h.sub i hb)),?_⟩
  intro z hz xz
  have sz : z ∈ Shell C x i := mem_filter.mpr ⟨mem_univ _,xz,h.s.poor_clique hz⟩
  have touch (a) (ha : a ∈ Dbl C x i) : M.Y.Adj z a :=
    cl sz (h.sub _ ha) (ne_center (dbl_mem ha).1 (mem_filter.mp hz).1).symm
  exact card_le_one.mpr (fun a ha b hb =>
    h.cheap_le hz (dbl_mem ha).1 (dbl_mem hb).1 (touch a ha) (touch b hb))

/-- Covering all the doubles and a poor center with three cliques forces
    a double triangle. -/
private lemma Local.triangle (h : Local P x) (ij : i ≠ j)
    (A B L : Finset M.Vert) (clA : M.Y.IsClique (A : Set M.Vert))
    (clB : M.Y.IsClique (B : Set M.Vert)) (clL : M.Y.IsClique (L : Set M.Vert))
    (c : Shell C x i ⊆ A ∪ B) (c' : Shell C x j ⊆ L) :
    ∃ a b d, DX M x a ∧ DX M x b ∧ DX M x d ∧ M.Y.Adj a b ∧ M.Y.Adj a d ∧ b ≠ d := by
  by_contra! no
  let W := M.doubles.filter (M.Y.Adj x)
  have wd (a) (ha : a ∈ W) : DX M x a :=
    ⟨(mem_filter.mp (mem_filter.mp ha).1).2,(mem_filter.mp ha).2⟩
  have size : W.card = 6 := by
    have n : (M.centers.filter (M.Y.Adj x)).card = 4 := h.size
    have := PoorPairs.double_count h.iso
    have := h.pos
    unfold W
    omega
  obtain ⟨z,hz⟩ := h.has_cheap
  have bound (T : Finset M.Vert) (cl : M.Y.IsClique (T : Set M.Vert)) :
      (W ∩ T).card ≤ 2 ∧ (z ∈ T → (W ∩ T).card ≤ 1) := by
    constructor
    · by_contra! n
      obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd⟩ := two_lt_card.mp n
      obtain ⟨wa,ta⟩ := mem_inter.mp ha
      obtain ⟨wb,tb⟩ := mem_inter.mp hb
      obtain ⟨we,td⟩ := mem_inter.mp hd
      exact bd (no a b d (wd a wa) (wd b wb) (wd d we) (cl ta tb ab) (cl ta td ad))
    · intro zt
      have see (a) (ha : a ∈ W ∩ T) : M.Y.Adj z a :=
        cl zt (mem_inter.mp ha).2 (ne_center (wd _ (mem_inter.mp ha).1) (mem_filter.mp hz).1).symm
      exact card_le_one.mpr (fun a ha b hb =>
        h.cheap_le hz (wd _ (mem_inter.mp ha).1) (wd _ (mem_inter.mp hb).1) (see a ha) (see b hb))
  have mem (a) (xa : M.Y.Adj x a) (sa : Simple M x a) : a ∈ A ∪ B ∪ L := by
    obtain ⟨k,hk⟩ := TriangleSides.layer_of C xa
    rcases (show k = i ∨ k = j by omega) with rfl|rfl
    · exact mem_union_left _ (c (mem_filter.mpr ⟨mem_univ _,hk,sa⟩))
    · exact mem_union_right _ (c' (mem_filter.mpr ⟨mem_univ _,hk,sa⟩))
  have sub : W ⊆ W ∩ A ∪ W ∩ B ∪ W ∩ L := by
    intro a ha
    have e := mem a (wd a ha).2 (h.double (wd a ha))
    simpa only [mem_union,mem_inter,ha,true_and] using e
  have := (card_le_card sub).trans (card_union_le ..)
  have := card_union_le (W ∩ A) (W ∩ B)
  have := bound _ clA
  have := bound _ clB
  have := bound _ clL
  have e := mem z (center_neighbor (mem_filter.mp hz).1).2 (h.s.poor_clique hz)
  simp only [mem_union] at e
  rcases e with (e|e)|e
  · have := (bound _ clA).2 e; omega
  · have := (bound _ clB).2 e; omega
  · have := (bound _ clL).2 e; omega

private lemma Local.two_pay (h : Local P x) (ij : i ≠ j)
    (l : (Core C x i).card = 2) (ht : t ∈ Core C x i) : 2/3 ≤ price P t x := by
  obtain ⟨count,sizes⟩ := h.degrees ij
  have opp : (Core C x j).card ≤ 1 := by omega
  have := (h.sparse_bound opp).1
  have n : 3 ≤ (Dbl C x i).card := by omega
  obtain ⟨adj,A,B,clA,clB,c⟩ := h.cover l ht
  obtain ⟨a,ha,b,hb,ab⟩ :
      ∃ a ∈ Dbl C x i, ∃ b ∈ Dbl C x i, M.Y.Adj a b := by
    by_contra! no
    let S := Dbl C x i
    have le (T : Finset M.Vert) (cl : M.Y.IsClique (T : Set M.Vert)) : (S ∩ T).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => by_contra fun ab => ?_
      exact no a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 (cl (mem_inter.mp ha).2 (mem_inter.mp hb).2 ab)
    have sub : S ⊆ S ∩ A ∪ S ∩ B := by
      intro a ha
      have e := c (h.sub i ha)
      simpa only [mem_inter,mem_union,ha,true_and] using e
    have := (card_le_card sub).trans (card_union_le ..)
    have := le _ clA
    have := le _ clB
    change 3 ≤ S.card at n
    omega
  have ta := adj a ha
  have tb := adj b hb
  obtain ⟨da,xa⟩ := (dbl_mem ha).1
  obtain ⟨db,xb⟩ := (dbl_mem hb).1
  obtain ⟨ct,_,ns⟩ := core_mem ht
  obtain ⟨dt,xt⟩ := center_neighbor ct
  by_contra! p
  by_cases hi : 4 ≤ M.demand t
  · obtain ⟨_,d,nc⟩ := h.four_price ct p hi
    obtain ⟨r,s,w,dr,ds,dw,rs,rw,sw⟩ := h.triangle ij A B _ clA clB (h.sparse opp) c Subset.rfl
    have nt := h.noClaw xt d nc dr.1 ds.1 dw.1 dr.2 ds.2 dw.2 rs rw sw
    have pa := h.pair_private xt d nc da db dr.1 xa xb dr.2 ab ta tb nt
    have pb := h.pair_private xt d nc db da dr.1 xb xa dr.2 ab.symm tb ta nt
    exact ab.ne (card_le_one.mp (Nat.le_of_lt_succ nc) a
      (mem_claims.mpr ⟨ta,da,.inl pa⟩) b (mem_claims.mpr ⟨tb,db,.inl pb⟩))
  have low : M.IsLowCenter t := by
    change 3 ≤ M.demand t at dt
    change M.demand t = 3
    omega
  exact h.low_pair ct p low ns ⟨da,xa⟩ ⟨db,xb⟩ ta tb ab

private lemma Local.two (h : Local P x) (ij : i ≠ j) (l : (Core C x i).card = 2) : False := by
  have b := h.s.bonus (Core C x i) (filter_subset _ _)
  have e : ∑ _ ∈ Core C x i, (1/3:ℚ) ≤ ∑ z ∈ Core C x i, (price P z x - 1/3) :=
    sum_le_sum fun _ hz => by linarith only [h.two_pay ij l hz]
  rw [sum_const,l,nsmul_eq_mul] at e
  rw [h.size] at b
  linarith only [b,e]

private lemma Local.weak (h : Local P x) (l : (Core C x i).card = 3) :
    ∃ q ∈ Core C x i, ∀ t ∈ Core C x i, t ≠ q → M.IsLowCenter t ∧ price P t x < 2/3 := by
  have s := h.s.bonus (Core C x i) (filter_subset _ _)
  rw [h.size] at s
  obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd⟩ := two_lt_card.mp
    (show 2 < (Core C x i).card by omega)
  have eq : Core C x i = {a,b,d} := Eq.symm (eq_of_subset_of_card_le
    (by simp only [insert_subset_iff,singleton_subset_iff,ha,hb,hd,and_self])
    (by simp [ab,ad,bd,l]))
  rw [eq,sum_insert (by simp [ab,ad]),sum_pair bd] at s
  have aa := h.noncheap ha
  have bb := h.noncheap hb
  have dd := h.noncheap hd
  have q : ∃ q ∈ Core C x i, ∀ t ∈ Core C x i, t ≠ q → price P t x < 7/12 := by
    by_cases pa : 7/12 ≤ price P a x
    · refine ⟨a,ha,fun t ht ne => ?_⟩
      rw [eq,mem_insert,mem_insert,mem_singleton] at ht
      rcases ht.resolve_left ne with rfl | rfl <;> linarith only [s,pa,bb,dd]
    by_cases pb : 7/12 ≤ price P b x
    · refine ⟨b,hb,fun t ht ne => ?_⟩
      rw [eq,mem_insert,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> first | exact (ne rfl).elim | linarith only [s,pb,aa,dd]
    refine ⟨d,hd,fun t ht ne => ?_⟩
    rw [eq,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> first | exact (ne rfl).elim | linarith only [pa,pb]
  obtain ⟨q,hq,f⟩ := q
  refine ⟨q,hq,fun t ht ne => ?_⟩
  have p := f t ht ne
  have r : price P t x < 2/3 := by linarith
  have hi : ¬ 4 ≤ M.demand t := fun g =>
    p.not_ge (h.four_price (core_mem ht).1 r g).1
  have d : 3 ≤ M.demand t := (center_neighbor (core_mem ht).1).1
  exact ⟨show M.demand t = 3 by omega,r⟩

private lemma Local.only (h : Local P x) (l : (Core C x i).card = 3)
    (hz : z ∈ cheap P x) : (neighbors M x).erase z = Core C x i := by
  refine Eq.symm (eq_of_subset_of_card_le ?_ ?_)
  · intro u hu
    exact mem_erase.mpr ⟨fun e => (core_mem hu).2.2 (e.symm ▸ h.s.poor_clique hz),(core_mem hu).1⟩
  rw [card_erase_of_mem (mem_filter.mp hz).1,l,h.size]

private lemma Local.inside (h : Local P x) (l : (Core C x i).card = 3)
    (hz : z ∈ cheap P x) : (C.layerGraph i).Adj x z := by
  obtain ⟨j,xz⟩ := TriangleSides.layer_of C (center_neighbor (mem_filter.mp hz).1).2
  by_contra n
  have ij : i ≠ j := by rintro rfl; exact n xz
  have ext (w) (hw : w ∈ flanks C x z) : DX M x w ∧ M.Y.Adj z w := by
    obtain ⟨xw,zw,_⟩ := Five.flank_layer xz hw
    rcases h.kind xw with d|c
    · exact ⟨(dbl_mem d).1,zw⟩
    have cn : w ∈ Core C x i := h.only l hz ▸ mem_erase.mpr ⟨zw.ne',c⟩
    exact (distinct_layers ij (core_mem cn).2.1 xw).elim
  have size := (flank_card C x z).trans (h.s.full (mem_filter.mp hz).1).1
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (flanks C x z).card by omega)
  exact ne (h.cheap_le hz (ext a ha).1 (ext b hb).1 (ext a ha).2 (ext b hb).2)

/-- Delete the possible high offer. Each simple vertex must see one of
    the remaining low centers, since its neighbors otherwise propagate
    along the entire remaining path. -/
private lemma Local.weak_touch (h : Local P x) (l : (Core C x i).card = 3)
    (sw : w ∈ Shell C x i) :
    ∃ t ∈ Core C x i, M.IsLowCenter t ∧ price P t x < 2/3 ∧ M.Y.Adj t w := by
  obtain ⟨q,hq,low⟩ := h.weak l
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((Core C x i).erase q).card by
    rw [card_erase_of_mem hq,l]; decide)
  obtain ⟨bq,hb⟩ := mem_erase.mp hb
  obtain ⟨xw,s⟩ := shell_mem sw
  have ne (u) (hu : u ∈ Core C x i) : u ≠ w := fun e => (core_mem hu).2.2 (e.symm ▸ s)
  by_contra! no
  let A := fun u => u = w ∨ M.Y.Adj u w
  have step (u t) (xu : (C.layerGraph i).Adj x u) (xt : (C.layerGraph i).Adj x t)
      (uq : u ≠ q) (_ : t ≠ q) (ut : M.Y.Adj u t) (p : A u) : A t := by
    rcases p with rfl|uw
    · exact .inr ut.symm
    have su := h.out xu (fun hu => no u hu (low u hu uq).1 (low u hu uq).2 uw)
    exact or_iff_not_imp_left.mpr ((shell_mem su).2 ⟨C.subY _ xt,ut⟩ ⟨C.subY _ xw,uw⟩)
  have e := Five.walk h.s.closed q A step xw (core_mem hb).2.1 (ne q hq).symm bq (.inl rfl)
  exact no b hb (low b hb bq).1 (low b hb bq).2 (e.resolve_left (ne b hb))

private lemma Local.independent (h : Local P x) (l : (Core C x i).card = 3)
    (ha : a ∈ Dbl C x i) (hb : b ∈ Dbl C x i) : ¬ M.Y.Adj a b := by
  intro ab
  obtain ⟨t,ht,lo,p,ta⟩ := h.weak_touch l (h.sub i ha)
  obtain ⟨ct,xt,ns⟩ := core_mem ht
  have da := (dbl_mem ha).1
  have db := (dbl_mem hb).1
  have tb := h.double da ⟨C.subY _ xt,ta.symm⟩ ⟨db.2,ab⟩ (ne_center db ct).symm
  exact h.low_pair ct p lo ns da db ta tb ab

private lemma Local.few (h : Local P x) (hz : z ∈ cheap P x)
    (ht : t ∈ Core C x i) (lo : M.IsLowCenter t) (p : price P t x < 2/3)
    (tz : M.Y.Adj t z) :
    ((Dbl C x i).filter (M.Y.Adj t)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ta⟩ := mem_filter.mp ha
  obtain ⟨hb,tb⟩ := mem_filter.mp hb
  have da := (dbl_mem ha).1
  have db := (dbl_mem hb).1
  have cz := (mem_filter.mp hz).1
  have xz := (center_neighbor cz).2
  by_contra ne
  have za : M.Y.Adj z a := by_contra fun no =>
    h.mark (core_mem ht).1 p lo xz da.2 tz ta (ne_center da cz).symm no db tb
      (ne_center db cz) (Ne.symm ne)
  have zb : M.Y.Adj z b := by_contra fun no =>
    h.mark (core_mem ht).1 p lo xz db.2 tz tb (ne_center db cz).symm no da ta
      (ne_center da cz) ne
  exact ne (h.cheap_le hz da db za zb)

private lemma Local.three (h : Local P x) (ij : i ≠ j) (l : (Core C x i).card = 3) :
    False := by
  obtain ⟨z,hz⟩ := h.has_cheap
  have xz := h.inside l hz
  have sz : z ∈ Shell C x i := mem_filter.mpr ⟨mem_univ _,xz,h.s.poor_clique hz⟩
  obtain ⟨t,ht,lo,p,tz⟩ := h.weak_touch l sz
  obtain ⟨count,sizes⟩ := h.degrees ij
  have := (h.sparse_bound (i := j) (by omega)).1
  have := h.few hz ht lo p tz
  let W := (Dbl C x i).filter (fun w => ¬ M.Y.Adj t w)
  have lw : 1 < W.card := by
    have c := card_filter_add_card_filter_not (s := Dbl C x i) (M.Y.Adj t)
    unfold W
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp lw
  obtain ⟨u,v,uv,e⟩ := card_eq_two.mp
    (show ((Core C x i).erase t).card = 2 by rw [card_erase_of_mem ht,l])
  have um : u ∈ (Core C x i).erase t := by rw [e]; simp
  have vm : v ∈ (Core C x i).erase t := by rw [e]; simp
  have uc := (mem_erase.mp um).2
  have xu := (core_mem uc).2.1
  have bound (w) (hw : w ∈ W) : flanks C x w = {u,v} := by
    obtain ⟨dw,tw⟩ := mem_filter.mp hw
    have xw := (dbl_mem dw).2
    have sub : flanks C x w ⊆ (Core C x i).erase t := by
      intro r hr
      obtain ⟨xr,wr,_⟩ := Five.flank_layer xw hr
      have nz : r ≠ z := by
        rintro rfl
        exact tw (h.s.poor_clique hz ⟨C.subY _ (core_mem ht).2.1,tz.symm⟩
          ⟨(dbl_mem dw).1.2,wr.symm⟩ (ne_center (dbl_mem dw).1 (core_mem ht).1).symm)
      refine mem_erase.mpr ⟨fun k => tw (k ▸ wr.symm),?_⟩
      rw [← h.only l hz]
      exact mem_erase.mpr ⟨nz,(h.kind xr).resolve_left fun d => h.independent l dw d wr⟩
    rw [e] at sub
    exact eq_of_subset_of_card_le sub (by
      rw [card_pair uv,flank_card,full_spoke h.s.closed (C.subY _ xw)])
  have reach (w) (hw : w ∈ W) : w ∈ flanks C x u := by
    have wu : u ∈ flanks C x w := by rw [bound w hw]; simp
    exact (Five.flank_layer (dbl_mem (mem_filter.mp hw).1).2 wu).2.2
  have fu : flanks C x u = {a,b} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset (reach a ha) (singleton_subset_iff.mpr (reach b hb)))
    (by rw [flank_card,full_spoke h.s.closed (C.subY _ xu),card_pair ab]))
  let A := fun w => w = u ∨ w ∈ W
  have step (w r) (_ : (C.layerGraph i).Adj x w) (_ : (C.layerGraph i).Adj x r)
      (_ : w ≠ v) (rv : r ≠ v) (wr : (C.origLink i x).Adj w r) (pw : A w) : A r := by
    have f := (flank_mem C x w r).mpr ⟨i,wr⟩
    rcases pw with e | hw
    · rw [e,fu,mem_insert,mem_singleton] at f
      exact .inr (f.elim (fun k => k.symm ▸ ha) (fun k => k.symm ▸ hb))
    rw [bound w hw,mem_insert,mem_singleton] at f
    exact .inl (f.resolve_right rv)
  have e := walk h.s.closed v A step xu (core_mem ht).2.1 uv
    (mem_erase.mp vm).1.symm (.inl rfl)
  have et : t ∈ W := e.resolve_left (mem_erase.mp um).1.symm
  exact ne_center (dbl_mem (mem_filter.mp et).1).1 (core_mem ht).1 rfl

private lemma Local.done (h : Local P x) : False := by
  have small (i j : Fin 2) (ij : i ≠ j) : (Core C x i).card ≤ 1 := by
    have := (h.degrees ij).2
    have two : (Core C x i).card ≠ 2 := h.two ij
    have three : (Core C x i).card ≠ 3 := h.three ij
    omega
  have a := h.sparse_bound (small 0 1 (by decide))
  have b := h.sparse_bound (small 1 0 (by decide))
  have := (h.degrees (i := 0) (j := 1) (by decide)).1
  obtain ⟨z,hz⟩ := h.has_cheap
  have xz := (center_neighbor (mem_filter.mp hz).1).2
  rw [← C.layers_sup,sup_adj] at xz
  rcases xz with e | e
  · have := a.2 z hz e
    omega
  · have := b.2 z hz e
    omega

end FourOne

/-- A locally minimal isolated four-center owner at load one is covered
    in both the split and concentrated link configurations. -/
theorem Short.four_one (s : Short P x) (n : (neighbors M x).card = 4)
    (m : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y) (g : M.load x = 1) : False :=
  FourOne.Local.done ⟨s,n,m,g⟩

end EarthMoon.OwnerAccounts
