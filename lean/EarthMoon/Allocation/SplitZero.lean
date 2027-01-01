import EarthMoon.Allocation.SharedRuns

/-!
# Unloaded split triples with short double runs
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x a b t v z u w r s c d y : M.Vert} {i j : Fin 2} {A B K L : Finset M.Vert}

namespace SplitZero

private lemma Case.split (h : Case P x 3)
    (both : ∀ i, ∃ z ∈ M.centers, (C.layerGraph i).Adj x z) :
    ∃ i j : Fin 2, i ≠ j ∧ (ctr C x i).card = 1 ∧ (ctr C x j).card = 2 ∧
      (dbl C x i).card + (dbl C x j).card  = 8 := by
  have pos (i) : 0 < (ctr C x i).card := by
    obtain ⟨z,hz,e⟩ := both i
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,e⟩⟩
  have n : (ctr C x 0).card + (ctr C x 1).card = 3 := (split_count C x M.centers).trans h.n
  have d : (dbl C x 0).card + (dbl C x 1).card  = 8 := by
    refine (split_count C x M.doubles).trans ?_
    have f := PoorPairs.double_count h.s.iso
    rw [h.g,show (M.centers.filter (M.Y.Adj x)).card = 3 from h.n] at f
    omega
  have := pos 0
  have := pos 1
  by_cases e : (ctr C x 0).card = 1
  · exact ⟨0,1,by decide,e,by omega,d⟩
  exact ⟨1,0,by decide,by omega,by omega,by omega⟩

private structure Layout (C : TwoLayerCompletion M) (x v z t : M.Vert)
    (K A B : Finset M.Vert) : Prop where
  hv : v ∈ neighbors M x
  hz : z ∈ neighbors M x
  ht : t ∈ neighbors M x
  vz : v ≠ z
  vt : v ≠ t
  zt : z ≠ t
  runK : Run C x v v K
  runA : Run C x z t A
  runB : Run C x z t B
  k : 2 ≤ K.card ∧ K.card ≤ 3
  a : A.card = 3
  b : 2 ≤ B.card ∧ B.card ≤ 3
  total : 5 ≤ K.card + B.card
  ka : 5 ≤ (K ∪ A).card
  kb : 5 ≤ (K ∪ B).card
  ab : 5 ≤ (A ∪ B).card

private lemma Case.layout (h : Case P x 3)
    (both : ∀ i, ∃ z ∈ M.centers, (C.layerGraph i).Adj x z) :
    ∃ v z t K A B, Layout C x v z t K A B := by
  obtain ⟨i,j,ne,one,two,sum⟩ := h.split both
  obtain ⟨v,hv⟩ := card_eq_one.mp one
  obtain ⟨z,t,zt,pair⟩ := card_eq_two.mp two
  have iv : v ∈ ctr C x i := by simp [hv]
  have jz : z ∈ ctr C x j := by simp [pair]
  have jt : t ∈ ctr C x j := by simp [pair]
  have vz : v ≠ z := by
    rintro rfl
    exact diff ne (mem_filter.mp iv).2 (mem_filter.mp jz).2
  have vt : v ≠ t := by
    rintro rfl
    exact diff ne (mem_filter.mp iv).2 (mem_filter.mp jt).2
  obtain ⟨r,fr⟩ := card_pos.mp (show 0 < (flanks C x v).card by
    rw [flank_card,(h.s.full (cmem iv)).1]
    decide)
  obtain ⟨K,subK,k,hr,sk,rk⟩ := h.trace iv iv (by simp [hv]) fr
  have le : (dbl C x i).card ≤ K.card := by
    apply card_le_card
    intro u hu
    refine walk h.s.closed v (fun w => w ∈ K) ?_
      (Five.flank_layer (mem_filter.mp iv).2 fr).1 (mem_filter.mp hu).2
      (flank_info fr).1.ne' (ne_center (dmem hu) (cmem iv)).symm
      (hr.resolve_left (flank_info fr).1.ne')
    exact fun _ _ _ _ _ nv f b => ((sk _ b _ f).resolve_left nv).resolve_left nv
  obtain ⟨a,b,_,fa⟩ := card_eq_two.mp
    ((flank_card C x z).trans (h.s.full (cmem jz)).1)
  have all : ∀ u ∈ ctr C x j, u = z ∨ u = t := by simp [pair]
  obtain ⟨A,subA,ca,ha,sa,ra⟩ := h.trace jz jt all (show a ∈ flanks C x z by simp [fa])
  obtain ⟨B,subB,cb,hb,sb,rb⟩ := h.trace jz jt all (show b ∈ flanks C x z by simp [fa])
  have ge : (dbl C x j).card ≤ (A ∪ B).card := by
    apply card_le_card
    intro u hu
    suffices u = z ∨ u ∈ A ∪ B from this.resolve_left (ne_center (dmem hu) (cmem jz)).symm
    refine walk h.s.closed t (fun w => w = z ∨ w ∈ A ∪ B) ?_
      (mem_filter.mp jz).2 (mem_filter.mp hu).2 zt (ne_center (dmem hu) (cmem jt)).symm (.inl rfl)
    intro d w _ _ _ wt f l
    rcases l with rfl|l
    · rw [fa,mem_insert,mem_singleton] at f
      rcases f with rfl|rfl
      · exact .inr (mem_union_left _ (ha.resolve_left wt))
      · exact .inr (mem_union_right _ (hb.resolve_left wt))
    rcases mem_union.mp l with e|e
    · exact (sa _ e _ f).imp_right (fun k => mem_union_left _ (k.resolve_left wt))
    · exact (sb _ e _ f).imp_right (fun k => mem_union_right _ (k.resolve_left wt))
  have := card_union_le A B
  have dis : Disjoint (dbl C x i) (dbl C x j) :=
    Finset.disjoint_left.mpr fun _ l r => diff ne (mem_filter.mp l).2 (mem_filter.mp r).2
  have ka := card_union_of_disjoint (dis.mono subK subA)
  have kb := card_union_of_disjoint (dis.mono subK subB)
  by_cases e : A.card = 3
  · exact ⟨v,z,t,K,A,B,cmem iv,cmem jz,cmem jt,vz,vt,zt,rk (by omega),ra (by omega),
      rb (by omega),⟨by omega,k⟩,e,⟨by omega,cb⟩,by omega,by omega,by omega,by omega⟩
  · exact ⟨v,z,t,K,B,A,cmem iv,cmem jz,cmem jt,vz,vt,zt,rk (by omega),rb (by omega),
      ra (by omega),⟨by omega,k⟩,by omega,⟨by omega,ca⟩,by omega,by omega,by omega,
      by rw [union_comm]; omega⟩

open Owners
private lemma Case.pay (h : Case P x 3) (hv : v ∈ neighbors M x) (hz : z ∈ neighbors M x)
    (ht : t ∈ neighbors M x) (vz : v ≠ z) (vt : v ≠ t) (zt : z ≠ t) :
    (∑ u ∈ neighbors M x, price P u x) = price P v x + price P z x + price P t x := by
  have eq : ({v,z,t} : Finset M.Vert) = neighbors M x := by
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff,hv,hz,ht]) ?_
    rw [h.n,card_insert_of_notMem (by simp [vz,vt]),card_pair zt]
  rw [← eq,sum_insert (by simp [vz,vt]),sum_pair zt,add_assoc]

private lemma sparse (hx : M.IsUnitVert x) (xz : M.Y.Adj x z) (lo : M.IsLowCenter z)
    (ha : a ∈ outside M x) (hb : b ∈ outside M x)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b) (ne : a ≠ b) (na : ¬ M.Y.Adj a b)
    (A : Finset M.Vert)
    (hA : ∀ u ∈ A, M.IsDoubleVert u ∧ M.Y.Adj x u ∧ M.Y.Adj z u ∧ u ≠ a ∧ u ≠ b) :
    M.unitDeg z = 1 ∨ M.unitDeg z + A.card ≤ 3 := by
  obtain ⟨xa,ua⟩ := out.mp ha
  obtain ⟨xb,ub⟩ := out.mp hb
  obtain ⟨_,k⟩ := (attached_leaf_zero_charge_and_low_common_pair M).2 x z a b hx lo
    xz ua ub ne na xa xb za zb
  rcases k with h|h
  · right
    let U := (NFinset M.Y z ∩ M.units).erase x
    have ux : x ∈ NFinset M.Y z ∩ M.units :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have unit (u) (hu : u ∈ U) : M.IsUnitVert u :=
      (mem_filter.mp (mem_inter.mp (mem_erase.mp hu).2).2).2
    have dis : Disjoint U A := disjoint_left.mpr fun u hu hv =>
      nonunit (hA u hv).1 (unit u hu)
    have bound : (U ∪ A).card ≤ 2 := by
      refine (card_le_card ?_).trans h
      intro u hu
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hu with h|h
      · have au : u ≠ a := fun e => ua (e ▸ unit u h)
        have bu : u ≠ b := fun e => ub (e ▸ unit u h)
        exact ⟨by simp [au,bu,(mem_erase.mp h).1],.inl ⟨unit u h,
          (mem_neighborFinset _ _ _).mp (mem_inter.mp (mem_erase.mp h).2).1⟩⟩
      obtain ⟨d,e,g,au,bu⟩ := hA u h
      exact ⟨by simp [au,bu,e.ne'],.inr ⟨d,g,e⟩⟩
    rw [card_union_of_disjoint dis] at bound
    unfold U at bound
    rw [card_erase_of_mem ux] at bound
    unfold LoadedMinFailure.unitDeg
    omega
  · exact .inl h.2.1

private lemma Case.triangle (h : Case P x 3) (hz : z ∈ neighbors M x)
    (ra : Run C x z t A) (rb : Run C x z t B) (n : A.card = 3)
    (cl : M.Y.IsClique (A : Set M.Vert)) (big : 5 ≤ (A ∪ B).card)
    (all : ∀ u ∈ B, M.Y.Adj z u) : 1 ≤ price P z x := by
  obtain ⟨dz,xz⟩ := center_neighbor hz
  obtain ⟨full,_,ex⟩ := double_triangle_spokes_exclusive_le_four M x z h.s.iso.1
    dz xz A n ra.sub cl ra.ends.1
  by_cases lo : M.IsLowCenter z
  · obtain ⟨a,ha,za⟩ := ra.ends.1
    obtain ⟨b,hb,zb⟩ := rb.ends.1
    obtain ⟨dj,miss⟩ := ra.sep rb h.s.iso.1 big
    have ne : a ≠ b := fun g => Finset.disjoint_left.mp dj ha (g.symm ▸ hb)
    have da := ra.sub a ha
    have db := rb.sub b hb
    have m := sparse h.s.iso.1 xz lo (out.mpr ⟨da.2,nonunit da.1⟩)
      (out.mpr ⟨db.2,nonunit db.1⟩) za zb ne (miss _ ha _ hb) ((A ∪ B) \ {a,b}) (by
        intro u hu
        obtain ⟨e,g⟩ := mem_sdiff.mp hu
        simp only [mem_insert,mem_singleton,not_or] at g
        rcases mem_union.mp e with p|p
        · exact ⟨(ra.sub _ p).1,(ra.sub _ p).2,full _ p,g⟩
        · exact ⟨(rb.sub _ p).1,(rb.sub _ p).2,all _ p,g⟩)
    have le := le_card_sdiff ({a,b} : Finset M.Vert) (A ∪ B)
    rw [card_pair ne] at le
    have ux : x ∈ NFinset M.Y z ∩ M.units := mem_inter.mpr
      ⟨(mem_neighborFinset _ _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,h.s.iso.1⟩⟩
    have l : 0 < M.unitDeg z := card_pos.mpr ⟨_,ux⟩
    have one : M.unitDeg z = 1 := by omega
    have b := (h.s.low hz lo).1
    simp only [lowSixths,one,↓reduceIte] at b
    split at b <;> norm_num at b <;> linarith only [b]
  change M.demand z ≠ 3 at lo
  change 3 ≤ M.demand z at dz
  obtain ⟨p,q⟩ := high_price P x z (by omega)
  by_cases hi : M.demand z ≤ 4
  · have v := whole_halves C h.s.iso.1 xz A
      (fun i hi' => ⟨(ra.sub i hi').1,full _ hi',.inr ⟨xz.symm,ex hi _ hi'⟩⟩)
    rw [n] at v
    have b : (8:ℚ) ≤ centerHalves C z x := by exact_mod_cast v
    linarith only [b,p]
  have priv := double_triangle_two_private_members M x h.s.iso A n ra.sub cl (by
    let H := M.doubles.filter (M.Y.Adj x)
    have plus := PoorPairs.double_count h.s.iso
    rw [h.g,show (M.centers.filter (M.Y.Adj x)).card = 3 from h.n] at plus
    have size : 5 ≤ (H \ A).card := by refine le_trans ?_ (le_card_sdiff A H); unfold H; omega
    have sub (w) (hw : w ∈ H \ A) : DX M x w :=
      ⟨(mem_filter.mp (mem_filter.mp (mem_sdiff.mp hw).1).1).2,(mem_filter.mp (mem_sdiff.mp hw).1).2⟩
    by_contra! e
    have bound := unit_double_neighbors_clique_le_three M x h.s.iso.1 _ sub
      (fun i hi j hj ij => e i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 ij
        (sub i hi).2 (sub j hj).2)
    omega)
  have u := whole_halves C h.s.iso.1 xz (A.filter (fun i => M.IsPrivateTo i x)) (fun i hi =>
    ⟨(ra.sub i (mem_filter.mp hi).1).1,full i (mem_filter.mp hi).1,.inl (mem_filter.mp hi).2⟩)
  have b : (6:ℚ) ≤ centerHalves C z x := by
    exact_mod_cast (show 6 ≤ centerHalves C z x by omega)
  linarith only [b,q (by omega)]

variable {R : ProperChargedRestriction M}

private lemma Leftover.edge_private (l : Leftover M x d r s R) (e : Trial M x d r s)
    (h : Case P x 3) {a b : R.FVert} (da : DX M x a.val) (db : DX M x b.val)
    (ab : R.F.Adj a b) (ua : R.IsCUnit a) (ub : R.IsCUnit b) (ra : M.Y.Adj r a.val) :
    M.IsPrivateTo a.val x := by
  intro y dy
  refine ⟨fun ay => ?_,by rintro rfl; exact da.2.symm⟩
  by_contra yx
  have ny := h.s.iso.2 y dy
  have my := (l.mem y).mpr ⟨yx,fun g => ny (g.symm ▸ e.dx.2),fun g => ny (g.symm ▸ e.xr),
    fun g => ny (g.symm ▸ e.xs)⟩
  let Y : R.FVert := ⟨y,my⟩
  have uy : R.IsCUnit Y := by
    have p : 1 ≤ R.cDemand Y := R.pos_demands _
    unfold ProperChargedRestriction.IsCUnit
    rw [l.dem,show M.demand Y.val = 1 from dy] at p ⊢
    omega
  have miss := PoorPairs.missing h.s.iso.1 dy (Ne.symm yx) ny db.1 da.1 db.2 da.2 ay.symm
    (show M.Y.Adj a.val b.val from ab).symm
  have yb : Y ≠ b := fun g => ny ((show y = b.val from congrArg Subtype.val g).symm ▸ db.2)
  have path : IsInducedPath R.F [Y,a,b] := pathThree (a := Y) (b := a) (c := b)
    (show R.F.Adj Y a from ay.symm) ab yb miss
  have z := ((three_unit_path_charge_thresholds M R (by have := l.size; omega)
    Y a b uy ua ub path).1 (by have := l.hh; omega)).2.1
  rw [l.q] at z
  unfold bit at z
  rw [ite_eq_left ra] at z
  omega

private lemma Case.charged (h : Case P x 3) (e : Trial M x d z s)
    (ht : t ∈ neighbors M x) (dt : ¬ M.Y.Adj d t)
    (da : DX M x a) (db : DX M x b) (ab : M.Y.Adj a b)
    (ad : a ≠ d) (bd : b ≠ d) (nda : ¬ M.Y.Adj d a) (ndb : ¬ M.Y.Adj d b)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b)
    (ta : M.Y.Adj t a) (tb : M.Y.Adj t b) (zt : z ≠ t) (ts : t ≠ s) :
    M.IsPrivateTo a x ∧ (3/4 ≤ price P t x ∨
    ∃ L : Finset M.Vert, 4 ≤ L.card ∧ ∀ u ∈ L, M.IsCenterVert u ∧ u ≠ z ∧ u ≠ t ∧ M.Y.Adj a u) := by
  obtain ⟨R,l⟩ := e.delete h
  obtain ⟨ma,ua⟩ := l.retained e da ad nda
  obtain ⟨mb,ub⟩ := l.retained e db bd ndb
  let U : R.FVert := ⟨a,ma⟩
  let W : R.FVert := ⟨b,mb⟩
  have pa := l.edge_private e h (a := U) (b := W) da db ab ua ub za
  have pb := l.edge_private e h (a := W) (b := U) db da ab.symm ub ua zb
  refine ⟨pa,?_⟩
  by_cases high : 4 ≤ M.demand t
  · exact .inl (h.high_pair ht high da db pa pb ta tb ab.ne)
  right
  obtain ⟨demand,xt⟩ := center_neighbor ht
  change 3 ≤ M.demand t at demand
  let T : R.FVert := ⟨t,(l.mem t).mpr ⟨xt.ne',ne_center e.dx ht,zt.symm,ts⟩⟩
  have low : R.IsCDouble T := by
    unfold ProperChargedRestriction.IsCDouble
    rw [l.dem,show T.val = t from rfl]
    simp only [bit,xt,dt,↓reduceIte]
    omega
  have pos : 1 ≤ R.charge U := by
    rw [l.q,show U.val = a from rfl]
    unfold bit
    rw [ite_eq_left za]
    omega
  obtain ⟨S,_,_,inside,n⟩ := (charged_unit_edge_four_active_neighbors M R l.size).2.1
    l.hh U W T ua ub low ab ta.symm tb.symm pos
  let B := S.filter (fun u => M.IsCenterVert u.val)
  refine ⟨B.image Subtype.val,by rw [card_image_of_injective _ Subtype.val_injective]; exact n,?_⟩
  intro u hu
  obtain ⟨u,hb,rfl⟩ := mem_image.mp hu
  obtain ⟨su,cu⟩ := mem_filter.mp hb
  exact ⟨cu,((l.mem _).mp u.property).2.2.1,fun g => (inside u su).2.2.1 (Subtype.ext g),
    (inside u su).2.2.2⟩

private lemma Layout.profit (l : Layout C x v z t K A B) (h : Case P x 3) :
    1/2 ≤ price P z x ∧ 1/2 ≤ price P t x ∧
    4/3 ≤ (∑ u ∈ neighbors M x, price P u x) := by
  have pz := h.half l.hz l.runA l.runB l.ab
  have pt := h.half l.ht l.runA.rev l.runB.rev l.ab
  refine ⟨pz,pt,?_⟩
  rw [h.pay l.hv l.hz l.ht l.vz l.vt l.zt]
  linarith only [pz,pt,h.s.third l.hv]

private lemma Layout.constraints (l : Layout C x v z t K A B) (h : Case P x 3) :
    (∀ b ∈ B, M.Y.Adj z b) ∧ (∀ b ∈ B, M.Y.Adj t b) ∧
    ¬ M.Y.IsClique (A : Set M.Vert) ∧ B.card = 2 ∧ K.card = 3 := by
  have pay := (l.profit h).2.2
  have bz := h.full pay l.hz l.runB l.runA l.a (by rw [union_comm]; exact l.ab)
  have bt := h.full pay l.ht l.runB.rev l.runA.rev l.a (by rw [union_comm]; exact l.ab)
  have lt := h.direct
  rw [h.pay l.hv l.hz l.ht l.vz l.vt l.zt] at lt
  have pv := h.s.third l.hv
  have nc : ¬ M.Y.IsClique (A : Set M.Vert) := by
    intro cl
    have pz := h.triangle l.hz l.runA l.runB l.a cl l.ab bz
    have pt := h.triangle l.ht l.runA.rev l.runB.rev l.a cl l.ab bt
    linarith only [lt,pv,pz,pt]
  have nb : B.card ≠ 3 := by
    intro b
    obtain ⟨r,s,sb⟩ := h.protect pay l.runA l.runB l.a b l.ab nc
    have pz := h.safe_full l.hz l.runB b sb bz
    have pt := h.safe_full l.ht l.runB b sb bt
    linarith only [lt,pv,pz,pt]
  have := l.b
  have := l.k
  have := l.total
  exact ⟨bz,bt,nc,by omega,by omega⟩

/-- The lone center can use both ends of its private run. An additional
private contact at this center already pays for the owner. -/
private lemma Layout.lone (l : Layout C x v z t K A B) (h : Case P x 3)
    (k : K.card = 3) (sa : Safe M x r s K) :
    3/4 ≤ price P v x ∧ ¬ M.Y.IsClique (K : Set M.Vert) ∧
    ∀ a, DX M x a → a ∉ K → M.IsPrivateTo a x → ¬ M.Y.Adj v a := by
  obtain ⟨pz,pt,_⟩ := l.profit h
  have lt := h.direct
  rw [h.pay l.hv l.hz l.ht l.vz l.vt l.zt] at lt
  obtain ⟨a,b,c,eq,ac,fa,fc,_,_⟩ := l.runK.triple k
  have ha : a ∈ K := by simp [eq]
  have hc : c ∈ K := by simp [eq]
  have va := (flank_info fa).1
  have vc := (flank_info fc).1
  obtain ⟨high,pv⟩ := h.safe_price l.hv l.runK sa a ha va c hc vc ac
  refine ⟨pv,?_,?_⟩
  · intro cl
    obtain ⟨cv,xv⟩ := center_neighbor l.hv
    have all := (double_triangle_spokes_exclusive_le_four M x v h.s.iso.1 cv xv
      K k l.runK.sub cl l.runK.ends.1).1
    have := h.safe_full l.hv l.runK k sa all
    linarith only [this,lt,pz,pt]
  intro y dy ny py vy
  have ya : y ≠ a := fun e => ny (e.symm ▸ ha)
  have yc : y ≠ c := fun e => ny (e.symm ▸ hc)
  have p := whole_halves C h.s.iso.1 (center_neighbor l.hv).2 {y,a,c} (by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨dy.1,vy,.inl py⟩
    · exact ⟨(l.runK.sub _ ha).1,va,.inl (sa.priv _ ha)⟩
    · exact ⟨(l.runK.sub _ hc).1,vc,.inl (sa.priv _ hc)⟩)
  rw [card_insert_of_notMem (by simp [ya,yc]),card_pair ac] at p
  have q : (8:ℚ) ≤ centerHalves C v x := by exact_mod_cast p
  linarith only [lt,pz,pt,q,(high_price P x v high).1]

set_option maxHeartbeats 700000 in
/-- When the two long runs are induced paths, both are private by testing
the middle of the other path. A test on the first double then gives a
charged edge on the two remaining doubles. -/
private lemma Layout.impossible (l : Layout C x v z t K A B) (h : Case P x 3) : False := by
  obtain ⟨pz,pt,pay⟩ := l.profit h
  obtain ⟨bz,bt,nc,b,k⟩ := l.constraints h
  obtain ⟨r,s,sk⟩ := h.protect pay l.runA l.runK l.a k (by rw [union_comm]; exact l.ka) nc
  obtain ⟨pv,nk,none⟩ := l.lone h k sk
  obtain ⟨r',s',sa⟩ := h.protect pay l.runK l.runA k l.a l.ka nk
  have lt := h.direct
  have eq := h.pay l.hv l.hz l.ht l.vz l.vt l.zt
  rw [eq] at lt
  obtain ⟨a,d,c,ae,f,g,trial⟩ := l.runA.test l.a nc
  have ha : a ∈ A := by simp [ae]
  have hd : d ∈ A := by simp [ae]
  have hc : c ∈ A := by simp [ae]
  have za := (flank_info f).1
  have tc := (flank_info g).1
  have zd : ¬ M.Y.Adj z d := by
    intro zd
    have p := (h.safe_price l.hz l.runA sa a ha za d hd zd trial.dr.ne').2
    linarith only [lt,pv,p,pt]
  have ta : ¬ M.Y.Adj t a := by
    intro ta
    have p := (h.safe_price l.ht l.runA sa a ha ta c hc tc trial.rs).2
    linarith only [lt,pv,p,pz]
  have e : Trial M x a z d := ⟨l.runA.sub _ ha,(center_neighbor l.hz).2,trial.dx.2,
    za.symm,trial.dr.symm,ne_center trial.dx l.hz,zd⟩
  obtain ⟨u,w,be,_,_,uw⟩ := l.runB.pair b
  have hu : u ∈ B := by simp [be]
  have hw : w ∈ B := by simp [be]
  obtain ⟨dj,miss⟩ := l.runA.sep l.runB h.s.iso.1 l.ab
  have nd : a ∉ B := Finset.disjoint_left.mp dj ha
  have du := l.runB.sub _ hu
  have dw := l.runB.sub _ hw
  obtain ⟨pu,p|⟨L,n,each⟩⟩ := h.charged e l.ht (mt Adj.symm ta) du dw uw
    (fun k => nd (k ▸ hu)) (fun k => nd (k ▸ hw)) (miss a ha u hu) (miss a ha w hw)
    (bz _ hu) (bz _ hw) (bt _ hu) (bt _ hw) l.zt (ne_center trial.dx l.ht)
  · linarith only [lt,p,pz,pv]
  have vu := none u du (Finset.disjoint_right.mp
    (l.runK.sep l.runB h.s.iso.1 l.kb).1 hu) pu
  have ex := h.exterior L (by
    intro y hy
    obtain ⟨cy,yz,yt,uy⟩ := each _ hy
    refine ⟨cy,fun xy => ?_,u,du.1,pu,uy⟩
    have sub : ({v,z,t} : Finset M.Vert) = neighbors M x := by
      refine eq_of_subset_of_card_le (by simp [insert_subset_iff,l.hv,l.hz,l.ht]) ?_
      rw [h.n,card_insert_of_notMem (by simp [l.vz,l.vt]),card_pair l.zt]
    have mem : y ∈ neighbors M x := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cy⟩,xy⟩
    simp only [← sub,mem_insert,mem_singleton,yz,yt,or_false] at mem
    exact vu (mem ▸ uy.symm))
  rw [eq] at ex
  have sz : (4:ℚ) ≤ L.card := by exact_mod_cast n
  linarith only [ex,sz,pv,pz,pt]

end SplitZero

lemma Short.three_split_zero (s : Short P x) (n : (neighbors M x).card = 3)
    (g : M.load x = 0) (both : ∀ i, ∃ z ∈ M.centers, (C.layerGraph i).Adj x z)
    (no4 : ∀ i, ∀ a b c d, [a,b,c,d].Nodup →
      (∀ w ∈ [a,b,c,d], DX M x w ∧ (C.layerGraph i).Adj x w) →
      b ∈ flanks C x a → c ∈ flanks C x b → d ∈ flanks C x c → False) : False := by
  have h : SplitZero.Case P x 3 := ⟨s,n,by decide,g,no4⟩
  obtain ⟨_,_,_,_,_,_,l⟩ := h.layout both
  exact l.impossible h

end EarthMoon.OwnerAccounts
