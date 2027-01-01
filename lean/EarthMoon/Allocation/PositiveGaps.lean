import EarthMoon.Allocation.ConcentratedUniversal
import EarthMoon.Allocation.SharedRuns
import EarthMoon.Allocation.SplitPositive
import EarthMoon.Allocation.ConcentratedZero

/-!
# The four doubles on a concentrated link at load one

The four doubles have clique neighborhoods in the link. Following the
link with one center omitted gives two distinct centers on the boundary
of every component. We keep the actual flank at each such center.
-/

namespace EarthMoon.OwnerAccounts.PositiveGaps
open SimpleGraph Finset SplitZero
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x y r z t a b c d u v w : M.Vert} {i : Fin 2}

structure Order (P : PreliminaryClassification C) (x : M.Vert) (i : Fin 2) : Prop where
  h : SplitPositive.Case P x
  all : ∀ z ∈ neighbors M x, (C.layerGraph i).Adj x z
  cl : M.Y.IsClique (neighbors M x : Set M.Vert)
  four : (dbl C x i).card = 4
  connected : ∀ a ∈ dbl C x i, ∀ b ∈ dbl C x i, a ≠ b →
    (∀ z ∈ neighbors M x, M.Y.Adj z a ∧ M.Y.Adj z b) → M.Y.Adj a b

def Universal (M : LoadedMinFailure D) (x a : M.Vert) :=
  ∀ z ∈ neighbors M x, M.Y.Adj z a

def Part (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) (a u : M.Vert) :=
  u ∈ dbl C x i ∧ (u = a ∨ M.Y.Adj a u)

lemma Order.kind (o : Order P x i) (e : (C.layerGraph i).Adj x a) :
    a ∈ dbl C x i ∨ a ∈ neighbors M x := by
  by_cases d : M.demand a = 2
  · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,d⟩,e⟩)
  have n : M.demand a ≠ 1 := fun h => o.h.s.iso.2 _ h (C.subY i e)
  have := ((Owners.bounds M).2.2 a).1
  exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,show 3 ≤ M.demand a by omega⟩,C.subY i e⟩)

lemma Order.pass (o : Order P x i) (ha : a ∈ dbl C x i)
    (e : Part C x i a u) (xw : M.Y.Adj x w) (ne : a ≠ w) (uw : M.Y.Adj u w) :
    M.Y.Adj a w := by
  rcases e.2 with rfl|au
  · exact uw
  · exact o.h.simplicial (dmem e.1) ⟨(dmem ha).2,au.symm⟩ ⟨xw,uw⟩ ne

lemma Order.move (o : Order P x i) (ha : a ∈ dbl C x i)
    (hu : Part C x i a u) (hw : w ∈ dbl C x i) (uw : M.Y.Adj u w) :
    Part C x i a w :=
  ⟨hw,or_iff_not_imp_left.mpr fun n => o.pass ha hu (dmem hw).2 (Ne.symm n) uw⟩

def EndAt (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) (a z : M.Vert) :=
  z ∈ neighbors M x ∧ ∃ w, Part C x i a w ∧ w ∈ flanks C x z

lemma Order.see (o : Order P x i) (ha : a ∈ dbl C x i) (endp : EndAt C x i a z) :
    M.Y.Adj z a := by
  obtain ⟨hz,w,hw,f⟩ := endp
  exact (o.pass ha hw (center_neighbor hz).2 (Lower.away (dmem ha) hz)
    (flank_info f).1.symm).symm

lemma Order.end_away (o : Order P x i) (ha : a ∈ dbl C x i) (ht : t ∈ neighbors M x) :
    ∃ z, EndAt C x i a z ∧ z ≠ t := by
  obtain ⟨z,hz,zt⟩ := exists_mem_ne (show 1 < (neighbors M x).card by rw [o.h.n]; decide) t
  by_contra! n
  have h := walk o.h.s.closed t (Part C x i a) (by
    intro u w _ xw _ wt f hu
    rcases o.kind xw with hw|hw
    · exact o.move ha hu hw (flank_info f).1
    · exact (wt (n w ⟨hw,u,hu,flip.mp f⟩)).elim)
    (mem_filter.mp ha).2 (o.all _ hz) (Lower.away (dmem ha) ht) zt ⟨ha,.inl rfl⟩
  exact Lower.away (dmem h.1) hz rfl

lemma Order.ends (o : Order P x i) (ha : a ∈ dbl C x i) :
    ∃ z t, EndAt C x i a z ∧ EndAt C x i a t ∧ z ≠ t := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (neighbors M x).card by rw [o.h.n]; decide)
  obtain ⟨z,hz,_⟩ := o.end_away ha hv
  obtain ⟨t,ht,tz⟩ := o.end_away ha hz.1
  exact ⟨z,t,hz,ht,tz.symm⟩

lemma Order.pair (o : Order P x i) :
    ∃ a ∈ dbl C x i, ∃ b ∈ dbl C x i, M.Y.Adj a b := by
  let G := dbl C x i
  let N := neighbors M x
  by_contra! n
  have f (a) (ha : a ∈ G) : flanks C x a ⊆ N := by
    intro b hb
    exact (o.kind (Lower.same_layer (mem_filter.mp ha).2 hb)).resolve_left
      (fun k => n a ha b k (flank_info hb).1)
  have eq : (∑ a ∈ G, (flanks C x a ∩ N).card) =
      ∑ z ∈ N, (flanks C x z ∩ G).card := by
    simp only [inter_comm (flanks C x _) _,← filter_mem_eq_inter,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr flip rfl rfl
  have k : (∑ _a ∈ G, (2 : ℕ)) ≤ ∑ _z ∈ N, (2 : ℕ) := by
    rw [show (∑ _a ∈ G, (2 : ℕ)) = ∑ a ∈ G, (flanks C x a ∩ N).card from
      sum_congr rfl fun a ha => by rw [inter_eq_left.mpr (f _ ha),flank_card,
        full_spoke o.h.s.closed (dmem ha).2],eq]
    exact sum_le_sum fun z _ => (card_le_card inter_subset_left).trans
      ((flank_card C x z).le.trans (spoke_bound C x z))
  norm_num [N,G,o.h.n,o.four] at k

lemma Order.distinct (o : Order P x i) (ha : a ∈ dbl C x i) (hd : d ∈ dbl C x i)
    (ne : a ≠ d) (n : ¬M.Y.Adj a d) (pa : Part C x i a u) (pd : Part C x i d u) : False := by
  rcases pd.2 with rfl | du
  · exact n (pa.2.resolve_left ne.symm)
  · exact n (o.pass ha pa (dmem hd).2 ne du.symm)

lemma Order.list (o : Order P x i) (hr : r ∈ neighbors M x) (hz : z ∈ neighbors M x)
    (ht : t ∈ neighbors M x) (rz : r ≠ z) (rt : r ≠ t) (zt : z ≠ t) :
    neighbors M x = {r,z,t} :=
  (eq_of_subset_of_card_le (insert_subset hr (insert_subset hz (singleton_subset_iff.mpr ht)))
    (by simp [o.h.n,rz,rt,zt])).symm

lemma Order.designated (o : Order P x i) (ha : a ∈ dbl C x i) (miss : ¬M.Y.Adj t a)
    (ht : t ∈ neighbors M x) (hr : r ∈ neighbors M x) (hz : z ∈ neighbors M x)
    (rz : r ≠ z) (rt : r ≠ t) (zt : z ≠ t) : EndAt C x i a r := by
  obtain ⟨v,hv,vz⟩ := o.end_away ha hz
  have g := hv.1
  have vt : v ≠ t := fun e => miss (e ▸ o.see ha hv)
  rw [o.list hr hz ht rz rt zt] at g
  have eq : v = r := by simpa [vz,vt] using g
  exact eq ▸ hv

/-- Removing one of the two bounding centers cannot isolate the component
    together with the other center from the missed third center. -/
lemma Order.exit (o : Order P x i) (ha : a ∈ dbl C x i)
    (hr : r ∈ neighbors M x) (hz : z ∈ neighbors M x) (ht : t ∈ neighbors M x)
    (rz : r ≠ z) (rt : r ≠ t) (zt : z ≠ t)
    (ma : ¬M.Y.Adj t a) (md : ¬M.Y.Adj t d) (hd : d ∈ dbl C x i) :
    ∃ u ∈ flanks C x r, ¬ Part C x i a u ∧ ¬ Part C x i d u := by
  by_contra! n
  let Q w := w = r ∨ Part C x i a w ∨ Part C x i d w
  have e := walk o.h.s.closed z Q (by
    intro u w _ xw _ wz f h
    rcases h with rfl|h
    · exact .inr (or_iff_not_imp_left.mpr (n w f))
    rcases o.kind xw with hw | hw
    · exact .inr (h.imp (fun k => o.move ha k hw (flank_info f).1)
        (fun k => o.move hd k hw (flank_info f).1))
    · have wt : w ≠ t := by
        intro eq
        subst w
        exact h.elim (fun k => ma (o.see ha ⟨hw,u,k,flip.mp f⟩))
          (fun k => md (o.see hd ⟨hw,u,k,flip.mp f⟩))
      rw [o.list hr hz ht rz rt zt] at hw
      exact .inl (by simpa [wt,wz] using hw))
    (o.all _ hr) (o.all _ ht) rz zt.symm (.inl rfl)
  exact e.elim rt.symm (fun k => k.elim (fun h => Lower.away (dmem h.1) ht rfl)
    (fun h => Lower.away (dmem h.1) ht rfl))

lemma Order.separate (o : Order P x i) (ha : a ∈ dbl C x i) (hd : d ∈ dbl C x i)
    (ne : a ≠ d) (n : ¬M.Y.Adj a d) (ht : t ∈ neighbors M x)
    (ma : ¬M.Y.Adj t a) (md : ¬M.Y.Adj t d) : False := by
  obtain ⟨r,z,hr,hz,rz⟩ := o.ends ha
  have rt : r ≠ t := fun e => ma (e ▸ o.see ha hr)
  have zt : z ≠ t := fun e => ma (e ▸ o.see ha hz)
  obtain ⟨w,fw,np,nq⟩ := o.exit ha hr.1 hz.1 ht rz rt zt ma md hd
  obtain ⟨u,pu,fu⟩ := hr.2
  obtain ⟨v,pv,fv⟩ := (o.designated hd md ht hr.1 hz.1 rz rt zt).2
  have uv : u ≠ v := fun e => o.distinct ha hd ne n (e ▸ pu) pv
  exact (third fu fv uv fw).elim (fun e => np (e.symm ▸ pu)) (fun e => nq (e.symm ▸ pv))

lemma Order.next_to (o : Order P x i) (ha : a ∈ dbl C x i) (hb : b ∈ dbl C x i)
    (ab : M.Y.Adj a b) (za : M.Y.Adj z a) (hz : z ∈ neighbors M x) : M.Y.Adj z b :=
  o.h.simplicial (dmem ha) ⟨(center_neighbor hz).2,za.symm⟩ ⟨(dmem hb).2,ab⟩
    (Lower.away (dmem hb) hz).symm

/-- The double at the end of a residual path has load at least one and
    acquires one more charge from the first mark. -/
lemma Order.charged (o : Order P x i)
    (xr : M.Y.Adj x r) (xt : M.Y.Adj x t) (rt : r ≠ t) (miss : ¬M.Y.Adj r t)
    (hu : u ∈ neighbors M x) (ru : M.Y.Adj r u) (tu : M.Y.Adj t u)
    (ha : DX M x a) (ra : M.Y.Adj r a) (nt : a ≠ t)
    (xb : M.Y.Adj x b) (br : b ≠ r) (bt : b ≠ t)
    (kind : (b = u ∧ M.IsLowCenter b) ∨ DX M x b)
    (ab : M.Y.Adj a b) (uy : M.IsUnitVert y) (yx : y ≠ x) (by' : M.Y.Adj b y) :
    M.Y.Adj a y := by
  have xu := (center_neighbor hu).2
  obtain ⟨R,mem,n,hh,q,d⟩ := o.h.restrict xr xt rt miss {x,u} (by simp)
    (card_pair xu.ne).ge (by simp [xu]) (by simp [xr.symm,xt.symm,ru,tu])
  rw [card_pair xu.ne] at hh
  have xy := o.h.s.iso.2 _ uy
  let A : R.FVert := ⟨a,(mem _).mpr ⟨ha.2.ne',ra.ne',nt⟩⟩
  let B : R.FVert := ⟨b,(mem _).mpr ⟨xb.ne',br,bt⟩⟩
  let Y : R.FVert := ⟨y,(mem _).mpr ⟨yx,fun e => xy (e.symm ▸ xr),fun e => xy (e.symm ▸ xt)⟩⟩
  have au := Lower.away ha hu
  have ca : R.IsCUnit A := by
    simp [ProperChargedRestriction.IsCUnit,d,A,ha.2,ha.2.ne',au,show M.demand a = 2 from ha.1]
  have cb : R.IsCUnit B := by
    rcases kind with ⟨rfl,h⟩|h
    · simp [ProperChargedRestriction.IsCUnit,d,B,xb,show M.demand b = 3 from h]
    · simp [ProperChargedRestriction.IsCUnit,d,B,xb,xb.ne',Lower.away h hu,show M.demand b = 2 from h.1]
  have cy : R.IsCUnit Y := by
    have yu : y ≠ u := fun e => xy (e.symm ▸ xu)
    simp [ProperChargedRestriction.IsCUnit,d,Y,xy,yx,yu,show M.demand y = 1 from uy]
  by_contra nay
  have p := pathThree (G := R.F) (a := A) (b := B) (c := Y) ab by'
    (fun e => xy ((show a = y from congrArg Subtype.val e) ▸ ha.2)) nay
  have uq := ((three_unit_path_charge_thresholds M R (by omega) A B Y ca cb cy p).2.1 (by omega)).1
  have k := q A (by simp [A,ha.2.ne',au])
  have l : 0 < (({r,t} : Finset _).filter (M.Y.Adj A.val)).card :=
    card_pos.mpr ⟨r,mem_filter.mpr ⟨by simp,ra.symm⟩⟩
  have g : 1 ≤ M.load A.val := o.h.g ▸ o.h.m a ha.2
  omega

lemma Order.private_one (o : Order P x i)
    (ha : a ∈ dbl C x i) (hb : b ∈ dbl C x i)
    (ab : M.Y.Adj a b) (hr : r ∈ neighbors M x)
    (ra : M.Y.Adj r a) (rb : M.Y.Adj r b) (hd : d ∈ dbl C x i)
    (ad : a ≠ d) (bd : b ≠ d) (miss : ¬M.Y.Adj r d) :
    M.IsPrivateTo b x := by
  obtain ⟨u,hu,ur⟩ := o.end_away hd hr
  have ru := o.cl hr hu.1 ur.symm
  intro y uy
  refine ⟨fun by' => by_contra fun yx => ?_,fun e => e.symm ▸ (dmem hb).2.symm⟩
  have ay := o.charged (center_neighbor hr).2 (dmem hd).2 (Lower.away (dmem hd) hr).symm
    miss hu.1 ru (o.see hd hu).symm (dmem ha) ra ad (dmem hb).2 rb.ne' bd (.inr (dmem hb))
    ab uy yx by'
  exact PoorPairs.missing o.h.s.iso.1 uy (Ne.symm yx) (o.h.s.iso.2 _ uy)
    (dmem ha).1 (dmem hb).1 (dmem ha).2 (dmem hb).2 by'.symm ab ay.symm

lemma Order.make_private (o : Order P x i)
    (ha : a ∈ dbl C x i) (hb : b ∈ dbl C x i) (ab : M.Y.Adj a b)
    (hr : r ∈ neighbors M x) (ra : M.Y.Adj r a)
    (hd : d ∈ dbl C x i) (ad : a ≠ d) (bd : b ≠ d) (miss : ¬ M.Y.Adj r d) :
    M.IsPrivateTo a x ∧ M.IsPrivateTo b x := by
  have rb := o.next_to ha hb ab ra hr
  exact ⟨o.private_one hb ha ab.symm hr rb ra hd bd ad miss,
    o.private_one ha hb ab hr ra rb hd ad bd miss⟩

structure Border (C : TwoLayerCompletion M) (x a b z : M.Vert) : Prop where
  mem : z ∈ neighbors M x
  see : M.Y.Adj z a
  out : ∃ w ∈ flanks C x z, w ≠ a ∧ w ≠ b
  mark : ∃ w, M.Y.Adj x w ∧ M.Y.Adj z w ∧ a ≠ w ∧ b ≠ w ∧ ¬M.Y.Adj a w

lemma Order.high (o : Order P x i) (ha : a ∈ dbl C x i) (hb : b ∈ dbl C x i)
    (ab : M.Y.Adj a b) (p : M.IsPrivateTo b x) (e : Border C x a b z) :
    4 ≤ M.demand z := by
  by_contra! f
  have a3 : 3 ≤ M.demand z := (center_neighbor e.mem).1
  have lo : M.IsLowCenter z := show M.demand z = 3 by omega
  obtain ⟨w,xw,zw,aw,bw,n⟩ := e.mark
  have xz := (center_neighbor e.mem).2
  have one : M.unitDeg z = 1 := by
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext y
    simp only [mem_inter,NFinset,mem_neighborFinset,LoadedMinFailure.units,mem_filter,mem_univ,
      true_and,mem_singleton]
    refine ⟨fun ⟨zy,uy⟩ => by_contra fun yx => ?_,by rintro rfl; exact ⟨xz.symm,o.h.s.iso.1⟩⟩
    have by' := o.charged (dmem ha).2 xw aw n e.mem e.see.symm zw.symm
      (dmem hb) ab bw xz e.see.ne zw.ne (.inl ⟨rfl,lo⟩)
      (o.next_to ha hb ab e.see e.mem).symm uy yx zy
    exact yx ((p y uy).mp by')
  have k : 2 ≤ M.centerDeg z := by
    have sub : (neighbors M x).erase z ⊆ NFinset M.Y z ∩ M.centers := by
      intro t ht
      obtain ⟨tz,ht⟩ := mem_erase.mp ht
      exact mem_inter.mpr ⟨(mem_neighborFinset ..).mpr (o.cl e.mem ht tz.symm),(mem_filter.mp ht).1⟩
    exact le_trans (by rw [card_erase_of_mem e.mem,o.h.n]) (card_le_card sub)
  exact o.h.s.sparse e.mem lo one k

lemma Order.pay (o : Order P x i) (ha : a ∈ dbl C x i) (hb : b ∈ dbl C x i)
    (ab : M.Y.Adj a b) (p : M.IsPrivateTo a x ∧ M.IsPrivateTo b x) (e : Border C x a b z) :
    7/8 ≤ price P z x := by
  have hi := o.high ha hb ab p.2 e
  obtain ⟨w,fw,wa,wb⟩ := e.out
  obtain ⟨zw,f⟩ := flank_info fw
  have nw : ¬M.IsUnitVert w := fun h => o.h.s.iso.2 _ h f.2.1.symm
  have sub : ({x,a,b,w} : Finset _) ⊆ NFinset M.Y z :=
    insert_subset ((mem_neighborFinset ..).mpr (center_neighbor e.mem).2.symm)
      (insert_subset ((mem_neighborFinset ..).mpr e.see)
        (insert_subset ((mem_neighborFinset ..).mpr (o.next_to ha hb ab e.see e.mem))
          (singleton_subset_iff.mpr ((mem_neighborFinset ..).mpr zw))))
  have u := sum_le_sum_of_subset (f := fun a => spokeHalves C z a x) sub
  have k : 1 ≤ spokeHalves C z w x := by
    simp only [spokeHalves,nw,f,↓reduceIte]
    split <;> decide
  have ca : wholeClaim M z a x := .inl p.1
  have cb : wholeClaim M z b x := .inl p.2
  rw [sum_insert (by simp [(dmem ha).2.ne,(dmem hb).2.ne,f.2.1.ne']),
    sum_insert (by simp [ab.ne,wa.symm]),sum_pair wb.symm,
    show spokeHalves C z x x = 2 by simp [spokeHalves,o.h.s.iso.1],
    show spokeHalves C z a x = 2 by simp [spokeHalves,Owners.nonunit (dmem ha).1,ca],
    show spokeHalves C z b x = 2 by simp [spokeHalves,Owners.nonunit (dmem hb).1,cb]] at u
  have g : (7:ℚ) ≤ centerHalves C z x := by
    exact_mod_cast (show 7 ≤ centerHalves C z x by unfold centerHalves; omega)
  linarith only [(high_price P x z hi).1,g]

lemma Order.done (o : Order P x i) (ha : a ∈ dbl C x i) (hb : b ∈ dbl C x i)
    (ab : M.Y.Adj a b) (p : M.IsPrivateTo a x ∧ M.IsPrivateTo b x)
    (er : Border C x a b r) (ez : Border C x a b z) (rz : r ≠ z) : False := by
  have k := o.h.s.bonus {r,z} (insert_subset er.mem (singleton_subset_iff.mpr ez.mem))
  rw [sum_pair rz,o.h.n] at k
  norm_num at k
  linarith only [k,o.pay ha hb ab p er,o.pay ha hb ab p ez]

lemma Order.universal_pair (o : Order P x i)
    (ha : a ∈ dbl C x i) (hb : b ∈ dbl C x i) (ne : a ≠ b)
    (ua : Universal M x a) (ub : Universal M x b) : False := by
  have ab := o.connected _ ha _ hb ne (fun z hz => ⟨ua z hz,ub z hz⟩)
  obtain ⟨d,hd,ad,miss⟩ : ∃ d ∈ dbl C x i, a ≠ d ∧ ¬M.Y.Adj a d := by
    by_contra! n
    have cl : M.Y.IsClique (dbl C x i : Set M.Vert) := by
      intro u hu v hv uv
      by_cases e : a = u
      · exact e ▸ n v hv (e.symm ▸ uv)
      by_cases f : a = v
      · exact f ▸ (n u hu e).symm
      exact o.h.simplicial (dmem ha) ⟨(dmem hu).2,n u hu e⟩ ⟨(dmem hv).2,n v hv f⟩ uv
    have g := unit_double_neighbors_clique_le_three M x o.h.s.iso.1 (dbl C x i)
      (fun _ h => dmem h) cl
    rw [o.four] at g
    omega
  have bd : b ≠ d := fun e => miss (e ▸ ab)
  obtain ⟨v,hv,m⟩ : ∃ v ∈ neighbors M x, ¬M.Y.Adj v d := by
    by_contra! n
    exact miss (o.connected _ ha _ hd ad (fun t ht => ⟨ua t ht,n t ht⟩))
  have p := o.make_private ha hb ab hv (ua _ hv) hd ad bd m
  obtain ⟨r,z,er,ez,rz⟩ := o.ends hd
  have endp (t) (e : EndAt C x i d t) : Border C x a b t := by
    obtain ⟨w,hw,f⟩ := e.2
    refine ⟨e.1,ua _ e.1,⟨w,f,?_,?_⟩,d,(dmem hd).2,o.see hd e,ad,bd,miss⟩
    · intro eq
      subst w
      exact o.distinct ha hd ad miss ⟨ha,.inl rfl⟩ hw
    · intro eq
      subst w
      exact o.distinct ha hd ad miss ⟨hb,.inr ab⟩ hw
  exact o.done ha hb ab p (endp _ er) (endp _ ez) rz

lemma Order.not_universal (o : Order P x i) (ha : a ∈ dbl C x i) (hb : b ∈ dbl C x i)
    (ab : M.Y.Adj a b) : ¬Universal M x a := by
  intro h
  exact o.universal_pair ha hb ab.ne h (fun z hz => o.next_to ha hb ab (h _ hz) hz)

lemma Order.other (o : Order P x i) (ha : a ∈ dbl C x i) (hb : b ∈ dbl C x i)
    (ab : M.Y.Adj a b) :
    ∃ d ∈ dbl C x i, a ≠ d ∧ b ≠ d ∧ ¬Universal M x d := by
  have large : 1 < (dbl C x i \ {a,b}).card := by
    rw [card_sdiff_of_subset (insert_subset ha (singleton_subset_iff.mpr hb)),o.four,card_pair ab.ne]
    decide
  obtain ⟨c,hc,d,hd,ne⟩ := one_lt_card.mp large
  by_contra! n
  have univ (t) (ht : t ∈ dbl C x i \ {a,b}) : Universal M x t := by
    obtain ⟨m,u⟩ := mem_sdiff.mp ht
    simp at u
    exact n t m (Ne.symm u.1) (Ne.symm u.2)
  exact o.universal_pair (mem_sdiff.mp hc).1 (mem_sdiff.mp hd).1 ne (univ c hc) (univ d hd)

lemma Order.priv (o : Order P x i) (ha : a ∈ dbl C x i) (hb : b ∈ dbl C x i)
    (ab : M.Y.Adj a b) : M.IsPrivateTo a x ∧ M.IsPrivateTo b x := by
  obtain ⟨d,hd,ad,bd,n⟩ := o.other ha hb ab
  by_cases e : M.Y.Adj a d
  · have f : M.Y.Adj b d := o.h.simplicial (dmem ha) ⟨(dmem hb).2,ab⟩ ⟨(dmem hd).2,e⟩ bd
    have p := o.h.priv (K := {a,b,d}) (by simp [ab.ne,ad,bd])
      (by simp; exact ⟨dmem ha,dmem hb,dmem hd⟩) (by simp [ab,e,f])
    exact ⟨p _ (by simp),p _ (by simp)⟩
  unfold Universal at n
  push Not at n
  obtain ⟨r,hr,miss⟩ := n
  have ra : M.Y.Adj r a := by
    by_contra ma
    exact o.separate ha hd ad e hr ma miss
  exact o.make_private ha hb ab hr ra hd ad bd miss

lemma Order.impossible (o : Order P x i) : False := by
  obtain ⟨a,ha,b,hb,ab⟩ := o.pair
  have n := o.not_universal ha hb ab
  unfold Universal at n
  push Not at n
  obtain ⟨t,ht,miss⟩ := n
  obtain ⟨r,z,er,ez,rz⟩ := o.ends ha
  have rt : r ≠ t := fun e => miss (e ▸ o.see ha er)
  have zt : z ≠ t := fun e => miss (e ▸ o.see ha ez)
  have endp (u v) (eu : EndAt C x i a u) (ev : EndAt C x i a v)
      (uv : u ≠ v) (ut : u ≠ t) (vt : v ≠ t) : Border C x a b u := by
    obtain ⟨w,fw,h,_⟩ := o.exit ha eu.1 ev.1 ht uv ut vt miss miss ha
    refine ⟨eu.1,o.see ha eu,⟨w,fw,?_,?_⟩,t,(center_neighbor ht).2,o.cl eu.1 ht ut,
      Lower.away (dmem ha) ht,Lower.away (dmem hb) ht,mt Adj.symm miss⟩
    · rintro rfl
      exact h ⟨ha,.inl rfl⟩
    · rintro rfl
      exact h ⟨hb,.inr ab⟩
  exact o.done ha hb ab (o.priv ha hb ab) (endp r z er ez rz rt zt)
    (endp z r ez er rz.symm zt rt) rz

end EarthMoon.OwnerAccounts.PositiveGaps

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset SplitZero
attribute [local instance] Classical.propDecidable

theorem Short.concentrated_positive {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
    {x : M.Vert} {i : Fin 2} (s : Short P x) (h : IsConcentratedClosedTriple C x i)
    (g : M.load x = 1) (m : Minimum M x) : False := by
  have p : SplitPositive.Case P x := ⟨s,h.2.1,m,g⟩
  obtain ⟨_,cl,K,k⟩ := concentrated_triple_load_one_coverage C x i h s.iso g.ge m
    (fun w hw xw _ => p.simplicial ⟨(mem_filter.mp hw).2,xw⟩)
  apply PositiveGaps.Order.impossible (P := P) (x := x) (i := i)
  refine ⟨p,h.2.2,cl,?_,?_⟩
  · have eq : dbl C x (1-i) = K := by
      ext a
      exact ⟨fun h => (k.2.1 a).mp (mem_filter.mp h).2,fun h =>
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(k.2.2.1 _ h).1⟩,(k.2.1 a).mpr h⟩⟩
    have n := split_count C x M.doubles
    have q := PoorPairs.double_count s.iso
    rw [h.2.1,g,← n] at q
    have e : (dbl C x (1-i)).card = 3 := eq ▸ k.1
    have L : (dbl C x i).card + (dbl C x (1-i)).card = 7 := by
      have h0 : (dbl C x 0).card + (dbl C x 1).card = 7 := by unfold dbl; omega
      fin_cases i
      · exact h0
      · exact (add_comm ..).trans h0
    omega
  · intro a ha b hb ne all
    by_contra miss
    exact s.no_universal h.2.1 g m cl k (dmem ha) (dmem hb) (mem_filter.mp ha).2
      (mem_filter.mp hb).2 ne miss all

end EarthMoon.OwnerAccounts
