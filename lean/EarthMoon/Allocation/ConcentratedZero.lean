import EarthMoon.Allocation.ClosedPrices
import EarthMoon.Allocation.PairPrivate

/-!
# Two pairs of doubles and a singleton in the concentrated order

A private member in either pair supplies two halves at each bordering
high center. The endpoint center has a further flank distinct from this
member. This gives five, six and five halves, respectively.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x y r z t a b d u v w : M.Vert} {i : Fin 2}

namespace TwoGaps

structure Side (M : LoadedMinFailure D) (x r z t d a b : M.Vert) : Prop where
  R : r ∈ neighbors M x
  Z : z ∈ neighbors M x
  T : t ∈ neighbors M x
  rz : M.Y.Adj r z
  zt : M.Y.Adj z t
  rt : M.Y.Adj r t
  D' : DX M x d
  A : DX M x a
  B : DX M x b
  rd : M.Y.Adj r d
  td : M.Y.Adj t d
  ra : M.Y.Adj r a
  rb : M.Y.Adj r b
  za : M.Y.Adj z a
  zb : M.Y.Adj z b
  ab : M.Y.Adj a b
  ad : a ≠ d
  bd : b ≠ d
  nad : ¬M.Y.Adj a d
  nbd : ¬M.Y.Adj b d

lemma Side.swap (l : Side M x r z t d a b) : Side M x r z t d b a :=
  ⟨l.R,l.Z,l.T,l.rz,l.zt,l.rt,l.D',l.B,l.A,l.rd,l.td,l.rb,l.ra,l.zb,l.za,l.ab.symm,
    l.bd,l.ad,l.nbd,l.nad⟩

lemma two (hz : z ∈ neighbors M x) (ht : t ∈ neighbors M x)
    (rz : M.Y.Adj r z) (rt : M.Y.Adj r t) (zt : M.Y.Adj z t) :
    2 ≤ M.centerDeg r := by
  have h : ({z,t} : Finset _) ⊆ NFinset M.Y r ∩ M.centers :=
    insert_subset (mem_inter.mpr ⟨(mem_neighborFinset ..).mpr rz,(mem_filter.mp hz).1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_neighborFinset ..).mpr rt,(mem_filter.mp ht).1⟩))
  exact (card_pair zt.ne).symm.le.trans (card_le_card h)

lemma Side.private_member (l : Side M x r z t d a b) (s : Short P x)
    (n : (neighbors M x).card ≤ 4) (g : M.load x = 0)
    (k : Side M x t z r d u v) (au : a ≠ u) (bu : b ≠ u) :
    M.IsPrivateTo a x ∨ M.IsPrivateTo b x := by
  by_cases ru : M.Y.Adj r u
  · by_cases zd : M.Y.Adj z d
    · exact s.pair_private n g l.A l.B l.ab k.A.2 l.D'.2 k.ad k.nad au l.ad bu l.bd l.R l.T l.rt ru.symm
        k.ra.symm l.rd.symm l.td.symm
    · exact s.pair_private n g l.A l.B l.ab l.D'.2 (center_neighbor l.Z).2 (Lower.away l.D' l.Z) (mt Adj.symm zd)
        l.ad (Lower.away l.A l.Z) l.bd (Lower.away l.B l.Z) l.R l.T l.rt l.rd.symm
        l.td.symm l.rz.symm l.zt
  · exact s.pair_private n g l.A l.B l.ab k.A.2 (center_neighbor l.R).2 (Lower.away k.A l.R) (mt Adj.symm ru)
      au l.ra.ne.symm bu l.rb.ne.symm l.Z l.T l.zt k.za.symm k.ra.symm l.rz l.rt

lemma fifth (s : Short P x) (hr : r ∈ neighbors M x) (hi : 4 ≤ M.demand r)
    (da : DX M x a) (ra : M.Y.Adj r a) (p : M.IsPrivateTo a x) :
    5/8 ≤ price P r x := by
  obtain ⟨w,hw,ne⟩ := exists_mem_ne (show 1 < (flanks C x r).card by
    rw [flank_card,(s.full hr).1]; decide) a
  obtain ⟨rw,f⟩ := flank_info hw
  have nw : ¬M.IsUnitVert w := fun e => s.iso.2 w e f.2.1.symm
  have sub : ({x,a,w} : Finset _) ⊆ NFinset M.Y r :=
    insert_subset ((mem_neighborFinset ..).mpr (center_neighbor hr).2.symm)
      (insert_subset ((mem_neighborFinset ..).mpr ra)
        (singleton_subset_iff.mpr ((mem_neighborFinset ..).mpr rw)))
  have e := sum_le_sum_of_subset (f := fun a => spokeHalves C r a x) sub
  have k : 1 ≤ spokeHalves C r w x := by
    simp only [spokeHalves,nw,f,↓reduceIte]
    split <;> decide
  have cl : wholeClaim M r a x := .inl p
  rw [sum_insert (by simp [da.2.ne,f.2.1.ne']),sum_pair ne.symm,
      show spokeHalves C r x x = 2 by simp [spokeHalves,s.iso.1],
      show spokeHalves C r a x = 2 by simp [spokeHalves,Owners.nonunit da.1,cl]] at e
  have g : (5:ℚ) ≤ centerHalves C r x := by
    exact_mod_cast (show 5 ≤ centerHalves C r x by unfold centerHalves; omega)
  linarith only [(high_price P x r hi).1,g]

lemma Side.missing (l : Side M x r z t d a b) (s : Short P x)
    (lo : M.IsLowCenter r) (one : M.unitDeg r ≠ 1) : M.Y.Adj t a := by
  by_contra e
  apply one
  refine Concentrated.lowPair s.iso lo (center_neighbor l.R).2 l.A.2
    (center_neighbor l.T).2 l.ra l.rt (Lower.away l.A l.T) (mt Adj.symm e)
    {b,d} (card_pair l.bd).ge ?_
  intro w hw
  rcases mem_insert.mp hw with rfl | hw
  · exact ⟨l.ab.ne',Lower.away l.B l.T,l.B.1,l.rb,l.B.2⟩
  · obtain rfl := mem_singleton.mp hw
    exact ⟨l.ad.symm,Lower.away l.D' l.T,l.D'.1,l.rd,l.D'.2⟩

lemma Side.sum_lt (l : Side M x r z t d a b) (s : Short P x) :
    price P r x + price P z x + price P t x < 2 := by
  have k := s.bonus {r,z,t} (insert_subset l.R (insert_subset l.Z (singleton_subset_iff.mpr l.T)))
  rw [sum_insert (by simp [l.rz.ne,l.rt.ne]),sum_pair l.zt.ne] at k
  have n : (3:ℚ) ≤ (neighbors M x).card := by exact_mod_cast s.three
  linarith only [k,n]

lemma two_thirds (s : Short P x) (hz : z ∈ neighbors M x) (g : 5 ≤ M.demand z) :
    2/3 ≤ price P z x := by
  have p := flank_halves C s.iso.1 (center_neighbor hz).2
  rw [(s.full hz).1,(s.full hz).2] at p
  have k : (4:ℚ) ≤ centerHalves C z x := by
    exact_mod_cast (show 4 ≤ centerHalves C z x by omega)
  linarith only [k,(high_price P x z (by omega)).2 g]

lemma Side.high (l : Side M x r z t d a b) (s : Short P x) (priv : M.IsPrivateTo a x) :
    4 ≤ M.demand r := by
  by_contra! miss
  have e : 3 ≤ M.demand r := (center_neighbor l.R).1
  have lo : M.IsLowCenter r := show M.demand r = 3 by omega
  have xr := (center_neighbor l.R).2
  have xz := (center_neighbor l.Z).2
  have xt := (center_neighbor l.T).2
  have deg := two l.Z l.T l.rz l.rt l.zt
  have one : M.unitDeg r ≠ 1 := fun h => s.sparse l.R lo h deg
  have ta := l.missing s lo one
  have tb := l.swap.missing s lo one
  have zd : M.Y.Adj z d := by
    by_contra n
    apply one
    refine Concentrated.lowPair s.iso lo xr l.D'.2 xz l.rd l.rz
      (Lower.away l.D' l.Z) (mt Adj.symm n) {a,b} (card_pair l.ab.ne).ge ?_
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨l.ad,l.za.ne',l.A.1,l.ra,l.A.2⟩
    · obtain rfl := mem_singleton.mp hw
      exact ⟨l.bd,l.zb.ne',l.B.1,l.rb,l.B.2⟩
  obtain ⟨R,_,h15,cen,kd,ku⟩ := s.merge_centers l.B.2 l.D'.2 l.bd l.nbd {x,r,z,t}
    (by simp) (by simp [xr.ne,xz.ne,xt.ne,l.rz.ne,l.rt.ne,l.zt.ne])
    (by simp [xr,xz,xt,l.rz,l.rt,l.zt])
    (by simp [l.B.2.symm,l.D'.2.symm,l.rb.symm,l.rd.symm,l.zb.symm,zd.symm,tb.symm,l.td.symm])
    (by simp [(center_neighbor l.R).1,(center_neighbor l.Z).1,(center_neighbor l.T).1])
  have hH := h15 (by simp [xr.ne,xz.ne,xt.ne,l.rz.ne,l.rt.ne,l.zt.ne])
  obtain ⟨kr,dr⟩ := cen r (by simp) xr
  obtain ⟨ka,ca⟩ := kd a l.A l.ab.ne l.ad
  let L := NFinset M.Y r ∩ M.units
  have xl : x ∈ L := mem_inter.mpr ⟨(mem_neighborFinset ..).mpr xr.symm,
    mem_filter.mpr ⟨mem_univ _,s.iso.1⟩⟩
  change L.card ≠ 1 at one
  have := card_pos.mpr (show L.Nonempty from ⟨x,xl⟩)
  obtain ⟨y,yl,yx⟩ := exists_mem_ne (show 1 < L.card by omega) x
  have yu := (mem_filter.mp (mem_inter.mp yl).2).2
  have ry : M.Y.Adj r y := (mem_neighborFinset ..).mp (mem_inter.mp yl).1
  obtain ⟨ky,cy⟩ := ku y yu yx
  let A : R.FVert := ⟨a,ka⟩
  let U : R.FVert := ⟨r,kr⟩
  let Y : R.FVert := ⟨y,ky⟩
  have cu : R.IsCUnit U := by
    change R.cDemand U = 1
    change M.demand r = 3 at lo
    exact dr.trans (by rw [lo]; decide)
  have nay : ¬R.F.Adj A Y := fun k => yx ((priv y yu).mp k)
  have q : R.F.Adj U Y := ry
  have p : R.F.Adj U A := l.ra
  have ne : A ≠ Y := fun e => s.iso.2 _ yu ((show a = y from congrArg Subtype.val e) ▸ l.A.2)
  have hpath : IsInducedPath R.F [Y,U,A] := by
    refine ⟨by simp [q.ne',p.ne,ne.symm],?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [q,q.symm,p,p.symm,nay,mt Adj.symm nay]
  have strict := three_unit_path_strict_exterior_fifteen M R hH Y U A cy cu ca hpath
  have high (w : M.Vert) (hw : w ∈ ({x,r,z,t} : Finset _)) (xw : M.Y.Adj x w)
      (rw : M.Y.Adj r w) (wa : M.Y.Adj w a) : 5 ≤ M.demand w := by
    obtain ⟨kw,dw⟩ := cen w hw xw
    let W : R.FVert := ⟨w,kw⟩
    have g := strict W (fun e => s.iso.2 y yu
      ((show w = y from congrArg Subtype.val e) ▸ xw))
      (fun e => rw.ne' (congrArg Subtype.val e)) (fun e => wa.ne (congrArg Subtype.val e))
    rw [ite_eq_left (show R.F.Adj W U from rw.symm),ite_eq_left (show R.F.Adj W A from wa),
      show R.cDemand W = _ from dw] at g
    split at g <;> omega
  have g := two_thirds s l.Z (high z (by simp) xz l.rz l.za)
  have f := two_thirds s l.T (high t (by simp) xt l.rt ta)
  have size : M.unitDeg r = 2 := by
    have sub : L ⊆ {x,y} := by
      intro w hw
      by_contra hn
      simp at hn
      obtain ⟨kw,cw⟩ := ku w (mem_filter.mp (mem_inter.mp hw).2).2 hn.1
      let W : R.FVert := ⟨w,kw⟩
      have rw : M.Y.Adj r w := (mem_neighborFinset ..).mp (mem_inter.mp hw).1
      have e := strict W (fun e => hn.2 (congrArg Subtype.val e))
        (fun e => rw.ne' (congrArg Subtype.val e)) (fun e => s.iso.2 w
          (mem_filter.mp (mem_inter.mp hw).2).2
          ((show w = a from congrArg Subtype.val e).symm ▸ l.A.2))
      rw [ite_eq_left (show R.F.Adj W U from rw.symm),show R.cDemand W = 1 from cw] at e
      split_ifs at e <;> omega
    have := (card_le_card sub).trans (card_le_two ..)
    change L.card = 2
    omega
  have e := (s.low l.R lo).1
  norm_num [lowSixths,size,deg] at e
  linarith only [e,f,g,l.sum_lt s]

lemma Side.paid (l : Side M x r z t d a b) (s : Short P x)
    (p : M.IsPrivateTo a x ∨ M.IsPrivateTo b x) : 5/8 ≤ price P r x := by
  rcases p with p | p
  · exact fifth s l.R (l.high s p) l.A l.ra p
  · exact fifth s l.R (l.swap.high s p) l.B l.rb p

lemma Side.impossible (l : Side M x r z t d a b) (s : Short P x)
    (n : (neighbors M x).card ≤ 4) (g : M.load x = 0)
    (k : Side M x t z r d u v) (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v) :
    False := by
  have hi : 4 ≤ M.demand z := by
    by_contra! e
    have h : 3 ≤ M.demand z := (center_neighbor l.Z).1
    have lo : M.IsLowCenter z := show M.demand z = 3 by omega
    refine s.sparse l.Z lo ?_ (two l.R l.T l.rz.symm l.zt l.rt)
    refine Concentrated.fourCommon s.iso lo (center_neighbor l.Z).2 {a,b,u,v}
      (by simp [l.ab.ne,k.ab.ne,au,av,bu,bv]) ?_
    intro w hw
    simp at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨l.A.1,l.za,l.A.2⟩
    · exact ⟨l.B.1,l.zb,l.B.2⟩
    · exact ⟨k.A.1,k.za,k.A.2⟩
    · exact ⟨k.B.1,k.zb,k.B.2⟩
  have p := l.private_member s n g k au bu
  have q := k.private_member s n g l au.symm av.symm
  have half {w w' : M.Vert} (dw : DX M x w) (dw' : DX M x w')
      (zw : M.Y.Adj z w) (zw' : M.Y.Adj z w') (ne : w ≠ w')
      (pw : M.IsPrivateTo w x) (pw' : M.IsPrivateTo w' x) : 6 ≤ centerHalves C z x := by
    have e := whole_halves C s.iso.1 (center_neighbor l.Z).2 {w,w'} (by
      intro a ha
      simp at ha
      rcases ha with rfl|rfl
      · exact ⟨dw.1,zw,.inl pw⟩
      · exact ⟨dw'.1,zw',.inl pw'⟩)
    rw [card_pair ne] at e
    exact e
  have m : (6:ℚ) ≤ centerHalves C z x := by
    suffices h : 6 ≤ centerHalves C z x by exact_mod_cast h
    rcases p with p|p <;> rcases q with q|q
    · exact half l.A k.A l.za k.za au p q
    · exact half l.A k.B l.za k.zb av p q
    · exact half l.B k.A l.zb k.za bu p q
    · exact half l.B k.B l.zb k.zb bv p q
  linarith only [l.sum_lt s,m,(high_price P x z hi).1,l.paid s p,k.paid s q]

end TwoGaps

theorem Short.concentrated_zero (s : Short P x) (h : IsConcentratedClosedTriple C x i)
    (g : M.load x = 0) (clear : Clear C x i) : False := by
  have no := s.no_large_gap h g clear
  obtain ⟨c⟩ := (Concentrated.closedCircuit h.1 i).1
  obtain ⟨r,z,t,A,B,eq,l,k,na,nb,dis,d,da,db,dd,xd,td,rd⟩ :=
    Concentrated.twoArcs h s.iso g clear no c
  have cl := (concentrated_triple_two_two_one_coverage C x i h s.iso g clear no).1
  have rt : M.Y.Adj r t := by
    apply cl l.left k.right
    intro e
    rw [e] at eq
    have u : (Concentrated.centersAt M x).card = 3 := h.2.1
    rw [eq,insert_comm,insert_eq_of_mem (mem_singleton_self t)] at u
    have : ({z,t} : Finset _).card ≤ 2 := card_le_two ..
    omega
  have f {w} (hw : w ∈ A) := Concentrated.pairSeparate no clear na l.inside l.clique ⟨dd,xd⟩ da hw
  have j {w} (hw : w ∈ B) := Concentrated.pairSeparate no clear nb k.inside k.clique ⟨dd,xd⟩ db hw
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp na
  obtain ⟨u,v,uv,rfl⟩ := card_eq_two.mp nb
  have ha : a ∈ ({a,b} : Finset _) := by simp
  have hb : b ∈ ({a,b} : Finset _) := by simp
  have hu : u ∈ ({u,v} : Finset _) := by simp
  have hv : v ∈ ({u,v} : Finset _) := by simp
  have L : TwoGaps.Side M x r z t d a b := ⟨l.left,l.right,k.right,l.edge,k.edge,rt,
    ⟨dd,C.subY i xd⟩,⟨(l.inside _ ha).1,C.subY i (l.inside _ ha).2⟩,
    ⟨(l.inside _ hb).1,C.subY i (l.inside _ hb).2⟩,rd,td,
    (l.flank _ ha).1,(l.flank _ hb).1,(l.flank _ ha).2,(l.flank _ hb).2,
    l.clique ha hb ab,fun e => da (e ▸ ha),fun e => da (e ▸ hb),f ha,f hb⟩
  have K : TwoGaps.Side M x t z r d u v := ⟨k.right,k.left,l.left,k.edge.symm,l.edge.symm,rt.symm,
    ⟨dd,C.subY i xd⟩,⟨(k.inside _ hu).1,C.subY i (k.inside _ hu).2⟩,
    ⟨(k.inside _ hv).1,C.subY i (k.inside _ hv).2⟩,td,rd,
    (k.flank _ hu).2,(k.flank _ hv).2,(k.flank _ hu).1,(k.flank _ hv).1,
    k.clique hu hv uv,fun e => db (e ▸ hu),fun e => db (e ▸ hv),j hu,j hv⟩
  exact L.impossible s (h.2.1.le.trans (by decide)) g K
    (fun e => disjoint_left.mp dis ha (e.symm ▸ hu))
    (fun e => disjoint_left.mp dis ha (e.symm ▸ hv))
    (fun e => disjoint_left.mp dis hb (e.symm ▸ hu))
    (fun e => disjoint_left.mp dis hb (e.symm ▸ hv))

end EarthMoon.OwnerAccounts
