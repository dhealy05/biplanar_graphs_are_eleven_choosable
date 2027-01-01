import EarthMoon.Allocation.ClosedPrices
import EarthMoon.Allocation.OpenTriplePrices

/-!
# Pricing closed owners with a lower member of the opposite triangle
-/

namespace EarthMoon.OwnerAccounts

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

namespace LowerTriangle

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
  {x y z w a b r t : M.Vert} {i : Fin 2} {K : Finset M.Vert}

private structure Case (P : PreliminaryClassification C) (x : M.Vert) (i : Fin 2)
    (K : Finset M.Vert) : Prop extends Short P x, LowerTriangle C x i K

private noncomputable abbrev active (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  M.doubles.filter ((C.layerGraph i).Adj x)

private lemma Case.sub (h : Case P x i K) : ∀ w ∈ K, DX M x w := fun w hw =>
  ⟨(h.link.2.2.1 w hw).1,C.subY _ ((h.link.2.1 w).mpr hw)⟩

private lemma Case.off (h : Case P x i K) (xw : (C.layerGraph i).Adj x w) : w ∉ K := by
  intro k
  have l := (h.link.2.1 w).mpr k
  have hd := SimpleGraph.disjoint_left.mp C.layers_disjoint (x := x) (y := w)
  fin_cases i
  · exact hd xw l
  · exact hd l xw

private lemma Case.on (h : Case P x i K) (xw : M.Y.Adj x w) (nw : w ∉ K) :
    (C.layerGraph i).Adj x w := by
  rw [← C.layers_sup, sup_adj] at xw
  have ne := mt (h.link.2.1 _).mp nw
  fin_cases i
  · exact xw.resolve_right ne
  · exact xw.resolve_left ne

private lemma dx (hw : w ∈ active C x i) : DX M x w :=
  ⟨(mem_filter.mp (mem_filter.mp hw).1).2,C.subY _ (mem_filter.mp hw).2⟩

private lemma Case.less (h : Case P x i K) (hw : w ∈ K) : M.load w < M.load x := by
  rw [(h.lower _ hw).1]
  exact h.positive

private lemma Case.raise (h : Case P x i K) (xw : (C.layerGraph i).Adj x w) :
    M.load x ≤ M.load w := h.higher w (C.subY _ xw) (h.off xw)


private lemma Case.separate (h : Case P x i K) (xw : (C.layerGraph i).Adj x w)
    (ha : a ∈ K) : ¬M.Y.Adj a w :=
  (lower_neighbor_release M x a h.iso (h.sub a ha).2 (h.less ha)).2.2.1 w
    (C.subY _ xw) (h.positive.trans_le (h.raise xw))

private lemma Case.drop (h : Case P x i K) : ∃ k ∈ K, ∃ R, Lower.Drop M x k R := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < K.card by rw [h.link.1];decide)
  exact ⟨k,hk,Lower.drop_at h.toShort (h.sub _ hk).2 (h.less hk)⟩

private lemma Case.count (h : Case P x i K) :
    (active C x i).card + (neighbors M x).card + M.load x = 8 := by
  have eq : M.doubles.filter (M.Y.Adj x) = active C x i ∪ K := by
    ext v
    rw [mem_union,mem_filter]
    constructor
    · rintro ⟨d,xv⟩
      exact or_iff_not_imp_right.mpr (fun n => mem_filter.mpr ⟨d,h.on xv n⟩)
    · rintro (g|k)
      · exact ⟨(mem_filter.mp g).1,(dx g).2⟩
      · exact ⟨mem_filter.mpr ⟨mem_univ _,(h.sub _ k).1⟩,(h.sub _ k).2⟩
  have dis : Disjoint (active C x i) K :=
    disjoint_left.mpr fun _ g => h.off (mem_filter.mp g).2
  have cnt := PoorPairs.double_count h.iso
  rw [eq,card_union_of_disjoint dis,h.link.1] at cnt
  unfold neighbors
  omega


private lemma Case.bound (h : Case P x i K) : M.load x ≤ 3 := by
  by_contra! g
  let A := NFinset (C.layerGraph i) x
  have eq : A = active C x i ∪ neighbors M x := by
    ext v
    rw [mem_union,show A = (C.layerGraph i).neighborFinset x from rfl,mem_neighborFinset]
    constructor
    · intro e
      rcases Lower.kind h.toShort (C.subY _ e) with hz|hw
      · exact .inr hz
      · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw.1⟩,e⟩)
    · exact fun m => m.elim (fun k => (mem_filter.mp k).2) (h.all _)
  have dis : Disjoint (active C x i) (neighbors M x) :=
    disjoint_left.mpr fun _ p q => Lower.away (dx p) q rfl
  have n : A.card + M.load x = 8 := by
    rw [eq,card_union_of_disjoint dis,h.count]
  have high (v) (hv : v ∈ A) := h.raise ((mem_neighborFinset _ _ _).mp hv)
  have ad (v) (hv : v ∈ A) := C.subY i ((mem_neighborFinset _ _ _).mp hv)
  refine Lower.heavy_forbidden h.toShort (insert x A) ?_ g ?_ ?_
  · have nx : x ∉ A := fun k => (ad x k).ne rfl
    rw [card_insert_of_notMem nx]
    omega
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact le_rfl
    · exact high _ hy
  · intro a ha b hb ab
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
    · exact (ab rfl).elim
    · exact ad _ hb
    · exact (ad _ ha).symm
    exact Lower.heavy_clique h.toShort (ad _ ha) (ad _ hb) (g.trans_le (high _ ha))
      (g.trans_le (high _ hb)) ab


private lemma Case.endpoint (h : Case P x i K) (hw : w ∈ active C x i)
    (v : M.Vert) (hv : v ∈ neighbors M x) : ∃ z ∈ neighbors M x, z ≠ v ∧ M.Y.Adj z w := by
  by_contra! n
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((neighbors M x).erase v).card by
    have := h.three
    rw [card_erase_of_mem hv]
    omega)
  obtain ⟨bv,hb⟩ := mem_erase.mp hb
  have wv := Lower.away (dx hw) hv
  let A (a) := a = w ∨ M.Y.Adj a w
  have step (a t) (xa : (C.layerGraph i).Adj x a) (xt : (C.layerGraph i).Adj x t)
      (av : a ≠ v) (_ : t ≠ v) (e : M.Y.Adj a t) (ha : A a) : A t := by
    rcases ha with rfl|aw
    · exact .inr e.symm
    rcases Lower.kind h.toShort (C.subY _ xa) with ca|da
    · exact (n _ ca av aw).elim
    exact or_iff_not_imp_left.mpr (h.clear a (mem_filter.mpr ⟨mem_univ _,da.1⟩)
      da.2 xa ⟨C.subY _ xt,e⟩ ⟨(dx hw).2,aw⟩)
  exact n b hb bv ((Five.walk h.closed v A step (mem_filter.mp hw).2
    (h.all b hb) wv bv (.inl rfl)).resolve_left (Lower.away (dx hw) hb).symm)


private lemma Case.two (h : Case P x i K) (hw : w ∈ active C x i) :
    ∃ z ∈ neighbors M x, ∃ t ∈ neighbors M x,
      z ≠ t ∧ M.Y.Adj z w ∧ M.Y.Adj t w := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (neighbors M x).card by have := h.three;omega)
  obtain ⟨t,ht,_,tw⟩ := h.endpoint hw v hv
  obtain ⟨z,hz,zt,zw⟩ := h.endpoint hw t ht
  exact ⟨_,hz,_,ht,zt,zw,tw⟩

private lemma Case.cap (h : Case P x i K) (hz : z ∈ neighbors M x) (lo : M.IsLowCenter z) :
    M.unitDeg z + ((active C x i).filter (M.Y.Adj z)).card ≤ 4 := by
  obtain ⟨k,hk,_⟩ := h.drop
  have v := (charged_residual_double_at_most_three_units M).2 x k z h.iso (h.sub _ hk).2
    (h.less hk) lo (fun e => h.off (h.all z hz) (e.symm ▸ hk)) (center_neighbor hz).2
    (.inl (h.positive.trans_le (h.raise (h.all _ hz))))
  refine le_trans (Nat.add_le_add_left (card_le_card ?_) _) v
  intro w hw
  obtain ⟨hw,zw⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_univ _,fun e => h.off (mem_filter.mp hw).2 (e.symm ▸ hk),
    (dx hw).1,zw,(dx hw).2⟩

private lemma Case.half (h : Case P x i K) (hz : z ∈ neighbors M x)
    (hw : w ∈ active C x i) (zw : M.Y.Adj z w) : 1/2 ≤ price P z x := by
  by_contra! e
  obtain ⟨lo,l,_⟩ := h.toShort.poor hz e
  have q := h.cap hz lo
  have := card_pos.mpr (show ((active C x i).filter (M.Y.Adj z)).Nonempty
    from ⟨w,mem_filter.mpr ⟨hw,zw⟩⟩)
  omega


private lemma Case.private (h : Case P x i K) (ha : a ∈ active C x i)
    (g : 2 ≤ M.load x ∨ ∃ b ∈ active C x i, M.Y.Adj a b) :
    M.IsPrivateTo a x := by
  obtain ⟨k,hk,R,d⟩ := h.drop
  let f (a) (ha : a ∈ active C x i) : R.FVert :=
    ⟨a,(d.mem _).mpr ⟨(dx ha).2.ne',fun e => h.off (mem_filter.mp ha).2 (e.symm ▸ hk)⟩⟩
  let A := f a ha
  have ua : R.IsCUnit A := d.unit (dx ha)
  intro y hy
  refine ⟨fun ay => ?_,fun e => e.symm ▸ (dx ha).2.symm⟩
  by_contra ne
  have yk : y ≠ k := fun e => Owners.nonunit (h.sub k hk).1 (e ▸ hy)
  let Y : R.FVert := ⟨y,(d.mem y).mpr ⟨ne,yk⟩⟩
  have uy : R.IsCUnit Y := by
    have c := demandDrop M R d.mem d.charge d.xy Y
    rw [ite_eq_right (c := M.Y.Adj x Y.val) (h.iso.2 y hy),show M.demand Y.val = 1 from hy] at c
    exact (by simpa only [add_zero] using c.symm : R.cDemand Y = 1)
  rcases g with l|⟨b,hb,ab⟩
  · have v := (d.edge A Y ua uy ay).1
    rw [d.charge] at v
    have e : 2 ≤ M.load A.val := l.trans (h.raise (mem_filter.mp ha).2)
    omega
  · have eq : b = y := congrArg Subtype.val
      (d.matching h.toShort A (f b hb) Y ua (d.unit (dx hb)) uy ab ay)
    exact Owners.nonunit (dx hb).1 (eq.symm ▸ hy)


private lemma Case.twoThirds (h : Case P x i K) (hz : z ∈ neighbors M x)
    (ha : a ∈ active C x i) (hb : b ∈ active C x i) (ab : a ≠ b)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b)
    (g : 2 ≤ M.load x ∨ M.Y.Adj a b) : 2/3 ≤ price P z x := by
  by_cases lo : M.IsLowCenter z
  · have n : 2 ≤ ((active C x i).filter (M.Y.Adj z)).card :=
      one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,za⟩,b,mem_filter.mpr ⟨hb,zb⟩,ab⟩
    have r := h.cap hz lo
    have l : 1 ≤ M.unitDeg z := card_pos.mpr ⟨x,mem_inter.mpr
      ⟨(mem_neighborFinset _ _ _).mpr (center_neighbor hz).2.symm,
        mem_filter.mpr ⟨mem_univ _,h.iso.1⟩⟩⟩
    have p := (h.toShort.low hz lo).1
    have k : 4 ≤ lowSixths C z x := by
      simp only [lowSixths,h.toShort.full hz,and_self,or_true,and_true]
      split_ifs <;> omega
    have v : (4 : ℚ) ≤ lowSixths C z x := by exact_mod_cast k
    linarith
  have v : 3 ≤ M.demand z := (center_neighbor hz).1
  have hh : 4 ≤ M.demand z := by
    unfold LoadedMinFailure.IsLowCenter at lo
    omega
  have halves := whole_halves C h.iso.1 (center_neighbor hz).2 {a,b} (by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨(dx ha).1,za,.inl (h.private ha (g.imp_right fun e => ⟨_,hb,e⟩))⟩
    obtain rfl := mem_singleton.mp hw
    exact ⟨(dx hb).1,zb,.inl (h.private hb (g.imp_right fun e => ⟨_,ha,e.symm⟩))⟩)
  rw [card_pair ab] at halves
  have k : (6 : ℚ) ≤ centerHalves C z x := by exact_mod_cast halves
  linarith only [k,(high_price P x z hh).1]



private noncomputable abbrev countAt (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2)
    (z : M.Vert) := ((active C x i).filter fun w => w ∈ flanks C x z).card

private def Unpaired (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  ∀ a ∈ active C x i, ∀ b ∈ active C x i, ¬M.Y.Adj a b

private lemma Case.angle (h : Case P x i K) (n : Unpaired C x i) :
    (∑ z ∈ neighbors M x, countAt C x i z) = (active C x i).card * 2 := by
  let A := active C x i
  let N := neighbors M x
  have sub (w) (hw : w ∈ A) : flanks C x w ⊆ N := by
    intro t ht
    obtain ⟨xt,wt,_⟩ := Five.flank_layer (mem_filter.mp hw).2 ht
    rcases Lower.kind h.toShort (C.subY _ xt) with c|d
    · exact c
    · exact (n w hw t (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,d.1⟩,xt⟩) wt).elim
  have card (w) (hw : w ∈ A) :
      2 = (N.filter (fun z => w ∈ flanks C x z)).card := by
    have eq : N.filter (fun z => w ∈ flanks C x z) = flanks C x w := by
      ext z
      exact ⟨fun k => Lower.symm_flank (mem_filter.mp k).2,
        fun k => mem_filter.mpr ⟨sub w hw k,Lower.symm_flank k⟩⟩
    rw [eq,flank_card,full_spoke h.closed (dx hw).2]
  have e := sum_congr (s₁ := A) rfl card
  simp only [card_filter] at e
  rw [sum_comm] at e

  rw [sum_const,smul_eq_mul] at e
  simp only [countAt,card_filter]
  unfold A N at e
  rw [card_filter (s := M.doubles)] at e
  exact e.symm

private lemma countBound (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2)
    (z : M.Vert) : countAt C x i z ≤ 2 :=
  (card_le_card (show (active C x i).filter (· ∈ flanks C x z) ⊆ flanks C x z
    from fun _ m => (mem_filter.mp m).2)).trans ((flank_card C x z).le.trans (spoke_bound C x z))

private lemma Case.no_double (h : Case P x i K) {k : M.Vert} (hk : k ∈ K)
    (ha : DX M x a) (hb : DX M x b) (ak : a ≠ k) (bk : b ≠ k)
    (ab : M.Y.Adj a b) (zx : z ≠ x) (zk : z ≠ k)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b) :
    M.demand z ≠ 2 + (if M.Y.Adj x z then 1 else 0) := by
  obtain ⟨R,d⟩ := Lower.drop_at h.toShort (h.sub _ hk).2 (h.less hk)
  let Z : R.FVert := ⟨z,(d.mem _).mpr ⟨zx,zk⟩⟩
  let A : R.FVert := ⟨a,(d.mem _).mpr ⟨ha.2.ne',ak⟩⟩
  let B : R.FVert := ⟨b,(d.mem _).mpr ⟨hb.2.ne',bk⟩⟩
  intro dem
  have cz : R.IsCDouble Z := by
    have u := demandDrop M R d.mem d.charge d.xy Z
    change M.demand z = R.cDemand Z + (if M.Y.Adj x z then 1 else 0) at u
    change R.cDemand Z = 2
    omega
  exact (excess_twelve_unit_cliques_and_double_indep M R d.H).2 Z A B cz
    (d.unit ha) (d.unit hb) za zb ab

private lemma Case.rich (h : Case P x i K) (hz : z ∈ neighbors M x)
    (ha : a ∈ active C x i) (hb : b ∈ active C x i) (ab : a ≠ b)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b)
    (g : M.load x = 3 ∨ M.Y.Adj a b) : 5/6 ≤ price P z x := by
  have xz := (center_neighbor hz).2
  have v : 3 ≤ M.demand z := (center_neighbor hz).1
  have hh : 4 ≤ M.demand z := by
    by_contra! lo
    by_cases e : M.Y.Adj a b
    · obtain ⟨k,hk,_⟩ := h.drop
      refine h.no_double hk (dx ha) (dx hb)
        (fun p => h.off (mem_filter.mp ha).2 (p.symm ▸ hk))
        (fun p => h.off (mem_filter.mp hb).2 (p.symm ▸ hk)) e xz.ne'
        (fun p => h.off (h.all _ hz) (p.symm ▸ hk)) za zb ?_
      rw [ite_eq_left xz]
      omega
    have := g.resolve_right e
    have := h.raise (mem_filter.mp ha).2
    have := h.raise (mem_filter.mp hb).2
    have := (low_center_two_mark_suppression M z x a b (show M.demand z = 3 by omega)
      h.iso.1 xz.symm ab e (dx ha).2 (dx hb).2 za zb).1
    omega
  have p : 2 ≤ M.load x ∨ M.Y.Adj a b := g.imp_left (by omega)
  have halves := whole_halves C h.iso.1 xz {a,b} (by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨(dx ha).1,za,.inl (h.private ha (p.imp_right fun e => ⟨_,hb,e⟩))⟩
    obtain rfl := mem_singleton.mp hw
    exact ⟨(dx hb).1,zb,.inl (h.private hb (p.imp_right fun e => ⟨_,ha,e.symm⟩))⟩)
  rw [card_pair ab] at halves
  have k : (6 : ℚ) ≤ centerHalves C z x := by exact_mod_cast halves
  have rs : x ∈ raisedSpokes C z := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.iso.1⟩,
    by omega, h.positive.trans_le (h.raise (h.all z hz))⟩
  unfold price fourPrice
  rw [ite_eq_left hh,ite_eq_left rs]
  split_ifs <;> linarith only [k]


private lemma Case.unpaired (h : Case P x i K) : Unpaired C x i := by
  intro a ha b hb ab
  obtain ⟨z,hz,t,ht,zt,za,ta⟩ := h.two ha
  have rich (z) (hz : z ∈ neighbors M x) (za : M.Y.Adj z a) : 5/6 ≤ price P z x := by
    have zb := h.clear a (mem_filter.mp ha).1 (dx ha).2 (mem_filter.mp ha).2
      ⟨(center_neighbor hz).2,za.symm⟩ ⟨(dx hb).2,ab⟩ (Lower.away (dx hb) hz).symm
    exact h.rich hz ha hb ab.ne za zb (.inr ab)
  have e := h.toShort.bonus {z,t} (insert_subset hz (singleton_subset_iff.mpr ht))
  rw [sum_pair zt] at e
  have n : (3:ℚ) ≤ (neighbors M x).card := by exact_mod_cast h.three
  linarith only [e,n,rich z hz za,rich t ht ta]

private lemma Case.bonus (h : Case P x i K) (hz : z ∈ neighbors M x) (g : M.load x = 3) :
    5/12 ≤ price P z x + bonusPrice M z x := by
  by_cases q : price P z x < 1/2
  · obtain ⟨lo,l,_⟩ := h.toShort.poor hz q
    have n := h.cap hz lo
    have p := h.raise (h.all _ hz)
    obtain ⟨a,b,ne,e⟩ := Lower.two_flanks h.toShort (center_neighbor hz).2
    have mem (w) (hw : w ∈ flanks C x z) : w ∈ NFinset M.Y z ∩ M.centers := by
      obtain ⟨xw,zw,_⟩ := Five.flank_layer (h.all _ hz) hw
      rcases Lower.kind h.toShort (C.subY _ xw) with cw|dw
      · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr zw,(mem_filter.mp cw).1⟩
      · exact (q.not_ge (h.half hz (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,dw.1⟩,xw⟩) zw)).elim
    have c : 2 ≤ M.centerDeg z := one_lt_card.mpr
      ⟨a,mem a (by simp [e]),b,mem b (by simp [e]),ne⟩
    have b : bonusPrice M z x = 1/12 :=
      ite_eq_left ⟨lo,by omega,by omega,c,(center_neighbor hz).2.symm⟩
    linarith only [h.toShort.third hz,b]
  linarith only [q,bonus_nonneg M z x]


private lemma Case.point (h : Case P x i K) (u v : ℕ)
    (u0 : u ≤ 4 ∨ (u ≤ 5 ∧ M.load x = 3)) (u1 : u + v ≤ 6)
    (u2 : u + v * 2 ≤ 4 + 2 * M.load x)
    (z : M.Vert) (hz : z ∈ neighbors M x) :
    (u : ℚ) + (v : ℚ) * countAt C x i z ≤ 12 * (price P z x + bonusPrice M z x) := by
  have bonus := bonus_nonneg M z x
  have u2' : (u : ℚ) + (v : ℚ) * 2 ≤ 4 + 2 * (M.load x : ℚ) := by exact_mod_cast u2
  by_cases q : countAt C x i z = 0
  · rw [q,Nat.cast_zero,mul_zero,add_zero]
    rcases u0 with lu|⟨lu,g⟩
    · have t : (u : ℚ) ≤ 4 := by exact_mod_cast lu
      linarith only [bonus,t,h.toShort.third hz]
    · have t : (u : ℚ) ≤ 5 := by exact_mod_cast lu
      linarith only [t,h.bonus hz g]
  have half : 1/2 ≤ price P z x := by
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero q)
    exact h.half hz (mem_filter.mp ha).1 (flank_info (mem_filter.mp ha).2).1
  have cnt := countBound C x i z
  by_cases t : countAt C x i z = 1
  · have t' : (u : ℚ) + v ≤ 6 := by exact_mod_cast u1
    rw [t,Nat.cast_one,mul_one]
    linarith only [bonus,t',half]
  have eq : countAt C x i z = 2 := by omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < countAt C x i z by omega)
  obtain ⟨ha,fa⟩ := mem_filter.mp ha
  obtain ⟨hb,fb⟩ := mem_filter.mp hb
  have za := (flank_info fa).1
  have zb := (flank_info fb).1
  rw [eq,Nat.cast_ofNat]
  have := h.positive
  have := h.bound
  have alt : M.load x = 1 ∨ M.load x = 2 ∨ M.load x = 3 := by omega
  rcases alt with g|g|g <;> rw [g] at u2' <;> norm_num at u2'
  · linarith only [bonus,u2',half]
  · linarith only [bonus,u2',h.twoThirds hz ha hb ab za zb (.inl (by omega))]
  · linarith only [bonus,u2',h.rich hz ha hb ab za zb (.inl g)]


private lemma Case.linear (h : Case P x i K) (u v : ℕ)
    (u0 : u ≤ 4 ∨ (u ≤ 5 ∧ M.load x = 3)) (u1 : u + v ≤ 6)
    (u2 : u + v * 2 ≤ 4 + 2 * M.load x)
    (goal : 22 ≤ (neighbors M x).card * u + v * ((active C x i).card * 2)) :
    11/6 ≤ (∑ z ∈ neighbors M x, price P z x) + ∑ z ∈ M.centers, bonusPrice M z x := by
  have q := sum_le_sum (h.point u v u0 u1 u2)
  rw [sum_add_distrib, sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,h.angle h.unpaired,
    ← mul_sum,sum_add_distrib] at q
  have b := sum_le_sum_of_subset_of_nonneg (f := fun z => bonusPrice M z x)
    (show neighbors M x ⊆ M.centers from filter_subset _ _) (fun z _ _ => bonus_nonneg M z x)
  have k := Nat.cast_le (α := ℚ) |>.mpr goal
  push_cast at k q
  linarith only [k,q,b]


private lemma Case.direct (h : Case P x i K) :
    11/6 ≤ (∑ z ∈ neighbors M x, price P z x) + ∑ z ∈ M.centers, bonusPrice M z x := by
  have angle := h.angle h.unpaired
  have bound := sum_le_sum (s := neighbors M x) (fun z _ => countBound C x i z)
  rw [angle,sum_const,smul_eq_mul] at bound
  have := h.count
  have := h.positive
  have := h.bound
  have := h.three
  have alt : M.load x = 1 ∨ M.load x = 2 ∨ M.load x = 3 := by omega
  rcases alt with g|g|g
  · apply h.linear 4 1 <;> omega
  · apply h.linear 4 2 <;> omega
  by_cases t : (neighbors M x).card = 3
  · apply h.linear 2 4 <;> omega
  · apply h.linear 5 1 <;> omega


private lemma Case.exterior (h : Case P x i K)
    (clear : ¬ ∃ d ∈ K, d ∈ C.oppositeDoubles (1-i) (G C P (1-i))) :
    1/6 ≤ ∑ z ∈ M.centers \ neighbors M x, price P z x := by
  let E := M.centers \ neighbors M x
  have each (a) (ha : a ∈ K) : 1 ≤ (E.filter (M.Y.Adj a)).card := by
    obtain ⟨b,hb,k,hk,ba,ka,bk⟩ := other_two h.link.1 ha
    obtain ⟨v,hv,vx,av,bv⟩ :=
      (OpenTriple.opposite_edge P h.closed h.link (fun w hw => (h.lower w hw).2)
        h.tri ha hb ba.symm).resolve_left clear
    have xv : ¬ M.Y.Adj x v := fun e => h.separate (h.on e hv) ha av
    have dv := h.no_double hk (h.sub _ ha) (h.sub _ hb) ka.symm bk
      (h.link.2.2.2 ha hb ba.symm) vx (fun e => hv (e.symm ▸ hk)) av.symm bv.symm
    rw [ite_eq_right xv] at dv
    have nv : M.demand v ≠ 1 := fun e => vx (((h.lower a ha).2 v e).mp av)
    have pv := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).1
    have cv : M.IsCenterVert v := show 3 ≤ M.demand v by omega
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,cv⟩,
      fun p => xv (mem_filter.mp p).2⟩,av⟩⟩
  have num : 3 ≤ ∑ z ∈ E, (K.filter (M.Y.Adj z)).card := by
    have k := sum_le_sum each
    rw [sum_const,smul_eq_mul,h.link.1,mul_one] at k
    simp only [card_filter] at k ⊢
    rw [sum_comm]
    refine k.trans_eq ?_
    exact sum_congr rfl (fun a _ => sum_congr rfl (fun z _ => by rw [adj_comm]))
  have outside (z) (hz : z ∈ E) : ¬M.Y.Adj x z :=
    fun e => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,e⟩)
  have bound := sum_le_sum (s := E) (fun z hz =>
    price_exterior P x h.tri z (outside z hz) (K.filter (M.Y.Adj z))
      (fun w hw => ⟨(h.sub w (mem_filter.mp hw).1).1,(h.lower w (mem_filter.mp hw).1).2,
        (mem_filter.mp hw).2.symm⟩))
  simp only [div_eq_mul_inv,← sum_mul] at bound
  have k := Nat.cast_le (α := ℚ) |>.mpr num
  push_cast at k
  change 1/6 ≤ ∑ z ∈ E, price P z x
  linarith only [k,bound]

end LowerTriangle

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x : M.Vert} {i : Fin 2} {K : Finset M.Vert}

/-- Active link prices cover eleven sixths. The remaining sixth comes from
    the three opposite edges, either via a gap or via exterior contacts. -/
theorem Short.lower_paid (s : Short P x) (W : Witnesses P)
    (lower : LowerTriangle C x i K) (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (hd : ∀ ℓ, (sys ℓ).dDoubles = C.oppositeDoubles ℓ (G C P ℓ)) :
    2 ≤ ((∑ z ∈ M.centers, price P z x) +
      ∑ ℓ, ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x) +
      ∑ z ∈ M.centers, bonusPrice M z x := by
  have h : LowerTriangle.Case P x i K := ⟨s,lower⟩
  have credit_nonneg (ℓ) :
      0 ≤ ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x := by
    unfold ownerCredit
    dsimp only
    split <;> positivity
  have e := sum_sdiff (show neighbors M x ⊆ M.centers from filter_subset _ _) (f := fun z => price P z x)
  by_cases clear : ∃ d ∈ K, d ∈ C.oppositeDoubles (1-i) (G C P (1-i))
  · obtain ⟨d,hd',k⟩ := clear
    let ℓ := 1-i
    have h0 : (1/3:ℚ) ≤ ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x := by
      have n : 1 ≤ ((sys ℓ).dDoubles.filter (fun w => M.IsPrivateTo w x)).card := by
        rw [hd]
        exact card_pos.mpr ⟨d,mem_filter.mpr ⟨k,(h.lower d hd').2⟩⟩
      have t : (1:ℚ)/3 ≤
          (((sys ℓ).dDoubles.filter (fun w => M.IsPrivateTo w x)).card : ℚ) / 3 :=
        div_le_div_of_nonneg_right (by exact_mod_cast n) (by norm_num)
      unfold ownerCredit
      dsimp only [seed]
      refine le_add_of_nonneg_of_le ?_ t
      split <;> positivity
    have one := h0.trans (single_le_sum (s := univ) (fun i _ => credit_nonneg i)
      (mem_univ ℓ))
    have base := sum_le_sum_of_subset_of_nonneg (f := fun z => price P z x)
      (show neighbors M x ⊆ M.centers from filter_subset _ _) (fun z _ _ => price_nonneg P z x)
    linarith only [one,base,h.direct]
  have cr := sum_nonneg (s := univ) (fun i _ => credit_nonneg i)
  linarith only [e,h.direct,h.exterior clear,cr]

end EarthMoon.OwnerAccounts
