import EarthMoon.Allocation.PairPrivate
import EarthMoon.Allocation.SharedRuns

/-!
# Closed four-center owners at load zero

Two adjacent center spokes use two of the eight center flanks. In the split
case this leaves precisely six flanks for three runs of lengths at most three.
For a concentrated owner we instead use the clique neighborhoods of unmarked
doubles.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x y z a b c d r u v w t : M.Vert} {i j : Fin 2}

namespace FourZero

structure Basic (P : PreliminaryClassification C) (x : M.Vert) : Prop where
  s : Short P x
  four : (neighbors M x).card ≤ 4
  g : M.load x = 0
  no4 : ∀ i, ∀ a b c d, [a,b,c,d].Nodup →
    (∀ w ∈ [a,b,c,d], DX M x w ∧ (C.layerGraph i).Adj x w) →
    b ∈ flanks C x a → c ∈ flanks C x b → d ∈ flanks C x c → False

private structure Case (P : PreliminaryClassification C) (x : M.Vert) : Prop extends Basic P x where
  n : (neighbors M x).card = 4
  clear : ∀ i, (∀ z ∈ neighbors M x, (C.layerGraph i).Adj x z) →
    ∀ w, DX M x w → (C.layerGraph i).Adj x w →
      M.Y.IsClique {u | M.Y.Adj x u ∧ M.Y.Adj w u}

private lemma Basic.m (h : Basic P x) : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y := by
  intro y _
  rw [h.g]
  exact Nat.zero_le _

private noncomputable abbrev dbl (M : LoadedMinFailure D) (x : M.Vert) :=
  M.doubles.filter (M.Y.Adj x)

private lemma dbl_mem : a ∈ dbl M x ↔ DX M x a := by
  simp [dbl,LoadedMinFailure.doubles,DX]

open SplitZero (ne_center flip)

private lemma Case.count (h : Case P x) : (dbl M x).card = 7 := by
  have hd := PoorPairs.double_count h.s.iso
  have n := h.n
  have g := h.g
  unfold neighbors at n
  unfold dbl
  omega

lemma Basic.base (h : Basic P x) : SplitZero.Case P x (neighbors M x).card :=
  ⟨h.s,rfl,⟨h.s.three,h.four⟩,h.g,h.no4⟩

lemma Basic.kind (h : Basic P x) (xa : M.Y.Adj x a) :
    DX M x a ∨ a ∈ neighbors M x := h.base.kind xa

private lemma Basic.claim (h : Basic P x) (hz : z ∈ cheap P x)
    (da : DX M x a) (db : DX M x b) (za : M.Y.Adj z a) (zb : M.Y.Adj z b) (ab : a ≠ b) :
    a ∈ claims M z x := by
  have cz := (mem_filter.mp hz).1
  have xz := (center_neighbor cz).2
  obtain ⟨lo,_,_⟩ := h.s.poor cz (mem_filter.mp hz).2
  refine mem_claims.mpr ⟨za,da.1,.inr ⟨xz.symm,?_⟩⟩
  intro y dy zy
  refine ⟨fun ay => by_contra fun yx => ?_,fun e => e.symm ▸ da.2.symm⟩
  have e := h.s.poor_clique hz ⟨da.2,za⟩ ⟨db.2,zb⟩ ab
  have yb := PoorPairs.missing h.s.iso.1 dy (Ne.symm yx) (h.s.iso.2 y dy)
    db.1 da.1 db.2 da.2 ay.symm e.symm
  have cl := PoorPairs.pair_clique h.s.iso lo xz.symm da.1 db.1 za zb da.2 db.2
    e dy yx zy ay.symm yb
  let K := dbl M x \ {a,b}
  have sub (w) (hw : w ∈ K) := dbl_mem.mp (mem_sdiff.mp hw).1
  have good (w) (hw : w ∈ K) : M.Y.Adj x w ∧ w ≠ z ∧ w ≠ a ∧ w ≠ b :=
    ⟨(sub w hw).2,(ne_center (sub w hw) cz).symm,by simpa using (mem_sdiff.mp hw).2⟩
  have le := unit_double_neighbors_clique_le_three M x h.s.iso.1 K sub
    (fun _ hi _ hj => cl (good _ hi) (good _ hj))
  have l := le_card_sdiff ({a,b} : Finset M.Vert) (dbl M x)
  rw [card_pair ab] at l
  have n := h.four
  have g := h.g
  have hd := PoorPairs.double_count h.s.iso
  unfold neighbors at n
  unfold K dbl at le
  unfold dbl at l
  omega

private lemma exchange (C : TwoLayerCompletion M) (x : M.Vert) (A B : Finset M.Vert) :
    (∑ a ∈ A, (flanks C x a ∩ B).card) =
      ∑ b ∈ B, (flanks C x b ∩ A).card := by
  simp only [inter_comm (flanks C x _) _,← filter_mem_eq_inter,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun v _ => if_congr flip rfl rfl

private lemma Case.more_cheap (h : Case P x) (hz : z ∈ neighbors M x)
    (pay : 2 / 3 ≤ price P z x) : 2 ≤ (cheap P x).card := by
  let B := neighbors M x \ cheap P x
  have nz : z ∉ cheap P x := fun e => by linarith only [pay,(mem_filter.mp e).2]
  have bz : z ∈ B := mem_sdiff.mpr ⟨hz,nz⟩
  have k := h.s.bonus B (show B ⊆ neighbors M x from sdiff_subset)
  rw [h.n,← add_sum_erase B _ bz] at k
  have g : (∑ _v ∈ B.erase z, (1/6:ℚ)) ≤ ∑ v ∈ B.erase z, (price P v x - 1/3) := by
    apply sum_le_sum
    intro v hv
    obtain ⟨hv,n⟩ := mem_sdiff.mp (mem_of_mem_erase hv)
    have t : ¬price P v x < 1/2 := fun e => n (mem_filter.mpr ⟨hv,e⟩)
    linarith
  rw [sum_const,nsmul_eq_mul] at g
  have small : (B.erase z).card < 2 := by
    exact_mod_cast (show ((B.erase z).card : ℚ) < 2 by push_cast at k; linarith only [pay,g,k])
  have e : B.card + (cheap P x).card = (neighbors M x).card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  rw [card_erase_of_mem bz] at small
  rw [h.n] at e
  omega

private lemma Case.lone (h : Case P x) (hz : z ∈ neighbors M x) (pay : 1 ≤ price P z x) :
    False := by
  have k := h.s.bonus {z} (singleton_subset_iff.mpr hz)
  rw [h.n,sum_singleton] at k
  push_cast at k
  linarith

lemma Basic.mark (h : Basic P x) (hz : z ∈ neighbors M x)
    (p : price P z x < 2/3) (lo : M.IsLowCenter z)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (za : M.Y.Adj z a)
    (zb : M.Y.Adj z b) (ab : a ≠ b) (miss : ¬ M.Y.Adj a b)
    (dw : DX M x w) (zw : M.Y.Adj z w) (wa : w ≠ a) (wb : w ≠ b) : False := by
  have nu (y) (xy : M.Y.Adj x y) : ¬ M.IsUnitVert y := fun e => h.s.iso.2 y e xy
  have xz := (center_neighbor hz).2
  obtain ⟨_,k⟩ := (attached_leaf_zero_charge_and_low_common_pair M).2 x z a b h.s.iso.1 lo
    xz (nu a xa) (nu b xb) ab miss xa xb za zb
  have ux : x ∈ NFinset M.Y z ∩ M.units :=
    mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,h.s.iso.1⟩⟩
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

private lemma Case.low_pair (h : Case P x) (hz : z ∈ neighbors M x)
    (p : price P z x < 2/3) (lo : M.IsLowCenter z) (ns : ¬ M.Y.IsClique {w | M.Y.Adj x w ∧ M.Y.Adj z w})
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

noncomputable abbrev Dbl (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  M.doubles.filter ((C.layerGraph i).Adj x)

private lemma distinct_layers (ij : i ≠ j) (xa : (C.layerGraph i).Adj x a) :
    ¬ (C.layerGraph j).Adj x a := by
  intro xb
  have d := SimpleGraph.disjoint_left.mp C.layers_disjoint (x := x) (y := a)
  fin_cases i <;> fin_cases j <;> first | exact ij rfl | exact d xa xb | exact d xb xa

private lemma layerD (h : z ∈ Dbl C x i) :
    DX M x z ∧ (C.layerGraph i).Adj x z :=
  ⟨⟨(mem_filter.mp (mem_filter.mp h).1).2, C.subY _ (mem_filter.mp h).2⟩,(mem_filter.mp h).2⟩

private lemma Case.has_cheap (h : Case P x) : (cheap P x).Nonempty := by
  have := h.s.cheap_card
  have := h.n
  exact card_pos.mp (by omega)

lemma Basic.difference (h : Basic P x) (hz : z ∈ cheap P x)
    (da : DX M x a) (db : DX M x b) (za : M.Y.Adj z a) (zb : M.Y.Adj z b) : a = b :=
  by
    by_contra ab
    obtain ⟨cz,q⟩ := mem_filter.mp hz
    have le := (h.s.poor cz q).2.2 (h.m _ (center_neighbor cz).2)
    exact ab (card_le_one.mp le _ (h.claim hz da db za zb ab) _ (h.claim hz db da zb za (Ne.symm ab)))

lemma Basic.sides (h : Basic P x) (e : M.Y.Adj x w) : (flanks C x w).card = 2 :=
  (flank_card C x w).trans (full_spoke h.s.closed e)

lemma Basic.center_flank (h : Basic P x) (hz : z ∈ cheap P x) :
    ∃ t ∈ neighbors M x, t ∈ flanks C x z := by
  have l := h.sides (center_neighbor (mem_filter.mp hz).1).2
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (flanks C x z).card by omega)
  rcases h.kind (flank_info ha).2.2.1.symm with da|ca
  · rcases h.kind (flank_info hb).2.2.1.symm with db|cb
    · exact (ne (h.difference hz da db (flank_info ha).1 (flank_info hb).1)).elim
    exact ⟨_,cb,hb⟩
  exact ⟨_,ca,ha⟩

private lemma Case.sum2 (h : Case P x) (ht : t ∈ neighbors M x) (hu : u ∈ neighbors M x)
    (tu : t ≠ u) (pt : 2/3 ≤ price P t x) (pu : 2/3 ≤ price P u x) : False := by
  have k := h.s.bonus {t,u} (by simp [insert_subset_iff,ht,hu])
  rw [sum_pair tu,h.n] at k
  linarith

lemma Basic.off (h : Basic P x) (ht : t ∈ neighbors M x) (hi : 4 ≤ M.demand t)
    (dw : DX M x w) (tw : M.Y.Adj t w) (priv : M.IsPrivateTo w x)
    (miss : w ∉ flanks C x t) : 2/3 ≤ price P t x := by
  let F := flanks C x t
  have side (a) (ha : a ∈ F) : 1 ≤ spokeHalves C t a x := by
    have e := flank_info ha
    have nu := show ¬ M.IsUnitVert a from fun hu => h.s.iso.2 _ hu e.2.2.1.symm
    simp only [spokeHalves,nu,e.2,↓reduceIte]
    split <;> decide
  have sub : insert x (insert w F) ⊆ NFinset M.Y t := by
    intro a ha
    apply (mem_neighborFinset _ _ _).mpr
    rcases mem_insert.mp ha with rfl|ha
    · exact (center_neighbor ht).2.symm
    rcases mem_insert.mp ha with rfl|ha
    · exact tw
    · exact (flank_info ha).1
  have e := sum_le_sum_of_subset (f := fun a => spokeHalves C t a x) sub
  have nx : x ∉ insert w F := fun hw =>
    (flank_info ((mem_insert.mp hw).resolve_left dw.2.ne)).2.2.1.ne rfl
  have claim : wholeClaim M t w x := .inl priv
  rw [sum_insert nx,sum_insert miss,show spokeHalves C t x x = 2 by simp [spokeHalves,h.s.iso.1],
    show spokeHalves C t w x = 2 by simp [spokeHalves,Owners.nonunit dw.1,claim]] at e
  have r := sum_le_sum side
  rw [sum_const,show F.card = 2 from h.sides (center_neighbor ht).2] at r
  have k : (6:ℚ) ≤ centerHalves C t x := by
    exact_mod_cast (show 6 ≤ centerHalves C t x from (by norm_num at r; unfold F at r; unfold centerHalves; omega))
  linarith only [k,(high_price P x t hi).1]

private lemma Case.two_private (h : Case P x) (ht : t ∈ neighbors M x) (hi : 4 ≤ M.demand t)
    (da : DX M x a) (db : DX M x b) (ta : M.Y.Adj t a) (tb : M.Y.Adj t b)
    (pa : M.IsPrivateTo a x) (pb : M.IsPrivateTo b x) (ne : a ≠ b) : 2/3 ≤ price P t x := by
  have k := whole_halves C h.s.iso.1 (center_neighbor ht).2 {a,b} (by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨da.1,ta,.inl pa⟩
    rw [mem_singleton.mp hw]
    exact ⟨db.1,tb,.inl pb⟩)
  rw [card_pair ne] at k
  have g : (6:ℚ) ≤ centerHalves C t x := by exact_mod_cast k
  linarith only [g,(high_price P x t hi).1]

private lemma Case.triangle (h : Case P x) (ht : t ∈ neighbors M x)
    (da : DX M x a) (db : DX M x b) (dc : DX M x c)
    (ab : M.Y.Adj a b) (ac : M.Y.Adj a c) (bc : M.Y.Adj b c) (ta : M.Y.Adj t a) :
    M.IsLowCenter t ∧ M.Y.Adj t b ∧ M.Y.Adj t c := by
  let S : Finset M.Vert := {a,b,c}
  have sz : S.card = 3 := by simp [S,ab.ne,ac.ne,bc.ne]
  have sub : ∀ w ∈ S, DX M x w := by simp [S]; exact ⟨da,db,dc⟩
  have cl : M.Y.IsClique (S : Set M.Vert) := by simp [S,ab,ac,bc]
  obtain ⟨dt,xt⟩ := center_neighbor ht
  obtain ⟨all,_,ex⟩ := double_triangle_spokes_exclusive_le_four M x t h.s.iso.1 dt xt
    S sz sub cl ⟨a,by simp [S],ta⟩
  refine ⟨?_,all _ (by simp [S]),all _ (by simp [S])⟩
  by_contra lo
  change M.demand t ≠ 3 at lo
  change 3 ≤ M.demand t at dt
  obtain ⟨p,q⟩ := high_price P x t (by omega)
  apply h.lone ht
  by_cases at4 : M.demand t ≤ 4
  · have k := whole_halves C h.s.iso.1 xt S
      (fun _ hw => ⟨(sub _ hw).1,all _ hw,.inr ⟨xt.symm,ex at4 _ hw⟩⟩)
    rw [sz] at k
    have l : (8:ℚ) ≤ centerHalves C t x := by exact_mod_cast k
    linarith
  have pair : ∃ i j : M.Vert, i ∉ S ∧ j ∉ S ∧ i ≠ j ∧
      M.Y.Adj x i ∧ M.Y.Adj x j ∧ ¬ M.Y.Adj i j := by
    by_contra! no
    have k := unit_double_neighbors_clique_le_three M x h.s.iso.1 (dbl M x \ S)
      (fun _ hw => dbl_mem.mp (mem_sdiff.mp hw).1)
      (fun i hi j hj ij => no i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 ij
        (dbl_mem.mp (mem_sdiff.mp hi).1).2 (dbl_mem.mp (mem_sdiff.mp hj).1).2)
    have := le_card_sdiff S (dbl M x)
    have := h.count
    omega
  have n := double_triangle_two_private_members M x h.s.iso S sz sub cl pair
  have k := whole_halves C h.s.iso.1 xt (S.filter fun w => M.IsPrivateTo w x)
    (fun _ hw => ⟨(sub _ (mem_filter.mp hw).1).1,all _ (mem_filter.mp hw).1,.inl (mem_filter.mp hw).2⟩)
  have l : (6:ℚ) ≤ centerHalves C t x := by
    exact_mod_cast (show 6 ≤ centerHalves C t x by omega)
  linarith only [l,q (by omega)]

lemma Basic.marked (h : Basic P x) (dw : DX M x w)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (wa : M.Y.Adj w a) (wb : M.Y.Adj w b) (ab : a ≠ b) (miss : ¬ M.Y.Adj a b) :
    M.IsPrivateTo w x ∧
      ∀ c, DX M x c → M.Y.Adj w c → c = a ∨ c = b := by
  obtain ⟨_,R,_,_,mem,q,_⟩ := unit_double_two_mark_deletion M x w a b
    h.s.iso.1 dw.1 dw.2 ab miss xa xb wa wb
  constructor
  · intro y hy
    refine ⟨fun wy => by_contra fun ne => ?_, fun e => e.symm ▸ dw.2.symm⟩
    have xy := h.s.iso.2 y hy
    let Y : R.FVert := ⟨y,(mem _).mpr ⟨ne,wy.ne',fun e => xy (e.symm ▸ xa),fun e => xy (e.symm ▸ xb)⟩⟩
    have p : 1 ≤ R.cDemand Y := R.pos_demands Y
    rw [four_demand R dw.2 ab xa xb wa.ne wb.ne mem Y (q Y)] at p
    simp [Y,bit,wy,show M.demand y = 1 from hy] at p
    omega
  · intro c dc wc
    refine or_iff_not_imp_left.mpr fun ca => by_contra fun cb => ?_
    exact (master_nonedge_merger_suppression M x w a b ∅ h.s.iso.1 dw.1 dw.2 ab miss xa xb wa wb
      (by simp) (by simp)).2.2.1 c ca cb dc.1 ⟨dc.2,wc⟩

private lemma Case.small_cycle (h : Case P x) (none : ∀ u, (C.layerGraph i).Adj x u → DX M x u) :
    (Dbl C x i).card ≤ 3 := by
  by_contra! n
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (Dbl C x i).card by omega)
  obtain ⟨db,xb⟩ := layerD hb
  obtain ⟨a,c,ac,e⟩ := card_eq_two.mp (h.sides db.2)
  have ba : a ∈ flanks C x b := by simp [e]
  have bc : c ∈ flanks C x b := by simp [e]
  have xa := (Five.flank_layer xb ba).1
  have xc := (Five.flank_layer xb bc).1
  have cb := flip.mp bc
  have ab := flip.mp ba
  have ca : a ∈ flanks C x c := by
    by_contra na
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((flanks C x c).erase b).card by
      rw [card_erase_of_mem cb,h.sides (C.subY _ xc)]; decide)
    obtain ⟨db,cd⟩ := mem_erase.mp hd
    have xd := (Five.flank_layer xc cd).1
    have ad : a ≠ d := fun f => na (f.symm ▸ cd)
    apply h.no4 i a b c d _ _ ab bc cd
    · simp [(flank_info ab).1.ne,ac,ad,(flank_info bc).1.ne,db.symm,(flank_info cd).1.ne]
    · intro w hw
      have : (C.layerGraph i).Adj x w := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl <;> assumption
      exact ⟨none _ this,this⟩
  have fa : flanks C x a = {b,c} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset ab (singleton_subset_iff.mpr (flip.mp ca)))
    (by rw [h.sides (C.subY _ xa),card_pair (flank_info bc).1.ne]))
  have fc : flanks C x c = {a,b} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset ca (singleton_subset_iff.mpr cb))
    (by rw [h.sides (C.subY _ xc),card_pair (flank_info ab).1.ne]))
  let S : Finset M.Vert := {a,b,c}
  have step (u v) (_ : (C.layerGraph i).Adj x u) (_ : (C.layerGraph i).Adj x v)
      (_ : u ≠ x) (_ : v ≠ x) (f : v ∈ flanks C x u) (p : u ∈ S) : v ∈ S := by
    simp only [S,mem_insert,mem_singleton] at p ⊢
    rcases p with rfl|rfl|rfl <;> simp only [e,fa,fc,mem_insert,mem_singleton] at f <;> tauto
  have sub : Dbl C x i ⊆ S := by
    intro w hw
    exact SplitZero.walk h.s.closed x (· ∈ S) step xa (layerD hw).2 xa.ne' (layerD hw).2.ne'
      (mem_insert_self ..)
  have l : S.card ≤ 3 := (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))
  exact n.not_ge ((card_le_card sub).trans l)

private lemma Case.layer_count (h : Case P x) (ij : i ≠ j) :
    (Dbl C x i).card + (Dbl C x j).card = 7 := by
  have d : Disjoint (Dbl C x i) (Dbl C x j) := disjoint_left.mpr fun _ a b =>
    distinct_layers ij (layerD a).2 (layerD b).2
  rw [← card_union_of_disjoint d,← h.count]
  congr 1
  ext a
  rw [mem_filter,mem_union]
  constructor
  · rintro (e|e) <;> exact ⟨(mem_filter.mp e).1,(layerD e).1.2⟩
  rintro ⟨ha,xa⟩
  obtain ⟨k,hk⟩ := TriangleSides.layer_of C xa
  have : k = i ∨ k = j := by omega
  rcases this with rfl|rfl
  · exact .inl (mem_filter.mpr ⟨ha,hk⟩)
  · exact .inr (mem_filter.mpr ⟨ha,hk⟩)

section Concentrated

private def Simple (M : LoadedMinFailure D) (x z : M.Vert) : Prop :=
  M.Y.IsClique {w | M.Y.Adj x w ∧ M.Y.Adj z w}

private noncomputable abbrev Core (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  (neighbors M x).filter fun w => (C.layerGraph i).Adj x w ∧ ¬ Simple M x w

private noncomputable abbrev Shell (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  univ.filter fun w => (C.layerGraph i).Adj x w ∧ Simple M x w

private lemma core_mem (h : z ∈ Core C x i) :
    z ∈ neighbors M x ∧ (C.layerGraph i).Adj x z ∧ ¬ Simple M x z := mem_filter.mp h

private lemma shell_mem (h : z ∈ Shell C x i) :
    (C.layerGraph i).Adj x z ∧ Simple M x z := (mem_filter.mp h).2

private structure Main (P : PreliminaryClassification C) (x : M.Vert) (i : Fin 2) : Prop extends Case P x where
  all : ∀ z ∈ neighbors M x, (C.layerGraph i).Adj x z

private lemma Main.simple (h : Main P x i) (da : DX M x a) (xa : (C.layerGraph i).Adj x a) :
    Simple M x a := h.clear i h.all a da xa

private lemma Main.out (h : Main P x i) (xa : (C.layerGraph i).Adj x a)
    (n : a ∉ Core C x i) : a ∈ Shell C x i := by
  refine mem_filter.mpr ⟨mem_univ _,xa,?_⟩
  rcases h.kind (C.subY _ xa) with d|c
  · exact h.simple d xa
  exact by_contra fun ns => n (mem_filter.mpr ⟨c,xa,ns⟩)

private lemma Main.sub (h : Main P x i) : Dbl C x i ⊆ Shell C x i :=
  fun _ ha => mem_filter.mpr ⟨mem_univ _,(layerD ha).2,h.simple (layerD ha).1 (layerD ha).2⟩

private lemma Main.many (h : Main P x i) : 4 ≤ (Dbl C x i).card := by
  obtain ⟨j,ij⟩ : ∃ j : Fin 2, i ≠ j := ⟨1-i, by fin_cases i <;> decide⟩
  have k := h.small_cycle (i := j) fun w xw => (h.kind (C.subY _ xw)).resolve_right fun cw =>
    distinct_layers ij (h.all w cw) xw
  have := h.layer_count ij
  omega

private lemma Main.noncheap (h : Main P x i) (hz : z ∈ Core C x i) : 1/2 ≤ price P z x := by
  by_contra! n
  exact (core_mem hz).2.2 (h.s.poor_clique (mem_filter.mpr ⟨(core_mem hz).1,n⟩))

private lemma Main.sparse (h : Main P x i) (l : (Core C x i).card ≤ 1) :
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

private lemma Main.cover (h : Main P x i) (l : (Core C x i).card = 2)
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
      (uv : u ≠ v) (wv : w ≠ v) (uw : w ∈ flanks C x u) (p : B u) : B w := by
    refine or_iff_not_imp_left.mpr fun wt => ?_
    have sw := simple w xw wt wv
    rcases p with rfl | ⟨r,hr,hu⟩
    · exact ⟨w,uw,mem_filter.mpr ⟨sw,sw,.inl rfl⟩⟩
    obtain ⟨su,sr,rpu⟩ := mem_filter.mp hu
    refine ⟨r,hr,mem_filter.mpr ⟨sw,sr,?_⟩⟩
    have e := (flank_info uw).1
    rcases rpu with rfl|ru
    · exact .inr e
    exact or_iff_not_imp_left.mpr ((shell_mem su).2
      ⟨C.subY _ (shell_mem sr).1,ru.symm⟩ ⟨C.subY _ xw,e⟩)
  have all (w) (hw : w ∈ Shell C x i) : ∃ r ∈ flanks C x t, w ∈ A r := by
    have wv : w ≠ v := fun e => (core_mem hv').2.2 (e ▸ (shell_mem hw).2)
    have wt : w ≠ t := fun e => (core_mem ht).2.2 (e ▸ (shell_mem hw).2)
    exact (SplitZero.walk h.s.closed v B step xt (shell_mem hw).1 vt.symm wv (.inl rfl)).resolve_left wt
  constructor
  · intro d hd
    obtain ⟨r,hr,rd⟩ := all d (h.sub hd)
    have tr := (Five.flank_layer xt hr).2.1
    obtain ⟨_,sr,e⟩ := mem_filter.mp rd
    rcases e with rfl|rd
    · exact tr
    exact (shell_mem sr).2 ⟨C.subY _ xt,tr.symm⟩ ⟨(layerD hd).1.2,rd⟩
      (ne_center (layerD hd).1 (core_mem ht).1)
  · obtain ⟨a,b,_,ab⟩ := card_eq_two.mp
      ((flank_card C x t).trans (h.s.full (core_mem ht).1).1)
    refine ⟨A a,A b,clique _,clique _,?_⟩
    intro w hw
    obtain ⟨r,hr,e⟩ := all w hw
    rw [ab,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact mem_union_left _ e
    · exact mem_union_right _ e

private lemma Main.two_pay (h : Main P x i) (n : (Core C x i).card = 2)
    (ht : t ∈ Core C x i) : 2/3 ≤ price P t x := by
  obtain ⟨all,A,B,clA,clB,c⟩ := h.cover n ht
  obtain ⟨z,hz⟩ := h.has_cheap
  have cz := (mem_filter.mp hz).1
  have sz : z ∈ Shell C x i := mem_filter.mpr ⟨mem_univ _,h.all z cz,h.s.poor_clique hz⟩
  by_contra! p
  have small (T : Finset M.Vert) (cl : M.Y.IsClique (T : Set M.Vert)) :
      (Dbl C x i ∩ T).card ≤ 2 ∧ (z ∈ T → (Dbl C x i ∩ T).card ≤ 1) := by
    constructor
    · by_contra! l
      obtain ⟨a,ha,b,hb,w,hw,ab,aw,bw⟩ := two_lt_card.mp l
      obtain ⟨da,ta⟩ := mem_inter.mp ha
      obtain ⟨db,tb⟩ := mem_inter.mp hb
      obtain ⟨dw,tw⟩ := mem_inter.mp hw
      have e := cl ta tb ab
      have lo := (h.triangle (core_mem ht).1 (layerD da).1 (layerD db).1 (layerD dw).1
        e (cl ta tw aw) (cl tb tw bw) (all _ da)).1
      exact h.low_pair (core_mem ht).1 p lo (core_mem ht).2.2 (layerD da).1 (layerD db).1
        (all _ da) (all _ db) e
    · intro zt
      have see (a) (ha : a ∈ Dbl C x i ∩ T) : M.Y.Adj z a :=
        cl zt (mem_inter.mp ha).2 (ne_center (layerD (mem_inter.mp ha).1).1 cz)
      exact card_le_one.mpr (fun a ha b hb => h.difference hz (layerD (mem_inter.mp ha).1).1
        (layerD (mem_inter.mp hb).1).1 (see a ha) (see b hb))
  have sub : Dbl C x i ⊆ Dbl C x i ∩ A ∪ Dbl C x i ∩ B := by
    intro a ha
    have := c (h.sub ha)
    simpa only [mem_union,mem_inter,ha,true_and] using this
  have := (card_le_card sub).trans (card_union_le ..)
  have := h.many
  have ca := small A clA
  have cb := small B clB
  rcases mem_union.mp (c sz) with e|e
  · have := ca.2 e; omega
  · have := cb.2 e; omega

private lemma Main.three (h : Main P x i) : (Core C x i).card = 3 := by
  obtain ⟨z,hz⟩ := h.has_cheap
  have sub : Core C x i ⊆ (neighbors M x).erase z := by
    intro u hu
    exact mem_erase.mpr ⟨fun e => (core_mem hu).2.2 (e.symm ▸ h.s.poor_clique hz),(core_mem hu).1⟩
  have le := card_le_card sub
  rw [card_erase_of_mem (mem_filter.mp hz).1,h.n] at le
  by_contra ne
  by_cases n : (Core C x i).card ≤ 1
  · have k := unit_double_neighbors_clique_le_three M x h.s.iso.1 (Dbl C x i)
      (fun _ e => (layerD e).1) (fun a ha b hb => h.sparse n (h.sub ha) (h.sub hb))
    have := h.many
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (Core C x i).card by omega)
  exact h.sum2 (core_mem ha).1 (core_mem hb).1 ab (h.two_pay (by omega) ha) (h.two_pay (by omega) hb)

private lemma Main.less (h : Main P x i) (ht : t ∈ Core C x i) : price P t x < 2/3 := by
  have all : Core C x i ⊆ neighbors M x \ cheap P x := by
    intro u hu
    exact mem_sdiff.mpr ⟨(core_mem hu).1,fun e => (core_mem hu).2.2 (h.s.poor_clique e)⟩
  have := card_le_card all
  have := h.three
  have cnt : (neighbors M x \ cheap P x).card + (cheap P x).card = 4 := by
    rw [← h.n]
    exact card_sdiff_add_card_eq_card (filter_subset ..)
  exact lt_of_not_ge fun p => by have := h.more_cheap (core_mem ht).1 p; omega

private lemma Main.core_clique (h : Main P x i) : M.Y.IsClique (Core C x i : Set M.Vert) := by
  intro u hu v hv uv
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((Core C x i) \ {u,v}).card by
    have := le_card_sdiff ({u,v} : Finset M.Vert) (Core C x i)
    rw [card_pair uv,h.three] at this
    omega)
  obtain ⟨cq,nq⟩ := mem_sdiff.mp hq
  simp [not_or] at nq
  have all : Core C x i = {u,v,q} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr cq)))
    (by rw [h.three]; simp [uv,(Ne.symm nq.1),(Ne.symm nq.2)]))
  let A := fun w => u = w ∨ M.Y.Adj u w
  by_contra no
  have step (w t) (xw : (C.layerGraph i).Adj x w) (xt : (C.layerGraph i).Adj x t)
      (wq : w ≠ q) (_ : t ≠ q) (wt : M.Y.Adj w t) (p : A w) : A t := by
    rcases p with rfl|uw
    · exact .inr wt
    have wv : w ≠ v := fun e => no (e ▸ uw)
    have sw := (shell_mem (h.out xw (by simp [all,uw.ne',wv,wq]))).2
    exact or_iff_not_imp_left.mpr (sw ⟨C.subY _ (core_mem hu).2.1,uw.symm⟩ ⟨C.subY _ xt,wt⟩)
  exact no ((Five.walk h.s.closed q A step (core_mem hu).2.1 (core_mem hv).2.1
    (Ne.symm nq.1) (Ne.symm nq.2) (.inl rfl)).resolve_left uv)

private lemma Main.touch (h : Main P x i) (sw : w ∈ Shell C x i) (q : M.Vert) (cq : q ∈ Core C x i) :
    ∃ t ∈ Core C x i, t ≠ q ∧ M.Y.Adj t w := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((Core C x i).erase q).card by
    rw [card_erase_of_mem cq,h.three]; decide)
  obtain ⟨bq,hb⟩ := mem_erase.mp hb
  obtain ⟨xw,s⟩ := shell_mem sw
  have ne (u) (hu : u ∈ Core C x i) : u ≠ w := fun e => (core_mem hu).2.2 (e.symm ▸ s)
  have wq := (ne q cq).symm
  by_contra! no
  let A := fun u => u = w ∨ M.Y.Adj u w
  have step (u t) (xu : (C.layerGraph i).Adj x u) (xt : (C.layerGraph i).Adj x t)
      (uq : u ≠ q) (_ : t ≠ q) (ut : M.Y.Adj u t) (p : A u) : A t := by
    rcases p with rfl|uw
    · exact .inr ut.symm
    have su := h.out xu (fun hu => no u hu uq uw)
    exact or_iff_not_imp_left.mpr ((shell_mem su).2 ⟨C.subY _ xt,ut⟩ ⟨C.subY _ xw,uw⟩)
  have e := Five.walk h.s.closed q A step xw (core_mem hb).2.1 wq bq (.inl rfl)
  exact no b hb bq (e.resolve_left (ne b hb))

private lemma Main.two_touch (h : Main P x i) (sw : w ∈ Shell C x i) :
    ∃ t ∈ Core C x i, ∃ u ∈ Core C x i, t ≠ u ∧ M.Y.Adj t w ∧ M.Y.Adj u w := by
  obtain ⟨q,cq⟩ := card_pos.mp (show 0 < (Core C x i).card by rw [h.three]; decide)
  obtain ⟨t,ct,_,tw⟩ := h.touch sw q cq
  obtain ⟨u,cu,ut,uw⟩ := h.touch sw t ct
  exact ⟨_,ct,_,cu,ut.symm,tw,uw⟩

private lemma Main.pair (h : Main P x i) :
    ∃ a ∈ Dbl C x i, ∃ b ∈ Dbl C x i, b ∈ flanks C x a := by
  by_contra! no
  have l (d) (hd : d ∈ Dbl C x i) : (flanks C x d ∩ neighbors M x).card = 2 := by
    have s : flanks C x d ⊆ neighbors M x := by
      intro w hw
      rcases h.kind (flank_info hw).2.2.1.symm with dw|cw
      · exact (no d hd w (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dw.1⟩,
          (Five.flank_layer (layerD hd).2 hw).1⟩) hw).elim
      exact cw
    rw [inter_eq_left.mpr s,h.sides (layerD hd).1.2]
  have k := sum_congr (s₁ := Dbl C x i) rfl l
  rw [exchange,sum_const,smul_eq_mul] at k
  obtain ⟨z,hz⟩ := h.has_cheap
  obtain ⟨t,ct,f⟩ := h.center_flank hz
  have lt : (flanks C x z ∩ Dbl C x i).card < 2 := by
    rw [← h.sides (center_neighbor (mem_filter.mp hz).1).2]
    exact card_lt_card ⟨inter_subset_left,fun sub =>
      ne_center (layerD (mem_inter.mp (sub f)).2).1 ct rfl⟩
  have sm := sum_lt_sum (s := neighbors M x)
    (fun r cr => (card_le_card (show flanks C x r ∩ Dbl C x i ⊆ flanks C x r from inter_subset_left)).trans
      (h.sides (center_neighbor cr).2).le) ⟨z,(mem_filter.mp hz).1,lt⟩
  rw [sum_const,h.n,smul_eq_mul] at sm
  have := h.many
  omega

private lemma Main.no_private (h : Main P x i) (ha : a ∈ Dbl C x i) (hb : b ∈ Dbl C x i)
    (f : b ∈ flanks C x a) (pa : M.IsPrivateTo a x) : False := by
  have da := (layerD ha).1
  have db := (layerD hb).1
  have ab := (flank_info f).1
  have fl (t) (ht : t ∈ Core C x i) (ta : M.Y.Adj t a) : t ∈ flanks C x a := by
    obtain ⟨ct,xt,ns⟩ := core_mem ht
    have tb := h.simple da (layerD ha).2 ⟨C.subY _ xt,ta.symm⟩ ⟨db.2,ab⟩ (ne_center db ct)
    have hi : 4 ≤ M.demand t := by
      have nz : M.demand t ≠ 3 := fun lo => h.low_pair ct (h.less ht) lo ns da db ta tb ab
      have : 3 ≤ M.demand t := (center_neighbor ct).1
      omega
    exact flip.mp (by_contra fun n => (h.less ht).not_ge (h.off ct hi da ta pa n))
  obtain ⟨t,ht,u,hu,tu,ta,ua⟩ := h.two_touch (h.sub ha)
  have big := two_lt_card.mpr ⟨t,fl t ht ta,u,fl u hu ua,b,f,tu,
    ne_center db (core_mem ht).1,ne_center db (core_mem hu).1⟩
  rw [h.sides da.2] at big
  omega

private lemma Main.priv (h : Main P x i) (ha : a ∈ Dbl C x i) (hb : b ∈ Dbl C x i)
    (ab : M.Y.Adj a b) : M.IsPrivateTo a x ∨ M.IsPrivateTo b x := by
  have da := (layerD ha).1
  have db := (layerD hb).1
  obtain ⟨z,hz⟩ := h.has_cheap
  have cz := (mem_filter.mp hz).1
  have xz := (center_neighbor cz).2
  have sz : z ∈ Shell C x i := mem_filter.mpr ⟨mem_univ _,h.all z cz,h.s.poor_clique hz⟩
  obtain ⟨t,ht,u,hu,tu,tz,uz⟩ := h.two_touch sz
  by_cases e : ∀ y ∈ Core C x i, M.Y.Adj z y
  · obtain ⟨y,hy,ny⟩ : ∃ y ∈ Dbl C x i \ {a,b}, ¬M.Y.Adj z y := by
      by_contra! no
      have small : (Dbl C x i \ {a,b}).card ≤ 1 := card_le_one.mpr (fun c hc d hd =>
        h.difference hz (layerD (mem_sdiff.mp hc).1).1 (layerD (mem_sdiff.mp hd).1).1
          (no c hc) (no d hd))
      have := le_card_sdiff ({a,b} : Finset M.Vert) (Dbl C x i)
      rw [card_pair ab.ne] at this
      have := h.many
      omega
    obtain ⟨hy,ne⟩ := mem_sdiff.mp hy
    simp [not_or] at ne
    obtain ⟨r,hr,s,hs,rs,ry,sy⟩ := h.two_touch (h.sub hy)
    have dy := (layerD hy).1
    exact h.s.pair_private h.n.le h.g da db ab xz dy.2 (ne_center dy cz) ny
      (ne_center da cz).symm (Ne.symm ne.1) (ne_center db cz).symm (Ne.symm ne.2)
      (core_mem hr).1 (core_mem hs).1 (h.core_clique hr hs rs) (e r hr) (e s hs) ry.symm sy.symm
  push Not at e
  obtain ⟨y,hy,ny⟩ := e
  have yc := (core_mem hy).1
  have zy : z ≠ y := fun k => (core_mem hy).2.2 (k ▸ h.s.poor_clique hz)
  exact h.s.pair_private h.n.le h.g da db ab xz (center_neighbor yc).2 zy ny
    (ne_center da cz).symm (ne_center da yc).symm (ne_center db cz).symm (ne_center db yc).symm
    (core_mem ht).1 (core_mem hu).1 (h.core_clique ht hu tu) tz.symm uz.symm
    (h.core_clique hy ht (fun k => ny (k.symm ▸ tz.symm)))
    (h.core_clique hy hu (fun k => ny (k.symm ▸ uz.symm)))

private lemma Main.impossible (h : Main P x i) : False := by
  obtain ⟨a,ha,b,hb,f⟩ := h.pair
  rcases h.priv ha hb (flank_info f).1 with p|p
  · exact h.no_private ha hb f p
  · exact h.no_private hb ha (flip.mp f) p

end Concentrated

section Split

open SplitZero (Run ctr cmem dmem third sealedAt)

variable {A B K : Finset M.Vert}

private lemma Case.lower (h : Case P x) : 4/3 ≤ ∑ z ∈ neighbors M x, price P z x := by
  have k := sum_le_sum (fun z hz => h.s.third hz)
  rw [sum_const,h.n,nsmul_eq_mul] at k
  norm_num at k
  linarith

private lemma Case.three_three (h : Case P x)
    (hz : z ∈ neighbors M x) (ra : Run C x z t A) (rb : Run C x z t B)
    (a : A.card = 3) (b : B.card = 3) (big : 5 ≤ (A ∪ B).card) : 2/3 ≤ price P z x := by
  have all := h.base.full h.lower hz ra rb b big
  have oth := h.base.full h.lower hz rb ra a (by rw [union_comm]; exact big)
  have safe {K L : Finset M.Vert} (rk : Run C x z t K) (rl : Run C x z t L)
      (k : K.card = 3) (l : L.card = 3) (u : 5 ≤ (K ∪ L).card)
      (f : ∀ a ∈ L, M.Y.Adj z a) : M.Y.IsClique (K : Set M.Vert) := by
    by_contra no
    obtain ⟨_,_,safe⟩ := h.base.protect h.lower rk rl k l u no
    exact h.lone hz (h.base.safe_full hz rl l safe f)
  have cl := safe ra rb a b big oth
  obtain ⟨u,v,w,rfl,uw,f,g,uv,vw⟩ := ra.triple a
  have hu : u ∈ ({u,v,w} : Finset M.Vert) := by simp
  have hv : v ∈ ({u,v,w} : Finset M.Vert) := by simp
  have hw : w ∈ ({u,v,w} : Finset M.Vert) := by simp
  have lo := (h.triangle hz (ra.sub _ hu) (ra.sub _ hv) (ra.sub _ hw)
    uv (cl hu hw uw) vw (all _ hu)).1
  obtain ⟨y,hy,zy⟩ := rb.ends.1
  obtain ⟨dis,miss⟩ := ra.sep rb h.s.iso.1 big
  have ny (r) (hr : r ∈ ({u,v,w} : Finset M.Vert)) : r ≠ y :=
    fun eq => Finset.disjoint_left.mp dis hr (eq.symm ▸ hy)
  have high : 2/3 ≤ price P z x := by
    by_contra! p
    exact h.mark hz p lo (ra.sub _ hu).2 (rb.sub _ hy).2 (all _ hu) zy (ny _ hu)
      (miss _ hu _ hy) (ra.sub _ hv) (all _ hv) uv.ne' (ny _ hv)
  exact high

lemma Basic.towards (h : Basic P x) (hz : z ∈ cheap P x) (ht : t ∈ neighbors M x)
    (ft : t ∈ flanks C x z) (da : DX M x a) (db : DX M x b)
    (fa : a ∈ flanks C x z) (fb : b ∈ flanks C x t) (ab : a ≠ b)
    (less : price P t x < 2/3) : 4 ≤ M.demand t ∧ ∀ d, DX M x d → ¬ M.Y.Adj a d := by
  have cz := (mem_filter.mp hz).1
  have xz := (center_neighbor cz).2
  have zt := (flank_info ft).1
  have za := (flank_info fa).1
  have ta := h.s.poor_clique hz ⟨(center_neighbor ht).2,zt⟩ ⟨da.2,za⟩ (ne_center da ht)
  have tb := (flank_info fb).1
  have miss (w) (dw : DX M x w) (aw : a ≠ w) : ¬ M.Y.Adj z w :=
    fun zw => aw (h.difference hz da dw za zw)
  have hi : 4 ≤ M.demand t := by
    have k : 3 ≤ M.demand t := (center_neighbor ht).1
    by_contra! e
    exact h.mark ht less (by change M.demand t = 3; omega) xz db.2 zt.symm tb (ne_center db cz)
      (miss _ db ab) da ta (ne_center da cz).symm ab
  refine ⟨hi,fun d dd ad => ?_⟩
  have priv := (h.marked da xz dd.2 za.symm ad (ne_center dd cz) (miss _ dd ad.ne)).1
  exact less.not_ge (h.off ht hi da ta priv (fun j =>
    (third (flip.mp ft) fb (ne_center db cz) j).elim (ne_center da cz).symm ab))

private lemma Case.one_short (h : Case P x) (hz : z ∈ ctr C x i)
    (all : ∀ u ∈ ctr C x i, u = z) :
    (Dbl C x i).card ≤ 3 ∧
      ((Dbl C x i).card = 3 → Run C x z z (Dbl C x i)) := by
  obtain ⟨a,fa⟩ := card_pos.mp (show 0 < (flanks C x z).card by
    rw [h.sides (center_neighbor (cmem hz)).2]; decide)
  obtain ⟨K,sub,k,ha,sk,rk⟩ := h.base.trace hz hz (fun u hu => .inl (all u hu)) fa
  have eq : Dbl C x i = K := by
    refine Subset.antisymm ?_ sub
    intro u hu
    refine SplitZero.walk h.s.closed z (fun w => w ∈ K) ?_
      (Five.flank_layer (mem_filter.mp hz).2 fa).1 (mem_filter.mp hu).2
      (flank_info fa).1.ne' (ne_center (dmem hu) (cmem hz)).symm
      (ha.resolve_left (flank_info fa).1.ne')
    exact fun _ _ _ _ _ nv f b => ((sk _ b _ f).resolve_left nv).resolve_left nv
  rw [eq]
  exact ⟨k,fun _ => rk (by omega)⟩

private lemma Case.two_short (h : Case P x)
    (hz : z ∈ ctr C x i) (ht : t ∈ ctr C x i) (zt : z ≠ t)
    (all : ∀ u ∈ ctr C x i, u = z ∨ u = t) : (Dbl C x i).card < 6 := by
  obtain ⟨a,b,_,fa⟩ := card_eq_two.mp (h.sides (center_neighbor (cmem hz)).2)
  obtain ⟨A,_,ca,ha,sa,ra⟩ := h.base.trace hz ht all (show a ∈ flanks C x z by simp [fa])
  obtain ⟨B,_,cb,hb,sb,rb⟩ := h.base.trace hz ht all (show b ∈ flanks C x z by simp [fa])
  have ge : (Dbl C x i).card ≤ (A ∪ B).card := by
    apply card_le_card
    intro u hu
    suffices u = z ∨ u ∈ A ∪ B from this.resolve_left (ne_center (dmem hu) (cmem hz)).symm
    refine SplitZero.walk h.s.closed t (fun w => w = z ∨ w ∈ A ∪ B) ?_
      (mem_filter.mp hz).2 (mem_filter.mp hu).2 zt (ne_center (dmem hu) (cmem ht)).symm (.inl rfl)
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
  by_contra! n
  have p := h.three_three (cmem hz) (ra (by omega)) (rb (by omega)) (by omega) (by omega) (by omega)
  have q := h.three_three (cmem ht) (ra (by omega)).rev (rb (by omega)).rev
    (by omega) (by omega) (by omega)
  exact h.sum2 (cmem hz) (cmem ht) zt p q

private lemma Case.edge_short (h : Case P x)
    (hz : z ∈ ctr C x i) (ht : t ∈ ctr C x i) (ft : t ∈ flanks C x z)
    (all : ∀ u ∈ ctr C x i, u = z ∨ u = t) :
    (Dbl C x i).card ≤ 3 ∧ ((Dbl C x i).card ≥ 2 → Run C x z t (Dbl C x i)) := by
  obtain ⟨a,at',fa⟩ := h.base.next ft
  obtain ⟨K,sub,k,ha,sk,rk⟩ := h.base.trace hz ht all fa
  have eq : Dbl C x i = K := by
    refine Subset.antisymm ?_ sub
    intro u hu
    suffices u = z ∨ u ∈ K from this.resolve_left (ne_center (dmem hu) (cmem hz)).symm
    refine SplitZero.walk h.s.closed t (fun w => w = z ∨ w ∈ K) ?_
      (mem_filter.mp hz).2 (mem_filter.mp hu).2 (flank_info ft).1.ne
      (ne_center (dmem hu) (cmem ht)).symm (.inl rfl)
    intro d w _ _ _ wt f l
    rcases l with rfl|l
    · rw [(third fa ft at' f).resolve_right wt]
      exact .inr (ha.resolve_left at')
    exact (sk _ l _ f).imp_right (fun k => k.resolve_left wt)
  rw [eq]
  exact ⟨k,rk⟩

lemma Basic.not_cheap (h : Basic P x)
    (hz : z ∈ cheap P x) (ht : t ∈ neighbors M x) (ft : t ∈ flanks C x z)
    (da : DX M x a) (db : DX M x b)
    (fa : a ∈ flanks C x z) (fb : b ∈ flanks C x t) (ab : a ≠ b) :
    t ∉ cheap P x := by
  have ta := h.s.poor_clique hz ⟨(center_neighbor ht).2,(flank_info ft).1⟩
    ⟨da.2,(flank_info fa).1⟩ (ne_center da ht)
  exact fun e => ab (h.difference e da db ta (flank_info fb).1)

private lemma layer_cases (ne : i ≠ j) (C : TwoLayerCompletion M)
    (hz : z ∈ neighbors M x) : z ∈ ctr C x i ∨ z ∈ ctr C x j := by
  obtain ⟨k,ek⟩ := TriangleSides.layer_of C (center_neighbor hz).2
  have : k = i ∨ k = j := by omega
  rcases this with rfl|rfl
  · exact .inl (mem_filter.mpr ⟨(mem_filter.mp hz).1,ek⟩)
  · exact .inr (mem_filter.mpr ⟨(mem_filter.mp hz).1,ek⟩)

private lemma Case.no_pay (h : Case P x) (hz : z ∈ neighbors M x)
    (one : ∀ y ∈ cheap P x, y = t) : price P z x < 2/3 := by
  have n : (cheap P x).card ≤ 1 := card_le_one.mpr fun u hu v hv => (one u hu).trans (one v hv).symm
  by_contra! pay
  have := h.more_cheap hz pay
  omega

private lemma Case.two_two (h : Case P x) (ne : i ≠ j)
    (cheapz : z ∈ cheap P x) (hz : z ∈ ctr C x i) (ht : t ∈ ctr C x i)
    (ft : t ∈ flanks C x z)
    (all : ∀ u ∈ ctr C x i, u = z ∨ u = t)
    (j2 : (ctr C x j).card = 2) : False := by
  have n := h.layer_count ne
  obtain ⟨le,run⟩ := h.edge_short hz ht ft all
  obtain ⟨v,u,vu,eq⟩ := card_eq_two.mp j2
  have small := h.two_short (show v ∈ ctr C x j by simp [eq]) (show u ∈ ctr C x j by simp [eq])
    vu (by simp [eq])
  have path := run (by omega)
  obtain ⟨a,b,ab,fa,fb,r⟩ := path.shape
  have ha : a ∈ Dbl C x i := by rcases r with ⟨e,_⟩|⟨_,e,_⟩ <;> simp [e]
  have hb : b ∈ Dbl C x i := by rcases r with ⟨e,_⟩|⟨_,e,_⟩ <;> simp [e]
  have da := dmem ha
  have db := dmem hb
  have nt := h.not_cheap cheapz (cmem ht) ft da db fa fb ab
  have low : price P t x < 2/3 := by
    refine h.no_pay (t := z) (cmem ht) ?_
    intro y hy
    rcases layer_cases ne C (mem_filter.mp hy).1 with hi|hj
    · exact (all _ hi).resolve_right (fun e => nt (e ▸ hy))
    obtain ⟨w,hw,f⟩ := h.center_flank hy
    have jw : w ∈ ctr C x j :=
      mem_filter.mpr ⟨(mem_filter.mp hw).1,(Five.flank_layer (mem_filter.mp hj).2 f).1⟩
    have e : ({y,w} : Finset _) = ctr C x j := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,hj,jw]) (by rw [card_pair (flank_info f).1.ne,j2])
    have := (h.edge_short hj jw f (by simp [← e])).1
    omega
  have miss := (h.towards cheapz (cmem ht) ft da db fa fb ab low).2
  rcases r with ⟨_,adj⟩|⟨c,e,adj,_⟩
  · exact miss _ db adj
  exact miss _ (dmem (show c ∈ Dbl C x i by simp [e])) adj

structure Three (P : PreliminaryClassification C) (x : M.Vert)
    (i : Fin 2) (z t v : M.Vert) : Prop extends Basic P x where
  hz : z ∈ ctr C x i
  ht : t ∈ ctr C x i
  hv : v ∈ ctr C x i
  vz : v ≠ z
  vt : v ≠ t
  ft : t ∈ flanks C x z
  all : ∀ y ∈ ctr C x i, y = z ∨ y = t ∨ y = v

lemma Three.rev (h : Three P x i z t v) : Three P x i t z v :=
  ⟨h.toBasic,h.ht,h.hz,h.hv,h.vt,h.vz,flip.mp h.ft,fun y hy => by
    have := h.all _ hy
    tauto⟩

lemma Three.avoid (h : Three P x i z t v) (fa : a ∈ flanks C x z) (at' : a ≠ t)
    (sub : A ⊆ Dbl C x i) (ha : a ∈ A) (close : sealedAt C x z t A) : False := by
  suffices v = z ∨ v ∈ A from ne_center (dmem (sub (this.resolve_left h.vz))) (cmem h.hv) rfl
  refine SplitZero.walk h.s.closed t (fun w => w = z ∨ w ∈ A) ?_
    (mem_filter.mp h.hz).2 (mem_filter.mp h.hv).2 (flank_info h.ft).1.ne h.vt (.inl rfl)
  intro d w _ _ _ wt f l
  rcases l with rfl|l
  · rw [(third fa h.ft at' f).resolve_right wt]
    exact .inr ha
  exact (close _ l _ f).imp_right (fun k => k.resolve_left wt)

private lemma Three.side (h : Three P x i z t v) (e : (C.layerGraph i).Adj x a) :
    a = z ∨ a = t ∨ a = v ∨ a ∈ Dbl C x i := by
  rcases h.kind (C.subY _ e) with d|c
  · exact .inr (.inr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,d.1⟩,e⟩)))
  exact (h.all _ (mem_filter.mpr ⟨(mem_filter.mp c).1,e⟩)).imp_right (Or.imp_right Or.inl)

set_option maxHeartbeats 600000 in
lemma Three.trace (h : Three P x i z t v)
    (fa : a ∈ flanks C x z) (at' : a ≠ t) :
    ∃ A ⊆ Dbl C x i, A.card ≤ 3 ∧ (a = v → A = ∅) ∧ (a = v ∨ a ∈ A) ∧
      sealedAt C x z v A ∧ (2 ≤ A.card → Run C x z v A) := by
  have xa := (Five.flank_layer (mem_filter.mp h.hz).2 fa).1
  rcases ((h.side xa).resolve_left (flank_info fa).1.ne').resolve_left at' with av|da
  · exact ⟨∅,empty_subset _,by simp,fun _ => rfl,.inl av,by simp [sealedAt],by simp⟩
  have av := (ne_center (dmem da) (cmem h.hv)).symm
  obtain ⟨b,bz,ab⟩ := h.base.next (flip.mp fa)
  have xb := (Five.flank_layer xa ab).1
  have one : ({a} : Finset M.Vert) ⊆ Dbl C x i := singleton_subset_iff.mpr da
  have single : sealedAt C x z b {a} := by
    intro u hu w hw
    rw [mem_singleton.mp hu] at hw
    exact (third (flip.mp fa) ab bz.symm hw).imp_right Or.inl
  rcases (h.side xb).resolve_left bz with bt|bv|db
  · exact (h.avoid fa at' one (by simp) (bt ▸ single)).elim
  · exact ⟨_,one,by simp,fun e => (av e).elim,by simp,bv ▸ single,by simp⟩
  obtain ⟨c,ca,bc⟩ := h.base.next (flip.mp ab)
  have xc := (Five.flank_layer xb bc).1
  have small : ({a,b} : Finset _) ⊆ Dbl C x i := by simp [insert_subset_iff,da,db]
  have close : sealedAt C x z c {a,b} := by
    intro u hu w hw
    rcases mem_insert.mp hu with rfl|hu
    · exact (third (flip.mp fa) ab bz.symm hw).imp_right (fun e => .inr (by simp [e]))
    rw [mem_singleton.mp hu] at hw
    exact .inr ((third bc (flip.mp ab) ca hw).imp_right (fun e => by simp [e]))
  have cz : c ≠ z := fun e =>
    ((third fa h.ft at' (e ▸ flip.mp bc : b ∈ flanks C x z)).elim
      (flank_info ab).1.ne' (ne_center (dmem db) (cmem h.ht)).symm)
  rcases (h.side xc).resolve_left cz with ct|cv|dc
  · exact (h.avoid fa at' small (by simp) (ct ▸ close)).elim
  · subst c
    exact ⟨_,small,(card_le_two ..).trans (by decide),fun e => (av e).elim,by simp,close,fun _ =>
      ⟨fun _ e => dmem (small e),a,b,(flank_info ab).1.ne,fa,flip.mp bc,
        .inl ⟨rfl,(flank_info ab).1⟩⟩⟩
  obtain ⟨d,db',cd⟩ := h.base.next (flip.mp bc)
  have xd := (Five.flank_layer xc cd).1
  have ad : a ≠ d := by
    rintro rfl
    have k := third (flip.mp fa) ab bz.symm (flip.mp cd)
    exact k.elim (ne_center (dmem dc) (cmem h.hz)).symm (flank_info bc).1.ne'
  have large : ({a,b,c} : Finset _) ⊆ Dbl C x i := by simp [insert_subset_iff,da,db,dc]
  have shut : sealedAt C x z d {a,b,c} := by
    intro u hu w hw
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact (third (flip.mp fa) ab bz.symm hw).imp_right (fun e => .inr (by simp [e]))
    · rcases third bc (flip.mp ab) ca hw with rfl|rfl <;> simp
    · exact .inr ((third cd (flip.mp bc) db' hw).imp_right (fun e => by simp [e]))
  have dz : d ≠ z := fun e =>
    ((third fa h.ft at' (e ▸ flip.mp cd : c ∈ flanks C x z)).elim
      ca (ne_center (dmem dc) (cmem h.ht)).symm)
  have dv : d = v := by
    rcases (h.side xd).resolve_left dz with dt|dv|dd
    · exact (h.avoid fa at' large (by simp) (dt ▸ shut)).elim
    · exact dv
    exfalso
    apply h.no4 i a b c d (by simp [(flank_info ab).1.ne,ca.symm,ad,
      (flank_info bc).1.ne,db'.symm,(flank_info cd).1.ne]) _ ab bc cd
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨dmem da,xa⟩
    · exact ⟨dmem db,xb⟩
    · exact ⟨dmem dc,xc⟩
    · exact ⟨dmem dd,xd⟩
  subst d
  exact ⟨_,large,(card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..)),fun e => (av e).elim,
    by simp,shut,fun _ => ⟨fun _ e => dmem (large e),a,c,ca.symm,fa,flip.mp cd,
      .inr ⟨b,rfl,(flank_info ab).1,(flank_info bc).1⟩⟩⟩

lemma Three.cover (h : Three P x i z t v)
    (fa : a ∈ flanks C x z) (at' : a ≠ t)
    (fb : b ∈ flanks C x t) (bz : b ≠ z)
    (ha : a = v ∨ a ∈ A) (hb : b = v ∨ b ∈ B)
    (sa : sealedAt C x z v A) (sb : sealedAt C x t v B) :
    (Dbl C x i).card ≤ A.card + B.card := by
  apply le_trans _ (card_union_le A B)
  apply card_le_card
  intro u hu
  suffices u = z ∨ u = t ∨ u ∈ A ∪ B from (this.resolve_left
    (ne_center (dmem hu) (cmem h.hz)).symm).resolve_left (ne_center (dmem hu) (cmem h.ht)).symm
  refine SplitZero.walk h.s.closed v (fun w => w = z ∨ w = t ∨ w ∈ A ∪ B) ?_
    (mem_filter.mp h.hz).2 (mem_filter.mp hu).2 h.vz.symm (ne_center (dmem hu) (cmem h.hv)).symm
    (.inl rfl)
  intro d w _ _ _ wv f l
  rcases l with rfl|rfl|l
  · rcases third fa h.ft at' f with rfl|eq
    · exact .inr (.inr (mem_union_left _ (ha.resolve_left wv)))
    exact .inr (.inl eq)
  · rcases third fb (flip.mp h.ft) bz f with rfl|eq
    · exact .inr (.inr (mem_union_right _ (hb.resolve_left wv)))
    exact .inl eq
  rcases mem_union.mp l with e|e
  · exact (sa _ e _ f).imp_right (fun k => .inr (mem_union_left _ (k.resolve_left wv)))
  · exact .inr ((sb _ e _ f).imp_right (fun k => mem_union_right _ (k.resolve_left wv)))

private lemma Three.unique_cheap (h : Three P x i z t v)
    (ne : i ≠ j) (one : ∀ y ∈ ctr C x j, y = u)
    (cheapz : z ∈ cheap P x) (fa : a ∈ flanks C x z) (fb : b ∈ flanks C x t)
    (da : DX M x a) (db : DX M x b) (ab : a ≠ b) :
    ∀ y ∈ cheap P x, y = z := by
  intro y hy
  obtain ⟨w,hw,fw⟩ := h.center_flank hy
  rcases layer_cases ne C (mem_filter.mp hy).1 with hi|hj
  · have iw : w ∈ ctr C x i :=
      mem_filter.mpr ⟨(mem_filter.mp hw).1,(Five.flank_layer (mem_filter.mp hi).2 fw).1⟩
    rcases h.all _ hi with rfl|rfl|rfl
    · rfl
    · exact (h.not_cheap cheapz (cmem h.ht) h.ft da db fa fb ab hy).elim
    rcases h.all _ iw with rfl|rfl|rfl
    · exact ((third h.ft fa (ne_center da (cmem h.ht)) (flip.mp fw)).elim
        h.vt (ne_center da (cmem h.hv))).elim
    · exact ((third (flip.mp h.ft) fb (ne_center db (cmem h.hz)) (flip.mp fw)).elim
        h.vz (ne_center db (cmem h.hv))).elim
    exact ((flank_info fw).1.ne rfl).elim
  have jw : w ∈ ctr C x j :=
    mem_filter.mpr ⟨(mem_filter.mp hw).1,(Five.flank_layer (mem_filter.mp hj).2 fw).1⟩
  exact ((flank_info fw).1.ne ((one _ hj).trans (one _ jw).symm)).elim

private lemma Three.triples (h : Three P x i z t v) (h4 : Case P x) (ne : i ≠ j) (hu : u ∈ ctr C x j)
    (r : Run C x t v B) (s : Run C x u u (Dbl C x j)) (sub : B ⊆ Dbl C x i)
    (b : B.card = 3) (k : (Dbl C x j).card = 3)
    (hi : 4 ≤ M.demand t) (less : price P u x < 2/3) : False := by
  have no : ¬ M.Y.IsClique (B : Set M.Vert) := by
    intro cl
    obtain ⟨a,b,c,e,ac,f,g,ab,bc⟩ := r.triple b
    have ha : a ∈ B := by simp [e]
    have hb : b ∈ B := by simp [e]
    have hc : c ∈ B := by simp [e]
    have low : M.demand t = 3 := (h4.triangle (cmem h.ht) (r.sub _ ha) (r.sub _ hb) (r.sub _ hc)
      ab (cl ha hc ac) bc (flank_info f).1).1
    omega
  have dis : Disjoint B (Dbl C x j) := Finset.disjoint_left.mpr fun _ hb hj =>
    distinct_layers ne (layerD (sub hb)).2 (layerD hj).2
  obtain ⟨r',s',safe⟩ := h.base.protect h4.lower r s b k (by
    rw [card_union_of_disjoint dis,b,k]; decide) no
  obtain ⟨a,b,c,e,ac,f,g,_,_⟩ := s.triple k
  have p := (h.base.safe_price (cmem hu) s safe a (by simp [e]) (flank_info f).1
    c (by simp [e]) (flank_info g).1 ac).2
  linarith only [p,less]

set_option maxHeartbeats 800000 in
private lemma Three.impossible (h : Three P x i z t v) (h4 : Case P x)
    (ne : i ≠ j) (j1 : (ctr C x j).card = 1)
    (cheapz : z ∈ cheap P x) : False := by
  obtain ⟨u,eq⟩ := card_eq_one.mp j1
  have hu : u ∈ ctr C x j := by simp [eq]
  have one : ∀ y ∈ ctr C x j, y = u := by simp [eq]
  obtain ⟨k,rk⟩ := h4.one_short hu one
  have n := h4.layer_count ne
  obtain ⟨a,at',fa⟩ := h.base.next h.ft
  obtain ⟨b,bz,fb⟩ := h.base.next (flip.mp h.ft)
  obtain ⟨A,subA,ca,ea,ha,sa,ra⟩ := h.trace fa at'
  obtain ⟨B,subB,cb,eb,hb,sb,rb⟩ := h.rev.trace fb bz
  have l := h.cover fa at' fb bz ha hb sa sb
  have na : a ≠ v := fun e => by rw [ea e,card_empty] at l; omega
  have nb : b ≠ v := fun e => by rw [eb e,card_empty] at l; omega
  have ia := subA (ha.resolve_left na)
  have ib := subB (hb.resolve_left nb)
  have da := dmem ia
  have db := dmem ib
  have ab : a ≠ b := by
    rintro rfl
    apply h.avoid fa at' (singleton_subset_iff.mpr ia) (mem_singleton_self _)
    intro d hd w hw
    rw [mem_singleton.mp hd] at hw
    exact (third (flip.mp fa) (flip.mp fb) (flank_info h.ft).1.ne hw).imp_right Or.inl
  have only := h.unique_cheap ne one cheapz fa fb da db ab
  obtain ⟨high,miss⟩ := h.towards cheapz (cmem h.ht) h.ft da db fa fb ab
    (h4.no_pay (cmem h.ht) only)
  have a1 : A.card < 2 := by
    by_contra! ge
    have e := ra ge
    have single := e.spread (· = a) (fun d _ w hw dw da' => by
      subst d
      exact (miss _ (e.sub _ hw) dw).elim) ⟨a,ha.resolve_left na,rfl⟩
    have upper : A.card ≤ 1 := card_le_one.mpr fun y hy z hz =>
      (single _ hy).trans (single _ hz).symm
    omega
  exact h.triples h4 ne hu (rb (by omega)) (rk (by omega)) subB (by omega) (by omega) high
    (h4.no_pay (cmem hu) only)

private lemma Case.split (h : Case P x)
    (both : ∀ i, (ctr C x i).Nonempty) : False := by
  obtain ⟨z,cheapz⟩ := h.has_cheap
  have cz := (mem_filter.mp cheapz).1
  obtain ⟨t,ct,ft⟩ := h.center_flank cheapz
  have zt := (flank_info ft).1.ne
  obtain ⟨i,xi⟩ := TriangleSides.layer_of C (center_neighbor cz).2
  have hz : z ∈ ctr C x i := mem_filter.mpr ⟨(mem_filter.mp cz).1,xi⟩
  have ht : t ∈ ctr C x i :=
    mem_filter.mpr ⟨(mem_filter.mp ct).1,(Five.flank_layer xi ft).1⟩
  obtain ⟨j,ne⟩ : ∃ j : Fin 2, i ≠ j := by fin_cases i; exact ⟨1,by decide⟩; exact ⟨0,by decide⟩
  have cnt : (ctr C x i).card + (ctr C x j).card = 4 := by
    have k : (ctr C x 0).card + (ctr C x 1).card = 4 :=
      (SplitZero.split_count C x M.centers).trans h.n
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact k | exact (Nat.add_comm _ _).trans k
  have pos := card_pos.mpr (both j)
  by_cases all : ∀ y ∈ ctr C x i, y = z ∨ y = t
  · have pair : ctr C x i = {z,t} := Subset.antisymm
      (fun y hy => by simpa using all y hy) (by simp [insert_subset_iff,hz,ht])
    rw [pair,card_pair zt] at cnt
    exact h.two_two ne cheapz hz ht ft all (by omega)
  push Not at all
  obtain ⟨v,hv,vz,vt⟩ := all
  have sub : ({v,z,t} : Finset _) ⊆ ctr C x i := by simp [insert_subset_iff,hv,hz,ht]
  have c : ({v,z,t} : Finset _).card = 3 := by simp [vz,vt,zt]
  have l := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  have three : Three P x i z t v := ⟨h.toBasic,hz,ht,hv,vz,vt,ft,fun y hy => by
    rw [← eq,mem_insert,mem_insert,mem_singleton] at hy
    tauto⟩
  exact three.impossible h ne (by omega) cheapz

end Split
end FourZero

lemma Short.four_zero (s : Short P x) (n : (neighbors M x).card = 4) (g : M.load x = 0)
    (clear : ∀ i, (∀ z ∈ neighbors M x, (C.layerGraph i).Adj x z) →
      ∀ w, DX M x w → (C.layerGraph i).Adj x w →
        M.Y.IsClique {u | M.Y.Adj x u ∧ M.Y.Adj w u})
    (no4 : ∀ i, ∀ a b c d, [a,b,c,d].Nodup →
      (∀ w ∈ [a,b,c,d], DX M x w ∧ (C.layerGraph i).Adj x w) →
      b ∈ flanks C x a → c ∈ flanks C x b → d ∈ flanks C x c → False) : False := by
  have h : FourZero.Case P x := ⟨⟨s,n.le,g,no4⟩,n,clear⟩
  by_cases e : ∃ i, ∀ z ∈ neighbors M x, (C.layerGraph i).Adj x z
  · obtain ⟨i,all⟩ := e
    exact (show FourZero.Main P x i from ⟨h,all⟩).impossible
  apply h.split
  push Not at e
  intro i
  obtain ⟨j,ne⟩ : ∃ j : Fin 2, i ≠ j := by fin_cases i; exact ⟨1,by decide⟩; exact ⟨0,by decide⟩
  obtain ⟨z,hz,miss⟩ := e j
  exact ⟨z,(FourZero.layer_cases ne C hz).resolve_right (fun h => miss (mem_filter.mp h).2)⟩

end EarthMoon.OwnerAccounts
