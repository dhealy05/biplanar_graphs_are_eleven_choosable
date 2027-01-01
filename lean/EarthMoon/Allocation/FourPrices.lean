import EarthMoon.Allocation.IsolatedPrices
import EarthMoon.Allocation.PoorPairs
import EarthMoon.Allocation.FiveOwners

/-!
# Closed four-center owners of locally minimal load two

Each double in the neighborhood is isolated there among doubles or has
one partner. A cheap center has no paired double, so the other centers
account for all the paired spokes. When two centers are cheap, these
other centers have both flanks in pairs.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x a b t v z u w r : M.Vert}

namespace FourTwo

private structure Case (P : PreliminaryClassification C) (x : M.Vert) : Prop where
  s : Short P x
  n : (neighbors M x).card = 4
  m : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y
  g : M.load x = 2

private noncomputable abbrev dbl (M : LoadedMinFailure D) (x : M.Vert) :=
  M.doubles.filter (M.Y.Adj x)

private noncomputable abbrev paired (M : LoadedMinFailure D) (x : M.Vert) :=
  univ.filter (Owners.Paired M x)

private lemma dbl_mem : a ∈ dbl M x ↔ DX M x a := by
  simp [dbl,LoadedMinFailure.doubles,DX]

private lemma pair_mem : a ∈ paired M x ↔ DX M x a ∧ ∃ b, DX M x b ∧ M.Y.Adj a b := by
  simp [paired,Owners.Paired,DX,and_assoc]

private lemma ne_center (da : DX M x a) (hz : z ∈ neighbors M x) : z ≠ a := by
  have h : 3 ≤ M.demand z := (center_neighbor hz).1
  have d : M.demand a = 2 := da.1
  intro e
  rw [e] at h
  omega

private lemma flip : a ∈ flanks C x z ↔ z ∈ flanks C x a := by
  simp only [flank_mem]
  exact exists_congr fun _ => ⟨Adj.symm,Adj.symm⟩

private lemma Case.count (h : Case P x) : (dbl M x).card = 5 := by
  have hd := PoorPairs.double_count h.s.iso
  have n := h.n
  have g := h.g
  unfold neighbors at n
  unfold dbl
  omega

private lemma Case.kind (h : Case P x) (xa : M.Y.Adj x a) :
    DX M x a ∨ a ∈ neighbors M x := by
  by_cases p : M.demand a = 2
  · exact .inl ⟨p,xa⟩
  have l := ((Owners.bounds M).2.2 a).1
  have u : M.demand a ≠ 1 := fun e => h.s.iso.2 a e xa
  have c : 3 ≤ M.demand a := by omega
  exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,c⟩,xa⟩)

private lemma Case.simplicial (h : Case P x) (da : DX M x a) :
    M.Y.IsClique { y | M.Y.Adj x y ∧ M.Y.Adj a y } := by
  intro r hr t ht ne
  by_contra miss
  have := (unit_double_two_mark_deletion M x a r t h.s.iso.1 da.1 da.2 ne miss
    hr.1 ht.1 hr.2 ht.2).1
  have := h.m r hr.1
  have := h.g
  omega

private lemma Case.matched (h : Case P x) (da : DX M x a)
    (db : DX M x b) (dt : DX M x t) (ab : M.Y.Adj a b) (at' : M.Y.Adj a t) : b = t := by
  have hd := local_min_load_two_double_matching M x h.s.iso h.g.ge h.m a da.1 da.2
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at hd
  exact congrArg Subtype.val (hd.elim ⟨b,db.1,db.2,ab⟩ ⟨t,dt.1,dt.2,at'⟩)

private lemma Case.nonedge (h : Case P x) (A : Finset M.Vert)
    (sub : A ⊆ dbl M x) (n : 3 ≤ A.card) :
    ∃ r ∈ A, ∃ t ∈ A, r ≠ t ∧ ¬ M.Y.Adj r t := by
  by_contra! y
  obtain ⟨u,hu,w,hw,b,hb,uw,ub,wb⟩ := two_lt_card.mp n
  exact wb (h.matched (dbl_mem.mp (sub hu)) (dbl_mem.mp (sub hw))
    (dbl_mem.mp (sub hb)) (y u hu w hw uw) (y u hu b hb ub))

private lemma Case.priv (h : Case P x) (da : DX M x a) (db : DX M x b)
    (ab : M.Y.Adj a b) : M.IsPrivateTo a x := by
  intro y dy
  refine ⟨fun ya => ?_,fun e => e.symm ▸ da.2.symm⟩
  by_contra yx
  have miss := PoorPairs.missing h.s.iso.1 dy (Ne.symm yx) (h.s.iso.2 y dy)
    db.1 da.1 db.2 da.2 ya.symm ab.symm
  have n := le_card_sdiff ({a,b} : Finset M.Vert) (dbl M x)
  rw [card_pair ab.ne,h.count] at n
  obtain ⟨r,hr,t,ht,ne,na⟩ := h.nonedge (dbl M x \ {a,b}) sdiff_subset (by omega)
  obtain ⟨dr,nr⟩ := mem_sdiff.mp hr
  obtain ⟨dt,nt⟩ := mem_sdiff.mp ht
  simp only [mem_insert,mem_singleton,not_or] at nr nt
  exact PoorPairs.marked_pair h.s.iso h.g.ge h.m da.1 db.1 da.2 db.2 ab dy yx ya.symm miss
    (dbl_mem.mp dr).2 (dbl_mem.mp dt).2 ne na (Ne.symm nr.1) (Ne.symm nt.1)
    (Ne.symm nr.2) (Ne.symm nt.2)

private lemma Case.cheap_le (h : Case P x) (hz : z ∈ cheap P x) :
    (M.doubles.filter (fun w => M.Y.Adj x w ∧ M.Y.Adj z w)).card ≤ 1 := by
  obtain ⟨hz,q⟩ := mem_filter.mp hz
  obtain ⟨lo,l,f⟩ := h.s.poor hz q
  have n : (M.centers.filter (M.Y.Adj x)).card = 4 := h.n
  exact poor_pair h.s.closed h.s.iso (by rw [n]; decide) h.m lo
    (center_neighbor hz).2.symm l (f (h.m z (center_neighbor hz).2)) (by omega)

private lemma Case.expensive (h : Case P x) (hz : z ∈ neighbors M x)
    (pa : a ∈ paired M x) (za : M.Y.Adj z a) : z ∉ cheap P x := by
  obtain ⟨da,b,db,ab⟩ := pair_mem.mp pa
  have zb := h.simplicial da ⟨(center_neighbor hz).2,za.symm⟩ ⟨db.2,ab⟩ (ne_center db hz)
  intro c
  exact ab.ne (card_le_one.mp (h.cheap_le c)
    a (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,da.1⟩,da.2,za⟩)
    b (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,db.1⟩,db.2,zb⟩))



private lemma exchange (C : TwoLayerCompletion M) (x : M.Vert) (A B : Finset M.Vert) :
    (∑ a ∈ A, (flanks C x a ∩ B).card) =
      ∑ b ∈ B, (flanks C x b ∩ A).card := by
  simp only [inter_comm (flanks C x _) _,← filter_mem_eq_inter,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun v _ => if_congr flip rfl rfl

private lemma Case.dbl_split (h : Case P x) (da : DX M x a) :
    (flanks C x a ∩ neighbors M x).card + (if a ∈ paired M x then 1 else 0) ≥ 2 := by
  let F := flanks C x a
  have sub : F ⊆ (F ∩ neighbors M x) ∪ (F ∩ dbl M x) := by
    intro w hw
    have e := (flank_info hw).2.2.1.symm
    exact mem_union.mpr ((h.kind e).symm.imp (fun i => mem_inter.mpr ⟨hw,i⟩)
      (fun i => mem_inter.mpr ⟨hw,dbl_mem.mpr i⟩))
  have l := (card_le_card sub).trans (card_union_le ..)
  rw [show F.card = 2 from (flank_card C x a).trans (full_spoke h.s.closed da.2)] at l
  refine le_trans l (Nat.add_le_add_left ?_ _)
  split
  · exact card_le_one.mpr (fun b hb t ht => h.matched da
      (dbl_mem.mp (mem_inter.mp hb).2) (dbl_mem.mp (mem_inter.mp ht).2)
      (flank_info (mem_inter.mp hb).1).1 (flank_info (mem_inter.mp ht).1).1)
  · rename_i n
    exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun v hv => n (pair_mem.mpr ⟨da,v,dbl_mem.mp (mem_inter.mp hv).2,
        (flank_info (mem_inter.mp hv).1).1⟩))))

private lemma pair_sub (M : LoadedMinFailure D) (x : M.Vert) : paired M x ⊆ dbl M x :=
  fun _ hw => dbl_mem.mpr (pair_mem.mp hw).1

private lemma Case.pair_count (h : Case P x) :
    2 + (cheap P x).card ≤ (paired M x).card := by
  have le := sum_le_sum (s := dbl M x) (fun a ha => h.dbl_split (dbl_mem.mp ha))
  rw [sum_const,smul_eq_mul,h.count,sum_add_distrib,exchange,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr (pair_sub M x)] at le
  have bound (z) (hz : z ∈ neighbors M x) :
      (flanks C x z ∩ dbl M x).card + (if z ∈ cheap P x then 1 else 0) ≤ 2 := by
    split
    · next c =>
      refine Nat.succ_le_succ (le_trans (card_le_card ?_) (h.cheap_le c))
      intro a ha
      obtain ⟨f,d⟩ := mem_inter.mp ha
      obtain ⟨da,xa⟩ := mem_filter.mp d
      exact mem_filter.mpr ⟨da,xa,(flank_info f).1⟩
    · rw [add_zero]
      exact (card_le_card inter_subset_left).trans
        ((flank_card C x z).le.trans (spoke_bound C x z))
  have l := sum_le_sum bound
  rw [sum_const,smul_eq_mul,h.n,sum_add_distrib,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr (show cheap P x ⊆ neighbors M x from filter_subset ..)] at l
  simp only [Nat.cast_id] at l le
  omega

private lemma Case.saturated (h : Case P x) (n : 2 ≤ (cheap P x).card)
    (hz : z ∈ neighbors M x) (nz : z ∉ cheap P x) :
    flanks C x z ⊆ paired M x := by
  let B := neighbors M x \ cheap P x
  have cb : B.card ≤ 2 := by
    have b : B.card + (cheap P x).card = (neighbors M x).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    rw [h.n] at b
    omega
  have lower (a) (ha : a ∈ paired M x) : 1 ≤ (flanks C x a ∩ B).card := by
    have l := h.dbl_split (pair_mem.mp ha).1
    rw [ite_eq_left ha] at l
    refine le_trans (show 1 ≤ (flanks C x a ∩ neighbors M x).card by omega) (card_le_card ?_)
    intro v hv
    obtain ⟨f,g⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨f,mem_sdiff.mpr ⟨g,h.expensive g ha (flank_info f).1.symm⟩⟩
  have l := sum_le_sum lower
  rw [sum_const,smul_eq_mul,mul_one,exchange] at l
  by_contra miss
  have lt : (flanks C x z ∩ paired M x).card < 2 := by
    rw [← (h.s.full hz).1,← flank_card]
    exact card_lt_card ⟨inter_subset_left,fun e => miss (fun _ k => (mem_inter.mp (e k)).2)⟩
  have small := sum_lt_sum (s := B)
    (fun t _ => (card_le_card (show flanks C x t ∩ paired M x ⊆ flanks C x t from
      inter_subset_left)).trans ((flank_card C x t).le.trans (spoke_bound C x t)))
    ⟨z,mem_sdiff.mpr ⟨hz,nz⟩,lt⟩
  rw [sum_const,smul_eq_mul] at small
  have := h.pair_count
  omega



open Owners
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

private lemma Case.low_many (h : Case P x) (hz : z ∈ neighbors M x) (lo : M.IsLowCenter z)
    (na : a ∈ outside M x) (nw : w ∈ outside M x)
    (za : M.Y.Adj z a) (zw : M.Y.Adj z w) (ne : a ≠ w) (miss : ¬ M.Y.Adj a w)
    (db : DX M x b) (zb : M.Y.Adj z b) (ab : M.Y.Adj a b)
    (dt : DX M x t) (zt : M.Y.Adj z t) (wt : M.Y.Adj w t) (bt : b ≠ t) : False := by
  have xz := (center_neighbor hz).2
  have l := sparse h.s.iso.1 xz lo na nw za zw ne miss {b,t} (by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨db.1,db.2,zb,ab.ne',fun e => miss (e ▸ ab)⟩
    · exact ⟨dt.1,dt.2,zt,fun e => miss (e ▸ wt.symm),wt.ne'⟩)
  rw [card_pair bt] at l
  have pos : 0 < M.unitDeg z := card_pos.mpr
    ⟨x,mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,h.s.iso.1⟩⟩⟩
  have d : 6 ≤ lowSixths C z x := by
    unfold lowSixths
    dsimp only
    split_ifs <;> omega
  have d' : (6 : ℚ) ≤ lowSixths C z x := by exact_mod_cast d
  exact h.lone hz (by linarith only [d',(h.s.low hz lo).1])

private lemma Case.big (h : Case P x) (hz : z ∈ neighbors M x)
    (da : DX M x a) (za : M.Y.Adj z a) (db : DX M x b) (zb : M.Y.Adj z b)
    (ab : M.Y.Adj a b) (xw : M.Y.Adj x w) (zw : M.Y.Adj z w)
    (ne : a ≠ w) (miss : ¬ M.Y.Adj a w) :
    2 / 3 ≤ price P z x := by
  have xz := (center_neighbor hz).2
  by_cases hi : 4 ≤ M.demand z
  · have hf := whole_halves C h.s.iso.1 xz {a,b} (by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact ⟨da.1,za,.inl (h.priv da db ab)⟩
      · exact ⟨db.1,zb,.inl (h.priv db da ab.symm)⟩)
    rw [card_pair ab.ne] at hf
    have k : (6 : ℚ) ≤ centerHalves C z x := by exact_mod_cast hf
    exact le_trans (by linarith only [k]) (high_price P x z hi).1
  have lo : M.IsLowCenter z := by
    have d : 3 ≤ M.demand z := (center_neighbor hz).1
    unfold LoadedMinFailure.IsLowCenter
    omega
  have l := sparse h.s.iso.1 xz lo (out.mpr ⟨da.2,nonunit da.1⟩)
    (out.mpr ⟨xw,fun u => h.s.iso.2 _ u xw⟩) za zw ne miss {b} (by
      intro v hv
      rw [mem_singleton.mp hv]
      exact ⟨db.1,db.2,zb,ab.ne',fun e => miss (e ▸ ab)⟩)
  rw [card_singleton] at l
  have pos : 0 < M.unitDeg z := card_pos.mpr
    ⟨x,mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,h.s.iso.1⟩⟩⟩
  have f := h.s.full hz
  have d : 4 ≤ lowSixths C z x := by
    unfold lowSixths
    dsimp only
    split_ifs <;> omega
  have k : (4 : ℚ) ≤ lowSixths C z x := by exact_mod_cast d
  exact le_trans (by linarith only [k]) (h.s.low hz lo).1



private lemma Case.shadow (h : Case P x) (pa : a ∈ paired M x)
    (xz : M.Y.Adj x z) (za : M.Y.Adj z a)
    (f : w ∈ flanks C x z) (ne : a ≠ w) : M.Y.Adj a w := by
  have zw := (flank_info f).1
  have xw := (flank_info f).2.2.1.symm
  obtain ⟨da,b,db,ab⟩ := pair_mem.mp pa
  rcases h.kind xz with dz|hz
  · exact h.simplicial dz ⟨da.2,za⟩ ⟨xw,zw⟩ ne
  by_contra miss
  have zb := h.simplicial da ⟨xz,za.symm⟩ ⟨db.2,ab⟩ (ne_center db hz)
  have c := h.more_cheap hz (h.big hz da za db zb ab xw zw ne miss)
  have pw := h.saturated c hz (h.expensive hz pa za) f
  obtain ⟨dw,t,dt,wt⟩ := pair_mem.mp pw
  have zt := h.simplicial dw ⟨xz,zw.symm⟩ ⟨dt.2,wt⟩ (ne_center dt hz)
  by_cases hi : 4 ≤ M.demand z
  · have hf := whole_halves C h.s.iso.1 xz {a,b,w} (by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨da.1,za,.inl (h.priv da db ab)⟩
      · exact ⟨db.1,zb,.inl (h.priv db da ab.symm)⟩
      · exact ⟨dw.1,zw,.inl (h.priv dw dt wt)⟩)
    have bw : b ≠ w := fun e => miss (e ▸ ab)
    rw [show ({a,b,w} : Finset M.Vert).card = 3 by simp [ab.ne,ne,bw]] at hf
    have k : (8 : ℚ) ≤ centerHalves C z x := by exact_mod_cast hf
    exact h.lone hz (le_trans (by linarith only [k]) (high_price P x z hi).1)
  have lo : M.IsLowCenter z := by
    have d : 3 ≤ M.demand z := (center_neighbor hz).1
    unfold LoadedMinFailure.IsLowCenter
    omega
  have bt : b ≠ t := by
    intro e
    subst t
    exact miss (h.simplicial db ⟨da.2,ab.symm⟩ ⟨dw.2,wt.symm⟩ ne)
  exact h.low_many hz lo (out.mpr ⟨da.2,nonunit da.1⟩) (out.mpr ⟨dw.2,nonunit dw.1⟩)
    za zw ne miss db zb ab dt zt wt bt

private lemma Case.reach (h : Case P x) (pa : a ∈ paired M x) {i : Fin 2}
    (xa : (C.layerGraph i).Adj x a) (xb : (C.layerGraph i).Adj x b) :
    a = b ∨ M.Y.Adj a b := by
  let T := C.tri i
  let d : T.graph.Dart := ⟨(x,a),C.layer_le_tri i xa⟩
  let e : T.graph.Dart := ⟨(x,b),C.layer_le_tri i xb⟩
  have orbit (n : ℕ) : let u := (T.map.rot ^ n) d
                       u ∈ C.spokes i x ∧ (a = u.snd ∨ M.Y.Adj a u.snd) := by
    induction n with
    | zero => exact ⟨mem_filter.mpr ⟨mem_univ _,rfl,xa⟩,.inl rfl⟩
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      let u := (T.map.rot ^ n) d
      obtain ⟨hu,hv⟩ := C.rotStep h.s.closed i u ih.1
      refine ⟨hu,or_iff_not_imp_left.mpr fun ne => ?_⟩
      rcases ih.2 with eq|au
      · exact eq.symm ▸ hv
      have xz : M.Y.Adj x u.snd := C.subY _ (by
        rw [← (mem_filter.mp ih.1).2.1]
        exact (mem_filter.mp ih.1).2.2)
      refine h.shadow pa xz au.symm ((flank_mem ..).mpr ⟨i,?_⟩) ne
      have ho := (mem_filter.mp ((C.fullOrder h.s.closed i).1.symm ▸ hu :
          T.map.rot u ∈ C.corners i x)).2
      have adj := TriangleSides.face_link C i _ ho.2
      rw [ho.1] at adj
      have endp : (C.facePerm i (T.map.rot u)).snd = u.snd := by
        have r := T.map.rot_fst (C.facePerm i (T.map.rot u)).symm
        change (C.facePerm i (C.facePerm i (C.facePerm i u.symm))).fst =
          (C.facePerm i (T.map.rot u)).snd at r
        rw [show C.facePerm i (C.facePerm i (C.facePerm i u.symm)) = u.symm from
          T.facePerm_cubed _] at r
        exact r.symm
      rw [endp] at adj
      exact adj.symm
  obtain ⟨n,hn⟩ := (T.map.rot_single_cycle d e rfl).exists_nat_pow_eq
  have f := orbit n
  rw [hn] at f
  exact f.2

private lemma Case.layer (h : Case P x) (i : Fin 2) :
    (M.doubles.filter ((C.layerGraph i).Adj x)).card ≤ 2 := by
  let A := M.doubles.filter ((C.layerGraph i).Adj x)
  have sub : A ⊆ dbl M x := fun _ hu =>
    mem_filter.mpr ⟨(mem_filter.mp hu).1,C.subY i (mem_filter.mp hu).2⟩
  by_contra! n
  obtain ⟨a,ha,pa⟩ : ∃ a ∈ A, a ∈ paired M x := by
    by_contra! miss
    have d : Disjoint A (paired M x) := Finset.disjoint_left.mpr miss
    have count := card_le_card (union_subset sub (pair_sub M x))
    rw [card_union_of_disjoint d,h.count] at count
    have k := h.s.cheap_card
    rw [h.n] at k
    have := h.pair_count
    unfold A at count
    omega
  obtain ⟨b,hb,t,ht,ne,na⟩ := h.nonedge A sub n
  have reach (v) (hv : v ∈ A) := h.reach pa (mem_filter.mp ha).2 (mem_filter.mp hv).2
  apply na
  rcases reach b hb with e|ab
  · exact e ▸ (reach t ht).resolve_left (e.symm ▸ ne)
  rcases reach t ht with e|at'
  · exact e ▸ ab.symm
  exact h.simplicial (dbl_mem.mp (sub ha)) ⟨(dbl_mem.mp (sub hb)).2,ab⟩
    ⟨(dbl_mem.mp (sub ht)).2,at'⟩ ne


end FourTwo


/-- At load two, both layers would contain at most two double spokes, but
    the degree of the owner requires five. -/
theorem Short.four_two (s : Short P x) (n : (neighbors M x).card = 4)
    (m : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y) (g : M.load x = 2) : False := by
  have h : FourTwo.Case P x := ⟨s,n,m,g⟩
  have sub : FourTwo.dbl M x ⊆ M.doubles.filter ((C.layerGraph 0).Adj x) ∪
      M.doubles.filter ((C.layerGraph 1).Adj x) := by
    intro a ha
    obtain ⟨d,xa⟩ := mem_filter.mp ha
    rw [← C.layers_sup,sup_adj] at xa
    exact mem_union.mpr (xa.imp (fun p => mem_filter.mpr ⟨d,p⟩) (fun p => mem_filter.mpr ⟨d,p⟩))
  have := (card_le_card sub).trans (card_union_le ..)
  have := h.layer 0
  have := h.layer 1
  have := h.count
  omega


end EarthMoon.OwnerAccounts
