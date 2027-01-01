import EarthMoon.Allocation.LowLists

/-!
# Disjoint positions and direct payments at low centers
-/

namespace EarthMoon.OwnerAccounts

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C} {x y z w : M.Vert}

lemma cost_adj (h : 0 < cost P z x) : M.Y.Adj z x := by
  by_contra hn
  simp [cost,directSixths,hn] at h

lemma cost_free (W : Witnesses P) (h : 0 < cost P z x) :
    x ∉ P.fourPathOwners ∧ x ∉ P.identTriOwners := by
  by_contra! hn
  have he : x ∈ P.fourPathOwners ∪ P.identTriOwners := mem_union.mpr (or_iff_not_imp_left.mpr hn)
  obtain ⟨r,g⟩ := W.unreserved x he z
  have a : ¬raiseAt P z x := fun k => (mem_union.mp he).elim k.1 k.2.1
  have b : ¬(x ∉ P.fourPathOwners ∧ x ∉ P.identTriOwners) :=
    fun k => (mem_union.mp he).elim k.1 k.2
  simp [cost,directSixths,lists,r,g,a,b] at h

lemma cost_bound (P : PreliminaryClassification C) (z x : M.Vert) :
    cost P z x ≤ max (if raiseAt P z x then 3 else 0) (lowSixths C z x) := by
  simp only [cost,directSixths,lists,mem_filter,mem_univ,true_and]
  split
  · exact max_le_max le_rfl (by split <;> omega)
  · exact Nat.zero_le _

lemma excl_iff : excl P z x = 1 ↔ 4 ≤ M.unitDeg z ∧ raiseAt P z x := by
  simp only [excl,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · rintro ⟨l,q⟩
    refine ⟨l,?_⟩
    by_contra hn
    have h := cost_bound P z x
    have := spoke_bound C x z
    simp only [hn,↓reduceIte,lowSixths,show M.unitDeg z ≠ 1 by omega,
      show M.unitDeg z ≠ 2 by omega,show ¬ M.unitDeg z ≤ 3 by omega,false_and] at h
    omega
  · rintro ⟨l,h⟩
    have := spoke_bound C x z
    refine ⟨l,?_⟩
    simp only [cost,directSixths,lists,mem_filter,mem_univ,true_and,h,h.2.2.1,
      ↓reduceIte,lowSixths,show M.unitDeg z ≠ 1 by omega,
      show M.unitDeg z ≠ 2 by omega,show ¬ M.unitDeg z ≤ 3 by omega,false_and]
    split_ifs <;> omega

lemma excl_info (h : excl P z x = 1) :
    M.Y.Adj z x ∧ M.IsIsolatedUnit x ∧ M.load x ≤ M.load z ∧
      C.spokeOrigFaces x z = 2 ∧ 2 ≤ (claims M z x).card ∧ contacts P z x = ∅ := by
  obtain ⟨l,r⟩ := excl_iff.mp h
  obtain ⟨_,i,p,f,d⟩ := r.2.2.2.resolve_left (fun k => by have := k.1; omega)
  refine ⟨r.2.2.1,i,p,f,d,?_⟩
  simp [contacts,r.1,r.2.1,l,r]

lemma excl_cases (P : PreliminaryClassification C) (z x : M.Vert) :
    excl P z x = 0 ∨ excl P z x = 1 := by unfold excl; split <;> simp

noncomputable def used (P : PreliminaryClassification C) (z x : M.Vert) :=
  if excl P z x = 1 then claims M z x else contacts P z x

lemma used_sub (P : PreliminaryClassification C) (z x : M.Vert) :
    used P z x ⊆ claims M z x := by unfold used; split; exact Subset.rfl; exact filter_subset _ _

lemma used_bound (P : PreliminaryClassification C) (z x : M.Vert) :
    2 * excl P z x + deferred P z x ≤ (used P z x).card := by
  have hd := (deferred_bound P z x).1
  rcases excl_cases P z x with h | h
  · simpa [used,h]
  · obtain ⟨_,_,_,_,k,e⟩ := excl_info h
    rw [e,card_empty] at hd
    simp only [used,h,↓reduceIte]
    omega

lemma excl_zero (hz : M.IsLowCenter z) (hl : 6 ≤ M.unitDeg z) (p : M.load z = 0) :
    excl P z x = 0 := by
  rcases excl_cases P z x with h|h
  · exact h
  obtain ⟨zx,i,v,_,n,_⟩ := excl_info h
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp n
  have info (w) (hw : w ∈ claims M z x) :
      M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.IsExclusiveAt z w x := by
    obtain ⟨zw,d,u⟩ := mem_claims.mp hw
    exact ⟨d,zw,u.elim (fun h y hy _ => h y hy) And.right⟩
  obtain ⟨da,za,ea⟩ := info a ha
  obtain ⟨db,zb,eb⟩ := info b hb
  exfalso
  exact (double_with_unit_edge_and_leaves_potential M).2 x z a b i (by omega)
    hz zx.symm hl da db ne ((ea x i.1 zx).mpr rfl).symm ((eb x i.1 zx).mpr rfl).symm
    za zb ⟨ea,eb⟩


lemma flank_info (h : w ∈ flanks C x z) : M.Y.Adj z w ∧ faceClaim C z w x := by
  obtain ⟨i,a⟩ := (flank_mem C x z w).mp h
  exact turn_corner C i x z w a

lemma flank_unused (W : Witnesses P) (hx : x ∈ M.units) (q : 0 < cost P z x)
    (a : excl P z x = 0) (hw : w ∈ flanks C x z) (hy : y ∈ M.units) :
    w ∉ used P z y := by
  intro h
  have he := whole_unique z w y x (mem_filter.mp hy).2 (mem_filter.mp hx).2
    (mem_claims.mp (used_sub P z y h)).2.2 (.inr (flank_info hw).2)
  subst y
  simp only [used,a,zero_ne_one,↓reduceIte] at h
  obtain ⟨p,t⟩ := cost_free W q
  exact (mem_filter.mp h).2.elim p (fun k => k.elim t (fun g => g.1 hw))

lemma crowded_free (hz : M.IsLowCenter z) (hl : 5 ≤ M.unitDeg z) (hx : x ∈ M.units)
    (h : w ∈ flanks C x z) : ¬ M.IsUnitVert w := by
  intro u
  obtain ⟨zw,zx,wx,_⟩ := flank_info h
  exact ((crowded_low_center_cliques_and_sharing M z hz).1 hl).1
    ⟨u,zw⟩ ⟨(mem_filter.mp hx).2,zx⟩ wx.ne wx

lemma ordinary_cost_le (hl : 4 ≤ M.unitDeg z) (a : excl P z x = 0) :
    cost P z x ≤ C.spokeOrigFaces x z := by
  have hn : ¬raiseAt P z x := fun h => by
    have := excl_iff.mpr ⟨hl,h⟩
    omega
  have k := cost_bound P z x
  simpa [lowSixths,hn,show M.unitDeg z ≠ 1 by omega,
    show M.unitDeg z ≠ 2 by omega,show ¬M.unitDeg z ≤ 3 by omega] using k


lemma crowded_halves (W : Witnesses P) (hz : M.IsLowCenter z) (hl : 5 ≤ M.unitDeg z)
    (hx : x ∈ M.units) :
    2 * ((if M.Y.Adj z x then 1 else 0) + 2 * excl P z x +
      (if cost P z x = 2 then 1 else 0) + deferred P z x) +
      (if cost P z x = 1 then 1 else 0) ≤ centerHalves C z x := by
  let U := used P z x
  let F := if 0 < cost P z x ∧ excl P z x = 0 then flanks C x z else ∅
  let X := if M.Y.Adj z x then ({x} : Finset _) else ∅
  have iu (w) (h : w ∈ U) := mem_claims.mp (used_sub P z x h)
  have iff' (w) (h : w ∈ F) : w ∈ flanks C x z ∧ w ∉ U := by
    unfold F at h
    split at h
    · next e => exact ⟨h,flank_unused W hx e.1 e.2 h hx⟩
    · simp at h
  have dis : Disjoint F U := disjoint_left.mpr fun w hw => (iff' w hw).2
  have ns (w) (hw : w ∈ F ∪ U) : ¬M.IsUnitVert w := by
    rcases mem_union.mp hw with h|h
    · exact crowded_free hz hl hx (iff' w h).1
    · exact claim_not_unit (used_sub P z x h)
  have ux : M.IsUnitVert x := (mem_filter.mp hx).2
  have dx : Disjoint (F ∪ U) X := by
    unfold X
    split
    · exact disjoint_singleton_right.mpr fun h => ns x h ux
    · simp
  have sub : F ∪ U ∪ X ⊆ NFinset M.Y z := by
    intro w hw
    apply (mem_neighborFinset _ _ _).mpr
    rcases mem_union.mp hw with h|h
    · exact (mem_union.mp h).elim (fun k => (flank_info (iff' w k).1).1) (fun k => (iu w k).1)
    · unfold X at h
      split at h
      · rwa [mem_singleton.mp h]
      · simp at h
  have H := sum_le_sum_of_subset (f := fun w => spokeHalves C z w x) sub
  have su : (∑ w ∈ U, spokeHalves C z w x) = U.card * 2 := by
    rw [sum_congr (s₂ := U) (g := fun _ => 2) rfl (fun w hw => by
      simp [spokeHalves,ns w (mem_union_right _ hw),(iu w hw).2.2]),sum_const,smul_eq_mul]
  have sx : (∑ w ∈ X, spokeHalves C z w x) = 2 * (if M.Y.Adj z x then 1 else 0) := by
    unfold X
    split <;> simp [spokeHalves,ux]

  have sf : F.card ≤ ∑ w ∈ F, spokeHalves C z w x := by
    simpa using sum_le_sum (s := F) (f := fun _ => (1 : ℕ))
      (g := fun w => spokeHalves C z w x) (fun w hw => by
        simp only [spokeHalves,ns w (mem_union_left _ hw),(flank_info (iff' w hw).1).2,↓reduceIte]
        split <;> decide)
  rw [sum_union dx,sum_union dis,su,sx] at H
  have cnt : 2 * excl P z x + deferred P z x ≤ U.card := used_bound P z x
  have cnt' : 2 * (if cost P z x = 2 then 1 else 0) + (if cost P z x = 1 then 1 else 0)
      ≤ F.card := by
    by_cases a : excl P z x = 0
    · have := ordinary_cost_le (by omega) a
      by_cases h : 0 < cost P z x
      · rw [show F = flanks C x z from ite_eq_left ⟨h,a⟩,flank_card]
        split_ifs <;> omega
      · split_ifs <;> omega
    · have e : cost P z x = 3 := by
        unfold excl at a
        split at a
        · next h => exact h.2
        · contradiction
      simp [e]
  unfold centerHalves
  omega


noncomputable def occupied (P : PreliminaryClassification C) (z : M.Vert) :=
  M.units.biUnion (used P z)

noncomputable def remaining (P : PreliminaryClassification C) (z : M.Vert) :=
  (NFinset M.Y z \ M.units) \ occupied P z

noncomputable def raisesAt (P : PreliminaryClassification C) (z : M.Vert) :=
  ∑ x ∈ M.units, excl P z x

noncomputable def fullAt (P : PreliminaryClassification C) (z : M.Vert) :=
  ∑ x ∈ M.units, if cost P z x = 2 then 1 else 0

noncomputable def slotsAt (P : PreliminaryClassification C) (z : M.Vert) :=
  ∑ x ∈ M.units, deferred P z x

noncomputable def paidAt (P : PreliminaryClassification C) (z : M.Vert) :=
  ∑ x ∈ M.units, cost P z x

noncomputable def sidesAt (P : PreliminaryClassification C) (z : M.Vert) :=
  ∑ x ∈ M.units, (lists P).sides z x

lemma occupied_claim (hw : w ∈ occupied P z) :
    M.Y.Adj z w ∧ M.IsDoubleVert w ∧ ∃ x ∈ M.units, wholeClaim M z w x := by
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hw
  obtain ⟨e,d,c⟩ := mem_claims.mp (used_sub P z x h)
  exact ⟨e,d,x,hx,c⟩

lemma remaining_bound (P : PreliminaryClassification C) (hz : M.IsLowCenter z) :
    (remaining P z).card + 2 * raisesAt P z + slotsAt P z + M.unitDeg z ≤ 13 := by
  have dis : (M.units : Set M.Vert).PairwiseDisjoint (used P z) := by
    intro x hx y hy hxy
    exact disjoint_left.mpr fun w hxw hyw => hxy (claims_unique C hx hy
      (used_sub P z x hxw) (used_sub P z y hyw))
  have k : 2 * raisesAt P z + slotsAt P z ≤ (occupied P z).card := by
    rw [occupied,card_biUnion dis,raisesAt,slotsAt,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun x _ => used_bound P z x
  have sub : occupied P z ⊆ NFinset M.Y z \ M.units := by
    intro w hw
    obtain ⟨e,d,_⟩ := occupied_claim hw
    refine mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr e,fun h => ?_⟩
    have u : M.demand w = 1 := (mem_filter.mp h).2
    change M.demand w = 2 at d
    omega
  have hd : M.demand z = 3 := hz
  unfold LoadedMinFailure.demand at hd
  have e : (NFinset M.Y z).card = deg M.Y z := by
    simp only [NFinset, card_neighborFinset_eq_degree, deg,
      Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have h := card_sdiff_add_card_eq_card sub
  have t := card_sdiff_add_card_inter (NFinset M.Y z) M.units
  unfold remaining LoadedMinFailure.unitDeg
  omega


lemma remaining_centers (P : PreliminaryClassification C) (z : M.Vert) :
    NFinset M.Y z ∩ M.centers ⊆ remaining P z := by
  intro w hw
  have c : 3 ≤ M.demand w := (mem_filter.mp (mem_inter.mp hw).2).2
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hw).1,fun u => ?_⟩,fun d => ?_⟩
  · have : M.demand w = 1 := (mem_filter.mp u).2
    omega
  · have : M.demand w = 2 := (occupied_claim d).2.1
    omega

lemma remaining_flank (W : Witnesses P) (hx : x ∈ M.units) (q : 0 < cost P z x)
    (a : excl P z x = 0) (hw : w ∈ flanks C x z) (nw : ¬ M.IsUnitVert w) :
    w ∈ remaining P z := by
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (flank_info hw).1,
    fun h => nw (mem_filter.mp h).2⟩,fun h => ?_⟩
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp h
  exact flank_unused W hx q a hw hy h

lemma remaining_full (W : Witnesses P) (hx : x ∈ M.units) (q : 0 < cost P z x)
    (a : excl P z x = 0)
    (f : C.spokeOrigFaces x z = 2 ∧ (flanks C x z ∩ M.units).card = 0) :
    M.centerDeg z + 2 ≤ (remaining P z).card + centerSides C z x := by
  have sub : flanks C x z ∪ (NFinset M.Y z ∩ M.centers) ⊆ remaining P z := by
    refine union_subset (fun w hw => remaining_flank W hx q a hw fun u => ?_) (remaining_centers P z)
    have h : 0 < (flanks C x z ∩ M.units).card :=
      card_pos.mpr ⟨w,mem_inter.mpr ⟨hw,mem_filter.mpr ⟨mem_univ _,u⟩⟩⟩
    omega
  have k := card_union_add_card_inter (flanks C x z) (NFinset M.Y z ∩ M.centers)
  have h : flanks C x z ∩ (NFinset M.Y z ∩ M.centers) ⊆ flanks C z x ∩ M.centers := by
    intro w hw
    obtain ⟨hw,h⟩ := mem_inter.mp hw
    obtain ⟨i,u⟩ := (flank_mem C x z w).mp hw
    obtain ⟨j,t⟩ := (turn_corner C i x z w u).2.2.2
    exact mem_inter.mpr ⟨(flank_mem C z x w).mpr ⟨j,t.symm⟩,(mem_inter.mp h).2⟩
  have c := card_le_card h
  have d := card_le_card sub
  rw [flank_card,f.1] at k
  unfold LoadedMinFailure.centerDeg centerSides
  omega

end EarthMoon.OwnerAccounts
