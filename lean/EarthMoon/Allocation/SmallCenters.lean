import EarthMoon.Allocation.LowCompatibility

/-!
# The local position inequalities for up to four unit neighbors
-/

namespace EarthMoon.OwnerAccounts

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C} {x y z w : M.Vert}

lemma paid_large (P : PreliminaryClassification C) {n : ℕ} (h : n * M.unitDeg z < paidAt P z) :
    ∃ x ∈ M.units, n < cost P z x := by
  by_contra! hn
  have t : paidAt P z ≤ ∑ x ∈ M.units, n * (if M.Y.Adj z x then 1 else 0) := by
    refine sum_le_sum fun x hx => ?_
    split
    · simpa using hn x hx
    · next k => simp [cost,directSixths,k]
  rw [← mul_sum,count_unit_spokes] at t
  omega


lemma sides_le (C : TwoLayerCompletion M) (z x : M.Vert) :
    centerSides C z x ≤ M.centerDeg z ∧ centerSides C z x ≤ 2 := by
  refine ⟨card_le_card ?_,(card_le_card inter_subset_left).trans
    ((flank_card C z x).le.trans (spoke_bound C z x))⟩
  intro w hw
  obtain ⟨u,c⟩ := mem_inter.mp hw
  obtain ⟨i,v⟩ := (flank_mem C z x w).mp u
  exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (turn_corner C i z x w v).2.2.1.symm,c⟩

lemma small_high (W : Witnesses P) (hx : x ∈ M.units)
    (hs : 1 ≤ M.unitDeg z ∧ M.unitDeg z ≤ 3) (h : 2 < cost P z x)
    (h₁ : M.unitDeg z = 1 → 6 < cost P z x) :
    (M.unitDeg z = 1 → 6 < cost P z x →
      2 ≤ M.centerDeg z ∧ M.centerDeg z + 2 ≤ (remaining P z).card + centerSides C z x) ∧
    2 ≤ (remaining P z).card ∧
    (M.unitDeg z = 3 → centerSides C z x = 0 → M.centerDeg z + 2 ≤ (remaining P z).card) := by
  have a : excl P z x = 0 := by simp [excl,show ¬4 ≤ M.unitDeg z by omega]
  have d : M.centerDeg z ≤ (remaining P z).card := card_le_card (remaining_centers P z)
  have r := (sides_le C z x).1
  have k := cost_bound P z x
  by_cases hr : raiseAt P z x
  · obtain ⟨l,p,e⟩ := hr.2.2.2.resolve_right (fun t => by have := t.1; omega)
    omega
  simp only [hr,↓reduceIte,Nat.zero_max,lowSixths] at k
  by_cases f : C.spokeOrigFaces x z = 2 ∧ (flanks C x z ∩ M.units).card = 0
  · have := remaining_full W hx (by omega) a f
    split_ifs at k <;> omega
  · simp only [f,and_false,or_false,↓reduceIte] at k
    split_ifs at k <;> omega


lemma one_low (W : Witnesses P) (hz : M.IsLowCenter z)
    (hl : M.unitDeg z = 1) (h : 6 < paidAt P z) :
    2 ≤ M.centerDeg z ∧ sidesAt P z + 2 * slotsAt P z ≤ 22 := by
  obtain ⟨x,hx,q⟩ := paid_large P (z := z) (n := 6) (by omega)
  obtain ⟨p,t⟩ := (small_high W hx (by omega) (by omega) (fun _ => q)).1 hl q
  have k := center_sides_bound P z
  have b := single_le_sum (f := centerSides C z) (fun _ _ => Nat.zero_le _) hx
  have := (sides_le C z x).2
  have := remaining_bound P hz
  unfold sidesAt
  omega

lemma two_low (W : Witnesses P) (hz : M.IsLowCenter z)
    (hl : M.unitDeg z = 2) (h : 4 < paidAt P z) : slotsAt P z ≤ 9 := by
  obtain ⟨x,hx,q⟩ := paid_large P (z := z) (n := 2) (by omega)
  have t := (small_high W hx (by omega) q (by omega)).2.1
  have := remaining_bound P hz
  omega

lemma three_low (W : Witnesses P) (hz : M.IsLowCenter z)
    (hl : M.unitDeg z = 3) (h : 6 < paidAt P z) :
    slotsAt P z ≤ 8 ∧ sidesAt P z + 2 * slotsAt P z + paidAt P z ≤ 26 := by
  obtain ⟨x,hx,q⟩ := paid_large P (z := z) (n := 2) (by omega)
  have t := (small_high W hx (by omega) q (by omega)).2.1
  have b := remaining_bound P hz
  have c := center_sides_bound P z
  have p : M.centerDeg z ≤ (remaining P z).card := card_le_card (remaining_centers P z)
  have rate (y) (hy : y ∈ M.units) :
      cost P z y ≤ 3 * (if M.Y.Adj z y then 1 else 0) := by
    have r := (one_spoke_counts P (reserveList P) (lists P) z y hy).1
    simpa [lowRate,hl,cost] using r
  unfold sidesAt paidAt
  refine ⟨by omega,?_⟩
  by_cases k : M.centerDeg z + 2 ≤ (remaining P z).card
  · have r := sum_le_sum rate
    rw [← mul_sum,count_unit_spokes] at r
    omega
  have r : (∑ y ∈ M.units, cost P z y) ≤
      ∑ y ∈ M.units, (2 * (if M.Y.Adj z y then 1 else 0) + centerSides C z y) := by
    apply sum_le_sum
    intro y hy
    have e := rate y hy
    have u (v : 2 < cost P z y) (i : centerSides C z y = 0) :=
      k ((small_high W hy (by omega) v (by omega)).2.2 hl i)
    have u' : cost P z y ≤ 2 ∨ centerSides C z y ≠ 0 := or_iff_not_imp_left.mpr (fun v => u (by omega))
    split_ifs at * <;> omega
  rw [sum_add_distrib,← mul_sum,count_unit_spokes] at r
  omega


lemma four_low (W : Witnesses P) (hz : M.IsLowCenter z)
    (hl : M.unitDeg z = 4) (ha : raisesAt P z = 3) (hd : slotsAt P z = 3) :
    paidAt P z ≤ 9 := by
  have b := remaining_bound P hz
  have eq : (remaining P z).card = 0 := by omega
  suffices paidAt P z ≤ 3 * raisesAt P z by omega
  rw [paidAt,raisesAt,mul_sum]
  apply sum_le_sum
  intro x hx
  rcases excl_cases P z x with a|a
  · by_contra! t
    have k := ordinary_cost_le (by omega) a
    rw [← flank_card] at k
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (flanks C x z).card by omega)
    have uw : M.IsUnitVert w := by
      by_contra h
      have e : 0 < (remaining P z).card := card_pos.mpr
        ⟨w,remaining_flank W hx (by omega) a hw h⟩
      omega
    obtain ⟨zw,zx,wx,_⟩ := flank_info hw
    have ux : M.IsUnitVert x := (mem_filter.mp hx).2
    have hw' : w ∈ M.units := mem_filter.mpr ⟨mem_univ _,uw⟩
    have aw : excl P z w = 0 := (excl_cases P z w).resolve_right fun e =>
      (excl_info e).2.1.2 x ux wx
    have r : (∑ y ∈ M.units, (excl P z y + (if y = x then 1 else 0) +
        (if y = w then 1 else 0))) ≤ ∑ y ∈ M.units, if M.Y.Adj z y then 1 else 0 := by
      apply sum_le_sum
      intro y _
      by_cases yx : y = x
      · subst y
        simp [a,zx,wx.ne.symm]
      by_cases yw : y = w
      · subst y
        simp [aw,zw,wx.ne]
      simp only [yx,yw,↓reduceIte,add_zero]
      rcases excl_cases P z y with e|e
      · rw [e]; omega
      · simp [e,(excl_info e).1]
    rw [count_unit_spokes,sum_add_distrib,sum_add_distrib] at r
    simp only [sum_ite_eq',hx,hw',↓reduceIte] at r
    unfold raisesAt at ha
    omega
  · have f : cost P z x = 3 := by
      unfold excl at a
      split at a
      · next e => exact e.2
      · contradiction
    omega


theorem low_compatible (W : Witnesses P) (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (z : M.Vert) (hz : z ∈ M.lowCenters)
    (tr : M.load z = 0 → tightRotation (M.unitDeg z) (raisesAt P z) (fullAt P z) (slotsAt P z) →
      ∃ ℓ, ∃ d ∈ (sys ℓ).cSectors, d.fst = z) :
    compatibleLow P sys (reserveList P) (lists P) z := by
  have hz' : M.IsLowCenter z := (mem_filter.mp hz).2
  refine ⟨?_, le_trans (Nat.le_add_right _ _) (center_sides_bound P z),
    one_low W hz', two_low W hz', three_low W hz', four_low W hz', tr⟩
  intro x hx
  exact ⟨(used_bound P z x).trans (card_le_card (used_sub P z x)),
    (deferred_bound P z x).2.1,fun h => crowded_halves W hz' h hx,excl_zero hz'⟩

end EarthMoon.OwnerAccounts
