import EarthMoon.Allocation.LowCompatibility
import EarthMoon.Allocation.LowGapSeparation
import EarthMoon.Allocation.TriangleLists

/-!
# Saturation of tight low-center rotations

Counting the sides of the ordinary full spokes identifies the entire set of
remaining positions. Equality forces each such position to be flanked by two
distinct ordinary units. This supplies the profile for the gap argument.
-/

namespace EarthMoon.OwnerAccounts

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C} {x y z w : M.Vert}

noncomputable def Q (C : TwoLayerCompletion M) (P : PreliminaryClassification C) (ℓ : Fin 2) :=
  univ.filter (C.FundedSector ℓ (G C P ℓ))

lemma Q_funded (C : TwoLayerCompletion M) (P : PreliminaryClassification C)
    (ℓ : Fin 2) (d) (hd : d ∈ Q C P ℓ) : C.FundedSector ℓ (G C P ℓ) d :=
  (mem_filter.mp hd).2

namespace Saturation

private noncomputable def ordinary (P : PreliminaryClassification C) (z : M.Vert) :=
  (NFinset M.Y z ∩ M.units).filter fun x => excl P z x ≠ 1

private lemma ordinary_mem :
    x ∈ ordinary P z ↔ M.IsUnitVert x ∧ M.Y.Adj z x ∧ excl P z x ≠ 1 := by
  simp only [ordinary,mem_filter,mem_inter,NFinset,mem_neighborFinset,
    LoadedMinFailure.units,mem_univ,true_and]
  tauto

private lemma count_raises (P : PreliminaryClassification C) (z : M.Vert) :
    ((NFinset M.Y z ∩ M.units).filter fun x => excl P z x = 1).card =
      raisesAt P z := by
  have eq : (NFinset M.Y z ∩ M.units).filter (fun x => excl P z x = 1) =
      M.units.filter (fun x => excl P z x = 1) := by
    ext x
    simp only [mem_filter,mem_inter,NFinset,mem_neighborFinset]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(excl_info h.2).1,h.1⟩,h.2⟩⟩
  rw [eq,card_filter]
  apply sum_congr rfl
  intro x _
  rcases excl_cases P z x with h|h <;> simp [h]

private lemma count_ordinary (P : PreliminaryClassification C) (z : M.Vert) :
    (ordinary P z).card + raisesAt P z = M.unitDeg z := by
  rw [add_comm,← count_raises]
  exact card_filter_add_card_filter_not _

private def Tight (P : PreliminaryClassification C) (z : M.Vert) : Prop :=
  tightRotation (M.unitDeg z) (raisesAt P z) (fullAt P z) (slotsAt P z)

private lemma full (ht : Tight P z) (hx : x ∈ ordinary P z) :
    cost P z x = 2 ∧ 5 ≤ M.unitDeg z := by
  have k := count_ordinary P z
  have n := card_pos.mpr (show (ordinary P z).Nonempty from ⟨x,hx⟩)
  unfold Tight tightRotation at ht
  have hl : 5 ≤ M.unitDeg z := by omega
  have sz : (M.units.filter (fun y => cost P z y = 2)).card = (ordinary P z).card := by
    rw [card_filter]
    change fullAt P z = _
    omega
  have eq : M.units.filter (fun y => cost P z y = 2) = ordinary P z := by
    refine eq_of_subset_of_card_le ?_ sz.ge
    intro y hy
    obtain ⟨hu,he⟩ := mem_filter.mp hy
    exact ordinary_mem.mpr ⟨(mem_filter.mp hu).2,cost_adj (P := P) (by omega),by simp [excl,he]⟩
  rw [← eq] at hx
  exact ⟨(mem_filter.mp hx).2,hl⟩


private lemma ordinary_spokes (W : Witnesses P) (hz : M.IsLowCenter z) (ht : Tight P z)
    (hx : x ∈ ordinary P z) :
    (flanks C x z).card = 2 ∧ flanks C x z ⊆ remaining P z := by
  obtain ⟨q,l⟩ := full ht hx
  obtain ⟨u,_,nx⟩ := ordinary_mem.mp hx
  have e : excl P z x = 0 := (excl_cases _ _ _).resolve_right nx
  have hu : x ∈ M.units := mem_filter.mpr ⟨mem_univ _,u⟩
  refine ⟨?_,fun w hw => remaining_flank W hu (by omega) e hw (crowded_free hz l hu hw)⟩
  have := ordinary_cost_le (by omega) e
  have := spoke_bound C x z
  rw [flank_card]
  omega

private noncomputable def users (P : PreliminaryClassification C) (z w : M.Vert) :=
  (ordinary P z).filter fun x => w ∈ flanks C x z

private lemma users_sub (P : PreliminaryClassification C) (z w : M.Vert) :
    users P z w ⊆ flanks C z w := by
  intro x hx
  exact (turn_iff C z w x).mp (mem_filter.mp hx).2

private lemma capacity (W : Witnesses P) (hz : M.IsLowCenter z) (ht : Tight P z) :
    (remaining P z).card = (ordinary P z).card ∧
    ∀ w ∈ remaining P z, users P z w = flanks C z w ∧ (users P z w).card = 2 := by
  have upper (w) (_ : w ∈ remaining P z) : (users P z w).card ≤ 2 :=
    (card_le_card (users_sub P z w)).trans ((flank_card C z w).le.trans (spoke_bound C z w))
  have count : (∑ w ∈ remaining P z, (users P z w).card) = (ordinary P z).card * 2 := by
    simp only [users,card_filter]
    rw [sum_comm,← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨size,sub⟩ := ordinary_spokes W hz ht hx
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,size]
  have le := sum_le_sum upper
  rw [count,sum_const,smul_eq_mul] at le
  have size : (remaining P z).card = (ordinary P z).card := by
    have := count_ordinary P z
    have := remaining_bound P hz
    unfold Tight tightRotation at ht
    omega
  have eq := (sum_eq_sum_iff_of_le upper).mp (by rw [count,sum_const,smul_eq_mul,size])
  refine ⟨size,fun w hw => ⟨eq_of_subset_of_card_le (users_sub P z w) ?_,eq w hw⟩⟩
  rw [eq w hw,flank_card]
  exact spoke_bound C z w


private lemma used_eq (W : Witnesses P) (hz : M.IsLowCenter z) (ht : Tight P z)
    (x : M.Vert) (hx : x ∈ M.units) :
    2 * excl P z x + deferred P z x = (used P z x).card := by
  have dis : (M.units : Set M.Vert).PairwiseDisjoint (used P z) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun w wi wj => ne (claims_unique C hi hj
      (used_sub P z i wi) (used_sub P z j wj))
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
  have k := (capacity W hz ht).1
  have ho := count_ordinary P z
  have le := fun y (_ : y ∈ M.units) => used_bound P z y
  apply (sum_eq_sum_iff_of_le le).mp _ x hx
  rw [sum_add_distrib,← mul_sum,← card_biUnion dis]
  change 2 * raisesAt P z + slotsAt P z = (occupied P z).card
  unfold Tight tightRotation at ht
  unfold remaining at k
  change (NFinset M.Y z \ M.units).card + M.unitDeg z = _ at t
  have ll := sum_le_sum le
  rw [sum_add_distrib,← mul_sum,← card_biUnion dis] at ll
  change 2 * raisesAt P z + slotsAt P z ≤ (occupied P z).card at ll
  omega

private lemma raised_flank (W : Witnesses P) (hz : M.IsLowCenter z) (ht : Tight P z)
    (ux : M.IsUnitVert x) (ha : excl P z x = 1)
    (hw : w ∈ flanks C x z) :
    M.IsDoubleVert w ∧ M.IsExclusiveAt z w x ∧
      ∀ i, ∀ g ∈ G C P i, g.fst ≠ w := by
  obtain ⟨_,iso,_,_,_,_⟩ := excl_info ha
  obtain ⟨zw,hc⟩ := flank_info hw
  have occ : w ∈ occupied P z := by
    by_contra hn
    have rem : w ∈ remaining P z := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr zw, fun hu =>
        iso.2 _ (mem_filter.mp hu).2 hc.2.1.symm⟩,hn⟩
    have hu : x ∈ users P z w := by
      rw [((capacity W hz ht).2 _ rem).1]
      exact (turn_iff C z w x).mp hw
    exact (ordinary_mem.mp (mem_filter.mp hu).1).2.2 ha
  obtain ⟨_,dw,y,hy,claim⟩ := occupied_claim occ
  have eq := whole_unique z w y x (mem_filter.mp hy).2 ux claim (.inr hc)
  subst y
  refine ⟨dw,claim.elim (fun p t u _ => p _ u) And.right,?_⟩
  intro i g hg e
  obtain ⟨_,y,ht,priv⟩ := mem_filter.mp hg
  rw [e] at priv
  have eq := (priv x ux).mp hc.2.1
  exact (excl_iff.mp ha).2.2.1 (eq.symm ▸ ht)


private lemma single (W : Witnesses P) (hz : M.IsLowCenter z) (ht : Tight P z)
    (hl : M.unitDeg z = 6) (w : M.Vert) (zw : M.Y.Adj z w) (nu : ¬ M.IsUnitVert w)
    (hn : ∀ x, M.IsUnitVert x → M.Y.Adj z x → excl P z x ≠ 1 → w ∉ flanks C x z) :
    M.IsDoubleVert w ∧ ∀ i, ∀ g ∈ G C P i, g.fst ≠ w := by
  have occ : w ∈ occupied P z := by
    by_contra h
    have rem : w ∈ remaining P z := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr zw,fun h => nu (mem_filter.mp h).2⟩,h⟩
    have hu := ((capacity W hz ht).2 w rem).2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (users P z w).card by omega)
    obtain ⟨hm,hw⟩ := mem_filter.mp hx
    obtain ⟨ux,zx,n⟩ := ordinary_mem.mp hm
    exact hn x ux zx n hw
  have d := (occupied_claim occ).2.1
  refine ⟨d,?_⟩
  intro i g hg he
  obtain ⟨_,x,hx,priv⟩ := mem_filter.mp hg
  rw [he] at priv
  have u := (W.tri x hx).1
  have hzero : excl P z x = 0 :=
    (excl_cases _ _ _).resolve_right (fun h => (excl_iff.mp h).2.2.1 hx)
  have mem : w ∈ used P z x := by
    rw [used,ite_eq_right (by omega)]
    exact deferred_claim d priv (.inr hx) zw
  have heq := used_eq W hz ht x u
  have hpos := card_pos.mpr (show (used P z x).Nonempty from ⟨w,mem⟩)
  have low : 0 < deferred P z x := by omega
  have hi : deferred P z x ≤ slotsAt P z :=
    single_le_sum (f := deferred P z) (fun _ _ => Nat.zero_le _) u
  have h1 : slotsAt P z = 1 := by unfold Tight tightRotation at ht; omega
  simp only [deferred,lists,hx,↓reduceIte,card_empty,zero_add] at low hi
  omega

private lemma profile (W : Witnesses P) (hz : M.IsLowCenter z) (hp : M.load z = 0)
    (ht : Tight P z) :
    LowGap.Profile C z (fun x => excl P z x = 1) (G C P) := by
  constructor
  · intro x ux _ e
    obtain ⟨_,iso,v,fc,_,_⟩ := excl_info e
    exact ⟨(flank_card _ _ _).trans fc,iso,by omega,fun _ hw => raised_flank W hz ht ux e hw⟩
  · intro x ux zx h
    have hx : x ∈ ordinary P z := ordinary_mem.mpr ⟨ux,zx,h⟩
    obtain ⟨size,sub⟩ := ordinary_spokes W hz ht hx
    refine ⟨size,fun w hw => ?_⟩
    have rem := sub hw
    have hu := ((capacity W hz ht).2 _ rem).2
    have k : 0 < ((users P z w).erase x).card := by
      rw [card_erase_of_mem (show x ∈ users P z w from mem_filter.mpr ⟨hx,hw⟩),hu]
      decide
    obtain ⟨y,hy⟩ := card_pos.mp k
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    obtain ⟨hy,wy⟩ := mem_filter.mp hy
    obtain ⟨uy,zy,ny⟩ := ordinary_mem.mp hy
    exact ⟨fun u => (mem_sdiff.mp (mem_sdiff.mp rem).1).2 (mem_filter.mpr ⟨mem_univ _,u⟩),
      y,uy,zy,ny,ne,wy⟩
  · exact single W hz ht

private lemma profile_count (P : PreliminaryClassification C) (z : M.Vert)
    (p : M.Vert → Prop) (h : ∀ x, p x ↔ excl P z x = 1) :
    ((NFinset M.Y z ∩ M.units).filter p).card = raisesAt P z := by
  rw [← count_raises]
  congr 1
  ext x
  simp only [mem_filter,h]

private lemma relief (W : Witnesses P) (hz : M.IsLowCenter z) (hp : M.load z = 0)
    (ht : Tight P z) :
    ∃ i, ∃ d : (C.tri i).graph.Dart, d.fst = z ∧ C.FundedSector i (G C P i) d := by
  apply (profile W hz hp ht).sector hz hp
  dsimp only
  rw [profile_count P z _ (fun _ => Iff.rfl)]
  unfold Tight tightRotation at ht
  omega

end Saturation

/-- The scheduled layer requests include a sector for every tight overrun. -/
theorem tight_sector (W : Witnesses P) (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (hQ : ∀ ℓ, (sys ℓ).cSectors = Q C P ℓ) (z : M.Vert)
    (hz : M.IsLowCenter z) (hp : M.load z = 0)
    (ht : tightRotation (M.unitDeg z) (raisesAt P z) (fullAt P z) (slotsAt P z)) :
    ∃ ℓ, ∃ d ∈ (sys ℓ).cSectors, d.fst = z := by
  obtain ⟨i,d,eq,ok⟩ := Saturation.relief W hz hp ht
  exact ⟨i,d,(hQ i).symm ▸ mem_filter.mpr ⟨mem_univ _,ok⟩,eq⟩

end EarthMoon.OwnerAccounts
