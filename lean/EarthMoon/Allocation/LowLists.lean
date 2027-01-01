import EarthMoon.Allocation.OwnerListsBridge
import EarthMoon.Local.CrowdedLowAndFourPath

/-!
# Simultaneous selection of exclusive raises, private contacts and triangle sides
-/

namespace EarthMoon.OwnerAccounts

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}

noncomputable def claims (M : LoadedMinFailure D) (z x : M.Vert) :=
  (NFinset M.Y z ∩ M.doubles).filter (fun w => wholeClaim M z w x)

noncomputable def centerSides (C : TwoLayerCompletion M) (z w : M.Vert) :=
  (flanks C z w ∩ M.centers).card

def raiseAt (P : PreliminaryClassification C) (z x : M.Vert) : Prop :=
  x ∉ P.fourPathOwners ∧ x ∉ P.identTriOwners ∧ M.Y.Adj z x ∧
    ((M.unitDeg z = 3 ∧ 2 ≤ M.centerDeg z ∧ 1 ≤ centerSides C z x) ∨
    (4 ≤ M.unitDeg z ∧ M.IsIsolatedUnit x ∧ M.load x ≤ M.load z ∧
      C.spokeOrigFaces x z = 2 ∧ 2 ≤ (claims M z x).card))

/-- All contacts of a deferred owner, and all unused contacts of direct owners.
    Each double is claimed by at most one unit at the given center. -/
noncomputable def contacts (P : PreliminaryClassification C) (z x : M.Vert) :=
  (claims M z x).filter fun w => x ∈ P.fourPathOwners ∨ x ∈ P.identTriOwners ∨
    (w ∉ flanks C x z ∧ ¬(4 ≤ M.unitDeg z ∧ raiseAt P z x))

noncomputable def lists (P : PreliminaryClassification C) : LowLists M where
  raises := univ.filter (fun p => raiseAt P p.2 p.1)
  singles := fun z x => if x ∈ P.identTriOwners then ∅ else contacts P z x
  triples := fun z x => if x ∈ P.identTriOwners ∧ 3 ≤ (contacts P z x).card then 1 else 0
  sides := fun z x => if x ∈ P.identTriOwners ∧ 3 ≤ (contacts P z x).card then
    min 6 (∑ w ∈ contacts P z x, centerSides C z w) else 0

noncomputable def cost (P : PreliminaryClassification C) (z x : M.Vert) :=
  directSixths P (reserveList P) (lists P) z x

noncomputable def excl (P : PreliminaryClassification C) (z x : M.Vert) : ℕ :=
  if 4 ≤ M.unitDeg z ∧ cost P z x = 3 then 1 else 0

noncomputable def deferred (P : PreliminaryClassification C) (z x : M.Vert) :=
  ((lists P).singles z x).card + 3 * (lists P).triples z x

lemma deferred_bound (P : PreliminaryClassification C) (z x : M.Vert) :
    deferred P z x ≤ (contacts P z x).card ∧
    (lists P).sides z x ≤ 6 * (lists P).triples z x ∧
    (lists P).sides z x ≤ ∑ w ∈ contacts P z x, centerSides C z w := by
  unfold deferred
  simp only [lists]
  by_cases h : x ∈ P.identTriOwners
  · simp only [h,true_and,↓reduceIte,card_empty]
    split <;> simp_all
  · simp [h]

lemma mem_claims {z x w : M.Vert} :
    w ∈ claims M z x ↔ M.Y.Adj z w ∧ M.IsDoubleVert w ∧ wholeClaim M z w x := by
  simp only [claims, mem_filter, mem_inter, NFinset, mem_neighborFinset, LoadedMinFailure.doubles,
    mem_univ, true_and, and_assoc]

lemma claim_not_unit {z x w : M.Vert} (h : w ∈ claims M z x) : ¬ M.IsUnitVert w := by
  have hd : M.demand w = 2 := (mem_claims.mp h).2.1
  change M.demand w ≠ 1
  omega

lemma deferred_claim {z x w : M.Vert} (hd : M.IsDoubleVert w)
    (hw : M.IsPrivateTo w x) (h : x ∈ P.fourPathOwners ∨ x ∈ P.identTriOwners)
    (hz : M.Y.Adj z w) : w ∈ contacts P z x :=
  mem_filter.mpr ⟨mem_claims.mpr ⟨hz,hd,.inl hw⟩,h.imp_right Or.inl⟩

lemma path_list (W : Witnesses P) (x : M.Vert) (hp : x ∈ P.fourPathOwners) :
    x ∈ M.units ∧ (∀ z, (x,z) ∉ reserveList P ∧ (x,z) ∉ P.sixContactGroups) ∧
    ∃ A : Finset M.Vert, A.card = 4 ∧
      (∀ w ∈ A, M.IsDoubleVert w ∧ M.IsPrivateTo w x ∧
        8 ≤ (M.centers.filter (M.Y.Adj w)).card) ∧
      ∀ z ∈ M.lowCenters, A.filter (M.Y.Adj z) ⊆ (lists P).singles z x := by
  obtain ⟨hu,_,h⟩ := W.path x hp
  obtain ⟨A,n,d⟩ := path_positions h
  refine ⟨hu,W.unreserved x (mem_union_left _ hp),A,n,d,?_⟩
  intro z _ w hw
  obtain ⟨hw,zw⟩ := mem_filter.mp hw
  have nt : x ∉ P.identTriOwners := disjoint_left.mp W.disj hp
  simp only [lists,nt,↓reduceIte]
  exact deferred_claim (d w hw).1 (d w hw).2.1 (.inl hp) zw

lemma turn_iff (C : TwoLayerCompletion M) (z w x : M.Vert) :
    w ∈ flanks C x z ↔ x ∈ flanks C z w := by
  constructor
  · intro h
    obtain ⟨i,a⟩ := (flank_mem C x z w).mp h
    exact (flank_mem C z w x).mpr (turn_corner C i x z w a).2.2.2
  · intro h
    obtain ⟨i,a⟩ := (flank_mem C z w x).mp h
    obtain ⟨k,b⟩ := (turn_corner C i z x w a.symm).2.2.2
    exact (flank_mem C x z w).mpr ⟨k,b.symm⟩

lemma claims_unique {z w x y : M.Vert} (C : TwoLayerCompletion M)
    (hx : x ∈ M.units) (hy : y ∈ M.units)
    (h : w ∈ claims M z x) (k : w ∈ claims M z y) : x = y :=
  whole_unique (C := C) z w x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
    (mem_claims.mp h).2.2 (.inl (mem_claims.mp k).2.2)

lemma center_sides_bound (P : PreliminaryClassification C) (z : M.Vert) :
    (∑ x ∈ M.units, (lists P).sides z x) + (∑ x ∈ M.units, centerSides C z x)
      ≤ 2 * M.centerDeg z := by
  have h : (∑ x ∈ M.units, (lists P).sides z x) ≤ ∑ w ∈ M.doubles, centerSides C z w := by
    apply (sum_le_sum fun x _ => (deferred_bound P z x).2.2).trans
    let T := fun x => contacts P z x
    have disj : (M.units : Set M.Vert).PairwiseDisjoint T := by
      intro x hx y hy hxy
      exact disjoint_left.mpr fun w hxw hyw => hxy (claims_unique C hx hy
        (mem_filter.mp hxw).1 (mem_filter.mp hyw).1)
    rw [← sum_biUnion disj]
    apply sum_le_sum_of_subset
    intro w hw
    obtain ⟨x,_,hw⟩ := mem_biUnion.mp hw
    exact (mem_inter.mp (mem_filter.mp (mem_filter.mp hw).1).1).2
  have dis : Disjoint M.doubles M.units := by
    refine disjoint_left.mpr fun w hw hu => ?_
    have d : M.demand w = 2 := (mem_filter.mp hw).2
    have u : M.demand w = 1 := (mem_filter.mp hu).2
    omega
  refine le_trans (Nat.add_le_add_right h _) ?_
  rw [← sum_union dis]
  apply (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans
  let N := NFinset M.Y z ∩ M.centers
  have eq (w : M.Vert) : flanks C z w ∩ M.centers = N.filter (fun y => w ∈ flanks C z y) := by
    ext y
    simp only [N,mem_filter,mem_inter,flank_mem,NFinset,mem_neighborFinset]
    constructor
    · rintro ⟨⟨i,a⟩,m⟩
      exact ⟨⟨(turn_corner C i z w y a).2.2.1.symm,m⟩,i,a.symm⟩
    · rintro ⟨⟨_,m⟩,i,a⟩
      exact ⟨⟨i,a.symm⟩,m⟩
  change _ ≤ 2 * N.card
  simp only [centerSides,eq,card_filter]
  rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  rw [← card_filter,filter_mem_eq_inter,univ_inter,flank_card]
  exact spoke_bound C z y


/-- The price of the two payments at a center, written independently of
    the choice of requests in either layer. -/
noncomputable def price (P : PreliminaryClassification C) (z x : M.Vert) : ℚ :=
  if 4 ≤ M.demand z then
    if M.demand z = 4 then fourPrice C (reserveList P) z x else (centerHalves C z x : ℚ) / 6
  else (cost P z x : ℚ) / 6 + listPay (lists P) z x

lemma price_eq (W : Witnesses P) (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (z x : M.Vert) (hz : z ∈ M.centers) (hx : x ∈ M.units) :
    let S := seed P sys (reserveList P) W.sub (lists P)
    (baseOffers S).directSpokePay z x + (baseOffers S).deferredListPay z x = price P z x := by
  intro S
  unfold price
  split
  · next h => rw [extend_payment S z x h hx]; rfl
  · next h =>
    have t : 3 ≤ M.demand z := (mem_filter.mp hz).2
    have lo : z ∈ M.lowCenters := mem_filter.mpr ⟨mem_univ _,show M.demand z = 3 by omega⟩
    rw [seed_direct _ _ _ _ _ z x lo hx]
    simp only [S,baseOffers,h,seed,lo,hx,and_self,↓reduceIte,cost]

lemma price_nonneg (P : PreliminaryClassification C) (z x : M.Vert) : 0 ≤ price P z x := by
  unfold price fourPrice
  split_ifs <;> first | positivity | exact add_nonneg (by positivity) (le_trans (by positivity) (list_min _ _ _))

end EarthMoon.OwnerAccounts
