import EarthMoon.Planar.NoBiplanarK9
import EarthMoon.Polynomial.CappedRing
import EarthMoon.Polynomial.Master
import EarthMoon.Local.DoubleTriangles
import EarthMoon.Local.ClawAndLowCommonPair
import EarthMoon.Local.LowerNeighbor
import EarthMoon.Local.ExcessTwelveThirteen
import EarthMoon.Regions.ReservationHelpers
import EarthMoon.Regions.PreliminaryOwners
import EarthMoon.Regions.HallPlacement

/-!
# Center Position Accounting, Master Allocation Schedule, and Base Owner Classes

Main declarations:
- `EarthMoon.AllocationSchedule`
- `EarthMoon.six_contact_group_triangle_pricing`
- `EarthMoon.open_four_and_closed_six_coverage`
- `EarthMoon.lower_neighbor_split_one_reservation`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

/-- **Definition: Simultaneous Discharging Allocation Schedule on a
    Two-Layer Completion $(\widetilde{H}_1, \widetilde{H}_2)$ of $(Y, p)$.** -/
structure AllocationSchedule {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) where
  /-- Valid seven-family layer insertion request systems for both completed layers. -/
  reqSys : ∀ ℓ : Fin 2, LayerRequestSystem C ℓ
  /-- Preliminary `≤ 2`-center classification from `EarthMoon.preliminary_owner_assignments`. -/
  prelim : PreliminaryClassification C
  /-- Total unit-cost triple reservations `(owner x, center z)` across preliminary, closed
      lower-neighbor, and open `k = 2` lone-center reservations. -/
  unitReservations : Finset (M.Vert × M.Vert)
  prelim_res_sub : prelim.prelimReservations ⊆ unitReservations
  /-- Direct spoke, wholly-original face half-side, and private/exclusive double-replacement
      payments from active center `z` to unit neighbor `x`. -/
  directSpokePay : M.Vert → M.Vert → ℚ
  /-- Deferred single-position private double-list and identical-exterior triangle payments
      from active center `z` to unit owner `x`. -/
  deferredListPay : M.Vert → M.Vert → ℚ
  /-- Auxiliary layer-insertion payment (from `E, J, H, G, D`) credited directly to unit `x`. -/
  insertUnitPay : M.Vert → ℚ
  /-- Tight-overrun relief (`≤ 1/6`) transferred from low center `z ∈ T₃` to its dedicated broken
      double-to-double sector `C_z ∈ cSectors`. -/
  lowSectorRelief : M.Vert → ℚ
  nonneg_direct : ∀ z x, 0 ≤ directSpokePay z x
  nonneg_deferred : ∀ z x, 0 ≤ deferredListPay z x
  nonneg_insert : ∀ x, 0 ≤ insertUnitPay x
  nonneg_relief : ∀ z, 0 ≤ lowSectorRelief z
  support_centers :
    ∀ z x, (z ∉ M.centers ∨ x ∉ M.units) →
      directSpokePay z x = 0 ∧ deferredListPay z x = 0
  direct_adj : ∀ z x, ¬ M.Y.Adj z x → directSpokePay z x = 0
  support_insert : ∀ x, x ∉ M.units → insertUnitPay x = 0
  relief_low_only : ∀ z, z ∉ M.lowCenters → lowSectorRelief z = 0
  relief_bound : ∀ z ∈ M.lowCenters, lowSectorRelief z ≤ (1 : ℚ) / 6
  /-- Total auxiliary insertion credits plus low-center sector transfers never exceed the
      expenditure of the valid layer request systems `(reqSys 0, reqSys 1)`. -/
  insert_budget_accounting :
    (∑ x ∈ M.units, insertUnitPay x) + (∑ z ∈ M.lowCenters, lowSectorRelief z) ≤
      ∑ ℓ : Fin 2,
        ((((reqSys ℓ).eReqs.card + (reqSys ℓ).jUnits.card + (reqSys ℓ).hUnits.card +
           (reqSys ℓ).gReqs.card + (reqSys ℓ).cSectors.card : ℕ) : ℚ) +
          ((reqSys ℓ).dDoubles.card : ℚ) / 3)

namespace AllocationSchedule

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} {C : TwoLayerCompletion M} (S : AllocationSchedule C)

/-- Untruncated total payment offered to unit `x` across active centers and auxiliary insertions. -/
noncomputable def rawUnitOffer (x : M.Vert) : ℚ :=
  (∑ z ∈ M.centers, (S.directSpokePay z x + S.deferredListPay z x)) + S.insertUnitPay x

/-- Unit `x` is covered to its deficit `δ_x = (2 - f_x)_+`. -/
def CoversUnit (x : M.Vert) : Prop :=
  (C.deficit x : ℚ) ≤ S.rawUnitOffer x

/-- Gross payment emitted by active center `z` before any tight-sector relief `C_z`. -/
noncomputable def rawCenterSpend (z : M.Vert) : ℚ :=
  ∑ x ∈ M.units, (S.directSpokePay z x + S.deferredListPay z x)

/-- Net payment charged against active center `z`'s capacity `2(b_z - 2)`. -/
noncomputable def netCenterSpend (z : M.Vert) : ℚ :=
  S.rawCenterSpend z - S.lowSectorRelief z

/-- Number `k_total(z)` of unit-cost triple reservations placed at center `z`. -/
noncomputable def reservationCountAt (z : M.Vert) : ℕ :=
  (S.unitReservations.filter (fun p => p.2 = z)).card

/-- Predicate marking schedules built according to the fixed Master Allocation Table (Table 1)
    of `EarthMoon.AllocationSchedule` (Classes 0–9). -/
def IsMasterTableSchedule : Prop :=
  (∀ x ∈ C.setE0, 2 ≤ S.insertUnitPay x) ∧
  (∀ u ∈ C.setJ, u ∉ C.setE0 → 1 ≤ S.insertUnitPay u) ∧
  (∀ x ∈ M.units, ∀ z ∈ M.centers, M.Y.Adj x z →
    (x, z) ∉ S.unitReservations → x ∉ S.prelim.fourPathOwners → x ∉ S.prelim.identTriOwners →
    ((C.spokeOrigFaces x z : ℚ) / 6 ≤ S.directSpokePay z x)) ∧
  (∀ p ∈ S.unitReservations,
    M.IsIsolatedUnit p.1 ∧ 2 ≤ M.load p.1 ∧ M.IsHighCenter p.2 ∧
    M.load p.2 = 0 ∧ M.Y.Adj p.1 p.2 ∧ 1 ≤ S.directSpokePay p.2 p.1) ∧
  (∀ p ∈ S.prelim.sixContactGroups, 1 ≤ S.directSpokePay p.2 p.1) ∧
  (∀ x ∈ S.prelim.fourPathOwners, 2 ≤ ∑ z ∈ M.centers, S.deferredListPay z x) ∧
  (∀ x ∈ S.prelim.identTriOwners,
    (C.deficit x : ℚ) ≤ (∑ z ∈ M.centers, S.deferredListPay z x) + S.insertUnitPay x)

end AllocationSchedule

open Finset

/-- **Lemma: Double-Triangle Pricing of
    Every Preliminary Six-Contact Group ($4 \times 1/4$ at $b_z = 4$; $3 \times 1/3$ at $b_z \ge 5$).** -/
theorem six_contact_group_triangle_pricing {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) (P : PreliminaryClassification C) :
    ∀ p ∈ P.sixContactGroups,
      let x := p.1
      let z := p.2
      4 ≤ M.demand z ∧
      ∃ A : Finset M.Vert,
        A.card = 3 ∧ M.Y.IsClique (A : Set M.Vert) ∧
        (∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj x w ∧ M.Y.Adj z w) ∧
        (M.demand z = 4 → ∀ w ∈ A, M.IsExclusiveAt z w x) ∧
        (5 ≤ M.demand z → 2 ≤ (A.filter (fun w => M.IsPrivateTo w x)).card) := by
  classical
  intro p hp
  obtain ⟨hx, hx0, _, hz, hd, hxz, A, _, hA, _, _, h, ht⟩ := P.sixContact_has_triangle p hp
  have ha := fun w (hw : w ∈ A) => h w (mem_union_left _ hw)
  have sub : ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj p.1 w :=
    fun w hw => ⟨(ha w hw).1, (ha w hw).2.1⟩
  refine ⟨hd, A, hA, ht, ha, ?_, ?_⟩
  · intro he
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < A.card by omega)
    exact (double_triangle_spokes_exclusive_le_four M _ _ hx.1 hz hxz A hA sub ht
      ⟨w, hw, (ha w hw).2.2⟩).2.2 he.le
  · intro _
    apply double_triangle_two_private_members M _ hx A hA sub ht
    -- Eight remaining neighbors together with the owner cannot form a K₉.
    let B := M.Y.neighborFinset p.1 \ A
    have adj (i) (hi : i ∈ B) := (mem_neighborFinset _ _ _).mp (mem_sdiff.mp hi).1
    have hn : ¬ M.Y.IsClique (B : Set M.Vert) := by
      intro hc
      have hb : IsBiplanar M.Y :=
        ⟨_, _, C.layer_planar 0, C.layer_planar 1, C.layers_disjoint, C.layers_sup⟩
      have h8 := not_isBiplanar_completeGraph_nine.2.2 M.Y hb (insert p.1 B)
        (by rw [coe_insert, isClique_insert]; exact ⟨hc, fun i hi _ => adj i hi⟩)
      rw [card_insert_of_notMem (fun h => (adj _ h).ne rfl)] at h8
      have hB := card_le_card_sdiff_add_card (s := M.Y.neighborFinset p.1) (t := A)
      have hdg := hx.1
      rw [LoadedMinFailure.IsUnitVert, LoadedMinFailure.demand, hx0, deg,
        Nat.card_eq_fintype_card, card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree] at hdg
      unfold B at h8
      omega
    unfold SimpleGraph.IsClique Set.Pairwise at hn
    push Not at hn
    obtain ⟨i, hi, j, hj, hij, hn⟩ := hn
    exact ⟨i, j, (mem_sdiff.mp hi).2, (mem_sdiff.mp hj).2, hij, adj i hi, adj j hj, hn⟩

namespace TwoLayerCompletion

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (C : TwoLayerCompletion M)

-- Rotation facts from Regions.Base, used here to distinguish the two sides of a spoke.
private lemma srcFace (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ d).fst = d.snd :=
  (C.tri ℓ).map.rot_fst d.symm

private lemma cubeFace (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d)) = d :=
  (C.tri ℓ).facePerm_cubed d

private lemma endFace (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ (C.facePerm ℓ d)).snd = d.fst := by
  rw [← srcFace, cubeFace]

-- A two-cycle at a vertex would exhaust its rotation and force degree at most two.
private lemma noSwap {W : Type*} [Fintype W] (T : SphereTriangulation W)
    (a b : T.graph.Dart) (ha : T.map.rot a = b) (hb : T.map.rot b = a) : False := by
  classical
  have orbit (n : ℕ) : (T.map.rot ^ n) a = a ∨ (T.map.rot ^ n) a = b := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · rw [h, ha]; exact Or.inr rfl
      · rw [h, hb]; exact Or.inl rfl
  have sub : T.graph.neighborFinset a.fst ⊆ ({a.snd, b.snd} : Finset W) := by
    intro w hw
    let d : T.graph.Dart := ⟨(a.fst, w), (T.graph.mem_neighborFinset _ _).mp hw⟩
    obtain ⟨n, hn⟩ := (T.map.rot_single_cycle a d rfl).exists_nat_pow_eq
    have h := orbit n
    rw [hn] at h
    exact mem_insert.mpr (h.imp (congrArg (fun e : T.graph.Dart => e.snd))
      (fun e => mem_singleton.mpr (congrArg (fun e : T.graph.Dart => e.snd) e)))
  have h := card_le_card sub
  rw [card_neighborFinset_eq_degree] at h
  have hmin := (exists_sphereTriangulation_completion.1 T).2.2.1 a.fst
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hmin
  have := card_insert_le a.snd ({b.snd} : Finset W)
  rw [card_singleton] at this
  omega

private lemma neOpp (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ d).snd ≠ (C.facePerm ℓ d.symm).snd := by
  intro heq
  have hd : C.facePerm ℓ (C.facePerm ℓ d.symm) = (C.facePerm ℓ d).symm := by
    apply Dart.ext
    apply Prod.ext
    · exact (C.srcFace ℓ _).trans heq.symm
    · exact (C.endFace ℓ _).trans (C.srcFace ℓ d).symm
  apply noSwap (C.tri ℓ) d.symm (C.facePerm ℓ d) rfl
  have h := C.cubeFace ℓ d.symm
  rw [hd] at h
  change (C.tri ℓ).map.rot (C.facePerm ℓ d).symm.symm = _ at h
  rwa [Dart.symm_symm] at h

private lemma subY (ℓ : Fin 2) : C.layerGraph ℓ ≤ M.Y := by
  rw [← C.layers_sup]
  fin_cases ℓ
  · exact le_sup_left
  · exact le_sup_right

private lemma linkEdges {ℓ : Fin 2} {x a b : M.Vert} (h : (C.origLink ℓ x).Adj a b) :
    M.Y.Adj x a ∧ M.Y.Adj x b ∧ M.Y.Adj a b := by
  have edges (d : (C.tri ℓ).graph.Dart) (hd : C.IsWhollyOriginalDart ℓ d) :
      M.Y.Adj d.fst d.snd ∧ M.Y.Adj d.fst (C.facePerm ℓ (C.facePerm ℓ d)).fst ∧
        M.Y.Adj d.snd (C.facePerm ℓ (C.facePerm ℓ d)).fst := by
    obtain ⟨h₁, h₂, h₃⟩ := hd
    rw [C.endFace] at h₃
    rw [C.srcFace] at h₂
    exact ⟨C.subY ℓ h₁, (C.subY ℓ h₃).symm, by rw [C.srcFace]; exact C.subY ℓ h₂⟩
  rcases h.2 with ⟨d, rfl, hd, rfl, rfl⟩ | ⟨d, rfl, hd, rfl, rfl⟩
  · exact edges d hd
  · obtain ⟨ha, hb, hab⟩ := edges d hd
    exact ⟨hb, ha, hab.symm⟩

variable (ℓ : Fin 2) (x : M.Vert)

private noncomputable def spokes : Finset (C.tri ℓ).graph.Dart :=
  univ.filter fun d => d.fst = x ∧ (C.layerGraph ℓ).Adj d.fst d.snd

private noncomputable def corners : Finset (C.tri ℓ).graph.Dart :=
  univ.filter fun d => d.fst = x ∧ C.IsWhollyOriginalDart ℓ d

private lemma cornerSub : C.corners ℓ x ⊆ C.spokes ℓ x := by
  intro d hd
  obtain ⟨_, he, ho⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_univ _, he, ho.1⟩

private lemma spokeBij (P : M.Vert → Prop) [DecidablePred P] :
    Set.BijOn (fun d : (C.tri ℓ).graph.Dart => d.snd)
      (↑((C.spokes ℓ x).filter fun d => P d.snd))
      (↑((C.layerGraph ℓ).neighborFinset x |>.filter P)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨hd, hp⟩ := mem_filter.mp hd
    obtain ⟨_, he, h⟩ := mem_filter.mp hd
    rw [he] at h
    exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr h, hp⟩
  · intro d hd e he h
    exact Dart.ext _ _ (Prod.ext (((mem_filter.mp (mem_filter.mp hd).1).2.1).trans
      (mem_filter.mp (mem_filter.mp he).1).2.1.symm) h)
  · intro y hy
    obtain ⟨hy, hp⟩ := mem_filter.mp hy
    have h := (mem_neighborFinset _ _ _).mp hy
    exact ⟨⟨(x,y), C.layer_le_tri ℓ h⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl, h⟩, hp⟩, rfl⟩

private lemma lost :
    (C.spokes ℓ x).card - (C.corners ℓ x).card = C.fLayer ℓ x := by
  classical
  have h := card_eq_of_equiv (C.spokeBij ℓ x (fun _ => True)).equiv
  simp at h
  unfold fLayer whollyOriginalFacesAt
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, h]
  simp [corners, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma prevEq (d : (C.tri ℓ).graph.Dart) :
    (C.tri ℓ).map.rot.symm d = (C.facePerm ℓ (C.facePerm ℓ d)).symm := by
  apply (C.tri ℓ).map.rot.injective
  rw [Equiv.apply_symm_apply]
  exact (C.cubeFace ℓ d).symm

private lemma prevSub :
    (C.corners ℓ x).image (C.tri ℓ).map.rot.symm ⊆ C.spokes ℓ x := by
  rintro e he
  obtain ⟨d, hd, rfl⟩ := mem_image.mp he
  obtain ⟨_, he, ho⟩ := mem_filter.mp hd
  rw [C.prevEq]
  exact mem_filter.mpr ⟨mem_univ _, (C.endFace ℓ d).trans he, ho.2.2.symm⟩

private lemma cornerLink (d : (C.tri ℓ).graph.Dart) (hd : d ∈ C.corners ℓ x) :
    (C.origLink ℓ x).Adj d.snd (C.facePerm ℓ d).snd := by
  obtain ⟨_, he, ho⟩ := mem_filter.mp hd
  refine ⟨?_, Or.inl ⟨d, he, ho, rfl, C.srcFace ℓ _⟩⟩
  rw [← C.srcFace ℓ d]
  exact (C.facePerm ℓ d).adj.ne

private lemma sideCount (d : (C.tri ℓ).graph.Dart) :
    (if d ∈ C.corners ℓ x then 1 else 0) +
    (if d ∈ (C.corners ℓ x).image (C.tri ℓ).map.rot.symm then 1 else 0) ≤
      deg (C.origLink ℓ x) d.snd := by
  classical
  let a := (C.facePerm ℓ d).snd
  let b := (C.facePerm ℓ d.symm).snd
  let N := (C.origLink ℓ x).neighborFinset d.snd
  have ha (h : d ∈ C.corners ℓ x) : a ∈ N :=
    (mem_neighborFinset _ _ _).mpr (C.cornerLink ℓ x d h)
  have hb (h : d ∈ (C.corners ℓ x).image (C.tri ℓ).map.rot.symm) : b ∈ N := by
    have he : (C.tri ℓ).map.rot d ∈ C.corners ℓ x := by
      obtain ⟨e,he,eq⟩ := mem_image.mp h
      rwa [← eq, Equiv.apply_symm_apply]
    have h' := C.cornerLink ℓ x _ he
    change (C.origLink ℓ x).Adj b (C.facePerm ℓ (C.facePerm ℓ d.symm)).snd at h'
    rw [C.endFace] at h'
    exact (mem_neighborFinset _ _ _).mpr h'.symm
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
  split_ifs with h k k
  · exact one_lt_card.mpr ⟨a, ha h, b, hb k, C.neOpp ℓ d⟩
  · exact card_pos.mpr ⟨a, ha h⟩
  · exact card_pos.mpr ⟨b, hb k⟩
  · exact Nat.zero_le _

-- Each end of an original corner contributes once. Restricting to center spokes
-- loses at most fLayer incidences of either orientation.
private lemma layerCount (S : Finset M.Vert) :
    2 * ((C.layerGraph ℓ).neighborFinset x |>.filter (· ∈ S)).card ≤
      (∑ z ∈ S, deg (C.origLink ℓ x) z) + 2 * C.fLayer ℓ x := by
  classical
  let B := (C.spokes ℓ x).filter fun d => d.snd ∈ S
  let E := ((C.layerGraph ℓ).neighborFinset x).filter (· ∈ S)
  have bij := C.spokeBij ℓ x (· ∈ S)
  have hc : B.card = E.card := card_eq_of_equiv bij.equiv
  have hs : (∑ d ∈ B, deg (C.origLink ℓ x) d.snd) ≤ ∑ z ∈ S, deg (C.origLink ℓ x) z := by
    refine le_trans (b := ∑ z ∈ E, deg (C.origLink ℓ x) z) ?_
      (sum_le_sum_of_subset (fun z hz => (mem_filter.mp hz).2))
    exact (sum_nbij _ (fun _ hd => bij.1 hd) bij.2.1 bij.2.2 (fun _ _ => rfl)).le
  have bound (A : Finset (C.tri ℓ).graph.Dart) (ha : A ⊆ C.spokes ℓ x)
      (he : A.card = (C.corners ℓ x).card) :
      B.card ≤ (∑ d ∈ B, if d ∈ A then 1 else 0) + C.fLayer ℓ x := by
    have h := card_le_card (show B.filter (fun d => d ∉ A) ⊆ C.spokes ℓ x \ A from
      fun d hd => mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩)
    rw [card_sdiff_of_subset ha, he, C.lost] at h
    rw [← card_filter]
    have := card_filter_add_card_filter_not (s := B) (· ∈ A)
    omega
  have h₁ := bound _ (C.cornerSub ℓ x) rfl
  have h₂ := bound _ (C.prevSub ℓ x) (card_image_of_injective _ (Equiv.injective _))
  have h := (sum_le_sum (s := B) (fun d _ => C.sideCount ℓ x d)).trans hs
  rw [sum_add_distrib] at h
  change 2 * E.card ≤ _
  omega

private lemma centerCount :
    2 * (M.centers.filter (M.Y.Adj x)).card ≤
      (∑ z ∈ M.centers.filter (M.Y.Adj x), C.spokeOrigFaces x z) + 2 * C.f x := by
  classical
  let S := M.centers.filter (M.Y.Adj x)
  let E := fun i => ((C.layerGraph i).neighborFinset x).filter (· ∈ S)
  have hs : S ⊆ E 0 ∪ E 1 := by
    intro z hz
    have h := (mem_filter.mp hz).2
    rw [← C.layers_sup, sup_adj] at h
    simpa [E, hz] using h
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have h (i) : 2 * (E i).card ≤
      (∑ z ∈ S, deg (C.origLink i x) z) + 2 * C.fLayer i x := C.layerCount i x S
  change 2 * S.card ≤ (∑ z ∈ S, C.spokeOrigFaces x z) + 2 * C.f x
  simp only [spokeOrigFaces, Fin.sum_univ_two, sum_add_distrib, f]
  have := h 0
  have := h 1
  omega

end TwoLayerCompletion

/-- **Lemma: Direct Coverage of Open Units
    With $\ge 4$ Centers, Closed Units With $\ge 6$ Centers, and Open Induced Low-Middle Turns.** -/
theorem open_four_and_closed_six_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) :
    (∀ x ∈ M.units, C.IsOpenUnit x → 4 ≤ (M.centers.filter (M.Y.Adj x)).card →
      6 ≤ ∑ z ∈ M.centers.filter (M.Y.Adj x), C.spokeOrigFaces x z) ∧
    (∀ x ∈ M.units, C.IsClosedUnit x → 6 ≤ (M.centers.filter (M.Y.Adj x)).card →
      12 ≤ ∑ z ∈ M.centers.filter (M.Y.Adj x), C.spokeOrigFaces x z) ∧
    (∀ x r z v : M.Vert,
      C.IsOpenUnit x → (M.centers.filter (M.Y.Adj x)) = {r, z, v} →
      ([r, z, v] : List M.Vert).Nodup → M.IsLowCenter z →
      M.Y.Adj r z → M.Y.Adj z v → ¬ M.Y.Adj r v →
      M.unitDeg z ≤ 3 ∧ 2 ≤ M.centerDeg z) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x _ ho hc
    have := C.centerCount x
    have := ho.2.1
    omega
  · intro x _ ho hc
    have := C.centerCount x
    have := ho.2.1
    omega
  · intro x r z v hx he hn hz hrz hzv hrv
    have hc (u) (hu : u ∈ ({r,z,v} : Finset M.Vert)) :=
      mem_filter.mp (he.symm ▸ hu : u ∈ M.centers.filter (M.Y.Adj x))
    obtain ⟨hr, hxr⟩ := hc r (by simp)
    obtain ⟨_, hxz⟩ := hc z (by simp)
    obtain ⟨hv, hxv⟩ := hc v (by simp)
    have non (u) (h : u ∈ M.centers) : ¬ M.IsUnitVert u := by
      have h' : 3 ≤ M.demand u := (mem_filter.mp h).2
      unfold LoadedMinFailure.IsUnitVert
      omega
    have ne : r ≠ v := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
    constructor
    · have h := (attached_leaf_zero_charge_and_low_common_pair M).2 x z r v hx.1 hz hxz
        (non _ hr) (non _ hv) ne hrv hxr hxv hrz.symm hzv
      rcases h.2 with h | h
      · let N := NFinset M.Y z ∩ M.units
        have hc := card_le_card (s := N.erase x) (t := _) (show N.erase x ⊆
            univ.filter (fun w : M.Vert => w ∉ ({r,v,x} : Finset M.Vert) ∧
              ((M.IsUnitVert w ∧ M.Y.Adj z w) ∨ (M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w))) by
          intro w hw
          obtain ⟨hne, hw⟩ := mem_erase.mp hw
          obtain ⟨ha, hu⟩ := mem_inter.mp hw
          have hw' : M.IsUnitVert w := (mem_filter.mp hu).2
          refine mem_filter.mpr ⟨mem_univ _, ?_, Or.inl ⟨hw', (mem_neighborFinset _ _ _).mp ha⟩⟩
          simp only [mem_insert, mem_singleton]
          rintro (rfl | rfl | e)
          · exact non _ hr hw'
          · exact non _ hv hw'
          · exact hne e)
        have hh := hc.trans h
        rw [card_erase_of_mem (show x ∈ N from mem_inter.mpr
          ⟨(mem_neighborFinset _ _ _).mpr hxz.symm, mem_filter.mpr ⟨mem_univ _, hx.1⟩⟩)] at hh
        change N.card ≤ 3
        omega
      · exact h.2.1.le.trans (by decide)
    · exact one_lt_card.mpr ⟨r, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hrz.symm, hr⟩,
        v, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hzv, hv⟩, ne⟩

namespace TwoLayerCompletion

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (C : TwoLayerCompletion M) {x : M.Vert}

private lemma fullOrder (hc : C.IsClosedUnit x) (ℓ : Fin 2) :
    C.corners ℓ x = C.spokes ℓ x ∧
    (C.corners ℓ x).image (C.tri ℓ).map.rot.symm = C.spokes ℓ x := by
  have h := hc.2.1
  unfold f at h
  have h0 : C.fLayer ℓ x = 0 := by fin_cases ℓ <;> simp <;> omega
  have le := Nat.sub_eq_zero_iff_le.mp ((C.lost ℓ x).trans h0)
  refine ⟨eq_of_subset_of_card_le (C.cornerSub ℓ x) le,
    eq_of_subset_of_card_le (C.prevSub ℓ x) ?_⟩
  rwa [card_image_of_injective _ (Equiv.injective _)]

-- The rotation visits every spoke. A zero-load neighbor forces the next one
-- to have zero load by the lower-neighbor separation property.
private lemma zeroOrder (hx : M.IsIsolatedUnit x) (hc : C.IsClosedUnit x)
    (ℓ : Fin 2) {y : M.Vert} (hy : (C.layerGraph ℓ).Adj x y) (hl : M.load y < M.load x) :
    ∀ w, (C.layerGraph ℓ).Adj x w → M.load w = 0 := by
  let T := C.tri ℓ
  let d : T.graph.Dart := ⟨(x,y), C.layer_le_tri ℓ hy⟩
  have walk (n : ℕ) : (T.map.rot ^ n) d ∈ C.spokes ℓ x ∧
      M.load ((T.map.rot ^ n) d).snd = 0 := by
    induction n with
    | zero =>
      exact ⟨mem_filter.mpr ⟨mem_univ _, rfl, hy⟩,
        (lower_neighbor_release M x y hx (C.subY ℓ hy) hl).2.1⟩
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      let e := (T.map.rot ^ n) d
      have he : e ∈ C.spokes ℓ x := ih.1
      have hn : T.map.rot e ∈ C.corners ℓ x := by
        rw [← (C.fullOrder hc ℓ).2] at he
        obtain ⟨a, ha, he⟩ := mem_image.mp he
        rw [← he]
        exact (T.map.rot.apply_symm_apply a).symm ▸ ha
      refine ⟨C.cornerSub ℓ x hn, ?_⟩
      have hk := C.cornerLink ℓ x _ hn
      change (C.origLink ℓ x).Adj (T.map.rot e).snd (C.facePerm ℓ (C.facePerm ℓ e.symm)).snd at hk
      rw [C.endFace] at hk
      obtain ⟨ha, hb, hab⟩ := C.linkEdges hk.symm
      have hlt : M.load e.snd < M.load x := ih.2 ▸ (by omega : 0 < M.load x)
      exact Nat.eq_zero_of_not_pos (fun h =>
        (lower_neighbor_release M x e.snd hx ha hlt).2.2.1 _ hb h hab)
  intro w hw
  let e : T.graph.Dart := ⟨(x,w), C.layer_le_tri ℓ hw⟩
  obtain ⟨n, hn⟩ := (T.map.rot_single_cycle d e rfl).exists_nat_pow_eq
  have h := (walk n).2
  rw [hn] at h
  exact h

-- For a loaded center use the unloaded center as a mark. For an unloaded
-- center use the other flank, keeping the given double in the count.
private lemma flankBound (hx : M.IsIsolatedUnit x) (hc : C.IsClosedUnit x)
    (hp : 0 < M.load x) {u : M.Vert} (hu : M.IsCenterVert u) (hxu : M.Y.Adj x u)
    (h0 : M.load u = 0) {z w : M.Vert} (hz : M.IsLowCenter z)
    (hw : M.IsDoubleVert w) (hxz : M.Y.Adj x z) (hxw : M.Y.Adj x w)
    (ℓ : Fin 2) (hl : (C.origLink ℓ x).Adj z w) : M.unitDeg z ≤ 3 := by
  classical
  have hzw := (C.linkEdges hl).2.2
  suffices ∃ i, M.Y.Adj x i ∧ M.load i < M.load x ∧ z ≠ i ∧ w ≠ i ∧
      (0 < M.load z ∨ M.Y.Adj z i) by
    obtain ⟨i, hi, hli, hzi, hwi, h⟩ := this
    have hb := (charged_residual_double_at_most_three_units M).2 x i z hx hi hli hz hzi hxz h
    have hn := card_pos.mpr (show (univ.filter fun a : M.Vert =>
        a ≠ i ∧ M.IsDoubleVert a ∧ M.Y.Adj z a ∧ M.Y.Adj x a).Nonempty from
      ⟨w, mem_filter.mpr ⟨mem_univ _, hwi, hw, hzw, hxw⟩⟩)
    omega
  by_cases he : 0 < M.load z
  · refine ⟨u, hxu, by omega, fun e => ?_, fun e => ?_, Or.inl he⟩
    · subst z; omega
    · subst w
      unfold LoadedMinFailure.IsDoubleVert at hw
      unfold LoadedMinFailure.IsCenterVert at hu
      omega
  have hzℓ : (C.layerGraph ℓ).Adj x z := by
    rcases hl.2 with ⟨d, rfl, hd, rfl, _⟩ | ⟨d, rfl, hd, _, rfl⟩
    · exact hd.1
    · have h := hd.2.2.symm
      rwa [C.endFace] at h
  let d : (C.tri ℓ).graph.Dart := ⟨(x,z), C.layer_le_tri ℓ hzℓ⟩
  have hd : d ∈ C.spokes ℓ x := mem_filter.mpr ⟨mem_univ _, rfl, hzℓ⟩
  have hg := C.sideCount ℓ x d
  rw [(C.fullOrder hc ℓ).2, (C.fullOrder hc ℓ).1, ite_eq_left hd, deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at hg
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 <
    ((C.origLink ℓ x).neighborFinset z).card from hg)
  obtain ⟨i, hi, hwi⟩ : ∃ i, (C.origLink ℓ x).Adj z i ∧ w ≠ i := by
    by_cases h : w = a
    · exact ⟨b, (mem_neighborFinset _ _ _).mp hb, h ▸ hab⟩
    · exact ⟨a, (mem_neighborFinset _ _ _).mp ha, h⟩
  obtain ⟨_, hxi, hzi⟩ := C.linkEdges hi
  have hn := (lower_neighbor_release M x z hx hxz (by omega)).2.2.1 i hxi
  exact ⟨i, hxi, by by_contra! h; exact hn (by omega) hzi, hzi.ne, hwi, Or.inr hzi⟩

end TwoLayerCompletion

namespace Reservation

-- Adapt the private transport and charged-deletion lemmas in Local.LowerNeighbor.
-- All sets and charge functions here use the original vertex type, even after
-- two deletions, so that we can compare the two owners' demands directly.
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma loadBound (v : M.Vert) : M.load v ≤ 5 :=
  (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).2.2

private lemma sizeUniv : (univ : Finset M.Vert).card = M.verts.card := by
  rw [card_univ, Fintype.card_coe]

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

end

/-! ### Transport between induced graphs

All deletion sets below use vertices of the original loaded graph. The isomorphisms
identify an iterated induced graph with the graph on its surviving vertices. -/

open MvPolynomial

private noncomputable def anyOrient {V : Type*} (G : SimpleGraph V) : EdgeOrientation G := by
  have h (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y),he⟩,rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

section
variable {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph A} {J : SimpleGraph B}

private lemma polyIso (f : G ≃g J) (ω : EdgeOrientation G) :
    ∃ ω' : EdgeOrientation J, graphPolynomial J ω' = rename f (graphPolynomial G ω) := by
  let o : EdgeOrientation J := {
    chooseDart := fun e => SimpleGraph.Hom.mapDart f (ω.chooseDart (f.mapEdgeSet.symm e))
    edge_eq := by
      intro e
      change Sym2.map f (ω.chooseDart (f.mapEdgeSet.symm e)).edge = _
      rw [ω.edge_eq]
      exact congrArg Subtype.val (f.mapEdgeSet.apply_symm_apply e) }
  refine ⟨o, ?_⟩
  unfold graphPolynomial
  rw [map_prod, ← Equiv.prod_comp f.mapEdgeSet]
  refine prod_congr rfl fun e _ => ?_
  simp only [o, Equiv.symm_apply_apply, map_sub,rename_X]
  rfl

private lemma failIso (f : G ≃g J) (a : A → ℕ) (b : B → ℕ)
    (he : ∀ u, a u = b (f u)) (hf : GraphCapFails G a) : GraphCapFails J b := by
  intro ω t ht
  obtain ⟨o,ho⟩ := polyIso f.symm ω
  have h := hf o (t.mapDomain f.symm) (by
    intro u
    obtain ⟨v,rfl⟩ := f.symm.surjective u
    rw [Finsupp.mapDomain_apply_of_injective f.symm.injective, he, f.apply_symm_apply]
    exact ht _)
  rwa [ho,coeff_rename_mapDomain f.symm f.symm.injective] at h

private lemma fail_of_int (a : A → ℤ) (b : A → ℕ)
    (he : ∀ u, a u = (b u : ℤ)) (hf : GraphCapFailsInt G a) : GraphCapFails G b := by
  intro ω t ht
  rcases hf ω with ⟨u,hu⟩|h
  · rw [he] at hu
    omega
  · exact h t fun u => by rw [he]; exact_mod_cast ht u

private lemma survives_of_not_fail (a : A → ℕ) (hf : ¬ GraphCapFails G a) :
    GraphCapSurvivesInt G (fun u => a u) := by
  unfold GraphCapFails CapFails at hf
  push Not at hf
  obtain ⟨o,t,ht,h⟩ := hf
  refine ⟨fun _ => by simp, fun ω => ⟨t, fun u => Int.ofNat_le.mpr (ht u), ?_⟩⟩
  obtain ⟨ε,he,hw⟩ := capFails_iff_coeff_zero.1 G o ω
  rw [hw]
  rcases he with rfl|rfl <;> simp [h]
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private abbrev subG (S : Finset M.Vert) := M.Y.induce (S : Set M.Vert)

private def failsOn (S : Finset M.Vert) (q : M.Vert → ℕ) :=
  GraphCapFails (subG M S) (fun v => 10 - q v.1)

private noncomputable def over (q : M.Vert → ℕ) (S : Finset M.Vert) : ℤ :=
  (inducedEdges M.Y S : ℤ) + (∑ v ∈ S, (q v : ℤ)) - 6 * (S.card : ℤ)

private noncomputable def dem (S : Finset M.Vert) (q : M.Vert → ℕ) (v : M.Vert) : ℤ :=
  ((neigh M S v).card : ℤ) + q v - 10

private noncomputable def boost (q : M.Vert → ℕ) (r : M.Vert) (v : M.Vert) : ℕ :=
  q v + (if M.Y.Adj r v then 1 else 0)

private noncomputable def flatIso {A : Type*} (G : SimpleGraph A) (S : Finset M.Vert)
    (f : A → M.Vert) (hi : Function.Injective f)
    (ha : ∀ u v, G.Adj u v ↔ M.Y.Adj (f u) (f v))
    (hh : ∀ v, v ∈ S ↔ ∃ a, f a = v) : G ≃g subG M S :=
  { Equiv.ofBijective (fun a => (⟨f a,(hh _).mpr ⟨a,rfl⟩⟩ : (S : Set M.Vert)))
      ⟨fun _ _ h => hi (congrArg Subtype.val h), fun v => by
        obtain ⟨a,ha⟩ := (hh v.val).mp v.property
        exact ⟨a, Subtype.ext ha⟩⟩ with
    map_rel_iff' := (ha _ _).symm }

private noncomputable def flatSub (S : Finset M.Vert) (W : Set (S : Set M.Vert))
    (T : Finset M.Vert)
    (h : ∀ v, v ∈ T ↔ ∃ a : (S : Set M.Vert), a ∈ W ∧ a.val = v) :
    (subG M S).induce W ≃g subG M T :=
  flatIso M _ T (fun a => a.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    (fun _ _ => Iff.rfl) (fun v => (h v).trans (by simp))

private lemma edgeInsert (S : Finset M.Vert) (r : M.Vert) (hr : r ∉ S) :
    inducedEdges M.Y (insert r S) = inducedEdges M.Y S + (neigh M S r).card := by
  classical
  let T := insert r S
  let a : (T : Set M.Vert) := ⟨r,mem_insert_self _ _⟩
  let e := flatSub M T {a}ᶜ S (by
    intro v
    constructor
    · exact fun hv => ⟨⟨v,mem_insert_of_mem hv⟩,fun h => hr ((show v = r from congrArg Subtype.val
        (show (⟨v,_⟩ : (T : Set M.Vert)) = a from h)) ▸ hv),rfl⟩
    · rintro ⟨⟨w,hw⟩,hne,rfl⟩
      exact (mem_insert.mp hw).resolve_left fun h => hne (Subtype.ext h))
  have h := e.card_edgeFinset_eq
  rw [card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet] at h
  have he : (subG M T).degree a = (neigh M S r).card := by
    have hd := degSub M T a
    rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hd
    rw [hd]
    change (neigh M (insert r S) r).card = _
    rw [neighInsert _ _ _ _ hr]
    simp
  have hl := (subG M T).degree_le_card_edgeFinset a
  rw [he] at hl h
  have eq (X : Finset M.Vert) : inducedEdges M.Y X = (subG M X).edgeFinset.card := by
    rw [inducedEdges, Nat.card_eq_fintype_card,edgeFinset_card]
  rw [eq,eq]
  change (subG M T).edgeFinset.card = _
  omega

private lemma overInsert (q : M.Vert → ℕ) (S : Finset M.Vert) (r : M.Vert) (hr : r ∉ S) :
    over M q (insert r S) = over M (boost M q r) S + q r - 6 := by
  classical
  unfold over boost
  rw [edgeInsert _ _ _ hr, sum_insert hr, card_insert_of_notMem hr, neigh, card_filter]
  simp only [Nat.cast_add, Nat.cast_sum, sum_add_distrib, Nat.cast_one]
  omega

private lemma emptyEdges : inducedEdges M.Y ∅ = 0 := by
  classical
  rw [inducedEdges,Nat.card_eq_fintype_card,← edgeFinset_card]
  have := (subG M ∅).card_edgeFinset_le_card_choose_two
  simpa using this

private lemma demDegree (q : M.Vert → ℕ) (S : Finset M.Vert) (v : (S : Set M.Vert)) :
    (deg (subG M S) v : ℤ) + q v.val - 10 = dem M S q v.val := by
  rw [subG,degSub]; rfl

private lemma demMono (q : M.Vert → ℕ) {S T : Finset M.Vert} (h : S ⊆ T) (v : M.Vert) :
    dem M S q v ≤ dem M T q v := by
  have hc : (neigh M S v).card ≤ (neigh M T v).card := card_le_card (filter_subset_filter _ h)
  unfold dem
  omega

private lemma degLoss (q : M.Vert → ℕ) (S : Finset M.Vert)
    (hd : ∀ v ∈ S, dem M S q v ≤ M.demand v) (v : (S : Set M.Vert)) :
    q v.val + deg (subG M S) v ≤ deg D v.val.val := by
  have hh := hd v.val v.property
  rw [← demDegree M q S v, LoadedMinFailure.demand] at hh
  have h : M.load v.val + deg M.Y v.val ≤ deg D v.val.val := M.load_le_deg_loss _
  omega

private lemma totalPot (R : ProperChargedRestriction M) : R.piPot univ = R.H := by
  classical
  let e : R.F.induce (↑(univ : Finset R.FVert) : Set R.FVert) ≃g R.F :=
    { Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun v => ⟨⟨v,mem_univ _⟩,rfl⟩⟩ with
      map_rel_iff' := Iff.rfl }
  have h : inducedEdges R.F univ = numEdges R.F := Nat.card_congr e.mapEdgeSet
  have hd : ∑ i, deg R.F i = 2 * numEdges R.F := by
    simpa only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
      card_edgeSet] using R.F.sum_degrees_eq_twice_card_edges
  have hc : Fintype.card R.FVert = R.fVerts.card := Fintype.card_coe _
  simp only [ProperChargedRestriction.piPot, ProperChargedRestriction.H,
    ProperChargedRestriction.cDemand, sum_sub_distrib, sum_add_distrib, sum_const,
    nsmul_eq_mul, card_univ, h, ← Nat.cast_sum, hd, hc]
  omega

-- A minimal failing subset is nonpaying. Its positive demands and charge ceiling
-- give at least three vertices, so the potential floor applies to the whole subset.
private lemma witness (S : Finset M.Vert) (q : M.Vert → ℕ)
    (hs : S.card < M.verts.card) (hq : ∀ v ∈ S, q v ≤ 9)
    (hd : ∀ v ∈ S, dem M S q v ≤ M.demand v) (hf : failsOn M S q) :
    ∃ R : ProperChargedRestriction M, R.fVerts ⊆ S ∧ 3 ≤ R.fVerts.card ∧
      12 ≤ R.H ∧ R.H = over M q R.fVerts ∧
      ∀ v : R.FVert, R.cDemand v = dem M R.fVerts q v.val := by
  classical
  let L := S.powerset.filter (fun Z => failsOn M Z q)
  obtain ⟨Z,hZ,hmin⟩ := exists_min_image L Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hf⟩⟩
  obtain ⟨hz,hf'⟩ := mem_filter.mp hZ
  have hz' := mem_powerset.mp hz
  let a : ↥Z → ℕ := fun u => 10 - q u.1
  have hsub (U : Finset (Z : Set M.Vert)) (hu : U.card < Fintype.card (Z : Set M.Vert)) :
      GraphCapSurvivesInt ((subG M Z).induce (U : Set _)) (fun u => (a u.1 : ℤ)) := by
    apply survives_of_not_fail
    intro h
    let W := U.map ⟨Subtype.val,Subtype.val_injective⟩
    have hw : W ⊆ S := by
      intro v hv
      obtain ⟨w,_,rfl⟩ := mem_map.mp hv
      exact hz' w.property
    let e := flatSub M Z U W (fun _ => mem_map)
    have hfw : failsOn M W q := failIso e _ _ (fun _ => rfl) h
    have hle := hmin W (mem_filter.mpr ⟨mem_powerset.mpr hw,hfw⟩)
    change U.card < Fintype.card ↥Z at hu
    rw [Fintype.card_coe] at hu
    rw [show W.card = U.card from card_map _] at hle
    omega
  have ht := (reciprocal_reversal_and_cut_gluing (subG M Z)).2.2.1 a ⟨hf',hsub⟩
  have he : (fun v => (deg (subG M Z) v : ℤ) - a v) =
      (fun v => (deg (subG M Z) v : ℤ) + q v.val - 10) := by
    funext v
    have := hq v.val (hz' v.property)
    unfold a
    omega
  rw [he] at ht
  let R : ProperChargedRestriction M := {
    fVerts := Z
    proper := lt_of_le_of_lt (card_le_card hz') hs
    charge := fun v => q v.val
    charge_le_ten := fun v => le_trans (hq v.val (hz' v.property)) (by decide)
    charge_le_deg_loss := degLoss M q Z (fun v hv =>
      le_trans (demMono M q hz' v) (hd v (hz' hv)))
    pos_demands := fun v => (congrFun he v) ▸ ht.1 v
    nonpaying := ht.2 }
  have hn : Z.Nonempty := by
    by_contra h
    have hz0 := not_nonempty_iff_eq_empty.mp h
    subst Z
    have hE : IsEmpty (subG M ∅).edgeSet := by
      constructor
      intro e
      exact notMem_empty _ ((anyOrient _).chooseDart e).fst.property
    have hh := hf' (anyOrient _) 0 (by simp)
    simp [graphPolynomial] at hh
  obtain ⟨u,hu⟩ := hn
  have hc : 3 ≤ Z.card := by
    have hp := ht.1 ⟨u,hu⟩
    have hh' : (deg (subG M Z) ⟨u,hu⟩ : ℤ) - a ⟨u,hu⟩ = dem M Z q u :=
      (congrFun he _).trans (demDegree M q Z ⟨u,hu⟩)
    rw [hh'] at hp
    have he : neigh M Z u ⊆ Z.erase u := by
      intro v hv
      exact mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
    have hh := card_le_card he
    rw [card_erase_of_mem hu] at hh
    have := hq u (hz' hu)
    change 1 ≤ dem M Z q u at hp
    unfold dem at hp
    omega
  refine ⟨R,hz',hc,?_,?_,fun v => demDegree M q Z v⟩
  · rw [← totalPot]
    apply (((master_charged_restriction_floor M).2 R).2.1 univ).2.2.1
    rw [card_univ, Fintype.card_coe]
    exact hc
  · change numEdges R.F + (∑ v : R.FVert, (q v.val : ℤ)) - 6 * (Z.card : ℤ) = over M q Z
    unfold over
    rw [← sum_attach Z (fun v => (q v : ℤ))]
    rfl

variable {M} {S : Finset M.Vert} {q : M.Vert → ℕ}

private lemma deleteOne (hf : failsOn M S q) (hc : ∀ v ∈ S, q v ≤ 9)
    (r : M.Vert) (hr : r ∈ S) (K : Finset M.Vert) (_hk : K ⊆ S)
    (ht : M.Y.IsClique (K : Set M.Vert))
    (he : ∀ v ∈ K, M.Y.Adj r v ∧ q r < q v) :
    failsOn M (S.erase r) (fun v => boost M q r v - if v ∈ K then 1 else 0) := by
  classical
  let a : ↥S := ⟨r,hr⟩
  let W := univ.filter (fun u : ↥S => u.val ∈ K)
  have hw (u : ↥S) : u ∈ W ↔ u.val ∈ K := by simp [W]
  have hg := (master_short_token_and_clique_release M).1 S (fun v => 10 - q v.1) a W hf
    (fun h => (he _ ((hw _).mp h)).1.ne rfl)
    (fun u hu v hv hne => ht ((hw u).mp hu) ((hw v).mp hv) (fun h => hne (Subtype.ext h)))
    (fun u hu => by
      obtain ⟨h1,h2⟩ := he _ ((hw u).mp hu)
      have h3 := hc _ u.property
      exact ⟨h1,show 10 - q u.val < 10 - q r by omega⟩)
  let e := flatSub M S {w | w ≠ a} (S.erase r) (by
    intro v
    constructor
    · intro h
      obtain ⟨hne,hm⟩ := mem_erase.mp h
      exact ⟨⟨v,hm⟩,fun e => hne (congrArg Subtype.val e),rfl⟩
    · rintro ⟨v,hn,rfl⟩
      exact mem_erase.mpr ⟨fun h => hn (Subtype.ext h),v.property⟩)
  refine failIso e (fun w => 10 - (boost M q r w.val.val -
    if w.val.val ∈ K then 1 else 0)) _ (fun _ => rfl) (fail_of_int _ _ ?_ hg)
  intro w
  have h := hc w.val.val w.val.property
  have ha : (subG M S).Adj a w.val ↔ M.Y.Adj r w.val.val := Iff.rfl
  simp only [hw,ha,boost]
  by_cases hk' : w.val.val ∈ K
  · simp [hk',(he _ hk').1]
  · simp only [hk',not_false_eq_true,and_true,↓reduceIte]
    split_ifs <;> omega

private lemma cascade (hf : failsOn M S q) (hc : ∀ v ∈ S, q v ≤ 10)
    (U : Finset M.Vert) (hu : U ⊆ S) (ht : M.Y.IsClique (U : Set M.Vert))
    (hd : ∀ u ∈ U, dem M S q u ≤ 1)
    (hr : ∃ u ∈ U, dem M S q u ≤ 0) :
    failsOn M (S \ U) q := by
  classical
  let W := univ.filter fun u : ↥S => u.val ∈ U
  have hw (u : ↥S) : u ∈ W ↔ u.val ∈ U := by simp [W]
  obtain ⟨r,hr,er⟩ := hr
  let a : ↥S := ⟨r,hu hr⟩
  have ha : a ∈ W := (hw a).mpr hr
  have conn : ((subG M S).induce (W : Set ↥S)).Connected := by
    rw [connected_iff]
    refine ⟨fun u v => ?_,⟨⟨a,ha⟩⟩⟩
    by_cases h : u = v
    · exact h ▸ Reachable.rfl
    · apply Adj.reachable
      exact ht ((hw _).mp u.property) ((hw _).mp v.property)
        (fun e => h (Subtype.ext (Subtype.ext e)))
  have he (v : ↥S) : (deg (subG M S) v : ℤ) - ((10 - q v.val : ℕ) : ℤ) =
      dem M S q v.val := by
    have := hc _ v.property
    rw [← demDegree M q S v]
    omega
  have hg := (master_charged_restriction_floor M).1 S (fun v => 10 - q v.1) W hf
    ⟨a,ha⟩ conn (fun v hv => (he v).le.trans (hd _ ((hw v).mp hv)))
    ⟨a,ha,(he a).le.trans er⟩
  let e := flatSub M S (W : Set ↥S)ᶜ (S \ U) (by
    intro v
    constructor
    · intro h
      obtain ⟨hm,hn⟩ := mem_sdiff.mp h
      exact ⟨⟨v,hm⟩,fun h => hn ((hw _).mp h),rfl⟩
    · rintro ⟨v,hn,rfl⟩
      exact mem_sdiff.mpr ⟨v.property, fun h => hn ((hw _).mpr h)⟩)
  exact failIso e _ _ (fun _ => rfl) hg

private lemma demErase {r : M.Vert} (hr : r ∈ S) (v : M.Vert) :
    dem M (S.erase r) (boost M q r) v = dem M S q v := by
  classical
  have h := neighInsert M (S.erase r) v r (notMem_erase _ _)
  rw [insert_erase hr] at h
  unfold dem boost
  rw [h]
  split_ifs <;> omega

private lemma failAll (M : LoadedMinFailure D) : failsOn M univ M.load := by
  let e := flatIso M M.Y univ id Function.injective_id (fun _ _ => Iff.rfl) (by simp)
  exact failIso e _ _ (fun _ => rfl) M.fails_loaded_caps

-- A marked neighbor is charged to all surviving neighbors. Its owner
-- is exempt, so the owner's demand drops to zero and it can be released.
private lemma release {x i : M.Vert} (hf : failsOn M S q)
    (hq : ∀ v ∈ S, q v ≤ 9) (hx : x ∈ S) (hi : i ∈ S)
    (hxi : M.Y.Adj x i) (hpos : q i < q x) (hd : dem M S q x = 1) :
    failsOn M ((S.erase i).erase x) (boost M q i) := by
  classical
  let q' := fun v => boost M q i v - if v ∈ ({x} : Finset M.Vert) then 1 else 0
  have h : failsOn M (S.erase i) q' :=
    deleteOne hf hq i hi {x} (singleton_subset_iff.mpr hx) (by simp)
      (by simpa using And.intro hxi.symm hpos)
  have hm : x ∈ S.erase i := mem_erase.mpr ⟨hxi.ne, hx⟩
  have he : dem M (S.erase i) q' x ≤ 0 := by
    have h1 := demErase (q := q) hi x
    rw [hd] at h1
    simp only [dem, q', boost, mem_singleton, hxi.symm, ↓reduceIte] at h1 ⊢
    omega
  have hq' (v) (hv : v ∈ S.erase i) : q' v ≤ 10 := by
    have := hq v (mem_erase.mp hv).2
    unfold q' boost
    split_ifs <;> omega
  have hf' := cascade h hq' {x} (singleton_subset_iff.mpr hm) (by simp)
    (by simp only [mem_singleton, forall_eq]; omega) ⟨x,mem_singleton_self _,he⟩
  rw [sdiff_singleton_eq_erase] at hf'
  unfold failsOn at hf' ⊢
  convert hf' using 1
  funext v
  have hne := (mem_erase.mp v.property).1
  simp [q', hne]

private lemma dropUnit {x : M.Vert} (hx : x ∈ S) (v : M.Vert) :
    dem M (S.erase x) q v = dem M S q v - if M.Y.Adj x v then 1 else 0 := by
  have h := demErase (q := q) hx v
  unfold dem boost at *
  split_ifs at * <;> omega

-- On deleting both marks and releasing both owners, any minimal failure
-- must contain every remaining vertex. Otherwise the omitted vertices
-- together with the owners have potential at least twelve.
private lemma twoOwners {x y i j : M.Vert} (hx : M.IsIsolatedUnit x)
    (hy : M.IsIsolatedUnit y) (hne : x ≠ y) (px : 2 ≤ M.load x) (py : 2 ≤ M.load y)
    (hxi : M.Y.Adj x i) (hyj : M.Y.Adj y j) (pi : M.load i = 0)
    (pj : M.load j = 0) (hij : i ≠ j) :
    ∃ R : ProperChargedRestriction M, R.H ≤ 13 ∧ M.verts.card = R.fVerts.card + 4 ∧
      (∀ v, v ∈ R.fVerts ↔ v ≠ x ∧ v ≠ y ∧ v ≠ i ∧ v ≠ j) ∧
      ∀ v : R.FVert, R.cDemand v = M.demand v.val -
        (if M.Y.Adj x v.val then 1 else 0) - (if M.Y.Adj y v.val then 1 else 0) := by
  classical
  have hxy := hx.2 y hy.1
  have hxi' := hxi.ne
  have hyj' := hyj.ne
  have hyi : y ≠ i := by rintro rfl; omega
  have hxj : x ≠ j := by rintro rfl; omega
  let T := ((univ : Finset M.Vert).erase i).erase x
  let S := (T.erase j).erase y
  let Q := boost M M.load i
  let P := boost M Q j
  have ht : y ∈ T := by simp [T, hne.symm, hyi]
  have hj : j ∈ T := by simp [T, hxj.symm, hij.symm]
  have hs : y ∈ T.erase j := mem_erase.mpr ⟨hyj', ht⟩
  have hT (v) : dem M T Q v = M.demand v - (if M.Y.Adj x v then 1 else 0) := by
    unfold T Q
    rw [dropUnit (mem_erase.mpr ⟨hxi', mem_univ _⟩), demErase (mem_univ _),
      LoadedMinFailure.demand, degAll]
    rfl
  have hS (v) : dem M S P v = M.demand v - (if M.Y.Adj x v then 1 else 0) -
      (if M.Y.Adj y v then 1 else 0) := by
    unfold S P
    rw [dropUnit hs, demErase hj, hT]
  have hq (v) : Q v ≤ 6 := by
    have := loadBound M v
    unfold Q boost
    split <;> omega
  have hf : failsOn M T Q := by
    apply release (failAll M) (fun v _ => (loadBound M v).trans (by decide))
      (mem_univ x) (mem_univ i) hxi (by omega)
    have h := hx.1
    rw [LoadedMinFailure.IsUnitVert, LoadedMinFailure.demand, degAll] at h
    exact h
  have hf' : failsOn M S P := by
    apply release hf (fun v _ => (hq v).trans (by decide)) ht hj hyj
    · unfold Q boost
      split_ifs <;> omega
    · simp [hT, hxy, show M.demand y = 1 from hy.1]
  have hcard : M.verts.card = S.card + 4 := by
    have h₁ := card_erase_add_one (mem_univ i)
    have h₂ := card_erase_add_one (mem_erase.mpr ⟨hxi',mem_univ _⟩)
    have h₃ := card_erase_add_one hj
    have h₄ := card_erase_add_one hs
    rw [sizeUniv] at h₁
    unfold S T at *
    omega
  obtain ⟨R, hsub, hr, hlo, he, hd⟩ := witness M S P (by omega)
    (fun v _ => by have := hq v; unfold P boost; split <;> omega)
    (fun v _ => by rw [hS]; split_ifs <;> omega) hf'
  have hm (v) : v ∈ S ↔ v ≠ x ∧ v ≠ y ∧ v ≠ i ∧ v ≠ j := by
    simp only [S,T,mem_erase,mem_univ]; tauto
  have hi : i ∉ insert j R.fVerts := by
    intro h
    exact ((hm i).mp (hsub ((mem_insert.mp h).resolve_left hij))).2.2.1 rfl
  have hj' : j ∉ R.fVerts := fun h => ((hm j).mp (hsub h)).2.2.2 rfl
  let B := insert i (insert j R.fVerts)
  let A := univ \ B
  have hA : ({x,y} : Finset M.Vert) ⊆ A := by
    have h₁ : x ∉ R.fVerts := fun h => ((hm x).mp (hsub h)).1 rfl
    have h₂ : y ∉ R.fVerts := fun h => ((hm y).mp (hsub h)).2.1 rfl
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp only [A, B, mem_sdiff, mem_univ, mem_insert] <;> tauto
  have hc : A.card + (R.fVerts.card + 2) = M.verts.card := by
    rw [← sizeUniv M, show R.fVerts.card + 2 = B.card by
      rw [show B = insert i (insert j R.fVerts) from rfl, card_insert_of_notMem hi,
        card_insert_of_notMem hj']]
    exact card_sdiff_add_card_eq_card (subset_univ B)
  have prop := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have ho : over M M.load B = M.excess - M.potential A := prop.2.2.2.2.2.2.2 B
  have hb : R.H + M.potential A ≤ 23 := by
    have hu := prop.2.2.1
    unfold B at ho
    rw [overInsert _ _ _ _ hi, overInsert _ _ _ _ hj'] at ho
    change over M P R.fVerts + Q j - 6 + M.load i - 6 = _ at ho
    omega
  have ha : A = {x,y} := by
    symm
    apply eq_of_subset_of_card_le hA
    rw [card_pair hne]
    by_contra! h
    have hp := prop.2.2.2.2.2.2.1 A (card_pos.mp (by omega)) (by omega)
    rw [excessCapK, min_eq_right (by omega)] at hp
    omega
  have hp : M.potential A = 10 := by
    rw [ha, LoadedMinFailure.potential, card_pair hne, sum_pair hne,
      show M.demand x = 1 from hx.1, show M.demand y = 1 from hy.1,
      edgeInsert M {y} x (by simp [hne]), show inducedEdges M.Y {y} = 0 by
        have hh := edgeInsert M ∅ y (by simp)
        simpa [emptyEdges, neigh] using hh]
    simp [neigh,hxy]
  rw [ha, card_pair hne] at hc
  have heq := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨R, by omega, by omega, fun v => by rw [heq, hm], fun v => ?_⟩
  exact (hd v).trans ((congrArg (fun U => dem M U P v.val) heq).trans (hS v.val))

-- At excess at most thirteen a residual double cannot meet two disjoint
-- residual unit edges, even without an initial anticompleteness hypothesis.
private lemma noPair (R : ProperChargedRestriction M) (hc : 9 ≤ R.fVerts.card)
    (hh : R.H ≤ 13) {z a b c d : R.FVert} (hz : R.IsCDouble z)
    (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hc' : R.IsCUnit c) (hd : R.IsCUnit d)
    (ab : R.F.Adj a b) (cd : R.F.Adj c d)
    (za : R.F.Adj z a) (zb : R.F.Adj z b) (zc : R.F.Adj z c) (zd : R.F.Adj z d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) : False := by
  classical
  -- A cross edge would place four distinct units in a single component.
  let G := R.F.induce (R.cUnits : Set R.FVert)
  let lift (v : R.FVert) (h : R.IsCUnit v) : ↥R.cUnits :=
    ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  let A := lift a ha
  let B := lift b hb
  let C := lift c hc'
  let D' := lift d hd
  let f := G.connectedComponentMk
  have eq₁ : f A = f B := ConnectedComponent.sound (Adj.reachable (show G.Adj A B from ab))
  have eq₂ : f C = f D' := ConnectedComponent.sound (Adj.reachable (show G.Adj C D' from cd))
  have ne : f A ≠ f C := by
    intro eq
    have h := (excess_thirteen_unit_component_le_three M R hc hh).1 (f A)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    let K := univ.filter fun v : ↥R.cUnits => f v = f A
    have sub : ({A,B,C,D'} : Finset ↥R.cUnits) ⊆ K := by
      intro v hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · rfl
      · exact eq₁.symm
      · exact eq.symm
      · exact eq₂.symm.trans eq.symm
    have he := (card_le_card sub).trans h
    have h₁ : A ∉ ({B,C,D'} : Finset ↥R.cUnits) := by
      simp only [mem_insert, mem_singleton]
      rintro (e|e|e)
      · exact ab.ne (congrArg Subtype.val e)
      · exact ac (congrArg Subtype.val e)
      · exact ad (congrArg Subtype.val e)
    have h₂ : B ∉ ({C,D'} : Finset ↥R.cUnits) := by
      simp only [mem_insert, mem_singleton]
      rintro (e|e)
      · exact bc (congrArg Subtype.val e)
      · exact bd (congrArg Subtype.val e)
    rw [card_insert_of_notMem h₁, card_insert_of_notMem h₂,
      card_pair (show C ≠ D' from fun e => cd.ne (congrArg Subtype.val e))] at he
    omega
  have anti : IsAnticomplete R.F ({a,b} : Set R.FVert) ({c,d} : Set R.FVert) := by
    intro u hu v hv h
    apply ne
    rcases hu with rfl | (rfl : u = b) <;> rcases hv with rfl | (rfl : v = d)
    · exact ConnectedComponent.sound (Adj.reachable (show G.Adj A C from h))
    · exact (ConnectedComponent.sound (Adj.reachable (show G.Adj A D' from h))).trans eq₂.symm
    · exact eq₁.trans (ConnectedComponent.sound (Adj.reachable (show G.Adj B C from h)))
    · exact eq₁.trans ((ConnectedComponent.sound (Adj.reachable
        (show G.Adj B D' from h))).trans eq₂.symm)
  apply (no_two_anticomplete_unit_edges_at_double M).1 R 2 z ![a,c] ![b,d]
    (Or.inl rfl) (by norm_num; exact hh) hz
  · intro i
    fin_cases i
    · exact ⟨ha,hb,ab,za,zb⟩
    · exact ⟨hc',hd,cd,zc,zd⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact anti
    · exact fun _ hu _ hv h => anti hv hu h.symm
    · exact (hij rfl).elim

end
end Reservation

/-- At a demand-four center the uniqueness argument only uses adjacency
    of the two private doubles and two marks outside each reserved triple. -/
theorem private_reservation_unique {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} {x y z : M.Vert} (dz : M.demand z = 4)
    (h : TwoLayerCompletion.PrivateReservation M x z)
    (g : TwoLayerCompletion.PrivateReservation M y z) : x = y := by
  classical
  obtain ⟨hx,px,_,zx₀,xz,a,b,ha,hb,ab,pa,pb,za,zb⟩ := h
  obtain ⟨hy,py,_,zy₀,yz,c,d,hc,hd,cd,pc,pd,zc,zd⟩ := g
  have pz := zx₀ _ xz
  have zx := xz.symm
  have zy := yz.symm
  have xa := ((pa x hx.1).mpr rfl).symm
  have xb := ((pb x hx.1).mpr rfl).symm
  have yc := ((pc y hy.1).mpr rfl).symm
  have yd := ((pd y hy.1).mpr rfl).symm
  have outside (u v w : M.Vert) (hu : M.IsIsolatedUnit u) :
      2 ≤ (univ.filter (fun t => t ∉ ({z,v,w} : Finset M.Vert) ∧ M.Y.Adj u t)).card := by
    have de := hu.1
    have load := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 u).2.2
    rw [LoadedMinFailure.IsUnitVert, LoadedMinFailure.demand, deg,
      Nat.card_eq_fintype_card, card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree] at de
    have sub : M.Y.neighborFinset u ⊆ {z,v,w} ∪
        (univ.filter (fun t => t ∉ ({z,v,w} : Finset M.Vert) ∧ M.Y.Adj u t)) := by
      intro t ht
      by_cases h : t ∈ ({z,v,w} : Finset M.Vert)
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h, (mem_neighborFinset _ _ _).mp ht⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_insert_le z ({v,w} : Finset M.Vert)
    have h := card_insert_le v ({w} : Finset M.Vert)
    rw [card_singleton] at h
    omega
  have nx := outside x a b hx
  have ny := outside y c d hy
  by_contra hne
  -- Choose different unloaded marks outside the respective triples.
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) nx)
  obtain ⟨_, hi, xi⟩ := mem_filter.mp hi
  obtain ⟨j₁,h₁,j₂,h₂,h₁₂⟩ := one_lt_card.mp ny
  obtain ⟨j, hj, hij⟩ : ∃ j, j ∈ univ.filter (fun u : M.Vert =>
      u ∉ ({z,c,d} : Finset M.Vert) ∧ M.Y.Adj y u) ∧ i ≠ j := by
    by_cases e : i = j₁
    · exact ⟨j₂,h₂,e ▸ h₁₂⟩
    · exact ⟨j₁,h₁,e⟩
  obtain ⟨_, hj, yj⟩ := mem_filter.mp hj
  have pi := zx₀ i xi
  have pj := zy₀ j yj
  obtain ⟨R,hH,hcard,mem,dem⟩ := Reservation.twoOwners hx hy hne px py xi yj pi pj hij
  have hsize : 9 ≤ R.fVerts.card := by
    have h := M.Y.degree_lt_card_verts z
    rw [Fintype.card_coe] at h
    rw [LoadedMinFailure.demand, pz, deg, Nat.card_eq_fintype_card,
      card_neighborSet_eq_degree] at dz
    omega
  simp only [mem_insert, mem_singleton, not_or] at hi hj
  have zm : z ∈ R.fVerts := (mem z).mpr ⟨zx.ne,zy.ne,Ne.symm hi.1,Ne.symm hj.1⟩
  have zn : R.IsCDouble ⟨z,zm⟩ := by
    unfold ProperChargedRestriction.IsCDouble
    rw [dem]
    simp [zx.symm,zy.symm,dz]
  -- Privacy keeps each pair away from the opposite owner and its mark.
  have left (w) (hw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
      (pw : M.IsPrivateTo w x) (wi : i ≠ w) :
      ∃ h : w ∈ R.fVerts, R.IsCUnit ⟨w,h⟩ ∧ ¬ M.Y.Adj y w := by
    have nyw : ¬ M.Y.Adj y w := fun h => hne ((pw y hy.1).mp h.symm).symm
    have wy : w ≠ y := by rintro rfl; exact hx.2 w hy.1 xw
    have wj : w ≠ j := by rintro rfl; exact nyw yj
    refine ⟨(mem w).mpr ⟨xw.ne.symm,wy,wi.symm,wj⟩,?_,nyw⟩
    unfold ProperChargedRestriction.IsCUnit
    rw [dem]
    simp [xw,nyw,show M.demand w = 2 from hw]
  have right (w) (hw : M.IsDoubleVert w) (yw : M.Y.Adj y w)
      (pw : M.IsPrivateTo w y) (wj : j ≠ w) :
      ∃ h : w ∈ R.fVerts, R.IsCUnit ⟨w,h⟩ := by
    have nxw : ¬ M.Y.Adj x w := fun h => hne ((pw x hx.1).mp h.symm)
    have wx : w ≠ x := by rintro rfl; exact hy.2 w hx.1 yw
    have wi : w ≠ i := by rintro rfl; exact nxw xi
    refine ⟨(mem w).mpr ⟨wx,yw.ne.symm,wi,wj.symm⟩,?_⟩
    unfold ProperChargedRestriction.IsCUnit
    rw [dem]
    simp [yw,nxw,show M.demand w = 2 from hw]
  obtain ⟨ma,ua,na⟩ := left a ha xa pa hi.2.1
  obtain ⟨mb,ub,nb⟩ := left b hb xb pb hi.2.2
  obtain ⟨mc,uc⟩ := right c hc yc pc hj.2.1
  obtain ⟨md,ud⟩ := right d hd yd pd hj.2.2
  exact Reservation.noPair R hsize hH zn ua ub uc ud ab cd za zb zc zd
    (fun e => na ((show a = c from congrArg Subtype.val e).symm ▸ yc))
    (fun e => na ((show a = d from congrArg Subtype.val e).symm ▸ yd))
    (fun e => nb ((show b = c from congrArg Subtype.val e).symm ▸ yc))
    (fun e => nb ((show b = d from congrArg Subtype.val e).symm ▸ yd))

/-- **Lemma: Unified Coverage of Closed Lower-Neighbor Owners ($r \in \{3, 4, 5\}$) With
    $k_{\mathrm{total}}(v) \le 1$ Reservation at Demand Four.** -/
theorem lower_neighbor_split_one_reservation {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) :
    -- (1) Link-cycle zero-load dichotomy and flank l_z <= 3 / b_z >= 4 property:
    (∀ x y : M.Vert,
      M.IsIsolatedUnit x → C.IsClosedUnit x →
      (M.centers.filter (M.Y.Adj x)).card ∈ ({3, 4, 5} : Finset ℕ) →
      M.Y.Adj x y → M.load y < M.load x →
      (∃ ℓ : Fin 2, ∀ w : M.Vert, (C.layerGraph ℓ).Adj x w → M.load w = 0) ∧
      ((∀ ℓ : Fin 2, ∃ z ∈ M.centers, (C.layerGraph ℓ).Adj x z) →
        ∀ z ∈ M.centers, ∀ w ∈ M.doubles,
          M.Y.Adj x z → M.Y.Adj x w →
          ((C.origLink 0 x).Adj z w ∨ (C.origLink 1 x).Adj z w) →
          4 ≤ M.demand z ∨ M.unitDeg z ≤ 3)) ∧
    -- (2) Simultaneous uniqueness k_total(v) <= 1 at b_v = 4 across all unit-cost triple reservations:
    (∀ v : M.Vert, M.IsCenterVert v → M.demand v = 4 →
      ∀ (x₁ x₂ a₁ b₁ a₂ b₂ : M.Vert),
        M.load v = 0 →
        M.IsIsolatedUnit x₁ → M.IsIsolatedUnit x₂ →
        2 ≤ M.load x₁ → 2 ≤ M.load x₂ →
        (∀ w : M.Vert, M.Y.Adj x₁ w → M.load w = 0) →
        (∀ w : M.Vert, M.Y.Adj x₂ w → M.load w = 0) →
        M.Y.Adj v x₁ → M.Y.Adj v x₂ →
        M.IsDoubleVert a₁ → M.IsDoubleVert b₁ → M.Y.Adj a₁ b₁ →
        M.IsDoubleVert a₂ → M.IsDoubleVert b₂ → M.Y.Adj a₂ b₂ →
        (∃ ℓ₁ : Fin 2, (C.origLink ℓ₁ x₁).Adj v a₁ ∧ (C.origLink ℓ₁ x₁).Adj a₁ b₁ ∧ (C.origLink ℓ₁ x₁).Adj b₁ v) →
        (∃ ℓ₂ : Fin 2, (C.origLink ℓ₂ x₂).Adj v a₂ ∧ (C.origLink ℓ₂ x₂).Adj a₂ b₂ ∧ (C.origLink ℓ₂ x₂).Adj b₂ v) →
        2 ≤ (Finset.univ.filter (fun u : M.Vert => u ∉ ({v, a₁, b₁} : Finset M.Vert) ∧ M.Y.Adj x₁ u)).card →
        2 ≤ (Finset.univ.filter (fun u : M.Vert => u ∉ ({v, a₂, b₂} : Finset M.Vert) ∧ M.Y.Adj x₂ u)).card →
        x₁ = x₂) := by
  classical
  constructor
  · intro x y hx hc _ hxy hl
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (C.layerGraph ℓ).Adj x y := by
      rw [← C.layers_sup, sup_adj] at hxy
      exact hxy.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
    have hzero := C.zeroOrder hx hc ℓ hℓ hl
    refine ⟨⟨ℓ, hzero⟩, ?_⟩
    intro both z hz w hw hxz hxw hlink
    obtain ⟨u, hu, hxu⟩ := both ℓ
    have hd : 3 ≤ M.demand z := (mem_filter.mp hz).2
    by_cases h : 4 ≤ M.demand z
    · exact Or.inl h
    right
    have f := C.flankBound hx hc (by omega) ((mem_filter.mp hu).2 : M.IsCenterVert u)
      (C.subY ℓ hxu) (hzero u hxu) (show M.IsLowCenter z from by
        unfold LoadedMinFailure.IsLowCenter; omega) ((mem_filter.mp hw).2 : M.IsDoubleVert w) hxz hxw
    exact hlink.elim (f 0) (f 1)
  · rintro z hz dz x y a b c d pz hx hy px py zx₀ zy₀ zx zy
      ha hb ab hc hd cd ⟨ℓ, za', _, bz'⟩ ⟨k, zc', _, dz'⟩ nx ny
    -- Choose different unloaded marks outside the respective triples.
    obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) nx)
    obtain ⟨_, hi, xi⟩ := mem_filter.mp hi
    obtain ⟨j₁,h₁,j₂,h₂,h₁₂⟩ := one_lt_card.mp ny
    obtain ⟨j, hj, hij⟩ : ∃ j, j ∈ univ.filter (fun u : M.Vert =>
        u ∉ ({z,c,d} : Finset M.Vert) ∧ M.Y.Adj y u) ∧ i ≠ j := by
      by_cases e : i = j₁
      · exact ⟨j₂,h₂,e ▸ h₁₂⟩
      · exact ⟨j₁,h₁,e⟩
    obtain ⟨_, hj, yj⟩ := mem_filter.mp hj
    obtain ⟨_, xa, za⟩ := C.linkEdges za'
    obtain ⟨xb, _, bz⟩ := C.linkEdges bz'
    obtain ⟨_, yc, zc⟩ := C.linkEdges zc'
    obtain ⟨yd, _, dz'⟩ := C.linkEdges dz'
    have pi := zx₀ i xi
    have pj := zy₀ j yj
    obtain ⟨pa,pb,_⟩ := preliminary_reservation_triple_privacy M x z a b i hx
      (by omega) hz zx.symm pz ⟨ha,xa,za,zx₀ a xa⟩ ⟨hb,xb,bz.symm,zx₀ b xb⟩ ab ⟨hi,xi,pi⟩
    obtain ⟨pc,pd,_⟩ := preliminary_reservation_triple_privacy M y z c d j hy
      (by omega) hz zy.symm pz ⟨hc,yc,zc,zy₀ c yc⟩ ⟨hd,yd,dz'.symm,zy₀ d yd⟩ cd ⟨hj,yj,pj⟩
    exact private_reservation_unique dz
      ⟨hx,px,by unfold LoadedMinFailure.IsHighCenter; omega,zx₀,zx.symm,
        a,b,ha,hb,ab,pa,pb,za,bz.symm⟩
      ⟨hy,py,by unfold LoadedMinFailure.IsHighCenter; omega,zy₀,zy.symm,
        c,d,hc,hd,cd,pc,pd,zc,dz'.symm⟩

end EarthMoon
