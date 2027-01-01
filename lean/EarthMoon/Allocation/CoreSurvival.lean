import EarthMoon.Allocation.ClosedTrianglePrices
import EarthMoon.Allocation.ClosedMarked
import EarthMoon.Allocation.FourPathPrices
import EarthMoon.Allocation.FourZero
import EarthMoon.Allocation.SplitZero
import EarthMoon.Allocation.PositiveGaps

/-!
# Recipient Center Capacity Bounds and Connected $\delta \ge 11$ Core Survival

Main declarations:
- `EarthMoon.recipient_center_capacity_bounds`
- `EarthMoon.connected_min_deg_eleven_cap10_survival`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

open Finset

open OwnerAccounts

/-- Choose all layer requests, reservations and low-center positions simultaneously.
    The remaining price tests split into open triples, lower triangles and
    locally minimal closed owners with three or four centers. -/
theorem OwnerAccounts.owner_lists_nonempty {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) : Nonempty (OwnerLists C) := by
  classical
  obtain ⟨P,witness⟩ := witnesses C
  apply assemble witness
  intro sys hd x _ _ j p t n _
  have bonus := sum_nonneg (s := M.centers) (fun z _ => bonus_nonneg M z x)
  rcases n with ⟨o,h,_,_,c⟩ | ⟨cl,a,b,_,_⟩
  · refine le_add_of_le_of_nonneg ?_ bonus
    simpa [TwoLayerCompletion.deficit,o.2.1] using OpenTriple.open_price witness o j h c sys hd
  -- A shortfall at a closed owner forces isolation and narrows the center count.
  by_contra! lt
  obtain ⟨s⟩ : Nonempty (Short P x) := by
    by_contra hn
    apply lt.not_ge
    refine le_add_of_le_of_nonneg ?_ bonus
    apply le_add_of_le_of_nonneg (closed_price P x cl p t a b (fun s => hn ⟨s⟩))
    exact sum_nonneg fun ℓ _ => by
      unfold ownerCredit
      dsimp only
      split <;> positivity
  simp only [TwoLayerCompletion.deficit,cl.2.1,tsub_zero,Nat.cast_ofNat] at lt
  -- A marked opposite triangle would cover the deficit already.
  have clear (g : M.load x = 0) (n : (neighbors M x).card ≤ 4) :=
    s.clear_paid witness j g n sys hd ((le_add_of_nonneg_right bonus).trans_lt lt)
  rcases s.closed_cases j with ⟨i,K,h⟩ | ⟨m,n,g⟩ | ⟨m,n,g⟩
  · exact lt.not_ge (s.lower_paid witness h sys hd)
  · by_cases both : Both C x
    · by_cases e : M.load x = 0
      · exact s.three_split_zero n e both (s.no4 (by omega) e)
      exact s.three_split_pos n m (by omega) both
    obtain ⟨i,all,_⟩ := opposite_cycle s both
    have h : IsConcentratedClosedTriple C x i := ⟨cl,n,all⟩
    by_cases e : M.load x = 0
    · exact s.concentrated_zero h e (clear e (by omega) i all)
    exact s.concentrated_positive h (by omega) m
  · by_cases e : M.load x = 0
    · exact s.four_zero n e (fun i all w dw =>
        clear e n.le i all w (mem_filter.mpr ⟨mem_univ _,dw.1⟩) dw.2) (s.no4 n.le e)
    exact s.four_one n m (by omega)

/-- **Lemma: Simultaneous Recipient Capacity
    Bounds at Every Low and High Active Center, and Existence of a Complete Covering Schedule.** -/
theorem recipient_center_capacity_bounds {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) :
    ∃ S : AllocationSchedule C,
      S.IsMasterTableSchedule ∧
      (∀ x ∈ M.units, S.CoversUnit x) ∧
      (∀ z ∈ M.lowCenters, S.netCenterSpend z ≤ 2) ∧
      (∀ z ∈ M.centers, M.demand z = 4 → S.netCenterSpend z ≤ (15 : ℚ) / 4) ∧
      (∀ z ∈ M.centers, 5 ≤ M.demand z →
        S.netCenterSpend z ≤ ((10 : ℚ) + (M.demand z : ℚ) - (M.load z : ℚ)) / 3 ∧
        S.netCenterSpend z ≤ 2 * ((M.demand z : ℚ) - 2) - 1) ∧
      (∀ z ∈ M.centers, S.netCenterSpend z ≤ 2 * ((M.demand z : ℚ) - 2)) := by
  obtain ⟨W⟩ := owner_lists_nonempty C
  exact funded_accounts _ (seed_accounts W)

/-- Taking the full set of inserted edges traps all requests, including path debits.
    The number of places reserved for thirds rounds up. -/
private theorem layer_expenditure {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} {C : TwoLayerCompletion M} {ℓ : Fin 2}
    (R : LayerRequestSystem C ℓ) :
    ((R.eReqs.card + R.jUnits.card + R.hUnits.card + R.gReqs.card + R.cSectors.card : ℕ) : ℚ)
      + (R.dDoubles.card : ℚ) / 3 ≤
      2 * (C.sigmaLayer ℓ : ℚ) - ∑ x ∈ M.units, (C.fLayer ℓ x : ℚ) := by
  have h := R.trapped_capacity_bound (C.addedEdges ℓ) (Subset.refl _)
  dsimp only at h
  rw [filter_true_of_mem (fun d hd => (R.pList_sub d hd).2),
      filter_true_of_mem (fun p hp => by rw [R.eList_eq p hp]; exact filter_subset _ _),
      filter_true_of_mem (fun u hu => (R.jList_sub u hu).2),
      filter_true_of_mem (fun x hx => (R.hEdge_mem x hx).2),
      filter_true_of_mem (fun d hd => (R.gReqs_valid d hd).2),
      filter_true_of_mem (fun d hd => (R.cSectors_valid d hd).2.2),
      filter_true_of_mem (fun i hi => (R.dDoubles_valid i hi).2.2.2)] at h
  rw [← Nat.cast_sum, ← R.pReqs_card, TwoLayerCompletion.sigmaLayer]
  have h' : 3 * (R.eReqs.card + R.jUnits.card + R.hUnits.card + R.gReqs.card +
      R.cSectors.card) + R.dDoubles.card + 3 * R.pReqs.card ≤
      6 * (C.addedEdges ℓ).card := by omega
  have hq := Nat.cast_le (α := ℚ) |>.mpr h'
  push_cast at hq ⊢
  linarith only [hq]

private theorem schedule_expenditure {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} {C : TwoLayerCompletion M} (S : AllocationSchedule C)
    (hcover : ∀ x ∈ M.units, S.CoversUnit x)
    (hcap : ∀ z ∈ M.centers, S.netCenterSpend z ≤ 2 * ((M.demand z : ℚ) - 2)) :
    (∑ x ∈ M.units, (C.deficit x : ℚ)) ≤
      2 * (C.centerBudget : ℚ) + (C.insertionBudget : ℚ) := by
  have hi := S.insert_budget_accounting.trans
    (sum_le_sum (s := univ) fun ℓ _ => layer_expenditure (S.reqSys ℓ))
  have hbudget :
      (∑ x ∈ M.units, S.insertUnitPay x) + (∑ z ∈ M.lowCenters, S.lowSectorRelief z)
        ≤ (C.insertionBudget : ℚ) := by
    refine hi.trans_eq ?_
    rw [Fin.sum_univ_two, TwoLayerCompletion.insertionBudget, TwoLayerCompletion.sigma]
    simp only [TwoLayerCompletion.f]
    push_cast
    rw [sum_add_distrib]
    ring
  have hlow : M.lowCenters ⊆ M.centers := by
    intro z hz
    have he : M.demand z = 3 := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _, he.ge⟩
  rw [sum_subset hlow (fun z _ hz => S.relief_low_only z hz)] at hbudget
  have hc := sum_le_sum hcap
  simp only [AllocationSchedule.netCenterSpend, sum_sub_distrib, ← mul_sum] at hc
  have hu := sum_le_sum (s := M.units) (f := fun x => (C.deficit x : ℚ))
    (g := S.rawUnitOffer) hcover
  unfold AllocationSchedule.rawUnitOffer at hu
  rw [sum_add_distrib, sum_comm] at hu
  unfold AllocationSchedule.rawCenterSpend at hc
  simp only [TwoLayerCompletion.centerBudget, Int.cast_sum, Int.cast_sub, Int.cast_ofNat,
    sum_sub_distrib]
  linarith only [hu, hc, hbudget]

/-- Only the total capacity bound is needed for the contradiction. -/
private theorem survival_of_cover {V : Type*} [Fintype V] (D : SimpleGraph V)
    (ω : EdgeOrientation D) (hBip : IsBiplanar D)
    (cover : ∀ (M : LoadedMinFailure D) (C : TwoLayerCompletion M),
      ∃ S : AllocationSchedule C, (∀ x ∈ M.units, S.CoversUnit x) ∧
        ∀ z ∈ M.centers, S.netCenterSpend z ≤ 2 * ((M.demand z : ℚ) - 2)) :
    ∃ α : V →₀ ℕ, (∀ v : V, α v ≤ 10) ∧
      (graphPolynomial D ω).coeff α ≠ 0 := by
  by_contra h
  have hf : GraphCapFails D (fun _ => 10) := by
    intro ω' α hα
    have hz : (graphPolynomial D ω).coeff α = 0 := by
      by_contra hn
      exact h ⟨α, hα, hn⟩
    obtain ⟨ε, hε, he⟩ := capFails_iff_coeff_zero.1 D ω ω'
    rcases hε with rfl | rfl <;> simp [he, hz]
  obtain ⟨M⟩ := (loaded_minimum_properties D hBip hf).1
  obtain ⟨⟨C⟩, hid⟩ := unit_deficit_identity M
  obtain ⟨S, hcover, hcap⟩ := cover M C
  have lower := (hid C).2.2.1
  have upper : (∑ x ∈ M.units, (C.deficit x : ℤ)) ≤
      2 * C.centerBudget + C.insertionBudget := by
    exact_mod_cast schedule_expenditure S hcover hcap
  omega

/-- **Theorem: Unrestricted
    Connected Minimum-Degree-Eleven Biplanar Cap-Ten Survival.**
    Every nonempty connected finite simple biplanar graph `D` of minimum degree `δ(D) ≥ 11` has a
    nonzero collected coefficient `[x^α] P_D ≠ 0` with `0 ≤ α_v ≤ 10` for all `v : V`. -/
theorem connected_min_deg_eleven_cap10_survival
    {V : Type*} [Fintype V] [Nonempty V] (D : SimpleGraph V) (ω : EdgeOrientation D)
    (hBip : IsBiplanar D) (hConn : D.Connected) (hMinDeg : ∀ v : V, 11 ≤ deg D v) :
    ∃ α : V →₀ ℕ, (∀ v : V, α v ≤ 10) ∧
      (graphPolynomial D ω).coeff α ≠ 0 := by
  -- The loaded minimum and the deficit identity apply to arbitrary biplanar graphs.
  apply survival_of_cover D ω hBip
  intro M C
  obtain ⟨S, _, hcover, _, _, _, hcap⟩ := recipient_center_capacity_bounds C
  exact ⟨S, hcover, hcap⟩

end EarthMoon
