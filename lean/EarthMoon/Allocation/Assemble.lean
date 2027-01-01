import EarthMoon.Allocation.TightSectors
import EarthMoon.Allocation.SmallCenters

/-!
# Assemble the simultaneous lists

The geometric requests and center constraints are independent of the remaining
individual price estimates.
-/

namespace EarthMoon.OwnerAccounts

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}

theorem assemble (W : Witnesses P)
    (pay : ∀ sys : ∀ ℓ, LayerRequestSystem C ℓ,
      (∀ ℓ, (sys ℓ).dDoubles = C.oppositeDoubles ℓ (G C P ℓ)) →
      ∀ x ∈ M.units, x ∉ C.setE0 → x ∉ C.setJ →
      x ∉ P.fourPathOwners → x ∉ P.identTriOwners → needsExtra C x →
      ¬ enoughPoints C x → (C.deficit x : ℚ) ≤
        ((∑ z ∈ M.centers, price P z x) +
          ∑ ℓ, ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x) +
          ∑ z ∈ M.centers, bonusPrice M z x) :
    Nonempty (OwnerLists C) := by
  obtain ⟨sys,j,h⟩ := C.requestsWithOpposites (G C P) (Q C P) (G_funded C P) (Q_funded C P)
  refine ⟨⟨P,sys,reserveList P,W.sub,lists P,j,reserve_positions,six_positions,
    path_list W,triangle_list W sys (fun ℓ => (h ℓ).1.ge),?_,fun z _ => reserve_unique z,?_⟩⟩
  · intro z hz
    exact low_compatible W sys z hz
      (tight_sector W sys (fun ℓ => (h ℓ).2.1) z (mem_filter.mp hz).2)
  · intro x hx e j p t n S
    rw [bonus_sum S x hx, add_right_comm]
    by_cases ok : enoughPoints C x
    · refine le_add_of_le_of_nonneg ?_ (sum_nonneg (fun z _ => bonus_nonneg M z x))
      apply le_add_of_le_of_nonneg (points_cover S x hx p t ok)
      apply sum_nonneg
      intro ℓ _
      unfold ownerCredit
      dsimp only
      split <;> positivity
    refine (pay sys (fun ℓ => (h ℓ).2.2) x hx e j p t n ok).trans_eq ?_
    apply congrArg (· + ∑ z ∈ M.centers, bonusPrice M z x)
    exact congrArg (· + ∑ ℓ, ownerCredit S ℓ x)
      (sum_congr rfl fun z hz => (price_eq W sys z x hz hx).symm)

end EarthMoon.OwnerAccounts
