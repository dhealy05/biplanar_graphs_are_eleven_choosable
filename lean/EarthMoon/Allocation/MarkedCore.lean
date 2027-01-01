import EarthMoon.Allocation.SharedRuns

/-!
# Removing an uncharged triangle from a marked restriction

Use the same residual polynomial lemmas as the triangle dichotomy. The
uncharged alternative retains the minimizing set, so the release can be
used to control all the doubles on another side of the triangle.
-/

namespace EarthMoon.OwnerAccounts.MarkedCore
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  (R : ProperChargedRestriction M)
open SplitZero

abbrev Joined := Branch.TriangleRelease.Joined R

theorem no_four {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
    {x d r t : M.Vert} {nc : ℕ}
    (l : Leftover M x d r t R) (h : SplitZero.Case P x nc)
    (pay : 4/3 ≤ ∑ z ∈ neighbors M x, price P z x)
    (U : Finset R.FVert) (n : U.card = 3) (cu : ∀ u ∈ U, R.IsCUnit u)
    (cl : R.F.IsClique (U : Set R.FVert))
    (ext : ∀ u ∈ U, M.IsDoubleVert u.val ∧ M.IsPrivateTo u.val x)
    (i : R.FVert) (hi : i ∈ U) (a b c d : R.FVert) (nd : [a,b,c,d].Nodup)
    (sub : ∀ v ∈ [a,b,c,d], v ∉ U ∧ R.F.Adj i v ∧ R.cDemand v ≤ 2)
    (ab : Joined R U a b) (bc : Joined R U b c)
    (last : Joined R U a d ∨ Joined R U b d ∨ Joined R U c d) : False := by
  obtain ⟨u,hu,v,hv,w,hw,A,B,K,d₁,d₂,d₃,e₁,e₂,e₃,c₁,c₂,c₃⟩ :=
    Branch.TriangleRelease.four_contacts R l.size l.hh U n cu cl i hi a b c d nd sub ab bc last
  exact l.contacts h pay (a := u) (b := v) (c := w) (ext _ hu).1 (ext _ hv).1
    (ext _ hw).1 (ext _ hu).2 (ext _ hv).2 (ext _ hw).2
    A B K d₁ d₂ d₃ e₁ e₂ e₃ c₁ c₂ c₃

end EarthMoon.OwnerAccounts.MarkedCore
