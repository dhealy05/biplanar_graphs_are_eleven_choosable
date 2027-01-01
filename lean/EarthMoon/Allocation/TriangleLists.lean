import EarthMoon.Allocation.LowLists
import EarthMoon.Allocation.GeometricRequests
import EarthMoon.Allocation.TriangleSides
import EarthMoon.Allocation.OppositeTriangles
import EarthMoon.Allocation.FourFiveOwners

/-!
# Transition requests and payments for preliminary triangle owners
-/

namespace EarthMoon.OwnerAccounts

open SimpleGraph Finset TriangleSides
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}

noncomputable def G (C : TwoLayerCompletion M) (P : PreliminaryClassification C) (ℓ : Fin 2) :=
  (gReqs C ℓ).filter fun d => ∃ x ∈ P.identTriOwners, M.IsPrivateTo d.fst x

lemma G_funded (C : TwoLayerCompletion M) (P : PreliminaryClassification C)
    (ℓ : Fin 2) (d) (hd : d ∈ G C P ℓ) : C.FundedTransition ℓ d :=
  gReqs_spec C ℓ d (mem_filter.mp hd).1

lemma broken_le_transitions (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (x : M.Vert) (A : Finset M.Vert)
    (hp : ∀ w ∈ A, M.IsPrivateTo w x)
    (hG : ∀ ℓ, ∀ d ∈ gReqs C ℓ, d.fst ∈ A → d ∈ (sys ℓ).gReqs) :
    ∑ w ∈ A, broken C w ≤ transitions sys x := by
  unfold broken transitions
  rw [sum_comm]
  apply sum_le_sum
  intro ℓ _
  let T := fun w => (gReqs C ℓ).filter (·.fst = w)
  have disj : (A : Set M.Vert).PairwiseDisjoint T := by
    intro w _ w' _ h
    exact disjoint_left.mpr fun d hd hd' => h
      ((mem_filter.mp hd).2.symm.trans (mem_filter.mp hd').2)
  rw [← card_biUnion disj]
  apply card_le_card
  intro d hd
  obtain ⟨w,hw,hd⟩ := mem_biUnion.mp hd
  have hm : d.fst ∈ A := (mem_filter.mp hd).2.symm ▸ hw
  exact mem_filter.mpr ⟨hG ℓ d (mem_filter.mp hd).1 hm,hp _ hm⟩

lemma triangle_list (W : Witnesses P) (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (hG : ∀ ℓ, G C P ℓ ⊆ (sys ℓ).gReqs) (x : M.Vert) (ht : x ∈ P.identTriOwners) :
    triangleContacts P sys (reserveList P) (lists P) x := by
  obtain ⟨hu,h2,A,E,hA,hE,h8,hc,hn,hd⟩ := W.tri x ht
  refine ⟨hu,W.unreserved x (mem_union_right _ ht),A,E,sides C A E,hA,
    fun w hw => ⟨(hd w hw).1,(hd w hw).2.1⟩,hE,?_,?_⟩
  · intro z hz
    have adj (w) (hw : w ∈ A) := ((hd w hw).2.2 z hz).symm
    have sub : A ⊆ contacts P z x := fun w hw =>
      deferred_claim (hd w hw).1 (hd w hw).2.1 (.inr ht) (adj w hw)
    have n : 3 ≤ (contacts P z x).card := hA ▸ card_le_card sub
    have b := sides_le C A E z hA
    refine ⟨adj,b,fun _ => ?_⟩
    simp only [lists,ht,n,and_self,↓reduceIte,le_refl,true_and]
    refine le_min b (le_trans ?_ (sum_le_sum_of_subset sub))
    apply sum_le_sum
    intro w _
    apply card_le_card
    intro y hy
    exact mem_inter.mpr ⟨(flank_mem C z w y).mpr (mem_filter.mp hy).2,
      hE (mem_filter.mp hy).1⟩
  · refine (data_coverage C x A E (mem_filter.mp hu).2 hA hE h8 hc hn hd
      (fun _ _ => h2)).trans (Nat.add_le_add_left ?_ _)
    apply Nat.mul_le_mul_left
    refine broken_le_transitions sys x A (fun w hw => (hd w hw).2.1) ?_
    intro ℓ d hd' hw
    exact hG ℓ (mem_filter.mpr ⟨hd',x,ht,(hd d.fst hw).2.1⟩)


section Prices

variable (P : PreliminaryClassification C) (x : M.Vert)

lemma price_direct (hx : M.IsUnitVert x) (hp : x ∉ P.fourPathOwners)
    (ht : x ∉ P.identTriOwners) (z : M.Vert) (hxz : M.Y.Adj x z) :
    (C.spokeOrigFaces x z : ℚ) / 6 ≤ price P z x := by
  unfold price
  split
  · have hm : (flanks C x z ∩ M.units).card ≤ 1 := by
      refine le_trans (card_le_card ?_) (unit_deg_le_one hx)
      intro w hw
      obtain ⟨hw, hu⟩ := mem_inter.mp hw
      obtain ⟨ℓ, hh⟩ := (flank_mem C x z w).mp hw
      exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
        (turn_corner C ℓ x z w hh).2.2.1.symm, hu⟩
    have hh := flank_halves C hx hxz
    have hj := spoke_bound C x z
    have hn : 4 * (C.spokeOrigFaces x z : ℚ) ≤ 3 * (centerHalves C z x : ℚ) := by
      exact_mod_cast (show 4 * C.spokeOrigFaces x z ≤ 3 * centerHalves C z x by omega)
    unfold fourPrice
    split_ifs <;> linarith only [hn,Nat.cast_nonneg (α := ℚ) (centerHalves C z x)]
  · have h : C.spokeOrigFaces x z ≤ cost P z x := by
      simp only [cost,directSixths,hxz.symm,hp,ht,not_false_eq_true,and_self,or_true,↓reduceIte]
      exact (low_sixths_basic C z x).trans (le_max_right _ _)
    refine le_add_of_le_of_nonneg ?_ ((le_trans (by positivity) (list_min _ _ _)))
    gcongr

lemma price_direct_sum (hx : M.IsUnitVert x) (hp : x ∉ P.fourPathOwners)
    (ht : x ∉ P.identTriOwners) :
    (((M.centers.filter (M.Y.Adj x)).card : ℚ) - C.f x) / 3 ≤
      ∑ z ∈ M.centers.filter (M.Y.Adj x), price P z x := by
  have h := Nat.cast_le (α := ℚ) |>.mpr (center_face_count C x)
  push_cast at h
  have k := sum_le_sum (s := M.centers.filter (M.Y.Adj x))
    (fun z hz => price_direct P x hx hp ht z (mem_filter.mp hz).2)
  simp only [div_eq_mul_inv,← sum_mul] at k
  linarith only [h,k]

lemma price_exterior (ht : x ∉ P.identTriOwners) (z : M.Vert) (hxz : ¬ M.Y.Adj x z)
    (A : Finset M.Vert)
    (hd : ∀ w ∈ A, M.IsDoubleVert w ∧ M.IsPrivateTo w x ∧ M.Y.Adj w z) :
    (A.card : ℚ) / 16 ≤ price P z x := by
  unfold price
  split
  · have h := private_halves C z x A fun w hw => ⟨(hd w hw).1,(hd w hw).2.1⟩
    rw [filter_true_of_mem (fun w hw => (hd w hw).2.2.symm)] at h
    have h' := Nat.cast_le (α := ℚ) |>.mpr h
    push_cast at h'
    unfold fourPrice
    split_ifs <;> linarith only [h', Nat.cast_nonneg (α := ℚ) A.card]
  · have h : A ⊆ (lists P).singles z x := by
      simp only [lists,ht,↓reduceIte]
      intro w hw
      refine mem_filter.mpr ⟨mem_claims.mpr
        ⟨(hd w hw).2.2.symm,(hd w hw).1,.inl (hd w hw).2.1⟩,.inr (.inr ⟨?_,?_⟩)⟩
      · intro hw
        obtain ⟨ℓ,hh⟩ := (flank_mem C x z w).mp hw
        exact hxz (turn_corner C ℓ x w z hh.symm).2.2.1.symm
      · exact fun h => hxz h.2.2.2.1.symm
    refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (list_min _ _ _))
    gcongr

lemma price_with_exterior (hx : M.IsUnitVert x) (hp : x ∉ P.fourPathOwners)
    (ht : x ∉ P.identTriOwners)
    (L : Finset (M.Vert × M.Vert))
    (hd : ∀ p ∈ L, M.IsDoubleVert p.1 ∧ M.IsPrivateTo p.1 x ∧
      M.Y.Adj p.1 p.2 ∧ p.2 ∈ M.centers ∧ ¬ M.Y.Adj x p.2) :
    (((M.centers.filter (M.Y.Adj x)).card : ℚ) - C.f x) / 3 + L.card / 16 ≤
      ∑ z ∈ M.centers, price P z x := by
  let N := M.centers.filter (M.Y.Adj x)
  let E := M.centers \ N
  let A := fun z => univ.filter fun w => (w,z) ∈ L
  have he (z) (hz : z ∈ E) : ¬ M.Y.Adj x z :=
    fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
  have each (z) (hz : z ∈ E) : ((A z).card : ℚ) / 16 ≤ price P z x := by
    apply price_exterior P x ht z (he z hz)
    intro w hw
    obtain ⟨a,b,c,_⟩ := hd (w,z) (mem_filter.mp hw).2
    exact ⟨a,b,c⟩
  have cnt : L.card ≤ ∑ z ∈ E, (A z).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => (⟨p.2,p.1⟩ : Σ _ : M.Vert, M.Vert))
    · intro p hp'
      obtain ⟨_,_,_,h1,h2⟩ := hd p hp'
      exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨h1,fun h => h2 (mem_filter.mp h).2⟩,
        mem_filter.mpr ⟨mem_univ _,hp'⟩⟩
    · rintro ⟨a,b⟩ _ ⟨u,v⟩ _ h
      cases h
      rfl
  have hs := sum_le_sum each
  simp only [div_eq_mul_inv,← sum_mul] at hs
  have hc := Nat.cast_le (α := ℚ) |>.mpr cnt
  push_cast at hc
  rw [← sum_sdiff (filter_subset (M.Y.Adj x) M.centers)]
  rw [add_comm]
  exact add_le_add (by linarith only [hs,hc]) (price_direct_sum P x hx hp ht)

end Prices



/-- Nine common centers leave at least six exterior triples when there are
    three direct neighbors. Each additional direct neighbor pays more than
    the three contacts lost from the exterior. -/
lemma price_nine (P : PreliminaryClassification C) (x : M.Vert)
    (hx : M.IsUnitVert x) (hp : x ∉ P.fourPathOwners)
    (ht : x ∉ P.identTriOwners)
    (hn : 3 ≤ (M.centers.filter (M.Y.Adj x)).card)
    (K T : Finset M.Vert) (nK : K.card = 3) (nT : T.card = 9)
    (sub : T ⊆ M.centers) (hd : ∀ w ∈ K, M.IsDoubleVert w ∧ M.IsPrivateTo w x)
    (adj : ∀ w ∈ K, ∀ z ∈ T, M.Y.Adj w z) :
    2 - (C.f x : ℚ) / 3 ≤ ∑ z ∈ M.centers, price P z x := by
  let N := M.centers.filter (M.Y.Adj x)
  have hcard : 9 ≤ (T \ N).card + N.card := by
    have := card_sdiff_add_card_inter T N
    have := card_le_card (show T ∩ N ⊆ N from inter_subset_right)
    omega
  have pay := price_with_exterior P x hx hp ht (K ×ˢ (T \ N)) (by
    rintro ⟨w,z⟩ h
    obtain ⟨hw,hz⟩ := mem_product.mp h
    obtain ⟨hs,no⟩ := mem_sdiff.mp hz
    exact ⟨(hd w hw).1,(hd w hw).2,adj w hw z hs,sub hs,fun h => no (mem_filter.mpr ⟨sub hs,h⟩)⟩)
  rw [card_product,nK] at pay
  have h : (9 : ℚ) ≤ (T \ N).card + (N.card : ℚ) := by exact_mod_cast hcard
  have hn' : (3 : ℚ) ≤ N.card := by exact_mod_cast hn
  push_cast at pay
  unfold N at *
  linarith only [pay,h,hn']

lemma mated_three_price (P : PreliminaryClassification C) (x : M.Vert)
    (hc : C.IsClosedUnit x) (hm : M.IsMatedUnit x)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (hn : (M.centers.filter (M.Y.Adj x)).card = 3) :
    2 ≤ ∑ z ∈ M.centers, price P z x := by
  obtain ⟨_,ℓ,K,link,priv,⟨_,T,nT,sub,adj⟩|⟨_,L,nL,out⟩⟩ :=
    closed_triple_mated_coverage C x hc hm hn
  · have h := price_nine P x hc.1 hp ht hn.ge K T link.1 nT sub
      (fun w hw => ⟨(link.2.2.1 w hw).1,priv w hw⟩) adj
    simpa [hc.2.1] using h
  · have h := price_with_exterior P x hc.1 hp ht L (by
      intro p h
      obtain ⟨h1,h2,h3,h4,_⟩ := out p h
      exact ⟨(link.2.2.1 p.1 h1).1,priv _ h1,h4,h2,h3⟩)
    rw [hn,hc.2.1,nL] at h
    norm_num at h
    exact le_trans (by norm_num) h

end EarthMoon.OwnerAccounts
