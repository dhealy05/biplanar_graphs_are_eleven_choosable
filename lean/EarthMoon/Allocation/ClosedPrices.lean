import EarthMoon.Allocation.MatedPrices
import EarthMoon.Allocation.LowerPrices
import EarthMoon.Allocation.FourPrices

/-!
# Reduction of the closed cases to isolated owners
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x y z w : M.Vert} {i : Fin 2} {K : Finset M.Vert}

def Both (C : TwoLayerCompletion M) (x : M.Vert) :=
  ∀ i, ∃ z ∈ M.centers, (C.layerGraph i).Adj x z

def Minimum (M : LoadedMinFailure D) (x : M.Vert) :=
  ∀ y, M.Y.Adj x y → M.load x ≤ M.load y

def Clear (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  ∀ w ∈ M.doubles, M.Y.Adj x w → (C.layerGraph i).Adj x w →
    M.Y.IsClique { u : M.Vert | M.Y.Adj x u ∧ M.Y.Adj w u }

lemma opposite_cycle (s : Short P x) (e : ¬Both C x) :
    ∃ i, (∀ z ∈ neighbors M x, (C.layerGraph i).Adj x z) ∧
      ∃ K, IsFullDoubleTriangleLink C x (1-i) K := by
  unfold Both at e
  push Not at e
  obtain ⟨i,n⟩ := e
  have k (z) (hz : z ∈ neighbors M x) : (C.layerGraph (1-i)).Adj x z := by
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    rw [← C.layers_sup,sup_adj] at e
    fin_cases i
    · exact e.resolve_left (n z hz)
    · exact e.resolve_right (n z hz)
  exact ⟨1-i,k,Concentrated.opposite_of_centers s.closed s.iso k⟩

lemma Short.lower_mem (s : Short P x) (h : IsFullDoubleTriangleLink C x i K)
    (e : M.Y.Adj x y) (lt : M.load y < M.load x) : y ∈ K := by
  by_contra ne
  obtain ⟨R,d⟩ := Lower.drop_at s e lt
  let U := univ.filter fun u : R.FVert => u.val ∈ K
  have mem (u : R.FVert) : u ∈ U ↔ u.val ∈ K := by simp [U]
  have lift (w) (hw : w ∈ K) : w ∈ R.fVerts := (d.mem w).mpr
    ⟨((h.2.1 w).mpr hw).ne',fun e => ne (e ▸ hw)⟩
  apply d.no_tri s U
  · rw [← h.1]
    exact card_bij (fun u _ => u.val) (fun u hu => (mem u).mp hu)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w,lift w hw⟩,(mem _).mpr hw,rfl⟩)
  · intro u m
    exact d.unit ⟨(h.2.2.1 _ ((mem u).mp m)).1,C.subY _ ((h.2.1 _).mpr ((mem u).mp m))⟩
  · intro u hu v hv uv
    exact h.2.2.2 ((mem u).mp hu) ((mem v).mp hv) (fun h => uv (Subtype.ext h))


lemma Short.clear_of_positive (s : Short P x) (nj : x ∉ C.setJ) (h : IsFullDoubleTriangleLink C x (1-i) K)
    (p : 0 < M.load x) : Clear C x i := by
  intro w hw xw e a ha b hb ne
  by_contra t
  have n : w ∉ K := by
    intro g
    have r := (h.2.1 w).mpr g
    have u := SimpleGraph.disjoint_left.mp C.layers_disjoint x w
    fin_cases i
    · exact u e r
    · exact u r e
  obtain ⟨_,priv,l⟩ := (marked_opposite_triangle_coverage C).2 x (1-i) K w a b
    (mem_filter.mpr ⟨mem_univ _,s.iso.1⟩) nj (.inr s.closed) s.three h hw n xw ne t
    ha.1 hb.1 ha.2 hb.2
  obtain ⟨_,T,card,sub,adj⟩ := l p
  exact s.no_nine K T h.1 card sub (fun w hw => ⟨(h.2.2.1 w hw).1,priv w hw⟩) adj

structure LowerTriangle (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2)
    (K : Finset M.Vert) : Prop where
  link : IsFullDoubleTriangleLink C x (1-i) K
  all : ∀ z ∈ neighbors M x, (C.layerGraph i).Adj x z
  positive : 0 < M.load x
  lower : ∀ w ∈ K, M.load w = 0 ∧ M.IsPrivateTo w x
  higher : ∀ y, M.Y.Adj x y → y ∉ K → M.load x ≤ M.load y
  clear : Clear C x i

lemma Short.lower_triangle (s : Short P x) (nj : x ∉ C.setJ) (e : ¬Minimum M x) :
    ∃ i K, LowerTriangle C x i K := by
  unfold Minimum at e
  push Not at e
  obtain ⟨y,xy,l⟩ := e
  have single : ¬ Both C x := by
    intro h
    have N := s.three
    have N' := s.five
    obtain ⟨i,hi⟩ := ((lower_neighbor_split_one_reservation C).1 x y s.iso s.closed
      (by simp only [mem_insert,mem_singleton]; unfold neighbors at N N'; omega) xy l).1
    obtain ⟨z,hz,g⟩ := h i
    exact Lower.Split.impossible (P := P) (x := x)
      ⟨s,h,z,mem_filter.mpr ⟨hz,C.subY _ g⟩,by rw [hi _ g]; omega⟩
  obtain ⟨i,all,K,k⟩ := opposite_cycle s single
  have lo := (lower_opposite_triangle_coverage C x (1-i) K y
    ⟨mem_filter.mpr ⟨mem_univ _,s.iso.1⟩,nj,.inr s.closed⟩ s.three k
    ⟨s.lower_mem k xy l,l⟩).2.1
  exact ⟨i,K,k,all,by omega,lo,fun v e n => le_of_not_gt fun t => n (s.lower_mem k e t),
    s.clear_of_positive nj k (by omega)⟩


lemma Short.minimal_cases (s : Short P x) (nj : x ∉ C.setJ) (m : Minimum M x) :
    ((neighbors M x).card = 3 ∧ M.load x ≤ 1) ∨
    ((neighbors M x).card = 4 ∧ M.load x ≤ 1) := by
  have := s.three
  have := s.five
  by_cases n : (neighbors M x).card = 3
  · exact .inl ⟨n,s.triple_load nj n m⟩
  have f : (neighbors M x).card = 4 := by
    by_contra ne
    exact s.five_min (by omega) m
  have u := (remaining_four_five_center_orders_coverage C x s.closed s.iso
    (mem_insert.mpr (.inl f)) m).1
  refine .inr ⟨f,?_⟩
  by_contra! p
  exact s.four_two f m (by omega)

lemma Short.closed_cases (s : Short P x) (nj : x ∉ C.setJ) :
    (∃ i K, LowerTriangle C x i K) ∨
    (Minimum M x ∧ (neighbors M x).card = 3 ∧ M.load x ≤ 1) ∨
    (Minimum M x ∧ (neighbors M x).card = 4 ∧ M.load x ≤ 1) := by
  by_cases m : Minimum M x
  · exact .inr ((s.minimal_cases nj m).imp (And.intro m) (And.intro m))
  · exact .inl (s.lower_triangle nj m)

theorem closed_price (P : PreliminaryClassification C) (x : M.Vert) (hc : C.IsClosedUnit x)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (three : 3 ≤ (neighbors M x).card) (five : (neighbors M x).card ≤ 5)
    (isolated : Short P x → False) : (C.deficit x : ℚ) ≤ ∑ z ∈ M.centers, price P z x := by
  simp only [TwoLayerCompletion.deficit,hc.2.1,tsub_zero,Nat.cast_ofNat]
  by_cases hm : M.IsMatedUnit x
  · exact mated_price P x hc hm hp ht three five
  have hi : M.IsIsolatedUnit x := ⟨hc.1,fun y u e => hm ⟨hc.1,y,u,e⟩⟩
  exact le_of_not_gt (fun q => isolated ⟨hc,hi,hp,ht,three,five,q⟩)

end EarthMoon.OwnerAccounts
