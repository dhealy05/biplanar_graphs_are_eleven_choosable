import EarthMoon.Allocation.OwnerAccounts

/-!
# The preliminary assignments and extensions of the reservation list
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset TwoLayerCompletion
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M}

/-- Extra reservations are considered only for the owners outside the
    two deferred families. -/
noncomputable def reserveList (P : PreliminaryClassification C) : Finset (M.Vert × M.Vert) :=
  univ.filter fun p => PrivateReservation M p.1 p.2 ∧
    p.1 ∉ P.fourPathOwners ∧ p.1 ∉ P.identTriOwners

/-- Witnesses retained from the preliminary classification. -/
structure Witnesses (P : PreliminaryClassification C) : Prop where
  reserve : ∀ p ∈ P.prelimReservations, PrivateReservation M p.1 p.2
  path : ∀ x ∈ P.fourPathOwners, x ∈ M.units ∧
    (M.centers.filter (M.Y.Adj x)).card ≤ 2 ∧ PathData M x
  tri : ∀ x ∈ P.identTriOwners, x ∈ M.units ∧
    (M.centers.filter (M.Y.Adj x)).card ≤ 2 ∧ TriangleData M x
  disj : Disjoint P.fourPathOwners P.identTriOwners
  free : ∀ x ∈ P.fourPathOwners ∪ P.identTriOwners, ∀ z,
    (x,z) ∉ P.prelimReservations ∧ (x,z) ∉ P.sixContactGroups

theorem witnesses (C : TwoLayerCompletion M) : ∃ P : PreliminaryClassification C, Witnesses P := by
  obtain ⟨P,r,p,t,d,h⟩ := C.preliminary_witnesses
  exact ⟨P,r,p,t,d,h⟩

variable {P : PreliminaryClassification C}

lemma Witnesses.sub (W : Witnesses P) : P.prelimReservations ⊆ reserveList P := by
  rintro ⟨x,z⟩ h
  exact mem_filter.mpr ⟨mem_univ _,W.reserve _ h,
    fun hp => (W.free x (mem_union_left _ hp) z).1 h,
    fun ht => (W.free x (mem_union_right _ ht) z).1 h⟩

lemma Witnesses.unreserved (W : Witnesses P) (x : M.Vert)
    (h : x ∈ P.fourPathOwners ∪ P.identTriOwners) (z : M.Vert) :
    (x,z) ∉ reserveList P ∧ (x,z) ∉ P.sixContactGroups := by
  refine ⟨fun k => ?_,(W.free x h z).2⟩
  obtain ⟨_,_,a,b⟩ := mem_filter.mp k
  exact (mem_union.mp h).elim a b

lemma reserve_unique (z : M.Vert) (hz : M.demand z = 4) (x y : M.Vert)
    (hx : (x,z) ∈ reserveList P) (hy : (y,z) ∈ reserveList P) : x = y :=
  private_reservation_unique hz (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1

lemma reserve_positions (p) (hp : p ∈ reserveList P) :
    M.IsIsolatedUnit p.1 ∧ 2 ≤ M.load p.1 ∧ M.IsHighCenter p.2 ∧
      M.load p.2 = 0 ∧ M.Y.Adj p.1 p.2 ∧
      ∃ A : Finset M.Vert, 2 ≤ A.card ∧
        ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj p.2 w ∧ M.IsPrivateTo w p.1 := by
  obtain ⟨u,h,z,l,e,a,b,da,db,ab,pa,pb,za,zb⟩ := (mem_filter.mp hp).2.1
  refine ⟨u,h,z,l _ e,e,{a,b},(card_pair ab.ne).ge,?_⟩
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact ⟨da,za,pa⟩
  · exact ⟨db,zb,pb⟩

lemma six_positions (p) (hp : p ∈ P.sixContactGroups) :
    ∃ A : Finset M.Vert, 2 ≤ A.card ∧ (M.demand p.2 = 4 → 3 ≤ A.card) ∧
      ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj p.2 w ∧ wholeClaim M p.2 w p.1 := by
  obtain ⟨h,A,n,_,k,e,t⟩ := six_contact_group_triangle_pricing C P p hp
  have zx := (P.sixContact_has_triangle p hp).2.2.2.2.2.1.symm
  by_cases h4 : M.demand p.2 = 4
  · exact ⟨A,by omega,fun _ => n.ge,fun w hw =>
      ⟨(k w hw).1,(k w hw).2.2,.inr ⟨zx,e h4 w hw⟩⟩⟩
  refine ⟨_,t (by omega),fun eq => (h4 eq).elim,?_⟩
  intro w hw
  obtain ⟨hw,pw⟩ := mem_filter.mp hw
  exact ⟨(k w hw).1,(k w hw).2.2,.inl pw⟩

lemma path_positions {x : M.Vert} (path : PathData M x) :
    ∃ A : Finset M.Vert, A.card = 4 ∧
      ∀ w ∈ A, M.IsDoubleVert w ∧ M.IsPrivateTo w x ∧
        8 ≤ (M.centers.filter (M.Y.Adj w)).card := by
  obtain ⟨a,b,c,d,p,u,k,t⟩ := path
  have n := p.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
  refine ⟨{a,b,c,d},by simp [n.1.1,n.1.2.1,n.1.2.2,n.2.1.1,n.2.1.2,n.2.2.1],?_⟩
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  have h := u w (by simpa using hw)
  refine ⟨h.1,h.2,?_⟩
  rcases hw with rfl|rfl|rfl|rfl
  · exact k.trans (card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩)
  · exact k.trans (card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩)
  · exact t.trans (card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩)
  · exact t.trans (card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩)

lemma triangle_exterior {x : M.Vert} (hx : M.IsUnitVert x) (tri : TriangleData M x) :
    ∃ A E : Finset M.Vert, A.card = 3 ∧ E ⊆ M.centers ∧ 8 ≤ E.card ∧
      (∀ w ∈ A, M.IsDoubleVert w ∧ M.IsPrivateTo w x) ∧
      ∀ w ∈ A, M.Y.neighborFinset w = insert x (A.erase w) ∪ E := by
  obtain ⟨A,E,n,sub,k,cl,out,h⟩ := tri
  refine ⟨A,E,n,sub,k,fun w hw => ⟨(h w hw).1,(h w hw).2.1⟩,?_⟩
  intro w hw
  ext v
  simp only [mem_neighborFinset,mem_union,mem_insert,mem_erase]
  constructor
  · intro e
    by_cases eq : v = x
    · exact .inl (.inl eq)
    by_cases hv : v ∈ A
    · exact .inl (.inr ⟨e.ne',hv⟩)
    exact .inr (out w hw v e eq hv)
  · rintro ((rfl|⟨ne,hv⟩)|hv)
    · exact ((h w hw).2.1 _ hx).mpr rfl
    · exact cl hw hv ne.symm
    · exact (h w hw).2.2 v hv

end EarthMoon.OwnerAccounts
