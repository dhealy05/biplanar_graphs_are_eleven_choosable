import EarthMoon.Allocation.Assemble
import EarthMoon.Allocation.ConcentratedTriples
import EarthMoon.Allocation.SplitAndOpenTriples

/-!
# Price tests for closed isolated owners
-/

namespace EarthMoon.OwnerAccounts

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x z w : M.Vert} {i : Fin 2}

noncomputable abbrev neighbors (M : LoadedMinFailure D) (x : M.Vert) :=
  M.centers.filter (M.Y.Adj x)

structure Short (P : PreliminaryClassification C) (x : M.Vert) : Prop where
  closed : C.IsClosedUnit x
  iso : M.IsIsolatedUnit x
  path : x ∉ P.fourPathOwners
  tri : x ∉ P.identTriOwners
  three : 3 ≤ (neighbors M x).card
  five : (neighbors M x).card ≤ 5
  lt : (∑ z ∈ M.centers, price P z x) < 2

lemma center_neighbor (hz : z ∈ neighbors M x) : M.IsCenterVert z ∧ M.Y.Adj x z :=
  ⟨(mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩

lemma full_spoke (hc : C.IsClosedUnit x) (xz : M.Y.Adj x z) :
    C.spokeOrigFaces x z = 2 := by
  have eq : flanks C x z = TriangleSides.link C x z univ := by
    ext w
    simp only [flank_mem,TriangleSides.link,mem_filter,mem_univ,true_and]
  rw [← flank_card,eq,TriangleSides.full_link C x hc.2.1 z xz]

lemma Short.full (s : Short P x) (hz : z ∈ neighbors M x) :
    C.spokeOrigFaces x z = 2 ∧ (flanks C x z ∩ M.units).card = 0 := by
  refine ⟨full_spoke s.closed (center_neighbor hz).2,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
  intro w hw
  obtain ⟨h,u⟩ := mem_inter.mp hw
  exact s.iso.2 w (mem_filter.mp u).2 (flank_info h).2.2.1.symm


lemma Short.third (s : Short P x) (hz : z ∈ neighbors M x) :
    1 / 3 ≤ price P z x := by
  have k := price_direct P x s.iso.1 s.path s.tri z (center_neighbor hz).2
  rw [(s.full hz).1] at k
  norm_num at k
  linarith

lemma Short.low (s : Short P x) (hz : z ∈ neighbors M x) (lo : M.IsLowCenter z) :
    (lowSixths C z x : ℚ) / 6 ≤ price P z x ∧ (raiseAt P z x → 1 / 2 ≤ price P z x) := by
  have d : M.demand z = 3 := lo
  have b : (cost P z x : ℚ) / 6 ≤ price P z x := by
    simp only [price,d,show ¬(4:ℤ) ≤ 3 by decide,↓reduceIte]
    exact le_add_of_nonneg_right (le_trans (by positivity) (list_min _ _ _))
  have a : max (if raiseAt P z x then 3 else 0) (lowSixths C z x) ≤ cost P z x := by
    simp [cost,directSixths,lists,(center_neighbor hz).2.symm,s.path,s.tri]
  refine ⟨le_trans ?_ b,fun h => le_trans ?_ b⟩
  · gcongr
    exact le_trans (le_max_right _ _) a
  · rw [ite_eq_left h] at a
    have k : (3 : ℚ) ≤ cost P z x := by exact_mod_cast le_trans (le_max_left _ _) a
    linarith


lemma high_price (P : PreliminaryClassification C) (x z : M.Vert) (h : 4 ≤ M.demand z) :
    (centerHalves C z x : ℚ) / 8 ≤ price P z x ∧
    (5 ≤ M.demand z → (centerHalves C z x : ℚ) / 6 ≤ price P z x) := by
  simp only [price,h,↓reduceIte,fourPrice]
  split
  · refine ⟨?_,by omega⟩
    split_ifs <;> linarith
  · exact ⟨by linarith [Nat.cast_nonneg (α := ℚ) (centerHalves C z x)], fun _ => le_rfl⟩

lemma Short.poor (s : Short P x) (hz : z ∈ neighbors M x) (q : price P z x < 1/2) :
    M.IsLowCenter z ∧ 4 ≤ M.unitDeg z ∧
    (M.load x ≤ M.load z → (claims M z x).card ≤ 1) := by
  have e := (center_neighbor hz).2
  obtain ⟨f,u⟩ := s.full hz
  have lo : M.IsLowCenter z := by
    have d : 3 ≤ M.demand z := (center_neighbor hz).1
    by_contra h
    change M.demand z ≠ 3 at h
    have g := (high_price P x z (by omega)).1
    have k := flank_halves C s.iso.1 e
    have t : (4:ℚ) ≤ centerHalves C z x := by exact_mod_cast (show 4 ≤ centerHalves C z x by omega)
    linarith
  obtain ⟨a,b⟩ := s.low hz lo
  have l : 4 ≤ M.unitDeg z := by
    by_contra! hn
    have r : 3 ≤ lowSixths C z x := by
      simp only [lowSixths,f,u,Nat.le_of_lt_succ hn,and_self,or_true,↓reduceIte]
      split_ifs <;> omega
    have t : (3:ℚ) ≤ lowSixths C z x := by exact_mod_cast r
    linarith
  refine ⟨lo,l,fun p => ?_⟩
  by_contra! h
  exact q.not_ge (b ⟨s.path,s.tri,e.symm,.inr ⟨l,s.iso,p,f,h⟩⟩)


/-- After reserving one third per neighbor, there is less than
    two minus those thirds left for any selected set of bonuses. -/
lemma Short.bonus (s : Short P x) (A : Finset M.Vert) (ha : A ⊆ neighbors M x) :
    (∑ z ∈ A, (price P z x - 1/3)) + (neighbors M x).card / (3 : ℚ) < 2 := by
  have k := sum_le_sum_of_subset_of_nonneg (f := fun z => price P z x - 1/3)
    ha (fun z hz _ => sub_nonneg.mpr (s.third hz))
  have t := sum_le_sum_of_subset_of_nonneg (f := fun z => price P z x)
    (show neighbors M x ⊆ M.centers from filter_subset _ _) (fun _ _ _ => price_nonneg _ _ _)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at k ⊢
  linarith only [s.lt,k,t]

lemma Short.sparse (s : Short P x) (hz : z ∈ neighbors M x)
    (lo : M.IsLowCenter z) (one : M.unitDeg z = 1) (d : 2 ≤ M.centerDeg z) : False := by
  have k := s.bonus {z} (singleton_subset_iff.mpr hz)
  rw [sum_singleton] at k
  have b := (s.low hz lo).1
  simp only [lowSixths,one,d,s.full hz,and_self,↓reduceIte] at b
  have n : (3 : ℚ) ≤ (neighbors M x).card := by exact_mod_cast s.three
  norm_num at b
  linarith


lemma Short.no_large_gap (s : Short P x) (h : IsConcentratedClosedTriple C x i)
    (p : M.load x = 0)
    (clear : ∀ w ∈ M.doubles, M.Y.Adj x w → (C.layerGraph i).Adj x w →
      M.Y.IsClique { u : M.Vert | M.Y.Adj x u ∧ M.Y.Adj w u }) :
    ¬ ∃ A : Finset M.Vert, A.card = 3 ∧
      (∀ w ∈ A, M.IsDoubleVert w ∧ (C.layerGraph i).Adj x w) ∧
      M.Y.IsClique (A : Set M.Vert) := by
  rintro ⟨A,n,k,cl⟩
  obtain ⟨_,priv,low⟩ := concentrated_triple_three_gap_coverage C x i h s.iso p clear A n k cl
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨r,hr,t,ht,ne,rw,tw⟩ := Concentrated.gap_endpoints h s.iso clear (k w hw).1 (k w hw).2
  have pay (z) (hz : z ∈ neighbors M x) (zw : M.Y.Adj z w) : 1 ≤ price P z x := by
    obtain ⟨dz,xz⟩ := center_neighbor hz
    obtain ⟨all,_,ex⟩ := double_triangle_spokes_exclusive_le_four M x z s.iso.1 dz xz A n
      (fun y hy => ⟨(k y hy).1,C.subY _ (k y hy).2⟩) cl ⟨w,hw,zw⟩
    have g : 4 ≤ M.demand z := by
      change 3 ≤ M.demand z at dz
      by_contra! e
      have lo : M.IsLowCenter z := show M.demand z = 3 by omega
      obtain ⟨a,b⟩ := low z hz all lo
      exact s.sparse hz lo a b
    obtain ⟨q,v⟩ := high_price P x z g
    by_cases d : M.demand z ≤ 4
    · have u := whole_halves C s.iso.1 xz A
        (fun y hy => ⟨(k y hy).1,all y hy,.inr ⟨xz.symm,ex d y hy⟩⟩)
      have b : (8:ℚ) ≤ centerHalves C z x := by
        exact_mod_cast (show 8 ≤ centerHalves C z x by omega)
      linarith
    · have u := whole_halves C s.iso.1 xz (A.filter (fun y => M.IsPrivateTo y x))
        (fun y hy => ⟨(k y (mem_filter.mp hy).1).1,all y (mem_filter.mp hy).1,.inl (mem_filter.mp hy).2⟩)
      have b : (6:ℚ) ≤ centerHalves C z x := by
        exact_mod_cast (show 6 ≤ centerHalves C z x by omega)
      linarith only [v (by omega),b]
  have k := s.bonus {r,t} (by simp [insert_subset_iff,hr,ht,neighbors])
  rw [sum_pair ne] at k
  have g : (3:ℚ) ≤ (neighbors M x).card := by exact_mod_cast s.three
  linarith only [k,pay r hr rw,pay t ht tw,g]


noncomputable def cheap (P : PreliminaryClassification C) (x : M.Vert) :=
  (neighbors M x).filter (fun z => price P z x < 1/2)

lemma Short.cheap_card (s : Short P x) : 3 * (neighbors M x).card < 12 + (cheap P x).card := by
  let B := neighbors M x \ cheap P x
  have sub : B ⊆ neighbors M x := sdiff_subset
  have k := s.bonus B sub
  have g : (∑ _z ∈ B, (1/6:ℚ)) ≤ ∑ z ∈ B, (price P z x - 1/3) := by
    apply sum_le_sum
    intro z hz
    have t : ¬price P z x < 1/2 := fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨sub hz,h⟩)
    linarith
  rw [sum_const,nsmul_eq_mul] at g
  have h : B.card + 2 * (neighbors M x).card < 12 := by
    exact_mod_cast (show (B.card:ℚ) + 2 * (neighbors M x).card < 12 by linarith only [k,g])
  have c : B.card + (cheap P x).card = (neighbors M x).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega


lemma Short.poor_clique (s : Short P x) (h : z ∈ cheap P x) :
    M.Y.IsClique { w | M.Y.Adj x w ∧ M.Y.Adj z w } := by
  obtain ⟨hz,q⟩ := mem_filter.mp h
  obtain ⟨lo,l,_⟩ := s.poor hz q
  intro a ha b hb ab
  obtain ⟨xa,za⟩ := ha
  obtain ⟨xb,zb⟩ := hb
  by_contra e
  have u : ¬M.IsUnitVert a := fun t => s.iso.2 a t xa
  have v : ¬M.IsUnitVert b := fun t => s.iso.2 b t xb
  have k := ((attached_leaf_zero_charge_and_low_common_pair M).2 x z a b s.iso.1 lo
    (center_neighbor hz).2 u v ab e xa xb za zb).2
  dsimp only at k
  rcases k with k|⟨_,k,_⟩
  · let N := NFinset M.Y z ∩ M.units
    have hk : (N.erase x).card ≤ 2 := by
      refine (card_le_card ?_).trans k
      intro y hy
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      obtain ⟨zy,t⟩ := mem_inter.mp hy
      have uy : M.IsUnitVert y := (mem_filter.mp t).2
      refine mem_filter.mpr ⟨mem_univ _,?_,.inl ⟨uy,(mem_neighborFinset _ _ _).mp zy⟩⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact u uy
      · exact v uy
      · exact ne rfl
    have := card_le_card (show N ⊆ insert x (N.erase x) from fun y hy => by
      by_cases e : y = x
      · simp [e]
      · exact mem_insert_of_mem (mem_erase.mpr ⟨e,hy⟩))
    have := card_insert_le x (N.erase x)
    change 4 ≤ N.card at l
    omega
  · omega


lemma Short.no_nine (s : Short P x) (K T : Finset M.Vert)
    (k : K.card = 3) (t : T.card = 9) (sub : T ⊆ M.centers)
    (hd : ∀ w ∈ K, M.IsDoubleVert w ∧ M.IsPrivateTo w x)
    (touch : ∀ w ∈ K, ∀ z ∈ T, M.Y.Adj w z) : False := by
  have h := price_nine P x s.iso.1 s.path s.tri s.three K T k t sub hd touch
  rw [s.closed.2.1] at h
  exact s.lt.not_ge (by simpa using h)

lemma Short.no_exterior (s : Short P x) (L : Finset (M.Vert × M.Vert))
    (hd : ∀ p ∈ L, M.IsDoubleVert p.1 ∧ M.IsPrivateTo p.1 x ∧
      M.Y.Adj p.1 p.2 ∧ p.2 ∈ M.centers ∧ ¬ M.Y.Adj x p.2) :
    16 * (neighbors M x).card + 3 * L.card < 96 := by
  have h := price_with_exterior P x s.iso.1 s.path s.tri L hd
  rw [s.closed.2.1,Nat.cast_zero] at h
  exact_mod_cast (show (16:ℚ) * (neighbors M x).card + 3 * L.card < 96 by
    unfold neighbors
    linarith only [s.lt,h])

lemma Short.clear_positive (s : Short P x) (nj : x ∉ C.setJ)
    (k : IsConcentratedClosedTriple C x i) (p : 0 < M.load x)
    (w : M.Vert) (hw : w ∈ M.doubles) (xw : M.Y.Adj x w) (e : (C.layerGraph i).Adj x w) :
    M.Y.IsClique { u : M.Vert | M.Y.Adj x u ∧ M.Y.Adj w u } := by
  obtain ⟨K,hK⟩ := Concentrated.opposite k s.iso
  have n : w ∉ K := by
    intro hk
    have g := (hK.2.1 w).mpr hk
    have a := SimpleGraph.disjoint_left.mp C.layers_disjoint x w
    fin_cases i
    · exact a e g
    · exact a g e
  intro a ha b hb ne
  by_contra h
  obtain ⟨_,priv,t⟩ := (marked_opposite_triangle_coverage C).2 x (1-i) K w a b
    (mem_filter.mpr ⟨mem_univ _,s.iso.1⟩) nj (.inr s.closed) s.three hK hw n xw ne h
    ha.1 hb.1 ha.2 hb.2
  obtain ⟨_,T,card,sub,adj⟩ := t p
  exact s.no_nine K T hK.1 card sub (fun w hw => ⟨(hK.2.2.1 w hw).1,priv w hw⟩) adj


lemma Short.triple_load (s : Short P x) (nj : x ∉ C.setJ)
    (n : (neighbors M x).card = 3)
    (m : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y) : M.load x ≤ 1 := by
  by_contra! p
  by_cases h : ∀ i, ∃ z ∈ M.centers, (C.layerGraph i).Adj x z
  · have := (split_closed_triples_coverage C x s.closed s.iso n h m).1
    omega
  push Not at h
  obtain ⟨i,hi⟩ := h
  have k : IsConcentratedClosedTriple C x (1-i) := by
    refine ⟨s.closed,n,fun z hz => ?_⟩
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    rw [← C.layers_sup,sup_adj] at e
    fin_cases i
    · exact e.resolve_left (hi z hz)
    · exact e.resolve_right (hi z hz)
  have g := (concentrated_triple_load_one_coverage C x (1-i) k s.iso (by omega) m
    (fun w hw e ne => s.clear_positive nj k (by omega) w hw e (by
      rw [← C.layers_sup,sup_adj] at e
      fin_cases i
      · exact e.resolve_left ne
      · exact e.resolve_right ne))).1
  omega

end EarthMoon.OwnerAccounts
