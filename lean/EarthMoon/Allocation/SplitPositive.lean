import EarthMoon.Allocation.FiveOwners

/-!
# Closed split triples of locally minimal positive load

Double spokes have clique neighborhoods in the link. In the layer with two
centers both see all the doubles. A triangle there pays for the owner, so
the layer with just one center must have a triangle instead. We use the
residual contact bound after merging a nonadjacent pair in the other layer.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x a b t v z u w r s : M.Vert} {i j : Fin 2} {A K : Finset M.Vert}

namespace SplitPositive

structure Case (P : PreliminaryClassification C) (x : M.Vert) : Prop where
  s : Short P x
  n : (neighbors M x).card = 3
  m : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y
  g : M.load x = 1

private lemma ne_center (da : DX M x a) (hz : z ∈ neighbors M x) : z ≠ a := by
  have h : 3 ≤ M.demand z := (center_neighbor hz).1
  have d : M.demand a = 2 := da.1
  intro e
  rw [e] at h
  omega

private lemma flip : a ∈ flanks C x z ↔ z ∈ flanks C x a := by
  simp only [flank_mem]
  exact exists_congr fun _ => ⟨Adj.symm,Adj.symm⟩

private lemma Case.kind (h : Case P x) (xa : M.Y.Adj x a) :
    DX M x a ∨ a ∈ neighbors M x := by
  by_cases p : M.demand a = 2
  · exact .inl ⟨p,xa⟩
  have l := ((Owners.bounds M).2.2 a).1
  have u : M.demand a ≠ 1 := fun e => h.s.iso.2 a e xa
  have c : 3 ≤ M.demand a := by omega
  exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,c⟩,xa⟩)

lemma Case.simplicial (h : Case P x) (da : DX M x a) :
    M.Y.IsClique { y | M.Y.Adj x y ∧ M.Y.Adj a y } := by
  intro r hr t ht ne
  by_contra miss
  have := (unit_double_two_mark_deletion M x a r t h.s.iso.1 da.1 da.2 ne miss
    hr.1 ht.1 hr.2 ht.2).1
  have := h.m r hr.1
  have := h.m t ht.1
  have := h.g
  omega

private lemma exchange (C : TwoLayerCompletion M) (x : M.Vert) (A B : Finset M.Vert) :
    (∑ a ∈ A, (flanks C x a ∩ B).card) =
      ∑ b ∈ B, (flanks C x b ∩ A).card := by
  simp only [inter_comm (flanks C x _) _,← filter_mem_eq_inter,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun v _ => if_congr flip rfl rfl

open Owners
private lemma sparse (hx : M.IsUnitVert x) (xz : M.Y.Adj x z) (lo : M.IsLowCenter z)
    (ha : a ∈ outside M x) (hb : b ∈ outside M x)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b) (ne : a ≠ b) (na : ¬ M.Y.Adj a b)
    (A : Finset M.Vert)
    (hA : ∀ u ∈ A, M.IsDoubleVert u ∧ M.Y.Adj x u ∧ M.Y.Adj z u ∧ u ≠ a ∧ u ≠ b) :
    M.unitDeg z = 1 ∨ M.unitDeg z + A.card ≤ 3 := by
  obtain ⟨xa,ua⟩ := out.mp ha
  obtain ⟨xb,ub⟩ := out.mp hb
  obtain ⟨_,k⟩ := (attached_leaf_zero_charge_and_low_common_pair M).2 x z a b hx lo
    xz ua ub ne na xa xb za zb
  rcases k with h|h
  · right
    let U := (NFinset M.Y z ∩ M.units).erase x
    have ux : x ∈ NFinset M.Y z ∩ M.units :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have unit (u) (hu : u ∈ U) : M.IsUnitVert u :=
      (mem_filter.mp (mem_inter.mp (mem_erase.mp hu).2).2).2
    have dis : Disjoint U A := disjoint_left.mpr fun u hu hv =>
      nonunit (hA u hv).1 (unit u hu)
    have bound : (U ∪ A).card ≤ 2 := by
      refine (card_le_card ?_).trans h
      intro u hu
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hu with h|h
      · have au : u ≠ a := fun e => ua (e ▸ unit u h)
        have bu : u ≠ b := fun e => ub (e ▸ unit u h)
        exact ⟨by simp [au,bu,(mem_erase.mp h).1],.inl ⟨unit u h,
          (mem_neighborFinset _ _ _).mp (mem_inter.mp (mem_erase.mp h).2).1⟩⟩
      obtain ⟨d,e,g,au,bu⟩ := hA u h
      exact ⟨by simp [au,bu,e.ne'],.inr ⟨d,g,e⟩⟩
    rw [card_union_of_disjoint dis] at bound
    unfold U at bound
    rw [card_erase_of_mem ux] at bound
    unfold LoadedMinFailure.unitDeg
    omega
  · exact .inl h.2.1

private noncomputable abbrev dbl (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  M.doubles.filter ((C.layerGraph i).Adj x)

private noncomputable abbrev ctr (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  M.centers.filter ((C.layerGraph i).Adj x)

private lemma dmem (ha : a ∈ dbl C x i) : DX M x a :=
  ⟨(mem_filter.mp (mem_filter.mp ha).1).2,C.subY _ (mem_filter.mp ha).2⟩

private lemma cmem (hz : z ∈ ctr C x i) : z ∈ neighbors M x :=
  mem_filter.mpr ⟨(mem_filter.mp hz).1,C.subY _ (mem_filter.mp hz).2⟩

private lemma diff (ne : i ≠ j) (xa : (C.layerGraph i).Adj x a)
    (xa' : (C.layerGraph j).Adj x a) : False := by
  have hd := SimpleGraph.disjoint_left.mp C.layers_disjoint (x := x) (y := a)
  fin_cases i <;> fin_cases j <;> first | exact ne rfl | exact hd xa xa' | exact hd xa' xa

private lemma split_count (C : TwoLayerCompletion M) (x : M.Vert) (A : Finset M.Vert) :
    (A.filter ((C.layerGraph 0).Adj x)).card + (A.filter ((C.layerGraph 1).Adj x)).card =
      (A.filter (M.Y.Adj x)).card := by
  have h : Disjoint (A.filter ((C.layerGraph 0).Adj x)) (A.filter ((C.layerGraph 1).Adj x)) :=
    Finset.disjoint_left.mpr fun i hi hj =>
      SimpleGraph.disjoint_left.mp C.layers_disjoint x i (mem_filter.mp hi).2 (mem_filter.mp hj).2
  rw [← card_union_of_disjoint h,← C.layers_sup,← filter_or]
  congr 1
  ext i
  simp

private lemma Case.split (h : Case P x)
    (both : ∀ i, ∃ z ∈ M.centers, (C.layerGraph i).Adj x z) :
    ∃ i j : Fin 2, i ≠ j ∧ (ctr C x i).card = 1 ∧ (ctr C x j).card = 2 ∧
      (dbl C x i).card + (dbl C x j).card = 7 := by
  have pos (i) : 0 < (ctr C x i).card := by
    obtain ⟨z,hz,e⟩ := both i
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,e⟩⟩
  have n : (ctr C x 0).card + (ctr C x 1).card = 3 := (split_count C x M.centers).trans h.n
  have d : (dbl C x 0).card + (dbl C x 1).card = 7 := by
    refine (split_count C x M.doubles).trans ?_
    have f := PoorPairs.double_count h.s.iso
    rw [h.g,show (M.centers.filter (M.Y.Adj x)).card = 3 from h.n] at f
    omega
  have := pos 0
  have := pos 1
  by_cases e : (ctr C x 0).card = 1
  · exact ⟨0,1,by decide,e,by omega,d⟩
  exact ⟨1,0,by decide,by omega,by omega,by omega⟩

private lemma Case.propagate (h : Case P x) (skip : M.Vert)
    (xa : (C.layerGraph i).Adj x a) (xb : (C.layerGraph i).Adj x b)
    (av : a ≠ skip) (bv : b ≠ skip) (ab : a ≠ b)
    (one : ∀ u ∈ ctr C x i, u ≠ skip → u = a) : M.Y.Adj a b := by
  suffices b = a ∨ M.Y.Adj a b from this.resolve_left ab.symm
  refine Five.walk h.s.closed skip (fun y => y = a ∨ M.Y.Adj a y) ?_ xa xb av bv (.inl rfl)
  intro u t xu xt nu _ ut au
  by_cases e : u = a
  · exact .inr (e ▸ ut)
  by_cases f : t = a
  · exact .inl f
  rcases h.kind (C.subY _ xu) with d|c
  · exact .inr (h.simplicial d ⟨C.subY _ xa,(au.resolve_left e).symm⟩
      ⟨C.subY _ xt,ut⟩ (Ne.symm f))
  exact (e (one u (mem_filter.mpr ⟨(mem_filter.mp c).1,xu⟩) nu)).elim

private lemma Case.single (h : Case P x) (one : ctr C x i = {v}) :
    M.Y.IsClique (dbl C x i : Set M.Vert) ∧ (∀ a ∈ dbl C x i, M.Y.Adj v a) := by
  have hv : v ∈ ctr C x i := by simp [one]
  have nv (u) (hu : u ∈ dbl C x i) := (ne_center (dmem hu) (cmem hv)).symm
  constructor
  · intro a ha b hb ab
    refine h.propagate v (mem_filter.mp ha).2 (mem_filter.mp hb).2 (nv a ha) (nv b hb) ab ?_
    simp [one]
  · intro a ha
    have xv := (mem_filter.mp hv).2
    have xa := (mem_filter.mp ha).2
    exact h.propagate x xv xa xv.ne' xa.ne' (nv a ha).symm (by simp [one])

private lemma Case.pair (h : Case P x) (two : ctr C x j = {z,t}) (zt : z ≠ t) :
    ∀ a ∈ dbl C x j, M.Y.Adj z a := by
  have hz : z ∈ ctr C x j := by simp [two]
  have ht : t ∈ ctr C x j := by simp [two]
  intro a ha
  refine h.propagate t (mem_filter.mp hz).2 (mem_filter.mp ha).2 zt
    (ne_center (dmem ha) (cmem ht)).symm (ne_center (dmem ha) (cmem hz)) ?_
  simp [two]

lemma Case.priv (h : Case P x) (k : K.card = 3)
    (sub : ∀ u ∈ K, DX M x u) (cl : M.Y.IsClique (K : Set M.Vert))
    (a) (ha : a ∈ K) : M.IsPrivateTo a x := by
  intro y dy
  refine ⟨fun ya => ?_,fun e => e.symm ▸ (sub a ha).2.symm⟩
  by_contra ne
  have := ((shared_double_triangle_isolated_units M x h.s.iso.1 K k sub cl).2.2
    y dy ne ⟨a,ha,ya.symm⟩).2.1
  have := h.g
  omega

private lemma Case.tri_price (h : Case P x) (k : K.card = 3)
    (sub : ∀ u ∈ K, DX M x u) (cl : M.Y.IsClique (K : Set M.Vert))
    (hz : z ∈ neighbors M x) (all : ∀ u ∈ K, M.Y.Adj z u) :
    1/2 ≤ price P z x ∧ (4 ≤ M.demand z → 1 ≤ price P z x) := by
  have p := h.priv k sub cl
  have xz := (center_neighbor hz).2
  constructor
  · by_contra! q
    have n := (h.s.poor hz q).2.2 (h.m z xz)
    have := card_le_card (show K ⊆ claims M z x from fun a ha =>
      mem_claims.mpr ⟨all _ ha,(sub _ ha).1,.inl (p _ ha)⟩)
    omega
  · intro d
    have m := (high_price P x z d).1
    have u := whole_halves C h.s.iso.1 xz K
      (fun a ha => ⟨(sub a ha).1,all _ ha,.inl (p _ ha)⟩)
    have b : (8:ℚ) ≤ centerHalves C z x := by
      exact_mod_cast (show 8 ≤ centerHalves C z x by omega)
    linarith

private lemma Case.pay (h : Case P x) (hz : z ∈ neighbors M x)
    (big : 4 ≤ A.card) (sub : ∀ a ∈ A, DX M x a)
    (hr : r ∈ A) (hs : s ∈ A) (rs : r ≠ s) (miss : ¬ M.Y.Adj r s)
    (all : ∀ a ∈ A, M.Y.Adj z a) :
    1/2 ≤ price P z x ∧
    (∀ K ⊆ A, K.card = 3 → M.Y.IsClique (K : Set M.Vert) → 1 ≤ price P z x) := by
  have dr := sub _ hr
  have ds := sub _ hs
  constructor
  · by_contra! q
    exact miss (h.s.poor_clique (mem_filter.mpr ⟨hz,q⟩) ⟨dr.2,all _ hr⟩ ⟨ds.2,all _ hs⟩ rs)
  intro K hk k cl
  by_cases lo : M.IsLowCenter z
  · have m := sparse h.s.iso.1 (center_neighbor hz).2 lo
      (out.mpr ⟨dr.2,nonunit dr.1⟩) (out.mpr ⟨ds.2,nonunit ds.1⟩)
      (all _ hr) (all _ hs) rs miss (A \ {r,s}) (by
        intro u hu
        obtain ⟨e,n⟩ := mem_sdiff.mp hu
        simp only [mem_insert,mem_singleton,not_or] at n
        exact ⟨(sub _ e).1,(sub _ e).2,all _ e,n⟩)
    have le := le_card_sdiff ({r,s} : Finset M.Vert) A
    rw [card_pair rs] at le
    have one : M.unitDeg z = 1 := by
      rcases m with a|a
      · exact a
      have ux : x ∈ NFinset M.Y z ∩ M.units := mem_inter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr (center_neighbor hz).2.symm,mem_filter.mpr ⟨mem_univ _,h.s.iso.1⟩⟩
      have l : 0 < M.unitDeg z := card_pos.mpr ⟨_,ux⟩
      omega
    have b := (h.s.low hz lo).1
    simp only [lowSixths,one,↓reduceIte] at b
    split at b <;> norm_num at b <;> linarith only [b]
  have d : 3 ≤ M.demand z := (center_neighbor hz).1
  change M.demand z ≠ 3 at lo
  exact (h.tri_price k (fun _ e => sub _ (hk e)) cl hz (fun _ e => all _ (hk e))).2 (by omega)

/-- With no triangle in this layer, every double has at least one center
flank, so there can be at most four doubles. -/
private lemma Case.four (h : Case P x) (two : (ctr C x j).card = 2)
    (none : ∀ K ⊆ dbl C x j, K.card = 3 → M.Y.IsClique (K : Set M.Vert) → False) :
    (dbl C x j).card ≤ 4 := by
  have flank (a) (ha : a ∈ dbl C x j) : 1 ≤ (flanks C x a ∩ ctr C x j).card := by
    have da := dmem ha
    have card := (flank_card C x a).trans (full_spoke h.s.closed da.2)
    by_contra! e
    have k : flanks C x a ⊆ dbl C x j := by
      intro b hb
      have xb := (Five.flank_layer (mem_filter.mp ha).2 hb).1
      rcases h.kind (C.subY _ xb) with dx|z
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dx.1⟩,xb⟩
      exact (e.not_ge (card_pos.mpr ⟨b,mem_inter.mpr ⟨hb,
        mem_filter.mpr ⟨(mem_filter.mp z).1,xb⟩⟩⟩)).elim
    have na : a ∉ flanks C x a := fun h => (flank_info h).1.ne rfl
    refine none (insert a (flanks C x a)) (insert_subset_iff.mpr ⟨ha,k⟩)
      (by rw [card_insert_of_notMem na,card]) ?_
    intro b hb u hu ne
    rcases mem_insert.mp hb with rfl|hb
    · exact (flank_info ((mem_insert.mp hu).resolve_left ne.symm)).1
    rcases mem_insert.mp hu with rfl|hu
    · exact (flank_info hb).1.symm
    exact h.simplicial da ⟨(dmem (k hb)).2,(flank_info hb).1⟩
      ⟨(dmem (k hu)).2,(flank_info hu).1⟩ ne
  have f := sum_le_sum flank
  rw [sum_const,smul_eq_mul,mul_one,exchange] at f
  have le := sum_le_sum (s := ctr C x j)
    (fun z _ => (card_le_card (show flanks C x z ∩ dbl C x j ⊆ flanks C x z from
      inter_subset_left)).trans ((flank_card C x z).le.trans (spoke_bound C x z)))
  rw [sum_const,smul_eq_mul,two] at le
  exact le_trans f le

/-- The owner and its neighbors leave enough vertices for the residual
triangle estimate. -/
private lemma Case.large (h : Case P x) : 12 ≤ M.verts.card := by
  have hl := (unit_deficit_identity M).2 C |>.1
  have hc : (M.centers.card : ℤ) ≤ C.centerBudget := by
    unfold TwoLayerCompletion.centerBudget
    calc
      _ = ∑ _ ∈ M.centers, (1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun z hz => by
        have h : 3 ≤ M.demand z := (mem_filter.mp hz).2
        omega
  have := card_filter_le M.centers (M.Y.Adj x)
  have := (bounds M).2.1
  have dis : Disjoint (outside M x) M.units := Finset.disjoint_left.mpr fun _ h k =>
    (out.mp h).2 (mem_filter.mp k).2
  have le := card_le_univ (outside M x ∪ M.units)
  rw [card_union_of_disjoint dis, Fintype.card_coe] at le
  have n : (M.centers.filter (M.Y.Adj x)).card = 3 := h.n
  have y : outside M x = M.Y.neighborFinset x := by
    ext u
    rw [out,mem_neighborFinset]
    exact ⟨And.left,fun e => ⟨e,fun g => h.s.iso.2 u g e⟩⟩
  rw [y,card_neighborFinset_eq_degree,←card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] at le
  change deg M.Y x + M.units.card ≤ M.verts.card at le
  have := h.g
  have d : M.demand x = 1 := h.s.iso.1
  unfold LoadedMinFailure.demand at d
  omega

omit [Fintype V] in
private lemma degSet (G : SimpleGraph V) (s : Finset V) (x : {v // v ∈ s}) :
    deg (G.induce (s : Set V)) x = (s.filter (G.Adj x.val)).card := by
  classical
  let e : (G.induce (s : Set V)).neighborSet x ≃ {u : V // u ∈ s.filter (G.Adj x.val)} :=
    { toFun := fun y => ⟨y.val.val,Finset.mem_filter.mpr ⟨y.val.property,y.property⟩⟩
      invFun := fun y => ⟨⟨y.val,(Finset.mem_filter.mp y.property).1⟩,
          (Finset.mem_filter.mp y.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [deg, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma hand (G : SimpleGraph V) :
    ∑ u, deg G u = 2 * numEdges G := by
  classical
  simp only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    ← edgeFinset_card, sum_degrees_eq_twice_card_edges]

private lemma doubleEdges (G : SimpleGraph V) (s : Finset V) :
    2 * inducedEdges G s = ∑ v ∈ s, (s.filter (G.Adj v)).card := by
  classical
  change 2 * numEdges (G.induce (s : Set V)) = _
  rw [← hand,
    Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl (fun x _ => degSet G s x)

open TripleMarks in
lemma Case.restrict (h : Case P x)
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (rs : r ≠ s) (miss : ¬ M.Y.Adj r s)
    (E : Finset M.Vert) (ex : x ∈ E) (ec : 2 ≤ E.card)
    (cl : M.Y.IsClique (E : Set M.Vert))
    (edges : ∀ i ∈ E, M.Y.Adj r i ∧ M.Y.Adj s i) :
    ∃ R : ProperChargedRestriction M,
      (∀ i, i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ r ∧ i ≠ s) ∧
      9 ≤ R.fVerts.card ∧ R.H ≤ 17 - E.card ∧
      (∀ i : R.FVert, i.val ∉ E → M.load i.val + (({r,s} : Finset _).filter (M.Y.Adj i.val)).card ≤ R.charge i) ∧
      ∀ i : R.FVert, R.cDemand i = M.demand i.val -
        (if M.Y.Adj x i.val then 1 else 0) - if i.val ∈ E then 1 else 0 := by
  obtain ⟨R,A,mem,off,q,_,d,h12,_,le⟩ :=
    markedCore M {r,s} E (by simp) (by simp [rs])
      (mergeFail M r s E rs miss edges cl) (fun i hi => ⟨r,by simp,(edges _ hi).1.symm⟩)
  rw [card_pair rs,sum_pair rs] at le
  have xa : x ∈ A := by
    by_contra e
    let i : R.FVert := ⟨x,(mem x).mpr ⟨by simp [xr.ne,xs.ne],e⟩⟩
    have hi : 1 ≤ R.cDemand i := R.pos_demands i
    rw [d i,ite_eq_left (show i.val ∈ E from ex),show M.demand i.val = 1 from h.s.iso.1] at hi
    omega
  have hp := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
    A ⟨x,xa⟩ (by simpa only [Fintype.card_coe] using
      card_lt_univ_of_notMem (show r ∉ A from fun h => off r h (by simp)))
  unfold excessCapK at hp
  have sub : E \ A ⊆ R.fVerts.filter (· ∈ E) := by
    intro i hi
    obtain ⟨e,u⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨(mem i).mpr ⟨by simp [(edges i e).1.ne',(edges i e).2.ne'],u⟩,e⟩
  have bound := card_le_card sub
  have := le_card_sdiff A E
  have := h.m r xr
  have := h.m s xs
  have := h.g
  have sm : A.card ≤ 1 := by
    by_contra! n
    have ka : A.card = 2 := by omega
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (A.erase x).card by rw [card_erase_of_mem xa,ka]; decide)
    obtain ⟨tx,ta⟩ := mem_erase.mp ht
    have eq : A = {x,t} := (eq_of_subset_of_card_le
      (insert_subset xa (singleton_subset_iff.mpr ta)) (by rw [card_pair tx.symm,ka])).symm
    have ed := doubleEdges M.Y ({x,t} : Finset M.Vert)
    have pos := ((Owners.bounds M).2.2 t).1
    have kt : 10 ≤ M.potential A := by
      rw [eq,LoadedMinFailure.potential,card_pair tx.symm,sum_pair tx.symm]
      have hx : M.demand x = 1 := h.s.iso.1
      by_cases xt : M.Y.Adj x t
      · have nt : M.demand t ≠ 1 := fun e => h.s.iso.2 _ e xt
        simp [tx.symm,card_filter,-sum_boole,xt,xt.symm] at ed
        omega
      · simp [tx.symm,card_filter,-sum_boole,xt,mt Adj.symm xt] at ed
        omega
    omega
  have ha : A = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr xa)
    (by rw [card_singleton]; omega) |>.symm
  subst A
  have mm (i) : i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ r ∧ i ≠ s := by
    simp only [mem,mem_insert,mem_singleton]
    tauto
  have large := h.large
  have hcard : 9 ≤ R.fVerts.card := by
    have eq : R.fVerts = univ \ {x,r,s} := by ext; simp [mm]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe,
      card_insert_of_notMem (by simp [xr.ne,xs.ne]),card_pair rs]
    omega
  refine ⟨R,mm,hcard,?_,?_,?_⟩
  · simp only [card_singleton] at *
    omega
  · intro i hi
    rw [q,TripleMarks.markedQ,ite_eq_right hi]
    omega
  · intro i
    rw [d,filter_singleton,adj_comm (u := i.val) (v := x)]
    split <;> simp

private lemma Case.few (h : Case P x) (k : K.card = 3)
    (sub : ∀ i ∈ K, DX M x i) (cl : M.Y.IsClique (K : Set M.Vert))
    {E : Finset M.Vert} (ex : x ∈ E) (ec : E.card = 3)
    (R : ProperChargedRestriction M) (U : Finset R.FVert)
    (m : K ⊆ R.fVerts) (um : ∀ i : R.FVert, i ∈ U ↔ i.val ∈ K)
    (nx : x ∉ R.fVerts)
    (d : ∀ i : R.FVert, R.cDemand i = M.demand i.val -
        (if M.Y.Adj x i.val then 1 else 0) - if i.val ∈ E then 1 else 0) :
    Nat.card {w : R.FVert // w ∉ U ∧ R.IsCUnit w ∧ ∀ i ∈ U, R.F.Adj w i} ≤ 2 := by
  let W := {w : R.FVert // w ∉ U ∧ R.IsCUnit w ∧ ∀ i ∈ U, R.F.Adj w i}
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by omega)
  have outside (w : W) : w.val.val ∈ E.erase x := by
    let v := w.val.val
    have nv : v ∉ K := fun h => w.property.1 ((um _).mpr h)
    have vx : v ≠ x := fun e => nx (e ▸ show v ∈ R.fVerts from w.val.property)
    have vi : M.Y.Adj v i := w.property.2.2 ⟨i,m hi⟩ ((um _).mpr hi)
    refine mem_erase.mpr ⟨vx,?_⟩
    by_contra e
    have eq := (d _).symm.trans (show R.cDemand w.val = 1 from w.property.2.1)
    rw [ite_eq_right e] at eq
    change M.demand v - (if M.Y.Adj x v then 1 else 0) - 0 = 1 at eq
    by_cases xv : M.Y.Adj x v
    · rw [ite_eq_left xv] at eq
      exact no_touch h.s.iso.1 k sub cl ⟨show M.demand v = 2 by omega,xv⟩ nv i hi vi
    rw [ite_eq_right xv] at eq
    exact vx ((h.priv k sub cl i hi v (show M.demand v = 1 by omega)).mp vi.symm)
  let f : W → ↥(E.erase x) := fun w => ⟨w.val.val,outside w⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun u : ↥(E.erase x) => u.val) e))
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,card_erase_of_mem ex,ec] at le
  rw [Nat.card_eq_fintype_card]
  exact le

/-- Each exterior center contributes for all its private contacts.
The direct neighbors supply three half-offers independently. -/
private lemma Case.exterior (h : Case P x) (k : K.card = 3)
    (sub : ∀ i ∈ K, DX M x i) (cl : M.Y.IsClique (K : Set M.Vert))
    (half : ∀ z ∈ neighbors M x, 1/2 ≤ price P z x)
    (ext : ∀ i ∈ K, ∃ T : Finset M.Vert, T.card = 4 ∧
      ∀ z ∈ T, M.IsCenterVert z ∧ ¬ M.Y.Adj x z ∧ M.Y.Adj i z) : False := by
  choose! T n p using ext
  let B := M.centers \ neighbors M x
  have each (z) (hz : z ∈ B) : ((K.filter (fun i => z ∈ T i)).card : ℚ) / 16 ≤ price P z x := by
    have miss : ¬ M.Y.Adj x z := fun e => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,e⟩)
    apply price_exterior P x h.s.tri z miss
    intro i hi
    obtain ⟨hi,u⟩ := mem_filter.mp hi
    exact ⟨(sub _ hi).1,h.priv k sub cl i hi,(p _ hi _ u).2.2⟩
  have count : (∑ z ∈ B, (K.filter (fun i => z ∈ T i)).card) = 12 := by
    simp only [card_filter]
    rw [sum_comm]
    have eq (i) (hi : i ∈ K) : (∑ z ∈ B, if z ∈ T i then 1 else 0) = (4:ℕ) := by
      rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr _,n _ hi]
      · rfl
      intro z hz
      obtain ⟨d,e,_⟩ := p i hi z hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,d⟩,fun l => e (mem_filter.mp l).2⟩
    rw [sum_congr rfl eq,sum_const,smul_eq_mul,k]
  have pay := sum_le_sum each
  simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,count] at pay
  have direct := sum_le_sum half
  rw [sum_const,nsmul_eq_mul,h.n] at direct
  have lt := h.s.lt
  rw [← sum_sdiff (show neighbors M x ⊆ M.centers from filter_subset ..)] at lt
  change (∑ z ∈ B, price P z x) + _ < 2 at lt
  linarith only [lt,pay,direct]

private lemma Case.small (h : Case P x) (half : ∀ z ∈ neighbors M x, 1/2 ≤ price P z x)
    (hz : z ∈ neighbors M x) : price P z x < 1 := by
  have n := h.s.bonus (neighbors M x) (Subset.refl _)
  rw [← add_sum_erase _ _ hz,h.n] at n
  have le := sum_le_sum (s := (neighbors M x).erase z) (fun w hw =>
    show 1/6 ≤ price P w x - 1/3 by linarith only [half w (mem_erase.mp hw).2])
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hz,h.n] at le
  norm_num at le n
  linarith only [le,n]

set_option maxHeartbeats 600000 in
private lemma Case.residual (h : Case P x) (k : K.card = 3)
    (sub : ∀ i ∈ K, DX M x i) (cl : M.Y.IsClique (K : Set M.Vert))
    (hv : v ∈ neighbors M x) (all : ∀ i ∈ K, M.Y.Adj v i)
    (half : ∀ z ∈ neighbors M x, 1/2 ≤ price P z x)
    (E : Finset M.Vert) (ex : x ∈ E) (ec : E.card = 3)
    (ne : ∀ i ∈ K, i ∉ E)
    (R : ProperChargedRestriction M)
    (nx : x ∉ R.fVerts) (m : K ⊆ R.fVerts) (mv : v ∈ R.fVerts)
    (size : 9 ≤ R.fVerts.card) (hh : R.H ≤ 14)
    (q : ∀ i : R.FVert, i.val ∉ E → M.load i.val ≤ R.charge i)
    (d : ∀ i : R.FVert, R.cDemand i = M.demand i.val -
        (if M.Y.Adj x i.val then 1 else 0) - if i.val ∈ E then 1 else 0) : False := by
  obtain ⟨U,cu,tri,um⟩ := lift_triangle R k cl m
  have units (i) (hi : i ∈ U) : R.IsCUnit i ∧ 1 ≤ R.charge i := by
    have hi' := (um i).mp hi
    obtain ⟨di,xi⟩ := sub i.val hi'
    constructor
    · unfold ProperChargedRestriction.IsCUnit
      rw [d,ite_eq_left xi,ite_eq_right (ne i.val hi'),show M.demand i.val = 2 from di]
      decide
    · exact h.g ▸ le_trans (h.m _ xi) (q i (ne i.val hi'))
  have few := h.few k sub cl ex ec R U m um nx d
  let w : R.FVert := ⟨v,mv⟩
  have nw : w ∉ U := fun l => ne_center (sub _ ((um _).mp l)) hv rfl
  rcases TripleMarks.Floor.Triangle.residualContacts (R := R) (U := U)
      size hh cu units tri few nw with ⟨_,le⟩|lists
  · have e : U.filter (R.F.Adj w) = U :=
      filter_true_of_mem (fun i hi => all i.val ((um i).mp hi))
    rw [e,cu,d,ite_eq_left (show M.Y.Adj x w.val from (center_neighbor hv).2)] at le
    have b : 4 ≤ M.demand w.val := by split at le <;> omega
    exact (h.small half hv).not_ge ((h.tri_price k sub cl hv all).2 b)
  apply h.exterior k sub cl half
  intro j hj
  let i : R.FVert := ⟨j,m hj⟩
  obtain ⟨A,T,_,_,inside,n,ss,_,big⟩ := lists i ((um i).mpr hj)
  refine ⟨T.image Subtype.val,(card_image_of_injective _ Subtype.val_injective).trans n,?_⟩
  intro a ha
  obtain ⟨a,hat,rfl⟩ := mem_image.mp ha
  have b := big a hat
  rw [d] at b
  have ja : M.Y.Adj j a.val := (inside a (ss hat)).2
  have ca : 3 ≤ M.demand a.val := by split_ifs at b <;> omega
  refine ⟨ca,fun xa => ?_,ja⟩
  have ma : a.val ∈ neighbors M x := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ca⟩,xa⟩
  have na : a.val ∉ K := fun l => ne_center (sub _ l) ma rfl
  have ea := ((shared_double_triangle_isolated_units M x h.s.iso.1 K k sub cl).1
    a.val na xa ⟨j,hj,ja.symm⟩).2
  rw [ite_eq_left xa] at b
  have high : 4 ≤ M.demand a.val := by split at b <;> omega
  exact (h.small half ma).not_ge ((h.tri_price k sub cl ma ea).2 high)

set_option maxHeartbeats 700000 in
private lemma Case.impossible (h : Case P x)
    (both : ∀ i, ∃ z ∈ M.centers, (C.layerGraph i).Adj x z) : False := by
  obtain ⟨i,j,ne,one,two,sum⟩ := h.split both
  obtain ⟨v,hv⟩ := card_eq_one.mp one
  obtain ⟨z,t,zt,pair⟩ := card_eq_two.mp two
  have iv : v ∈ ctr C x i := by simp [hv]
  have jz : z ∈ ctr C x j := by simp [pair]
  have jt : t ∈ ctr C x j := by simp [pair]
  have mz := cmem jz
  have mt := cmem jt
  have mv := cmem iv
  have vz : v ≠ z := by
    rintro rfl
    exact diff ne (mem_filter.mp iv).2 (mem_filter.mp jz).2
  have vt : v ≠ t := by
    rintro rfl
    exact diff ne (mem_filter.mp iv).2 (mem_filter.mp jt).2
  obtain ⟨cl,all⟩ := h.single hv
  have az := h.pair pair zt
  have at' := h.pair (pair.trans (pair_comm z t)) zt.symm
  have sub (i) : ∀ a ∈ dbl C x i, DX M x a := fun _ e => dmem e
  have le := unit_double_neighbors_clique_le_three M x h.s.iso.1 _ (sub i) cl
  have big : 4 ≤ (dbl C x j).card := by omega
  obtain ⟨r,hr,s,hs,rs,miss⟩ : ∃ r ∈ dbl C x j, ∃ s ∈ dbl C x j, r ≠ s ∧ ¬ M.Y.Adj r s := by
    by_contra! hy
    have le' := unit_double_neighbors_clique_le_three M x h.s.iso.1 _ (sub j)
      (fun a ha b hb => hy a ha b hb)
    omega
  have pz := h.pay mz big (sub j) hr hs rs miss az
  have pt := h.pay mt big (sub j) hr hs rs miss at'
  have four : (dbl C x j).card ≤ 4 := by
    apply h.four two
    intro K hk k ck
    have b := h.s.bonus {z,t} (by simp [insert_subset_iff,mz,mt])
    rw [h.n,sum_pair zt] at b
    linarith only [b,pz.2 K hk k ck,pt.2 K hk k ck]
  have k : (dbl C x i).card = 3 := by omega
  have half (u) (hu : u ∈ neighbors M x) : 1/2 ≤ price P u x := by
    have eq : ({v,z,t} : Finset M.Vert) = neighbors M x := by
      refine eq_of_subset_of_card_le (by simp [insert_subset_iff,mv,mz,mt]) ?_
      rw [h.n,card_insert_of_notMem (by simp [vz,vt]),card_pair zt]
    rw [← eq,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact (h.tri_price k (sub i) cl mv all).1
    · exact pz.1
    · exact pt.1
  have xr := (dmem hr).2
  have xs := (dmem hs).2
  have xz := (center_neighbor mz).2
  have xt := (center_neighbor mt).2
  have adj := h.simplicial (dmem hr) ⟨xz,(az _ hr).symm⟩ ⟨xt,(at' _ hr).symm⟩ zt
  let E : Finset M.Vert := {x,z,t}
  have ex : x ∈ E := by simp [E]
  have ec : E.card = 3 := by
    unfold E
    rw [card_insert_of_notMem (by simp [xz.ne,xt.ne]),card_pair zt]
  have c : M.Y.IsClique (E : Set M.Vert) := by
    intro a ha b hb ab
    simp only [E,mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | exact (ab rfl).elim | assumption | exact adj.symm | exact xz.symm | exact xt.symm
  obtain ⟨R,mem,size,hh,q,d⟩ := h.restrict xr xs rs miss E ex (by omega) c (by
    intro a ha
    simp only [E,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨xr.symm,xs.symm⟩
    · exact ⟨(az _ hr).symm,(az _ hs).symm⟩
    · exact ⟨(at' _ hr).symm,(at' _ hs).symm⟩)
  have sep (u) (hu : u ∈ dbl C x i) (b) (hb : b ∈ dbl C x j) : u ≠ b := by
    rintro rfl
    exact diff ne (mem_filter.mp hu).2 (mem_filter.mp hb).2
  refine h.residual k (sub i) cl mv all half E ex ec ?_ R
    (fun e => ((mem x).mp e).1 rfl) ?_ ?_ size (by omega)
    (fun i hi => le_trans (Nat.le_add_right _ _) (q i hi)) d
  · intro u hu
    have du := dmem hu
    simp [E,du.2.ne',(ne_center du mz).symm,(ne_center du mt).symm]
  · intro u hu
    exact (mem u).mpr ⟨(dmem hu).2.ne',sep _ hu r hr,sep _ hu s hs⟩
  · exact (mem v).mpr ⟨(center_neighbor mv).2.ne',ne_center (dmem hr) mv,ne_center (dmem hs) mv⟩

end SplitPositive

lemma Short.three_split_pos (s : Short P x) (n : (neighbors M x).card = 3)
    (m : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y) (g : M.load x = 1)
    (both : ∀ i, ∃ z ∈ M.centers, (C.layerGraph i).Adj x z) : False :=
  SplitPositive.Case.impossible ⟨s,n,m,g⟩ both

end EarthMoon.OwnerAccounts
