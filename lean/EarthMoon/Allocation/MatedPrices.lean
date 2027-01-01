import EarthMoon.Allocation.TriangleLists
import EarthMoon.Allocation.SplitAndOpenTriples

/-!
# Prices for mated closed owners

After deleting the mate interval, each layer is connected in the original
link. With no double triangle, local simplicity and the private double pairs
force either one large payment or two half offers. In the charged triangle
case the two-mark residual graph supplies the missing contacts.
-/

namespace EarthMoon.OwnerAccounts

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}

namespace Mates

open EarthMoon.Owners EarthMoon.TwoLayerCompletion EarthMoon.TriangleSides

variable {x y : M.Vert}

private def away (C : TwoLayerCompletion M) (x y v : M.Vert) :=
  v ≠ y ∧ y ∉ flanks C x v

private lemma full (hc : C.IsClosedUnit x) {v : M.Vert} (h : M.Y.Adj x v) :
    C.spokeOrigFaces x v = 2 := by
  have eq : flanks C x v = link C x v univ := by
    ext w
    simp only [flank_mem,link,mem_filter,mem_univ,true_and]
  rw [← flank_card,eq,full_link C x hc.2.1 v h]

private lemma move (hc : C.IsClosedUnit x) (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart)
    (hd : d ∈ spokes C ℓ x) :
    (C.tri ℓ).map.rot d ∈ spokes C ℓ x ∧
      (C.origLink ℓ x).Adj d.snd ((C.tri ℓ).map.rot d).snd := by
  have hs := (rotStep C hc ℓ d hd).1
  have h := (mem_filter.mp ((fullOrder C hc ℓ).1.symm ▸ hs :
    (C.tri ℓ).map.rot d ∈ corners C ℓ x)).2
  have m := face_link C ℓ _ h.2
  rw [h.1] at m
  have e : (C.facePerm ℓ ((C.tri ℓ).map.rot d)).snd = d.snd := by
    change (C.facePerm ℓ (C.facePerm ℓ d.symm)).snd = d.symm.fst
    have r := (C.tri ℓ).map.rot_fst (C.facePerm ℓ (C.facePerm ℓ d.symm)).symm
    change (C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d.symm))).fst =
      (C.facePerm ℓ (C.facePerm ℓ d.symm)).snd at r
    rw [show C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d.symm)) = d.symm from
      (C.tri ℓ).facePerm_cubed _] at r
    exact r.symm
  rw [e] at m
  exact ⟨hs,m.symm⟩

/-- Exit from a connected piece of the order after omitting a mate and
    its two neighbors. The only possible forward exit is two steps before y. -/
private lemma exit_before (hc : C.IsClosedUnit x) (ℓ : Fin 2)
    (f : M.Vert → Prop)
    (step : ∀ a b, away C x y a → away C x y b → (C.origLink ℓ x).Adj a b → f a → f b)
    {a b : M.Vert} (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (aa : away C x y a) (fa : f a) (nb : ¬ f b) :
    ∃ d ∈ spokes C ℓ x, f d.snd ∧
      ((C.tri ℓ).map.rot ((C.tri ℓ).map.rot d)).snd = y := by
  classical
  let R := (C.tri ℓ).map.rot
  let T := (spokes C ℓ x).filter fun d => away C x y d.snd ∧ f d.snd
  obtain ⟨d,hd,n⟩ : ∃ d ∈ T, R d ∉ T := by
    by_contra! h
    let d : (C.tri ℓ).graph.Dart := ⟨(x,a),C.layer_le_tri ℓ ha⟩
    let e : (C.tri ℓ).graph.Dart := ⟨(x,b),C.layer_le_tri ℓ hb⟩
    have orbit (n : ℕ) : (R ^ n) d ∈ T := by
      induction n with
      | zero => exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,ha⟩,aa,fa⟩
      | succ n ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact h _ ih
    obtain ⟨n,hn⟩ := ((C.tri ℓ).map.rot_single_cycle d e rfl).exists_nat_pow_eq
    have hh := orbit n
    rw [show (R ^ n) d = e from hn] at hh
    exact nb (mem_filter.mp hh).2.2
  obtain ⟨hs,u,v⟩ := mem_filter.mp hd
  obtain ⟨h1,g⟩ := move hc ℓ d hs
  obtain ⟨h2,j⟩ := move hc ℓ _ h1
  have na : ¬ away C x y (R d).snd :=
    fun h => n (mem_filter.mpr ⟨h1,h,step _ _ u h g v⟩)
  have ne : (R d).snd ≠ y := fun e => u.2
    (e ▸ (flank_mem C x _ _).mpr ⟨ℓ,g⟩)
  have hit : y ∈ flanks C x (R d).snd := by_contra fun h => na ⟨ne,h⟩
  have size := spoke_bound C x (R d).snd
  have h : ({d.snd,y} : Finset M.Vert) ⊆ flanks C x (R d).snd :=
    insert_subset ((flank_mem _ _ _ _).mpr ⟨ℓ,g.symm⟩) (singleton_subset_iff.mpr hit)
  have e : ({d.snd,y} : Finset M.Vert) = flanks C x (R d).snd :=
    eq_of_subset_of_card_le h (by rw [flank_card,card_pair u.1]; exact size)
  have ex : (R (R d)).snd ∈ ({d.snd,y} : Finset M.Vert) :=
    e.symm ▸ (flank_mem _ _ _ _).mpr ⟨ℓ,j⟩
  have nd : (R (R d)).snd ≠ d.snd := by
    have m := neOpp C ℓ (R d)
    change (C.facePerm ℓ (R d)).snd ≠ (R (R d)).snd at m
    have r := (C.tri ℓ).map.rot_fst (C.facePerm ℓ (R d)).symm
    change (C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d.symm))).fst =
      (C.facePerm ℓ (R d)).snd at r
    rw [show C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d.symm)) = d.symm from
      (C.tri ℓ).facePerm_cubed _] at r
    exact fun k => m (r.symm.trans k.symm)
  exact ⟨d,hs,v,mem_singleton.mp ((mem_insert.mp ex).resolve_left nd)⟩

private lemma connected (hc : C.IsClosedUnit x) (ℓ : Fin 2)
    (f : M.Vert → Prop)
    (step : ∀ a b, away C x y a → away C x y b → (C.origLink ℓ x).Adj a b → f a → f b)
    {a b : M.Vert} (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (aa : away C x y a) (ab : away C x y b) (fa : f a) : f b := by
  by_contra nb
  obtain ⟨d,hd,h,e⟩ := exit_before hc ℓ f step ha hb aa fa nb
  obtain ⟨d',hd',h',e'⟩ := exit_before hc ℓ (fun v => ¬ f v)
    (fun a b ma mb g => mt (step b a mb ma g.symm)) hb ha ab nb (not_not.mpr fa)
  have eq : d = d' := by
    apply (C.tri ℓ).map.rot.injective
    apply (C.tri ℓ).map.rot.injective
    apply Dart.ext
    refine Prod.ext ?_ (e.trans e'.symm)
    simp only [(C.tri ℓ).map.rot_fst]
    exact (mem_filter.mp hd).2.1.trans (mem_filter.mp hd').2.1.symm
  exact h' (eq ▸ h)


private def simplex (M : LoadedMinFailure D) (x v : M.Vert) : Prop :=
  M.Y.IsClique {w | w ∈ outside M x ∧ M.Y.Adj v w}

private def free (M : LoadedMinFailure D) (x : M.Vert) : Prop :=
  ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert)

variable {a b z : M.Vert}

private lemma ok_sub (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (ha : away C x y a) (xa : M.Y.Adj x a) : a ∈ outside M x :=
  out.mpr ⟨xa,fun u => ha.1 (unitUnique hx u hy xa xy)⟩

private lemma dbl_away (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (da : M.IsDoubleVert a) (xa : M.Y.Adj x a) : away C x y a := by
  refine ⟨fun e => nonunit da (e.symm ▸ hy),fun h => ?_⟩
  obtain ⟨ℓ,k⟩ := (flank_mem C x a y).mp h
  exact ((short_clique_boundary M).2 x y hx hy xy).1 a da ⟨xa,(turn_corner C ℓ x a y k).1.symm⟩

private lemma mem_d (M : LoadedMinFailure D) (x a : M.Vert) :
    a ∈ M.doubles.filter (M.Y.Adj x) ↔ M.IsDoubleVert a ∧ M.Y.Adj x a := by
  simp [LoadedMinFailure.doubles]

private lemma mem_z (M : LoadedMinFailure D) (x a : M.Vert) :
    a ∈ M.centers.filter (M.Y.Adj x) ↔ M.IsCenterVert a ∧ M.Y.Adj x a := by
  simp [LoadedMinFailure.centers]

private lemma classify (ha : a ∈ outside M x) :
    M.IsDoubleVert a ∨ M.IsCenterVert a := by
  have := ((bounds M).2.2 a).1
  have h := (out.mp ha).2
  unfold LoadedMinFailure.IsUnitVert at h
  unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.IsCenterVert
  omega

private lemma nonsimple_center (hm : M.IsMatedUnit x) (ha : a ∈ outside M x)
    (h : ¬ simplex M x a) : a ∈ M.centers.filter (M.Y.Adj x) := by
  obtain ⟨xa,_⟩ := out.mp ha
  refine (mem_z ..).mpr ⟨(classify ha).resolve_left ?_,xa⟩
  intro da
  exact h fun _ hb _ hc n => commonClique hm da xa
    ⟨(out.mp hb.1).1,hb.2⟩ ⟨(out.mp hc.1).1,hc.2⟩ n

private lemma edge {ℓ : Fin 2} (h : (C.origLink ℓ x).Adj a b) :
    M.Y.Adj x a ∧ M.Y.Adj x b ∧ M.Y.Adj a b := by
  have t := turn_corner C ℓ x a b h
  exact ⟨(turn_corner C ℓ x b a h.symm).2.2.1.symm,t.2.2.1.symm,t.1⟩

private lemma double_count (hx : M.IsUnitVert x) (hy : M.IsUnitVert y)
    (xy : M.Y.Adj x y) (h0 : M.load x = 0) :
    10 ≤ (M.doubles.filter (M.Y.Adj x)).card + (M.centers.filter (M.Y.Adj x)).card := by
  have sub : univ.filter (M.Y.Adj x) ⊆ insert y
      (M.doubles.filter (M.Y.Adj x) ∪ M.centers.filter (M.Y.Adj x)) := by
    intro v hv
    have xv := (mem_filter.mp hv).2
    by_cases u : M.IsUnitVert v
    · exact mem_insert.mpr (.inl (unitUnique hx u hy xv xy))
    rcases classify (out.mpr ⟨xv,u⟩) with d|c
    · exact mem_insert_of_mem (mem_union_left _ ((mem_d ..).mpr ⟨d,xv⟩))
    · exact mem_insert_of_mem (mem_union_right _ ((mem_z ..).mpr ⟨c,xv⟩))
  have h := (card_le_card sub).trans (card_insert_le ..)
  have k := card_union_le (M.doubles.filter (M.Y.Adj x)) (M.centers.filter (M.Y.Adj x))
  rw [degAll] at h
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
  omega

private lemma big_layer (C : TwoLayerCompletion M) (h : 5 ≤ (M.doubles.filter (M.Y.Adj x)).card) :
    ∃ ℓ, 3 ≤ (M.doubles.filter ((C.layerGraph ℓ).Adj x)).card := by
  have sb : M.doubles.filter (M.Y.Adj x) ⊆ M.doubles.filter ((C.layerGraph 0).Adj x) ∪
      M.doubles.filter ((C.layerGraph 1).Adj x) := by
    intro a ha
    obtain ⟨d,xa⟩ := mem_filter.mp ha
    rw [← C.layers_sup,sup_adj] at xa
    exact mem_union.mpr (xa.imp (fun h => mem_filter.mpr ⟨d,h⟩) (fun h => mem_filter.mpr ⟨d,h⟩))
  have := (card_le_card sb).trans (card_union_le ..)
  by_contra! n
  have := n 0
  have := n 1
  omega

private lemma nonclique (nf : free M x) (C : TwoLayerCompletion M) (ℓ : Fin 2)
    (h : 3 ≤ (M.doubles.filter ((C.layerGraph ℓ).Adj x)).card) :
    ∃ a b, M.IsDoubleVert a ∧ M.IsDoubleVert b ∧ (C.layerGraph ℓ).Adj x a ∧
      (C.layerGraph ℓ).Adj x b ∧ a ≠ b ∧ ¬ M.Y.Adj a b := by
  by_contra! n
  obtain ⟨K,s,k⟩ := exists_subset_card_eq h
  have d (a) (ha : a ∈ K) : M.IsDoubleVert a ∧ (C.layerGraph ℓ).Adj x a :=
    ⟨(mem_filter.mp (mem_filter.mp (s ha)).1).2,(mem_filter.mp (s ha)).2⟩
  refine nf ⟨K,k,fun a ha => ⟨(d a ha).1,subY C ℓ (d a ha).2⟩,?_⟩
  intro a ha b hb
  exact n a b (d a ha).1 (d b hb).1 (d a ha).2 (d b hb).2

private lemma rich_layer (hc : C.IsClosedUnit x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (nf : free M x) (ℓ : Fin 2) (h : 3 ≤ (M.doubles.filter ((C.layerGraph ℓ).Adj x)).card) :
    ∃ z, (C.layerGraph ℓ).Adj x z ∧ away C x y z ∧ ¬ simplex M x z := by
  obtain ⟨a,b,da,db,xa,xb,ne,nab⟩ := nonclique nf C ℓ h
  by_contra! n
  have ax := subY C ℓ xa
  have k := connected hc ℓ (fun v => v = a ∨ M.Y.Adj v a) (y := y)
    (by
      intro u v hu hv e p
      obtain ⟨xu,xv,uv⟩ := edge e
      have ul : (C.layerGraph ℓ).Adj x u := by
        have hd := link_degree_bound C x u ℓ
        have hp : 0 < deg (C.origLink ℓ x) u := by
          rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
            ← card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨v,(mem_neighborFinset _ _ _).mpr e⟩
        split at hd
        · assumption
        omega
      apply or_iff_not_imp_left.mpr
      intro ne
      rcases p with rfl|ua
      · exact uv.symm
      exact n u ul hu ⟨ok_sub hc.1 hy xy hv xv,uv⟩ ⟨out.mpr ⟨ax,nonunit da⟩,ua⟩ ne)
    xa xb (dbl_away hc.1 hy xy da ax) (dbl_away hc.1 hy xy db (subY C ℓ xb)) (.inl rfl)
  exact nab (k.resolve_left ne.symm).symm



private lemma direct_bonus (P : PreliminaryClassification C) (hc : C.IsClosedUnit x)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (A : Finset M.Vert) (sub : A ⊆ M.centers.filter (M.Y.Adj x))
    (r : ℚ) (h : ∀ z ∈ A, r ≤ price P z x) :
    ((M.centers.filter (M.Y.Adj x)).card : ℚ) / 3 + A.card * (r - 1 / 3) ≤
      ∑ z ∈ M.centers, price P z x := by
  let N := M.centers.filter (M.Y.Adj x)
  have each (v) (hv : v ∈ N \ A) : 1 / (3 : ℚ) ≤ price P v x := by
    have xv := (mem_filter.mp (mem_sdiff.mp hv).1).2
    have b := price_direct P x hc.1 hp ht v xv
    rw [full hc xv] at b
    norm_num at b
    exact b
  have d := sum_le_sum each
  have e := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at d e
  have c : ((N \ A).card : ℚ) + A.card = N.card := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (M.Y.Adj x) M.centers)
    (fun z _ _ => price_nonneg P z x))
  rw [← sum_sdiff sub]
  unfold N at *
  linarith only [c,d,e]

private lemma full_nonmate (hc : C.IsClosedUnit x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (xz : M.Y.Adj x z) (az : away C x y z) :
    C.spokeOrigFaces x z = 2 ∧ (flanks C x z ∩ M.units).card = 0 := by
  refine ⟨full hc xz,card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)⟩
  intro v hv
  obtain ⟨h,h'⟩ := mem_inter.mp hv
  obtain ⟨ℓ,k⟩ := (flank_mem C x z v).mp h
  exact az.2 (unitUnique hc.1 (mem_filter.mp h').2 hy (edge k).2.1 xy ▸ h)

private lemma high_price (P : PreliminaryClassification C) (x z : M.Vert)
    (hi : 4 ≤ M.demand z) :
    (centerHalves C z x : ℚ) / 8 ≤ price P z x := by
  simp only [price,hi,↓reduceIte,fourPrice]
  split_ifs <;> linarith only [Nat.cast_nonneg (α := ℚ) (centerHalves C z x)]

private lemma low_price (P : PreliminaryClassification C)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (xz : M.Y.Adj x z) (lo : M.IsLowCenter z) :
    (lowSixths C z x : ℚ) / 6 ≤ price P z x := by
  have l : M.demand z = 3 := lo
  have h : lowSixths C z x ≤ cost P z x := by
    simp only [cost,directSixths,xz.symm,hp,ht,not_false_eq_true,and_self,or_true,↓reduceIte]
    exact le_max_right _ _
  simp only [price,show ¬(4 ≤ M.demand z) by omega,↓reduceIte]
  refine le_add_of_le_of_nonneg ?_ (le_trans (by positivity) (list_min _ _ _))
  gcongr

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

private lemma failsimple (h : ¬ simplex M x z) :
    ∃ a ∈ outside M x, ∃ b ∈ outside M x,
      M.Y.Adj z a ∧ M.Y.Adj z b ∧ a ≠ b ∧ ¬ M.Y.Adj a b := by
  by_contra! n
  exact h fun a ha b hb => n a ha.1 b hb.1 ha.2 hb.2

private lemma bonus_half (P : PreliminaryClassification C)
    (hc : C.IsClosedUnit x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (hz : z ∈ M.centers.filter (M.Y.Adj x)) (az : away C x y z) (n : ¬ simplex M x z) :
    1 / 2 ≤ price P z x := by
  obtain ⟨dz,xz⟩ := (mem_z ..).mp hz
  have f := full_nonmate hc hy xy xz az
  by_cases hi : 4 ≤ M.demand z
  · have hf := flank_halves C hc.1 xz
    have k : (4 : ℚ) ≤ centerHalves C z x := by
      exact_mod_cast (show 4 ≤ centerHalves C z x by omega)
    exact le_trans (by linarith only [k]) (high_price P x z hi)
  have lo : M.IsLowCenter z := by
    unfold LoadedMinFailure.IsCenterVert at dz
    unfold LoadedMinFailure.IsLowCenter
    omega
  obtain ⟨a,ha,b,hb,za,zb,ne,na⟩ := failsimple n
  have l := sparse hc.1 xz lo ha hb za zb ne na ∅ (by simp)
  have h : 3 ≤ lowSixths C z x := by
    unfold lowSixths
    dsimp only
    split_ifs <;> omega
  have h' : (3 : ℚ) ≤ lowSixths C z x := by exact_mod_cast h
  exact le_trans (by linarith only [h']) (low_price P hp ht xz lo)



private lemma miss_pair (hm : M.IsMatedUnit x) (n : ¬ simplex M x z)
    (da : M.IsDoubleVert a) (xa : M.Y.Adj x a) :
    ∃ t ∈ outside M x, M.Y.Adj z t ∧ a ≠ t ∧ ¬ M.Y.Adj a t := by
  by_contra! all
  apply n
  intro r hr t ht ne
  by_cases e : a = r
  · exact e ▸ all t ht.1 ht.2 (e.symm ▸ ne)
  by_cases k : a = t
  · exact k ▸ (all r hr.1 hr.2 (k.symm ▸ ne.symm)).symm
  exact commonClique hm da xa ⟨(out.mp hr.1).1,all r hr.1 hr.2 e⟩
    ⟨(out.mp ht.1).1,all t ht.1 ht.2 k⟩ ne

private lemma bonus_pair (P : PreliminaryClassification C)
    (hc : C.IsClosedUnit x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (hz : z ∈ M.centers.filter (M.Y.Adj x)) (az : away C x y z) (n : ¬ simplex M x z)
    (priv : ∀ v, Paired M x v → M.IsPrivateTo v x)
    (pa : Paired M x a) (za : M.Y.Adj z a) : 2 / 3 ≤ price P z x := by
  have hm : M.IsMatedUnit x := ⟨hc.1,y,hy,xy⟩
  obtain ⟨dz,xz⟩ := (mem_z ..).mp hz
  obtain ⟨da,xa,b,db,xb,ab⟩ := pa
  have zb := commonClique hm da xa ⟨xz,za.symm⟩ ⟨xb,ab⟩
    (show z ≠ b from fun e => by
      subst b
      unfold LoadedMinFailure.IsCenterVert at dz
      unfold LoadedMinFailure.IsDoubleVert at db
      omega)
  by_cases hi : 4 ≤ M.demand z
  · have hf := whole_halves C hc.1 xz {a,b} (by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact ⟨da,za,.inl (priv _ ⟨da,xa,b,db,xb,ab⟩)⟩
      · exact ⟨db,zb,.inl (priv _ ⟨db,xb,a,da,xa,ab.symm⟩)⟩)
    rw [card_pair ab.ne] at hf
    have k : (6 : ℚ) ≤ centerHalves C z x := by exact_mod_cast hf
    exact le_trans (by linarith only [k]) (high_price P x z hi)
  have lo : M.IsLowCenter z := by
    unfold LoadedMinFailure.IsCenterVert at dz
    unfold LoadedMinFailure.IsLowCenter
    omega
  obtain ⟨t,h,zt,ne,na⟩ := miss_pair hm n da xa
  have l := sparse hc.1 xz lo (out.mpr ⟨xa,nonunit da⟩) h za zt ne na {b}
    (by
      intro v hv
      rw [mem_singleton] at hv
      subst v
      exact ⟨db,xb,zb,ab.ne',fun e => na (e ▸ ab)⟩)
  rw [card_singleton] at l
  have f := full_nonmate hc hy xy xz az
  have pos : 0 < M.unitDeg z := card_pos.mpr
    ⟨x,mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,hc.1⟩⟩⟩
  have h : 4 ≤ lowSixths C z x := by
    unfold lowSixths
    dsimp only
    split_ifs <;> omega
  have h' : (4 : ℚ) ≤ lowSixths C z x := by exact_mod_cast h
  exact le_trans (by linarith only [h']) (low_price P hp ht xz lo)

private lemma crowded_branch (hc : C.IsClosedUnit x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (ℓ : Fin 2) (h : 3 ≤ (M.doubles.filter ((C.layerGraph ℓ).Adj x)).card)
    (hz : (C.layerGraph ℓ).Adj x z) (az : away C x y z) (nz : ¬ simplex M x z)
    (uq : ∀ v ∈ outside M x, away C x y v → ¬ simplex M x v → v = z) :
    ∃ a, Paired M x a ∧ M.Y.Adj z a := by
  classical
  by_contra! no
  let S := M.doubles.filter ((C.layerGraph ℓ).Adj x)
  let f := fun v => v = z ∨ ∃ u, away C x y u ∧ u ∈ flanks C x z ∧
    (v = u ∨ M.Y.Adj u v)
  have ex (a) (ha : a ∈ S) : ∃ u, away C x y u ∧ u ∈ flanks C x z ∧
      (a = u ∨ M.Y.Adj u a) := by
    obtain ⟨h,xa⟩ := mem_filter.mp ha
    have da : M.IsDoubleVert a := (mem_filter.mp h).2
    have xz := subY C ℓ hz
    have zz : z ∈ M.centers.filter (M.Y.Adj x) :=
      nonsimple_center ⟨hc.1,y,hy,xy⟩ (ok_sub hc.1 hy xy az xz) nz
    have ne : a ≠ z := by
      intro e
      subst a
      have d : 3 ≤ M.demand z := ((mem_z ..).mp zz).1
      unfold LoadedMinFailure.IsDoubleVert at da
      omega
    refine (connected hc ℓ f ?_ hz xa az
      (dbl_away hc.1 hy xy da (subY C ℓ xa)) (.inl rfl)).resolve_left ne
    intro u v hu hv g p
    obtain ⟨xu,xv,uv⟩ := edge g
    rcases p with e|⟨w,aw,fw,ew|wu⟩
    · subst u
      exact .inr ⟨v,hv,(flank_mem ..).mpr ⟨ℓ,g⟩,.inl rfl⟩
    · subst w
      exact .inr ⟨u,aw,fw,.inr uv⟩
    · by_cases e : u = z
      · subst u
        exact .inr ⟨v,hv,(flank_mem ..).mpr ⟨ℓ,g⟩,.inl rfl⟩
      have su : simplex M x u := by_contra fun ns => e (uq u (ok_sub hc.1 hy xy hu xu) hu ns)
      obtain ⟨i,gi⟩ := (flank_mem ..).mp fw
      refine .inr ⟨w,aw,fw,or_iff_not_imp_left.mpr ?_⟩
      intro vn
      exact su ⟨ok_sub hc.1 hy xy aw (edge gi).2.1,wu.symm⟩
        ⟨ok_sub hc.1 hy xy hv xv,uv⟩ (Ne.symm vn)
  have info (a) (ha : a ∈ S) : M.IsDoubleVert a ∧ M.Y.Adj x a :=
    ⟨(mem_filter.mp (mem_filter.mp ha).1).2,subY C ℓ (mem_filter.mp ha).2⟩
  have fact (u) (au : away C x y u) (fu : u ∈ flanks C x z) :
      simplex M x u ∧ M.Y.Adj z u := by
    obtain ⟨i,gi⟩ := (flank_mem ..).mp fu
    obtain ⟨_,xu,zu⟩ := edge gi
    exact ⟨by_contra (fun ns => zu.ne' (uq u (ok_sub hc.1 hy xy au xu) au ns)),zu⟩
  have unique (u) (au : away C x y u) (fu : u ∈ flanks C x z)
      (a b) (ha : a ∈ S) (hb : b ∈ S) (ua : a = u ∨ M.Y.Adj u a)
      (ub : b = u ∨ M.Y.Adj u b) : a = b := by
    by_contra ne
    obtain ⟨su,zu⟩ := fact u au fu
    obtain ⟨da,xa⟩ := info a ha
    obtain ⟨db,xb⟩ := info b hb
    have zz := ok_sub hc.1 hy xy az (subY C ℓ hz)
    have aa := out.mpr ⟨xa,nonunit da⟩
    have bb := out.mpr ⟨xb,nonunit db⟩
    have ab : M.Y.Adj a b := by
      rcases ua with rfl|ua
      · exact ub.resolve_left (Ne.symm ne)
      rcases ub with rfl|ub
      · exact ua.symm
      exact su ⟨aa,ua⟩ ⟨bb,ub⟩ ne
    apply no a ⟨da,xa,b,db,xb,ab⟩
    rcases ua with rfl|ua
    · exact zu
    exact su ⟨zz,zu.symm⟩ ⟨aa,ua⟩ (fun e =>
      no b ⟨db,xb,a,da,xa,ab.symm⟩ (e.symm ▸ ab))
  choose! g ag fg hg using ex
  have k : S.card ≤ (flanks C x z).card := card_le_card_of_injOn g
    (fun a ha => fg a ha) (by
      intro a ha b hb eq
      exact unique _ (ag a ha) (fg a ha) _ _ ha hb (hg a ha) (eq.symm ▸ hg b hb))
  rw [flank_card,full hc (subY C ℓ hz)] at k
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (h.trans k)


private lemma five (P : PreliminaryClassification C)
    (hc : C.IsClosedUnit x) (hm : M.IsMatedUnit x)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (h5 : (M.centers.filter (M.Y.Adj x)).card = 5)
    (nf : free M x) (h0 : M.load x = 0)
    (priv : ∀ v, Paired M x v → M.IsPrivateTo v x) :
    2 ≤ ∑ z ∈ M.centers, price P z x := by
  obtain ⟨y,hy,xy⟩ := hm.2
  have n := double_count hm.1 hy xy h0
  obtain ⟨ℓ,hℓ⟩ := big_layer C (x := x) (by omega)
  obtain ⟨z,zl,az,nz⟩ := rich_layer hc hy xy nf ℓ hℓ
  have zsub := ok_sub hc.1 hy xy az (subY C ℓ zl)
  have zmem := nonsimple_center hm zsub nz
  have hz := bonus_half P hc hy xy hp ht zmem az nz
  by_cases uq : ∀ v ∈ outside M x, away C x y v → ¬ simplex M x v → v = z
  · obtain ⟨a,pa,za⟩ := crowded_branch hc hy xy ℓ hℓ zl az nz uq
    have k := bonus_pair P hc hy xy hp ht zmem az nz priv pa za
    have p := direct_bonus P hc hp ht {z} (singleton_subset_iff.mpr zmem) (2/3)
      (by simpa using k)
    rw [h5,card_singleton] at p
    norm_num at p
    exact p
  push Not at uq
  obtain ⟨v,vsub,av,nv,ne⟩ := uq
  have vmem := nonsimple_center hm vsub nv
  have hv := bonus_half P hc hy xy hp ht vmem av nv
  have p := direct_bonus P hc hp ht {v,z} (insert_subset vmem (singleton_subset_iff.mpr zmem)) (1/2)
    (by simpa using And.intro hv hz)
  rw [h5,card_pair ne] at p
  norm_num at p
  exact p


private lemma no_center_pair (hc : C.IsClosedUnit x)
    (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (h4 : (M.centers.filter (M.Y.Adj x)).card = 4)
    (h0 : M.load x = 0)
    (matchD : ∀ a, M.IsDoubleVert a → M.Y.Adj x a →
       Nat.card {b : M.Vert // M.IsDoubleVert b ∧ M.Y.Adj x b ∧ M.Y.Adj a b} ≤ 1)
    (ha : M.IsCenterVert a) (hb : M.IsCenterVert b) {ℓ : Fin 2}
    (ab : (C.origLink ℓ x).Adj a b) : False := by
  classical
  let T := M.centers.filter (M.Y.Adj x)
  let A := M.doubles.filter (M.Y.Adj x)
  let F := flanks C x
  have Fsymm {v w : M.Vert} : v ∈ F w ↔ w ∈ F v := by
    simp only [F,flank_mem]
    exact exists_congr fun _ => ⟨Adj.symm,Adj.symm⟩
  have contact (u) (hu : u ∈ A) : 1 ≤ (F u ∩ T).card := by
    obtain ⟨du,xu⟩ := (mem_d ..).mp hu
    have h : (F u).card = 2 := (flank_card C x u).trans (full hc xu)
    by_contra! no
    have pair (v) (hv : v ∈ F u) : M.IsDoubleVert v ∧ M.Y.Adj x v ∧ M.Y.Adj u v := by
      obtain ⟨i,k⟩ := (flank_mem ..).mp hv
      obtain ⟨_,xv,uv⟩ := edge k
      have sub := out.mpr ⟨xv,fun us =>
        ((short_clique_boundary M).2 x v hc.1 us xv).1 u du ⟨xu,uv.symm⟩⟩
      refine ⟨(classify sub).resolve_right (fun c => ?_),xv,uv⟩
      exact Nat.not_lt.mpr (card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,(mem_z ..).mpr ⟨c,xv⟩⟩⟩) no
    have j := matchD u du xu
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at j
    have : (F u).card ≤ 1 := card_le_one.mpr fun v hv w hw =>
      congrArg Subtype.val (j.elim ⟨v,pair v hv⟩ ⟨w,pair w hw⟩)
    omega
  have ycontact : F y ⊆ T := by
    intro v hv
    obtain ⟨i,k⟩ := (flank_mem ..).mp hv
    obtain ⟨_,xv,yv⟩ := edge k
    exact (mem_z ..).mpr ⟨((unit_edge_loads_le_one M).1 x y hc.1 hy xy).2.2 v xv yv,xv⟩

  have none (v) (hv : v ∈ T) : v ∉ insert y A := by
    have d : 3 ≤ M.demand v := ((mem_z ..).mp hv).1
    intro k
    rcases mem_insert.mp k with rfl|h
    · unfold LoadedMinFailure.IsUnitVert at hy
      omega
    have j : M.demand v = 2 := ((mem_d ..).mp h).1
    omega
  have ya : y ∉ A := fun h => nonunit ((mem_d ..).mp h).1 hy
  have l : 8 ≤ ∑ v ∈ insert y A, (F v ∩ T).card := by
    rw [sum_insert ya,inter_eq_left.mpr ycontact,show (F y).card = 2 from
      (flank_card C x y).trans (full hc xy)]
    have h := sum_le_sum contact
    rw [sum_const,smul_eq_mul,mul_one] at h
    have := double_count hc.1 hy xy h0
    unfold A at *
    omega
  have exchange : (∑ v ∈ insert y A, (F v ∩ T).card) =
      ∑ t ∈ T, (F t ∩ insert y A).card := by
    simp only [inter_comm (F _) _,← filter_mem_eq_inter,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun v _ => if_congr Fsymm rfl rfl
  rw [exchange] at l
  obtain ⟨xa,xb,_⟩ := edge ab
  have ta : a ∈ T := (mem_z ..).mpr ⟨ha,xa⟩
  have tb : b ∈ T := (mem_z ..).mpr ⟨hb,xb⟩
  have lt : (F a ∩ insert y A).card < 2 := by
    rw [← full hc xa,← flank_card]
    apply card_lt_card
    exact ⟨inter_subset_left,fun h => none b tb
      (mem_inter.mp (h ((flank_mem ..).mpr ⟨ℓ,ab⟩))).2⟩
  have small := sum_lt_sum (s := T)
    (fun t _ => (card_le_card (show F t ∩ insert y A ⊆ F t from inter_subset_left)).trans
      ((flank_card C x t).le.trans (spoke_bound C x t))) ⟨a,ta,lt⟩
  rw [sum_const,smul_eq_mul] at small
  unfold T at *
  omega



private lemma four_paired (hc : C.IsClosedUnit x) (hm : M.IsMatedUnit x)
    (h4 : (M.centers.filter (M.Y.Adj x)).card = 4)
    (h0 : M.load x = 0) (nf : free M x)
    (da : M.IsDoubleVert a) (xa : M.Y.Adj x a) : Paired M x a := by
  let T := M.centers.filter (M.Y.Adj x)
  let A := univ.filter (Paired M x)
  have n : 6 ≤ A.card := by
    have := pairedCount C hc hm h0 nf
    unfold A
    omega
  have type (v) (hv : v ∈ A) : M.demand v = 2 := (mem_filter.mp hv).2.1
  have type' (v) (hv : v ∈ T) : 3 ≤ M.demand v := ((mem_z ..).mp hv).1
  have dis : Disjoint A T := disjoint_left.mpr fun v ha ht => by
    have := type _ ha
    have := type' _ ht
    omega
  obtain ⟨y,hy,xy⟩ := hm.2
  have ny : y ∉ A ∪ T := by
    unfold LoadedMinFailure.IsUnitVert at hy
    intro h
    rcases mem_union.mp h with h|h
    · have := type _ h
      omega
    have := type' _ h
    omega
  by_contra no
  have na : a ∉ insert y (A ∪ T) := by
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact nonunit da hy
    rcases mem_union.mp h with h|h
    · exact no (mem_filter.mp h).2
    have := type' _ h
    unfold LoadedMinFailure.IsDoubleVert at da
    omega
  have sub : insert a (insert y (A ∪ T)) ⊆ univ.filter (M.Y.Adj x) :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,xa⟩) (insert_subset
      (mem_filter.mpr ⟨mem_univ _,xy⟩)
      (union_subset (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2.1⟩)
        (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)))
  have h := card_le_card sub
  rw [card_insert_of_notMem na,card_insert_of_notMem ny,card_union_of_disjoint dis,degAll] at h
  have hx := hm.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
  unfold T at h
  omega

private lemma bonus_many (P : PreliminaryClassification C)
    (hm : M.IsMatedUnit x)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (hz : z ∈ M.centers.filter (M.Y.Adj x))
    (priv : ∀ v, Paired M x v → M.IsPrivateTo v x)
    (pa : Paired M x a) (pb : Paired M x b)
    (ne : a ≠ b) (na : ¬ M.Y.Adj a b) (za : M.Y.Adj z a) (zb : M.Y.Adj z b) :
    1 ≤ price P z x := by
  obtain ⟨dz,xz⟩ := (mem_z ..).mp hz
  obtain ⟨da,xa,c,dc,xc,ac⟩ := pa
  obtain ⟨db,xb,d,dd,xd,bd⟩ := pb
  have zc := commonClique hm da xa ⟨xz,za.symm⟩ ⟨xc,ac⟩
    (show z ≠ c from fun e => by
      subst c
      unfold LoadedMinFailure.IsCenterVert at dz
      unfold LoadedMinFailure.IsDoubleVert at dc
      omega)
  have bc : b ≠ c := fun e => na (e.symm ▸ ac)
  by_cases hi : 4 ≤ M.demand z
  · have hf := whole_halves C hm.1 xz {a,b,c} (by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact ⟨da,za,.inl (priv _ ⟨da,xa,c,dc,xc,ac⟩)⟩
      · exact ⟨db,zb,.inl (priv _ ⟨db,xb,d,dd,xd,bd⟩)⟩
      · exact ⟨dc,zc,.inl (priv _ ⟨dc,xc,a,da,xa,ac.symm⟩)⟩)
    rw [show ({a,b,c} : Finset M.Vert).card = 3 by simp [ne,bc,ac.ne]] at hf
    have k : (8 : ℚ) ≤ centerHalves C z x := by exact_mod_cast hf
    exact le_trans (by linarith only [k]) (high_price P x z hi)
  have zd := commonClique hm db xb ⟨xz,zb.symm⟩ ⟨xd,bd⟩
    (show z ≠ d from fun e => by
      subst d
      unfold LoadedMinFailure.IsCenterVert at dz
      unfold LoadedMinFailure.IsDoubleVert at dd
      omega)
  have ad : a ≠ d := fun e => na (e.symm ▸ bd.symm)
  have cd : c ≠ d := fun e => na
    (commonClique hm dc xc ⟨xa,ac.symm⟩ ⟨xb,e.symm ▸ bd.symm⟩ ne)
  have lo : M.IsLowCenter z := by
    unfold LoadedMinFailure.IsCenterVert at dz
    unfold LoadedMinFailure.IsLowCenter
    omega
  have l := sparse hm.1 xz lo (out.mpr ⟨xa,nonunit da⟩) (out.mpr ⟨xb,nonunit db⟩)
    za zb ne na {c,d} (by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact ⟨dc,xc,zc,ac.ne',bc.symm⟩
      · exact ⟨dd,xd,zd,ad.symm,bd.ne'⟩)
  rw [card_pair cd] at l
  have pos : 0 < M.unitDeg z := card_pos.mpr
    ⟨x,mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,hm.1⟩⟩⟩
  have h : 6 ≤ lowSixths C z x := by
    unfold lowSixths
    dsimp only
    split_ifs <;> omega
  have h' : (6 : ℚ) ≤ lowSixths C z x := by exact_mod_cast h
  exact le_trans (by linarith only [h']) (low_price P hp ht xz lo)



private lemma four (P : PreliminaryClassification C)
    (hc : C.IsClosedUnit x) (hm : M.IsMatedUnit x)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (h4 : (M.centers.filter (M.Y.Adj x)).card = 4)
    (nf : free M x) (h0 : M.load x = 0)
    (priv : ∀ v, Paired M x v → M.IsPrivateTo v x)
    (matchD : ∀ a, M.IsDoubleVert a → M.Y.Adj x a →
       Nat.card {b : M.Vert // M.IsDoubleVert b ∧ M.Y.Adj x b ∧ M.Y.Adj a b} ≤ 1) :
    2 ≤ ∑ z ∈ M.centers, price P z x := by
  obtain ⟨y,hy,xy⟩ := hm.2
  have n := double_count hm.1 hy xy h0
  obtain ⟨ℓ,hℓ⟩ := big_layer C (x := x) (by omega)
  obtain ⟨a,b,da,db,xa,xb,ne,nab⟩ := nonclique nf C ℓ hℓ
  have ax := subY C ℓ xa
  by_contra no
  have k := connected hc ℓ (fun v => v = a ∨ M.Y.Adj v a) (y := y)
    (by
      intro u v hu hv e p
      obtain ⟨xu,xv,uv⟩ := edge e
      apply or_iff_not_imp_left.mpr
      intro nv
      rcases p with rfl|ua
      · exact uv.symm
      rcases classify (ok_sub hc.1 hy xy hu xu) with du|cu
      · exact commonClique hm du xu ⟨xv,uv⟩ ⟨ax,ua⟩ nv
      have dv := (classify (ok_sub hc.1 hy xy hv xv)).resolve_right
        (fun cv => no_center_pair hc hy xy h4 h0 matchD cu cv e)
      by_contra na
      have um := (mem_z ..).mpr ⟨cu,xu⟩
      have high := bonus_many P hm hp ht um priv
        (four_paired hc hm h4 h0 nf dv xv) (four_paired hc hm h4 h0 nf da ax)
        nv na uv ua
      have pay := direct_bonus P hc hp ht {u} (singleton_subset_iff.mpr um) 1 (by simpa using high)
      rw [h4,card_singleton] at pay
      norm_num at pay
      exact no pay)
    xa xb (dbl_away hc.1 hy xy da ax) (dbl_away hc.1 hy xy db (subY C ℓ xb)) (.inl rfl)
  exact nab (k.resolve_left ne.symm).symm

theorem triangle_free_price (P : PreliminaryClassification C) (x : M.Vert)
    (hc : C.IsClosedUnit x) (hm : M.IsMatedUnit x)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ))
    (nf : ¬ ∃ K : Finset M.Vert, K.card = 3 ∧
      (∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w) ∧ M.Y.IsClique (K : Set M.Vert)) :
    2 ≤ ∑ z ∈ M.centers, price P z x := by
  obtain ⟨h0,pr⟩ := mated_four_five_triangle_free_coverage C x hc hm h45 nf
  have priv (v) (p : Paired M x v) := (pr v p.1 p.2.1).1 p.2.2
  simp only [mem_insert,mem_singleton] at h45
  rcases h45 with h4|h5
  · exact four P hc hm hp ht h4 nf h0 priv fun a da xa => (pr a da xa).2
  exact five P hc hm hp ht h5 nf h0 priv



/-- Four pairwise adjacent units would lie in a single component. -/
private lemma no_four_units (R : ProperChargedRestriction M) (hs : 9 ≤ R.fVerts.card)
    (hh : R.H ≤ 13) (B : Finset M.Vert) (cb : B.card = 4) (cl : M.Y.IsClique (B : Set M.Vert))
    (one : ∀ v ∈ B, ∃ h : v ∈ R.fVerts, R.IsCUnit ⟨v,h⟩) : False := by
  let J := R.F.induce (R.cUnits : Set R.FVert)
  choose f h using one
  let g : ↥B → { v : R.FVert // v ∈ R.cUnits } := fun v =>
    ⟨⟨v.val,f v.val v.property⟩,mem_filter.mpr ⟨mem_univ _,h _ v.property⟩⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < B.card by omega)
  let i : ↥B := ⟨v,hv⟩
  let K := J.connectedComponentMk (g i)
  have all (a : ↥B) : J.connectedComponentMk (g a) = K := by
    by_cases e : a = i
    · rw [e]
    exact ConnectedComponent.sound
      (show J.Adj (g a) (g i) from cl a.property i.property (fun ne => e (Subtype.ext ne))).reachable
  have k := Nat.card_le_card_of_injective
    (fun a : ↥B => (⟨g a,all a⟩ : {u // J.connectedComponentMk u = K}))
    (fun a b h => Subtype.ext (congrArg (fun u => u.val.val.val) h))
  rw [Nat.card_eq_finsetCard,cb] at k
  exact (by decide : ¬ (4 : ℕ) ≤ 3) (k.trans ((excess_thirteen_unit_component_le_three M R hs hh).1 K))



variable {r t : M.Vert}

/-- Residual c-units at the unmarked neighbors of a mated unit include every
    double and every common low neighbor of the mate edge. -/
private lemma no_four (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (large : 13 ≤ M.verts.card) (hr : r ∈ outside M x) (ht : t ∈ outside M x)
    (pos : 0 < M.load r) (rt : r ≠ t) (na : ¬ M.Y.Adj r t)
    (B : Finset M.Vert) (cb : B.card = 4) (cl : M.Y.IsClique (B : Set M.Vert))
    (one : ∀ v ∈ B, v ≠ r ∧ v ≠ t ∧ M.Y.Adj x v ∧
       (M.IsDoubleVert v ∨ (M.IsLowCenter v ∧ M.Y.Adj y v))) : False := by
  obtain ⟨xr,nr⟩ := out.mp hr
  obtain ⟨xt,nt⟩ := out.mp ht
  obtain ⟨R,hH,_,_,m,q,_⟩ :=
    matched_unit_pair_path_endpoints_zero M x y r t hx hy xy nr nt rt na xr xt
  have top : R.H ≤ 13 := by
    have := (bounds M).2.1
    omega
  have yr : y ≠ r := fun e => nr (e ▸ hy)
  have yt : y ≠ t := fun e => nt (e ▸ hy)
  refine no_four_units R (four_size R m large) top B cb cl ?_
  intro v hv
  obtain ⟨vr,vt,xv,h⟩ := one v hv
  have vy : v ≠ y := by
    intro e
    subst v
    rcases h with d|g
    · exact nonunit d hy
    exact g.2.ne rfl
  let hmem := (m v).mpr ⟨xv.ne',vy,vr,vt⟩
  refine ⟨hmem,?_⟩
  unfold ProperChargedRestriction.IsCUnit
  rw [four_demand R xy rt xr xt yr yt m _ (q _)]
  rcases h with d|⟨l,yv⟩
  · have nv : ¬ M.Y.Adj y v := fun e =>
      ((short_clique_boundary M).2 x y hx hy xy).1 _ d ⟨xv,e⟩
    simp [bit,xv,nv,show M.demand v = 2 from d]
  simp [bit,xv,yv,show M.demand v = 3 from l]

variable {K : Finset M.Vert}

private structure Charged (P : PreliminaryClassification C) (x y : M.Vert)
    (K : Finset M.Vert) : Prop where
  hc : C.IsClosedUnit x
  hy : M.IsUnitVert y
  xy : M.Y.Adj x y
  hp : x ∉ P.fourPathOwners
  ht : x ∉ P.identTriOwners
  n : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ)
  large : 13 ≤ M.verts.card
  zero : M.load x = 0
  k : K.card = 3
  sub : ∀ i ∈ K, DX M x i
  cl : M.Y.IsClique (K : Set M.Vert)
  priv : ∀ i ∈ K, M.IsPrivateTo i x
  pos : ∀ i ∈ K, M.load i = 1
  fail : ¬ 2 ≤ ∑ z ∈ M.centers, price P z x

namespace Charged

private lemma mate (s : Charged P x y K) : M.IsMatedUnit x := ⟨s.hc.1,y,s.hy,s.xy⟩

private lemma enough (s : Charged P x y K) (hz : z ∈ M.centers.filter (M.Y.Adj x))
    (u : 1 ≤ price P z x) : False := by
  have p := direct_bonus P s.hc s.hp s.ht {z} (singleton_subset_iff.mpr hz) 1 (by simpa using u)
  have n := s.n
  simp only [mem_insert,mem_singleton] at n
  apply s.fail
  rcases n with n|n <;> rw [n,card_singleton] at p <;> norm_num at p <;>
    exact le_trans (by norm_num) p

private lemma low (s : Charged P x y K)
    (hz : z ∈ M.centers.filter (M.Y.Adj x)) (adj : ∀ i ∈ K, M.Y.Adj z i) :
    M.IsLowCenter z := by
  obtain ⟨dz,xz⟩ := (mem_z ..).mp hz
  unfold LoadedMinFailure.IsCenterVert at dz
  unfold LoadedMinFailure.IsLowCenter
  by_contra n
  have h := whole_halves C s.hc.1 xz K (fun i hi =>
    ⟨(s.sub _ hi).1,adj i hi,.inl (s.priv i hi)⟩)
  rw [s.k] at h
  have j : (8 : ℚ) ≤ centerHalves C z x := by exact_mod_cast h
  exact s.enough hz (le_trans (by linarith only [j]) (high_price P x z (by omega)))

private lemma miss (s : Charged P x y K)
    (hz : z ∈ M.centers.filter (M.Y.Adj x)) (adj : ∀ i ∈ K, M.Y.Adj z i)
    (da : DX M x a) (ha : a ∉ K) : ¬ M.Y.Adj z a := by
  intro za
  have lo := s.low hz adj
  have xz := ((mem_z ..).mp hz).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by rw [s.k]; decide)
  have l := sparse s.hc.1 xz lo (out.mpr ⟨da.2,nonunit da.1⟩)
    (out.mpr ⟨(s.sub i hi).2,nonunit (s.sub i hi).1⟩) za (adj i hi)
    (fun e => ha (e.symm ▸ hi)) (no_touch s.hc.1 s.k s.sub s.cl da ha i hi) (K.erase i) (by
      intro v hv
      obtain ⟨vi,h⟩ := mem_erase.mp hv
      exact ⟨(s.sub _ h).1,(s.sub _ h).2,adj _ h,fun e => ha (e ▸ h),vi⟩)
  rw [card_erase_of_mem hi,s.k] at l
  have pos : 0 < M.unitDeg z := card_pos.mpr
    ⟨x,mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,s.hc.1⟩⟩⟩
  have h : 6 ≤ lowSixths C z x := by
    unfold lowSixths
    dsimp only
    split_ifs <;> omega
  have h' : (6 : ℚ) ≤ lowSixths C z x := by exact_mod_cast h
  exact s.enough hz (le_trans (by linarith only [h']) (low_price P s.hp s.ht xz lo))


private lemma excludes (s : Charged P x y K) (hz : M.IsCenterVert z) : z ∉ K := by
  intro h
  have d := (s.sub _ h).1
  unfold LoadedMinFailure.IsDoubleVert at d
  unfold LoadedMinFailure.IsCenterVert at hz
  omega

private lemma full_touch (s : Charged P x y K)
    (hz : z ∈ M.centers.filter (M.Y.Adj x))
    (h : ∃ i ∈ K, M.Y.Adj z i) : ∀ j ∈ K, M.Y.Adj z j := by
  obtain ⟨i,hi,zi⟩ := h
  obtain ⟨dz,xz⟩ := (mem_z ..).mp hz
  intro j hj
  by_cases e : i = j
  · exact e ▸ zi
  exact commonClique s.mate (s.sub _ hi).1 (s.sub _ hi).2
    ⟨xz,zi.symm⟩ ⟨(s.sub _ hj).2,s.cl hi hj e⟩ (fun h => s.excludes dz (h.symm ▸ hj))

private lemma unique (s : Charged P x y K) (dt : DX M x t) (nt : t ∉ K)
    (ha : a ∈ M.centers.filter (M.Y.Adj x)) (ya : M.Y.Adj y a)
    (aa : ∀ i ∈ K, M.Y.Adj a i) (hb : b ∈ M.centers.filter (M.Y.Adj x)) (yb : M.Y.Adj y b)
    (bb : ∀ i ∈ K, M.Y.Adj b i) : a = b := by
  by_contra ne
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < K.card by rw [s.k]; decide)
  obtain ⟨i,hi,j,hj,ir,jr,ij⟩ := other_two s.k hr
  obtain ⟨dr,xr⟩ := s.sub _ hr
  obtain ⟨da,xa⟩ := (mem_z ..).mp ha
  obtain ⟨db,xb⟩ := (mem_z ..).mp hb
  have ab := commonClique s.mate dr xr ⟨xa,(aa r hr).symm⟩ ⟨xb,(bb r hr).symm⟩ ne
  have ai := aa i hi
  have aj := aa j hj
  have bi := bb i hi
  have bj := bb j hj
  have ij' := s.cl hi hj ij
  have dd (v) (hv : M.IsCenterVert v) : v ≠ t := by
    intro e
    subst v
    have d := dt.1
    unfold LoadedMinFailure.IsDoubleVert at d
    unfold LoadedMinFailure.IsCenterVert at hv
    omega
  refine no_four s.hc.1 s.hy s.xy s.large (out.mpr ⟨xr,nonunit dr⟩)
    (out.mpr ⟨dt.2,nonunit dt.1⟩) (by rw [s.pos r hr]; decide) (fun e => nt (e ▸ hr))
    (fun e => no_touch s.hc.1 s.k s.sub s.cl dt nt r hr e.symm) {a,b,i,j}
    (by simp [ne,ai.ne,aj.ne,bi.ne,bj.ne,ij]) (by simp [ab,ai,aj,bi,bj,ij']) ?_
  intro v h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨(aa r hr).ne,dd _ da,xa,.inr ⟨s.low ha aa,ya⟩⟩
  · exact ⟨(bb r hr).ne,dd _ db,xb,.inr ⟨s.low hb bb,yb⟩⟩
  · exact ⟨ir,fun e => nt (e ▸ hi),(s.sub _ hi).2,.inl (s.sub _ hi).1⟩
  · exact ⟨jr,fun e => nt (e ▸ hj),(s.sub _ hj).2,.inl (s.sub _ hj).1⟩


private lemma exterior (s : Charged P x y K)
    (ext : ∀ i ∈ K, ∃ T : Finset M.Vert, T.card = 4 ∧
      ∀ z ∈ T, M.IsCenterVert z ∧ ¬ M.Y.Adj x z ∧ M.Y.Adj i z) : False := by
  choose! T n h using ext
  let L := K.biUnion fun i => (T i).image fun z => (i,z)
  have card : L.card = 12 := by
    have dj : (K : Set M.Vert).PairwiseDisjoint (fun i => (T i).image fun z => (i,z)) := by
      intro i _ j _ ne
      apply Finset.disjoint_left.mpr
      intro p a b
      obtain ⟨u,_,rfl⟩ := mem_image.mp a
      obtain ⟨v,_,e⟩ := mem_image.mp b
      exact ne (congrArg Prod.fst e.symm)
    unfold L
    rw [card_biUnion dj]
    have cs : ∀ i ∈ K, ((T i).image fun z => (i,z)).card = 4 :=
      fun i hi => (card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)).trans (n i hi)
    rw [sum_congr rfl cs,sum_const,smul_eq_mul,s.k]
  have pay := price_with_exterior P x s.hc.1 s.hp s.ht L (by
    intro p hp
    obtain ⟨i,hi,g⟩ := mem_biUnion.mp hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp g
    obtain ⟨dz,nz,iz⟩ := h i hi z hz
    exact ⟨(s.sub _ hi).1,s.priv i hi,iz,mem_filter.mpr ⟨mem_univ _,dz⟩,nz⟩)
  rw [s.hc.2.1,card] at pay
  have h5 := s.n
  simp only [mem_insert,mem_singleton] at h5
  apply s.fail
  rcases h5 with h5|h5 <;> rw [h5] at pay <;> norm_num at pay <;> exact le_trans (by norm_num) pay

private lemma few (s : Charged P x y K) (dt : DX M x t) (nt : t ∉ K)
    (R : ProperChargedRestriction M) (U : Finset R.FVert)
    (m : K ⊆ R.fVerts) (um : ∀ i : R.FVert, i ∈ U ↔ i.val ∈ K)
    (nx : x ∉ R.fVerts)
    (d : ∀ i : R.FVert, R.cDemand i = M.demand i.val - bit M.Y x i.val - bit M.Y y i.val) :
    Nat.card {w : R.FVert // w ∉ U ∧ R.IsCUnit w ∧ ∀ i ∈ U, R.F.Adj w i} ≤ 2 := by
  let W := {w : R.FVert // w ∉ U ∧ R.IsCUnit w ∧ ∀ i ∈ U, R.F.Adj w i}
  have common (w : W) : ∀ i ∈ K, M.Y.Adj w.val.val i :=
    fun i hi => w.property.2.2 ⟨i,m hi⟩ ((um _).mpr hi)
  have cx (w : W) : w.val.val ∈ M.centers.filter (M.Y.Adj x) ∧ M.Y.Adj y w.val.val := by
    let v := w.val.val
    have nv : v ∉ K := fun h => w.property.1 ((um _).mpr h)
    have eq := (d _).symm.trans (show R.cDemand w.val = 1 from w.property.2.1)
    change M.demand v - bit M.Y x v - bit M.Y y v = 1 at eq
    unfold bit at eq
    have xv : M.Y.Adj x v := by
      by_contra e
      have le := common_double_clique_lt_demand_sum M x v
        (fun h => nx (h.symm ▸ show v ∈ R.fVerts from w.val.property)) e K
        (fun i hi => ⟨(s.sub i hi).1,(s.sub i hi).2,common w i hi⟩) s.cl
      rw [s.k, show M.demand x = 1 from s.hc.1] at le
      simp only [e,↓reduceIte] at eq
      split at eq <;> omega
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by rw [s.k]; decide)
    have nd : M.demand v ≠ 2 := fun dv =>
      no_touch s.hc.1 s.k s.sub s.cl ⟨dv,xv⟩ nv i hi (common w i hi)
    simp only [xv,↓reduceIte] at eq
    have yv : M.Y.Adj y v := by split at eq <;> first | assumption | omega
    refine ⟨(mem_z ..).mpr ⟨?_,xv⟩,yv⟩
    unfold LoadedMinFailure.IsCenterVert
    rw [ite_eq_left yv] at eq
    change 3 ≤ M.demand v
    omega
  have : Subsingleton W := ⟨fun a b => Subtype.ext (Subtype.ext
    (s.unique dt nt (cx a).1 (cx a).2 (common a) (cx b).1 (cx b).2 (common b)))⟩
  rw [Nat.card_eq_fintype_card]
  exact le_trans (Fintype.card_le_one_iff_subsingleton.mpr this) (by decide)


private lemma untouched (s : Charged P x y K) (dt : DX M x t) (nt : t ∉ K)
    (hz : z ∈ M.centers.filter (M.Y.Adj x)) (i) (hi : i ∈ K) :
    ¬ M.Y.Adj z i := by
  intro zi
  have adj := s.full_touch hz ⟨i,hi,zi⟩
  obtain ⟨dz,xz⟩ := (mem_z ..).mp hz
  have lo : M.demand z = 3 := s.low hz adj
  have nz : ¬ M.IsUnitVert z := by
    unfold LoadedMinFailure.IsUnitVert
    omega
  have ne : z ≠ t := by
    intro e
    have d : M.demand t = 2 := dt.1
    rw [e] at lo
    omega
  obtain ⟨R,_,_,hh,m,q,_⟩ := matched_unit_pair_path_endpoints_zero M x y z t s.hc.1
    s.hy s.xy nz (nonunit dt.1) ne (s.miss hz adj dt nt) xz dt.2
  have size := four_size R m s.large
  have mem : K ⊆ R.fVerts := by
    intro u h
    exact (m u).mpr ⟨(s.sub _ h).2.ne',fun e => nonunit (s.sub _ h).1 (e.symm ▸ s.hy),
      (adj u h).ne',fun e => nt (e ▸ h)⟩
  obtain ⟨U,cu,cl,um⟩ := lift_triangle R s.k s.cl mem
  have d (v : R.FVert) := four_demand R s.xy ne xz dt.2 (fun e => nz (e ▸ s.hy))
    (fun e => nonunit dt.1 (e ▸ s.hy)) m v (q v)
  have u (w) (hw : w ∈ U) : R.IsCUnit w ∧ 2 ≤ R.charge w := by
    have h := (um w).mp hw
    obtain ⟨dw,xw⟩ := s.sub _ h
    have yw : ¬ M.Y.Adj y w.val := fun yw =>
      ((short_clique_boundary M).2 x y s.hc.1 s.hy s.xy).1 _ dw ⟨xw,yw⟩
    constructor
    · unfold ProperChargedRestriction.IsCUnit
      rw [d]
      simp [bit,xw,yw,show M.demand w.val = 2 from dw]
    rw [q,s.pos _ h,ite_eq_left (adj _ h)]
    omega
  have few' := s.few dt nt R U mem um (fun h => ((m x).mp h).1 rfl) d
  obtain ⟨v,hv⟩ : ∃ v : R.FVert, v ∉ U := by
    by_contra! h
    have le := card_le_card (show univ ⊆ U from fun v _ => h v)
    rw [card_univ,Fintype.card_coe] at le
    omega
  rcases TripleMarks.Floor.Triangle.residualContacts (R := R) (U := U) size hh cu
      (fun w hw => ⟨(u w hw).1,(le_trans (by decide) (u w hw).2)⟩) cl few' hv with
    ⟨one,_⟩|lists
  · let w : R.FVert := ⟨i,mem hi⟩
    have h := (um w).mpr hi
    have := one w h
    have := (u w h).2
    omega
  apply s.exterior
  intro j hj
  let w : R.FVert := ⟨j,mem hj⟩
  obtain ⟨A,T,_,_,inside,n,sub,_,big⟩ := lists w ((um w).mpr hj)
  refine ⟨T.image Subtype.val,(card_image_of_injective _ Subtype.val_injective).trans n,?_⟩
  intro a ha
  obtain ⟨a,hat,rfl⟩ := mem_image.mp ha
  have big' := big a hat
  rw [d] at big'
  unfold bit at big'
  have ja : M.Y.Adj j a.val := (inside a (sub hat)).2
  have ca : M.IsCenterVert a.val := by
    unfold LoadedMinFailure.IsCenterVert
    split_ifs at big' <;> omega
  refine ⟨ca,fun xa => ?_,ja⟩
  have ma := (mem_z ..).mpr ⟨ca,xa⟩
  have l : M.demand a.val = 3 := s.low ma (s.full_touch ma ⟨j,hj,ja.symm⟩)
  rw [ite_eq_left xa] at big'
  split at big' <;> omega


private lemma absent (s : Charged P x y K) (dt : DX M x t) (nt : t ∉ K)
    (ha : a ∈ outside M x \ K) (i) (hi : i ∈ K) : ¬ M.Y.Adj a i := by
  obtain ⟨h,n⟩ := mem_sdiff.mp ha
  have xa := (out.mp h).1
  rcases classify h with d|c
  · exact no_touch s.hc.1 s.k s.sub s.cl ⟨d,xa⟩ n i hi
  exact s.untouched dt nt ((mem_z ..).mpr ⟨c,xa⟩) i hi

private lemma linked (s : Charged P x y K) (dt : DX M x t) (nt : t ∉ K)
    (hr : r ∈ outside M x \ K) (ha : a ∈ outside M x \ K) (hz : z ∈ outside M x \ K)
    (rz : M.Y.Adj r z) (az : M.Y.Adj a z) (ra : r ≠ a) : M.Y.Adj r a := by
  classical
  by_contra no
  obtain ⟨xr,nr⟩ := out.mp (mem_sdiff.mp hr).1
  obtain ⟨xa,na⟩ := out.mp (mem_sdiff.mp ha).1
  obtain ⟨xz,nz⟩ := out.mp (mem_sdiff.mp hz).1
  obtain ⟨R,top,sz,q,keep,_⟩ := exemptUnits s.mate (mem_sdiff.mp hr).1 (mem_sdiff.mp ha).1
    ra no {x,z} (by simp) (by simp [xz]) (by simp [xr.symm,xa.symm,rz,az]) (by simp [nz])
  rw [card_pair xz.ne] at top
  have hh : R.H ≤ 13 := by omega
  have unit (i) (h : i ∈ K) : ∃ m : i ∈ R.fVerts, R.IsCUnit ⟨i,m⟩ :=
    keep i (s.sub _ h).1 (s.sub _ h).2
      (fun e => (mem_sdiff.mp hr).2 (e ▸ h)) (fun e => (mem_sdiff.mp ha).2 (e ▸ h))
  have sub : K ⊆ R.fVerts := fun i hi => (unit i hi).choose
  obtain ⟨U,cu,cl,um⟩ := lift_triangle R s.k s.cl sub
  have charges (i : R.FVert) (hi : i ∈ U) : R.IsCUnit i ∧ R.charge i = 1 := by
    have h := (um i).mp hi
    refine ⟨(unit _ h).choose_spec,?_⟩
    have nr := mt Adj.symm (s.absent dt nt hr _ h)
    have na := mt Adj.symm (s.absent dt nt ha _ h)
    have ne : i.val ≠ z := fun e => (mem_sdiff.mp hz).2 (e ▸ h)
    rw [q]
    simp [markedQ,s.pos _ h,(s.sub _ h).2.ne',ne,nr,na]
  let E := outside M x \ K
  have size : 6 ≤ E.card := by
    have h := le_card_sdiff K (outside M x)
    have := mateSize s.mate
    rw [s.k] at h
    unfold E
    omega
  have le : 2 ≤ (E ∩ R.fVerts).card := by
    have b := card_le_univ (E ∪ R.fVerts)
    rw [Fintype.card_coe] at b
    have j := card_union_add_card_inter E R.fVerts
    omega
  let B := {w : R.FVert // w ∉ U ∧ ∀ o ∈ U, ¬ R.F.Adj w o}
  have lift (w : ↥(E ∩ R.fVerts)) : ∃ v : B, v.val.val = w.val := by
    obtain ⟨h,m⟩ := mem_inter.mp w.property
    let v : R.FVert := ⟨w.val,m⟩
    exact ⟨⟨v,fun k => (mem_sdiff.mp h).2 ((um v).mp k),
      fun i hi => s.absent dt nt h i.val ((um i).mp hi)⟩,rfl⟩
  choose f hf using lift
  have big : 2 ≤ Nat.card B := by
    have h := Nat.card_le_card_of_injective f (fun u v e => Subtype.ext
      ((hf u).symm.trans ((congrArg (fun w : B => w.val.val) e).trans (hf v))))
    rw [Nat.card_eq_finsetCard] at h
    exact le.trans h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
  have k := (((two_unit_triangles_excess_ge_eighteen M).1 R U cu cl
    (fun i hi => ⟨(charges i hi).1,(charges i hi).2.ge⟩)).2 hh big i hi).1
  exact (by decide : (1 : ℕ) ≠ 2) ((charges i hi).2.symm.trans k)

private lemma exit_mate (hc : C.IsClosedUnit x) (ℓ : Fin 2)
    (f : M.Vert → Prop)
    (step : ∀ a b, a ≠ y → b ≠ y → (C.origLink ℓ x).Adj a b → f a → f b)
    {a b : M.Vert} (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (aa : a ≠ y) (fa : f a) (nb : ¬ f b) :
    ∃ d ∈ spokes C ℓ x, f d.snd ∧
      ((C.tri ℓ).map.rot d).snd = y := by
  classical
  let R := (C.tri ℓ).map.rot
  let T := (spokes C ℓ x).filter fun d => d.snd ≠ y ∧ f d.snd
  obtain ⟨d,hd,n⟩ : ∃ d ∈ T, R d ∉ T := by
    by_contra! h
    let d : (C.tri ℓ).graph.Dart := ⟨(x,a),C.layer_le_tri ℓ ha⟩
    let e : (C.tri ℓ).graph.Dart := ⟨(x,b),C.layer_le_tri ℓ hb⟩
    have orbit (n : ℕ) : (R ^ n) d ∈ T := by
      induction n with
      | zero => exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,ha⟩,aa,fa⟩
      | succ n ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact h _ ih
    obtain ⟨n,hn⟩ := ((C.tri ℓ).map.rot_single_cycle d e rfl).exists_nat_pow_eq
    have hh := orbit n
    rw [show (R ^ n) d = e from hn] at hh
    exact nb (mem_filter.mp hh).2.2
  obtain ⟨hs,u,v⟩ := mem_filter.mp hd
  obtain ⟨h1,g⟩ := move hc ℓ d hs
  refine ⟨d,hs,v,?_⟩
  by_contra r
  exact n (mem_filter.mpr ⟨h1,r,step _ _ u r g v⟩)

private lemma connected_without_mate (hc : C.IsClosedUnit x) (ℓ : Fin 2)
    (f : M.Vert → Prop)
    (step : ∀ a b, a ≠ y → b ≠ y → (C.origLink ℓ x).Adj a b → f a → f b)
    {a b : M.Vert} (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (aa : a ≠ y) (ab : b ≠ y) (fa : f a) : f b := by
  by_contra nb
  obtain ⟨d,hd,h,e⟩ := exit_mate hc ℓ f step ha hb aa fa nb
  obtain ⟨d',hd',h',e'⟩ := exit_mate hc ℓ (fun v => ¬ f v)
    (fun a b ma mb g => mt (step b a mb ma g.symm)) hb ha ab nb (not_not.mpr fa)
  have eq : d = d' := by
    apply (C.tri ℓ).map.rot.injective
    apply Dart.ext
    refine Prod.ext ?_ (e.trans e'.symm)
    simp only [(C.tri ℓ).map.rot_fst]
    exact (mem_filter.mp hd).2.1.trans (mem_filter.mp hd').2.1.symm
  exact h' (eq ▸ h)



private lemma complete (s : Charged P x y K) (dt : DX M x t) (nt : t ∉ K) :
    M.Y.IsClique (↑(outside M x \ K) : Set M.Vert) := by
  classical
  let E := outside M x \ K
  have off (a) (ha : a ∈ E) : M.Y.Adj x a ∧ a ≠ y :=
    ⟨(out.mp (mem_sdiff.mp ha).1).1,fun e => (out.mp (mem_sdiff.mp ha).1).2 (e.symm ▸ s.hy)⟩
  have outer {a} (h : M.Y.Adj x a) (ne : a ≠ y) : a ∈ outside M x :=
    out.mpr ⟨h,fun ua => ne (unitUnique s.hc.1 ua s.hy h s.xy)⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by rw [s.k]; decide)
  obtain ⟨ℓ,xi⟩ := layer_of C (s.sub i hi).2
  have sep (a) (ha : a ∈ E) (xa : (C.layerGraph ℓ).Adj x a) : False := by
    refine (mem_sdiff.mp ha).2 (connected_without_mate s.hc ℓ (· ∈ K) ?_ xi xa
      (fun e => nonunit (s.sub _ hi).1 (e.symm ▸ s.hy)) (off a ha).2 hi)
    intro u v _ nv g h
    by_contra no
    exact s.absent dt nt (mem_sdiff.mpr ⟨outer (edge g).2.1 nv,no⟩) u h (edge g).2.2.symm
  intro a ha b hb ne
  obtain ⟨p,xa⟩ := layer_of C (off a ha).1
  obtain ⟨q,xb⟩ := layer_of C (off b hb).1
  have pl : p ≠ ℓ := fun e => sep a ha (e ▸ xa)
  have ql : q ≠ ℓ := fun e => sep b hb (e ▸ xb)
  have pq : p = q := by omega
  subst q
  have h := connected_without_mate s.hc p (fun v => v ∈ E ∧ (a = v ∨ M.Y.Adj a v))
    (by
      intro u v _ nv g h
      obtain ⟨xu,xv,uv⟩ := edge g
      have mv : v ∈ E :=
        mem_sdiff.mpr ⟨outer xv nv,fun k => s.absent dt nt h.1 v k uv⟩
      refine ⟨mv,or_iff_not_imp_left.mpr ?_⟩
      intro n
      rcases h.2 with e|au
      · exact e.symm ▸ uv
      exact s.linked dt nt ha mv h.1 au uv.symm n)
    xa xb (off a ha).2 (off b hb).2 ⟨ha,.inl rfl⟩
  exact h.2.resolve_left ne


private lemma enough_doubles (s : Charged P x y K) :
    10 ≤ (M.doubles.filter (M.Y.Adj x) \ K).card +
      (M.centers.filter (M.Y.Adj x)).card + 3 := by
  have l := double_count s.hc.1 s.hy s.xy s.zero
  have n := le_card_sdiff K (M.doubles.filter (M.Y.Adj x))
  rw [s.k] at n
  omega

private lemma outer_center (s : Charged P x y K) (hz : z ∈ M.centers.filter (M.Y.Adj x)) :
    z ∈ outside M x \ K := by
  obtain ⟨dz,xz⟩ := (mem_z ..).mp hz
  refine mem_sdiff.mpr ⟨out.mpr ⟨xz,?_⟩,s.excludes dz⟩
  unfold LoadedMinFailure.IsUnitVert
  unfold LoadedMinFailure.IsCenterVert at dz
  omega

private lemma outer_double (ha : a ∈ M.doubles.filter (M.Y.Adj x) \ K) :
    a ∈ outside M x \ K := by
  obtain ⟨h,n⟩ := mem_sdiff.mp ha
  obtain ⟨da,xa⟩ := (mem_d ..).mp h
  exact mem_sdiff.mpr ⟨out.mpr ⟨xa,nonunit da⟩,n⟩

private lemma high_neighbor (s : Charged P x y K)
    (ha : a ∈ M.doubles.filter (M.Y.Adj x) \ K) (hb : b ∈ M.doubles.filter (M.Y.Adj x) \ K)
    (ne : a ≠ b) :
    ∃ z ∈ M.centers.filter (M.Y.Adj x), 4 ≤ M.demand z := by
  obtain ⟨da,xa⟩ := (mem_d ..).mp (mem_sdiff.mp ha).1
  obtain ⟨db,xb⟩ := (mem_d ..).mp (mem_sdiff.mp hb).1
  have dt : DX M x a := ⟨da,xa⟩
  have nt := (mem_sdiff.mp ha).2
  by_contra! low
  obtain ⟨u,v,uv,e⟩ := card_eq_two.mp (show (flanks C x y).card = 2 by
    rw [flank_card,full s.hc s.xy])
  have f (w) (hw : w ∈ ({u,v} : Finset M.Vert)) :
      w ∈ M.centers.filter (M.Y.Adj x) ∧ M.IsLowCenter w ∧ M.Y.Adj y w := by
    obtain ⟨ℓ,h⟩ := (flank_mem ..).mp (e.symm ▸ hw)
    obtain ⟨_,xw,yw⟩ := edge h
    have dw : M.IsCenterVert w := ((unit_edge_loads_le_one M).1 x y s.hc.1 s.hy s.xy).2.2 w xw yw
    have mw := (mem_z ..).mpr ⟨dw,xw⟩
    have low' := low w mw
    refine ⟨mw,?_,yw⟩
    unfold LoadedMinFailure.IsCenterVert at dw
    unfold LoadedMinFailure.IsLowCenter
    omega
  have h4 : 4 ≤ (M.centers.filter (M.Y.Adj x)).card := by
    have n := s.n
    simp only [mem_insert,mem_singleton] at n
    omega
  obtain ⟨t,h⟩ := card_pos.mp
    (show 0 < (M.centers.filter (M.Y.Adj x) \ {u,v}).card by
      have k := le_card_sdiff ({u,v} : Finset M.Vert) (M.centers.filter (M.Y.Adj x))
      rw [card_pair uv] at k
      omega)
  obtain ⟨mt,n⟩ := mem_sdiff.mp h
  simp only [mem_insert,mem_singleton,not_or] at n
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < K.card by rw [s.k]; decide)
  obtain ⟨dr,xr⟩ := s.sub _ hr
  have tE := s.outer_center mt
  have sep := s.absent dt nt tE r hr
  have diff (i) (di : M.IsDoubleVert i) (w) (mw : w ∈ M.centers.filter (M.Y.Adj x)) : i ≠ w := by
    intro k
    subst i
    have d : 3 ≤ M.demand w := ((mem_z ..).mp mw).1
    unfold LoadedMinFailure.IsDoubleVert at di
    omega
  obtain ⟨mu,lu,yu⟩ := f u (by simp)
  obtain ⟨mv,lv,yv⟩ := f v (by simp)
  have sub : ({a,b,u,v} : Finset M.Vert) ⊆ outside M x \ K := by
    exact insert_subset (outer_double ha) (insert_subset (outer_double hb)
      (insert_subset (s.outer_center mu) (singleton_subset_iff.mpr (s.outer_center mv))))
  refine no_four s.hc.1 s.hy s.xy s.large (out.mpr ⟨xr,nonunit dr⟩) (mem_sdiff.mp tE).1
    (by rw [s.pos _ hr]; decide) (diff r dr t mt) (fun e => sep e.symm) {a,b,u,v}
    (by simp [ne,uv,diff _ da _ mu,diff _ db _ mu,diff _ da _ mv,diff _ db _ mv])
    (fun _ hi _ hj => s.complete dt nt (sub hi) (sub hj)) ?_
  intro w hw
  have wr : w ≠ r := fun e => (mem_sdiff.mp (sub hw)).2 (e.symm ▸ hr)
  have xw := (out.mp (mem_sdiff.mp (sub hw)).1).1
  refine ⟨wr,?_,xw,?_⟩
  · simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact diff _ da _ mt
    · exact diff _ db _ mt
    · exact Ne.symm n.1
    · exact Ne.symm n.2
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact .inl da
  · exact .inl db
  · exact .inr ⟨lu,yu⟩
  · exact .inr ⟨lv,yv⟩


private lemma impossible (s : Charged P x y K) : False := by
  let A := M.doubles.filter (M.Y.Adj x) \ K
  have count := s.enough_doubles
  have h45 := s.n
  simp only [mem_insert,mem_singleton] at h45
  have hA : 2 ≤ A.card := by unfold A; omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hA
  obtain ⟨z,hz,high⟩ := s.high_neighbor ha hb ne
  obtain ⟨dz,xz⟩ := (mem_z ..).mp hz
  have zE := s.outer_center hz
  have dt := (mem_d ..).mp (mem_sdiff.mp ha).1
  have nt := (mem_sdiff.mp ha).2
  have all := s.complete dt nt
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < K.card by rw [s.k]; decide)
  obtain ⟨dr,xr⟩ := s.sub _ hr
  have sep := s.absent dt nt zE r hr
  have zr : z ≠ r := fun e => (mem_sdiff.mp zE).2 (e.symm ▸ hr)
  have adj (v) (hv : v ∈ A) : M.Y.Adj z v :=
    all zE (outer_double hv) (by
      have dv : M.demand v = 2 := ((mem_d ..).mp (mem_sdiff.mp hv).1).1
      intro e
      rw [e] at high
      omega)
  have halves := whole_halves C s.hc.1 xz A (by
    intro v hv
    obtain ⟨dv,xv⟩ := (mem_d ..).mp (mem_sdiff.mp hv).1
    obtain ⟨w,hw,vw⟩ : ∃ w ∈ A, v ≠ w := by
      by_cases h : v = a
      · exact ⟨b,hb,h.symm ▸ ne⟩
      exact ⟨a,ha,h⟩
    obtain ⟨dw,xw⟩ := (mem_d ..).mp (mem_sdiff.mp hw).1
    exact ⟨dv,adj v hv,.inl (privatePair s.mate dv dw xv xw
      (all (outer_double hv) (outer_double hw) vw)
      (mem_sdiff.mp zE).1 (out.mpr ⟨xr,nonunit dr⟩) zr sep (adj v hv) (adj w hw))⟩)
  have rate := high_price P x z high
  unfold A at halves
  rcases h45 with h4|h5
  · have k : (8 : ℚ) ≤ centerHalves C z x := by
      exact_mod_cast (show 8 ≤ centerHalves C z x by omega)
    exact s.enough hz (by linarith only [k,rate])
  have k : (6 : ℚ) ≤ centerHalves C z x := by
    exact_mod_cast (show 6 ≤ centerHalves C z x by omega)
  have p := direct_bonus P s.hc s.hp s.ht {z} (singleton_subset_iff.mpr hz) (3/4)
    (by intro u hu; rw [mem_singleton.mp hu]; linarith only [k,rate])
  rw [h5,card_singleton] at p
  norm_num at p
  exact s.fail (le_trans (by norm_num) p)

end Charged


/-- Mated closed owners with four or five centers. A positive double
    triangle either touches a center and pays via the residual contacts,
    or leaves an exterior clique and a high center. -/
theorem mated_four_five_price (P : PreliminaryClassification C) (x : M.Vert)
    (hc : C.IsClosedUnit x) (hm : M.IsMatedUnit x)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (h45 : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5} : Finset ℕ)) :
    2 ≤ ∑ z ∈ M.centers, price P z x := by
  by_cases nf : free M x
  · exact triangle_free_price P x hc hm hp ht h45 nf
  unfold free at nf
  obtain ⟨K,k,sub,cl⟩ := not_not.mp nf
  obtain ⟨priv,_,zero⟩ := mated_four_five_with_triangle_coverage C x hc hm h45 K k sub cl
  obtain ⟨y,hy,xy⟩ := hm.2
  have large : 13 ≤ M.verts.card := by
    have := orderSize C h45
    have := mateSize hm
    omega
  obtain ⟨t,h⟩ : (M.doubles.filter (M.Y.Adj x) \ K).Nonempty := by
    have j := le_card_sdiff K (M.doubles.filter (M.Y.Adj x))
    have := manyDoubles h45
    have := mateSize hm
    exact card_pos.mp (by omega)
  obtain ⟨dt,nt⟩ := mem_sdiff.mp h
  have t' := (mem_d ..).mp dt
  by_cases hz : ∃ i ∈ K, M.load i = 0
  · obtain ⟨_,T,nT,s,adj⟩ := unloaded hc.1 hy xy k sub cl t' nt hz
    have hn : 3 ≤ (M.centers.filter (M.Y.Adj x)).card := by
      simp only [mem_insert,mem_singleton] at h45
      omega
    have p := price_nine P x hc.1 hp ht hn K T k nT s
      (fun i hi => ⟨(sub _ hi).1,priv i hi⟩) adj
    simpa [hc.2.1] using p
  push Not at hz
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by omega)
  have z := zero ⟨i,hi,Nat.pos_of_ne_zero (hz i hi)⟩
  have one (v) (hv : v ∈ K) : M.load v = 1 :=
    (mark_bound hc.1 hy xy large k sub cl (fun j hj => Nat.pos_of_ne_zero (hz j hj)) hv t' nt).1
  by_contra no
  exact Charged.impossible (P := P) (K := K) (x := x) (y := y)
    ⟨hc,hy,xy,hp,ht,h45,large,z,k,sub,cl,priv,one,no⟩


end Mates


theorem mated_price (P : PreliminaryClassification C) (x : M.Vert)
    (hc : C.IsClosedUnit x) (hm : M.IsMatedUnit x)
    (hp : x ∉ P.fourPathOwners) (ht : x ∉ P.identTriOwners)
    (three : 3 ≤ (M.centers.filter (M.Y.Adj x)).card)
    (five : (M.centers.filter (M.Y.Adj x)).card ≤ 5) :
    2 ≤ ∑ z ∈ M.centers, price P z x := by
  by_cases h : (M.centers.filter (M.Y.Adj x)).card = 3
  · exact mated_three_price P x hc hm hp ht h
  apply Mates.mated_four_five_price P x hc hm hp ht
  simp only [mem_insert,mem_singleton]
  omega


end EarthMoon.OwnerAccounts
