import EarthMoon.Allocation.TriangleLists
import EarthMoon.Allocation.SplitAndOpenTriples

/-!
# Open owners with three center neighbors

The cut argument uses the rotation of each completed layer to find an original
corner across every proper cut of the original spokes of an open owner. In a
layer with no missing faces both orientations occur.
-/

namespace EarthMoon.OwnerAccounts.OpenTriple
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x a b z : M.Vert} {ℓ : Fin 2}

section Rotation

variable (C) (ℓ : Fin 2)

private lemma face_src (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ d).fst = d.snd :=
  (C.tri ℓ).map.rot_fst d.symm

private lemma face_cube (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d)) = d :=
  (C.tri ℓ).facePerm_cubed d

private lemma face_end (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ (C.facePerm ℓ d)).snd = d.fst := by
  rw [← face_src, face_cube]

private lemma layer_le (ℓ : Fin 2) : C.layerGraph ℓ ≤ M.Y := by
  rw [← C.layers_sup]
  fin_cases ℓ
  · exact le_sup_left
  · exact le_sup_right

private noncomputable def spokes (ℓ : Fin 2) (x : M.Vert) :=
  univ.filter fun d : (C.tri ℓ).graph.Dart =>
    d.fst = x ∧ (C.layerGraph ℓ).Adj x d.snd

private lemma spoke_mem {ℓ : Fin 2} {d : (C.tri ℓ).graph.Dart} :
    d ∈ spokes C ℓ x ↔ d.fst = x ∧ (C.layerGraph ℓ).Adj x d.snd := by simp [spokes]

private lemma spoke_image (ℓ : Fin 2) (x : M.Vert) (A : Finset M.Vert) :
    ((spokes C ℓ x).filter (fun d => d.snd ∈ A)).card =
      (A.filter ((C.layerGraph ℓ).Adj x)).card := by
  apply card_bij (fun d _ => d.snd)
  · intro d hd
    obtain ⟨h,a⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨a,((spoke_mem C).mp h).2⟩
  · intro d hd e he h
    exact Dart.ext _ _ (Prod.ext
      (((spoke_mem C).mp (mem_filter.mp hd).1).1.trans
       ((spoke_mem C).mp (mem_filter.mp he).1).1.symm) h)
  · intro y hy
    obtain ⟨a,h⟩ := mem_filter.mp hy
    exact ⟨⟨(x,y),C.layer_le_tri ℓ h⟩,mem_filter.mpr ⟨(spoke_mem C).mpr ⟨rfl,h⟩,a⟩,rfl⟩

private lemma spoke_card (ℓ : Fin 2) (x : M.Vert) :
    (spokes C ℓ x).card = deg (C.layerGraph ℓ) x := by
  have h : univ.filter ((C.layerGraph ℓ).Adj x) = (C.layerGraph ℓ).neighborFinset x := by ext; simp
  simpa only [mem_univ,filter_true,h,card_neighborFinset_eq_degree,deg, Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using spoke_image C ℓ x univ

private lemma whole_count (ℓ : Fin 2) (x : M.Vert) :
    ((spokes C ℓ x).filter (C.IsWhollyOriginalDart ℓ)).card =
      C.whollyOriginalFacesAt ℓ x := by
  rw [TwoLayerCompletion.whollyOriginalFacesAt,Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext d
  simp only [mem_filter,spoke_mem,mem_univ,true_and]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.1 ▸ h.2.1⟩,h.2⟩⟩

private lemma exit_spoke (a b : M.Vert) (A : M.Vert → Prop)
    (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (pa : A a) (nb : ¬ A b) :
    ∃ d ∈ spokes C ℓ x, A d.snd ∧
      ((C.tri ℓ).map.rot.symm d ∉ spokes C ℓ x ∨ ¬ A ((C.tri ℓ).map.rot.symm d).snd) := by
  let T := C.tri ℓ
  let da : T.graph.Dart := ⟨(x,a), C.layer_le_tri ℓ ha⟩
  let db : T.graph.Dart := ⟨(x,b), C.layer_le_tri ℓ hb⟩
  by_contra! hn
  obtain ⟨n, hn'⟩ := (T.map.rot_single_cycle db da rfl).exists_nat_pow_eq
  have next (k : ℕ) (hk : (T.map.rot ^ k) db = da) : A db.snd := by
    have close (k : ℕ) (d : T.graph.Dart)
        (h : (T.map.rot ^ k) d ∈ spokes C ℓ x ∧ A ((T.map.rot ^ k) d).snd) :
        d ∈ spokes C ℓ x ∧ A d.snd := by
      induction k with
      | zero => exact h
      | succ k ih =>
        apply ih
        rw [pow_succ',Equiv.Perm.mul_apply] at h
        simpa only [T,Equiv.symm_apply_apply] using hn _ h.1 h.2
    exact (close k db (hk.symm ▸ show da ∈ spokes C ℓ x ∧ A da.snd from
      ⟨(spoke_mem C).mpr ⟨rfl,ha⟩,pa⟩)).2
  exact nb (next n hn')

private lemma step {d : (C.tri ℓ).graph.Dart}
    (hd : d ∈ spokes C ℓ x) (ho : C.IsWhollyOriginalDart ℓ d) :
    let e := (C.tri ℓ).map.rot.symm d
    e ∈ spokes C ℓ x ∧ (C.origLink ℓ x).Adj d.snd e.snd := by
  intro e
  have eq : e = (C.facePerm ℓ (C.facePerm ℓ d)).symm :=
    (Equiv.symm_apply_eq _).mpr (face_cube C ℓ d).symm
  have hx := ((spoke_mem C).mp hd).1
  have h := ho.2.1
  rw [face_src] at h
  rw [eq,spoke_mem]
  have hf := ho.2.2
  rw [face_end,hx] at hf
  refine ⟨⟨(face_end C ℓ d).trans hx,hf.symm⟩,?_,.inl ⟨d,hx,ho,rfl,rfl⟩⟩
  change d.snd ≠ (C.facePerm ℓ (C.facePerm ℓ d)).fst
  rw [face_src]
  exact h.ne

private lemma break_count (x : M.Vert) :
    ((spokes C ℓ x).filter (fun d => ¬ C.IsWhollyOriginalDart ℓ d)).card =
      C.fLayer ℓ x := by
  have h := card_filter_add_card_filter_not (s := spokes C ℓ x) (C.IsWhollyOriginalDart ℓ)
  rw [whole_count,spoke_card] at h
  unfold TwoLayerCompletion.fLayer
  omega

private lemma cut (A : M.Vert → Prop) (hf : C.fLayer ℓ x ≤ 1)
    (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (pa : A a) (nb : ¬ A b) :
    ∃ r s, (C.layerGraph ℓ).Adj x r ∧ (C.layerGraph ℓ).Adj x s ∧
      A r ∧ ¬ A s ∧ (C.origLink ℓ x).Adj r s := by
  obtain ⟨d,hd,pd,nd⟩ := exit_spoke C ℓ a b A ha hb pa nb
  obtain ⟨e,he,ne,pe⟩ := exit_spoke C ℓ b a (fun v => ¬ A v) hb ha nb (not_not.mpr pa)
  by_cases h : C.IsWhollyOriginalDart ℓ d
  · obtain ⟨hs,adj⟩ := step C ℓ hd h
    exact ⟨_,_,((spoke_mem C).mp hd).2,((spoke_mem C).mp hs).2,pd,
      nd.resolve_left (not_not.mpr hs),adj⟩
  by_cases k : C.IsWhollyOriginalDart ℓ e
  · obtain ⟨hs,adj⟩ := step C ℓ he k
    exact ⟨_,_,((spoke_mem C).mp hs).2,((spoke_mem C).mp he).2,
      not_not.mp (pe.resolve_left (not_not.mpr hs)),ne,adj.symm⟩
  rw [← break_count] at hf
  have de := card_le_one.mp hf d (mem_filter.mpr ⟨hd,h⟩) e (mem_filter.mpr ⟨he,k⟩)
  exact (ne (de ▸ pd)).elim

end Rotation

private def Quiet (M : LoadedMinFailure D) (x u : M.Vert) : Prop :=
  ∀ r s, M.Y.Adj x r → M.Y.Adj x s → M.Y.Adj u r → M.Y.Adj u s →
    r ≠ s → M.Y.Adj r s

private def group (M : LoadedMinFailure D) (z a r : M.Vert) : Prop :=
  r ≠ z ∧ (a = r ∨ M.Y.Adj a r)

private lemma group_exit (q : ∀ u, M.Y.Adj x u → u ≠ z → Quiet M x u)
    (ha : M.Y.Adj x a) (hs : M.Y.Adj x b)
    {r : M.Vert} (hr : M.Y.Adj x r) (ar : group M z a r) (nb : ¬group M z a b)
    (rb : M.Y.Adj r b) : b = z := by
  by_contra h
  apply nb
  refine ⟨h,or_iff_not_imp_left.mpr (fun ne => ?_)⟩
  rcases ar.2 with rfl|e
  · exact rb
  exact q r hr ar.1 a b ha hs e.symm rb ne

private lemma group_disjoint (q : ∀ u, M.Y.Adj x u → u ≠ z → Quiet M x u)
    (ha : M.Y.Adj x a) (hb : M.Y.Adj x b) (ab : a ≠ b) (n : ¬ M.Y.Adj a b)
    {r : M.Vert} (hr : M.Y.Adj x r) (ar : group M z a r) (br : group M z b r) :
    False := by
  apply n
  rcases ar.2 with rfl|e
  · exact (br.2.resolve_left ab.symm).symm
  rcases br.2 with rfl|f
  · exact e
  exact q r hr ar.1 a b ha hb e.symm f.symm ab

private lemma link_edges (C : TwoLayerCompletion M) (ℓ : Fin 2) (x z w : M.Vert)
    (h : (C.origLink ℓ x).Adj z w) :
    (C.layerGraph ℓ).Adj x w ∧ M.Y.Adj z w := by
  have face (d : (C.tri ℓ).graph.Dart) (ho : C.IsWhollyOriginalDart ℓ d) :
      (C.layerGraph ℓ).Adj d.fst d.snd ∧ M.Y.Adj d.snd (C.facePerm ℓ (C.facePerm ℓ d)).fst ∧
      (C.layerGraph ℓ).Adj d.fst (C.facePerm ℓ (C.facePerm ℓ d)).fst := by
    have h₁ := layer_le C ℓ ho.2.1
    have h₂ := ho.2.2
    rw [face_src] at h₁
    rw [face_end] at h₂
    exact ⟨ho.1, by rw [face_src]; exact h₁, h₂.symm⟩
  rcases h.2 with ⟨d,rfl,ho,rfl,rfl⟩ | ⟨d,rfl,ho,rfl,rfl⟩
  · exact ⟨(face d ho).2.2,(face d ho).2.1⟩
  · exact ⟨(face d ho).1,(face d ho).2.1.symm⟩

private lemma touches_pivot (q : ∀ u, M.Y.Adj x u → u ≠ z → Quiet M x u)
    (hf : C.fLayer ℓ x ≤ 1) (ha : (C.layerGraph ℓ).Adj x a)
    (az : a ≠ z) (hb : (C.layerGraph ℓ).Adj x b) (nb : ¬group M z a b) :
    (C.layerGraph ℓ).Adj x z ∧ M.Y.Adj z a ∧
      ∃ r, (C.origLink ℓ x).Adj z r ∧ group M z a r := by
  obtain ⟨r,s,hr,hs,ar,ns,rs⟩ := cut C ℓ (group M z a) hf ha hb ⟨az,.inl rfl⟩ nb
  have yr := layer_le C ℓ hr
  have ya := layer_le C ℓ ha
  have ys := layer_le C ℓ hs
  have e := (link_edges C ℓ x r s rs).2
  obtain rfl := group_exit q ya ys yr ar ns e
  refine ⟨hs,?_,r,rs.symm,ar⟩
  rcases ar.2 with rfl|ra
  · exact e.symm
  exact q r yr ar.1 s a ys ya e ra.symm az.symm

private lemma group_exit_cycle (q : ∀ u, M.Y.Adj x u → u ≠ z → Quiet M x u)
    (hf : C.fLayer ℓ x = 0) (ha : (C.layerGraph ℓ).Adj x a)
    (az : a ≠ z) (hb : (C.layerGraph ℓ).Adj x b) (nb : ¬group M z a b) :
    ∃ d ∈ spokes C ℓ x, group M z a d.snd ∧
      ((C.tri ℓ).map.rot.symm d).fst = x ∧ ((C.tri ℓ).map.rot.symm d).snd = z := by
  obtain ⟨d,hd,ar,ns⟩ := exit_spoke C ℓ a b (group M z a) ha hb ⟨az,.inl rfl⟩ nb
  have h : C.IsWhollyOriginalDart ℓ d := by
    by_contra n
    rw [← break_count,card_eq_zero] at hf
    exact notMem_empty d (hf ▸ mem_filter.mpr ⟨hd,n⟩)
  obtain ⟨hs,rs⟩ := step C ℓ hd h
  refine ⟨d,hd,ar,((spoke_mem C).mp hs).1,?_⟩
  exact group_exit q (layer_le C ℓ ha)
    (layer_le C ℓ ((spoke_mem C).mp hs).2)
    (layer_le C ℓ ((spoke_mem C).mp hd).2) ar
    (ns.resolve_left (not_not.mpr hs)) (link_edges C ℓ x _ _ rs).2

private lemma two_neighbors {G : SimpleGraph M.Vert}
    (ha : G.Adj z a) (hb : G.Adj z b) (ab : a ≠ b) : 2 ≤ deg G z := by
  classical
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree]
  exact one_lt_card.mpr ⟨a,(mem_neighborFinset _ _ _).mpr ha,
    b,(mem_neighborFinset _ _ _).mpr hb,ab⟩

private lemma pivot (q : ∀ u, M.Y.Adj x u → u ≠ z → Quiet M x u)
    (hf : C.fLayer ℓ x ≤ 1) (ha : (C.layerGraph ℓ).Adj x a)
    (hb : (C.layerGraph ℓ).Adj x b) (az : a ≠ z) (bz : b ≠ z)
    (ab : a ≠ b) (n : ¬M.Y.Adj a b) :
    C.fLayer ℓ x = 1 ∧ (C.layerGraph ℓ).Adj x z ∧
      (∀ w, (C.layerGraph ℓ).Adj x w → w ≠ z → M.Y.Adj z w) ∧
      2 ≤ deg (C.origLink ℓ x) z := by
  have na : ¬group M z b a := fun h => n (h.2.resolve_left ab.symm).symm
  have nb : ¬group M z a b := fun h => n (h.2.resolve_left ab)
  have d := fun {r} => group_disjoint (r := r) q (layer_le C ℓ ha) (layer_le C ℓ hb) ab n
  obtain ⟨hz,_,r,zr,ar⟩ := touches_pivot q hf ha az hb nb
  obtain ⟨_,_,s,zs,bs⟩ := touches_pivot q hf hb bz ha na
  refine ⟨?_,hz,?_,two_neighbors zr zs ?_⟩
  · by_contra hn
    have h : C.fLayer ℓ x = 0 := by omega
    obtain ⟨u,hu,au,xu,zu⟩ := group_exit_cycle q h ha az hb nb
    obtain ⟨v,_,bv,xv,zv⟩ := group_exit_cycle q h hb bz ha na
    obtain rfl : u = v := (C.tri ℓ).map.rot.symm.injective
      (Dart.ext _ _ (Prod.ext (xu.trans xv.symm) (zu.trans zv.symm)))
    exact d (layer_le C ℓ ((spoke_mem C).mp hu).2) au bv
  · intro w hw ne
    exact (touches_pivot q hf hw ne hz (fun g => g.1 rfl)).2.1
  · rintro rfl
    exact d (layer_le C ℓ (link_edges C ℓ _ _ _ zr).1) ar bs

noncomputable def commonDoubles (M : LoadedMinFailure D) (x z : M.Vert) : Finset M.Vert := by
  classical exact (M.doubles.filter (M.Y.Adj z)).filter (M.Y.Adj x)

private lemma low_bounds (hi : M.IsIsolatedUnit x) (hz : M.IsLowCenter z)
    (xz : M.Y.Adj x z) (hq : ¬Quiet M x z) :
    M.unitDeg z ≤ 3 ∧ (4 ≤ (commonDoubles M x z).card → M.unitDeg z ≤ 1) := by
  unfold Quiet at hq
  push Not at hq
  obtain ⟨r,s,xr,xs,zr,zs,rs,na⟩ := hq
  have nr : ¬M.IsUnitVert r := fun e => hi.2 _ e xr
  have ns : ¬M.IsUnitVert s := fun e => hi.2 _ e xs
  let A := univ.filter fun w : M.Vert => w ∉ ({r,s,x} : Finset M.Vert) ∧
    ((M.IsUnitVert w ∧ M.Y.Adj z w) ∨ (M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w))
  have h := ((attached_leaf_zero_charge_and_low_common_pair M).2
    x z r s hi.1 hz xz nr ns rs na xr xs zr zs).2
  rcases h with h|h
  · change A.card ≤ 2 at h
    let U := NFinset M.Y z ∩ M.units
    have disj : Disjoint U (commonDoubles M x z) := by
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      have hu : M.demand w = 1 := (mem_filter.mp (mem_inter.mp hw).2).2
      have hd : M.demand w = 2 :=
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hw').1).1).2
      omega
    have hu : U ⊆ insert x A := by
      intro u hu
      obtain ⟨hzu,hu⟩ := mem_inter.mp hu
      have e := (mem_filter.mp hu).2
      by_cases ux : u = x
      · exact mem_insert.mpr (.inl ux)
      refine mem_insert_of_mem (mem_filter.mpr
        ⟨mem_univ _,?_,.inl ⟨e,(mem_neighborFinset _ _ _).mp hzu⟩⟩)
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun k => nr (k ▸ e),fun k => ns (k ▸ e),ux⟩
    have sub : U ∪ commonDoubles M x z ⊆ insert r (insert s (insert x A)) := by
      intro u he
      rcases mem_union.mp he with he|he
      · exact mem_insert_of_mem (mem_insert_of_mem (hu he))
      obtain ⟨hzu,hxu⟩ := mem_filter.mp he
      obtain ⟨hd,hzu⟩ := mem_filter.mp hzu
      by_cases k : u ∈ ({r,s,x} : Finset M.Vert)
      · simp only [mem_insert,mem_singleton] at *
        tauto
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_filter.mpr ⟨mem_univ _,k,.inr ⟨(mem_filter.mp hd).2,hzu,hxu⟩⟩)))
    have n := card_le_card sub
    rw [card_union_of_disjoint disj] at n
    have := card_le_card hu
    have := card_insert_le x A
    have := card_insert_le s (insert x A)
    have := card_insert_le r (insert s (insert x A))
    change U.card ≤ 3 ∧ (_ → U.card ≤ 1)
    omega
  · have := h.2.1
    omega

private structure Local (C : TwoLayerCompletion M) (x : M.Vert) : Prop where
  iso : M.IsIsolatedUnit x
  three : (M.centers.filter (M.Y.Adj x)).card = 3
  op : C.IsOpenUnit x
  nj : x ∉ C.setJ
  pos : 0 < M.load x
  least : ∀ i, M.Y.Adj x i → M.load x ≤ M.load i
  crowded : 2 ≤ crowdedCount M x

private lemma Local.kind (h : Local C x) {i : M.Vert} (xi : M.Y.Adj x i) :
    i ∈ M.centers ∨ M.IsDoubleVert i := by
  have hv := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i).1
  have nt : M.demand i ≠ 1 := fun e => h.iso.2 i e xi
  by_cases e : 3 ≤ M.demand i
  · exact .inl (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact .inr (show M.demand i = 2 by omega)

private lemma Local.doubles (h : Local C x) :
    (M.doubles.filter (M.Y.Adj x)).card + M.load x = 8 := by
  have hd := h.iso.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hd
  have eq : univ.filter (M.Y.Adj x) =
      (M.centers.filter (M.Y.Adj x)) ∪ (M.doubles.filter (M.Y.Adj x)) := by
    ext i
    simp only [mem_union,mem_filter,mem_univ,true_and,LoadedMinFailure.doubles]
    exact ⟨fun xi => (h.kind xi).imp (fun he => ⟨he,xi⟩) (fun he => ⟨he,xi⟩),
      fun e => e.elim And.right And.right⟩
  have dis : Disjoint (M.centers.filter (M.Y.Adj x)) (M.doubles.filter (M.Y.Adj x)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have : 3 ≤ M.demand i := (mem_filter.mp (mem_filter.mp hi).1).2
    have : M.demand i = 2 := (mem_filter.mp (mem_filter.mp hj).1).2
    omega
  have dg : (univ.filter (M.Y.Adj x)).card = deg M.Y x := by
    rw [show univ.filter (M.Y.Adj x) = M.Y.neighborFinset x by ext; simp,
      card_neighborFinset_eq_degree,deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  rw [← dg,eq,card_union_of_disjoint dis,h.three] at hd
  omega

private lemma Local.quiet (h : Local C x) : ∃ z ∈ M.centers.filter (M.Y.Adj x),
    ∀ u, M.Y.Adj x u → u ≠ z → Quiet M x u := by
  let N := M.centers.filter (M.Y.Adj x)
  let B := N.filter (fun z => M.IsLowCenter z ∧ 4 ≤ M.unitDeg z)
  have hn : N.card = 3 := h.three
  have hb : 2 ≤ B.card := h.crowded
  have hsub : B ⊆ N := filter_subset _ _
  obtain ⟨z,hz,he⟩ : ∃ z ∈ N, ∀ u ∈ N, u ≠ z → u ∈ B := by
    by_cases e : (N \ B).Nonempty
    · obtain ⟨z,hz⟩ := e
      have k : (N \ B).card ≤ 1 := by rw [card_sdiff_of_subset hsub]; omega
      exact ⟨z,(mem_sdiff.mp hz).1,fun u hu ne =>
        Classical.byContradiction (fun n => ne (card_le_one.mp k u (mem_sdiff.mpr ⟨hu,n⟩) z hz))⟩
    · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < N.card by omega)
      exact ⟨z,hz,fun u hu _ => Classical.byContradiction (fun n => e ⟨u,mem_sdiff.mpr ⟨hu,n⟩⟩)⟩
  refine ⟨z,hz,?_⟩
  intro u xu ne
  rcases h.kind xu with hu|hu
  · obtain ⟨_,hz,hl⟩ := mem_filter.mp (he u (mem_filter.mpr ⟨hu,xu⟩) ne)
    exact Classical.byContradiction fun n => by have := (low_bounds h.iso hz xu n).1; omega
  · intro r s xr xs ur us rs
    by_contra n
    have := (unit_double_two_mark_deletion M x u r s h.iso.1 hu xu rs n xr xs ur us).1
    have := h.pos
    have := h.least _ xr
    have := h.least _ xs
    omega

private lemma Local.large (h : Local C x) :
    ∃ ℓ : Fin 2, ∃ a b : M.Vert, (C.layerGraph ℓ).Adj x a ∧ (C.layerGraph ℓ).Adj x b ∧
      M.IsDoubleVert a ∧ M.IsDoubleVert b ∧ a ≠ b ∧ ¬ M.Y.Adj a b ∧
      5 ≤ (M.doubles.filter ((C.layerGraph ℓ).Adj x)).card + M.load x := by
  classical
  let K := fun ℓ => M.doubles.filter ((C.layerGraph ℓ).Adj x)
  have s : (M.doubles.filter (M.Y.Adj x)) ⊆ K 0 ∪ K 1 := by
    intro u hu
    obtain ⟨hu,xu⟩ := mem_filter.mp hu
    rw [← C.layers_sup, sup_adj] at xu
    simpa only [K,mem_union,mem_filter,hu,true_and] using xu
  have cnt := (card_le_card s).trans (card_union_le _ _)
  have := h.doubles
  have hg : M.load x ≤ 2 := by
    by_cases e : 2 ≤ M.load x
    · exact ((open_triples_no_optional_breaks_coverage C x h.op h.nj h.three).2.1
        h.iso e h.least).le
    · omega
  obtain ⟨ℓ,hl⟩ : ∃ ℓ, 5 ≤ (K ℓ).card + M.load x := by
    by_contra! n
    have := n 0
    have := n 1
    have := h.pos
    omega
  have sub (i) (hi : i ∈ K ℓ) : M.IsDoubleVert i ∧ M.Y.Adj x i :=
    ⟨(mem_filter.mp (mem_filter.mp hi).1).2,layer_le C ℓ (mem_filter.mp hi).2⟩
  have nc : ¬ M.Y.IsClique (K ℓ : Set M.Vert) := by
    intro hc
    have hn := unit_double_neighbors_clique_le_three M x h.iso.1 _ sub hc
    obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := two_lt_card.mp
      (show 2 < (K ℓ).card by omega)
    have hd := local_min_load_two_double_matching M x h.iso (by omega)
      h.least u (sub _ hu).1 (sub _ hu).2
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at hd
    exact vw (congrArg Subtype.val (hd.elim
      ⟨v,(sub _ hv).1,(sub _ hv).2,hc hu hv uv⟩ ⟨w,(sub _ hw).1,(sub _ hw).2,hc hu hw uw⟩))
  by_contra! n
  apply nc
  intro a ha b hb ne
  exact Classical.byContradiction fun na =>
    (not_lt.mpr hl) (n ℓ a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
      (sub _ ha).1 (sub _ hb).1 ne na)

private lemma Local.le_one (h : Local C x) (ℓ : Fin 2) : C.fLayer ℓ x ≤ 1 := by
  have hf := h.op.2.1
  unfold TwoLayerCompletion.f at hf
  fin_cases ℓ <;> simp <;> omega

private lemma Local.layer_split (h : Local C x) :
    ∃ ℓ : Fin 2, ∃ z ∈ M.centers.filter (M.Y.Adj x),
      C.fLayer ℓ x = 1 ∧ (C.layerGraph ℓ).Adj x z ∧
      C.spokeOrigFaces x z = 2 ∧ ¬ Quiet M x z ∧
      5 ≤ (commonDoubles M x z).card + M.load x ∧
      5 ≤ (M.doubles.filter ((C.layerGraph ℓ).Adj x)).card + M.load x ∧
      ∀ u, M.Y.Adj x u → u ≠ z → Quiet M x u := by
  obtain ⟨ℓ,a,b,ha,hb,da,db,ab,na,s⟩ := h.large
  obtain ⟨z,hz,q⟩ := h.quiet
  have hd : 3 ≤ M.demand z := (mem_filter.mp (mem_filter.mp hz).1).2
  have ne (w) (hw : M.IsDoubleVert w) : w ≠ z := by
    intro he
    have : M.demand z = 2 := he ▸ hw
    omega
  obtain ⟨hf,ez,t,dg⟩ := pivot q (h.le_one ℓ) ha hb (ne _ da) (ne _ db) ab na
  refine ⟨ℓ,z,hz,hf,ez,?_,?_,?_,s,q⟩
  · have := spoke_bound C x z
    unfold TwoLayerCompletion.spokeOrigFaces at *
    rw [Fin.sum_univ_two] at *
    fin_cases ℓ <;> simp only [Fin.zero_eta,Fin.mk_one] at dg <;> omega
  · intro he
    exact na (he a b (layer_le C ℓ ha) (layer_le C ℓ hb) (t _ ha (ne _ da)) (t _ hb (ne _ db)) ab)
  · refine s.trans (Nat.add_le_add_right (card_le_card ?_) _)
    intro w hw
    obtain ⟨hw,xw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,t _ xw (ne _ (mem_filter.mp hw).2)⟩,layer_le C ℓ xw⟩

private lemma degree_layer (C : TwoLayerCompletion M) (ℓ : Fin 2) (x z : M.Vert) :
    deg (C.origLink ℓ x) z ≤ C.spokeOrigFaces x z := by
  unfold TwoLayerCompletion.spokeOrigFaces
  exact single_le_sum (f := fun ℓ => deg (C.origLink ℓ x) z)
    (fun _ _ => Nat.zero_le _) (mem_univ ℓ)

private lemma full_cycle (hf : C.fLayer ℓ x = 0) (ha : (C.layerGraph ℓ).Adj x a) :
    2 ≤ deg (C.origLink ℓ x) a := by
  simpa [ha,hf,filter_singleton] using layer_face_count C x ℓ {a}

private lemma Local.positive (h : Local C x)
    (hf : C.fLayer ℓ x = 1) (hz : (C.layerGraph ℓ).Adj x z)
    (jz : C.spokeOrigFaces x z = 2) (xa : M.Y.Adj x a) :
    1 ≤ C.spokeOrigFaces x a := by
  by_cases e : a = z
  · rw [e,jz]; decide
  by_cases ha : (C.layerGraph ℓ).Adj x a
  · obtain ⟨r,s,_,_,rfl,_,rs⟩ := cut C ℓ (fun r => a = r) hf.le ha hz rfl e
    refine le_trans ?_ (degree_layer C ℓ x a)
    classical
    rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨s,(mem_neighborFinset _ _ _).mpr rs⟩
  · have hg := h.op.2.1
    unfold TwoLayerCompletion.f at hg
    rw [← C.layers_sup, sup_adj] at xa
    fin_cases ℓ
    · change C.fLayer 0 x = 1 at hf
      exact le_trans (by decide : 1 ≤ 2) ((full_cycle (by omega) (xa.resolve_left ha)).trans
        (degree_layer C 1 x a))
    · change C.fLayer 1 x = 1 at hf
      exact le_trans (by decide : 1 ≤ 2) ((full_cycle (by omega) (xa.resolve_right ha)).trans
        (degree_layer C 0 x a))

private lemma Local.price_at (h : Local C x) (W : Witnesses P)
    (hz : z ∈ M.centers.filter (M.Y.Adj x))
    (jz : C.spokeOrigFaces x z = 2) (nq : ¬Quiet M x z) :
    1/2 ≤ price P z x ∧
      (4 ≤ (commonDoubles M x z).card → (price P z x < 2/3 → M.demand z = 4 ∧
        7/12 ≤ price P z x ∧ (claims M z x).card < 2)) := by
  have xz := (mem_filter.mp hz).2
  have hd : 3 ≤ M.demand z := (mem_filter.mp (mem_filter.mp hz).1).2
  have fm : (flanks C x z ∩ M.units).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro w hw
    obtain ⟨hw,hu⟩ := mem_inter.mp hw
    obtain ⟨ℓ,hh⟩ := (flank_mem C x z w).mp hw
    exact h.iso.2 _ (mem_filter.mp hu).2 (turn_corner C ℓ x z w hh).2.2.1.symm
  have hh : 4 ≤ centerHalves C z x := by
    have := flank_halves C h.iso.1 xz
    omega
  have hal := Nat.cast_le (α := ℚ) |>.mpr hh
  push_cast at hal
  unfold price
  split
  · split
    · next e =>
      have rais : x ∈ raisedSpokes C z :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.iso.1⟩,hh,h.pos.trans_le (h.least _ xz)⟩
      have book : (0 : ℚ) ≤ if (x,z) ∈ reserveList P then 1/4 else 0 := by split <;> norm_num
      simp only [fourPrice,rais,↓reduceIte]
      refine ⟨by linarith only [hal,book],fun _ hp => ⟨e,by linarith only [hal,book],?_⟩⟩
      have hw := whole_halves C h.iso.1 xz (claims M z x) (fun w hw => by
        obtain ⟨zw,dw,hw⟩ := mem_claims.mp hw
        exact ⟨dw,zw,hw⟩)
      by_contra! n
      have hk : (6:ℚ) ≤ centerHalves C z x := by exact_mod_cast
        (show 6 ≤ centerHalves C z x by omega)
      linarith only [hk,hp,book]
    · exact ⟨by linarith only [hal],fun _ hp => by linarith only [hal,hp]⟩
  · next e =>
    obtain ⟨le,le'⟩ := low_bounds h.iso (show M.demand z = 3 by omega) xz nq
    have np : x ∉ P.fourPathOwners := fun p => by
      have := (W.path _ p).2.1
      have := h.three
      omega
    have nt : x ∉ P.identTriOwners := fun p => by
      have := (W.tri _ p).2.1
      have := h.three
      omega
    have lc : lowSixths C z x ≤ cost P z x := by
      simp only [cost,directSixths,xz.symm,np,nt,not_false_eq_true,and_self,or_true,↓reduceIte]
      exact le_max_right _ _
    have lp : 0 ≤ listPay (lists P) z x := le_trans (by positivity) (list_min _ _ _)
    have hld : 1 ≤ M.unitDeg z := by
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr xz.symm,
        mem_filter.mpr ⟨mem_univ _,h.iso.1⟩⟩⟩
    have st : 3 ≤ cost P z x ∧ (4 ≤ (commonDoubles M x z).card → 4 ≤ cost P z x) := by
      simp only [lowSixths,jz,fm,and_self,le,or_true,↓reduceIte] at lc
      split_ifs at lc <;> omega
    constructor
    · have hl := Nat.cast_le (α := ℚ) |>.mpr st.1
      push_cast at hl
      linarith only [hl,lp]
    · intro n hp
      have hl := Nat.cast_le (α := ℚ) |>.mpr (st.2 n)
      push_cast at hl
      exfalso
      linarith only [hl,lp,hp]

private lemma Local.other_centers (h : Local C x) (W : Witnesses P)
    (hf : C.fLayer ℓ x = 1) (ez : (C.layerGraph ℓ).Adj x z)
    (hz : z ∈ M.centers.filter (M.Y.Adj x))
    (jz : C.spokeOrigFaces x z = 2) (nq : ¬Quiet M x z)
    (hp : (∑ w ∈ M.centers, price P w x) < 1) :
    price P z x < 2/3 ∧
      ∀ w ∈ M.centers.filter (M.Y.Adj x), w ≠ z → C.spokeOrigFaces x w = 1 := by
  let N := M.centers.filter (M.Y.Adj x)
  have np : x ∉ P.fourPathOwners := fun p => by
    have := (W.path _ p).2.1
    have := h.three
    omega
  have nt : x ∉ P.identTriOwners := fun p => by
    have := (W.tri _ p).2.1
    have := h.three
    omega
  have pos (w) (hw : w ∈ N) := h.positive hf ez jz (mem_filter.mp hw).2
  have basic (w) (hw : w ∈ N) :=
    price_direct P x h.iso.1 np nt w (mem_filter.mp hw).2
  have one (w) (hw : w ∈ N) : (1:ℚ) / 6 ≤ price P w x := by
    refine le_trans ?_ (basic w hw)
    exact div_le_div_of_nonneg_right (by exact_mod_cast pos w hw) (by norm_num)
  have low : (∑ w ∈ N, price P w x) < 1 := lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => price_nonneg P _ _)) hp
  rw [← add_sum_erase N _ hz] at low
  have ct : (N.erase z).card = 2 := by rw [card_erase_of_mem hz,h.three]
  constructor
  · have k := sum_le_sum (s := N.erase z) (fun w hw => one w (mem_erase.mp hw).2)
    rw [sum_const,ct,nsmul_eq_mul] at k
    push_cast at k
    linarith only [low,k]
  · intro w hw ne
    have wz := mem_erase.mpr ⟨ne,hw⟩
    rw [← add_sum_erase _ _ wz] at low
    have k := sum_le_sum (s := (N.erase z).erase w)
      (fun t ht => one t (mem_erase.mp (mem_erase.mp ht).2).2)
    rw [sum_const,card_erase_of_mem wz,ct,show 2-1 = 1 by rfl,one_smul] at k
    have u := (h.price_at W hz jz nq).1
    have l : (C.spokeOrigFaces x w : ℚ) < 2 := by
      linarith only [low,k,u,basic _ hw]
    have hl : C.spokeOrigFaces x w < 2 := by exact_mod_cast l
    have := pos w hw
    omega

private lemma Local.unit_load (h : Local C x) (W : Witnesses P)
    (hf : C.fLayer ℓ x = 1) (ez : (C.layerGraph ℓ).Adj x z)
    (hz : z ∈ M.centers.filter (M.Y.Adj x))
    (jz : C.spokeOrigFaces x z = 2) (nq : ¬Quiet M x z)
    (hp : (∑ w ∈ M.centers, price P w x) < 1) :
    M.load x = 1 := by
  have he := (h.other_centers W hf ez hz jz nq hp).2
  obtain ⟨i,hi,di,ni⟩ : ∃ i : Fin 2, C.fLayer i x = 0 ∧ 0 < deg (C.layerGraph i) x ∧
      ¬(C.layerGraph i).Adj x z := by
    have f := h.op.2.1
    unfold TwoLayerCompletion.f at f
    have n := SimpleGraph.disjoint_left.mp C.layers_disjoint x z
    fin_cases ℓ
    · change C.fLayer 0 x = 1 at hf
      exact ⟨1,by omega,h.op.2.2.2,n ez⟩
    · change C.fLayer 1 x = 1 at hf
      exact ⟨0,by omega,h.op.2.2.1,fun g => n g ez⟩
  have dub (y) (xy : (C.layerGraph i).Adj x y) : M.IsDoubleVert y := by
    rcases h.kind (layer_le C i xy) with hy|hy
    · have hj := he y (mem_filter.mpr ⟨hy,layer_le C i xy⟩) (fun e => ni (e ▸ xy))
      have := (full_cycle hi xy).trans (degree_layer C i x y)
      omega
    exact hy
  have := h.pos
  by_contra n
  classical
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at di
  obtain ⟨w,hw⟩ := card_pos.mp di
  have xw := (mem_neighborFinset _ _ _).mp hw
  have degw := full_cycle hi xw
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at degw
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp degw
  obtain ⟨xa,wa⟩ := link_edges C i x w a ((mem_neighborFinset _ _ _).mp ha)
  obtain ⟨xb,wb⟩ := link_edges C i x w b ((mem_neighborFinset _ _ _).mp hb)
  have hd := local_min_load_two_double_matching M x h.iso (by omega)
    h.least w (dub _ xw) (layer_le C i xw)
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at hd
  exact ab (congrArg Subtype.val (hd.elim ⟨a,dub _ xa,layer_le C i xa,wa⟩
    ⟨b,dub _ xb,layer_le C i xb,wb⟩))
private lemma degAll (G : SimpleGraph V) (x : V) :
    (Finset.univ.filter (G.Adj x)).card = deg G x := by
  classical
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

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
private lemma outsideDegree (F B : Finset M.Vert) (hc : ∀ w, w ∈ F ↔ w ∉ B)
    (v : {v // v ∈ F}) :
    deg (M.Y.induce (F : Set M.Vert)) v + (B.filter (M.Y.Adj v.val)).card = deg M.Y v.val := by
  classical
  rw [degSet, ← degAll]
  have hu : F ∪ B = Finset.univ := by ext; simp [hc]; tauto
  have hd : Disjoint F B := Finset.disjoint_left.mpr (fun a h => (hc a).mp h)
  rw [← hu, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]

private lemma residual_demand {k : M.Vert} (R : ProperChargedRestriction M)
    (xz : M.Y.Adj x z) (xk : M.Y.Adj x k) (zk : z ≠ k)
    (hv : ∀ u, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ z ∧ u ≠ k)
    (hq : ∀ i : R.FVert, R.charge i = M.load i.val +
      ((if M.Y.Adj z i.val then 1 else 0) + (if M.Y.Adj k i.val then 1 else 0)))
    (v : R.FVert) :
    R.cDemand v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0) := by
  have he : ∀ w, w ∈ R.fVerts ↔ w ∉ ({x,z,k} : Finset M.Vert) := by
    intro w
    simp [hv]
  have h := outsideDegree R.fVerts {x,z,k} he v
  rw [card_filter,sum_insert (by simp [xz.ne,xk.ne]),sum_insert
    (show z ∉ ({k} : Finset M.Vert) by simp [zk]),sum_singleton] at h
  change deg R.F v + _ = _ at h
  unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
  rw [hq]
  rw [adj_comm (u := v.val) (v := x),adj_comm (u := v.val) (v := z),
    adj_comm (u := v.val) (v := k)] at h
  split_ifs at * <;> omega

private lemma path3 {U : Type*} (G : SimpleGraph U) (a b c : U)
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c) (na : ¬G.Adj a c) :
    IsInducedPath G [a,b,c] := by
  refine ⟨by simp [ab.ne,bc.ne,ac],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ab,bc,ab.symm,bc.symm,na,
    show ¬G.Adj c a from fun e => na e.symm]

private lemma Local.noClaw {c : M.Vert} (h : Local C x)
    (xz : M.Y.Adj x z) (dz : M.demand z = 4) (nc : (claims M z x).card < 2)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (dc : M.IsDoubleVert c)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (xc : M.Y.Adj x c)
    (ab : M.Y.Adj a b) (ac : M.Y.Adj a c) (bc : b ≠ c) : ¬M.Y.Adj z a := by
  intro za
  have edge : M.Y.Adj b c := by
    by_contra n
    have := (unit_double_two_mark_deletion M x a b c h.iso.1 da xa bc n xb xc ab ac).1
    have := h.pos
    have := h.least _ xb
    have := h.least _ xc
    omega
  let K : Finset M.Vert := {a,b,c}
  have card : K.card = 3 := by simp [K,ab.ne,ac.ne,bc]
  have sub : ∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w := by
    intro w hw
    simp only [K,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨da,xa⟩
    · exact ⟨db,xb⟩
    · exact ⟨dc,xc⟩
  have cl : M.Y.IsClique (K : Set M.Vert) := by
    intro u hu v hv ne
    simp only [K,mem_coe,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | exact ab.symm | exact ac.symm | exact edge.symm
  obtain ⟨t,_,e⟩ := double_triangle_spokes_exclusive_le_four M x z h.iso.1
    (show 3 ≤ M.demand z by omega) xz K card sub cl ⟨a,by simp [K],za⟩
  have bnd : K ⊆ claims M z x := fun w hw =>
    mem_claims.mpr ⟨t _ hw,(sub _ hw).1,.inr ⟨xz.symm,e dz.le _ hw⟩⟩
  have := card_le_card bnd
  omega

private lemma Local.has_opposite (h : Local C x) (W : Witnesses P)
    (hf : C.fLayer ℓ x = 1) (ez : (C.layerGraph ℓ).Adj x z)
    (hz : z ∈ M.centers.filter (M.Y.Adj x))
    (jz : C.spokeOrigFaces x z = 2) (nq : ¬Quiet M x z)
    (hp : (∑ w ∈ M.centers, price P w x) < 1)
    (dz : M.demand z = 4) (nc : (claims M z x).card < 2) :
    ∃ k, M.IsDoubleVert k ∧ M.Y.Adj x k ∧ ¬ M.Y.Adj z k := by
  have he := (h.other_centers W hf ez hz jz nq hp).2
  obtain ⟨i,hi,di,ni⟩ : ∃ i : Fin 2, C.fLayer i x = 0 ∧ 0 < deg (C.layerGraph i) x ∧
      ¬(C.layerGraph i).Adj x z := by
    have f := h.op.2.1
    unfold TwoLayerCompletion.f at f
    have n := SimpleGraph.disjoint_left.mp C.layers_disjoint x z
    fin_cases ℓ
    · change C.fLayer 0 x = 1 at hf
      exact ⟨1,by omega,h.op.2.2.2,n ez⟩
    · change C.fLayer 1 x = 1 at hf
      exact ⟨0,by omega,h.op.2.2.1,fun g => n g ez⟩
  have dub (y) (xy : (C.layerGraph i).Adj x y) : M.IsDoubleVert y := by
    rcases h.kind (layer_le C i xy) with hy|hy
    · have hj := he y (mem_filter.mpr ⟨hy,layer_le C i xy⟩) (fun e => ni (e ▸ xy))
      have := (full_cycle hi xy).trans (degree_layer C i x y)
      omega
    exact hy
  classical
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at di
  obtain ⟨w,hw⟩ := card_pos.mp di
  have xw := (mem_neighborFinset _ _ _).mp hw
  have degw := full_cycle hi xw
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at degw
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp degw
  obtain ⟨xa,wa⟩ := link_edges C i x w a ((mem_neighborFinset _ _ _).mp ha)
  obtain ⟨xb,wb⟩ := link_edges C i x w b ((mem_neighborFinset _ _ _).mp hb)
  exact ⟨w,dub _ xw,layer_le C i xw,
    h.noClaw (mem_filter.mp hz).2 dz nc (dub _ xw) (dub _ xa) (dub _ xb)
      (layer_le C i xw) (layer_le C i xa) (layer_le C i xb) wa wb ab⟩

private lemma pair_private_aux {u : M.Vert} (hi : M.IsIsolatedUnit x)
    (du : M.IsUnitVert u) (ne : u ≠ x)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (ab : M.Y.Adj a b) (au : M.Y.Adj a u) : ¬ M.Y.Adj b u := by
  intro bu
  have t := common_double_clique_lt_demand_sum M x u ne.symm
    (hi.2 _ du) {a,b} (by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨da,xa,au.symm⟩
      · obtain rfl := mem_singleton.mp hw
        exact ⟨db,xb,bu.symm⟩) (by
      intro r hr s hs rs
      simp only [mem_coe,mem_insert,mem_singleton] at hr hs
      rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;>
        first | exact (rs rfl).elim | exact ab | exact ab.symm)
  rw [card_pair ab.ne,show M.demand x = 1 from hi.1,show M.demand u = 1 from du] at t
  norm_num at t

private lemma Local.pair_private {k : M.Vert} (h : Local C x)
    (xz : M.Y.Adj x z) (dz : M.demand z = 4) (nc : (claims M z x).card < 2)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (dk : M.IsDoubleVert k)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (xk : M.Y.Adj x k)
    (ab : M.Y.Adj a b) (za : M.Y.Adj z a) (zb : M.Y.Adj z b)
    (nk : ¬ M.Y.Adj z k) : M.IsPrivateTo a x := by
  intro u hu
  refine ⟨fun au => ?_,by rintro rfl; exact xa.symm⟩
  by_contra ne
  have un := h.iso.2 _ hu
  have nb := pair_private_aux h.iso hu ne da db xa xb ab au
  have kz : z ≠ k := fun e => by
    have : M.demand z = 2 := e.symm ▸ dk
    omega
  obtain ⟨R,hH,_,hv,hq⟩ := (residual_unit_leaf_potential M).2.2 x z k h.iso kz nk xz xk
  have h16 : R.H ≤ 16 := by
    have he := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1
    have := h.pos
    have := h.least _ xz
    have := h.least _ xk
    omega
  have hc : 4 ≤ R.fVerts.card := by
    have he : R.fVerts = univ \ {x,z,k} := by ext; simp [hv]
    rw [he,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe]
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
    rw [show ({x,z,k} : Finset M.Vert).card = 3 by simp [xz.ne,xk.ne,kz]]
    omega
  have ex := residual_demand R xz xk kz hv hq
  have ua : M.demand u = 1 := hu
  have ak : M.demand k = 2 := dk
  let A : R.FVert := ⟨a,(hv a).mpr ⟨xa.ne',za.ne',fun e => nk (e ▸ za)⟩⟩
  let B : R.FVert := ⟨b,(hv b).mpr ⟨xb.ne',zb.ne',fun e => nk (e ▸ zb)⟩⟩
  let U : R.FVert := ⟨u,(hv u).mpr ⟨ne,fun e => by rw [e] at ua; omega,
    fun e => by rw [e] at ua; omega⟩⟩
  have ca : R.IsCUnit A := by
    change R.cDemand A = 1
    simpa [A,xa,show M.demand a = 2 from da] using ex A
  have cb : R.IsCUnit B := by
    change R.cDemand B = 1
    simpa [B,xb,show M.demand b = 2 from db] using ex B
  have cu : R.IsCUnit U := by
    change R.cDemand U = 1
    simpa [U,un,ua] using ex U
  have ha : 2 ≤ R.charge A := by
    rw [hq]
    simp only [A,za,↓reduceIte]
    have := h.pos
    have := h.least _ xa
    omega
  have hb : 2 ≤ R.charge B := by
    rw [hq]
    simp only [B,zb,↓reduceIte]
    have := h.pos
    have := h.least _ xb
    omega
  have path := path3 R.F B A U ab.symm au (by
    intro e
    have k : b = u := congrArg Subtype.val e
    have : M.demand b = 2 := db
    rw [k] at this
    omega) nb
  have k := (three_unit_path_charge_thresholds M R hc B A U cb ca cu path).2.2 h16
  suffices free : ∀ v : R.FVert, R.IsCUnit v →
      ¬ (R.F.Adj v B ∧ R.F.Adj v A) ∧ ¬ (R.F.Adj v A ∧ R.F.Adj v U) by
    have := (k free).1
    omega
  intro v cv
  change R.cDemand v = 1 at cv
  rw [ex] at cv
  by_cases xv : M.Y.Adj x v.val
  · have dv : M.IsDoubleVert v.val := by
      rw [ite_eq_left xv] at cv
      change M.demand v.val = 2
      omega
    have eq : M.Y.Adj a v.val → b = v.val := by
      intro av
      by_contra n
      exact h.noClaw xz dz nc da db dv xa xb xv ab av n za
    constructor
    · rintro ⟨vb,va⟩
      exact vb.ne' (Subtype.ext (eq va.symm))
    · rintro ⟨va,vu⟩
      exact nb ((eq va.symm).symm ▸ show M.Y.Adj v.val u from vu)
  · have uv : M.IsUnitVert v.val := by
      rw [ite_eq_right xv] at cv
      change M.demand v.val = 1
      omega
    constructor
    · rintro ⟨vb,va⟩
      exact pair_private_aux h.iso uv ((hv _).mp v.property).1 da db xa xb ab va.symm vb.symm
    · rintro ⟨va,vu⟩
      exact ((short_clique_boundary M).2 v.val u uv hu vu).1 a da ⟨va,au.symm⟩

private lemma Local.cover (h : Local C x) (W : Witnesses P) :
    1 ≤ ∑ w ∈ M.centers, price P w x := by
  classical
  by_contra! hp
  obtain ⟨ℓ,z,hz,hf,ez,jz,nq,num,n,q⟩ := h.layer_split
  have xz := (mem_filter.mp hz).2
  have pc := (h.other_centers W hf ez hz jz nq hp).1
  have one := h.unit_load W hf ez hz jz nq hp
  obtain ⟨dz,_,nc⟩ := (h.price_at W hz jz nq).2 (by omega) pc
  obtain ⟨k,dk,xk,nk⟩ := h.has_opposite W hf ez hz jz nq hp dz nc
  let K := M.doubles.filter ((C.layerGraph ℓ).Adj x)
  have info (w) (hw : w ∈ K) : M.IsDoubleVert w ∧ M.Y.Adj x w ∧ M.Y.Adj z w ∧
      ∃ r, (C.origLink ℓ x).Adj z r ∧ group M z w r := by
    obtain ⟨dw,xw⟩ := mem_filter.mp hw
    have wd : M.demand w = 2 := (mem_filter.mp dw).2
    have ne : w ≠ z := fun eq => by rw [eq] at wd; omega
    exact ⟨wd,layer_le C ℓ xw,(touches_pivot q hf.le xw ne ez (fun e => e.1 rfl)).2⟩
  have ind (a) (ha : a ∈ K) (b) (hb : b ∈ K) : ¬M.Y.Adj a b := by
    intro ab
    obtain ⟨da,xa,za,_⟩ := info _ ha
    obtain ⟨db,xb,zb,_⟩ := info _ hb
    have pa := h.pair_private xz dz nc da db dk xa xb xk ab za zb nk
    have pb := h.pair_private xz dz nc db da dk xb xa xk ab.symm zb za nk
    exact (not_le.mpr nc) (one_lt_card.mpr ⟨a,mem_claims.mpr ⟨za,da,.inl pa⟩,
      b,mem_claims.mpr ⟨zb,db,.inl pb⟩,ab.ne⟩)
  have : Nonempty M.Vert := ⟨x⟩
  choose! r hr using fun w hw => (info w hw).2.2.2
  have cnt : K.card ≤ ((C.origLink ℓ x).neighborFinset z).card := by
    apply card_le_card_of_injOn r
    · intro w hw
      exact (mem_neighborFinset _ _ _).mpr (hr w hw).1
    · intro a ha b hb eq
      by_contra ne
      exact group_disjoint q (info _ ha).2.1 (info _ hb).2.1 ne (ind _ ha _ hb)
        (layer_le C ℓ (link_edges C ℓ _ _ _ (hr a ha).1).1)
        (hr a ha).2 (eq.symm ▸ (hr b hb).2)
  rw [card_neighborFinset_eq_degree,← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] at cnt
  have k : K.card ≤ 2 := cnt.trans ((degree_layer C ℓ x z).trans jz.le)
  change 5 ≤ K.card + M.load x at n
  omega

/-- A positive local minimum with three center neighbors in the open case is covered
    by the simultaneous price lists. Two crowded low neighbors suffice. -/
theorem positive_minimum (W : Witnesses P) (hx : C.IsOpenUnit x) (hj : x ∉ C.setJ)
    (ht : (M.centers.filter (M.Y.Adj x)).card = 3)
    (hc : 2 ≤ crowdedCount M x + 2 * M.unitDeg x)
    (hi : M.IsIsolatedUnit x) (hg : 0 < M.load x)
    (hm : ∀ i, M.Y.Adj x i → M.load x ≤ M.load i) :
    1 ≤ ∑ z ∈ M.centers, price P z x := by
  have h0 : M.unitDeg x = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro w hw
    obtain ⟨hw,hu⟩ := mem_inter.mp hw
    exact hi.2 _ (mem_filter.mp hu).2 ((mem_neighborFinset _ _ _).mp hw)
  exact Local.cover ⟨hi,ht,hx,hj,hg,hm,by omega⟩ W


/-! ### Lower neighbors -/

private lemma residual_single {k : M.Vert} (R : ProperChargedRestriction M)
    (xk : M.Y.Adj x k)
    (hv : ∀ u, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ k)
    (hq : ∀ i : R.FVert, R.charge i = M.load i.val +
      (if M.Y.Adj k i.val then 1 else 0)) (v : R.FVert) :
    R.cDemand v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0) := by
  have h := outsideDegree R.fVerts {x,k} (by simp [hv]) v
  rw [card_filter,sum_pair xk.ne,adj_comm (u := v.val) (v := x),
    adj_comm (u := v.val) (v := k)] at h
  change deg R.F v + _ = _ at h
  unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
  rw [hq]
  by_cases e : M.Y.Adj x v.val <;> simp only [e,↓reduceIte] at h ⊢ <;> omega

private structure Short (P : PreliminaryClassification C) (x : M.Vert) : Prop where
  w : Witnesses P
  iso : M.IsIsolatedUnit x
  three : (M.centers.filter (M.Y.Adj x)).card = 3
  op : C.IsOpenUnit x
  crowded : 2 ≤ crowdedCount M x
  short : (∑ z ∈ M.centers, price P z x) < 1

private structure Lower (P : PreliminaryClassification C) (x : M.Vert) : Prop extends Short P x where
  pos : 0 < M.load x
  lower : ∃ i, M.Y.Adj x i ∧ M.load i = 0

private def Near (M : LoadedMinFailure D) (x z : M.Vert) : Prop :=
  z ∈ M.centers.filter (M.Y.Adj x)

private lemma Near.adj (h : Near M x z) : M.Y.Adj x z := (mem_filter.mp h).2

private lemma Near.demand (h : Near M x z) : 3 ≤ M.demand z :=
  (mem_filter.mp (mem_filter.mp h).1).2

private lemma Near.ne (h : Near M x z) (da : M.IsDoubleVert a) : z ≠ a := by
  intro e
  have hd : M.demand z = 2 := e.symm ▸ da
  have := h.demand
  omega

private lemma Short.free (s : Short P x) : x ∉ P.fourPathOwners ∧ x ∉ P.identTriOwners := by
  have := s.three
  constructor
  · intro p
    have := (s.w.path _ p).2.1
    omega
  · intro p
    have := (s.w.tri _ p).2.1
    omega

private lemma Short.kind (s : Short P x) {i : M.Vert} (xi : M.Y.Adj x i) :
    Near M x i ∨ M.IsDoubleVert i := by
  have hv := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i).1
  have nt : M.demand i ≠ 1 := fun e => s.iso.2 i e xi
  by_cases e : 3 ≤ M.demand i
  · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,xi⟩)
  exact .inr (show M.demand i = 2 by omega)

private lemma Short.two (s : Short P x)
    (ha : Near M x a) (hb : Near M x b) (ne : a ≠ b)
    (pa : 1/2 ≤ price P a x) (pb : 1/2 ≤ price P b x) : False := by
  have sub : ({a,b} : Finset M.Vert) ⊆ M.centers :=
    insert_subset (mem_filter.mp ha).1 (singleton_subset_iff.mpr (mem_filter.mp hb).1)
  have h := sum_le_sum_of_subset_of_nonneg sub (f := fun z => price P z x)
    (fun _ _ _ => price_nonneg P _ x)
  rw [sum_pair ne] at h
  linarith only [h,s.short,pa,pb]

private lemma Short.no_mates (s : Short P x) (z) : (flanks C x z ∩ M.units).card = 0 := by
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro w hw
  obtain ⟨hw,hu⟩ := mem_inter.mp hw
  obtain ⟨ℓ,hh⟩ := (flank_mem C x z w).mp hw
  exact s.iso.2 _ (mem_filter.mp hu).2 (turn_corner C ℓ x z w hh).2.2.1.symm

private noncomputable def baseRate (P : PreliminaryClassification C) (z x : M.Vert) : ℚ :=
  if 4 ≤ M.demand z then price P z x else (cost P z x : ℚ) / 6

private lemma base_le (P : PreliminaryClassification C) (z x : M.Vert) :
    baseRate P z x ≤ price P z x := by
  unfold baseRate
  split
  · exact le_rfl
  · next h =>
    rw [price,ite_eq_right h]
    exact le_add_of_nonneg_right (le_trans (by positivity) (list_min _ _ _))

private lemma direct_base (P : PreliminaryClassification C) (x : M.Vert)
    (hx : M.IsUnitVert x) (hp : x ∉ P.fourPathOwners)
    (ht : x ∉ P.identTriOwners) (z : M.Vert) (xz : M.Y.Adj x z) :
    (C.spokeOrigFaces x z : ℚ) / 6 ≤ baseRate P z x := by
  unfold baseRate
  split
  · exact price_direct P x hx hp ht z xz
  · have h : C.spokeOrigFaces x z ≤ cost P z x := by
      simp only [cost,directSixths,xz.symm,hp,ht,not_false_eq_true,and_self,or_true,↓reduceIte]
      exact (low_sixths_basic C z x).trans (le_max_right _ _)
    gcongr

private lemma Short.bonus_base (s : Short P x) (hz : Near M x z)
    (h : ¬(M.IsLowCenter z ∧ 4 ≤ M.unitDeg z)) :
    ((C.spokeOrigFaces x z : ℚ) + 1) / 6 ≤ baseRate P z x := by
  have hd := hz.demand
  have hj := spoke_bound C x z
  have fm := s.no_mates z
  unfold baseRate
  split
  · next d =>
    rw [price,ite_eq_left d]
    have h := flank_halves C s.iso.1 hz.adj
    have hn := Nat.cast_le (α := ℚ) |>.mpr
      (show 4 * (C.spokeOrigFaces x z + 1) ≤ 3 * centerHalves C z x by omega)
    push_cast at hn
    unfold fourPrice
    split_ifs <;> linarith only [hn,Nat.cast_nonneg (α := ℚ) (centerHalves C z x)]
  · next n =>
    have hl : M.unitDeg z ≤ 3 := by
      unfold LoadedMinFailure.IsLowCenter at h
      omega
    obtain ⟨np,nt⟩ := s.free
    have lc : C.spokeOrigFaces x z + 1 ≤ cost P z x := by
      simp only [cost,directSixths,hz.adj.symm,np,nt,not_false_eq_true,and_self,or_true,↓reduceIte]
      apply le_trans _ (le_max_right _ _)
      simp only [lowSixths,fm,hl,↓reduceIte,and_true]
      split_ifs <;> omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast lc) (by norm_num)

private lemma Short.bonus (s : Short P x) (hz : Near M x z)
    (h : ¬(M.IsLowCenter z ∧ 4 ≤ M.unitDeg z)) :
    ((C.spokeOrigFaces x z : ℚ) + 1) / 6 ≤ price P z x := by
  exact (s.bonus_base hz h).trans (base_le P z x)

private lemma Short.only (s : Short P x) (ha : Near M x a) (hb : Near M x b)
    (na : ¬(M.IsLowCenter a ∧ 4 ≤ M.unitDeg a))
    (nb : ¬(M.IsLowCenter b ∧ 4 ≤ M.unitDeg b)) : a = b := by
  let N := M.centers.filter (M.Y.Adj x)
  let B := N.filter (fun z => M.IsLowCenter z ∧ 4 ≤ M.unitDeg z)
  have hn : N.card = 3 := s.three
  have hb' : 2 ≤ B.card := s.crowded
  have k : (N \ B).card ≤ 1 := by
    rw [card_sdiff_of_subset (filter_subset _ _)]
    change N.card - B.card ≤ 1
    omega
  exact card_le_one.mp k a (mem_sdiff.mpr ⟨ha,fun h => na (mem_filter.mp h).2⟩)
    b (mem_sdiff.mpr ⟨hb,fun h => nb (mem_filter.mp h).2⟩)

private lemma Lower.charged (h : Lower P x) (hz : Near M x z)
    (da : M.IsDoubleVert a) (xa : M.Y.Adj x a) (za : M.Y.Adj z a)
    (p : 0 < M.load z ∨ ∃ u, M.Y.Adj x u ∧ M.Y.Adj z u ∧ a ≠ u) :
    ¬(M.IsLowCenter z ∧ 4 ≤ M.unitDeg z) := by
  rintro ⟨lz,hz'⟩
  have exists_mark : ∃ i, M.Y.Adj x i ∧ M.load i < M.load x ∧ z ≠ i ∧ a ≠ i ∧
      (0 < M.load z ∨ M.Y.Adj z i) := by
    by_cases pz : 0 < M.load z
    · obtain ⟨i,xi,zero⟩ := h.lower
      have hi : M.load i < M.load x := zero ▸ h.pos
      refine ⟨i,xi,hi,fun e => by rw [e] at pz; omega,?_,.inl pz⟩
      rintro rfl
      exact (lower_neighbor_release M x a h.iso xa hi).2.2.1 _ hz.adj pz za.symm
    obtain ⟨u,xu,zu,ne⟩ := p.resolve_left pz
    have := h.pos
    have hz0 := (lower_neighbor_release M x z h.iso hz.adj (by omega)).2.2.1 u xu
    exact ⟨u,xu,by by_contra! n; exact hz0 (by omega) zu,zu.ne,ne,.inr zu⟩
  obtain ⟨i,hi,li,zi,ai,act⟩ := exists_mark
  have b := (charged_residual_double_at_most_three_units M).2 x i z h.iso hi li lz zi hz.adj act
  have hn := card_pos.mpr (show (univ.filter fun a : M.Vert =>
      a ≠ i ∧ M.IsDoubleVert a ∧ M.Y.Adj z a ∧ M.Y.Adj x a).Nonempty from
    ⟨a,mem_filter.mpr ⟨mem_univ _,ai,da,za,xa⟩⟩)
  omega

private lemma lost_parity {U : Type*} [Fintype U] (G : SimpleGraph U)
    (A : Finset U) {a z : U} (ha : a ∈ A) (hz : z ∉ A)
    (dg : ∀ w ∈ A, deg G w = 2) (za : G.Adj z a)
    (exit : ∀ w ∈ A, ∀ r, G.Adj w r → r ∉ A → w = a ∧ r = z) : False := by
  classical
  let H := G.induce (A : Set U)
  let u : ↥A := ⟨a,ha⟩
  have d (v : ↥A) : H.degree v + (if v = u then 1 else 0) = 2 := by
    have h : H.degree v = deg H v := by
      rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
    rw [h, degSet G A v,← dg v.val v.property,
      deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree]
    split
    · next k =>
      subst v
      have e : G.neighborFinset a = insert z (A.filter (G.Adj a)) := by
        ext r
        rw [mem_neighborFinset,mem_insert,mem_filter]
        exact ⟨fun ar => or_iff_not_imp_left.mpr fun ne =>
          ⟨Classical.byContradiction fun nr => ne (exit a ha r ar nr).2,ar⟩,
          fun h => h.elim (fun k => k.symm ▸ za.symm) And.right⟩
      exact (card_insert_of_notMem (show z ∉ A.filter (G.Adj a) from
        fun t => hz (mem_filter.mp t).1)).symm.trans (congrArg Finset.card e.symm)
    · next k =>
      have e : G.neighborFinset v.val = A.filter (G.Adj v.val) := by
        ext r
        rw [mem_neighborFinset,mem_filter]
        exact ⟨fun ar => ⟨Classical.byContradiction fun nr =>
          k (Subtype.ext (exit _ v.property r ar nr).1),ar⟩,And.right⟩
      rw [e,add_zero]
  have h := sum_congr (s₁ := univ) rfl (fun v _ => d v)
  rw [sum_add_distrib,sum_degrees_eq_twice_card_edges,sum_ite_eq',ite_eq_left (mem_univ u),
    sum_const,smul_eq_mul] at h
  omega

private lemma Short.le_one (h : Short P x) (ℓ : Fin 2) : C.fLayer ℓ x ≤ 1 := by
  have hf := h.op.2.1
  unfold TwoLayerCompletion.f at hf
  fin_cases ℓ <;> simp <;> omega

private lemma Short.full_double (s : Short P x)
    (ha : (C.layerGraph ℓ).Adj x a) (da : M.IsDoubleVert a)
    (j : (∑ w ∈ M.centers.filter (M.Y.Adj x), C.spokeOrigFaces x w) = 4) :
    deg (C.origLink ℓ x) a = 2 := by
  let N := M.centers.filter (M.Y.Adj x)
  have an : a ∉ N := fun h => Near.ne (z := a) (x := x) h da rfl
  let A := insert a N
  have h := layer_face_count C x 0 A
  have k := layer_face_count C x 1 A
  have sub : A ⊆ A.filter ((C.layerGraph 0).Adj x) ∪ A.filter ((C.layerGraph 1).Adj x) := by
    intro z hz
    have he : M.Y.Adj x z := (mem_insert.mp hz).elim
      (fun e => e.symm ▸ layer_le C ℓ ha) (fun h => (mem_filter.mp h).2)
    rw [← C.layers_sup,sup_adj] at he
    simpa only [mem_union,mem_filter,hz,true_and] using he
  have hn := (card_le_card sub).trans (card_union_le _ _)
  have hg : (∑ w ∈ A, C.spokeOrigFaces x w) = C.spokeOrigFaces x a + 4 := by
    rw [sum_insert an,j]
  have hcard : A.card = 4 := by rw [card_insert_of_notMem an,s.three]
  have hf := s.op.2.1
  simp only [TwoLayerCompletion.spokeOrigFaces, Fin.sum_univ_two, sum_add_distrib,
    TwoLayerCompletion.f] at hg hf
  have h₀ := link_degree_bound C x a 0
  have h₁ := link_degree_bound C x a 1
  have sep := SimpleGraph.disjoint_left.mp C.layers_disjoint x a
  fin_cases ℓ
  · change (C.layerGraph 0).Adj x a at ha
    rw [ite_eq_left ha] at h₀
    rw [ite_eq_right (sep ha)] at h₁
    change deg (C.origLink 0 x) a = 2
    omega
  · change (C.layerGraph 1).Adj x a at ha
    rw [ite_eq_right (fun e => sep e ha)] at h₀
    rw [ite_eq_left ha] at h₁
    change deg (C.origLink 1 x) a = 2
    omega

private lemma Short.bonus_sum (s : Short P x) (hz : Near M x z)
    (n : ¬(M.IsLowCenter z ∧ 4 ≤ M.unitDeg z)) :
    (∑ w ∈ M.centers.filter (M.Y.Adj x), C.spokeOrigFaces x w) = 4 := by
  let N := M.centers.filter (M.Y.Adj x)
  have low : (∑ w ∈ N, price P w x) < 1 := lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => price_nonneg P _ _)) s.short
  have pay := sum_le_sum (s := N.erase z) (fun w hw =>
    price_direct P x s.iso.1 s.free.1 s.free.2 w (mem_filter.mp (mem_erase.mp hw).2).2)
  simp only [div_eq_mul_inv,← sum_mul] at pay
  rw [← add_sum_erase N _ hz] at low
  have bd : (∑ w ∈ N, C.spokeOrigFaces x w) < 5 := by
    have q : (∑ w ∈ N, (C.spokeOrigFaces x w : ℚ)) < 5 := by
      rw [← add_sum_erase N _ hz]
      linarith only [pay,low,s.bonus hz n]
    exact_mod_cast q
  have d := center_face_count C x
  rw [s.three,s.op.2.1] at d
  unfold N at bd
  omega

private lemma Lower.no_mixed (h : Lower P x) (ℓ : Fin 2)
    (hpos : C.fLayer ℓ x = 0 ∨ ∀ w, (C.layerGraph ℓ).Adj x w → 0 < M.load w)
    (ha : (C.layerGraph ℓ).Adj x a) (da : M.IsDoubleVert a)
    (hb : (C.layerGraph ℓ).Adj x b) (nb : Near M x b)
    (hc : (C.layerGraph ℓ).Adj x z) (nz : Near M x z)
    (ne : b ≠ z) : False := by
  classical
  let S := fun i => (C.layerGraph ℓ).Adj x i
  let G := C.origLink ℓ x
  have active (u w) (nu : Near M x u) (dw : M.IsDoubleVert w)
      (e : G.Adj u w) : ¬(M.IsLowCenter u ∧ 4 ≤ M.unitDeg u) := by
    obtain ⟨xw,uw⟩ := link_edges C ℓ x u w e
    have xu := (link_edges C ℓ x w u e.symm).1
    apply h.charged nu dw (layer_le C ℓ xw) uw
    rcases hpos with hf|p
    · have d := full_cycle hf xu
      rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at d
      obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp d
      obtain ⟨v,vh,vw⟩ : ∃ v, G.Adj u v ∧ w ≠ v := by
        by_cases t : w = i
        · exact ⟨j,(mem_neighborFinset _ _ _).mp hj,t ▸ ij⟩
        · exact ⟨i,(mem_neighborFinset _ _ _).mp hi,t⟩
      have e := link_edges C ℓ x u v vh
      exact .inr ⟨v,layer_le C ℓ e.1,e.2,vw⟩
    · exact .inl (p _ xu)
  obtain ⟨d,v,xd,xv,dd,dv,dv'⟩ := cut C ℓ M.IsDoubleVert (h.le_one ℓ) ha hb da
    (fun e => nb.ne e rfl)
  have nv := (h.kind (layer_le C ℓ xv)).resolve_right dv
  have nv' := active v d nv dd dv'.symm
  obtain ⟨u,xu,nu,uv⟩ : ∃ u, S u ∧ Near M x u ∧ u ≠ v := by
    by_cases q : b = v
    · exact ⟨z,hc,nz,q ▸ ne.symm⟩
    · exact ⟨b,hb,nb,q⟩
  obtain ⟨w,r,xw,xr,⟨nw,wv⟩,nr,wr⟩ := cut C ℓ (fun i => Near M x i ∧ i ≠ v)
    (h.le_one ℓ) xu xv ⟨nu,uv⟩ (fun e => e.2 rfl)
  have rv : r = v := by
    by_contra n
    have dr := (h.kind (layer_le C ℓ xr)).resolve_left (fun e => nr ⟨e,n⟩)
    exact wv (h.only nw nv (active _ _ nw dr wr) nv')
  subst r
  let A := M.doubles.filter S
  have ad : d ∈ A := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dd⟩,xd⟩
  have av : v ∉ A := fun hv => dv (mem_filter.mp (mem_filter.mp hv).1).2
  apply lost_parity G A ad av _ dv'.symm
  · intro i hi r ir ar
    obtain ⟨di,xi⟩ := mem_filter.mp hi
    have xr := (link_edges C ℓ x _ _ ir).1
    have nr := (h.kind (layer_le C ℓ xr)).resolve_right (fun e =>
      ar (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,xr⟩))
    have rv := h.only nr nv (active _ _ nr (mem_filter.mp di).2 ir.symm) nv'
    subst r
    refine ⟨?_,rfl⟩
    by_contra ne
    have bd : (G.neighborFinset v).card ≤ 2 := by
      rw [card_neighborFinset_eq_degree,← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card]
      exact (degree_layer C ℓ x v).trans (spoke_bound C x v)
    exact (not_lt.mpr bd) (two_lt_card.mpr ⟨i,(mem_neighborFinset _ _ _).mpr ir.symm,
      d,(mem_neighborFinset _ _ _).mpr dv'.symm,w,(mem_neighborFinset _ _ _).mpr wr.symm,
      ne,(nw.ne (mem_filter.mp di).2).symm,(nw.ne dd).symm⟩)
  · intro i hi
    obtain ⟨di,xi⟩ := mem_filter.mp hi
    exact h.full_double xi (mem_filter.mp di).2 (h.bonus_sum nv nv')

private lemma Short.degree_count (s : Short P x) :
    (M.doubles.filter (M.Y.Adj x)).card + M.load x = 8 := by
  have hd := s.iso.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hd
  have eq : univ.filter (M.Y.Adj x) =
      (M.centers.filter (M.Y.Adj x)) ∪ (M.doubles.filter (M.Y.Adj x)) := by
    ext i
    simp only [mem_union,mem_filter,mem_univ,true_and,LoadedMinFailure.doubles]
    exact ⟨fun xi => (s.kind xi).imp (fun he => mem_filter.mp he) (fun he => ⟨he,xi⟩),
      fun e => e.elim And.right And.right⟩
  have dis : Disjoint (M.centers.filter (M.Y.Adj x)) (M.doubles.filter (M.Y.Adj x)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have : 3 ≤ M.demand i := (mem_filter.mp (mem_filter.mp hi).1).2
    have : M.demand i = 2 := (mem_filter.mp (mem_filter.mp hj).1).2
    omega
  have dg : (univ.filter (M.Y.Adj x)).card = deg M.Y x := by
    rw [show univ.filter (M.Y.Adj x) = M.Y.neighborFinset x by ext; simp,
      card_neighborFinset_eq_degree,deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  rw [← dg,eq,card_union_of_disjoint dis,s.three] at hd
  omega

private lemma distinct_link_spokes (hf : C.fLayer ℓ x = 0)
    (ha : (C.layerGraph ℓ).Adj x a) :
    ∃ u v, (C.origLink ℓ x).Adj a u ∧ (C.origLink ℓ x).Adj a v ∧ u ≠ v := by
  classical
  have hd := full_cycle hf ha
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at hd
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp hd
  exact ⟨u,v,(mem_neighborFinset _ _ _).mp hu,(mem_neighborFinset _ _ _).mp hv,uv⟩

private lemma any_spoke (d : 0 < deg (C.layerGraph ℓ) x) :
    ∃ a, (C.layerGraph ℓ).Adj x a := by
  classical
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at d
  obtain ⟨a,ha⟩ := card_pos.mp d
  exact ⟨a,(mem_neighborFinset _ _ _).mp ha⟩

private lemma cycle_doubles (hx : M.IsUnitVert x) (hf : C.fLayer ℓ x = 0)
    (d : 0 < deg (C.layerGraph ℓ) x)
    (all : ∀ w, (C.layerGraph ℓ).Adj x w → M.IsDoubleVert w) :
    (univ.filter ((C.layerGraph ℓ).Adj x)).card ≤ 3 := by
  classical
  let S := univ.filter ((C.layerGraph ℓ).Adj x)
  obtain ⟨a,ha⟩ := any_spoke d
  let X : Set M.Vert := { w | M.IsDoubleVert w ∧ M.Y.Adj x w }
  let H := M.Y.induce X
  let A := H.connectedComponentMk ⟨a,all _ ha,layer_le C ℓ ha⟩
  let T := univ.filter fun w => ∃ hw : w ∈ X, H.connectedComponentMk ⟨w,hw⟩ = A
  have sub : S ⊆ T := by
    intro b hb
    by_contra n
    obtain ⟨u,v,_,xv,pu,pv,uv⟩ := cut C ℓ (· ∈ T) (by omega) ha (mem_filter.mp hb).2
      (mem_filter.mpr ⟨mem_univ _,_,rfl⟩) n
    obtain ⟨_,hu,e⟩ := mem_filter.mp pu
    have hv : v ∈ X := ⟨all _ xv,layer_le C ℓ xv⟩
    have f : H.Adj ⟨u,hu⟩ ⟨v,hv⟩ := (link_edges C ℓ x u v uv).2
    exact pv (mem_filter.mpr ⟨mem_univ _,hv,
      (ConnectedComponent.connectedComponentMk_eq_of_adj f).symm.trans e⟩)
  by_contra! n
  change 3 < S.card at n
  have k := card_le_card sub
  have casesT := (unit_double_neighbors_small_components M).2 x hx A
  change (T.card ≤ 3 ∧ _) ∨ (∃ b c d, T = {b,c,d} ∧ _) ∨
    (∃ b c d e, T = {b,c,d,e} ∧ _) at casesT
  rcases casesT with h | ⟨b,c,d,ht,_⟩ | ⟨b,c,d,e,ht,p⟩
  · omega
  · rw [ht] at k
    have := card_insert_le b ({c,d} : Finset M.Vert)
    have : ({c,d} : Finset M.Vert).card ≤ 2 := card_le_two
    omega
  have eq : S = T := eq_of_subset_of_card_le sub (by
    rw [ht]
    have := card_insert_le b ({c,d,e} : Finset M.Vert)
    have := card_insert_le c ({d,e} : Finset M.Vert)
    have : ({d,e} : Finset M.Vert).card ≤ 2 := card_le_two
    omega)
  obtain ⟨u,v,bu,bv,uv⟩ := distinct_link_spokes hf
    (show (C.layerGraph ℓ).Adj x b from (mem_filter.mp (show b ∈ S by rw [eq,ht];simp)).2)
  have unique (w) (bw : (C.origLink ℓ x).Adj b w) : w = c := by
    obtain ⟨xw,bw⟩ := link_edges C ℓ x b w bw
    have hw : w ∈ S := mem_filter.mpr ⟨mem_univ _,xw⟩
    rw [eq,ht] at hw
    have bd : ¬ M.Y.Adj b d := fun h => by
      have := (p.2 ⟨0,by simp⟩ ⟨2,by simp⟩).mp h
      simp at this
    have be : ¬ M.Y.Adj b e := fun h => by
      have := (p.2 ⟨0,by simp⟩ ⟨3,by simp⟩).mp h
      simp at this
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact (bw.ne rfl).elim
    · rfl
    · exact (bd bw).elim
    · exact (be bw).elim
  exact uv ((unique u bu).trans (unique v bv).symm)

private lemma loaded_triangle (xz : M.Y.Adj x z) (xa : M.Y.Adj x a) (za : M.Y.Adj z a)
    (gx : 5 ≤ M.load x) (gz : 5 ≤ M.load z) (ga : 5 ≤ M.load a) : False := by
  classical
  let S : Finset M.Vert := {x,z,a}
  have sc : S.card = 3 := by simp [S,xz.ne,xa.ne,za.ne]
  have edge : 3 ≤ inducedEdges M.Y S := by
    let H := M.Y.induce (S : Set M.Vert)
    let X : ↥S := ⟨x,by simp [S]⟩
    let Z : ↥S := ⟨z,by simp [S]⟩
    let A : ↥S := ⟨a,by simp [S]⟩
    have xz' : H.Adj X Z := xz
    have xa' : H.Adj X A := xa
    have za' : H.Adj Z A := za
    change 3 ≤ Nat.card H.edgeSet
    rw [Nat.card_eq_fintype_card,← edgeFinset_card]
    exact two_lt_card.mpr ⟨s(X,Z),mem_edgeFinset.mpr xz',s(X,A),mem_edgeFinset.mpr xa',
      s(Z,A),mem_edgeFinset.mpr za',by simp [xa'.ne,za'.ne],
      by simp [xz'.ne,xa'.ne,za'.ne],by simp [xz'.ne,xa'.ne]⟩
  obtain ⟨n,_,u,_,_,_,l,e⟩ := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have hT : (univ \ S).card + 3 = M.verts.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe,sc]
    omega
  have t := l (univ \ S) (card_pos.mp (by omega)) (by omega)
  unfold excessCapK at t
  have h := e S
  rw [sc,sum_insert (show x ∉ ({z,a} : Finset M.Vert) by simp [xz.ne,xa.ne]),sum_pair za.ne] at h
  omega

private lemma Lower.matching {m : M.Vert} (h : Lower P x)
    (nm : Near M x m) (gm : M.load m = 0)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (ab : M.Y.Adj a b) :
    M.IsPrivateTo a x ∧
    (∀ c, M.IsDoubleVert c → M.Y.Adj x c → M.Y.Adj a c → b = c) ∧
    (∀ v, Near M x v → v ≠ m → M.Y.Adj v a → M.Y.Adj v b → 4 ≤ M.demand v) := by
  classical
  have lt : M.load m < M.load x := gm ▸ h.pos
  obtain ⟨_,_,_,R,hH,hv,hq,_⟩ := lower_neighbor_release M x m h.iso nm.adj lt
  have demand := residual_single R nm.adj hv hq
  let A : R.FVert := ⟨a,(hv a).mpr ⟨xa.ne',(nm.ne da).symm⟩⟩
  let B : R.FVert := ⟨b,(hv b).mpr ⟨xb.ne',(nm.ne db).symm⟩⟩
  have ca : R.IsCUnit A := by
    simp [ProperChargedRestriction.IsCUnit,demand,A,xa,show M.demand a = 2 from da]
  have cb : R.IsCUnit B := by
    simp [ProperChargedRestriction.IsCUnit,demand,B,xb,show M.demand b = 2 from db]
  obtain ⟨trans,ind⟩ := excess_twelve_unit_cliques_and_double_indep M R hH
  refine ⟨?_,?_,?_⟩
  · intro u du
    refine ⟨fun au => ?_,by rintro rfl; exact xa.symm⟩
    by_contra ne
    have nx := h.iso.2 _ du
    let U : R.FVert := ⟨u,(hv u).mpr ⟨ne,fun e => nx (e.symm ▸ nm.adj)⟩⟩
    have cu : R.IsCUnit U := by
      simp [ProperChargedRestriction.IsCUnit,demand,U,nx,show M.demand u = 1 from du]
    have bu := trans B A U cb ca cu (fun e =>
      nx ((show b = u from congrArg Subtype.val e) ▸ xb)) ab.symm au
    exact pair_private_aux h.iso du ne da db xa xb ab au bu
  · intro c dc xc ac
    by_contra ne
    let D' : R.FVert := ⟨c,(hv c).mpr ⟨xc.ne',(nm.ne dc).symm⟩⟩
    have cc : R.IsCUnit D' := by
      simp [ProperChargedRestriction.IsCUnit,demand,D',xc,show M.demand c = 2 from dc]
    have ad : R.F.Adj A D' := ac
    have f : R.F.Adj A B := ab
    have bc := trans B A D' cb ca cc (fun e => ne (congrArg Subtype.val e)) ab.symm ac
    let U : Finset R.FVert := {A,B,D'}
    have sz : U.card = 3 := by simp [U,ad.ne,f.ne,bc.ne]
    have sub : ∀ u ∈ U, R.IsCUnit u := by
      intro u hu
      simp only [U,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl <;> assumption
    have cl : R.F.IsClique (U : Set R.FVert) := by
      intro u hu v hv ne
      simp only [U,mem_coe,mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
        first | exact (ne rfl).elim | assumption | exact f.symm | exact ad.symm | exact bc.symm
    obtain ⟨_,_,_,_,T,nt,_,_,out,inc,high,_⟩ := lower_neighbor_triangle_nine_centers M x m
      h.iso nm.adj lt R hv hq U sz sub cl
    let K := U.map ⟨Subtype.val,Subtype.val_injective⟩
    have loc : ∀ w ∈ K, M.IsDoubleVert w ∧ M.IsPrivateTo w x ∧
        ∀ t ∈ T, M.Y.Adj w t := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hw
      obtain ⟨dw,_,nu⟩ := inc u hu
      have nd (v) (dv : 3 ≤ M.demand v ∨ M.demand v = 1) : v ∉ K := by
        intro k
        obtain ⟨v,hv,rfl⟩ := mem_map.mp k
        have : M.demand v.val = 2 := (inc v hv).1
        change 3 ≤ M.demand v.val ∨ M.demand v.val = 1 at dv
        omega
      refine ⟨dw,?_,fun t ht =>
        (nu _ (nd _ (.inl (by have := (high t ht).1; omega)))).mpr (.inr ht)⟩
      intro v uv
      change M.Y.Adj u.val v ↔ v = x
      rw [nu _ (nd _ (.inr uv))]
      exact or_iff_left (fun ht => by
        have : M.demand v = 1 := uv
        have := (high v ht).1
        omega)
    have pay := price_nine P x h.iso.1 h.free.1 h.free.2 h.three.ge K T
      (by rw [show K.card = U.card from card_map _,sz]) nt
      (fun t ht => mem_filter.mpr ⟨mem_univ _,show 3 ≤ M.demand t by
        have := (high t ht).1
        omega⟩)
      (fun w hw => ⟨(loc w hw).1,(loc w hw).2.1⟩)
      (fun w hw => (loc w hw).2.2)
    rw [h.op.2.1,Nat.cast_one] at pay
    linarith only [h.short,pay]
  · intro v nv ne va vb
    have := nv.demand
    by_contra! n
    let T : R.FVert := ⟨v,(hv v).mpr ⟨nv.adj.ne',ne⟩⟩
    have cv : R.IsCDouble T := by
      simp [ProperChargedRestriction.IsCDouble,demand,T,nv.adj]
      omega
    exact ind T A B cv ca cb va vb ab

private lemma Lower.cycle_unique (h : Lower P x) (hf : C.fLayer ℓ x = 0)
    (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (na : Near M x a) (nb : Near M x b) : a = b := by
  by_contra ne
  have cent (w) (ew : (C.layerGraph ℓ).Adj x w) : Near M x w :=
    (h.kind (layer_le C ℓ ew)).resolve_right (fun dw =>
      h.no_mixed ℓ (.inl hf) ew dw ha na hb nb ne)
  obtain ⟨u,v,au,av,uv⟩ := distinct_link_spokes hf ha
  have xu := (link_edges C ℓ x _ _ au).1
  have xv := (link_edges C ℓ x _ _ av).1
  have sub : ({a,u,v} : Finset M.Vert) ⊆ M.centers :=
    insert_subset (mem_filter.mp na).1 (insert_subset (mem_filter.mp (cent u xu)).1
      (singleton_subset_iff.mpr (mem_filter.mp (cent v xv)).1))
  have bnd (w) (ew : (C.layerGraph ℓ).Adj x w) : 1/3 ≤ price P w x := by
    have d := (full_cycle hf ew).trans (degree_layer C ℓ x w)
    have j : C.spokeOrigFaces x w = 2 := le_antisymm (spoke_bound C x w) d
    have p := price_direct P x h.iso.1 h.free.1 h.free.2 w (layer_le C ℓ ew)
    rw [j] at p
    norm_num at p
    linarith only [p]
  have bound := sum_le_sum_of_subset_of_nonneg sub (f := fun z => price P z x)
    (fun _ _ _ => price_nonneg P _ x)
  rw [sum_insert (by simp [au.ne,av.ne]),sum_pair uv] at bound
  linarith only [bound,h.short,bnd a ha,bnd u xu,bnd v xv]

private lemma Lower.zero (h : Lower P x) (ha : (C.layerGraph ℓ).Adj x a)
    (ga : M.load a = 0) (hb : (C.layerGraph ℓ).Adj x b) :
    M.load b = 0 := by
  by_contra n
  obtain ⟨u,v,xu,xv,gu,gv,uv⟩ := cut C ℓ (fun i => M.load i = 0)
    (h.le_one ℓ) ha hb ga n
  have hx := h.pos
  exact (lower_neighbor_release M x u h.iso (layer_le C ℓ xu) (by omega)).2.2.1 v
    (layer_le C ℓ xv) (by omega) (link_edges C ℓ _ _ _ uv).2

private structure Split (C : TwoLayerCompletion M) (x : M.Vert) (ℓ i : Fin 2) : Prop where
  full : C.fLayer ℓ x = 0
  pos : 0 < deg (C.layerGraph ℓ) x
  path : C.fLayer i x = 1
  sup : ∀ w, M.Y.Adj x w → (C.layerGraph ℓ).Adj x w ∨ (C.layerGraph i).Adj x w
  disj : ∀ w, (C.layerGraph ℓ).Adj x w → ¬ (C.layerGraph i).Adj x w

private lemma split_open (op : C.IsOpenUnit x) : ∃ ℓ i, Split C x ℓ i := by
  have hf := op.2.1
  unfold TwoLayerCompletion.f at hf
  have sub (w) (e : M.Y.Adj x w) : (C.layerGraph 0).Adj x w ∨ (C.layerGraph 1).Adj x w := by
    rw [← C.layers_sup,sup_adj] at e
    exact e
  have n := SimpleGraph.disjoint_left.mp C.layers_disjoint x
  by_cases z : C.fLayer 0 x = 0
  · exact ⟨0,1,z,op.2.2.1,by omega,sub,n⟩
  exact ⟨1,0,by omega,op.2.2.2,by omega,fun w e => (sub w e).symm,fun w a b => n w b a⟩

variable {i m : Fin 2}

private lemma Lower.path_centers (h : Lower P x) (sp : Split C x ℓ i) :
    ∃ a b, Near M x a ∧ (C.layerGraph i).Adj x a ∧ Near M x b ∧
      (C.layerGraph i).Adj x b ∧ a ≠ b := by
  let N := M.centers.filter (M.Y.Adj x)
  have n : (N.filter ((C.layerGraph ℓ).Adj x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact h.cycle_unique sp.full (mem_filter.mp ha).2 (mem_filter.mp hb).2
      (mem_filter.mp ha).1 (mem_filter.mp hb).1
  have sub : N ⊆ N.filter ((C.layerGraph ℓ).Adj x) ∪ N.filter ((C.layerGraph i).Adj x) := by
    intro u hu
    simpa only [mem_union,mem_filter,hu,true_and] using sp.sup _ (mem_filter.mp hu).2
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  have : N.card = 3 := h.three
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (N.filter ((C.layerGraph i).Adj x)).card by omega)
  exact ⟨a,b,(mem_filter.mp ha).1,(mem_filter.mp ha).2,(mem_filter.mp hb).1,(mem_filter.mp hb).2,ab⟩

private lemma Lower.full_pair {m : M.Vert} (h : Lower P x) (nm : Near M x m)
    (gm : M.load m = 0) (hf : C.fLayer ℓ x = 0)
    (ha : (C.layerGraph ℓ).Adj x a) (da : M.IsDoubleVert a) :
    ∃ v b, Near M x v ∧ M.IsDoubleVert b ∧
      (C.origLink ℓ x).Adj a v ∧ (C.origLink ℓ x).Adj a b := by
  obtain ⟨u,v,au,av,uv⟩ := distinct_link_spokes hf ha
  obtain ⟨xu,eu⟩ := link_edges C ℓ x _ _ au
  obtain ⟨xv,ev⟩ := link_edges C ℓ x _ _ av
  rcases h.kind (layer_le C ℓ xu) with nu|du <;> rcases h.kind (layer_le C ℓ xv) with nv|dv
  · exact (uv (h.cycle_unique hf xu xv nu nv)).elim
  · exact ⟨u,v,nu,dv,au,av⟩
  · exact ⟨v,u,nv,du,av,au⟩
  · exact (uv ((h.matching nm gm da du (layer_le C ℓ ha) (layer_le C ℓ xu) eu).2.1
      v dv (layer_le C ℓ xv) ev)).elim

private lemma Lower.path_zero (h : Lower P x) (sp : Split C x ℓ i)
    (ha : (C.layerGraph i).Adj x a) : M.load a = 0 := by
  classical
  by_contra n
  have pos (w) (xw : (C.layerGraph i).Adj x w) : 0 < M.load w :=
    Nat.pos_of_ne_zero (fun e => n (h.zero xw e ha))
  obtain ⟨r,nr,gr⟩ := h.lower
  have xr := (sp.sup r nr).resolve_right (fun e => by have := pos _ e; omega)
  obtain ⟨b,c,nb,xb,nc,xc,bc⟩ := h.path_centers sp
  have path_cent (w) (xw : (C.layerGraph i).Adj x w) : Near M x w :=
    (h.kind (layer_le C i xw)).resolve_right (fun dw =>
      h.no_mixed i (.inr pos) xw dw xb nb xc nc bc)
  have cyc (w) (hw : w ∈ M.doubles.filter (M.Y.Adj x)) : (C.layerGraph ℓ).Adj x w :=
    (sp.sup w (mem_filter.mp hw).2).resolve_right
      (fun e => (path_cent w e).ne (mem_filter.mp (mem_filter.mp hw).1).2 rfl)
  have cnt := h.degree_count
  by_cases call : ∀ w, (C.layerGraph ℓ).Adj x w → M.IsDoubleVert w
  · have bd := cycle_doubles h.iso.1 sp.full sp.pos call
    have sub : M.doubles.filter (M.Y.Adj x) ⊆ univ.filter ((C.layerGraph ℓ).Adj x) :=
      fun w hw => mem_filter.mpr ⟨mem_univ _,cyc w hw⟩
    have := card_le_card sub
    have gx : 5 ≤ M.load x := by omega
    have high (w) (xw : (C.layerGraph i).Adj x w) : 5 ≤ M.load w := by
      by_contra! lt
      have := (lower_neighbor_release M x w h.iso (layer_le C i xw) (lt.trans_le gx)).2.1
      have := pos _ xw
      omega
    obtain ⟨u,v,xu,xv,_,_,uv⟩ := cut C i (fun u => b = u) sp.path.le xb xc rfl bc
    exact loaded_triangle (layer_le C i xu) (layer_le C i xv) (link_edges C i _ _ _ uv).2
      gx (high _ xu) (high _ xv)
  push Not at call
  obtain ⟨m,xm,dm⟩ := call
  have nm := (h.kind (layer_le C ℓ xm)).resolve_right dm
  have gm := h.zero xr gr xm
  have sub : M.doubles.filter (M.Y.Adj x) ⊆ (C.origLink ℓ x).neighborFinset m := by
    intro w hw
    obtain ⟨u,_,nu,_,wu,_⟩ := h.full_pair nm gm sp.full (cyc w hw) (mem_filter.mp (mem_filter.mp hw).1).2
    obtain rfl := h.cycle_unique sp.full (link_edges C ℓ x _ _ wu).1 xm nu nm
    exact (mem_neighborFinset _ _ _).mpr wu.symm
  have bnd := card_le_card sub
  rw [card_neighborFinset_eq_degree,← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] at bnd
  have := bnd.trans ((degree_layer C ℓ x m).trans (spoke_bound C x m))
  have := ((((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1) x).2.2
  omega

private lemma Lower.cover (h : Lower P x) : False := by
  obtain ⟨ℓ,i,sp⟩ := split_open h.op
  obtain ⟨r,s,nr,xr,ns,xs,rs⟩ := h.path_centers sp
  have gm := h.path_zero sp xr
  obtain ⟨a,xa,da⟩ : ∃ a, (C.layerGraph ℓ).Adj x a ∧ M.IsDoubleVert a := by
    obtain ⟨u,xu⟩ := any_spoke sp.pos
    rcases h.kind (layer_le C ℓ xu) with nu|du
    · obtain ⟨v,_,uv,_⟩ := distinct_link_spokes sp.full xu
      have xv := (link_edges C ℓ x _ _ uv).1
      exact ⟨v,xv,(h.kind (layer_le C ℓ xv)).resolve_left
        (fun nv => uv.ne (h.cycle_unique sp.full xu xv nu nv))⟩
    · exact ⟨u,xu,du⟩
  obtain ⟨v,b,nv,db,av,ab⟩ := h.full_pair nr gm sp.full xa da
  obtain ⟨xv,ea⟩ := link_edges C ℓ x _ _ av
  obtain ⟨xb,eab⟩ := link_edges C ℓ x _ _ ab
  obtain ⟨w,_,nw,_,bw,_⟩ := h.full_pair nr gm sp.full xb db
  obtain ⟨xw,eb⟩ := link_edges C ℓ x _ _ bw
  obtain rfl := h.cycle_unique sp.full xv xw nv nw
  have vr : v ≠ r := fun e => sp.disj v xv (e.symm ▸ xr)
  have vs : v ≠ s := fun e => sp.disj v xv (e.symm ▸ xs)
  obtain ⟨pa,_,high⟩ := h.matching nr gm da db (layer_le C ℓ xa) (layer_le C ℓ xb) eab
  have pb := (h.matching nr gm db da (layer_le C ℓ xb) (layer_le C ℓ xa) eab.symm).1
  have hd := high v nv vr ea.symm eb.symm
  have halves := whole_halves C h.iso.1 nv.adj {a,b} (by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨da,ea.symm,.inl pa⟩
    · obtain rfl := mem_singleton.mp hw
      exact ⟨db,eb.symm,.inl pb⟩)
  rw [card_pair ab.ne] at halves
  have hh : 6 ≤ (centerHalves C v x : ℚ) := by exact_mod_cast halves
  have pv : 3/4 ≤ price P v x := by
    unfold price fourPrice
    rw [ite_eq_left hd]
    split_ifs <;> linarith only [hh]
  have minpay (w t) (xw : (C.layerGraph i).Adj x w) (xt : (C.layerGraph i).Adj x t)
      (ne : w ≠ t) : 1/6 ≤ price P w x := by
    obtain ⟨u,v,_,_,e,_,uv⟩ := cut C i (fun u => w = u) sp.path.le xw xt rfl ne
    subst u
    have p := price_direct P x h.iso.1 h.free.1 h.free.2 w (layer_le C i xw)
    have k : 1 ≤ C.spokeOrigFaces x w := by
      refine le_trans ?_ (degree_layer C i x w)
      classical
      rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨v,(mem_neighborFinset _ _ _).mpr uv⟩
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast k) (by norm_num)) p
  have sub : ({v,r,s} : Finset M.Vert) ⊆ M.centers :=
    insert_subset (mem_filter.mp nv).1 (insert_subset (mem_filter.mp nr).1
      (singleton_subset_iff.mpr (mem_filter.mp ns).1))
  have pay := sum_le_sum_of_subset_of_nonneg sub (f := fun z => price P z x)
    (fun _ _ _ => price_nonneg P _ x)
  rw [sum_insert (by simp [vr,vs]),sum_pair rs] at pay
  linarith only [pay,h.short,pv,minpay _ _ xr xs rs,minpay _ _ xs xr rs.symm]

/-- The lower-neighbor and local-minimum estimates apply to the same lists. -/
theorem isolated_loaded (W : Witnesses P) (hx : C.IsOpenUnit x) (hj : x ∉ C.setJ)
    (ht : (M.centers.filter (M.Y.Adj x)).card = 3)
    (hc : 2 ≤ crowdedCount M x + 2 * M.unitDeg x)
    (hi : M.IsIsolatedUnit x) (hg : 0 < M.load x) :
    1 ≤ ∑ z ∈ M.centers, price P z x := by
  by_cases hm : ∀ i, M.Y.Adj x i → M.load x ≤ M.load i
  · exact positive_minimum W hx hj ht hc hi hg hm
  push Not at hm
  obtain ⟨i,xi,lt⟩ := hm
  have h0 : M.unitDeg x = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro w hw
    obtain ⟨hw,hu⟩ := mem_inter.mp hw
    exact hi.2 _ (mem_filter.mp hu).2 ((mem_neighborFinset _ _ _).mp hw)
  by_contra! n
  exact Lower.cover ⟨⟨W,hi,ht,hx,by omega,n⟩,hg,⟨i,xi,(lower_neighbor_release M x i hi xi lt).2.1⟩⟩

/-! ### The unloaded case -/

private abbrev DD (M : LoadedMinFailure D) (x : M.Vert) : Set M.Vert :=
  {w | M.IsDoubleVert w ∧ M.Y.Adj x w}

private abbrev DH (M : LoadedMinFailure D) (x : M.Vert) := M.Y.induce (DD M x)

private noncomputable def block {M : LoadedMinFailure D} {x : M.Vert}
    (A : (DH M x).ConnectedComponent) : Finset M.Vert :=
  univ.filter fun w => ∃ hw : w ∈ DD M x, (DH M x).connectedComponentMk ⟨w,hw⟩ = A

private lemma block_mem {A : (DH M x).ConnectedComponent} {w : M.Vert} :
    w ∈ block A ↔ ∃ hw : w ∈ DD M x, (DH M x).connectedComponentMk ⟨w,hw⟩ = A := by
  simp [block]

private lemma in_block {A : (DH M x).ConnectedComponent} {w : M.Vert} (hw : w ∈ block A) :
    M.IsDoubleVert w ∧ M.Y.Adj x w := (block_mem.mp hw).choose

private lemma join_block {A : (DH M x).ConnectedComponent} (ha : a ∈ block A)
    (hb : b ∈ DD M x) (ab : M.Y.Adj a b) : b ∈ block A := by
  obtain ⟨ha,he⟩ := block_mem.mp ha
  have e : (DH M x).Adj ⟨a,ha⟩ ⟨b,hb⟩ := ab
  exact block_mem.mpr ⟨hb,(ConnectedComponent.connectedComponentMk_eq_of_adj e).symm.trans he⟩

private lemma block_eq {A B : (DH M x).ConnectedComponent}
    (ha : a ∈ block A) (hb : a ∈ block B) : A = B := by
  obtain ⟨ha,ea⟩ := block_mem.mp ha
  obtain ⟨hb,eb⟩ := block_mem.mp hb
  exact ea.symm.trans eb

private lemma block_bound (hx : M.IsUnitVert x) (A : (DH M x).ConnectedComponent) :
    (block A).card ≤ 4 ∧ (4 ≤ (block A).card →
      ∃ a b c d, block A = {a,b,c,d} ∧ IsInducedPath M.Y [a,b,c,d]) := by
  have t := (unit_double_neighbors_small_components M).2 x hx A
  change ((block A).card ≤ 3 ∧ _) ∨ (∃ b c d, block A = {b,c,d} ∧ _) ∨
    (∃ b c d e, block A = {b,c,d,e} ∧ _) at t
  rcases t with h|⟨a,b,c,ht,_⟩|⟨a,b,c,d,ht,p⟩
  · omega
  · rw [ht]
    have := card_insert_le a ({b,c} : Finset M.Vert)
    have : ({b,c} : Finset M.Vert).card ≤ 2 := card_le_two
    omega
  refine ⟨?_,fun _ => ⟨a,b,c,d,ht,p⟩⟩
  rw [ht]
  have := card_insert_le a ({b,c,d} : Finset M.Vert)
  have := card_insert_le b ({c,d} : Finset M.Vert)
  have : ({c,d} : Finset M.Vert).card ≤ 2 := card_le_two
  omega

private lemma mark_demand {r s w : M.Vert} (R : ProperChargedRestriction M)
    (xw : M.Y.Adj x w) (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (wr : M.Y.Adj w r) (ws : M.Y.Adj w s) (rs : r ≠ s)
    (hv : ∀ u, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ w ∧ u ≠ r ∧ u ≠ s)
    (hq : ∀ i : R.FVert, R.charge i = M.load i.val +
      ((if M.Y.Adj r i.val then 1 else 0) + (if M.Y.Adj s i.val then 1 else 0)))
    (v : R.FVert) :
    R.cDemand v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0) -
      (if M.Y.Adj w v.val then 1 else 0) := by
  have h := outsideDegree R.fVerts {x,w,r,s} (by simp [hv]) v
  rw [card_filter,sum_insert (by simp [xw.ne,xr.ne,xs.ne]),sum_insert
    (show w ∉ ({r,s} : Finset M.Vert) by simp [wr.ne,ws.ne]),sum_pair rs] at h
  change deg R.F v + _ = _ at h
  unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
  rw [hq]
  rw [adj_comm (u := v.val) (v := x),adj_comm (u := v.val) (v := w),
    adj_comm (u := v.val) (v := r),adj_comm (u := v.val) (v := s)] at h
  by_cases e : M.Y.Adj x v.val <;> by_cases f : M.Y.Adj w v.val <;>
    simp only [e,f,↓reduceIte] at h ⊢ <;> omega

private lemma no_two_fours (hx : M.IsUnitVert x)
    (A B : (DH M x).ConnectedComponent) (ne : A ≠ B)
    (hA : 4 ≤ (block A).card) (hB : 4 ≤ (block B).card) : False := by
  classical
  obtain ⟨r,w,s,_,eq,p⟩ := (block_bound hx A).2 hA
  obtain ⟨u,v,t,q,e,g⟩ := (block_bound hx B).2 hB
  have hr : r ∈ block A := by simp [eq]
  have hw : w ∈ block A := by simp [eq]
  have hs : s ∈ block A := by simp [eq]
  have rs : r ≠ s := by have := p.1; simp at this; tauto
  have nr : ¬M.Y.Adj r s := fun h => by have := (p.2 0 2).mp h; simp at this
  have wr : M.Y.Adj w r := (p.2 1 0).mpr (.inr rfl)
  have ws : M.Y.Adj w s := (p.2 1 2).mpr (.inl rfl)
  have xr := (in_block hr).2
  have xs := (in_block hs).2
  obtain ⟨dw,xw⟩ := in_block hw
  obtain ⟨_,R,hH,_,hv,hq,_⟩ := unit_double_two_mark_deletion M x w r s hx dw xw
    rs nr xr xs wr ws
  have dem := mark_demand R xw xr xs wr ws rs hv hq
  have mem (i) (hi : i ∈ block B) : i ∈ R.fVerts := by
    have n : i ∉ block A := fun h => ne (block_eq h hi)
    exact (hv _).mpr ⟨(in_block hi).2.ne',fun k => n (k.symm ▸ hw),
      fun k => n (k.symm ▸ hr),fun k => n (k.symm ▸ hs)⟩
  have unit (i : R.FVert) (hi : i.val ∈ block B) : R.IsCUnit i := by
    have d : M.demand i.val = 2 := (in_block hi).1
    have wi : ¬M.Y.Adj w i.val := fun k => ne (block_eq (join_block hw (in_block hi) k) hi)
    simp [ProperChargedRestriction.IsCUnit,dem,d,wi,(in_block hi).2]
  have hu : u ∈ block B := by simp [e]
  have hv : v ∈ block B := by simp [e]
  have ht : t ∈ block B := by simp [e]
  have hq : q ∈ block B := by simp [e]
  let U : R.FVert := ⟨u,mem u hu⟩
  let V' : R.FVert := ⟨v,mem v hv⟩
  let T : R.FVert := ⟨t,mem t ht⟩
  let Q : R.FVert := ⟨q,mem q hq⟩
  have ut : u ≠ t := by have := g.1; simp at this; tauto
  have qu : q ≠ u := by have := g.1; simp at this; grind
  have qv : q ≠ v := by have := g.1; simp at this; grind
  have qt : R.F.Adj Q T := (g.2 3 2).mpr (.inr rfl)
  have path : IsInducedPath R.F [U,V',T] :=
    path3 R.F U V' T ((g.2 0 1).mpr (.inl rfl)) ((g.2 1 2).mpr (.inl rfl))
      (fun t => ut (congrArg Subtype.val t))
      (fun n => by have := (g.2 0 2).mp n; simp at this)
  have hc := hB.trans (card_le_card (show block B ⊆ R.fVerts from fun i h => mem i h))
  have low := ((three_unit_path_charge_thresholds M R hc U V' T
    (unit U hu) (unit V' hv) (unit T ht) path).1 (by omega)).2.2.2 Q
      (fun e => qu (congrArg Subtype.val e)) (fun e => qv (congrArg Subtype.val e)) qt.ne
  rw [unit Q hq,ite_eq_left qt] at low
  omega

private lemma Short.pivot_center (s : Short P x) :
    ∃ z, Near M x z ∧ ∀ w, Near M x w → w ≠ z → Quiet M x w := by
  by_cases h : ∃ z, Near M x z ∧ ¬ Quiet M x z
  · obtain ⟨z,hz,qz⟩ := h
    have p (w) (nw : Near M x w) (qw : ¬ Quiet M x w) :
        ¬ (M.IsLowCenter w ∧ 4 ≤ M.unitDeg w) := by
      rintro ⟨low,n⟩
      have := (low_bounds s.iso low nw.adj qw).1
      omega
    exact ⟨z,hz,fun w nw wz => Classical.byContradiction
      (fun n => wz (s.only nw hz (p _ nw n) (p _ hz qz)))⟩
  push Not at h
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (M.centers.filter (M.Y.Adj x)).card by rw [s.three];decide)
  exact ⟨z,hz,fun w nw _ => h w nw⟩

private lemma Short.two_blocks (s : Short P x) (g : M.load x = 0) :
    ∃ (ℓ : Fin 2) (A B : (DH M x).ConnectedComponent), A ≠ B ∧
      (∃ a ∈ block A, (C.layerGraph ℓ).Adj x a) ∧
      (∃ b ∈ block B, (C.layerGraph ℓ).Adj x b) := by
  classical
  let K := M.doubles.filter (M.Y.Adj x)
  have ct : K.card = 8 := by have := s.degree_count; unfold K; omega
  have make (d) (hd : d ∈ K) : ∃ A : (DH M x).ConnectedComponent, d ∈ block A :=
    ⟨_,block_mem.mpr ⟨⟨(mem_filter.mp (mem_filter.mp hd).1).2,(mem_filter.mp hd).2⟩,rfl⟩⟩
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨A,hd⟩ := make _ hd
  by_contra! n
  have one (ℓ : Fin 2) : ∃ B : (DH M x).ConnectedComponent,
      K.filter ((C.layerGraph ℓ).Adj x) ⊆ block B := by
    by_cases e : (K.filter ((C.layerGraph ℓ).Adj x)).Nonempty
    · obtain ⟨u,hu⟩ := e
      obtain ⟨hu,xu⟩ := mem_filter.mp hu
      obtain ⟨B,bu⟩ := make u hu
      refine ⟨B,?_⟩
      intro v hv
      obtain ⟨hv,xv⟩ := mem_filter.mp hv
      obtain ⟨L,lv⟩ := make v hv
      have eq : B = L := Classical.byContradiction (fun ne =>
        n ℓ B L ne ⟨u,bu,xu⟩ v lv xv)
      exact eq.symm ▸ lv
    exact ⟨A,fun v hv => (e ⟨v,hv⟩).elim⟩
  obtain ⟨B,hB⟩ := one 0
  obtain ⟨L,hL⟩ := one 1
  have sub : K ⊆ block B ∪ block L := by
    intro w hw
    have xw := (mem_filter.mp hw).2
    rw [← C.layers_sup,sup_adj] at xw
    exact mem_union.mpr (xw.imp (fun e => hB (mem_filter.mpr ⟨hw,e⟩))
      (fun e => hL (mem_filter.mpr ⟨hw,e⟩)))
  have := (block_bound s.iso.1 B).1
  have := (block_bound s.iso.1 L).1
  have := (card_le_card sub).trans (card_union_le _ _)
  apply no_two_fours s.iso.1 B L _ (by omega) (by omega)
  rintro rfl
  rw [union_self] at sub
  have := card_le_card sub
  omega

private def branch (z : M.Vert) (A : (DH M x).ConnectedComponent) (w : M.Vert) : Prop :=
  w ≠ z ∧ ∃ d ∈ block A, d = w ∨ M.Y.Adj d w

private lemma branch_start (nz : Near M x z) {A : (DH M x).ConnectedComponent}
    (ha : a ∈ block A) : branch z A a :=
  ⟨(nz.ne (in_block ha).1).symm,a,ha,.inl rfl⟩

private lemma Short.branch_step (s : Short P x)
    (q : ∀ w, Near M x w → w ≠ z → Quiet M x w) {A : (DH M x).ConnectedComponent}
    (ha : branch z A a) (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (ab : M.Y.Adj a b) (bz : b ≠ z) : branch z A b := by
  obtain ⟨az,d,hd,e|e⟩ := ha
  · subst d
    exact ⟨bz,a,hd,.inr ab⟩
  rcases s.kind xa with na|da
  · exact ⟨bz,d,hd,or_iff_not_imp_left.mpr (q a na az d b (in_block hd).2 xb e.symm ab)⟩
  exact ⟨bz,a,join_block hd ⟨da,xa⟩ e,.inr ab⟩

private lemma Short.branch_unique (s : Short P x)
    (q : ∀ w, Near M x w → w ≠ z → Quiet M x w) {A B : (DH M x).ConnectedComponent}
    (ha : branch z A a) (hb : branch z B a) (xa : M.Y.Adj x a) : A = B := by
  obtain ⟨az,d,hd,e⟩ := ha
  obtain ⟨_,w,hw,f⟩ := hb
  rcases s.kind xa with na|da
  · have ne (u) (hu : M.IsDoubleVert u) : u ≠ a := (na.ne hu).symm
    have ad := (e.resolve_left (ne _ (in_block hd).1)).symm
    have aw := (f.resolve_left (ne _ (in_block hw).1)).symm
    by_cases dw : d = w
    · subst w
      exact block_eq hd hw
    exact block_eq (join_block hd (in_block hw)
      (q a na az d w (in_block hd).2 (in_block hw).2 ad aw dw)) hw
  · have h (T : (DH M x).ConnectedComponent) (r) (hr : r ∈ block T)
        (g : r = a ∨ M.Y.Adj r a) : a ∈ block T :=
      g.elim (fun eq => eq ▸ hr) (fun k => join_block hr ⟨da,xa⟩ k)
    exact block_eq (h _ _ hd e) (h _ _ hw f)
private lemma Short.positive (h : Short P x)
    (hf : C.fLayer ℓ x = 1) (hz : (C.layerGraph ℓ).Adj x z)
    (jz : C.spokeOrigFaces x z = 2) (xa : M.Y.Adj x a) :
    1 ≤ C.spokeOrigFaces x a := by
  by_cases e : a = z
  · rw [e,jz]; decide
  by_cases ha : (C.layerGraph ℓ).Adj x a
  · obtain ⟨r,s,_,_,rfl,_,rs⟩ := cut C ℓ (fun r => a = r) hf.le ha hz rfl e
    refine le_trans ?_ (degree_layer C ℓ x a)
    classical
    rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨s,(mem_neighborFinset _ _ _).mpr rs⟩
  · have hg := h.op.2.1
    unfold TwoLayerCompletion.f at hg
    rw [← C.layers_sup, sup_adj] at xa
    fin_cases ℓ
    · change C.fLayer 0 x = 1 at hf
      exact le_trans (by decide : 1 ≤ 2) ((full_cycle (by omega) (xa.resolve_left ha)).trans
        (degree_layer C 1 x a))
    · change C.fLayer 1 x = 1 at hf
      exact le_trans (by decide : 1 ≤ 2) ((full_cycle (by omega) (xa.resolve_right ha)).trans
        (degree_layer C 0 x a))


private lemma Short.separate (s : Short P x)
    (q : ∀ w, Near M x w → w ≠ z → Quiet M x w) (hz : Near M x z)
    {A B : (DH M x).ConnectedComponent} (ne : A ≠ B)
    (ha : a ∈ block A) (xa : (C.layerGraph ℓ).Adj x a)
    (hb : b ∈ block B) (xb : (C.layerGraph ℓ).Adj x b) :
    (C.layerGraph ℓ).Adj x z ∧ ∃ r, (C.origLink ℓ x).Adj z r ∧ branch z A r := by
  have nb : ¬branch z A b := fun h =>
    ne (s.branch_unique q h (branch_start hz hb) (in_block hb).2)
  obtain ⟨u,v,xu,xv,au,nv,uv⟩ := cut C ℓ (branch z A) (s.le_one ℓ) xa xb
    (branch_start hz ha) nb
  have vz : v = z := Classical.byContradiction fun e =>
    nv (s.branch_step q au (layer_le C ℓ xu) (layer_le C ℓ xv) (link_edges C ℓ _ _ _ uv).2 e)
  subst v
  exact ⟨xv,u,uv.symm,au⟩

private lemma Short.bad_center (s : Short P x)
    (q : ∀ w, Near M x w → w ≠ z → Quiet M x w) (hz : Near M x z)
    {A B : (DH M x).ConnectedComponent} (ne : A ≠ B)
    (ha : a ∈ block A) (xa : (C.layerGraph ℓ).Adj x a)
    (hb : b ∈ block B) (xb : (C.layerGraph ℓ).Adj x b) :
    (C.layerGraph ℓ).Adj x z ∧ C.fLayer ℓ x = 1 ∧ ¬Quiet M x z ∧
      C.spokeOrigFaces x z = 2 ∧
      ∀ w, Near M x w → w ≠ z → C.spokeOrigFaces x w = 1 := by
  classical
  obtain ⟨xz,r,zr,ar⟩ := s.separate q hz ne ha xa hb xb
  obtain ⟨_,t,zt,bt⟩ := s.separate q hz ne.symm hb xb ha xa
  obtain ⟨xr,yr⟩ := link_edges C ℓ x z r zr
  obtain ⟨xt,yt⟩ := link_edges C ℓ x z t zt
  have inj : r ≠ t := fun eq => ne (s.branch_unique q ar (eq.symm ▸ bt) (layer_le C ℓ xr))
  have na : ¬ M.Y.Adj r t := fun e =>
    ne (s.branch_unique q (s.branch_step q ar (layer_le C ℓ xr)
      (layer_le C ℓ xt) e bt.1) bt (layer_le C ℓ xt))
  have nq : ¬Quiet M x z := fun h =>
    na (h r t (layer_le C ℓ xr) (layer_le C ℓ xt) yr yt inj)
  have nj : ¬(M.IsLowCenter z ∧ 4 ≤ M.unitDeg z) := fun h =>
    (not_lt.mpr (low_bounds s.iso h.1 hz.adj nq).1) h.2
  have jz : C.spokeOrigFaces x z = 2 :=
    le_antisymm (spoke_bound C x z) ((two_neighbors zr zt inj).trans (degree_layer C ℓ x z))
  have hf : C.fLayer ℓ x = 1 := by
    have := s.le_one ℓ
    by_contra n
    have zero : C.fLayer ℓ x = 0 := by omega
    let G := C.origLink ℓ x
    let F := univ.filter fun u => (C.layerGraph ℓ).Adj x u ∧ branch z A u
    have fr : r ∈ F := mem_filter.mpr ⟨mem_univ _,xr,ar⟩
    have fn : z ∉ F := fun g => (mem_filter.mp g).2.2.1 rfl
    apply lost_parity G F fr fn _ zr
    · intro u hu v uv vn
      obtain ⟨_,xu,au⟩ := mem_filter.mp hu
      obtain ⟨xv,e⟩ := link_edges C ℓ x _ _ uv
      have vz : v = z := Classical.byContradiction fun v' =>
        vn (mem_filter.mpr ⟨mem_univ _,xv,s.branch_step q au
          (layer_le C ℓ xu) (layer_le C ℓ xv) e v'⟩)
      subst v
      refine ⟨?_,rfl⟩
      by_contra diff
      have ut : u ≠ t := fun eq => ne (s.branch_unique q au (eq.symm ▸ bt) (layer_le C ℓ xu))
      have bound : (G.neighborFinset z).card ≤ 2 := by
        rw [card_neighborFinset_eq_degree,← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card]
        exact (degree_layer C ℓ x z).trans jz.le
      exact (not_lt.mpr bound) (two_lt_card.mpr ⟨u,(mem_neighborFinset _ _ _).mpr uv.symm,
        r,(mem_neighborFinset _ _ _).mpr zr,t,(mem_neighborFinset _ _ _).mpr zt,diff,ut,inj⟩)
    · intro u hu
      exact le_antisymm ((degree_layer C ℓ x u).trans (spoke_bound C x u))
        (full_cycle zero (mem_filter.mp hu).2.1)
  refine ⟨xz,hf,nq,jz,?_⟩
  intro w nw wz
  let N := M.centers.filter (M.Y.Adj x)
  have h := s.bonus_sum hz nj
  rw [← add_sum_erase N _ hz,← add_sum_erase (N.erase z) _ (mem_erase.mpr ⟨wz,nw⟩)] at h
  have one (u) (hu : u ∈ (N.erase z).erase w) :=
    s.positive hf xz jz (mem_filter.mp (mem_erase.mp (mem_erase.mp hu).2).2).2
  have l := sum_le_sum one
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_erase.mpr ⟨wz,nw⟩),
    card_erase_of_mem hz,s.three] at l
  have := s.positive hf xz jz nw.adj
  omega

private lemma full_triangle (hx : M.IsUnitVert x) (hf : C.fLayer ℓ x = 0)
    (d : 0 < deg (C.layerGraph ℓ) x)
    (all : ∀ w, (C.layerGraph ℓ).Adj x w → M.IsDoubleVert w) :
    ∃ K : Finset M.Vert, IsFullDoubleTriangleLink C x ℓ K := by
  let K := univ.filter ((C.layerGraph ℓ).Adj x)
  have bd : K.card ≤ 3 := cycle_doubles hx hf d all
  have mem (u) (h : (C.layerGraph ℓ).Adj x u) : u ∈ K := mem_filter.mpr ⟨mem_univ _,h⟩
  have adj (u) (hu : u ∈ K) : (C.layerGraph ℓ).Adj x u := (mem_filter.mp hu).2
  have card (u) (hu : u ∈ K) {v w : M.Vert}
      (uv : (C.origLink ℓ x).Adj u v) (uw : (C.origLink ℓ x).Adj u w) (vw : v ≠ w) :
      K = {u,v,w} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hu (insert_subset (mem _ (link_edges C ℓ _ _ _ uv).1)
        (singleton_subset_iff.mpr (mem _ (link_edges C ℓ _ _ _ uw).1)))
    · simpa [uv.ne,uw.ne,vw] using bd
  refine ⟨K,?_,fun w => ⟨mem w,adj w⟩,fun w hw => ⟨all _ (adj _ hw),?_⟩,?_⟩
  · obtain ⟨a,xa⟩ := any_spoke d
    obtain ⟨u,v,au,av,uv⟩ := distinct_link_spokes hf xa
    rw [card _ (mem _ xa) au av uv]
    simp [au.ne,av.ne,uv]
  · exact le_antisymm ((degree_layer C ℓ x w).trans (spoke_bound C x w))
      (full_cycle hf (adj _ hw))
  · intro u hu v hv ne
    obtain ⟨w,t,uw,ut,wt⟩ := distinct_link_spokes hf (adj u hu)
    change v ∈ K at hv
    rw [card u hu uw ut wt] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact (link_edges C ℓ _ _ _ uw).2
    · exact (link_edges C ℓ _ _ _ ut).2

private lemma Short.quiet_touch (s : Short P x)
    (q : ∀ w, (C.layerGraph ℓ).Adj x w → w ≠ z → Quiet M x w)
    (xz : (C.layerGraph ℓ).Adj x z)
    (ha : (C.layerGraph ℓ).Adj x a) (az : a ≠ z) :
    M.Y.Adj z a ∧ ∃ r, (C.origLink ℓ x).Adj z r ∧ (a = r ∨ M.Y.Adj a r) := by
  obtain ⟨r,v,hr,hv,ar,nv,rv⟩ := cut C ℓ (group M z a) (s.le_one ℓ) ha xz
    ⟨az,.inl rfl⟩ (fun g => g.1 rfl)
  have e := (link_edges C ℓ x r v rv).2
  have qr := q r hr ar.1
  have vz : v = z := by
    by_contra n
    apply nv
    refine ⟨n,or_iff_not_imp_left.mpr (fun av => ?_)⟩
    rcases ar.2 with rfl|ra
    · exact e
    exact qr a v (layer_le C ℓ ha) (layer_le C ℓ hv) ra.symm e av
  subst v
  refine ⟨?_,r,rv.symm,ar.2⟩
  rcases ar.2 with rfl|ra
  · exact e.symm
  exact qr z a (layer_le C ℓ xz) (layer_le C ℓ ha) e ra.symm az.symm

private lemma Short.price_cap (s : Short P x) (hz : Near M x z)
    (j : C.spokeOrigFaces x z = 2) (nq : ¬Quiet M x z)
    (n : 4 ≤ (commonDoubles M x z).card) :
    M.demand z = 4 ∧ (claims M z x).card < 2 := by
  let N := M.centers.filter (M.Y.Adj x)
  have low : (∑ w ∈ N, price P w x) < 1 := lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => price_nonneg P _ _)) s.short
  have pay := sum_le_sum (s := N.erase z) (fun w hw =>
    price_direct P x s.iso.1 s.free.1 s.free.2 w (mem_filter.mp (mem_erase.mp hw).2).2)
  simp only [div_eq_mul_inv,← sum_mul] at pay
  rw [← add_sum_erase N _ hz] at low
  have fc := center_face_count C x
  rw [s.op.2.1,s.three,← add_sum_erase N _ hz,j] at fc
  have bd : (2:ℚ) ≤ ∑ w ∈ N.erase z, (C.spokeOrigFaces x w : ℚ) := by
    exact_mod_cast (show 2 ≤ ∑ w ∈ N.erase z, C.spokeOrigFaces x w by omega)
  have pz : price P z x < 2/3 := by linarith only [bd,pay,low]
  have fm := s.no_mates z
  have hd := hz.demand
  have hh := flank_halves C s.iso.1 hz.adj
  have hk : (4:ℚ) ≤ centerHalves C z x := by exact_mod_cast
    (show 4 ≤ centerHalves C z x by omega)
  unfold price fourPrice at pz
  split at pz
  · split at pz
    · next e =>
      refine ⟨e,?_⟩
      by_contra! m
      have hw := whole_halves C s.iso.1 hz.adj (claims M z x) (fun w hw => by
        obtain ⟨zw,dw,hw⟩ := mem_claims.mp hw
        exact ⟨dw,zw,hw⟩)
      have hl : (6:ℚ) ≤ centerHalves C z x := by exact_mod_cast
        (show 6 ≤ centerHalves C z x by omega)
      split_ifs at pz <;> linarith only [hl,pz]
    · exfalso
      linarith only [hk,pz]
  · next e =>
    have ld := (low_bounds s.iso (show M.demand z = 3 by omega) hz.adj nq).2 n
    have hld : 1 ≤ M.unitDeg z := card_pos.mpr ⟨x,mem_inter.mpr
      ⟨(mem_neighborFinset _ _ _).mpr hz.adj.symm,mem_filter.mpr ⟨mem_univ _,s.iso.1⟩⟩⟩
    have lc : 6 ≤ cost P z x := by
      simp only [cost,directSixths,hz.adj.symm,s.free.1,s.free.2,not_false_eq_true,and_self,
        or_true,↓reduceIte]
      apply le_trans _ (le_max_right _ _)
      simp only [lowSixths,le_antisymm ld hld,↓reduceIte]
      split_ifs <;> decide
    have lp : 0 ≤ listPay (lists P) z x := le_trans (by positivity) (list_min _ _ _)
    have hl := Nat.cast_le (α := ℚ) |>.mpr lc
    push_cast at hl
    exfalso
    linarith only [pz,hl,lp]

private lemma Short.path_marked (s : Short P x)
    (q : ∀ w, Near M x w → w ≠ z → Quiet M x w)
    (xz : (C.layerGraph ℓ).Adj x z) (hz : Near M x z)
    (j : C.spokeOrigFaces x z = 2) (nq : ¬Quiet M x z)
    (n : 5 ≤ (M.doubles.filter ((C.layerGraph ℓ).Adj x)).card) :
    ∃ d, M.IsDoubleVert d ∧ (C.layerGraph ℓ).Adj x d ∧ ¬Quiet M x d := by
  classical
  by_contra! ok
  have qa (w) (xw : (C.layerGraph ℓ).Adj x w) (ne : w ≠ z) : Quiet M x w :=
    (s.kind (layer_le C ℓ xw)).elim (fun hw => q _ hw ne) (fun dw => ok _ dw xw)
  let K := M.doubles.filter ((C.layerGraph ℓ).Adj x)
  have info (w) (hw : w ∈ K) : M.IsDoubleVert w ∧ M.Y.Adj x w ∧ M.Y.Adj z w ∧
      ∃ r, (C.origLink ℓ x).Adj z r ∧ (w = r ∨ M.Y.Adj w r) := by
    obtain ⟨dw,xw⟩ := mem_filter.mp hw
    have wd := (mem_filter.mp dw).2
    exact ⟨wd,layer_le C ℓ xw,s.quiet_touch qa xz xw (hz.ne wd).symm⟩
  have sub : K ⊆ commonDoubles M x z := fun w hw =>
    mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hw).1,(info _ hw).2.2.1⟩,(info _ hw).2.1⟩
  obtain ⟨dz,nc⟩ := s.price_cap hz j nq (by
    have := card_le_card sub
    change 5 ≤ K.card at n
    omega)
  let F := (C.origLink ℓ x).neighborFinset z
  let A := fun r => K.filter fun w => w = r ∨ M.Y.Adj w r
  have one (r) (hr : r ∈ F) : (A r).card ≤ 2 := by
    obtain ⟨xr,_⟩ := link_edges C ℓ x z r ((mem_neighborFinset _ _ _).mp hr)
    have qr := qa _ xr ((mem_neighborFinset _ _ _).mp hr).ne'
    by_contra! long
    obtain ⟨L,ls,nl⟩ := exists_subset_card_eq (show 3 ≤ (A r).card by omega)
    have st : ∀ w ∈ L, M.IsDoubleVert w ∧ M.Y.Adj x w := fun w hw =>
      ⟨(info _ (mem_filter.mp (ls hw)).1).1,(info _ (mem_filter.mp (ls hw)).1).2.1⟩
    have cl : M.Y.IsClique (L : Set M.Vert) := by
      intro a ha b hb ne
      have i := (mem_filter.mp (ls ha)).2
      have k := (mem_filter.mp (ls hb)).2
      rcases i with rfl|i
      · exact (k.resolve_left ne.symm).symm
      rcases k with rfl|k
      · exact i
      exact qr a b (st _ ha).2 (st _ hb).2 i.symm k.symm ne
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨all,_,ex⟩ := double_triangle_spokes_exclusive_le_four M x z s.iso.1 hz.demand
      hz.adj L nl st cl ⟨w,hw,(info _ (mem_filter.mp (ls hw)).1).2.2.1⟩
    have := card_le_card (show L ⊆ claims M z x from fun v hv =>
      mem_claims.mpr ⟨all _ hv,(st _ hv).1,.inr ⟨hz.adj.symm,ex dz.le _ hv⟩⟩)
    omega
  have ks : K ⊆ F.biUnion A := by
    intro w hw
    obtain ⟨r,zr,e⟩ := (info _ hw).2.2.2
    exact mem_biUnion.mpr ⟨r,(mem_neighborFinset _ _ _).mpr zr,mem_filter.mpr ⟨hw,e⟩⟩
  have ct := (card_le_card ks).trans ((card_biUnion_le).trans (sum_le_sum one))
  have bound : F.card ≤ 2 := by
    unfold F
    rw [card_neighborFinset_eq_degree,← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card]
    exact (degree_layer C ℓ x z).trans j.le
  rw [sum_const,smul_eq_mul] at ct
  change 5 ≤ K.card at n
  omega

/-- The only isolated open triple not settled by the spoke estimates has an
    opposite private double triangle and a marked double in its path. -/
structure Marked (C : TwoLayerCompletion M) (x : M.Vert) (ℓ : Fin 2)
    (K : Finset M.Vert) (d r t : M.Vert) : Prop where
  link : IsFullDoubleTriangleLink C x ℓ K
  full : C.fLayer ℓ x = 0
  zero : M.load x = 0
  priv : ∀ i ∈ K, M.IsPrivateTo i x
  double : M.IsDoubleVert d
  outside : d ∉ K
  xd : M.Y.Adj x d
  diff : r ≠ t
  miss : ¬M.Y.Adj r t
  xr : M.Y.Adj x r
  xt : M.Y.Adj x t
  dr : M.Y.Adj d r
  dt : M.Y.Adj d t
  light : ∀ z ∈ M.centers.filter (M.Y.Adj x), C.spokeOrigFaces x z = 2 →
    M.IsLowCenter z → M.unitDeg z ≤ 3

private lemma Short.marked (s : Short P x) (g : M.load x = 0) (nj : x ∉ C.setJ) :
    ∃ ℓ K d r t, Marked C x ℓ K d r t ∧ 5/6 ≤ ∑ w ∈ M.centers.filter (M.Y.Adj x), baseRate P w x := by
  classical
  obtain ⟨z,nz,q⟩ := s.pivot_center
  obtain ⟨i,A,B,ne,a,bc⟩ := s.two_blocks g
  obtain ⟨a,ha,xa⟩ := a
  obtain ⟨b,hb,xb⟩ := bc
  obtain ⟨xz,hp,nq,jz,others⟩ := s.bad_center q nz ne ha xa hb xb
  obtain ⟨ℓ,j,sp⟩ := split_open s.op
  have ij : i = j := by
    by_contra n
    have ie : i = ℓ := by
      have lt : ℓ ≠ j := fun e => by
        have h := sp.full
        rw [e,sp.path] at h
        contradiction
      omega
    rw [ie,sp.full] at hp
    contradiction
  subst j
  have all (u) (xu : (C.layerGraph ℓ).Adj x u) : M.IsDoubleVert u := by
    rcases s.kind (layer_le C ℓ xu) with nu|du
    · have := others _ nu (fun e => sp.disj u xu (e.symm ▸ xz))
      have := (full_cycle sp.full xu).trans (degree_layer C ℓ x u)
      omega
    exact du
  obtain ⟨K,link⟩ := full_triangle s.iso.1 sp.full sp.pos all
  have sub : M.doubles.filter (M.Y.Adj x) ⊆ K ∪ M.doubles.filter ((C.layerGraph i).Adj x) := by
    intro w hw
    obtain ⟨dw,xw⟩ := mem_filter.mp hw
    exact mem_union.mpr ((sp.sup _ xw).imp (link.2.1 w).mp (fun h => mem_filter.mpr ⟨dw,h⟩))
  have ct := (card_le_card sub).trans (card_union_le _ _)
  have := s.degree_count
  have := link.1
  obtain ⟨d,dd,xd,qn⟩ := s.path_marked q xz nz jz nq (by omega)
  unfold Quiet at qn
  push Not at qn
  obtain ⟨r,t,xr,xt,dr,dt,rt,miss⟩ := qn
  have nd : d ∉ K := fun hd => sp.disj d ((link.2.1 _).mpr hd) xd
  have priv := ((marked_opposite_triangle_coverage C).2 x ℓ K d r t
    (mem_filter.mpr ⟨mem_univ _,s.iso.1⟩) nj (.inl s.op) s.three.ge link
    (mem_filter.mpr ⟨mem_univ _,dd⟩) nd (layer_le C i xd) rt miss xr xt dr dt).2.1
  refine ⟨ℓ,K,d,r,t,⟨link,sp.full,g,priv,dd,nd,layer_le C i xd,rt,miss,xr,xt,dr,dt,?_⟩,?_⟩
  · intro w nw jw low
    by_cases e : w = z
    · subst w
      exact (low_bounds s.iso low nz.adj nq).1
    have := others w nw e
    omega
  let N := M.centers.filter (M.Y.Adj x)
  have pay := sum_le_sum (s := N.erase z) (fun w hw =>
    direct_base P x s.iso.1 s.free.1 s.free.2 w (mem_filter.mp (mem_erase.mp hw).2).2)
  simp only [div_eq_mul_inv,← sum_mul] at pay
  rw [← add_sum_erase N _ nz]
  have fc := center_face_count C x
  rw [s.op.2.1,s.three,← add_sum_erase N _ nz,jz] at fc
  have bd : (2:ℚ) ≤ ∑ w ∈ N.erase z, (C.spokeOrigFaces x w : ℚ) := by
    exact_mod_cast (show 2 ≤ ∑ w ∈ N.erase z, C.spokeOrigFaces x w by omega)
  have n : ¬(M.IsLowCenter z ∧ 4 ≤ M.unitDeg z) := fun h =>
    (not_lt.mpr (low_bounds s.iso h.1 nz.adj nq).1) h.2
  have bonus := s.bonus_base nz n
  rw [jz] at bonus
  push_cast at bonus
  linarith only [pay,bonus,bd]

/-! ### The opposite faces of a full private triangle -/

variable {K : Finset M.Vert}

private structure Opp (P : PreliminaryClassification C) (x : M.Vert) (ℓ : Fin 2)
    (K : Finset M.Vert) : Prop where
  xunit : M.IsUnitVert x
  full : C.fLayer ℓ x = 0
  link : IsFullDoubleTriangleLink C x ℓ K
  priv : ∀ w ∈ K, M.IsPrivateTo w x
  deferred : x ∉ P.identTriOwners

namespace Opp

private lemma src (o : Opp P x ℓ K) {d : (C.tri ℓ).graph.Dart}
    (dx : d.fst = x) (h : d.snd ∈ K) : C.IsWhollyOriginalDart ℓ d := by
  have f := o.full
  rw [← break_count,card_eq_zero] at f
  by_contra no
  exact notMem_empty d (f ▸ mem_filter.mpr
    ⟨(spoke_mem C).mpr ⟨dx,(o.link.2.1 _).mpr h⟩,no⟩)

private lemma rotate {d : (C.tri ℓ).graph.Dart} (h : C.IsWhollyOriginalDart ℓ d) :
    C.IsWhollyOriginalDart ℓ (C.facePerm ℓ d) :=
  ⟨h.2.1,h.2.2,by rw [face_cube]; exact h.1⟩

private lemma dst (o : Opp P x ℓ K) {d : (C.tri ℓ).graph.Dart}
    (h : d.fst ∈ K) (dx : d.snd = x) : C.IsWhollyOriginalDart ℓ d := by
  have ha := (o.link.2.1 d.fst).mpr h
  let S := spokes C ℓ x
  have sub : S.image (C.tri ℓ).map.rot.symm ⊆ S := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨e,g⟩ := (spoke_mem C).mp hw
    exact (step C ℓ hw (o.src e ((o.link.2.1 _).mp g))).1
  have eq : S.image (C.tri ℓ).map.rot.symm = S :=
    eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (Equiv.injective _)])
  have hd : d.symm ∈ S := (spoke_mem C).mpr ⟨dx,ha⟩
  rw [← eq] at hd
  obtain ⟨w,hw,e⟩ := mem_image.mp hd
  have ew : C.facePerm ℓ d = w := ((Equiv.symm_apply_eq _).mp e).symm
  obtain ⟨f,g⟩ := (spoke_mem C).mp hw
  have good := o.src f ((o.link.2.1 _).mp g)
  rw [← ew] at good
  have := rotate (rotate good)
  rwa [face_cube] at this

private lemma internal (o : Opp P x ℓ K) {d : (C.tri ℓ).graph.Dart}
    (h : d.fst ∈ K) (k : d.snd ∈ K) :
    (C.facePerm ℓ d).snd = x ∨ (C.facePerm ℓ d.symm).snd = x := by
  have tri : (C.origLink ℓ x).Adj d.fst d.snd := by
    obtain ⟨a,b,ua,ub,ab⟩ := distinct_link_spokes o.full ((o.link.2.1 _).mpr h)
    have eq : K = {d.fst,a,b} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset h (insert_subset ((o.link.2.1 _).mp (link_edges C ℓ _ _ _ ua).1)
          (singleton_subset_iff.mpr ((o.link.2.1 _).mp (link_edges C ℓ _ _ _ ub).1)))
      · simp [o.link.1,ua.ne,ub.ne,ab]
    rw [eq] at k
    simp only [mem_insert,mem_singleton] at k
    exact ((k.resolve_left d.adj.ne').elim (fun e => e.symm ▸ ua) (fun e => e.symm ▸ ub))
  rcases tri.2 with ⟨t,tx,_,e,f⟩|⟨t,tx,_,e,f⟩
  · have g : C.facePerm ℓ t = d :=
      Dart.ext _ _ (Prod.ext ((face_src C ℓ t).trans e) ((face_src C ℓ _).symm.trans f))
    exact .inl (by rw [←g,face_end,tx])
  · have g : C.facePerm ℓ t = d.symm :=
      Dart.ext _ _ (Prod.ext ((face_src C ℓ t).trans e) ((face_src C ℓ _).symm.trans f))
    exact .inr (by rw [←g,face_end,tx])

private lemma no_internal (o : Opp P x ℓ K) {d : (C.tri ℓ).graph.Dart}
    (h : d.fst ∈ K) (k : d.snd ∈ K) : (C.facePerm ℓ d).snd ∉ K := by
  intro t
  let φ := C.facePerm ℓ
  have nx : x ∉ K := fun hx => ((o.link.2.1 _).mpr hx).ne rfl
  have dist : d.fst ≠ (φ d).snd := by
    have e := (C.facePerm ℓ (C.facePerm ℓ d)).adj.ne'
    rw [face_end,face_src] at e
    exact e
  have dist' : d.snd ≠ (φ d).snd := by
    have e := (C.facePerm ℓ d).adj.ne
    rw [face_src] at e
    exact e
  have eq : K = {d.fst,d.snd,(φ d).snd} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset h (insert_subset k (singleton_subset_iff.mpr t)))
      (by simp [o.link.1,d.adj.ne,dist,dist'])
  have sides (a : (C.tri ℓ).graph.Dart) (ha : a.fst ∈ K) (ka : a.snd ∈ K) :
      (φ a).snd ∈ K ∨ (φ a.symm).snd ∈ K := by
    have e (b : (C.tri ℓ).graph.Dart)
        (hb : b = d ∨ b = φ d ∨ b = φ (φ d)) : (φ b).snd ∈ K := by
      rcases hb with rfl|rfl|rfl
      · exact t
      · rw [show (φ (φ d)).snd = d.fst from face_end C ℓ d]
        exact h
      · rw [show φ (φ (φ d)) = d from face_cube C ℓ d]
        exact k
    rw [eq] at ha ka
    simp only [mem_insert,mem_singleton] at ha ka
    have src (b : (C.tri ℓ).graph.Dart) : (φ b).fst = b.snd := face_src C ℓ b
    have fin : (φ (φ d)).snd = d.fst := face_end C ℓ d
    rcases ha with ha|ha|ha <;> rcases ka with ka|ka|ka
    · exact (a.adj.ne (ha.trans ka.symm)).elim
    · exact .inl (e a (.inl (Dart.ext _ _ (Prod.ext ha ka))))
    · exact .inr (e a.symm (.inr (.inr (Dart.ext _ _
        (Prod.ext (ka.trans (src _).symm) (ha.trans fin.symm)))) ))
    · exact .inr (e a.symm (.inl (Dart.ext _ _ (Prod.ext ka ha))))
    · exact (a.adj.ne (ha.trans ka.symm)).elim
    · exact .inl (e a (.inr (.inl (Dart.ext _ _ (Prod.ext (ha.trans (src _).symm) ka)))))
    · exact .inl (e a (.inr (.inr (Dart.ext _ _
        (Prod.ext (ha.trans (src _).symm) (ka.trans fin.symm)))) ))
    · exact .inr (e a.symm (.inr (.inl (Dart.ext _ _
        (Prod.ext (ka.trans (src _).symm) ha)))))
    · exact (a.adj.ne (ha.trans ka.symm)).elim
  let W := insert x K
  have close (a : (C.tri ℓ).graph.Dart) (ha : a.fst ∈ W) (ka : a.snd ∈ W) :
      (C.facePerm ℓ a).snd ∈ W := by
    rcases mem_insert.mp ha with ha|ha <;> rcases mem_insert.mp ka with ka|ka
    · exact (a.adj.ne (ha.trans ka.symm)).elim
    · exact mem_insert_of_mem ((o.link.2.1 _).mp (by
        have hh := (o.src ha ka).2.2
        rw [face_src,face_end,ha] at hh
        exact hh.symm))
    · exact mem_insert_of_mem ((o.link.2.1 _).mp (by
        have hh := (o.dst ha ka).2.1
        rw [face_src,ka] at hh
        exact hh))
    rcases o.internal ha ka with e|e
    · exact mem_insert.mpr (.inl e)
    have z := sides a ha ka
    exact mem_insert_of_mem (z.resolve_right (fun g => nx (e ▸ g)))
  have step (u v : M.Vert) (hu : u ∈ W) (uv : (C.tri ℓ).graph.Adj u v) : v ∈ W := by
    obtain ⟨a,au,av⟩ : ∃ a : (C.tri ℓ).graph.Dart, a.fst = u ∧ a.snd ∈ W := by
      rcases mem_insert.mp hu with rfl|h'
      · exact ⟨⟨(u,d.fst),C.layer_le_tri ℓ ((o.link.2.1 _).mpr h)⟩,rfl,mem_insert_of_mem h⟩
      · exact ⟨⟨(u,x),C.layer_le_tri ℓ ((o.link.2.1 _).mpr h').symm⟩,rfl,mem_insert_self _ _⟩
    let b : (C.tri ℓ).graph.Dart := ⟨(u,v),uv⟩
    obtain ⟨n,hn⟩ := ((C.tri ℓ).map.rot_single_cycle a b au).exists_nat_pow_eq
    have orbit (k : ℕ) : (((C.tri ℓ).map.rot ^ k) a).fst = u ∧
        (((C.tri ℓ).map.rot ^ k) a).snd ∈ W := by
      induction k with
      | zero => exact ⟨au,av⟩
      | succ k ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        refine ⟨((C.tri ℓ).map.rot_fst _).trans ih.1,?_⟩
        exact close (((C.tri ℓ).map.rot ^ k) a).symm ih.2 (show (((C.tri ℓ).map.rot ^ k) a).fst ∈ W by rw [ih.1]; exact hu)
    have h := (orbit n).2
    rw [hn] at h
    exact h
  have walk {u v} (p : (C.tri ℓ).graph.Walk u v) (hu : u ∈ W) : v ∈ W := by
    induction p with
    | nil => exact hu
    | cons e _ ih => exact ih (step _ _ hu e)
  have all : univ ⊆ W := by
    intro v _
    obtain ⟨p⟩ := (C.tri ℓ).connected.preconnected x v
    exact walk p (mem_insert_self _ _)
  have bound := card_le_card all
  rw [card_univ,Fintype.card_coe,show W.card = 4 by rw [card_insert_of_notMem nx,o.link.1]] at bound
  have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
  omega

private lemma gap (o : Opp P x ℓ K) (d : (C.tri ℓ).graph.Dart)
    (hd : d.fst ∈ K) (n : ¬ (C.layerGraph ℓ).Adj d.fst d.snd)
    (p : (C.facePerm ℓ d).snd ∈ K ∨ (C.facePerm ℓ d.symm).snd ∈ K) :
    d.fst ∈ C.oppositeDoubles ℓ (G C P ℓ) := by
  have partner (i) (hi : i ∈ K) : M.IsDoubleVert i ∧
      (M.IsUnitVert d.snd → ¬ (C.layerGraph ℓ).Adj d.snd i) := by
    refine ⟨(o.link.2.2.1 i hi).1,?_⟩
    intro hu adj
    have eq := (o.priv i hi _ hu).mp (layer_le C ℓ adj).symm
    apply n
    rw [eq]
    exact ((o.link.2.1 _).mpr hd).symm
  have eq (i) (adj : (C.layerGraph ℓ).Adj d.fst i) (hu : M.IsUnitVert i) : i = x :=
    (o.priv _ hd _ hu).mp (layer_le C ℓ adj)
  refine C.gap_mem ℓ (G C P ℓ) d ?_
  refine ⟨n,(o.link.2.2.1 _ hd).1,?_,?_,?_,p.imp (partner _) (partner _)⟩
  · intro g hg e
    obtain ⟨_,u,ht,pu⟩ := mem_filter.mp hg
    have ux := single_owner (mem_filter.mpr ⟨mem_univ _,o.xunit⟩) (o.priv _ hd)
      (e ▸ pu : M.IsPrivateTo d.fst u)
    exact o.deferred (ux.symm ▸ ht)
  · intro a hu
    have hx := eq _ a hu
    have good := o.src ((face_src C ℓ _).trans hx : (C.facePerm ℓ (C.facePerm ℓ d)).fst = x)
      ((face_end C ℓ d).symm ▸ hd)
    have t := good.2.1
    rw [face_cube] at t
    exact n t
  · intro a hu
    have hx := eq _ a hu
    have good := o.dst (d := C.facePerm ℓ d.symm)
      (by rw [face_src]; exact hd) hx
    have t := good.2.2
    rw [face_cube] at t
    exact n t.symm

private lemma outside (o : Opp P x ℓ K) (a) (ha : a ∈ K) :
    (∃ d ∈ K, d ∈ C.oppositeDoubles ℓ (G C P ℓ)) ∨
    ∃ b ∈ K, a ≠ b ∧ ∃ v ∉ K, v ≠ x ∧ M.Y.Adj a v ∧ M.Y.Adj b v := by
  let d : (C.tri ℓ).graph.Dart := ⟨(x,a),C.layer_le_tri ℓ ((o.link.2.1 _).mpr ha)⟩
  let f := C.facePerm ℓ
  let e := (f d).symm
  have good := o.src (d := d) rfl ha
  have he : e.snd = a := face_src C ℓ d
  have ek : e.fst ∈ K := by
    have h := good.2.2
    rw [face_src,face_end] at h
    exact (o.link.2.1 _).mp h.symm
  let v := (f e).snd
  have nv : v ∉ K := o.no_internal ek (he.symm ▸ ha)
  have vx : v ≠ x := by
    have hn := TriangleSides.neOpp C ℓ e
    have eq : e.symm = f d := Dart.symm_symm _
    rw [eq] at hn
    exact hn ∘ (fun h => h.trans (face_end C ℓ d).symm)
  have av : (f e).fst = a := (face_src C ℓ e).trans he
  have bv : (f (f e)).fst = v := face_src C ℓ _
  have ve : (f (f e)).snd = e.fst := face_end C ℓ e
  by_cases p : (C.layerGraph ℓ).Adj a v
  · by_cases q : (C.layerGraph ℓ).Adj e.fst v
    · exact .inr ⟨e.fst,ek,he.symm.trans_ne e.adj.ne',v,nv,vx,layer_le C ℓ p,layer_le C ℓ q⟩
    let g := (f (f e)).symm
    have hg : g.fst = e.fst := ve
    have gg : g.snd = v := bv
    have ge : f g.symm = e := by
      unfold g
      rw [Dart.symm_symm]
      exact face_cube C ℓ e
    exact .inl ⟨g.fst,hg.symm ▸ ek,o.gap g (hg.symm ▸ ek)
      (by rw [hg,gg]; exact q) (.inr (by change (f g.symm).snd ∈ K;rw [ge,he];exact ha))⟩
  exact .inl ⟨(f e).fst,av.symm ▸ ha,o.gap (f e) (av.symm ▸ ha)
    (by rw [av]; exact p) (.inl (ve.symm ▸ ek))⟩

private lemma touch (o : Opp P x ℓ K)
    (hd : ∀ z ∈ M.centers.filter (M.Y.Adj x), C.spokeOrigFaces x z = 2 →
      M.IsLowCenter z → M.IsIsolatedUnit x → M.unitDeg z ≤ 3)
    (z : M.Vert) (hz : z ∈ M.centers) :
    (if M.Y.Adj x z then baseRate P z x else 0) +
      ((K.filter (M.Y.Adj z)).card : ℚ) / 16 ≤ price P z x ∨ 1 ≤ price P z x := by
  by_cases xz : M.Y.Adj x z
  · rw [ite_eq_left xz]
    by_cases t : (K.filter (M.Y.Adj z)).Nonempty
    · obtain ⟨a,ha⟩ := t
      obtain ⟨ka,za⟩ := mem_filter.mp ha
      have cz : 3 ≤ M.demand z := (mem_filter.mp hz).2
      have nz : z ∉ K := fun h => by have : M.demand z = 2 := (o.link.2.2.1 z h).1; omega
      by_cases high : 4 ≤ M.demand z
      · right
        obtain ⟨all,_⟩ := double_triangle_spokes_exclusive_le_four M x z o.xunit cz xz K
          o.link.1 (fun w hw => ⟨(o.link.2.2.1 w hw).1,layer_le C ℓ ((o.link.2.1 w).mpr hw)⟩)
          o.link.2.2.2 ⟨a,ka,za⟩
        have halves := whole_halves C o.xunit xz K (fun w hw =>
          ⟨(o.link.2.2.1 w hw).1,all _ hw,.inl (o.priv _ hw)⟩)
        rw [o.link.1] at halves
        have v : (8:ℚ) ≤ centerHalves C z x := by exact_mod_cast halves
        unfold price fourPrice
        rw [ite_eq_left high]
        split_ifs <;> linarith only [v]
      left
      have sub : K.filter (M.Y.Adj z) ⊆ (lists P).singles z x := by
        simp only [lists,o.deferred,↓reduceIte]
        intro w hw
        obtain ⟨hw,zw⟩ := mem_filter.mp hw
        refine mem_filter.mpr ⟨mem_claims.mpr
          ⟨zw,(o.link.2.2.1 w hw).1,.inl (o.priv _ hw)⟩,.inr (.inr ⟨?_,?_⟩)⟩
        · intro f
          obtain ⟨j,hj⟩ := (flank_mem C x z w).mp f
          have jw := (link_edges C j _ _ _ hj).1
          have lw := (o.link.2.1 w).mpr hw
          have eq : j = ℓ := by
            have h := SimpleGraph.disjoint_left.mp C.layers_disjoint x w
            fin_cases j <;> fin_cases ℓ <;> first | rfl | exact (h jw lw).elim | exact (h lw jw).elim
          subst j
          exact nz ((o.link.2.1 _).mp (link_edges C ℓ _ _ _ hj.symm).1)
        · rintro ⟨h,_,_,_,r|r⟩
          · have := r.1
            omega
          have hl := hd z (mem_filter.mpr ⟨hz,xz⟩) r.2.2.2.1
            (show M.demand z = 3 by omega) r.2.1
          omega
      rw [baseRate,price,ite_eq_right high,ite_eq_right high]
      exact add_le_add le_rfl (le_trans (by gcongr) (list_min _ _ _))
    · rw [not_nonempty_iff_eq_empty.mp t,card_empty,Nat.cast_zero,zero_div,add_zero]
      exact .inl (base_le _ _ _)
  rw [ite_eq_right xz,zero_add]
  exact .inl (price_exterior P x o.deferred z xz _ (fun w hw =>
    ⟨(o.link.2.2.1 _ (mem_filter.mp hw).1).1,o.priv _ (mem_filter.mp hw).1,
      (mem_filter.mp hw).2.symm⟩))

end Opp

private noncomputable def total (W : Witnesses P)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ) (x : M.Vert) : ℚ :=
  (∑ z ∈ M.centers, price P z x) + ∑ ℓ, ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x

private lemma credit_nonneg (W : Witnesses P) (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (x : M.Vert) (ℓ : Fin 2) :
    0 ≤ ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x := by
  unfold ownerCredit
  dsimp only
  split <;> positivity

private lemma price_le (W : Witnesses P) (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (x : M.Vert) : (∑ z ∈ M.centers, price P z x) ≤ total W sys x :=
  le_add_of_nonneg_right (sum_nonneg (fun ℓ _ => credit_nonneg W sys x ℓ))

private lemma Opp.cover (o : Opp P x ℓ K) (W : Witnesses P)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (hd : ∀ ℓ, (sys ℓ).dDoubles = C.oppositeDoubles ℓ (G C P ℓ))
    (basic : 5/6 ≤ ∑ w ∈ M.centers.filter (M.Y.Adj x), baseRate P w x)
    (light : ∀ z ∈ M.centers.filter (M.Y.Adj x), C.spokeOrigFaces x z = 2 →
      M.IsLowCenter z → M.IsIsolatedUnit x → M.unitDeg z ≤ 3)
    (off : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ v ∉ K, v ≠ x →
      M.Y.Adj a v → M.Y.Adj b v → ∃ u, M.IsCenterVert u ∧ M.Y.Adj a u) :
    1 ≤ total W sys x := by
  classical
  by_contra! h
  have hp := (price_le W sys x).trans_lt h
  have clear : ¬ ∃ d ∈ K, d ∈ C.oppositeDoubles ℓ (G C P ℓ) := by
    rintro ⟨d,hd',k⟩
    have h0 : (1/3:ℚ) ≤ ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x := by
      have n : 1 ≤ ((sys ℓ).dDoubles.filter (fun w => M.IsPrivateTo w x)).card := by
        rw [hd]
        exact card_pos.mpr ⟨d,mem_filter.mpr ⟨k,o.priv d hd'⟩⟩
      have t : (1:ℚ)/3 ≤
          (((sys ℓ).dDoubles.filter (fun w => M.IsPrivateTo w x)).card : ℚ) / 3 :=
        div_le_div_of_nonneg_right (by exact_mod_cast n) (by norm_num)
      unfold ownerCredit
      dsimp only [seed]
      refine le_add_of_nonneg_of_le ?_ t
      split <;> positivity
    have one := h0.trans (single_le_sum (s := univ) (fun i _ => credit_nonneg W sys x i)
      (mem_univ ℓ))
    have base := basic.trans ((sum_le_sum (fun z _ => base_le P z x)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => price_nonneg P _ _)))
    unfold total at h
    linarith only [one,base,h]
  have each (a) (ha : a ∈ K) : 1 ≤ (M.centers.filter (M.Y.Adj a)).card := by
    obtain ⟨b,hb,ab,v,hv,vx,av,bv⟩ := (o.outside a ha).resolve_left clear
    obtain ⟨u,cv,au⟩ := off a ha b hb ab v hv vx av bv
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cv⟩,au⟩⟩
  have num : 3 ≤ ∑ z ∈ M.centers, (K.filter (M.Y.Adj z)).card := by
    have k := sum_le_sum each
    rw [sum_const,smul_eq_mul,o.link.1,mul_one] at k
    simp only [card_filter] at k ⊢
    rw [sum_comm]
    refine k.trans_eq ?_
    exact sum_congr rfl (fun a _ => sum_congr rfl (fun z _ => by rw [adj_comm]))
  have bound := sum_le_sum (s := M.centers) (fun z hz =>
    (o.touch light z hz).resolve_right (fun high =>
      (not_le.mpr hp) (high.trans (single_le_sum (f := fun t => price P t x)
        (fun _ _ => price_nonneg P _ _) hz))))
  rw [sum_add_distrib,← sum_filter] at bound
  simp only [div_eq_mul_inv,← sum_mul] at bound
  have k := Nat.cast_le (α := ℚ) |>.mpr num
  push_cast at k
  linarith only [k,bound,basic,hp]

private lemma many_units (C : TwoLayerCompletion M)
    (ht : (M.centers.filter (M.Y.Adj x)).card = 3) : 4 ≤ M.units.card := by
  have b : (M.centers.card : ℤ) ≤ C.centerBudget := by
    simpa [TwoLayerCompletion.centerBudget] using sum_le_sum (s := M.centers) (f := fun _ => (1 : ℤ))
      (g := fun z => M.demand z - 2) (fun z hz => by
        have : 3 ≤ M.demand z := (mem_filter.mp hz).2
        omega)
  have := ((unit_deficit_identity M).2 C).1
  have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1
  have := card_filter_le M.centers (M.Y.Adj x)
  omega

private lemma Marked.off {d r t : M.Vert} (h : Marked C x ℓ K d r t)
    (hi : M.IsIsolatedUnit x) (ht : (M.centers.filter (M.Y.Adj x)).card = 3)
    (a) (ha : a ∈ K) (b) (hb : b ∈ K) (ab : a ≠ b) (v) (hv : v ∉ K) (vx : v ≠ x)
    (av : M.Y.Adj a v) (bv : M.Y.Adj b v) : ∃ u, M.IsCenterVert u ∧ M.Y.Adj a u := by
  classical
  by_cases cv : M.IsCenterVert v
  · exact ⟨v,cv,av⟩
  have dv : M.IsDoubleVert v := by
    have nv : M.demand v ≠ 1 := fun e => vx ((h.priv a ha v e).mp av)
    have pv := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).1
    unfold LoadedMinFailure.IsCenterVert at cv
    unfold LoadedMinFailure.IsDoubleVert
    omega
  have sub (w) (hw : w ∈ K) : DX M x w :=
    ⟨(h.link.2.2.1 w hw).1,layer_le C ℓ ((h.link.2.1 w).mpr hw)⟩
  have det := no_touch hi.1 h.link.1 sub h.link.2.2.2 ⟨h.double,h.xd⟩ h.outside
  have notx : ¬ M.Y.Adj x v := fun e =>
    no_touch hi.1 h.link.1 sub h.link.2.2.2 ⟨dv,e⟩ hv _ ha av.symm
  obtain ⟨_,R,hH,_,mem,q,_⟩ := unit_double_two_mark_deletion M x d r t hi.1 h.double h.xd
    h.diff h.miss h.xr h.xt h.dr h.dt
  have size : 9 ≤ R.fVerts.card := by
    have gd := hi.1
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at gd
    have dis : Disjoint M.units (univ.filter (M.Y.Adj x)) :=
      Finset.disjoint_left.mpr fun i p q => hi.2 i (mem_filter.mp p).2 (mem_filter.mp q).2
    have n := card_le_univ (M.units ∪ univ.filter (M.Y.Adj x))
    rw [card_union_of_disjoint dis,degAll,Fintype.card_coe] at n
    have := many_units C ht
    have := h.zero
    exact four_size R mem (by omega)
  have dem := mark_demand R h.xd h.xr h.xt h.dr h.dt h.diff mem q
  have survives (w) (hw : w ∈ K) : w ∈ R.fVerts :=
    (mem w).mpr ⟨(sub w hw).2.ne',fun e => h.outside (e ▸ hw),
      fun e => det _ hw (e.symm ▸ h.dr),fun e => det _ hw (e.symm ▸ h.dt)⟩
  have unit (i : R.FVert) (hw : i.val ∈ K) : R.IsCUnit i := by
    simp [ProperChargedRestriction.IsCUnit,dem,det _ hw,(sub _ hw).2,
      show M.demand i.val = 2 from (sub _ hw).1]
  obtain ⟨c,hc,ca,cb⟩ : ∃ c ∈ K, c ≠ a ∧ c ≠ b := by
    have n := card_le_two (a := a) (b := b)
    by_contra! ne
    have sub : K ⊆ ({a,b} : Finset M.Vert) := by
      intro w hw
      exact mem_insert.mpr (or_iff_not_imp_left.mpr (fun k => mem_singleton.mpr (ne w hw k)))
    have := card_le_card sub
    have := h.link.1
    omega
  let A : R.FVert := ⟨a,survives a ha⟩
  let B : R.FVert := ⟨b,survives b hb⟩
  let E : R.FVert := ⟨c,survives c hc⟩
  have f : R.F.Adj A B := h.link.2.2.2 ha hb ab
  rcases (unrestricted_claw_and_triangle_dichotomy M R).2 (by omega) size
      A B E (unit A ha) (unit B hb) (unit E hc) f
      (h.link.2.2.2 hb hc cb.symm) (h.link.2.2.2 ha hc ca.symm) with
    ⟨_,_,_,k⟩|⟨_,L,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,_,_,p,_⟩
  · let U : R.FVert := ⟨v,(mem v).mpr ⟨vx,fun e => notx (e.symm ▸ h.xd),
      fun e => notx (e.symm ▸ h.xr),fun e => notx (e.symm ▸ h.xt)⟩⟩
    have n (i : R.FVert) (hi : i.val ∈ K) : U ≠ i :=
      fun e => hv ((show v = i.val from congrArg Subtype.val e).symm ▸ hi)
    have cnt := k U (by simp [n A ha,n B hb,n E hc])
    have l : 2 ≤ (({A,B,E} : Finset R.FVert).filter (R.F.Adj U)).card :=
      one_lt_card.mpr ⟨A,mem_filter.mpr ⟨by simp,av.symm⟩,B,mem_filter.mpr ⟨by simp,bv.symm⟩,f.ne⟩
    have c := dem U
    simp only [U,notx,show M.demand v = 2 from dv,↓reduceIte] at c
    change R.cDemand U = _ at c
    split_ifs at c <;> omega
  · obtain ⟨u,hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) p)
    obtain ⟨hu,du⟩ := mem_filter.mp hu
    refine ⟨u.val,?_,(l u hu).2⟩
    unfold LoadedMinFailure.IsCenterVert
    rw [dem] at du
    split_ifs at du <;> omega

theorem open_isolated (W : Witnesses P) (hx : C.IsOpenUnit x) (hj : x ∉ C.setJ)
    (ht : (M.centers.filter (M.Y.Adj x)).card = 3)
    (hc : 2 ≤ crowdedCount M x + 2 * M.unitDeg x)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (hd : ∀ ℓ, (sys ℓ).dDoubles = C.oppositeDoubles ℓ (G C P ℓ))
    (hi : M.IsIsolatedUnit x) :
    1 ≤ (∑ z ∈ M.centers, price P z x) +
      ∑ ℓ, ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x := by
  by_cases g : M.load x = 0
  · by_contra! p
    have h0 : M.unitDeg x = 0 := by
      refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
      intro w hw
      obtain ⟨hw,hu⟩ := mem_inter.mp hw
      exact hi.2 _ (mem_filter.mp hu).2 ((mem_neighborFinset _ _ _).mp hw)
    have s : Short P x := ⟨W,hi,ht,hx,by omega,(price_le W sys x).trans_lt p⟩
    obtain ⟨ℓ,K,d,r,t,h,basic⟩ := s.marked g hj
    have o : Opp P x ℓ K := ⟨hi.1,h.full,h.link,h.priv,s.free.2⟩
    exact (not_le.mpr p) (o.cover W sys hd basic
      (fun z hz j l _ => h.light z hz j l) (h.off hi ht))
  · exact (isolated_loaded W hx hj ht hc hi (Nat.pos_of_ne_zero g)).trans (price_le W sys x)

section Mated
open EarthMoon.Owners

variable {y w : M.Vert}

private structure Mate (P : PreliminaryClassification C) (x y : M.Vert) : Prop where
  op : C.IsOpenUnit x
  hy : M.IsUnitVert y
  xy : M.Y.Adj x y
  three : (M.centers.filter (M.Y.Adj x)).card = 3
  np : x ∉ P.fourPathOwners
  nt : x ∉ P.identTriOwners
  short : (∑ z ∈ M.centers, price P z x) < 1

private noncomputable abbrev U (M : LoadedMinFailure D) (x : M.Vert) :=
  M.doubles.filter (M.Y.Adj x)

private noncomputable abbrev N (M : LoadedMinFailure D) (x : M.Vert) :=
  M.centers.filter (M.Y.Adj x)

private lemma memU : w ∈ U M x ↔ DX M x w := by
  simp [U,LoadedMinFailure.doubles,DX]

private lemma Mate.hm (s : Mate P x y) : M.IsMatedUnit x := ⟨s.op.1,y,s.hy,s.xy⟩

private lemma Mate.size (s : Mate P x y) : 13 ≤ M.verts.card := by
  have dis : Disjoint (outside M x) M.units := disjoint_left.mpr fun _ h k =>
    (out.mp h).2 (mem_filter.mp k).2
  have le := card_le_univ (outside M x ∪ M.units)
  rw [card_union_of_disjoint dis, Fintype.card_coe] at le
  have := mateSize s.hm
  have := many_units C s.three
  omega

private lemma Mate.yn (s : Mate P x y) : y ∉ U M x :=
  fun h => nonunit (memU.mp h).1 s.hy

private lemma Mate.part (s : Mate P x y) :
    univ.filter (M.Y.Adj x) = N M x ∪ insert y (U M x) ∧
    Disjoint (N M x) (insert y (U M x)) := by
  constructor
  · ext v
    simp only [mem_filter,mem_univ,true_and,mem_union,mem_insert]
    constructor
    · intro xv
      by_cases u : M.IsUnitVert v
      · exact .inr (.inl (unitUnique s.op.1 u s.hy xv s.xy))
      have := ((bounds M).2.2 v).1
      simp only [LoadedMinFailure.centers,LoadedMinFailure.doubles,LoadedMinFailure.IsCenterVert,
        LoadedMinFailure.IsDoubleVert,mem_filter,mem_univ,true_and,xv,and_true]
      unfold LoadedMinFailure.IsUnitVert at u
      omega
    · rintro (h|rfl|h)
      · exact h.2
      · exact s.xy
      · exact h.2
  · refine disjoint_left.mpr fun v h k => ?_
    have hv := Near.demand (x := x) (z := v) h
    rcases mem_insert.mp k with rfl|k
    · have : M.demand v = 1 := s.hy
      omega
    · have : M.demand v = 2 := (memU.mp k).1
      omega

private lemma Mate.count (s : Mate P x y) : (U M x).card + M.load x = 7 ∧ 6 ≤ (U M x).card := by
  have h := congrArg Finset.card s.part.1
  rw [degAll,card_union_of_disjoint s.part.2,card_insert_of_notMem s.yn,s.three] at h
  have hp := ((unit_edge_loads_le_one M).1 x y s.op.1 s.hy s.xy).1
  have hx := s.op.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
  omega

private lemma Mate.cap (s : Mate P x y) :
    (∑ z ∈ N M x, C.spokeOrigFaces x z) ≤ 5 := by
  by_contra! e
  have k := sum_le_sum (s := N M x)
    (fun z hz => price_direct P x s.op.1 s.np s.nt z (mem_filter.mp hz).2)
  have n := k.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => price_nonneg P _ _))
  simp only [div_eq_mul_inv,←sum_mul] at n
  have l : (6:ℚ) ≤ ∑ z ∈ N M x, (C.spokeOrigFaces x z : ℚ) := by
    exact_mod_cast (show 6 ≤ ∑ z ∈ N M x, C.spokeOrigFaces x z from e)
  linarith only [n,s.short,l]

private lemma flank_comm (C : TwoLayerCompletion M) (x a b : M.Vert) :
    a ∈ flanks C x b ↔ b ∈ flanks C x a := by
  simp only [flank_mem]
  exact exists_congr fun _ => adj_comm ..

private lemma flank_edge (h : a ∈ flanks C x b) :
    M.Y.Adj x a ∧ M.Y.Adj b a := by
  obtain ⟨ℓ,g⟩ := (flank_mem ..).mp h
  obtain ⟨xa,ba⟩ := link_edges C ℓ _ _ _ g
  exact ⟨layer_le C ℓ xa,ba⟩

private lemma Mate.no_y (s : Mate P x y) {t} (mt : t ∈ insert y (U M x)) :
    y ∉ flanks C x t := by
  intro h
  have e := (flank_edge h).2
  rcases mem_insert.mp mt with rfl|mt
  · exact e.ne rfl
  have dt := memU.mp mt
  exact ((short_clique_boundary M).2 x y s.op.1 s.hy s.xy).1 _ dt.1 ⟨dt.2,e.symm⟩


private noncomputable abbrev doublesAt (C : TwoLayerCompletion M) (x w : M.Vert) :=
  (flanks C x w ∩ U M x).card

private lemma Mate.angular (s : Mate P x y) :
    2 * ((U M x).card + 3) ≤ 2 * (∑ z ∈ N M x, C.spokeOrigFaces x z) +
      ∑ w ∈ U M x, doublesAt C x w := by
  let L := insert y (U M x)
  let A := univ.filter (M.Y.Adj x)
  have lk (t) : flanks C x t ⊆ A :=
    fun w h => mem_filter.mpr ⟨mem_univ _,(flank_edge h).1⟩
  have sumA : 2 * A.card ≤ (∑ w ∈ A, C.spokeOrigFaces x w) + 2 := by
    have h := layer_face_count C x 0 A
    have k := layer_face_count C x 1 A
    have sub : A ⊆ A.filter ((C.layerGraph 0).Adj x) ∪ A.filter ((C.layerGraph 1).Adj x) := by
      intro z hz
      have he : M.Y.Adj x z := (mem_filter.mp hz).2
      rw [← C.layers_sup,sup_adj] at he
      simpa only [mem_union,mem_filter,hz,true_and] using he
    have hn := (card_le_card sub).trans (card_union_le _ _)
    have hf := s.op.2.1
    simp only [TwoLayerCompletion.spokeOrigFaces, Fin.sum_univ_two, sum_add_distrib,
      TwoLayerCompletion.f] at hf ⊢
    omega
  have each (w) (hw : w ∈ L) :
      C.spokeOrigFaces x w = ((N M x).filter fun z => w ∈ flanks C x z).card +
      doublesAt C x w := by
    have a : (N M x).filter (fun z => w ∈ flanks C x z) = flanks C x w ∩ N M x := by
      ext v
      simp only [mem_filter,mem_inter,flank_comm C x w v,and_comm]
    have b : flanks C x w ∩ U M x = flanks C x w ∩ L := by
      ext v
      simp only [mem_inter,L,mem_insert]
      exact and_congr_right (fun g => (or_iff_right (fun (e : v = y) => s.no_y hw (e ▸ g))).symm)
    unfold doublesAt
    rw [←flank_card,a,b,←card_union_of_disjoint (Disjoint.mono inter_subset_right
      inter_subset_right s.part.2),←inter_union_distrib_left,←s.part.1,
      inter_eq_left.mpr (lk w)]
  have first : (∑ w ∈ L, ((N M x).filter fun z => w ∈ flanks C x z).card) ≤
      ∑ z ∈ N M x, C.spokeOrigFaces x z := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    rw [←card_filter,←flank_card]
    exact card_le_card fun w hw => (mem_filter.mp hw).2
  have d : doublesAt C x y = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro w hw
    obtain ⟨f,m⟩ := mem_inter.mp hw
    exact s.no_y (mem_insert_of_mem m) ((flank_comm ..).mp f)
  have sumL := sum_congr (s₁ := L) rfl each
  rw [sum_add_distrib,sum_insert (f := doublesAt C x) s.yn,d,zero_add] at sumL
  unfold A at sumA
  rw [s.part.1,card_union_of_disjoint s.part.2,sum_union s.part.2,card_insert_of_notMem s.yn] at sumA
  have g : (N M x).card = 3 := s.three
  unfold L at *
  rw [sumL] at sumA
  omega

private structure Triple (M : LoadedMinFailure D) (x : M.Vert) (K : Finset M.Vert) : Prop where
  k : K.card = 3
  sub : ∀ w ∈ K, DX M x w
  cl : M.Y.IsClique (K : Set M.Vert)

private lemma Mate.triple_at (s : Mate P x y) (hw : w ∈ U M x)
    (p : 1 < doublesAt C x w) : ∃ T, Triple M x T ∧ w ∈ T := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp p
  obtain ⟨fa,ka⟩ := mem_inter.mp ha
  obtain ⟨fb,kb⟩ := mem_inter.mp hb
  obtain ⟨xa,wa⟩ := flank_edge fa
  obtain ⟨xb,wb⟩ := flank_edge fb
  obtain ⟨dw,xw⟩ := memU.mp hw
  have adj := commonClique s.hm dw xw ⟨xa,wa⟩ ⟨xb,wb⟩ ab
  refine ⟨{w,a,b},⟨by simp [wa.ne,wb.ne,ab],?_,by simp [wa,wb,adj]⟩,by simp⟩
  intro u hu
  apply memU.mp
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl <;> assumption

private lemma Mate.triple (s : Mate P x y) : ∃ K, Triple M x K := by
  by_contra! e
  have b (w) (hw : w ∈ U M x) : doublesAt C x w ≤ 1 := by
    by_contra! g
    obtain ⟨T,h,_⟩ := s.triple_at hw g
    exact e T h
  have n := sum_le_sum b
  rw [sum_const,smul_eq_mul,mul_one] at n
  have := s.count.2
  have := s.cap
  have := s.angular
  omega


private lemma Mate.private_to (s : Mate P x y) (t : Triple M x K) (w) (hw : w ∈ K) :
    M.IsPrivateTo w x := by
  intro v hv
  refine ⟨fun h => ?_,fun e => e.symm ▸ (t.sub _ hw).2.symm⟩
  by_contra ne
  have g := (shared_double_triangle_isolated_units M x s.op.1 K t.k t.sub t.cl).2.2
  exact (g v hv ne ⟨w,hw,h.symm⟩).1.2 y s.hy s.xy

private lemma Mate.outsider (s : Mate P x y) (t : Triple M x K) :
    ∃ w, DX M x w ∧ w ∉ K := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (U M x \ K).card by
    have := le_card_sdiff K (U M x)
    have := s.count.2
    have := t.k
    omega)
  exact ⟨_,memU.mp (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩

private lemma Mate.positive (s : Mate P x y) (t : Triple M x K) :
    ∀ i ∈ K, 0 < M.load i := by
  intro i hi
  by_contra! e
  obtain ⟨w,dw,nw⟩ := s.outsider t
  obtain ⟨_,T,nT,sub,adj⟩ := unloaded s.op.1 s.hy s.xy t.k t.sub t.cl dw nw ⟨_,hi,by omega⟩
  have p := price_nine P x s.op.1 s.np s.nt s.three.ge K T t.k nT sub
    (fun w hw => ⟨(t.sub w hw).1,s.private_to t _ hw⟩) adj
  rw [s.op.2.1,Nat.cast_one] at p
  linarith only [s.short,p]

private lemma Mate.zero (s : Mate P x y) (t : Triple M x K)
    (dw : DX M x w) (nw : w ∉ K) : M.load w = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by rw [t.k];decide)
  exact (mark_bound s.op.1 s.hy s.xy s.size t.k t.sub t.cl (s.positive t) hi dw nw).2

private lemma Mate.seven (s : Mate P x y) (t : Triple M x K) : (U M x).card = 7 := by
  obtain ⟨w,dw,nw⟩ := s.outsider t
  have h := s.zero t dw nw
  have a := s.count.1
  have b := s.count.2
  by_contra e
  have := ((short_clique_boundary M).2 x y s.op.1 s.hy s.xy).2 (by omega) w
    (fun f => nonunit dw.1 (f ▸ s.hy)) dw.2
  omega

private lemma Mate.tight (s : Mate P x y) (t : Triple M x K) :
    (∑ z ∈ N M x, C.spokeOrigFaces x z) = 5 ∧
      ∀ w ∈ K, flanks C x w = K.erase w := by
  have sub (w) (hw : w ∈ K) : flanks C x w ∩ U M x ⊆ K.erase w := by
    intro u hu
    obtain ⟨g,m⟩ := mem_inter.mp hu
    have wu := (flank_edge g).2
    exact mem_erase.mpr ⟨wu.ne',by
      by_contra n
      exact no_touch s.op.1 t.k t.sub t.cl (memU.mp m) n _ hw wu.symm⟩
  let f (w) := 1 + if w ∈ K then (1 : ℕ) else 0
  have le (w) (hw : w ∈ U M x) : doublesAt C x w ≤ f w := by
    unfold f
    split
    · next k =>
      have h := card_le_card (sub w k)
      rw [card_erase_of_mem k,t.k] at h
      exact h
    · next n =>
      rw [add_zero]
      by_contra! e
      obtain ⟨T,h,m⟩ := s.triple_at hw e
      have := s.positive h w m
      have := s.zero t (memU.mp hw) n
      omega
  have ksub : K ⊆ U M x := fun w hw => memU.mpr (t.sub w hw)
  have sumF : ∑ w ∈ U M x, f w = 10 := by
    have h : (U M x).filter (· ∈ K) = K := by
      ext w
      exact mem_filter.trans (and_iff_right_of_imp fun h => ksub h)
    unfold f
    rw [sum_add_distrib,←sum_filter,h,sum_const,sum_const,s.seven t,t.k]
    decide
  have ag := s.angular
  have a := s.seven t
  have b := s.cap
  have d := sum_le_sum le
  refine ⟨by omega,?_⟩
  intro w hw
  have e := (sum_eq_sum_iff_of_le le).mp (show ∑ w ∈ U M x, doublesAt C x w =
    ∑ w ∈ U M x, f w by omega) w (ksub hw)
  rw [show f w = 2 by simp [f,hw]] at e
  have r : flanks C x w ∩ U M x = K.erase w :=
    eq_of_subset_of_card_le (sub w hw) (by rw [card_erase_of_mem hw,t.k]; exact e.ge)
  rw [←r]
  exact (eq_of_subset_of_card_le inter_subset_left
    (by rw [flank_card]; exact (spoke_bound C x w).trans e.ge)).symm


private lemma Mate.opposite (s : Mate P x y) (t : Triple M x K) : ∃ ℓ, Opp P x ℓ K := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by rw [t.k];decide)
  obtain ⟨ℓ,xa⟩ := TriangleSides.layer_of C (t.sub _ ha).2
  have unique {j : Fin 2} (g : (C.layerGraph j).Adj x a) : j = ℓ := by
    have n := SimpleGraph.disjoint_left.mp C.layers_disjoint x a
    fin_cases j <;> fin_cases ℓ <;> first | rfl | exact (n g xa).elim | exact (n xa g).elim
  obtain ⟨cnt,e⟩ := s.tight t
  have inLayer (w) (hw : w ∈ K) : (C.layerGraph ℓ).Adj x w := by
    by_cases eq : w = a
    · exact eq.symm ▸ xa
    have f : w ∈ flanks C x a := by rw [e a ha]; exact mem_erase.mpr ⟨eq,hw⟩
    obtain ⟨j,g⟩ := (flank_mem ..).mp f
    rw [unique (link_edges C j _ _ _ g.symm).1] at g
    exact (link_edges C ℓ _ _ _ g).1
  have either (w) : (C.layerGraph ℓ).Adj x w ↔ w ∈ K := by
    refine ⟨fun h => ?_,inLayer w⟩
    by_contra n
    have hf : C.fLayer ℓ x ≤ 1 := by
      have h := s.op.2.1
      unfold TwoLayerCompletion.f at h
      fin_cases ℓ <;> simp <;> omega
    obtain ⟨r,v,_,_,hr,hv,rv⟩ := cut C ℓ (· ∈ K) hf xa h ha n
    have iv : v ∈ flanks C x r := (flank_mem ..).mpr ⟨ℓ,rv⟩
    rw [e r hr] at iv
    exact hv (mem_erase.mp iv).2
  have full : C.fLayer ℓ x = 0 := by
    by_contra! n
    have each (z) (hz : z ∈ N M x) : 2 ≤ C.spokeOrigFaces x z := by
      have h := s.op.2.1
      unfold TwoLayerCompletion.f at h
      have nℓ : ¬ (C.layerGraph ℓ).Adj x z :=
        fun g => Near.ne (x := x) (z := z) hz (t.sub _ ((either _).mp g)).1 rfl
      have xz := (mem_filter.mp hz).2
      rw [← C.layers_sup,sup_adj] at xz
      fin_cases ℓ
      · change C.fLayer 0 x ≠ 0 at n
        exact (full_cycle (by omega) (xz.resolve_left nℓ)).trans (degree_layer C 1 x z)
      · change C.fLayer 1 x ≠ 0 at n
        exact (full_cycle (by omega) (xz.resolve_right nℓ)).trans (degree_layer C 0 x z)
    have k := sum_le_sum each
    rw [sum_const,smul_eq_mul,s.three,cnt] at k
    omega
  refine ⟨ℓ,s.op.1,full,⟨t.k,either,fun w hw => ⟨(t.sub _ hw).1,?_⟩,t.cl⟩,
    s.private_to t,s.nt⟩
  exact le_antisymm ((degree_layer C ℓ x w).trans (spoke_bound C x w))
    (full_cycle full (inLayer w hw))

private lemma Mate.exit (s : Mate P x y) (t : Triple M x K) :
    ∃ z ∈ N M x, ∃ u, DX M x u ∧ u ∉ K ∧ M.Y.Adj z u := by
  obtain ⟨ℓ,o⟩ := s.opposite t
  obtain ⟨w,dw,nw⟩ := s.outsider t
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (N M x).card by rw [s.three];decide)
  have other (v) (xv : M.Y.Adj x v) (nv : v ∉ K) : (C.layerGraph (1-ℓ)).Adj x v := by
    rw [←C.layers_sup,sup_adj] at xv
    have n := mt (o.link.2.1 v).mp nv
    fin_cases ℓ
    · exact xv.resolve_left n
    · exact xv.resolve_right n
  have xz := other z (mem_filter.mp hz).2
    (fun h => Near.ne (x := x) (z := z) hz (t.sub z h).1 rfl)
  have hf : C.fLayer (1-ℓ) x ≤ 1 := by
    have h := s.op.2.1
    unfold TwoLayerCompletion.f at h
    fin_cases ℓ <;> simp <;> omega
  obtain ⟨a,b,xa,xb,da,nb,ab⟩ := cut C (1-ℓ) M.IsDoubleVert hf (other w dw.2 nw) xz dw.1
    (fun d => Near.ne (x := x) (z := z) hz d rfl)
  have dx : DX M x a := ⟨da,layer_le C _ xa⟩
  have na : a ∉ K := by
    intro h
    have g := (o.link.2.1 a).mpr h
    have n := SimpleGraph.disjoint_left.mp C.layers_disjoint x a
    fin_cases ℓ
    · exact n g xa
    · exact n xa g
  refine ⟨b,?_,a,dx,na,(link_edges C _ _ _ _ ab).2.symm⟩
  have mb : b ∈ univ.filter (M.Y.Adj x) := mem_filter.mpr ⟨mem_univ _,layer_le C _ xb⟩
  rw [s.part.1] at mb
  rcases mem_union.mp mb with h|h
  · exact h
  rcases mem_insert.mp h with rfl|h
  · exact (s.no_y (mem_insert_of_mem (memU.mpr dx)) ((flank_mem ..).mpr ⟨_,ab⟩)).elim
  · exact (nb (memU.mp h).1).elim


private lemma Mate.few (s : Mate P x y) (t : Triple M x K)
    (R : ProperChargedRestriction M) (B : Finset R.FVert)
    (m : K ⊆ R.fVerts) (um : ∀ i : R.FVert, i ∈ B ↔ i.val ∈ K)
    (nx : x ∉ R.fVerts)
    (d : ∀ i : R.FVert, R.cDemand i = M.demand i.val - bit M.Y x i.val - bit M.Y y i.val) :
    Nat.card {w : R.FVert // w ∉ B ∧ R.IsCUnit w ∧ ∀ i ∈ B, R.F.Adj w i} ≤ 2 := by
  let W := {w : R.FVert // w ∉ B ∧ R.IsCUnit w ∧ ∀ i ∈ B, R.F.Adj w i}
  have common (w : W) : ∀ i ∈ K, M.Y.Adj w.val.val i :=
    fun i hi => w.property.2.2 ⟨i,m hi⟩ ((um _).mpr hi)
  obtain ⟨z,hz,u,du,nu,zu⟩ := s.exit t
  have cx (w : W) : w.val.val ∈ (N M x).erase z := by
    let v := w.val.val
    have nv : v ∉ K := fun h => w.property.1 ((um _).mpr h)
    have eq := (d _).symm.trans (show R.cDemand w.val = 1 from w.property.2.1)
    change M.demand v - bit M.Y x v - bit M.Y y v = 1 at eq
    unfold bit at eq
    have xv : M.Y.Adj x v := by
      by_contra e
      have le := common_double_clique_lt_demand_sum M x v
        (fun h => nx (h.symm ▸ show v ∈ R.fVerts from w.val.property)) e K
        (fun i hi => ⟨(t.sub i hi).1,(t.sub i hi).2,common w i hi⟩) t.cl
      rw [t.k, show M.demand x = 1 from s.op.1] at le
      simp only [e,↓reduceIte] at eq
      split at eq <;> omega
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by rw [t.k]; decide)
    have nd : M.demand v ≠ 2 := fun dv =>
      no_touch s.op.1 t.k t.sub t.cl ⟨dv,xv⟩ nv i hi (common w i hi)
    simp only [xv,↓reduceIte] at eq
    have yv : M.Y.Adj y v := by split at eq <;> first | assumption | omega
    rw [ite_eq_left yv] at eq
    have low : M.demand v = 3 := by omega
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,low.ge⟩,xv⟩⟩
    intro e
    change v = z at e
    subst z
    have di := t.sub i hi
    exact ((attached_leaf_zero_charge_and_low_common_pair M).2 x v u i s.op.1 low xv
      (nonunit du.1) (nonunit di.1) (fun g => nu (g.symm ▸ hi))
      (no_touch s.op.1 t.k t.sub t.cl du nu i hi) du.2 di.2 zu (common w i hi)).1
      y s.hy s.xy yv.symm
  let f (w : W) : ↥((N M x).erase z) := ⟨_,cx w⟩
  have h := Nat.card_le_card_of_injective f (fun i j e =>
    Subtype.ext (Subtype.ext (congrArg (fun a : ↥((N M x).erase z) => a.val) e)))
  rw [Nat.card_eq_fintype_card (α := ↥((N M x).erase z)),Fintype.card_coe,
    card_erase_of_mem hz,s.three] at h
  exact h

private lemma Mate.off (s : Mate P x y) (t : Triple M x K)
    (a) (ha : a ∈ K) (b) (hb : b ∈ K) (ab : a ≠ b) (v) (hv : v ∉ K) (vx : v ≠ x)
    (av : M.Y.Adj a v) (bv : M.Y.Adj b v) : ∃ u, M.IsCenterVert u ∧ M.Y.Adj a u := by
  by_cases cv : M.IsCenterVert v
  · exact ⟨v,cv,av⟩
  have dv : M.IsDoubleVert v := by
    have nv : M.demand v ≠ 1 := fun e => vx ((s.private_to t a ha v e).mp av)
    have pv := ((bounds M).2.2 v).1
    unfold LoadedMinFailure.IsCenterVert at cv
    unfold LoadedMinFailure.IsDoubleVert
    omega
  have notx : ¬ M.Y.Adj x v := fun e =>
    no_touch s.op.1 t.k t.sub t.cl ⟨dv,e⟩ hv _ ha av.symm
  obtain ⟨r,h₁,w,h₂,ne,miss⟩ : ∃ r ∈ U M x \ K, ∃ w ∈ U M x \ K, r ≠ w ∧ ¬ M.Y.Adj r w := by
    by_contra! e
    have h := unit_double_neighbors_clique_le_three M x s.op.1 (U M x \ K)
      (fun _ m => memU.mp (mem_sdiff.mp m).1) (fun i hi j hj => e i hi j hj)
    have := le_card_sdiff K (U M x)
    have := t.k
    have := s.seven t
    omega
  obtain ⟨dr,nr⟩ := (mem_sdiff.mp h₁).imp_left memU.mp
  obtain ⟨dw,nw⟩ := (mem_sdiff.mp h₂).imp_left memU.mp
  obtain ⟨R,_,_,hh,m,q,_⟩ := matched_unit_pair_path_endpoints_zero M x y r w s.op.1
    s.hy s.xy (nonunit dr.1) (nonunit dw.1) ne miss dr.2 dw.2
  have size := four_size R m s.size
  have mem : K ⊆ R.fVerts := by
    intro u h
    exact (m u).mpr ⟨(t.sub _ h).2.ne',fun e => nonunit (t.sub _ h).1 (e.symm ▸ s.hy),
      fun e => nr (e ▸ h),fun e => nw (e ▸ h)⟩
  obtain ⟨B,cu,cl,um⟩ := lift_triangle R t.k t.cl mem
  have d (i : R.FVert) := four_demand R s.xy ne dr.2 dw.2 (fun e => nonunit dr.1 (e ▸ s.hy))
    (fun e => nonunit dw.1 (e ▸ s.hy)) m i (q i)
  have u (w) (hw : w ∈ B) : R.IsCUnit w ∧ 1 ≤ R.charge w := by
    have h := (um w).mp hw
    obtain ⟨dw,xw⟩ := t.sub _ h
    have yw : ¬ M.Y.Adj y w.val := fun yw =>
      ((short_clique_boundary M).2 x y s.op.1 s.hy s.xy).1 _ dw ⟨xw,yw⟩
    constructor
    · unfold ProperChargedRestriction.IsCUnit
      rw [d]
      simp [bit,xw,yw,show M.demand w.val = 2 from dw]
    rw [q]
    have := s.positive t _ h
    omega
  have few := s.few t R B mem um (fun h => ((m x).mp h).1 rfl) d
  let V' : R.FVert := ⟨v,(m v).mpr ⟨vx,fun e => nonunit dv (e.symm ▸ s.hy),
    fun e => notx (e.symm ▸ dr.2),fun e => notx (e.symm ▸ dw.2)⟩⟩
  let A : R.FVert := ⟨a,mem ha⟩
  let E : R.FVert := ⟨b,mem hb⟩
  rcases TripleMarks.Floor.Triangle.residualContacts (R := R) (U := B) size hh cu u cl few
      (mt (um V').mp hv) with ⟨_,k⟩|lists
  · have gt : 2 ≤ (B.filter (R.F.Adj V')).card :=
      one_lt_card.mpr ⟨A,mem_filter.mpr ⟨(um A).mpr ha,av.symm⟩,
        E,mem_filter.mpr ⟨(um E).mpr hb,bv.symm⟩,fun e => ab (congrArg Subtype.val e)⟩
    rw [d] at k
    have eq : M.demand V'.val = 2 := dv
    unfold bit at k
    split_ifs at k <;> omega
  obtain ⟨L,T,_,_,inside,n,sub,_,big⟩ := lists A ((um A).mpr ha)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < T.card by rw [n];decide)
  have p := big j hj
  rw [d] at p
  refine ⟨j.val,?_,(inside j (sub hj)).2⟩
  unfold LoadedMinFailure.IsCenterVert
  unfold bit at p
  split_ifs at p <;> omega


theorem open_price (W : Witnesses P) (hx : C.IsOpenUnit x) (hj : x ∉ C.setJ)
    (ht : (M.centers.filter (M.Y.Adj x)).card = 3)
    (hc : 2 ≤ crowdedCount M x + 2 * M.unitDeg x)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (hd : ∀ ℓ, (sys ℓ).dDoubles = C.oppositeDoubles ℓ (G C P ℓ)) :
    1 ≤ (∑ z ∈ M.centers, price P z x) +
      ∑ ℓ, ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x := by
  by_cases hm : M.IsMatedUnit x
  · obtain ⟨y,hy,xy⟩ := hm.2
    by_contra! h
    have np : x ∉ P.fourPathOwners := by
      intro p
      have := (W.path _ p).2.1
      omega
    have nt : x ∉ P.identTriOwners := by
      intro p
      have := (W.tri _ p).2.1
      omega
    have s : Mate P x y := ⟨hx,hy,xy,ht,np,nt,(price_le W sys x).trans_lt h⟩
    obtain ⟨K,t⟩ := s.triple
    obtain ⟨ℓ,o⟩ := s.opposite t
    refine (not_le.mpr h) (o.cover W sys hd ?_ (fun _ _ _ _ hi => (hi.2 y hy xy).elim)
      (s.off t))
    have k := sum_le_sum (s := N M x)
      (fun z hz => direct_base P x hx.1 np nt z (mem_filter.mp hz).2)
    simp only [div_eq_mul_inv,←sum_mul] at k
    have l : (∑ z ∈ N M x, (C.spokeOrigFaces x z : ℚ)) = 5 := by
      exact_mod_cast (s.tight t).1
    exact le_trans (by rw [l,div_eq_mul_inv]) k
  · exact open_isolated W hx hj ht hc sys hd ⟨hx.1,fun y hy xy => hm ⟨hx.1,y,hy,xy⟩⟩

end Mated

/-- Across an edge of a private opposite triangle one finds either a
    funded gap or an outside vertex joined to both ends of the edge. -/
theorem opposite_edge (P : PreliminaryClassification C) (hx : C.IsClosedUnit x)
    (link : IsFullDoubleTriangleLink C x ℓ K) (priv : ∀ w ∈ K, M.IsPrivateTo w x)
    (nt : x ∉ P.identTriOwners)
    (ha : a ∈ K) (hb : b ∈ K) (ab : a ≠ b) :
    (∃ d ∈ K, d ∈ C.oppositeDoubles ℓ (G C P ℓ)) ∨
    ∃ v ∉ K, v ≠ x ∧ M.Y.Adj a v ∧ M.Y.Adj b v := by
  have hf : C.fLayer ℓ x = 0 := by
    have h := hx.2.1
    unfold TwoLayerCompletion.f at h
    fin_cases ℓ <;> simp <;> omega
  have o : Opp P x ℓ K := ⟨hx.1,hf,link,priv,nt⟩
  have aux (e : (C.tri ℓ).graph.Dart) (ek : e.fst ∈ K) (ea : e.snd ∈ K)
      (side : (C.facePerm ℓ e.symm).snd = x) :
      (∃ d ∈ K, d ∈ C.oppositeDoubles ℓ (G C P ℓ)) ∨
      ∃ v ∉ K, v ≠ x ∧ M.Y.Adj e.fst v ∧ M.Y.Adj e.snd v := by
    let f := C.facePerm ℓ
    let v := (f e).snd
    have nv : v ∉ K := o.no_internal ek ea
    have vx : v ≠ x := fun h => (TriangleSides.neOpp C ℓ e) (h.trans side.symm)
    have av : (f e).fst = e.snd := face_src C ℓ e
    have bv : (f (f e)).fst = v := face_src C ℓ _
    have ve : (f (f e)).snd = e.fst := face_end C ℓ e
    by_cases p : (C.layerGraph ℓ).Adj e.snd v
    · by_cases q : (C.layerGraph ℓ).Adj e.fst v
      · exact .inr ⟨v,nv,vx,layer_le C ℓ q,layer_le C ℓ p⟩
      let g := (f (f e)).symm
      have hg : g.fst = e.fst := ve
      have gg : g.snd = v := bv
      have ge : f g.symm = e := by
        unfold g
        rw [Dart.symm_symm]
        exact face_cube C ℓ e
      exact .inl ⟨g.fst,hg.symm ▸ ek,o.gap g (hg.symm ▸ ek)
        (by rw [hg,gg]; exact q) (.inr (by change (f g.symm).snd ∈ K;rw [ge];exact ea))⟩
    exact .inl ⟨(f e).fst,av.symm ▸ ea,o.gap (f e) (av.symm ▸ ea)
      (by rw [av]; exact p) (.inl (ve.symm ▸ ek))⟩
  have adj : (C.origLink ℓ x).Adj a b := by
    obtain ⟨u,v,au,av,uv⟩ := distinct_link_spokes hf ((link.2.1 a).mpr ha)
    have eq : K = {a,u,v} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset ha (insert_subset ((link.2.1 _).mp (link_edges C ℓ _ _ _ au).1)
          (singleton_subset_iff.mpr ((link.2.1 _).mp (link_edges C ℓ _ _ _ av).1)))
      · simp [link.1,au.ne,av.ne,uv]
    rw [eq] at hb
    simp only [mem_insert,mem_singleton] at hb
    exact (hb.resolve_left ab.symm).elim (fun e => e.symm ▸ au) (fun e => e.symm ▸ av)
  rcases adj.2 with ⟨d,dx,_,da,db⟩|⟨d,dx,_,db,da⟩
  · let e := (C.facePerm ℓ d).symm
    have ea : e.snd = a := (face_src C ℓ d).trans da
    have eb : e.fst = b := (face_src C ℓ _).symm.trans db
    have side : (C.facePerm ℓ e.symm).snd = x := by
      rw [show e.symm = C.facePerm ℓ d from Dart.symm_symm _,face_end,dx]
    refine (aux e (eb.symm ▸ hb) (ea.symm ▸ ha) side).imp_right ?_
    rintro ⟨v,hv,n,av,bv⟩
    exact ⟨v,hv,n,ea ▸ bv,eb ▸ av⟩
  · let e := (C.facePerm ℓ d).symm
    have eb : e.snd = b := (face_src C ℓ d).trans db
    have ea : e.fst = a := (face_src C ℓ _).symm.trans da
    have side : (C.facePerm ℓ e.symm).snd = x := by
      rw [show e.symm = C.facePerm ℓ d from Dart.symm_symm _,face_end,dx]
    refine (aux e (ea.symm ▸ ha) (eb.symm ▸ hb) side).imp_right ?_
    rintro ⟨v,hv,n,av,bv⟩
    exact ⟨v,hv,n,ea ▸ av,eb ▸ bv⟩

end EarthMoon.OwnerAccounts.OpenTriple
