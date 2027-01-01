import EarthMoon.Allocation.Base
import EarthMoon.Local.DoubleComponents

/-!
# Center sides of double triangles with identical exteriors

A wholly original center-to-center transition supplies two center sides.
At a missing face, inspect the first two preceding spokes. If the nearest
original spoke among them ends at a noncenter, charge that spoke. Otherwise
the transition has a layer request. Distinct charged spokes are used only once.
-/

namespace EarthMoon.TriangleSides

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (C : TwoLayerCompletion M)

/-- A broken corner at a double with center flank and no preceding
    noncenter among the immediately visible original spokes. -/
noncomputable def gReqs (ℓ : Fin 2) : Finset (C.tri ℓ).graph.Dart :=
  univ.filter fun d =>
    M.IsDoubleVert d.fst ∧ (C.layerGraph ℓ).Adj d.fst d.snd ∧ M.IsCenterVert d.snd ∧
    ¬ C.IsWhollyOriginalDart ℓ d ∧
    let r := (C.tri ℓ).map.rot.symm
    ((C.layerGraph ℓ).Adj (r d).fst (r d).snd → M.IsCenterVert (r d).snd) ∧
    (¬ (C.layerGraph ℓ).Adj (r d).fst (r d).snd →
      (C.layerGraph ℓ).Adj (r (r d)).fst (r (r d)).snd → M.IsCenterVert (r (r d)).snd)

lemma gReqs_spec (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) (hd : d ∈ gReqs C ℓ) :
    M.IsDoubleVert d.fst ∧ (C.layerGraph ℓ).Adj d.fst d.snd ∧ M.IsCenterVert d.snd ∧
    ¬ C.IsWhollyOriginalDart ℓ d ∧
    let r := (C.tri ℓ).map.rot.symm
    ((C.layerGraph ℓ).Adj (r d).fst (r d).snd → M.IsCenterVert (r d).snd) ∧
    (¬ (C.layerGraph ℓ).Adj (r d).fst (r d).snd →
      (C.layerGraph ℓ).Adj (r (r d)).fst (r (r d)).snd → M.IsCenterVert (r (r d)).snd) :=
  (mem_filter.mp hd).2

noncomputable def broken (w : M.Vert) : ℕ :=
  ∑ ℓ, ((gReqs C ℓ).filter (·.fst = w)).card

noncomputable def sides (A E : Finset M.Vert) (z : M.Vert) : ℕ :=
  ∑ w ∈ A, (E.filter fun y => ∃ ℓ, (C.origLink ℓ z).Adj w y).card

private lemma srcFace (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ d).fst = d.snd :=
  (C.tri ℓ).map.rot_fst d.symm

private lemma cubeFace (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d)) = d :=
  (C.tri ℓ).facePerm_cubed d

private lemma endFace (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ (C.facePerm ℓ d)).snd = d.fst := by
  rw [← srcFace, cubeFace]

-- A two-cycle at a vertex would exhaust its rotation and force degree at most two.
private lemma noSwap {W : Type*} [Fintype W] (T : SphereTriangulation W)
    (a b : T.graph.Dart) (ha : T.map.rot a = b) (hb : T.map.rot b = a) : False := by
  classical
  have orbit (n : ℕ) : (T.map.rot ^ n) a = a ∨ (T.map.rot ^ n) a = b := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · rw [h, ha]; exact Or.inr rfl
      · rw [h, hb]; exact Or.inl rfl
  have sub : T.graph.neighborFinset a.fst ⊆ ({a.snd, b.snd} : Finset W) := by
    intro w hw
    let d : T.graph.Dart := ⟨(a.fst, w), (T.graph.mem_neighborFinset _ _).mp hw⟩
    obtain ⟨n, hn⟩ := (T.map.rot_single_cycle a d rfl).exists_nat_pow_eq
    have h := orbit n
    rw [hn] at h
    exact mem_insert.mpr (h.imp (congrArg (fun e : T.graph.Dart => e.snd))
      (fun e => mem_singleton.mpr (congrArg (fun e : T.graph.Dart => e.snd) e)))
  have h := card_le_card sub
  rw [card_neighborFinset_eq_degree] at h
  have hmin := (exists_sphereTriangulation_completion.1 T).2.2.1 a.fst
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hmin
  have := card_insert_le a.snd ({b.snd} : Finset W)
  rw [card_singleton] at this
  omega

lemma neOpp (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ d).snd ≠ (C.facePerm ℓ d.symm).snd := by
  intro heq
  have hd : C.facePerm ℓ (C.facePerm ℓ d.symm) = (C.facePerm ℓ d).symm := by
    apply Dart.ext
    apply Prod.ext
    · exact (srcFace C ℓ _).trans heq.symm
    · exact (endFace C ℓ _).trans (srcFace C ℓ d).symm
  apply noSwap (C.tri ℓ) d.symm (C.facePerm ℓ d) rfl
  have h := cubeFace C ℓ d.symm
  rw [hd] at h
  change (C.tri ℓ).map.rot (C.facePerm ℓ d).symm.symm = _ at h
  rwa [Dart.symm_symm] at h

private lemma subY (ℓ : Fin 2) : C.layerGraph ℓ ≤ M.Y := by
  rw [← C.layers_sup]
  fin_cases ℓ
  · exact le_sup_left
  · exact le_sup_right

private lemma prevEq (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.tri ℓ).map.rot.symm d = (C.facePerm ℓ (C.facePerm ℓ d)).symm := by
  apply (C.tri ℓ).map.rot.injective
  rw [Equiv.apply_symm_apply]
  exact (cubeFace C ℓ d).symm

private lemma rotate (ℓ : Fin 2) {d : (C.tri ℓ).graph.Dart} (h : C.IsWhollyOriginalDart ℓ d) :
    C.IsWhollyOriginalDart ℓ (C.facePerm ℓ d) :=
  ⟨h.2.1,h.2.2,by rw [cubeFace]; exact h.1⟩

private lemma turn (ℓ : Fin 2) {x a b : M.Vert} (h : (C.origLink ℓ x).Adj a b) :
    (C.layerGraph ℓ).Adj x a ∧ (C.origLink ℓ a).Adj b x := by
  have link (d : (C.tri ℓ).graph.Dart) (ho : C.IsWhollyOriginalDart ℓ d) :
      (C.origLink ℓ d.fst).Adj d.snd (C.facePerm ℓ d).snd := by
    refine ⟨?_, Or.inl ⟨d,rfl,ho,rfl,srcFace C ℓ _⟩⟩
    rw [← srcFace C ℓ d]
    exact (C.facePerm ℓ d).adj.ne
  rcases h.2 with ⟨d,rfl,ho,rfl,rfl⟩ | ⟨d,rfl,ho,rfl,rfl⟩
  · refine ⟨ho.1,?_⟩
    have h := link _ (rotate C ℓ ho)
    rwa [endFace, srcFace C ℓ d, ← srcFace C ℓ (C.facePerm ℓ d)] at h
  · have h := link _ (rotate C ℓ (rotate C ℓ ho))
    rw [endFace, cubeFace] at h
    have h' := ho.2.2.symm
    rw [endFace] at h'
    exact ⟨h',h.symm⟩

private lemma unique_layer {i j : Fin 2} {x z : M.Vert}
    (hi : (C.layerGraph i).Adj x z) (hj : (C.layerGraph j).Adj x z) :
    i = j := by
  have hd := SimpleGraph.disjoint_left.mp C.layers_disjoint (x := x) (y := z)
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hd hi hj).elim | exact (hd hj hi).elim

noncomputable def link (x w : M.Vert) (E : Finset M.Vert) :=
  E.filter fun y => ∃ ℓ, (C.origLink ℓ x).Adj w y

private lemma link_mem (x w y : M.Vert) (E : Finset M.Vert) :
    y ∈ link C x w E ↔ y ∈ E ∧ ∃ ℓ, (C.origLink ℓ x).Adj w y := mem_filter

lemma link_le (x w : M.Vert) (E : Finset M.Vert) :
    (E.filter fun y => ∃ ℓ, (C.origLink ℓ x).Adj w y).card ≤ 2 := by
  classical
  by_cases h : M.Y.Adj x w
  · obtain ⟨ℓ,hℓ⟩ : ∃ ℓ, (C.layerGraph ℓ).Adj x w := by
      rw [← C.layers_sup, sup_adj] at h
      exact h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
    let d : (C.tri ℓ).graph.Dart := ⟨(x,w), C.layer_le_tri ℓ hℓ⟩
    let φ := C.facePerm ℓ
    suffices h : link C x w E ⊆ ({(φ d).snd,(φ d.symm).snd} : Finset M.Vert) from
      (card_le_card h).trans (card_le_two)
    intro y hy
    obtain ⟨_,i,hi⟩ := (link_mem C _ _ _ _).mp hy
    obtain rfl := unique_layer C hℓ (turn C i hi).1
    rcases hi.2 with ⟨a,hx,_,hw,he⟩ | ⟨a,hx,_,he,hw⟩
    · have ha : a = d := Dart.ext _ _ (Prod.ext hx hw)
      exact mem_insert.mpr (.inl (he.symm.trans (by rw [ha]; exact srcFace C _ _)))
    · have ha : φ (φ a) = d.symm := Dart.ext _ _ (Prod.ext hw ((endFace C ℓ a).trans hx))
      refine mem_insert.mpr (.inr (mem_singleton.mpr ?_))
      rw [← ha]
      exact he.symm.trans (congrArg (fun v : (C.tri ℓ).graph.Dart => v.snd) (cubeFace C ℓ a).symm)
  · have h' (y : M.Vert) : ¬ ∃ ℓ, (C.origLink ℓ x).Adj w y := by
      rintro ⟨ℓ,hℓ⟩
      exact h (subY C ℓ (turn C ℓ hℓ).1)
    simp [h']

lemma sides_le (A E : Finset M.Vert) (z : M.Vert) (hA : A.card = 3) :
    sides C A E z ≤ 6 := by
  refine (sum_le_sum (s := A) fun w _ => link_le C z w E).trans ?_
  simp [hA]


private noncomputable def outgoing (ℓ : Fin 2) (w : M.Vert) (T : Finset M.Vert) :=
  univ.filter fun d : (C.tri ℓ).graph.Dart =>
    d.fst = w ∧ (C.layerGraph ℓ).Adj d.fst d.snd ∧ d.snd ∈ T

private noncomputable def good (ℓ : Fin 2) (w : M.Vert) (T : Finset M.Vert) :=
  (outgoing C ℓ w T).filter fun d =>
    C.IsWhollyOriginalDart ℓ d ∧ (C.facePerm ℓ d).snd ∈ T

private lemma out_card (w : M.Vert) (T : Finset M.Vert)
    (hn : ∀ v ∈ T, M.Y.Adj w v) :
    ∑ ℓ, (outgoing C ℓ w T).card = T.card := by
  classical
  have h (ℓ) : (outgoing C ℓ w T).card = (T.filter ((C.layerGraph ℓ).Adj w)).card := by
    refine card_bij (fun d _ => d.snd) ?_ ?_ ?_
    · intro d hd
      obtain ⟨_,e,ha,h⟩ := mem_filter.mp hd
      rw [e] at ha
      exact mem_filter.mpr ⟨h,ha⟩
    · intro d hd e he h
      exact Dart.ext _ _ (Prod.ext (((mem_filter.mp hd).2.1).trans (mem_filter.mp he).2.1.symm) h)
    · intro v hv
      obtain ⟨hv,ha⟩ := mem_filter.mp hv
      exact ⟨⟨(w,v),C.layer_le_tri _ ha⟩,mem_filter.mpr ⟨mem_univ _,rfl,ha,hv⟩,rfl⟩
  rw [Fin.sum_univ_two,h,h,← card_union_of_disjoint]
  · congr 1
    ext v
    have hv := hn v
    rw [← C.layers_sup,sup_adj] at hv
    simp only [mem_union,mem_filter]
    tauto
  · exact Finset.disjoint_left.mpr fun v h₁ h₂ => SimpleGraph.disjoint_left.mp
      C.layers_disjoint w v (mem_filter.mp h₁).2 (mem_filter.mp h₂).2

private lemma layer_count (ℓ : Fin 2) (w : M.Vert) (I E : Finset M.Vert)
    (hw : M.IsDoubleVert w)
    (hi : ∀ v ∈ I, ¬ M.IsCenterVert v)
    (he : ∀ v ∈ E, M.IsCenterVert v)
    (hn : ∀ v, M.Y.Adj w v → v ∈ I ∨ v ∈ E) :
    (outgoing C ℓ w E).card + (good C ℓ w I).card ≤
    (outgoing C ℓ w I).card + ((good C ℓ w E).card + ((gReqs C ℓ).filter (·.fst = w)).card) := by
  classical
  let r := (C.tri ℓ).map.rot.symm
  let P (d : (C.tri ℓ).graph.Dart) := (C.layerGraph ℓ).Adj d.fst d.snd
  let f (d : (C.tri ℓ).graph.Dart) := if P (r d) then r d else r (r d)
  let O := outgoing C ℓ w E
  let G := good C ℓ w E ∪ (gReqs C ℓ).filter (·.fst = w)
  let U := O \ G ∪ good C ℓ w I
  have rs (d : (C.tri ℓ).graph.Dart) : (r d).fst = d.fst := by
    unfold r
    rw [prevEq]
    exact endFace C _ _
  have fs (d : (C.tri ℓ).graph.Dart) : (f d).fst = d.fst := by
    unfold f
    split <;> simp only [rs]
  have ff (d : (C.tri ℓ).graph.Dart) (h : C.IsWhollyOriginalDart ℓ d) :
      P (f d) ∧ (f d).snd = (C.facePerm ℓ d).snd := by
    have hp : P (r d) := by
      unfold r
      rw [prevEq]
      exact h.2.2.symm
    rw [show f d = r d from ite_eq_left hp]
    refine ⟨hp,?_⟩
    unfold r
    rw [prevEq]
    exact srcFace C _ _
  have po (d) (hd : d ∈ U) : P d := by
    rcases mem_union.mp hd with h|h
    · exact (mem_filter.mp (mem_sdiff.mp h).1).2.2.1
    · exact (mem_filter.mp (mem_filter.mp h).1).2.2.1
  have fi (d) (hd : d ∈ U) : f d ∈ outgoing C ℓ w I := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · rw [fs]
      rcases mem_union.mp hd with h|h
      · exact (mem_filter.mp (mem_sdiff.mp h).1).2.1
      · exact (mem_filter.mp (mem_filter.mp h).1).2.1
    rcases mem_union.mp hd with h|h
    · obtain ⟨hd,hg⟩ := mem_sdiff.mp h
      obtain ⟨_,hw',hp,ht⟩ := mem_filter.mp hd
      have sub (hf : P (f d)) : (f d).snd ∈ I ∨ (f d).snd ∈ E := by
        have ha := subY C ℓ hf
        rw [fs,hw'] at ha
        exact hn _ ha
      by_cases ho : C.IsWhollyOriginalDart ℓ d
      · obtain ⟨hf,heq⟩ := ff d ho
        refine ⟨hf,(sub hf).resolve_right fun h' => hg (mem_union_left _ ?_)⟩
        exact mem_filter.mpr ⟨hd,ho,heq ▸ h'⟩
      have escape : ¬ (P (f d) → M.IsCenterVert (f d).snd) := by
        intro h
        apply hg
        refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_univ _,hw' ▸ hw,hp,he _ ht,ho,?_,?_⟩,hw'⟩)
        · intro h1
          rw [show f d = r d from ite_eq_left h1] at h
          exact h h1
        · intro h1 h2
          rw [show f d = r (r d) from ite_eq_right h1] at h
          exact h h2
      push Not at escape
      exact ⟨escape.1,(sub escape.1).resolve_right (fun h => escape.2 (he _ h))⟩
    · obtain ⟨_,hg,ht⟩ := mem_filter.mp h
      obtain ⟨hp,heq⟩ := ff d hg
      exact ⟨hp,by rw [heq]; exact ht⟩
  have le : U.card ≤ (outgoing C ℓ w I).card := by
    refine card_le_card_of_injOn f fi ?_
    intro d hd e he₀ eq
    have pd := po d hd
    have pe := po e he₀
    unfold f at eq
    split_ifs at eq with h₁ h₂ h₂
    · exact r.injective eq
    · exact (h₂ ((r.injective eq) ▸ pd)).elim
    · exact (h₁ ((r.injective eq).symm ▸ pe)).elim
    · exact r.injective (r.injective eq)
  have hdis : Disjoint (O \ G) (good C ℓ w I) := by
    refine Finset.disjoint_left.mpr fun d hd h => ?_
    exact hi _ (mem_filter.mp (mem_filter.mp h).1).2.2.2
      (he _ (mem_filter.mp (mem_sdiff.mp hd).1).2.2.2)
  unfold U at le
  rw [card_union_of_disjoint hdis] at le
  have := card_le_card_sdiff_add_card (s := O) (t := G)
  have lim : G.card ≤ (good C ℓ w E).card + ((gReqs C ℓ).filter (·.fst = w)).card :=
    card_union_le _ _
  change O.card + _ ≤ _
  omega


private lemma good_upper (w : M.Vert) (E : Finset M.Vert) :
    2 * (∑ ℓ, (good C ℓ w E).card) ≤ ∑ z ∈ E, (link C z w E).card := by
  classical
  let P (ℓ : Fin 2) (z y : M.Vert) := (C.origLink ℓ z).Adj w y
  have one (ℓ : Fin 2) : 2 * (good C ℓ w E).card ≤
      ∑ z ∈ E, (E.filter (P ℓ z)).card := by
    let L := good C ℓ w E
    let φ := C.facePerm ℓ
    let f (d : (C.tri ℓ).graph.Dart) := (d.snd,(φ d).snd)
    let T := (E ×ˢ E).filter fun p => P ℓ p.1 p.2
    have inj : Set.InjOn f (↑L) := by
      intro d hd e he eq
      exact Dart.ext _ _ (Prod.ext (((mem_filter.mp (mem_filter.mp hd).1).2.1).trans
        (mem_filter.mp (mem_filter.mp he).1).2.1.symm) (congrArg Prod.fst eq))
    have dis : Disjoint (L.image f) (L.image (Prod.swap ∘ f)) := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hq
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
      obtain ⟨e,he,h⟩ := mem_image.mp hq
      have ds : d.fst = e.fst := ((mem_filter.mp (mem_filter.mp hd).1).2.1).trans
        (mem_filter.mp (mem_filter.mp he).1).2.1.symm
      have hs : φ (φ e) = d.symm :=
        Dart.ext _ _ (Prod.ext ((srcFace C ℓ _).trans (congrArg Prod.fst h))
          ((endFace C ℓ _).trans ds.symm))
      apply neOpp C ℓ d
      rw [← hs]
      exact (show (φ d).snd = e.snd from (congrArg Prod.snd h).symm).trans
        (congrArg (fun a : (C.tri ℓ).graph.Dart => a.snd) (cubeFace C ℓ e).symm)
    have data (d) (hd : d ∈ L) :
        d.snd ∈ E ∧ (φ d).snd ∈ E ∧ (C.origLink ℓ w).Adj d.snd (φ d).snd := by
      obtain ⟨ho,hg,ht⟩ := mem_filter.mp hd
      obtain ⟨_,hs,_,he⟩ := mem_filter.mp ho
      refine ⟨he,ht,?_,Or.inl ⟨d,hs,hg,rfl,srcFace C ℓ _⟩⟩
      rw [← srcFace C ℓ d]
      exact (φ d).adj.ne
    have sub : L.image f ∪ L.image (Prod.swap ∘ f) ⊆ T := by
      intro p hp
      rcases mem_union.mp hp with h|h
      · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
        obtain ⟨hs,ht,ha⟩ := data d hd
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,(turn C ℓ ha).2.symm⟩
      · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
        obtain ⟨hs,ht,ha⟩ := data d hd
        exact mem_filter.mpr ⟨mem_product.mpr ⟨ht,hs⟩,(turn C ℓ ha.symm).2.symm⟩
    have le := card_le_card sub
    rw [card_union_of_disjoint dis,card_image_of_injOn inj,
      card_image_of_injOn (Prod.swap_injective.comp_injOn inj), ← two_mul] at le
    simpa only [T, card_filter, sum_product] using le
  have h := sum_le_sum (s := univ) fun ℓ _ => one ℓ
  rw [← mul_sum, sum_comm (s := univ)] at h
  refine h.trans (sum_le_sum fun z hz => ?_)
  have dis : Disjoint (E.filter (P 0 z)) (E.filter (P 1 z)) := by
    intro a ha hb y hy
    have h₀ := (turn C 0 (mem_filter.mp (ha hy)).2).1
    have h₁ := (turn C 1 (mem_filter.mp (hb hy)).2).1
    exact (SimpleGraph.disjoint_left.mp C.layers_disjoint z w h₀ h₁).elim
  rw [Fin.sum_univ_two, ← card_union_of_disjoint dis]
  apply card_le_card
  intro y hy
  rcases mem_union.mp hy with h|h
  · exact mem_filter.mpr ⟨(mem_filter.mp h).1,0,(mem_filter.mp h).2⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp h).1,1,(mem_filter.mp h).2⟩


private lemma good_lower (x w : M.Vert) (A : Finset M.Vert)
    (hx : x ∉ A) :
    (link C x w A).card ≤ ∑ ℓ, (good C ℓ w (insert x (A.erase w))).card := by
  classical
  let I := insert x (A.erase w)
  let F (ℓ) (d : (C.tri ℓ).graph.Dart) := if d.snd = x then (C.facePerm ℓ d).snd else d.snd
  let K (ℓ) := (good C ℓ w I).image (F ℓ)
  rw [Fin.sum_univ_two]
  refine le_trans (b := (K 0 ∪ K 1).card) (card_le_card ?_)
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  intro v hv
  obtain ⟨hv,ℓ,hℓ⟩ := (link_mem C _ _ _ _).mp hv
  have hi : v ∈ I := mem_insert_of_mem (mem_erase.mpr ⟨hℓ.ne.symm,hv⟩)
  have hxI : x ∈ I := mem_insert_self _ _
  have h : v ∈ K ℓ := by
    have hu := (turn C ℓ hℓ).2
    rcases hu.2 with ⟨d,hw',hg,hv',hx'⟩ | ⟨d,hw',hg,hx',hv'⟩
    · rw [srcFace] at hx'
      refine mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,hw',hg.1,hv' ▸ hi⟩,hg,hx' ▸ hxI⟩,?_⟩
      have hne : v ≠ x := fun h => hx (h ▸ hv)
      simp [F,hv',hne]
    · rw [srcFace] at hv'
      refine mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,hw',hg.1,hx' ▸ hxI⟩,hg,hv' ▸ hi⟩,?_⟩
      simp [F,hx',hv']
  fin_cases ℓ
  · exact mem_union_left _ h
  · exact mem_union_right _ h

private lemma noncenter {x : M.Vert} {A : Finset M.Vert} (hx : M.IsUnitVert x)
    (hD : ∀ w ∈ A, M.IsDoubleVert w) :
    x ∉ A ∧ ∀ v ∈ insert x A, ¬ M.IsCenterVert v := by
  change M.demand x = 1 at hx
  have hd : ∀ w ∈ A, M.demand w = 2 := hD
  refine ⟨fun h => by have := hd x h; omega, ?_⟩
  intro v hv
  change ¬ 3 ≤ M.demand v
  rcases mem_insert.mp hv with rfl|h
  · omega
  · have := hd _ h
    omega

private lemma triangle_count (x : M.Vert) (A E : Finset M.Vert)
    (hx : M.IsUnitVert x) (hA : A.card = 3) (hD : ∀ w ∈ A, M.IsDoubleVert w)
    (hEC : E ⊆ M.centers) (hN : ∀ w ∈ A, NFinset M.Y w = insert x (A.erase w) ∪ E) :
    6 * E.card + 2 * (∑ w ∈ A, (link C x w A).card) ≤
      18 + (∑ z ∈ E, sides C A E z) + 2 * ∑ w ∈ A, broken C w := by
  classical
  have he (v) (hv : v ∈ E) : M.IsCenterVert v := (mem_filter.mp (hEC hv)).2
  obtain ⟨hx',hi⟩ := noncenter hx hD
  have one (w) (hw : w ∈ A) :
      2 * E.card + 2 * (link C x w A).card ≤
      6 + (∑ z ∈ E, (link C z w E).card) + 2 * broken C w := by
    let I := insert x (A.erase w)
    have card : I.card = 3 := by
      rw [show I = insert x (A.erase w) from rfl,card_insert_of_notMem (mt mem_of_mem_erase hx'),card_erase_of_mem hw,hA]
    have ha (v) : M.Y.Adj w v ↔ v ∈ I ∨ v ∈ E := by
      rw [← mem_union,show I = insert x (A.erase w) from rfl,← hN w hw]
      exact (mem_neighborFinset _ _ _).symm
    have hn : ∀ v ∈ I, ¬ M.IsCenterVert v :=
      fun _ h => hi _ (insert_subset_insert x (erase_subset _ _) h)
    have h := sum_le_sum (s := univ) fun i _ =>
      layer_count C i w I E (hD w hw) hn he (fun _ => (ha _).mp)
    simp only [sum_add_distrib] at h
    rw [out_card C w E (fun _ h => (ha _).mpr (.inr h)),
      out_card C w I (fun _ h => (ha _).mpr (.inl h)),card] at h
    have h₁ := good_upper C w E
    have h₂ := good_lower C x w A hx'
    unfold broken
    unfold I at h
    omega
  have h := sum_le_sum one
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,hA] at h
  unfold sides
  rw [sum_comm (s := E)]
  unfold link at h ⊢
  omega


lemma face_link (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) (h : C.IsWhollyOriginalDart ℓ d) :
    (C.origLink ℓ d.fst).Adj d.snd (C.facePerm ℓ d).snd := by
  refine ⟨?_, Or.inl ⟨d,rfl,h,rfl,srcFace C ℓ _⟩⟩
  rw [← srcFace C ℓ d]
  exact (C.facePerm ℓ d).adj.ne

private lemma original_at (x : M.Vert) (hf : C.f x = 0) (ℓ : Fin 2)
    (d : (C.tri ℓ).graph.Dart) (hs : d.fst = x)
    (ho : (C.layerGraph ℓ).Adj d.fst d.snd) : C.IsWhollyOriginalDart ℓ d := by
  classical
  let G := C.layerGraph ℓ
  let T := univ.filter fun e : (C.tri ℓ).graph.Dart =>
    e.fst = x ∧ C.IsWhollyOriginalDart ℓ e
  let O := outgoing C ℓ x (NFinset G x)
  have sub : T ⊆ O := by
    intro e he
    obtain ⟨_,h,h'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,h,h'.1,(mem_neighborFinset _ _ _).mpr (h ▸ h'.1)⟩
  have he : T = O := by
    apply eq_of_subset_of_card_le sub
    have le : O.card ≤ (G.neighborFinset x).card := by
      refine card_le_card_of_injOn (fun e => e.snd) (fun _ h => (mem_filter.mp h).2.2.2) ?_
      intro a ha b hb h
      exact Dart.ext _ _ (Prod.ext (((mem_filter.mp ha).2.1).trans (mem_filter.mp hb).2.1.symm) h)
    have hz : C.fLayer ℓ x = 0 := by
      unfold TwoLayerCompletion.f at hf
      fin_cases ℓ <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> omega
    have h := Nat.sub_eq_zero_iff_le.mp hz
    rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree,
      TwoLayerCompletion.whollyOriginalFacesAt,Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    exact le.trans h
  have hd : d ∈ T := he.symm ▸ (show d ∈ O from mem_filter.mpr
    ⟨mem_univ _,hs,ho,(mem_neighborFinset _ _ _).mpr (hs ▸ ho)⟩)
  exact (mem_filter.mp hd).2.2

lemma full_link (x : M.Vert) (hf : C.f x = 0) (w : M.Vert) (hw : M.Y.Adj x w) :
    (link C x w univ).card = 2 := by
  obtain ⟨ℓ,hℓ⟩ : ∃ ℓ, (C.layerGraph ℓ).Adj x w := by
    rw [← C.layers_sup,sup_adj] at hw
    exact hw.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  let d : (C.tri ℓ).graph.Dart := ⟨(x,w), C.layer_le_tri ℓ hℓ⟩
  let e := C.facePerm ℓ d.symm
  have eg : C.IsWhollyOriginalDart ℓ e := by
    have orbit (n : ℕ) : ((C.tri ℓ).map.rot.symm ^ n) d ∈ outgoing C ℓ x univ := by
      induction n with
      | zero => exact mem_filter.mpr ⟨mem_univ _,rfl,hℓ,mem_univ _⟩
      | succ n ih =>
        rw [pow_succ',Equiv.Perm.mul_apply,prevEq]
        obtain ⟨_,hs,ho,_⟩ := mem_filter.mp ih
        have hg := original_at C x hf _ _ hs ho
        exact mem_filter.mpr ⟨mem_univ _,(endFace C _ _).trans hs,hg.2.2.symm,mem_univ _⟩
    have hs : e.fst = x := (C.tri ℓ).map.rot_fst d
    obtain ⟨n,hn⟩ := ((C.tri ℓ).map.rot_single_cycle e d hs).exists_nat_pow_eq
    have h := orbit n
    rw [← hn] at h
    rw [← Equiv.Perm.inv_def,inv_pow, ← Equiv.Perm.mul_apply,inv_mul_cancel,Equiv.Perm.one_apply] at h
    exact original_at C x hf _ _ hs (mem_filter.mp h).2.2.1
  have ha := face_link C ℓ d (original_at C x hf ℓ d rfl hℓ)
  have hb := face_link C ℓ e eg
  rw [show e.fst = x from (C.tri ℓ).map.rot_fst d] at hb
  change (C.origLink ℓ x).Adj e.snd (C.facePerm ℓ (C.facePerm ℓ d.symm)).snd at hb
  rw [endFace] at hb
  refine le_antisymm (link_le C _ _ _) (one_lt_card.mpr ?_)
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,ℓ,ha⟩,_,mem_filter.mpr ⟨mem_univ _,ℓ,hb.symm⟩,neOpp C ℓ d⟩


/-- An edge-closed predicate on a full link propagates along its layer rotation. -/
private lemma propagation (x : M.Vert) (hf : C.f x = 0) (ℓ : Fin 2)
    (P : M.Vert → Prop) (hs : ∀ a b, P a → (C.origLink ℓ x).Adj a b → P b)
    {a b : M.Vert} (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (h : P a) : P b := by
  let d : (C.tri ℓ).graph.Dart := ⟨(x,a),C.layer_le_tri ℓ ha⟩
  let e : (C.tri ℓ).graph.Dart := ⟨(x,b),C.layer_le_tri ℓ hb⟩
  have orbit (n : ℕ) : let k := ((C.tri ℓ).map.rot.symm ^ n) d
                       k.fst = x ∧ (C.layerGraph ℓ).Adj k.fst k.snd ∧ P k.snd := by
    induction n with
    | zero => exact ⟨rfl,ha,h⟩
    | succ n ih =>
      dsimp only at *
      rw [pow_succ',Equiv.Perm.mul_apply,prevEq]
      obtain ⟨h₁,h₂,h₃⟩ := ih
      have hg := original_at C x hf _ _ h₁ h₂
      have hl := face_link C ℓ _ hg
      rw [h₁] at hl
      refine ⟨(endFace C _ _).trans h₁,hg.2.2.symm,?_⟩
      let k := ((C.tri ℓ).map.rot.symm ^ n) d
      change P (C.facePerm ℓ (C.facePerm ℓ k)).fst
      rw [srcFace]
      exact hs _ _ h₃ hl
  obtain ⟨n,hn⟩ := ((C.tri ℓ).map.rot_single_cycle e d rfl).exists_nat_pow_eq
  have hh := orbit n
  dsimp only at hh
  rw [← hn, ← Equiv.Perm.inv_def,inv_pow, ← Equiv.Perm.mul_apply,inv_mul_cancel,Equiv.Perm.one_apply] at hh
  exact hh.2.2

lemma layer_of {x v : M.Vert} (h : M.Y.Adj x v) :
    ∃ ℓ, (C.layerGraph ℓ).Adj x v := by
  rw [← C.layers_sup,sup_adj] at h
  exact h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)

/-- A full link cannot separate off a set of five or more doubles. -/
private lemma small_side (x : M.Vert) (hx : M.IsUnitVert x) (hf : C.f x = 0)
    (B : Finset M.Vert) (hd : ∀ b ∈ B, M.IsDoubleVert b ∧ M.Y.Adj x b)
    (hn : ∃ v, M.Y.Adj x v ∧ v ∉ B)
    (hs : ∀ ℓ a b, a ∈ B → (C.origLink ℓ x).Adj a b → b ∈ B) :
    B.card ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨v,hv,nv⟩ := hn
  obtain ⟨i,hi⟩ := layer_of C hv
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨j,hj⟩ := layer_of C (hd b hb).2
  have nj : j ≠ i := by
    rintro rfl
    exact nv (propagation C x hf j (· ∈ B) (hs j) hj hi hb)
  let X : Set M.Vert := { w | M.IsDoubleVert w ∧ M.Y.Adj x w }
  let H := M.Y.induce X
  let K := H.connectedComponentMk ⟨b,hd b hb⟩
  let S := univ.filter fun w => ∃ hw : w ∈ X, H.connectedComponentMk ⟨w,hw⟩ = K
  have hS : S.card ≤ 4 := by
    rcases (unit_double_neighbors_small_components M).2 x hx K with h|⟨a,b,c,h,_⟩|⟨a,b,c,d,h,_⟩
    · exact h.1.trans (by decide)
    · rw [show S = _ from h]
      exact card_le_three.trans (by decide)
    · rw [show S = _ from h]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_three _)
  let P (a) := a ∈ B ∧ a ∈ S
  have step (a c) (ha : P a) (hc : (C.origLink j x).Adj a c) : P c := by
    have hb' := hs j a c ha.1 hc
    obtain ⟨ha',he⟩ := (mem_filter.mp ha.2).2
    have hac : H.Adj ⟨a,ha'⟩ ⟨c,hd c hb'⟩ := subY C j (turn C j (turn C j hc).2).1
    exact ⟨hb', mem_filter.mpr ⟨mem_univ _,hd c hb',
      (ConnectedComponent.connectedComponentMk_eq_of_adj hac).symm.trans he⟩⟩
  have sub : B ⊆ S := by
    intro c hc
    obtain ⟨k,hk⟩ := layer_of C (hd c hc).2
    have nk : k ≠ i := by
      rintro rfl
      exact nv (propagation C x hf k (· ∈ B) (hs k) hk hi hc)
    have eq : k = j := by omega
    subst k
    exact (propagation C x hf j P step hj hk
      ⟨hb,mem_filter.mpr ⟨mem_univ _,hd b hb,rfl⟩⟩).2
  exact h.not_ge ((card_le_card sub).trans hS)


private lemma links_cut (x : M.Vert) (A T : Finset M.Vert) :
    ∑ w ∈ A, (link C x w T).card = ∑ z ∈ T, (link C x z A).card := by
  unfold link
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro w _
  simp only [adj_comm (G := C.origLink _ x) w z]

private lemma closed_contacts (x : M.Vert) (A E : Finset M.Vert)
    (hx : M.IsUnitVert x) (hA : A.card = 3) (hD : ∀ w ∈ A, M.IsDoubleVert w)
    (hEC : E ⊆ M.centers) (hN : ∀ w ∈ A, NFinset M.Y w = insert x (A.erase w) ∪ E)
    (hE : E.card = 8) (hf : C.f x = 0)
    (hT : (M.centers.filter (M.Y.Adj x)).card ≤ 2) :
    3 ≤ ∑ w ∈ A, (link C x w A).card := by
  classical
  let T := M.centers.filter (M.Y.Adj x)
  let B := NFinset M.Y x \ (A ∪ T)
  obtain ⟨hx',hnot⟩ := noncenter hx hD
  have edge (w) (hw : w ∈ A) : M.Y.Adj x w := by
    apply Adj.symm
    rw [← mem_neighborFinset]
    change x ∈ NFinset M.Y w
    rw [hN _ hw]
    exact mem_union_left _ (mem_insert_self _ _)
  have meet (w) (hw : w ∈ A) (z) (ha : M.Y.Adj w z) : z = x ∨ z ∈ A ∨ z ∈ E := by
    have h : z ∈ NFinset M.Y w := (mem_neighborFinset _ _ _).mpr ha
    rw [hN _ hw,mem_union,mem_insert] at h
    exact h.elim (fun h => h.imp_right (fun h => .inl (mem_of_mem_erase h))) (.inr ∘ .inr)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have la : M.load a = 1 := by
    have hn : (NFinset M.Y a).card = 11 := by
      rw [hN a ha,card_union_of_disjoint,card_insert_of_notMem (mt mem_of_mem_erase hx'),
        card_erase_of_mem ha,hA,hE]
      · refine Finset.disjoint_left.mpr fun v h g => ?_
        exact hnot _ (insert_subset_insert x (erase_subset _ _) h) (mem_filter.mp (hEC g)).2
    rw [NFinset,card_neighborFinset_eq_degree] at hn
    have hd := hD a ha
    rw [LoadedMinFailure.IsDoubleVert,LoadedMinFailure.demand,deg,
      Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hd
    omega
  have degx : 10 ≤ (NFinset M.Y x).card := by
    have hl : M.load x ≤ 1 := by
      by_cases hi : M.IsIsolatedUnit x
      · by_contra! h
        have := (lower_neighbor_release M x a hi (edge a ha) (by omega)).2.1
        omega
      have hm : M.IsMatedUnit x := by
        unfold LoadedMinFailure.IsIsolatedUnit at hi
        push Not at hi
        exact ⟨hx,hi hx⟩
      obtain ⟨_,v,hv,ha'⟩ := hm
      exact ((unit_edge_loads_le_one M).1 x v hx hv ha').1
    rw [NFinset,card_neighborFinset_eq_degree]
    rw [LoadedMinFailure.IsUnitVert,LoadedMinFailure.demand,deg,
      Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hx
    omega
  have bbig : 5 ≤ B.card := by
    have := card_union_le A T
    have h := card_le_card_sdiff_add_card (s := NFinset M.Y x) (t := A ∪ T)
    change 10 ≤ (NFinset M.Y x).card at degx
    change T.card ≤ 2 at hT
    unfold B
    omega
  have link_adj (v w) (ℓ) (h : (C.origLink ℓ x).Adj v w) : M.Y.Adj v w ∧ M.Y.Adj x w :=
    ⟨subY C ℓ (turn C ℓ (turn C ℓ h).2).1,subY C ℓ (turn C ℓ h.symm).1⟩
  have sub (w) (hw : w ∈ A) (ℓ z) (h : (C.origLink ℓ x).Adj w z) : z ∈ A ∪ T := by
    obtain ⟨hwz,hxz⟩ := link_adj _ _ ℓ h
    rcases meet w hw _ hwz with he|h|h
    · exact (hxz.ne he.symm).elim
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨hEC h,hxz⟩)
  by_contra! hn
  have count : 4 ≤ ∑ z ∈ T, (link C x z A).card := by
    rw [← links_cut]
    have le (w) (hw : w ∈ A) : 2 ≤ (link C x w A).card + (link C x w T).card := by
      rw [← full_link C x hf w (edge w hw)]
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro z hz
      obtain ⟨_,ℓ,he⟩ := mem_filter.mp hz
      rcases mem_union.mp (sub _ hw ℓ _ he) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨h,ℓ,he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,ℓ,he⟩)
    have h := sum_le_sum le
    rw [sum_const,smul_eq_mul,hA,sum_add_distrib] at h
    omega
  have sat (z) (hz : z ∈ T) : link C x z univ ⊆ A := by
    have he : (link C x z A).card = 2 := by
      have rest := sum_le_sum (s := T.erase z) (fun u _ => link_le C x u A)
      rw [sum_const,smul_eq_mul,card_erase_of_mem hz] at rest
      rw [← add_sum_erase _ _ hz] at count
      have le := link_le C x z A
      change T.card ≤ 2 at hT
      unfold link at count ⊢
      omega
    have e : link C x z A = link C x z univ :=
      eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _))
        ((link_le C _ _ _).trans he.ge)
    rw [← e]
    exact filter_subset _ _
  have close (ℓ) (v w) (hv : v ∈ B) (h : (C.origLink ℓ x).Adj v w) : w ∈ B := by
    refine mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (link_adj v w ℓ h).2,?_⟩
    intro hw
    apply (mem_sdiff.mp hv).2
    rcases mem_union.mp hw with h'|h'
    · exact sub _ h' ℓ _ h.symm
    · exact mem_union_left _ (sat _ h' (mem_filter.mpr ⟨mem_univ _,ℓ,h.symm⟩))
  have type (v) (hv : v ∈ B) : M.IsUnitVert v ∨ M.IsDoubleVert v := by
    have h := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v
    have hn : ¬ M.IsCenterVert v := fun h => (mem_sdiff.mp hv).2
      (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,
        (mem_neighborFinset _ _ _).mp (mem_sdiff.mp hv).1⟩))
    unfold LoadedMinFailure.IsCenterVert at hn
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.IsUnitVert
    omega
  have dbl (v) (hv : v ∈ B) : M.IsDoubleVert v ∧ M.Y.Adj x v := by
    have hxv := (mem_neighborFinset _ _ _).mp (mem_sdiff.mp hv).1
    refine ⟨(type v hv).resolve_left ?_,hxv⟩
    intro hu
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (link C x v univ).card by rw [full_link C x hf v hxv]; decide)
    obtain ⟨_,ℓ,h⟩ := mem_filter.mp hw
    obtain ⟨hvw,hxw⟩ := link_adj _ _ ℓ h
    have hc := ((unit_edge_loads_le_one M).1 x v hx hu hxv).2.2 w hxw hvw
    change 3 ≤ M.demand w at hc
    rcases type w (close ℓ v w hv h) with h|h
    · exact (show M.demand w ≠ 1 by omega) h
    · exact (show M.demand w ≠ 2 by omega) h
  have sm := small_side C x hx hf B dbl
    ⟨a,edge a ha,fun h => (mem_sdiff.mp h).2 (mem_union_left _ ha)⟩ close
  omega


/-- Every pair of broken transition credits is counted at its own private
    double. The eight-center case needs a further count only for a closed owner. -/
theorem coverage (x : M.Vert) (A E : Finset M.Vert) (hx : M.IsUnitVert x)
    (hA : A.card = 3) (hD : ∀ w ∈ A, M.IsDoubleVert w)
    (hEC : E ⊆ M.centers) (hN : ∀ w ∈ A, NFinset M.Y w = insert x (A.erase w) ∪ E)
    (hE8 : 8 ≤ E.card)
    (hTwo : E.card = 8 → C.f x = 0 → (M.centers.filter (M.Y.Adj x)).card ≤ 2) :
    18 * C.deficit x ≤ (∑ z ∈ E, sides C A E z) + 2 * ∑ w ∈ A, broken C w := by
  have h := triangle_count C x A E hx hA hD hEC hN
  unfold TwoLayerCompletion.deficit
  by_cases h8 : E.card = 8
  · by_cases hf : C.f x = 0
    · have := closed_contacts C x A E hx hA hD hEC hN h8 hf (hTwo h8 hf)
      omega
    · omega
  · omega

lemma data_coverage (x : M.Vert) (A E : Finset M.Vert) (hx : M.IsUnitVert x)
    (hA : A.card = 3) (hEC : E ⊆ M.centers) (hE8 : 8 ≤ E.card)
    (hc : M.Y.IsClique (A : Set M.Vert))
    (hn : ∀ w ∈ A, ∀ v, M.Y.Adj w v → v ≠ x → v ∉ A → v ∈ E)
    (hd : ∀ w ∈ A, M.IsDoubleVert w ∧ M.IsPrivateTo w x ∧ ∀ z ∈ E, M.Y.Adj w z)
    (hTwo : E.card = 8 → C.f x = 0 → (M.centers.filter (M.Y.Adj x)).card ≤ 2) :
    18 * C.deficit x ≤ (∑ z ∈ E, sides C A E z) + 2 * ∑ w ∈ A, broken C w := by
  classical
  refine coverage C x A E hx hA (fun w hw => (hd w hw).1) hEC ?_ hE8 hTwo
  intro w hw
  ext v
  rw [NFinset,mem_neighborFinset,mem_union,mem_insert,mem_erase]
  constructor
  · intro h
    by_cases he : v = x
    · exact .inl (.inl he)
    by_cases ha : v ∈ A
    · exact .inl (.inr ⟨h.ne.symm,ha⟩)
    exact .inr (hn w hw v h he ha)
  · rintro ((rfl|⟨ne,h⟩)|h)
    · exact ((hd w hw).2.1 _ hx).mpr rfl
    · exact hc hw h ne.symm
    · exact (hd w hw).2.2 v h

end EarthMoon.TriangleSides
