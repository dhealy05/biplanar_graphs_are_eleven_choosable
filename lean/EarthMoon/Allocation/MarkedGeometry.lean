import EarthMoon.Allocation.IsolatedPrices

/-!
# Center contacts outside an opposite double triangle

If a private double has no spare third, the original spokes to exterior
doubles occur in runs of at most three. A break within such a run can
only occur at an isolated unit linking its two ends.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x y z a b c d r u v w t : M.Vert} {i ℓ : Fin 2} {K : Finset M.Vert}

def LinkedAt (M : LoadedMinFailure D) (x a b : M.Vert) :=
  M.Y.Adj a b ∨ ∃ y, M.IsUnitVert y ∧ y ≠ x ∧ M.Y.Adj a y ∧ M.Y.Adj b y

namespace MarkedGeometry

section Abstract

variable {α : Type*} [Fintype α] {R : Equiv.Perm α} {E H O : Finset α}

private noncomputable def advance (O : Finset α) (R : Equiv.Perm α) (a : α) :=
  if R a ∈ O then R a else R (R a)

omit [Fintype α] in
private lemma back {a : α} (ha : a ∈ O) :
    advance O R⁻¹ (advance O R a) = a := by
  unfold advance
  by_cases h : R a ∈ O <;> simp [h,ha]

private lemma whole (cyc : ∀ a ∈ O, ∀ b ∈ O, R.SameCycle a b)
    (S : Finset α) (sub : S ⊆ O) (ne : S.Nonempty)
    (closed : ∀ a ∈ S, advance O R a ∈ S) : O ⊆ S := by
  obtain ⟨a,ha⟩ := ne
  intro b hb
  obtain ⟨n,rfl⟩ := (cyc a (sub ha) b hb).exists_nat_pow_eq
  have visit (m : ℕ) : (R ^ m) a ∈ S ∨ (R ^ m) a ∉ O ∧ R ((R ^ m) a) ∈ S := by
    induction m with
    | zero => exact .inl ha
    | succ m ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      rcases ih with h|h
      · have k := closed _ h
        unfold advance at k
        split at k
        · exact .inl k
        · exact .inr ⟨by assumption,k⟩
      exact .inl h.2
  exact (visit n).resolve_right (fun h => h.1 hb)

private lemma run_bound [DecidableEq α] (cyc : ∀ a ∈ O, ∀ b ∈ O, R.SameCycle a b)
    (es : E ⊆ O) (hs : H ⊆ O)
    (f : ∀ a ∈ E, advance O R a ∈ E ∪ H)
    (b : ∀ a ∈ E, advance O R⁻¹ a ∈ E ∪ H)
    (short : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, ∀ d ∈ E,
      advance O R a = b → advance O R b = c → advance O R c = d → [a,b,c,d].Nodup → False) :
    (E.card ≤ 3 ∨ E.card ≤ 3 * H.card) ∧
    ((∃ a ∈ O, a ∉ E ∪ H) → E.card = 0 ∨ E.card + 3 ≤ 3 * H.card) := by
  let F := advance O R
  let T := (E.image F) \ E
  have st : T ⊆ H := by
    intro u hu
    obtain ⟨hu,m⟩ := mem_sdiff.mp hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact (mem_union.mp (f a ha)).resolve_left m
  have bound (U : Finset α) : (E.filter (fun a => F a ∈ U)).card ≤ U.card := by
    let L := E.filter (fun a => F a ∈ U)
    have inj : Set.InjOn F (L : Set α) := by
      intro a ha b hb eq
      exact (back (R := R) (es (mem_filter.mp ha).1)).symm.trans
        ((congrArg (advance O R⁻¹) eq).trans (back (es (mem_filter.mp hb).1)))
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_subset_iff.mpr (fun _ m => (mem_filter.mp m).2))
  have small : E.card ≤ 3 * T.card ∨ O.card ≤ 3 ∧ O ⊆ E := by
    let A := E.filter (fun a => F a ∈ T)
    let B := E.filter (fun a => F a ∈ A)
    let C := E.filter (fun a => F a ∈ B)
    by_cases sub : E ⊆ A ∪ B ∪ C
    · have ka : A.card ≤ T.card := bound _
      have kb : B.card ≤ A.card := bound _
      have kc : C.card ≤ B.card := bound _
      have := (card_le_card sub).trans (card_union_le ..)
      have := card_union_le A B
      exact .inl (by omega)
    right
    obtain ⟨a,ha,n⟩ := not_subset.mp sub
    simp only [mem_union,not_or] at n
    have hb : F a ∈ E := by_contra (fun u => n.1.1
      (mem_filter.mpr ⟨ha,mem_sdiff.mpr ⟨mem_image_of_mem _ ha,u⟩⟩))
    have hc : F (F a) ∈ E := by_contra (fun u => n.1.2
      (mem_filter.mpr ⟨ha,mem_filter.mpr ⟨hb,mem_sdiff.mpr ⟨mem_image_of_mem _ hb,u⟩⟩⟩))
    have hd : F (F (F a)) ∈ E := by_contra (fun u => n.2
      (mem_filter.mpr ⟨ha,mem_filter.mpr ⟨hb,mem_filter.mpr ⟨hc,
        mem_sdiff.mpr ⟨mem_image_of_mem _ hc,u⟩⟩⟩⟩))
    let U : Finset α := {a,F a,F (F a)}
    have su : U ⊆ E := by simp [U,insert_subset_iff,ha,hb,hc]
    have loop : F (F (F a)) ∈ U := by
      have e : ¬[a,F a,F (F a),F (F (F a))].Nodup := short _ ha _ hb _ hc _ hd rfl rfl rfl
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
        and_true] at e
      simp only [U,mem_insert,mem_singleton]
      grind
    have au := whole cyc U (su.trans es) (by simp [U]) (by
      intro u hu
      simp only [U,mem_insert,mem_singleton] at hu
      change F u ∈ U
      rcases hu with rfl|rfl|rfl <;> first | exact loop | simp [U])
    exact ⟨(card_le_card au).trans ((card_insert_le ..).trans (Nat.succ_le_succ
      (card_le_two ..))),au.trans su⟩
  have := card_le_card st
  constructor
  · have := card_le_card es
    omega
  rintro ⟨a,ho,na⟩
  by_cases e : E.Nonempty
  · right
    have l := small.resolve_right (fun h => na (mem_union_left _ (h.2 ho)))
    suffices T.card < H.card by omega
    by_contra! ge
    have eq := eq_of_subset_of_card_le st ge
    apply na
    refine whole (R := R⁻¹) (fun a ha b hb => (cyc a ha b hb).inv)
      (E ∪ H) (union_subset es hs) (e.mono subset_union_left) ?_ ho
    intro u hu
    rcases mem_union.mp hu with hu|hu
    · exact b _ hu
    rw [← eq] at hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_sdiff.mp hu).1
    exact mem_union_left _ (by unfold F; rw [back (es hv)]; exact hv)
  exact .inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp e))

end Abstract

structure Frame (P : PreliminaryClassification C) (x w : M.Vert) (ℓ : Fin 2)
    (K : Finset M.Vert) : Prop where
  s : Short P x
  link : IsFullDoubleTriangleLink C x ℓ K
  priv : ∀ a ∈ K, M.IsPrivateTo a x
  single : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ d, M.IsDoubleVert d → d ∉ K →
    M.Y.Adj a d → ¬ M.Y.Adj b d
  no4 : ∀ a b c d : M.Vert, [a,b,c,d].Nodup →
    (∀ v ∈ [a,b,c,d], M.IsDoubleVert v ∧ M.Y.Adj w v ∧ v ∉ K) →
    LinkedAt M x a b → LinkedAt M x b c → LinkedAt M x c d → False
  hw : w ∈ K
  none : ∀ i, w ∉ C.oppositeDoubles i (G C P i)

private lemma Frame.dw (h : Frame P x w ℓ K) : M.IsDoubleVert w :=
  (h.link.2.2.1 _ h.hw).1

private lemma Frame.sub (h : Frame P x w ℓ K) (a) (ha : a ∈ K) : DX M x a :=
  ⟨(h.link.2.2.1 a ha).1,C.subY _ ((h.link.2.1 a).mpr ha)⟩

private lemma Frame.noG (h : Frame P x w ℓ K) (i) : ∀ g ∈ G C P i, g.fst ≠ w := by
  intro g hg e
  obtain ⟨_,u,ht,pu⟩ := mem_filter.mp hg
  have ux := single_owner (mem_filter.mpr ⟨mem_univ _,h.s.iso.1⟩) (h.priv _ h.hw)
    (e ▸ pu : M.IsPrivateTo w u)
  exact h.s.tri (ux.symm ▸ ht)


private lemma src (C : TwoLayerCompletion M) (i) (d : (C.tri i).graph.Dart) :
    (C.facePerm i d).fst = d.snd := (C.tri i).map.rot_fst d.symm

private lemma ending (C : TwoLayerCompletion M) (i) (d : (C.tri i).graph.Dart) :
    (C.facePerm i (C.facePerm i d)).snd = d.fst := by
  rw [← src,show C.facePerm i (C.facePerm i (C.facePerm i d)) = d from (C.tri i).facePerm_cubed _]

private lemma forward_inverse {α : Type*} (R : Equiv.Perm α) (a : α) :
    R (R⁻¹ a) = a := R.apply_symm_apply _

private lemma inverse_forward {α : Type*} (R : Equiv.Perm α) (a : α) :
    R⁻¹ (R a) = a := R.symm_apply_apply _

private lemma rotate_inv (C : TwoLayerCompletion M) (i) (d : (C.tri i).graph.Dart) :
    (C.tri i).map.rot⁻¹ d = (C.facePerm i (C.facePerm i d)).symm := by
  apply (C.tri i).map.rot.injective
  rw [forward_inverse]
  exact ((C.tri i).facePerm_cubed d).symm

private lemma prev (C : TwoLayerCompletion M) (i) (d : (C.tri i).graph.Dart) :
    ((C.tri i).map.rot⁻¹ d).snd = (C.facePerm i d).snd := by
  rw [rotate_inv]
  exact src ..

private lemma fwd (C : TwoLayerCompletion M) (i) (d : (C.tri i).graph.Dart) :
    ((C.tri i).map.rot d).snd = (C.facePerm i d.symm).snd := rfl

private lemma ip (C : TwoLayerCompletion M) (i) (d : (C.tri i).graph.Dart) :
    ((C.tri i).map.rot⁻¹ d).fst = d.fst := by
  rw [rotate_inv]
  exact ending ..

private lemma iff_spoke {d : (C.tri i).graph.Dart} :
    d ∈ C.spokes i w ↔ d.fst = w ∧ (C.layerGraph i).Adj w d.snd := by
  rw [TwoLayerCompletion.spokes,mem_filter]
  simp [and_congr_right_iff]; rintro rfl; rfl

private lemma Frame.unit_corners (h : Frame P x w ℓ K) {d : (C.tri i).graph.Dart}
    (hd : d ∈ C.spokes i w) (u : M.IsUnitVert d.snd) :
    ((C.tri i).map.rot d ∈ C.spokes i w ∧ M.Y.Adj x ((C.tri i).map.rot d).snd) ∧
    ((C.tri i).map.rot⁻¹ d ∈ C.spokes i w ∧ M.Y.Adj x ((C.tri i).map.rot⁻¹ d).snd) := by
  obtain ⟨hw,wd⟩ := iff_spoke.mp hd
  have dx := (h.priv w h.hw _ u).mp (C.subY _ wd)
  have m : d.symm ∈ C.spokes i x := mem_filter.mpr ⟨mem_univ _,dx,show (C.layerGraph i).Adj d.snd d.fst by rw [hw]; exact wd.symm⟩
  have g := (mem_filter.mp (show d.symm ∈ C.corners i x from (C.fullOrder h.s.closed i).1.symm ▸ m)).2.2
  have n : C.facePerm i d ∈ C.spokes i x := (C.rotStep h.s.closed i _ m).1
  have k := (mem_filter.mp (show C.facePerm i d ∈ C.corners i x from
    (C.fullOrder h.s.closed i).1.symm ▸ n)).2.2
  have l := g.2.2
  have r := g.2.1
  have q := k.2.1
  rw [src,ending] at l q
  rw [src] at r
  rw [prev,fwd]
  refine ⟨⟨iff_spoke.mpr ⟨((C.tri i).map.rot_fst d).trans hw,?_⟩,?_⟩,
    ⟨iff_spoke.mpr ⟨(ip C i d).trans hw,?_⟩,(iff_spoke.mp n).2 |> C.subY i⟩⟩
  · rw [← hw]
    exact r
  · rw [← dx]
    exact C.subY _ l.symm
  · rw [prev,← hw]
    exact q.symm

private lemma Frame.bridge (h : Frame P x w ℓ K) {d : (C.tri i).graph.Dart}
    (hw : d.fst = w) (gap : d ∉ C.spokes i w)
    (e : M.IsDoubleVert ((C.tri i).map.rot⁻¹ d).snd ∨ M.IsDoubleVert ((C.tri i).map.rot d).snd ∨
      (C.tri i).map.rot⁻¹ d ∉ C.spokes i w ∨ (C.tri i).map.rot d ∉ C.spokes i w) :
    M.IsUnitVert d.snd ∧ M.Y.Adj d.snd ((C.tri i).map.rot⁻¹ d).snd ∧
      M.Y.Adj d.snd ((C.tri i).map.rot d).snd ∧ M.IsDoubleVert ((C.tri i).map.rot⁻¹ d).snd ∧
      M.IsDoubleVert ((C.tri i).map.rot d).snd := by
  have p : (C.tri i).map.rot⁻¹ d ∈ C.spokes i w → ¬ M.IsUnitVert ((C.tri i).map.rot⁻¹ d).snd := by
    intro a b
    have c := (h.unit_corners a b).1.1
    rw [forward_inverse] at c
    exact gap c
  have q : (C.tri i).map.rot d ∈ C.spokes i w → ¬ M.IsUnitVert ((C.tri i).map.rot d).snd := by
    intro a b
    have c := (h.unit_corners a b).2.1
    rw [inverse_forward] at c
    exact gap c
  simp only [iff_spoke,ip,(C.tri i).map.rot_fst,hw,true_and,prev,fwd] at p q e
  rw [prev,fwd]
  have step := C.spoke_gap i (G C P i) d
  rw [hw] at step
  have z : ¬(C.layerGraph i).Adj w d.snd := fun y => gap (iff_spoke.mpr ⟨hw,y⟩)
  obtain ⟨du,l,r,t⟩ := (step z h.dw (h.noG i) p q e).resolve_left (h.none i)
  exact ⟨du.1,C.subY _ l,C.subY _ r,t⟩


private def Indirect (M : LoadedMinFailure D) (a b : M.Vert) :=
  M.Y.Adj a b ∨ ∃ u, M.IsUnitVert u ∧ M.Y.Adj u a ∧ M.Y.Adj u b

private lemma Indirect.symm (h : Indirect M a b) : Indirect M b a := by
  rcases h with e|⟨u,k,p,q⟩
  · exact .inl e.symm
  exact .inr ⟨u,k,q,p⟩

private lemma Frame.next_link (h : Frame P x w ℓ K) {d : (C.tri i).graph.Dart}
    (hd : d ∈ C.spokes i w) (he : (C.tri i).map.rot d ∈ C.spokes i w)
    (a : M.IsDoubleVert d.snd) (b : M.IsDoubleVert ((C.tri i).map.rot d).snd) :
    Indirect M d.snd ((C.tri i).map.rot d).snd := by
  let r := C.facePerm i (C.facePerm i d.symm)
  have t : (C.facePerm i r).snd = w := (congrArg (fun e : (C.tri i).graph.Dart => e.snd)
    (show C.facePerm i r = d.symm from (C.tri i).facePerm_cubed d.symm)).trans (iff_spoke.mp hd).1
  have p : r.fst = ((C.tri i).map.rot d).snd := src C i _
  have q : r.snd = d.snd := ending C i _
  have apply_rim := C.rim_gap i (G C P i) r
  rw [t,p,q] at apply_rim
  by_cases e : (C.layerGraph i).Adj ((C.tri i).map.rot d).snd d.snd
  · exact .inl (C.subY i e.symm)
  obtain ⟨u,hu,k,l⟩ := (apply_rim e b a h.dw (h.noG i) (iff_spoke.mp he).2
    (iff_spoke.mp hd).2).resolve_left (h.none i)
  exact .inr ⟨u,hu.1,l,k⟩

private lemma Frame.outside (h : Frame P x w ℓ K)
    (da : M.IsDoubleVert a) (wa : M.Y.Adj w a) (na : a ∉ K) : ¬ M.Y.Adj x a :=
  fun xa => no_touch h.s.iso.1 h.link.1 h.sub h.link.2.2.2 ⟨da,xa⟩ na _ h.hw wa.symm

private lemma Frame.pass (h : Frame P x w ℓ K)
    (da : M.IsDoubleVert a) (wa : M.Y.Adj w a) (na : a ∉ K)
    (wb : M.Y.Adj w b) (_db : M.IsDoubleVert b) (e : Indirect M a b) :
    b ∉ K ∧ LinkedAt M x a b := by
  rcases e with ab|⟨u,hu,p,q⟩
  · exact ⟨fun k => h.single _ h.hw b k wb.ne a da na wa ab.symm,.inl ab⟩
  have ux : u ≠ x := fun k => h.outside da wa na (k ▸ p)
  exact ⟨fun k => ux ((h.priv b k _ hu).mp q.symm),.inr ⟨u,hu,ux,p.symm,q.symm⟩⟩


private noncomputable abbrev E (C : TwoLayerCompletion M) (K : Finset M.Vert) (w : M.Vert) (i : Fin 2) :=
  (C.spokes i w).filter (fun d => M.IsDoubleVert d.snd ∧ d.snd ∉ K)

private noncomputable abbrev H (C : TwoLayerCompletion M) (w : M.Vert) (i : Fin 2) :=
  (C.spokes i w).filter (fun d => M.IsCenterVert d.snd)

private lemma exterior {d : (C.tri i).graph.Dart} (hd : d ∈ E C K w i) :
    M.IsDoubleVert d.snd ∧ M.Y.Adj w d.snd ∧ d.snd ∉ K := by
  obtain ⟨hd,a,b⟩ := mem_filter.mp hd
  exact ⟨a,C.subY _ (iff_spoke.mp hd).2,b⟩

private lemma Frame.resolve (h : Frame P x w ℓ K) {d e : (C.tri i).graph.Dart}
    (hd : d ∈ E C K w i) (he : e ∈ C.spokes i w)
    (notu : M.IsUnitVert e.snd → M.Y.Adj x d.snd)
    (join : M.IsDoubleVert e.snd → Indirect M d.snd e.snd) :
    e ∈ E C K w i ∪ H C w i ∧ (e ∈ E C K w i → LinkedAt M x d.snd e.snd) := by
  obtain ⟨dd,wd,nd⟩ := exterior hd
  have nu : M.demand e.snd ≠ 1 := fun u => h.outside dd wd nd (notu u)
  by_cases de : M.demand e.snd = 2
  · obtain ⟨nk,l⟩ := h.pass dd wd nd (C.subY _ (iff_spoke.mp he).2) de (join de)
    exact ⟨mem_union_left _ (mem_filter.mpr ⟨he,de,nk⟩),fun _ => l⟩
  have lo := ((Owners.bounds M).2.2 e.snd).1
  exact ⟨mem_union_right _ (mem_filter.mpr ⟨he,show 3 ≤ M.demand e.snd by omega⟩),
    fun he => (de (exterior he).1).elim⟩

private lemma mismatch {a : M.Vert} (u : M.IsUnitVert a) (d : M.IsDoubleVert a) : False := by
  change M.demand a = 1 at u
  change M.demand a = 2 at d
  omega

private lemma Frame.forward (h : Frame P x w ℓ K) {d : (C.tri i).graph.Dart}
    (hd : d ∈ E C K w i) :
    let e := advance (C.spokes i w) (C.tri i).map.rot d
    e ∈ E C K w i ∪ H C w i ∧ (e ∈ E C K w i → LinkedAt M x d.snd e.snd) := by
  have m := (mem_filter.mp hd).1
  have dd := (exterior hd).1
  let R := (C.tri i).map.rot
  dsimp only [advance]
  split
  · next e =>
    refine h.resolve hd e ?_ (h.next_link m e dd)
    intro u
    have p := (h.unit_corners e u).2.2
    rwa [inverse_forward] at p
  next g =>
    have hw : (R d).fst = w := ((C.tri i).map.rot_fst d).trans (iff_spoke.mp m).1
    have br := h.bridge hw g (.inl (by rw [inverse_forward]; exact dd))
    rw [inverse_forward] at br
    have he : R (R d) ∈ C.spokes i w := by
      by_contra no
      have hi := h.bridge (((C.tri i).map.rot_fst (R d)).trans hw) no (.inr (.inr (.inl (by
        rw [inverse_forward]
        exact g))))
      exact mismatch hi.1 br.2.2.2.2
    exact h.resolve hd he (fun u => (mismatch u br.2.2.2.2).elim)
      (fun _ => .inr ⟨_,br.1,br.2.1,br.2.2.1⟩)

private lemma Frame.backward (h : Frame P x w ℓ K) {d : (C.tri i).graph.Dart}
    (hd : d ∈ E C K w i) :
    advance (C.spokes i w) (C.tri i).map.rot⁻¹ d ∈ E C K w i ∪ H C w i := by
  have m := (mem_filter.mp hd).1
  have dd := (exterior hd).1
  let R := (C.tri i).map.rot⁻¹
  unfold advance
  split
  · next e =>
    refine (h.resolve hd e ?_ ?_).1
    · intro u
      have p := (h.unit_corners e u).1.2
      rwa [forward_inverse] at p
    intro a
    have eq : (C.tri i).map.rot (R d) = d := forward_inverse _ _
    have e' : (C.tri i).map.rot (R d) ∈ C.spokes i w := by rw [eq]; exact m
    have p := h.next_link e e' a (by rw [eq]; exact dd)
    rw [eq] at p
    exact p.symm
  next g =>
    have hw : (R d).fst = w := (ip C i d).trans (iff_spoke.mp m).1
    have br := h.bridge hw g (.inr (.inl (by rw [forward_inverse]; exact dd)))
    rw [forward_inverse] at br
    have he : R (R d) ∈ C.spokes i w := by
      by_contra no
      have hi := h.bridge ((ip C i (R d)).trans hw) no (.inr (.inr (.inr (by
        rw [forward_inverse]
        exact g))))
      exact mismatch hi.1 br.2.2.2.1
    exact (h.resolve hd he (fun u => (mismatch u br.2.2.2.1).elim)
      (fun _ => .inr ⟨_,br.1,br.2.2.1,br.2.1⟩)).1


private lemma Frame.short (h : Frame P x w ℓ K) (i : Fin 2)
    (a) (ha : a ∈ E C K w i) (b) (hb : b ∈ E C K w i)
    (c) (hc : c ∈ E C K w i) (d) (hd : d ∈ E C K w i)
    (ab : advance (C.spokes i w) (C.tri i).map.rot a = b)
    (bc : advance (C.spokes i w) (C.tri i).map.rot b = c)
    (cd : advance (C.spokes i w) (C.tri i).map.rot c = d)
    (nd : [a,b,c,d].Nodup) : False := by
  have l {u v : (C.tri i).graph.Dart} (hu : u ∈ E C K w i) (hv : v ∈ E C K w i)
      (eq : advance (C.spokes i w) (C.tri i).map.rot u = v) :
      LinkedAt M x u.snd v.snd := by
    rw [← eq] at hv ⊢
    exact (h.forward hu).2 hv
  refine h.no4 a.snd b.snd c.snd d.snd ?_ ?_ (l ha hb ab) (l hb hc bc) (l hc hd cd)
  · have ne {u v : (C.tri i).graph.Dart} (hu : u ∈ E C K w i) (hv : v ∈ E C K w i)
        (uv : u ≠ v) : u.snd ≠ v.snd := fun e =>
      uv (Dart.ext _ _ (Prod.ext (((iff_spoke.mp (mem_filter.mp hu).1).1).trans
        (iff_spoke.mp (mem_filter.mp hv).1).1.symm) e))
    simp at nd
    simp [ne ha hb nd.1.1,ne ha hc nd.1.2.1,ne ha hd nd.1.2.2,
      ne hb hc nd.2.1.1,ne hb hd nd.2.1.2,ne hc hd nd.2.2]
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact exterior ha
    · exact exterior hb
    · exact exterior hc
    · exact exterior hd

lemma Frame.layer (h : Frame P x w ℓ K) (i : Fin 2) :
    let a := ((C.spokes i w).filter (fun d => M.IsDoubleVert d.snd ∧ d.snd ∉ K)).card
    let n := ((C.spokes i w).filter (fun d => M.IsCenterVert d.snd)).card
    (a ≤ 3 ∨ a ≤ 3 * n) ∧ (i = ℓ → a = 0 ∨ a + 3 ≤ 3 * n) := by
  have r := run_bound (R := (C.tri i).map.rot) (O := C.spokes i w)
    (E := E C K w i) (H := H C w i)
    (fun a ha b hb => (C.tri i).map.rot_single_cycle a b
      ((iff_spoke.mp ha).1.trans (iff_spoke.mp hb).1.symm))
    (filter_subset ..) (filter_subset ..) (fun _ hd => (h.forward hd).1)
    (fun _ hd => h.backward hd) (h.short i)
  refine ⟨r.1,fun eq => r.2 ?_⟩
  have we : (C.layerGraph i).Adj w x := eq.symm ▸ ((h.link.2.1 _).mpr h.hw).symm
  let d : (C.tri i).graph.Dart := ⟨(w,x),C.layer_le_tri _ we⟩
  refine ⟨d,iff_spoke.mpr ⟨rfl,we⟩,fun e => ?_⟩
  rcases mem_union.mp e with a|b
  · exact mismatch h.s.iso.1 (exterior a).1
  · have hi : 3 ≤ M.demand x := (mem_filter.mp b).2
    have lo : M.demand x = 1 := h.s.iso.1
    omega

end MarkedGeometry
end EarthMoon.OwnerAccounts
