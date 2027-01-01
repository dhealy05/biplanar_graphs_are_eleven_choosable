import EarthMoon.Regions.Base

/-!
# Insertion requests for the simultaneous schedule

The unit debits are counted at oriented spokes and opposite rims, following
the dart calculation in PreliminaryOwners. The pointwise budget here also
distinguishes the sectors at doubles and low centers.
-/

namespace EarthMoon
open SimpleGraph
attribute [local instance] Classical.propDecidable

namespace TwoLayerCompletion

open Finset
variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (C : TwoLayerCompletion M)

-- Local dart and degree identities as in the proof of unit_deficit_identity.
private lemma face_src (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ d).fst = d.snd :=
  (C.tri ℓ).map.rot_fst d.symm

private lemma face_cube (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    C.facePerm ℓ (C.facePerm ℓ (C.facePerm ℓ d)) = d :=
  (C.tri ℓ).facePerm_cubed d

private lemma face_end (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ (C.facePerm ℓ d)).snd = d.fst := by
  rw [← face_src, face_cube]

-- A two-cycle at a vertex would exhaust its rotation and force degree at most two.
private lemma no_swap {W : Type*} [Fintype W] (T : SphereTriangulation W)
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

private lemma opposite_ne (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.facePerm ℓ d).snd ≠ (C.facePerm ℓ d.symm).snd := by
  intro heq
  have hd : C.facePerm ℓ (C.facePerm ℓ d.symm) = (C.facePerm ℓ d).symm := by
    apply Dart.ext
    apply Prod.ext
    · exact (C.face_src ℓ _).trans heq.symm
    · exact (C.face_end ℓ _).trans (C.face_src ℓ d).symm
  apply no_swap (C.tri ℓ) d.symm (C.facePerm ℓ d) rfl
  have h := C.face_cube ℓ d.symm
  rw [hd] at h
  change (C.tri ℓ).map.rot (C.facePerm ℓ d).symm.symm = _ at h
  rwa [Dart.symm_symm] at h

private lemma mate_unique {x y z : M.Vert} (hx : M.IsUnitVert x)
    (hy : M.IsUnitVert y) (hz : M.IsUnitVert z) (hxy : M.Y.Adj x y)
    (hxz : M.Y.Adj x z) : y = z := by
  have h := (unit_sites_matching M).1 _ hx
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at h
  exact congrArg Subtype.val (h.elim ⟨_, hy, hxy⟩ ⟨_, hz, hxz⟩)

private def original (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) : Prop :=
  (C.layerGraph ℓ).Adj d.fst d.snd

private noncomputable def missing (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) : ℕ :=
  if C.original ℓ d then 0 else 1

private lemma handshake {W : Type*} [Fintype W] (G : SimpleGraph W) :
    ∑ v, deg G v = 2 * numEdges G := by
  simpa only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    edgeFinset_card] using G.sum_degrees_eq_twice_card_edges

private lemma edge_split (ℓ : Fin 2) :
    C.sigmaLayer ℓ + numEdges (C.layerGraph ℓ) = numEdges (C.tri ℓ).graph := by
  classical
  have h : C.addedEdges ℓ = (C.tri ℓ).graph.edgeFinset \ (C.layerGraph ℓ).edgeFinset := by
    ext e
    simp only [addedEdges, mem_filter, mem_univ, true_and, IsAddedEdge, mem_sdiff, mem_edgeFinset]
  unfold sigmaLayer numEdges
  rw [h, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    ← edgeFinset_card]
  exact card_sdiff_add_card_eq_card (edgeFinset_mono (C.layer_le_tri ℓ))

private lemma orig_count (ℓ : Fin 2) (x : M.Vert) :
    (∑ d : (C.tri ℓ).graph.Dart with d.fst = x, if C.original ℓ d then 1 else 0) =
      deg (C.layerGraph ℓ) x := by
  classical
  rw [← card_filter, deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree]
  apply card_bij (fun d _ => d.snd)
  · intro d hd
    obtain ⟨hd, ho⟩ := mem_filter.mp hd
    rw [mem_neighborFinset, ← (mem_filter.mp hd).2]
    exact ho
  · intro d hd e he h
    exact Dart.ext _ _ (Prod.ext
      (((mem_filter.mp (mem_filter.mp hd).1).2).trans (mem_filter.mp (mem_filter.mp he).1).2.symm) h)
  · intro y hy
    have ha := (mem_neighborFinset _ _ _).mp hy
    exact ⟨⟨(x, y), C.layer_le_tri ℓ ha⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, ha⟩, rfl⟩

private lemma missing_count (ℓ : Fin 2) :
    ∑ d, C.missing ℓ d = 2 * C.sigmaLayer ℓ := by
  have orig : (∑ d, if C.original ℓ d then 1 else 0) = 2 * numEdges (C.layerGraph ℓ) := by
    rw [← handshake, ← sum_fiberwise univ (fun d : (C.tri ℓ).graph.Dart => d.fst)]
    exact sum_congr rfl fun x _ => C.orig_count ℓ x
  have total : (∑ d, C.missing ℓ d) + (∑ d, if C.original ℓ d then 1 else 0) =
      2 * numEdges (C.tri ℓ).graph := by
    rw [← sum_add_distrib]
    have eq (d) : C.missing ℓ d + (if C.original ℓ d then 1 else 0) = 1 := by
      unfold missing
      split <;> rfl
    simp only [eq, sum_const, smul_eq_mul, mul_one, card_univ, dart_card_eq_twice_card_edges,
      edgeFinset_card, numEdges, Nat.card_eq_fintype_card]
  have := C.edge_split ℓ
  omega

private lemma layer_le (ℓ : Fin 2) : C.layerGraph ℓ ≤ M.Y := by
  rw [← C.layers_sup]
  fin_cases ℓ
  · exact le_sup_left
  · exact le_sup_right


variable (ℓ : Fin 2)

-- The two neighbors of an outgoing dart in its rotation.
private def prevSpoke (d : (C.tri ℓ).graph.Dart) :=
  (C.facePerm ℓ (C.facePerm ℓ d)).symm

private def nextSpoke (d : (C.tri ℓ).graph.Dart) := C.facePerm ℓ d.symm

@[simp] private lemma prev_src (d : (C.tri ℓ).graph.Dart) :
    (C.prevSpoke ℓ d).fst = d.fst := C.face_end ℓ d

@[simp] private lemma next_src (d : (C.tri ℓ).graph.Dart) :
    (C.nextSpoke ℓ d).fst = d.fst := C.face_src ℓ d.symm

private lemma prev_tgt (d : (C.tri ℓ).graph.Dart) :
    (C.prevSpoke ℓ d).snd = (C.facePerm ℓ d).snd := C.face_src ℓ _

@[simp] private lemma next_prev (d : (C.tri ℓ).graph.Dart) :
    C.nextSpoke ℓ (C.prevSpoke ℓ d) = d := by
  simp only [nextSpoke, prevSpoke, Dart.symm_symm, face_cube]

@[simp] private lemma prev_next (d : (C.tri ℓ).graph.Dart) :
    C.prevSpoke ℓ (C.nextSpoke ℓ d) = d := by
  simp only [nextSpoke, prevSpoke, face_cube, Dart.symm_symm]

private lemma orig_symm (d : (C.tri ℓ).graph.Dart) :
    C.original ℓ d.symm ↔ C.original ℓ d := adj_comm _ _ _

private lemma good_iff (d : (C.tri ℓ).graph.Dart) :
    C.IsWhollyOriginalDart ℓ d ↔
    C.original ℓ d ∧ C.original ℓ (C.facePerm ℓ d) ∧ C.original ℓ (C.prevSpoke ℓ d) :=
  and_congr_right fun _ => and_congr_right fun _ => (C.orig_symm ℓ _).symm

private lemma corner_link (d : (C.tri ℓ).graph.Dart) (h : C.IsWhollyOriginalDart ℓ d) :
    (C.origLink ℓ d.fst).Adj d.snd (C.prevSpoke ℓ d).snd := by
  rw [origLink, fromRel_adj]
  refine ⟨?_, Or.inl ⟨d, rfl, h, rfl, rfl⟩⟩
  rw [prev_tgt, ← C.face_src ℓ d]
  exact Dart.fst_ne_snd _

private lemma end_break (d : (C.tri ℓ).graph.Dart)
    (hd : deg (C.origLink ℓ d.fst) d.snd ≤ 1) :
    ¬ C.IsWhollyOriginalDart ℓ d ∨ ¬ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d) := by
  by_contra! h
  have h₁ := C.corner_link ℓ d h.1
  have h₂ := C.corner_link ℓ _ h.2
  rw [next_src, prev_next] at h₂
  rw [deg, Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hd
  have he : (C.prevSpoke ℓ d).snd = (C.nextSpoke ℓ d).snd :=
    congrArg Subtype.val (hd.elim ⟨_, h₁⟩ ⟨_, h₂.symm⟩)
  rw [prev_tgt] at he
  exact C.opposite_ne ℓ d he

private noncomputable def dartsAt (x : M.Vert) : Finset (C.tri ℓ).graph.Dart :=
  univ.filter (fun d => d.fst = x)

private lemma sum_next (x : M.Vert) (g : (C.tri ℓ).graph.Dart → ℕ) :
    ∑ d ∈ C.dartsAt ℓ x, g (C.nextSpoke ℓ d) = ∑ d ∈ C.dartsAt ℓ x, g d := by
  apply sum_bij' (fun d _ => C.nextSpoke ℓ d) (fun d _ => C.prevSpoke ℓ d)
  all_goals simp [dartsAt]

private lemma sum_prev (x : M.Vert) (g : (C.tri ℓ).graph.Dart → ℕ) :
    ∑ d ∈ C.dartsAt ℓ x, g (C.prevSpoke ℓ d) = ∑ d ∈ C.dartsAt ℓ x, g d := by
  simpa only [prev_next] using
    (C.sum_next ℓ x (fun d => g (C.prevSpoke ℓ d))).symm

private lemma broken_card (x : M.Vert) (b : Bool) :
    ((C.dartsAt ℓ x).filter fun d =>
      C.original ℓ d ∧ ¬ C.IsWhollyOriginalDart ℓ (if b then C.nextSpoke ℓ d else d)).card =
      C.fLayer ℓ x := by
  let p := fun d => C.IsWhollyOriginalDart ℓ (if b then C.nextSpoke ℓ d else d)
  have ho : ((C.dartsAt ℓ x).filter (C.original ℓ)).card = deg (C.layerGraph ℓ) x := by
    rw [card_filter]; exact C.orig_count ℓ x
  have hg : ((C.dartsAt ℓ x).filter p).card = C.whollyOriginalFacesAt ℓ x := by
    have h : ((C.dartsAt ℓ x).filter (C.IsWhollyOriginalDart ℓ)).card =
        C.whollyOriginalFacesAt ℓ x := by
      rw [dartsAt, filter_filter, whollyOriginalFacesAt, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    rw [← h, card_filter, card_filter]
    cases b
    · rfl
    · exact C.sum_next ℓ x (fun d => if C.IsWhollyOriginalDart ℓ d then 1 else 0)
  have hp (d) (h : p d) : C.original ℓ d := by
    unfold p at h
    split at h
    · simpa only [prev_next] using ((C.good_iff ℓ _).mp h).2.2
    · exact h.1
  have eq : ((C.dartsAt ℓ x).filter (C.original ℓ)).filter p =
      (C.dartsAt ℓ x).filter p := by
    ext d
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hp _ h.2⟩, h.2⟩⟩
  have h := card_filter_add_card_filter_not (s := (C.dartsAt ℓ x).filter (C.original ℓ)) p
  rw [eq, hg, ho, filter_filter] at h
  unfold fLayer
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact h)


private def supplement (x : M.Vert) : Prop := x ∈ C.setJ ∧ C.fLayer ℓ x = 1

private lemma at_iff (x : M.Vert) (d : (C.tri ℓ).graph.Dart) :
    d ∈ C.dartsAt ℓ x ↔ d.fst = x := by simp [dartsAt]

private lemma break_ends {x : M.Vert} (h : C.supplement ℓ x)
    (a b : (C.tri ℓ).graph.Dart) (ha : a.fst = x) (hb : b.fst = x)
    (ha₀ : C.original ℓ a) (hb₀ : C.original ℓ b)
    (ha₁ : ¬ C.IsWhollyOriginalDart ℓ a)
    (hb₁ : ¬ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ b))
    (hne : a.snd ≠ b.snd) :
    M.IsDoubleVert a.snd ∧ M.IsDoubleVert b.snd ∧
      ∀ y, M.IsUnitVert y → M.Y.Adj a.snd y → M.Y.Adj b.snd y → y = x := by
  obtain ⟨_, _, _, hf, i, v, w, hi, hv, hw, hvx, hwx, hvd, hwd, _, hlarge, hu⟩ :=
    mem_filter.mp h.1
  have hf' := h.2
  have : i = ℓ := by
    unfold f at hf
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      rcases (show ℓ = 0 ∨ ℓ = 1 by omega) with rfl|rfl <;> first | rfl | omega
  subst i
  have unique (k : Bool) (d e : (C.tri ℓ).graph.Dart)
      (hd : d.fst = x) (he : e.fst = x) (ho : C.original ℓ d) (hp : C.original ℓ e)
      (hd' : ¬ C.IsWhollyOriginalDart ℓ (if k then C.nextSpoke ℓ d else d))
      (he' : ¬ C.IsWhollyOriginalDart ℓ (if k then C.nextSpoke ℓ e else e)) : d = e :=
    card_le_one.mp (le_of_eq ((C.broken_card ℓ x k).trans hi)) d
      (mem_filter.mpr ⟨(C.at_iff ℓ _ _).mpr hd, ho, hd'⟩) e
      (mem_filter.mpr ⟨(C.at_iff ℓ _ _).mpr he, hp, he'⟩)
  have ends (z : M.Vert) (hz : (C.layerGraph ℓ).Adj x z)
      (hd : deg (C.origLink ℓ x) z ≤ 1) : z = a.snd ∨ z = b.snd := by
    let d : (C.tri ℓ).graph.Dart := ⟨(x, z), C.layer_le_tri ℓ hz⟩
    rcases C.end_break ℓ d hd with h₁|h₂
    · exact Or.inl (congrArg (fun t : (C.tri ℓ).graph.Dart => t.snd) (unique false d a rfl ha hz ha₀ h₁ ha₁))
    · exact Or.inr (congrArg (fun t : (C.tri ℓ).graph.Dart => t.snd) (unique true d b rfl hb hz hb₀ h₂ hb₁))
  have hvw : v ≠ w := by
    intro eq
    have hl : deg (C.layerGraph ℓ) x ≤ 1 := by
      by_contra! hn
      exact hlarge hn eq
    rw [deg, Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hl
    apply hne
    unfold original at ha₀ hb₀
    rw [ha] at ha₀
    rw [hb] at hb₀
    exact congrArg Subtype.val (hl.elim ⟨_, ha₀⟩ ⟨_, hb₀⟩)
  have hu' := hu.resolve_left hvw
  rcases ends v hvx hvd with rfl'|rfl' <;> rcases ends w hwx hwd with rfl''|rfl'' <;>
    subst v w
  · contradiction
  · exact ⟨hv, hw, hu'⟩
  · exact ⟨hw, hv, fun y hy e f => hu' y hy f e⟩
  · contradiction


private def request (d : (C.tri ℓ).graph.Dart) : Prop :=
  C.supplement ℓ d.fst ∧ ¬ C.original ℓ d ∧
    C.original ℓ (C.prevSpoke ℓ d) ∧ C.original ℓ (C.nextSpoke ℓ d)

private lemma req_ends {d : (C.tri ℓ).graph.Dart} (h : C.request ℓ d) :
    M.IsDoubleVert (C.prevSpoke ℓ d).snd ∧ M.IsDoubleVert (C.nextSpoke ℓ d).snd ∧
    ∀ y, M.IsUnitVert y → M.Y.Adj (C.prevSpoke ℓ d).snd y →
      M.Y.Adj (C.nextSpoke ℓ d).snd y → y = d.fst := by
  have hd : ¬ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d) := by
    intro hh
    exact h.2.1 (by simpa only [prev_next] using ((C.good_iff ℓ _).mp hh).2.2)
  have he : ¬ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ (C.prevSpoke ℓ d)) := by
    rw [next_prev]
    exact fun hh => h.2.1 hh.1
  have hn : (C.nextSpoke ℓ d).snd ≠ (C.prevSpoke ℓ d).snd := by
    rw [prev_tgt]
    exact (C.opposite_ne ℓ d).symm
  obtain ⟨a,b,c⟩ := C.break_ends ℓ h.1 _ _ (C.next_src ℓ d) (C.prev_src ℓ d)
    h.2.2.2 h.2.2.1 hd he hn
  exact ⟨b,a,fun y hy e f => c y hy f e⟩

private lemma incoming {d : (C.tri ℓ).graph.Dart} (hx : M.IsUnitVert d.fst)
    (h : C.request ℓ d.symm) :
    ¬ C.original ℓ d ∧ ¬ M.IsUnitVert (C.prevSpoke ℓ d).snd ∧
      ¬ M.IsUnitVert (C.nextSpoke ℓ d).snd ∧
      (¬ C.original ℓ (C.prevSpoke ℓ d) ∨ ¬ C.original ℓ (C.nextSpoke ℓ d)) := by
  obtain ⟨a,b,c⟩ := C.req_ends ℓ h
  have e : (C.prevSpoke ℓ d.symm).snd = (C.nextSpoke ℓ d).snd := C.prev_tgt ℓ _
  have f : (C.nextSpoke ℓ d.symm).snd = (C.prevSpoke ℓ d).snd := by
    rw [nextSpoke, Dart.symm_symm, prev_tgt]
  rw [e] at a c
  rw [f] at b c
  refine ⟨fun ho => h.2.1 ((C.orig_symm ℓ d).mpr ho), ?_, ?_, ?_⟩
  · unfold LoadedMinFailure.IsUnitVert
    unfold LoadedMinFailure.IsDoubleVert at b
    omega
  · unfold LoadedMinFailure.IsUnitVert
    unfold LoadedMinFailure.IsDoubleVert at a
    omega
  · by_contra! hg
    have hp := C.layer_le ℓ hg.1
    have hn := C.layer_le ℓ hg.2
    rw [prev_src] at hp
    rw [next_src] at hn
    exact d.fst_ne_snd (c _ hx hn.symm hp.symm)

private def bare (d : (C.tri ℓ).graph.Dart) : Prop :=
  M.IsUnitVert (C.facePerm ℓ d).snd ∧ ¬ C.original ℓ d ∧
    C.original ℓ (C.facePerm ℓ d) ∧ C.original ℓ (C.facePerm ℓ (C.facePerm ℓ d))

private lemma bare_adj {d : (C.tri ℓ).graph.Dart} (h : C.bare ℓ d) :
    M.Y.Adj (C.facePerm ℓ d).snd d.fst ∧ M.Y.Adj (C.facePerm ℓ d).snd d.snd := by
  have ha := C.layer_le ℓ h.2.2.1
  have hb := C.layer_le ℓ h.2.2.2
  rw [face_src] at ha
  rw [face_src, face_end] at hb
  exact ⟨hb,ha.symm⟩

private lemma bare_ends {d : (C.tri ℓ).graph.Dart} (h : C.bare ℓ d)
    (hs : C.supplement ℓ (C.facePerm ℓ d).snd) :
    ¬ M.IsUnitVert d.fst ∧ ¬ M.IsUnitVert d.snd ∧ ¬ C.bare ℓ d.symm ∧ M.IsDoubleVert d.fst ∧ M.IsDoubleVert d.snd := by
  let a := C.facePerm ℓ (C.facePerm ℓ d)
  have ha : a.fst = (C.facePerm ℓ d).snd := C.face_src ℓ _
  have hb : a.snd = d.fst := C.face_end ℓ d
  have he : C.facePerm ℓ a = d := C.face_cube ℓ d
  have hd : (C.prevSpoke ℓ a).snd = d.snd := by rw [prev_tgt, he]
  have ho : C.original ℓ (C.prevSpoke ℓ a) := by
    rw [prevSpoke, he, orig_symm]; exact h.2.2.1
  have hn : ¬ C.IsWhollyOriginalDart ℓ a := by
    rw [good_iff, he]; exact fun hh => h.2.1 hh.2.1
  have hne : a.snd ≠ (C.prevSpoke ℓ a).snd := by rw [hb, hd]; exact d.fst_ne_snd
  obtain ⟨u,v,w⟩ := C.break_ends ℓ hs a (C.prevSpoke ℓ a) ha
    ((C.prev_src ℓ _).trans ha) h.2.2.2 ho hn (by rwa [next_prev]) hne
  rw [hb] at u w
  rw [hd] at v w
  unfold LoadedMinFailure.IsDoubleVert at u v
  refine ⟨by unfold LoadedMinFailure.IsUnitVert; omega,
    by unfold LoadedMinFailure.IsUnitVert; omega, fun hr => ?_, u, v⟩
  have hadj := C.bare_adj ℓ hr
  exact C.opposite_ne ℓ d (w _ hr.1 hadj.2.symm hadj.1.symm).symm


-- An isolated added spoke between the two ends at a J-unit requests both
-- places. A double may carry the surcharge if it is a flank of an
-- incoming such spoke. The latter test leaves all center transitions free.
private def besideUnit (d : (C.tri ℓ).graph.Dart) : Prop :=
  (C.original ℓ (C.prevSpoke ℓ d) ∧ M.IsUnitVert (C.prevSpoke ℓ d).snd) ∨
  (C.original ℓ (C.nextSpoke ℓ d) ∧ M.IsUnitVert (C.nextSpoke ℓ d).snd)

private noncomputable def spoke (d : (C.tri ℓ).graph.Dart) : ℕ :=
  if C.original ℓ d then 0 else
  if M.IsUnitVert d.fst ∧ ¬ C.request ℓ d.symm then
    if C.supplement ℓ d.fst ∧ ((¬ M.IsUnitVert d.snd ∧ M.IsDoubleVert d.snd ∧
      C.besideUnit ℓ d.symm) ∨ C.request ℓ d) then 2 else 1
  else 0

private noncomputable def rim (d : (C.tri ℓ).graph.Dart) : ℕ :=
  if C.bare ℓ d then if C.supplement ℓ (C.facePerm ℓ d).snd then 2 else 1 else 0

private lemma supp_info {x : M.Vert} (h : C.supplement ℓ x) : M.IsIsolatedUnit x :=
  (mem_filter.mp h.1).2.2.1

private lemma spoke_le (d : (C.tri ℓ).graph.Dart) :
    C.spoke ℓ d + C.spoke ℓ d.symm ≤ 2 := by
  have h (e : (C.tri ℓ).graph.Dart) (he : 1 < C.spoke ℓ e) :
      C.spoke ℓ e = 2 ∧ C.spoke ℓ e.symm = 0 := by
    unfold spoke at he ⊢
    rw [Dart.symm_symm, show e.symm.fst = e.snd from rfl]
    split_ifs at he ⊢ <;> first | omega | grind
  by_cases hd : 1 < C.spoke ℓ d
  · rw [(h _ hd).1, (h _ hd).2]
  by_cases he : 1 < C.spoke ℓ d.symm
  · have he' := h _ he
    rw [Dart.symm_symm] at he'
    omega
  omega

private lemma bare_bound (d : (C.tri ℓ).graph.Dart) (h : C.bare ℓ d) :
    C.spoke ℓ d + C.rim ℓ d + (C.spoke ℓ d.symm + C.rim ℓ d.symm) ≤ 2 := by
  obtain ⟨a,b⟩ := C.bare_adj ℓ h
  have hh (e : (C.tri ℓ).graph.Dart) (ho : M.Y.Adj (C.facePerm ℓ d).snd e.fst) :
      C.spoke ℓ e ≤ if M.IsUnitVert e.fst then 1 else 0 := by
    have hn : ¬ C.supplement ℓ e.fst := fun hs => (C.supp_info ℓ hs).2 _ h.1 ho.symm
    unfold spoke
    split_ifs <;> grind
  have h₁ := hh d a
  have h₂ : C.spoke ℓ d.symm ≤ if M.IsUnitVert d.snd then 1 else 0 := hh d.symm b
  have h₃ : ¬ (M.IsUnitVert d.fst ∧ M.IsUnitVert d.snd) :=
    fun hh => d.fst_ne_snd (mate_unique h.1 hh.1 hh.2 a b)
  by_cases hr : C.bare ℓ d.symm
  · obtain ⟨a',b'⟩ := C.bare_adj ℓ hr
    have hu : ¬ M.IsUnitVert d.fst :=
      fun hu => C.opposite_ne ℓ d (mate_unique hu h.1 hr.1 a.symm b'.symm)
    have hv : ¬ M.IsUnitVert d.snd :=
      fun hv => C.opposite_ne ℓ d (mate_unique hv h.1 hr.1 b.symm a'.symm)
    have hs : ¬ C.supplement ℓ (C.facePerm ℓ d).snd :=
      fun hs => (C.bare_ends ℓ h hs).2.2.1 hr
    have ht : ¬ C.supplement ℓ (C.facePerm ℓ d.symm).snd := by
      intro ht
      exact (C.bare_ends ℓ hr ht).2.2.1 (by rwa [Dart.symm_symm])
    simp only [rim, h, hr, hs, ht, hu, hv, ↓reduceIte] at h₁ h₂ ⊢
    omega
  · have he := C.bare_ends ℓ h
    simp only [rim, h, hr, ↓reduceIte]
    split_ifs at h₁ h₂ ⊢ <;> grind

private lemma pair_bound (d : (C.tri ℓ).graph.Dart) :
    C.spoke ℓ d + C.rim ℓ d + (C.spoke ℓ d.symm + C.rim ℓ d.symm) ≤ 2 * C.missing ℓ d := by
  by_cases ho : C.original ℓ d
  · have h : ¬ C.bare ℓ d := fun hh => hh.2.1 ho
    have h' : ¬ C.bare ℓ d.symm := fun hh => hh.2.1 ((C.orig_symm ℓ _).mpr ho)
    simp [spoke, rim, h, h', orig_symm, ho]
  simp only [missing, ho, ↓reduceIte, mul_one]
  by_cases h : C.bare ℓ d
  · exact C.bare_bound ℓ d h
  by_cases h' : C.bare ℓ d.symm
  · rw [add_comm]
    simpa only [Dart.symm_symm] using C.bare_bound ℓ d.symm h'
  simpa [rim, h, h'] using C.spoke_le ℓ d

private noncomputable def cost (d : (C.tri ℓ).graph.Dart) : ℕ :=
  C.spoke ℓ d + C.rim ℓ (C.facePerm ℓ d)

private noncomputable def debit (d : (C.tri ℓ).graph.Dart) : ℕ :=
  if C.original ℓ d ∧ ¬ C.IsWhollyOriginalDart ℓ d then 1 else 0

-- Shift a request to the preceding corner if that corner has two added spokes.
private noncomputable def shift (d : (C.tri ℓ).graph.Dart) : ℕ :=
  if C.request ℓ d.symm ∧ ¬ C.original ℓ (C.prevSpoke ℓ d) then 1 else 0

private lemma bare_of_break (d : (C.tri ℓ).graph.Dart) (hx : M.IsUnitVert d.fst)
    (h : C.original ℓ d ∧ ¬ C.IsWhollyOriginalDart ℓ d)
    (hp : C.original ℓ (C.prevSpoke ℓ d)) : C.bare ℓ (C.facePerm ℓ d) := by
  unfold bare
  rw [face_end, face_cube]
  exact ⟨hx, fun ho => h.2 ((C.good_iff ℓ d).mpr ⟨h.1,ho,hp⟩),
    (C.orig_symm ℓ _).mp hp, h.1⟩

private lemma req_unit {d : (C.tri ℓ).graph.Dart} (h : C.request ℓ d.symm) :
    M.IsUnitVert d.snd := (C.supp_info ℓ h.1).1

private lemma corner_debit (d : (C.tri ℓ).graph.Dart) (hx : M.IsUnitVert d.fst) :
    C.debit ℓ d + C.shift ℓ d ≤
      C.spoke ℓ (C.prevSpoke ℓ d) + C.rim ℓ (C.facePerm ℓ d) + C.shift ℓ (C.prevSpoke ℓ d) := by
  have hx' : M.IsUnitVert (C.prevSpoke ℓ d).fst := by rwa [prev_src]
  by_cases hp : C.original ℓ (C.prevSpoke ℓ d)
  · simp only [shift, hp, not_true_eq_false, and_false, ↓reduceIte, add_zero, debit]
    split
    · next h =>
      rw [rim, ite_eq_left (C.bare_of_break ℓ d hx h hp)]
      split <;> omega
    · omega
  by_cases hr : C.request ℓ (C.prevSpoke ℓ d).symm
  · have hi := C.incoming ℓ hx' hr
    rw [next_prev] at hi
    have hn : ¬ C.request ℓ d.symm := fun h => hi.2.2.1 (C.req_unit ℓ h)
    simp only [debit, shift, hn, false_and, hr, true_and, ↓reduceIte, add_zero]
    split
    · next h =>
      rw [ite_eq_left (hi.2.2.2.resolve_right (not_not.mpr h.1))]
      omega
    · omega
  · have hs : 1 ≤ C.spoke ℓ (C.prevSpoke ℓ d) := by
      simp only [spoke, hp, hr, hx', not_false_eq_true, and_self, ↓reduceIte]
      split <;> omega
    by_cases ht : C.request ℓ d.symm
    · simp only [debit, shift, (C.incoming ℓ hx ht).1, false_and, ↓reduceIte, zero_add]
      split <;> omega
    · simp only [debit, shift, ht, false_and, ↓reduceIte, add_zero]
      split <;> omega

private lemma debit_bound (x : M.Vert) (hx : M.IsUnitVert x) :
    C.fLayer ℓ x ≤ ∑ d ∈ C.dartsAt ℓ x, C.cost ℓ d := by
  have h := sum_le_sum (s := C.dartsAt ℓ x) fun d hd =>
    C.corner_debit ℓ d (by rwa [(C.at_iff ℓ x d).mp hd])
  simp only [sum_add_distrib, C.sum_prev ℓ x (C.spoke ℓ), C.sum_prev ℓ x (C.shift ℓ)] at h
  have hd : ∑ d ∈ C.dartsAt ℓ x, C.debit ℓ d = C.fLayer ℓ x := by
    rw [← C.broken_card ℓ x false, card_filter]
    rfl
  rw [hd] at h
  unfold cost
  rw [sum_add_distrib]
  omega

private lemma empty_bound (x : M.Vert) (hx : M.IsUnitVert x) (he : deg (C.layerGraph ℓ) x = 0) :
    2 ≤ ∑ d ∈ C.dartsAt ℓ x, C.cost ℓ d := by
  have hm := (exists_sphereTriangulation_completion.1 (C.tri ℓ)).2.2.1 x
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    ← dart_fst_fiber_card_eq_degree] at hm
  change 3 ≤ (C.dartsAt ℓ x).card at hm
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    degree_eq_zero_iff_notMem_support] at he
  have pay (e : (C.tri ℓ).graph.Dart) (ha : e.fst = x) (hr : ¬ C.request ℓ e.symm) :
      1 ≤ C.spoke ℓ e := by
    have hn : ¬ C.original ℓ e := fun ho => he ⟨e.snd, ha ▸ (show (C.layerGraph ℓ).Adj e.fst e.snd from ho)⟩
    simp only [spoke, hn, ha, hx, hr, not_false_eq_true, and_self, ↓reduceIte]
    split <;> omega
  have hc (d : (C.tri ℓ).graph.Dart) (hd : d ∈ C.dartsAt ℓ x) :
      1 ≤ C.spoke ℓ d + C.spoke ℓ (C.prevSpoke ℓ d) := by
    have ha := (C.at_iff ℓ x d).mp hd
    by_cases hr : C.request ℓ d.symm
    · have hn := (C.incoming ℓ (show M.IsUnitVert d.fst by rwa [ha]) hr).2.1
      have := pay _ ((C.prev_src ℓ d).trans ha) (fun h => hn (C.req_unit ℓ h))
      omega
    · have := pay d ha hr
      omega
  have h := sum_le_sum hc
  rw [sum_const, smul_eq_mul, mul_one, sum_add_distrib, C.sum_prev ℓ x (C.spoke ℓ)] at h
  unfold cost
  rw [sum_add_distrib]
  omega


private lemma supplement_bound (x : M.Vert) (hs : C.supplement ℓ x) :
    2 ≤ ∑ d ∈ C.dartsAt ℓ x, C.cost ℓ d := by
  classical
  have hx := (C.supp_info ℓ hs).1
  have two (d : (C.tri ℓ).graph.Dart) (ha : d.fst = x) (hn : ¬ C.original ℓ d)
      (hr : ¬ C.request ℓ d.symm) (hh : (¬ M.IsUnitVert d.snd ∧ M.IsDoubleVert d.snd ∧
      C.besideUnit ℓ d.symm) ∨ C.request ℓ d) :
      2 ≤ ∑ e ∈ C.dartsAt ℓ x, C.cost ℓ e := by
    have ht : C.supplement ℓ d.fst := by rwa [ha]
    have hu : M.IsUnitVert d.fst := by rwa [ha]
    refine le_trans ?_ (single_le_sum (f := C.cost ℓ) (fun _ _ => Nat.zero_le _)
      ((C.at_iff ℓ _ _).mpr ha))
    simp [cost, spoke, hn, hu, hr, ht, hh]
  by_cases recv : ∃ d : (C.tri ℓ).graph.Dart, d.fst = x ∧ C.request ℓ d.symm
  · obtain ⟨d, hd, hr⟩ := recv
    obtain ⟨_, hp, hq, ha|ha⟩ := C.incoming ℓ (show M.IsUnitVert d.fst by rwa [hd]) hr
    · have he := (C.req_ends ℓ hr).2.1
      rw [nextSpoke, Dart.symm_symm, ← C.prev_tgt ℓ d] at he
      exact two _ ((C.prev_src ℓ d).trans hd) ha (fun h => hp (C.req_unit ℓ h)) (.inl ⟨hp,he,.inl (by
        have h : C.original ℓ (C.facePerm ℓ d) := by
          have h := hr.2.2.2
          rwa [nextSpoke,Dart.symm_symm] at h
        rw [prevSpoke, prevSpoke, Dart.symm_symm, face_cube, orig_symm]
        exact ⟨h, by change M.IsUnitVert (C.facePerm ℓ d).fst; rw [face_src]; exact C.req_unit ℓ hr⟩)⟩)
    · have he := (C.req_ends ℓ hr).1
      rw [prev_tgt] at he
      exact two _ ((C.next_src ℓ d).trans hd) ha (fun h => hq (C.req_unit ℓ h)) (.inl ⟨hq,he,.inr (by
        have h := hr.2.2.1
        rw [nextSpoke,nextSpoke,Dart.symm_symm]
        exact ⟨(C.orig_symm ℓ _).mp h, by rw [face_end]; exact C.req_unit ℓ hr⟩)⟩)
  push Not at recv
  have one (d : (C.tri ℓ).graph.Dart) (ha : d.fst = x) (hn : ¬ C.original ℓ d) :
      1 ≤ C.cost ℓ d := by
    simp only [cost, spoke, hn, ha, hx, recv d ha, not_false_eq_true, and_self, ↓reduceIte]
    split <;> omega
  have hc := (C.broken_card ℓ x false).trans hs.2
  obtain ⟨d, hd⟩ := card_pos.mp (lt_of_lt_of_eq Nat.zero_lt_one hc.symm)
  obtain ⟨hd,hb⟩ := mem_filter.mp hd
  have ha := (C.at_iff ℓ _ _).mp hd
  by_cases hp : C.original ℓ (C.prevSpoke ℓ d)
  · have hu : M.IsUnitVert d.fst := by rwa [ha]
    have hh := C.bare_of_break ℓ d hu hb hp
    refine le_trans ?_ (single_le_sum (f := C.cost ℓ) (fun _ _ => Nat.zero_le _) hd)
    simp only [cost, rim, hh, face_end, ha, hs, ↓reduceIte]
    omega
  let p := C.prevSpoke ℓ d
  have hpa : p.fst = x := (C.prev_src ℓ _).trans ha
  by_cases hq : C.original ℓ (C.prevSpoke ℓ p)
  · have hn : C.original ℓ (C.nextSpoke ℓ p) := by
      unfold p
      rw [next_prev]
      exact hb.1
    exact two p hpa hp (recv p hpa) (.inr ⟨by rwa [hpa], hp, hq, hn⟩)
  have hqa := (C.prev_src ℓ p).trans hpa
  have hne : p ≠ C.prevSpoke ℓ p := by
    intro he
    have hh : p = d := by
      calc
        p = C.nextSpoke ℓ p := ((C.next_prev ℓ p).symm.trans (congrArg (C.nextSpoke ℓ) he.symm))
        _ = d := C.next_prev ℓ d
    exact hp (show C.original ℓ p by rw [hh]; exact hb.1)
  have sub : ({p, C.prevSpoke ℓ p} : Finset _) ⊆ C.dartsAt ℓ x := by
    simp [insert_subset_iff, at_iff, hpa]
  have ht := sum_le_sum_of_subset_of_nonneg sub (f := C.cost ℓ) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hne] at ht
  have h₁ := one p hpa hp
  have h₂ := one _ hqa hq
  omega


private noncomputable def supplements (x : M.Vert) : ℕ :=
  (if deg (C.layerGraph ℓ) x = 0 then 2 else 0) + (if C.supplement ℓ x then 1 else 0)

-- Unspent places are counted once in each orientation. A center can
-- detect one either on an incident edge or across its opposite rim.
private noncomputable def free (d : (C.tri ℓ).graph.Dart) : ℕ :=
  2 * C.missing ℓ d - (C.spoke ℓ d + C.rim ℓ d + (C.spoke ℓ d.symm + C.rim ℓ d.symm))

private lemma layer_spare :
    (∑ d, C.free ℓ d) +
      2 * ∑ x ∈ M.units, (C.fLayer ℓ x + C.supplements ℓ x) ≤ 4 * C.sigmaLayer ℓ := by
  have hu : ∑ x ∈ M.units, (C.fLayer ℓ x + C.supplements ℓ x) ≤ ∑ d, C.cost ℓ d := by
    have hb (x : M.Vert) (hx : x ∈ M.units) :
        C.fLayer ℓ x + C.supplements ℓ x ≤ ∑ d ∈ C.dartsAt ℓ x, C.cost ℓ d := by
      have h : M.IsUnitVert x := (mem_filter.mp hx).2
      by_cases he : deg (C.layerGraph ℓ) x = 0
      · have hf : C.fLayer ℓ x = 0 := by simp [fLayer, he]
        have hn : ¬ C.supplement ℓ x := fun hs => by have := hs.2; omega
        simpa [hf, supplements, he, hn] using C.empty_bound ℓ x h he
      by_cases hs : C.supplement ℓ x
      · simpa [supplements, he, hs, hs.2] using C.supplement_bound ℓ x hs
      · simpa [supplements, he, hs] using C.debit_bound ℓ x h
    refine (sum_le_sum hb).trans ?_
    refine le_trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) ?_
    unfold dartsAt
    rw [sum_fiberwise]
  let g := fun d => C.spoke ℓ d + C.rim ℓ d
  have he : ∑ d, (C.free ℓ d + (g d + g ((dartSymmEquiv (C.tri ℓ).graph) d))) =
      ∑ d, 2 * C.missing ℓ d :=
    sum_congr rfl fun d _ => Nat.sub_add_cancel (C.pair_bound ℓ d)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp, ← mul_sum, missing_count] at he
  have hg : ∑ d, C.cost ℓ d = ∑ d, g d := by
    unfold cost g
    rw [sum_add_distrib, Equiv.sum_comp, sum_add_distrib]
  omega

private noncomputable def places (S : Finset (Sym2 M.Vert)) :=
  univ.filter (fun d : (C.tri ℓ).graph.Dart => d.edge ∈ S)

private lemma count_places {S : Finset (Sym2 M.Vert)} (hs : S ⊆ C.addedEdges ℓ) :
    (places C ℓ S).card = 2 * S.card := by
  classical
  rw [card_eq_sum_card_fiberwise (s := places C ℓ S) (f := Dart.edge) (t := S)
    (fun d hd => (mem_filter.mp hd).2),mul_comm,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro e he
  rw [← (C.tri ℓ).graph.dart_edge_fiber_card e (mem_filter.mp (hs he)).2.1]
  congr 1
  ext d
  simp [places]
  grind

private noncomputable def emptyReqs :=
  univ.filter (fun p : M.Vert × Bool => M.IsUnitVert p.1 ∧ deg (C.layerGraph ℓ) p.1 = 0)

private lemma count_empty : (emptyReqs C ℓ).card =
    2 * (M.units.filter (fun x => deg (C.layerGraph ℓ) x = 0)).card := by
  classical
  have he : emptyReqs C ℓ =
      (M.units.filter (fun x => deg (C.layerGraph ℓ) x = 0)) ×ˢ (univ : Finset Bool) := by
    ext p
    simp [emptyReqs,LoadedMinFailure.units]
  simp [he,mul_comm]

private lemma emptySlots :
    ∃ f : (M.Vert × Bool) → (C.tri ℓ).graph.Dart, Function.Injective f ∧
    ∀ p ∈ emptyReqs C ℓ, (f p).edge ∈ C.addedEdges ℓ ∧ p.1 ∈ (f p).edge := by
  classical
  let G := (C.tri ℓ).graph
  have emb (x : M.Vert) : Nonempty (Bool ↪ G.neighborSet x) := by
    apply Function.Embedding.nonempty_of_card_le
    have h : 3 ≤ deg G x := (exists_sphereTriangulation_completion.1 (C.tri ℓ)).2.2.1 x
    rw [deg,Nat.card_eq_fintype_card] at h
    simp only [Fintype.card_bool]
    omega
  let e := fun x => Classical.choice (emb x)
  let f := fun p : M.Vert × Bool => (⟨(p.1,(e p.1 p.2).val),(e p.1 p.2).property⟩ : G.Dart)
  refine ⟨f,?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    have eq : i = j := congrArg (fun d : G.Dart => d.fst) h
    subst j
    have eq : a = b := (e i).injective (Subtype.ext (congrArg (fun d : G.Dart => d.snd) h))
    rw [eq]
  · intro p hp
    have hn := (mem_filter.mp hp).2.2
    have nd : ¬(C.layerGraph ℓ).Adj p.1 (f p).snd := by
      intro ha
      rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
        degree_eq_zero_iff_notMem_support] at hn
      exact hn ⟨_, ha⟩
    refine ⟨mem_filter.mpr ⟨mem_univ _,(f p).adj,nd⟩,?_⟩
    exact Sym2.mem_mk_left _ _


/-- Integral places remaining in one layer after all path debits, empty
    unit orders and isolated double-end supplements have been charged. -/
noncomputable def layerReserve : ℕ :=
  2 * C.sigmaLayer ℓ - ∑ x ∈ M.units, (C.fLayer ℓ x + C.supplements ℓ x)

private noncomputable def pathReqs : Finset (C.tri ℓ).graph.Dart :=
  univ.filter fun d => d.fst ∈ M.units ∧ C.original ℓ d ∧ ¬ C.IsWhollyOriginalDart ℓ d

private lemma count_paths : (C.pathReqs ℓ).card = ∑ x ∈ M.units, C.fLayer ℓ x := by
  rw [card_eq_sum_card_fiberwise (s := C.pathReqs ℓ) (f := fun d : (C.tri ℓ).graph.Dart => d.fst) (t := M.units)
    (fun d hd => (mem_filter.mp hd).2.1)]
  apply sum_congr rfl
  intro x hx
  rw [← C.broken_card ℓ x false]
  congr 1
  ext d
  simp only [pathReqs, mem_filter, mem_univ, true_and, at_iff, Bool.false_eq_true,
    ↓reduceIte]
  grind

private lemma layerReserve_sum :
    C.layerReserve ℓ + (C.pathReqs ℓ).card + (C.emptyReqs ℓ).card +
      (C.setJ.filter (fun x => C.fLayer ℓ x = 1)).card = 2 * (C.addedEdges ℓ).card := by
  have hj : C.setJ.filter (fun x => C.fLayer ℓ x = 1) = M.units.filter (C.supplement ℓ) := by
    ext x
    simp only [mem_filter, supplement]
    exact ⟨fun h => ⟨(mem_filter.mp h.1).1,h⟩, And.right⟩
  have sum : ∑ x ∈ M.units, C.supplements ℓ x =
      (C.emptyReqs ℓ).card + (M.units.filter (C.supplement ℓ)).card := by
    rw [count_empty,card_filter,card_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold supplements
    split <;> simp
  have h := C.layer_spare ℓ
  rw [layerReserve, count_paths, hj]
  simp only [sum_add_distrib, sum, sigmaLayer] at h ⊢
  omega

-- Reserve the two places of each empty order first. Remaining bookings use
-- distinct free darts, so every cut has enough places for its trapped requests.
private lemma reserveSlots {α : Type*} (H : Finset α) (hk : H.card ≤ C.layerReserve ℓ) :
    ∃ b : α → Sym2 M.Vert, (∀ x ∈ H, b x ∈ C.addedEdges ℓ) ∧
      ∀ S ⊆ C.addedEdges ℓ,
        ((emptyReqs C ℓ).filter (fun p => (C.addedEdges ℓ).filter (fun e => p.1 ∈ e) ⊆ S)).card +
          (H.filter (fun x => b x ∈ S)).card ≤ 2 * S.card := by
  classical
  obtain ⟨f,hf,hp⟩ := emptySlots C ℓ
  let A := places C ℓ (C.addedEdges ℓ)
  let E := (emptyReqs C ℓ).image f
  have sub : E ⊆ A := by
    intro d hd
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨mem_univ _,(hp _ hp').1⟩
  have le : Fintype.card H ≤ Fintype.card ↥(A \ E) := by
    rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset sub]
    have ca : A.card = 2 * (C.addedEdges ℓ).card := count_places C ℓ (Subset.refl _)
    have ce : E.card = (emptyReqs C ℓ).card := card_image_of_injective _ hf
    have := C.layerReserve_sum ℓ
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le le
  obtain ⟨defaultD⟩ : Nonempty (C.tri ℓ).graph.Dart := by
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < M.verts.card by have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1; omega)
    exact ⟨f (⟨x,by assumption⟩,true)⟩
  let g := fun x => if h : x ∈ H then (j ⟨x,h⟩).val else defaultD
  have hg (x) (hx : x ∈ H) : g x ∈ A ∧ g x ∉ E := by
    simp only [g,dite_eq_left hx]
    exact mem_sdiff.mp (j ⟨x,hx⟩).property
  have inj : Set.InjOn g (H : Set α) := by
    intro x hx y hy he
    simp only [g,dite_eq_left (show x ∈ H from hx),dite_eq_left (show y ∈ H from hy)] at he
    exact congrArg Subtype.val (j.injective (Subtype.ext he))
  refine ⟨fun x => (g x).edge,fun x hx => (mem_filter.mp (hg _ hx).1).2,?_⟩
  intro S hs
  let R := (emptyReqs C ℓ).filter (fun p => (C.addedEdges ℓ).filter (fun e => p.1 ∈ e) ⊆ S)
  let B := H.filter (fun x => (g x).edge ∈ S)
  have dis : Disjoint (R.image f) (B.image g) := by
    apply Finset.disjoint_left.mpr
    intro d hd he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (hg _ (mem_filter.mp hx).1).2 (image_subset_image (filter_subset _ _) hd)
  have sub' : R.image f ∪ B.image g ⊆ places C ℓ S := by
    intro d hd
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hd with hr|hb
    · obtain ⟨p,hrp,rfl⟩ := mem_image.mp hr
      obtain ⟨he,h⟩ := mem_filter.mp hrp
      exact h (mem_filter.mpr (hp _ he))
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp hx).2
  have h := card_le_card sub'
  rw [count_places C ℓ hs,card_union_of_disjoint dis,card_image_of_injective _ hf,
    card_image_of_injOn (inj.mono (show (B : Set α) ⊆ H from fun _ h => (mem_filter.mp h).1))] at h
  exact h

/-- Place additional families within the layer reserve. The two
    singleton-list families use distinct darts away from the two
    earmarked places for every empty order. Path, supplement, low-sector
    and third requests have access to the full layer, so on a proper cut
    only the singleton lists and the empty-order stars can be trapped. -/
theorem layerRequests (H : Finset M.Vert) (G : Finset (C.tri ℓ).graph.Dart)
    (W : Finset M.Vert) (Q : Finset (C.tri ℓ).graph.Dart)
    (hH : ∀ x ∈ H, M.IsIsolatedUnit x)
    (hG : ∀ d ∈ G, M.IsDoubleVert d.fst)
    (hW : ∀ w ∈ W, M.IsDoubleVert w ∧ ∀ d ∈ G, d.fst ≠ w)
    (hQ : ∀ d ∈ Q, M.IsLowCenter d.fst)
    (cap : H.card + G.card + Q.card + (W.card + 2) / 3 ≤ C.layerReserve ℓ) :
    ∃ R : LayerRequestSystem C ℓ,
      R.jUnits = C.setJ.filter (fun x => C.fLayer ℓ x = 1) ∧
      R.hUnits = H ∧ R.gReqs = G ∧ R.dDoubles = W ∧ R.cSectors = Q := by
  classical
  let J := C.setJ.filter (fun x => C.fLayer ℓ x = 1)
  have budget := C.layerReserve_sum ℓ
  obtain ⟨b,hb,cut⟩ := C.reserveSlots ℓ (H.disjSum G) (by rw [card_disjSum]; omega)
  refine ⟨{
    pReqs := C.pathReqs ℓ
    pList := fun _ => C.addedEdges ℓ
    pReqs_card := C.count_paths ℓ
    pList_sub := ?_
    eReqs := C.emptyReqs ℓ
    eList := fun p => (C.addedEdges ℓ).filter (fun e => p.1 ∈ e)
    eReqs_eq := rfl
    eList_eq := fun _ _ => rfl
    jUnits := J
    jList := fun _ => C.addedEdges ℓ
    jUnits_sub := Subset.refl _
    jList_sub := ?_
    hUnits := H
    hEdge := fun x => b (.inl x)
    hEdge_mem := fun x hx => ⟨hH x hx, hb _ (inl_mem_disjSum.mpr hx)⟩
    gReqs := G
    gEdge := fun d => b (.inr d)
    gReqs_valid := fun d hd => ⟨hG d hd, hb _ (inr_mem_disjSum.mpr hd)⟩
    dDoubles := W
    dList := fun _ => C.addedEdges ℓ
    dDoubles_valid := ?_
    cSectors := Q
    cList := fun _ => C.addedEdges ℓ
    cSectors_valid := ?_
    trapped_capacity_bound := ?_
  },rfl,rfl,rfl,rfl,rfl⟩
  · intro d hd
    have := card_pos.mpr (show (C.pathReqs ℓ).Nonempty from ⟨d,hd⟩)
    exact ⟨card_pos.mp (by omega),Subset.refl _⟩
  · intro x hx
    have := card_pos.mpr (show J.Nonempty from ⟨x,hx⟩)
    unfold J at this
    exact ⟨card_pos.mp (by omega),Subset.refl _⟩
  · intro w hw
    have := card_pos.mpr (show W.Nonempty from ⟨w,hw⟩)
    exact ⟨(hW w hw).1,(hW w hw).2,card_pos.mp (by omega),Subset.refl _⟩
  · intro d hd
    have := card_pos.mpr (show Q.Nonempty from ⟨d,hd⟩)
    exact ⟨hQ d hd,card_pos.mp (by omega),Subset.refl _⟩
  · intro S sub
    dsimp only
    specialize cut S sub
    have eq : ((H.disjSum G).filter (fun x => b x ∈ S)) =
        (H.filter (fun x => b (.inl x) ∈ S)).disjSum (G.filter (fun d => b (.inr d) ∈ S)) := by
      ext x
      cases x <;> simp
    rw [eq,card_disjSum] at cut
    by_cases full : C.addedEdges ℓ ⊆ S
    · have := card_le_card full
      simp only [full, filter_true]
      have := card_filter_le (C.emptyReqs ℓ) (fun p : M.Vert × Bool =>
        (C.addedEdges ℓ).filter (fun e => p.1 ∈ e) ⊆ S)
      have := card_filter_le H (fun x => b (.inl x) ∈ S)
      have := card_filter_le G (fun d => b (.inr d) ∈ S)
      unfold J
      omega
    · simp only [full, filter_false,card_empty]
      omega

/-- The mandatory path and empty-order requests coexist with every
    isolated double-end supplement, in its specified layer. -/
theorem initialRequests :
    ∃ sys : ∀ ℓ, LayerRequestSystem C ℓ,
      C.setJ ⊆ (sys 0).jUnits ∪ (sys 1).jUnits := by
  choose sys eq using fun i => C.layerRequests i ∅ ∅ ∅ ∅
    (by simp) (by simp) (by simp) (by simp) (by simp)
  refine ⟨sys, ?_⟩
  rw [(eq 0).1,(eq 1).1]
  intro x hx
  have hf := (mem_filter.mp hx).2.2.2.1
  unfold f at hf
  simp only [mem_union,mem_filter,hx,true_and]
  omega

/-- A broken transition at a double toward a center. If the sector
    contains at most one added spoke, both boundary spokes go to centers. -/
def FundedTransition (d : (C.tri ℓ).graph.Dart) : Prop :=
  M.IsDoubleVert d.fst ∧ (C.layerGraph ℓ).Adj d.fst d.snd ∧ M.IsCenterVert d.snd ∧
    ¬ C.IsWhollyOriginalDart ℓ d ∧
    (let r := (C.tri ℓ).map.rot.symm
     ((C.layerGraph ℓ).Adj (r d).fst (r d).snd → M.IsCenterVert (r d).snd) ∧
     (¬ (C.layerGraph ℓ).Adj (r d).fst (r d).snd →
       (C.layerGraph ℓ).Adj (r (r d)).fst (r (r d)).snd → M.IsCenterVert (r (r d)).snd))

/-- The short sectors used for relief have two double flanks which
    participate in no transition and have no common isolated unit. -/
def FundedSector (G : Finset (C.tri ℓ).graph.Dart) (d : (C.tri ℓ).graph.Dart) : Prop :=
  let r := (C.tri ℓ).map.rot.symm
  let orig := fun e : (C.tri ℓ).graph.Dart => (C.layerGraph ℓ).Adj e.fst e.snd
  let flank := fun v => M.IsDoubleVert v ∧ ∀ g ∈ G, g.fst ≠ v
  let other := fun v => flank v ∧ ∀ u, M.IsIsolatedUnit u → M.Y.Adj d.snd u → ¬ M.Y.Adj v u
  M.IsLowCenter d.fst ∧ orig d ∧ flank d.snd ∧ ¬ C.IsWhollyOriginalDart ℓ d ∧
    (orig (r d) → other (r d).snd) ∧ (¬ orig (r d) → orig (r (r d)) → other (r (r d)).snd)


section
variable (G : Finset (C.tri ℓ).graph.Dart)

/-- The sector and its boundary neighbor have opposite types. The double
    in a center sector is never the origin of a selected transition. -/
private def role (a b : M.Vert) : Prop :=
  (M.IsDoubleVert a ∧ M.IsCenterVert b ∧ ∃ g ∈ G, g.fst = a) ∨
  (M.IsLowCenter a ∧ M.IsDoubleVert b ∧ ∀ g ∈ G, g.fst ≠ b)

private lemma role_ne {a b : M.Vert} (h : C.role ℓ G a b) :
    ¬ M.IsUnitVert a ∧ ¬ M.IsUnitVert b ∧
      (M.IsDoubleVert b → M.IsLowCenter a) ∧ ¬ C.role ℓ G b a := by
  unfold role LoadedMinFailure.IsDoubleVert LoadedMinFailure.IsLowCenter
    LoadedMinFailure.IsCenterVert at h ⊢
  unfold LoadedMinFailure.IsUnitVert
  grind

private def apart (a b c : M.Vert) : Prop :=
  C.role ℓ G a c ∧
    (M.IsLowCenter a → ∀ u, M.IsIsolatedUnit u → M.Y.Adj b u → ¬ M.Y.Adj c u)

private def chosen (d : (C.tri ℓ).graph.Dart) : Prop :=
  C.original ℓ d ∧ ¬ C.IsWhollyOriginalDart ℓ d ∧ C.role ℓ G d.fst d.snd ∧
  (C.original ℓ (C.prevSpoke ℓ d) →
    C.apart ℓ G d.fst d.snd (C.prevSpoke ℓ d).snd) ∧
  (¬ C.original ℓ (C.prevSpoke ℓ d) → C.original ℓ (C.prevSpoke ℓ (C.prevSpoke ℓ d)) →
    C.apart ℓ G d.fst d.snd (C.prevSpoke ℓ (C.prevSpoke ℓ d)).snd)

private lemma prev_eq (d : (C.tri ℓ).graph.Dart) :
    (C.tri ℓ).map.rot.symm d = C.prevSpoke ℓ d := by
  apply (C.tri ℓ).map.rot.injective
  rw [Equiv.apply_symm_apply]
  exact (C.next_prev ℓ d).symm

private lemma chosen_g {d : (C.tri ℓ).graph.Dart} (hd : d ∈ G) (h : C.FundedTransition ℓ d) :
    C.chosen ℓ G d := by
  obtain ⟨hw,orig,hz,broke,h⟩ := h
  simp only [prev_eq] at h
  have n : ¬ M.IsLowCenter d.fst := by
    unfold LoadedMinFailure.IsDoubleVert at hw
    unfold LoadedMinFailure.IsLowCenter
    omega
  exact ⟨orig,broke,.inl ⟨hw,hz,d,hd,rfl⟩,
    fun p => ⟨.inl ⟨hw,h.1 p,d,hd,rfl⟩,fun e => (n e).elim⟩,
    fun p q => ⟨.inl ⟨hw,h.2 p q,d,hd,rfl⟩,fun e => (n e).elim⟩⟩

private lemma chosen_c {d : (C.tri ℓ).graph.Dart} (h : C.FundedSector ℓ G d) :
    C.chosen ℓ G d := by
  simp only [FundedSector,prev_eq] at h
  obtain ⟨hz,orig,hw,broke,p,q⟩ := h
  exact ⟨orig,broke,.inr ⟨hz,hw⟩,
    fun a => ⟨.inr ⟨hz,(p a).1⟩,fun _ => (p a).2⟩,
    fun a b => ⟨.inr ⟨hz,(q a b).1⟩,fun _ => (q a b).2⟩⟩


private def markR (d : (C.tri ℓ).graph.Dart) : Prop :=
  ¬ C.original ℓ d ∧ C.original ℓ (C.facePerm ℓ d) ∧
    C.original ℓ (C.facePerm ℓ (C.facePerm ℓ d)) ∧
    C.role ℓ G (C.facePerm ℓ d).snd d.fst ∧
    C.apart ℓ G (C.facePerm ℓ d).snd d.fst d.snd

private def fan (d : (C.tri ℓ).graph.Dart) : Prop :=
  ¬ C.original ℓ d ∧ C.original ℓ (C.nextSpoke ℓ d) ∧
    C.role ℓ G d.fst (C.nextSpoke ℓ d).snd ∧
    (C.original ℓ (C.prevSpoke ℓ d) →
      C.apart ℓ G d.fst (C.nextSpoke ℓ d).snd (C.prevSpoke ℓ d).snd)

-- A supplement occupying both places of the first added spoke forces
-- a second added spoke. Charge that spoke instead.
private def markS (d : (C.tri ℓ).graph.Dart) : Prop :=
  (C.fan ℓ G d ∧ ¬ C.request ℓ d.symm) ∨
    (¬ C.original ℓ d ∧ C.fan ℓ G (C.nextSpoke ℓ d) ∧ C.request ℓ (C.nextSpoke ℓ d).symm)

private lemma fan_shift {d : (C.tri ℓ).graph.Dart}
    (h : C.fan ℓ G d) (r : C.request ℓ d.symm) :
    M.IsLowCenter d.fst ∧ M.IsDoubleVert (C.prevSpoke ℓ d).snd ∧
      ¬ C.original ℓ (C.prevSpoke ℓ d) := by
  obtain ⟨u,v,_⟩ := C.req_ends ℓ r
  rw [prev_tgt] at u
  rw [nextSpoke,Dart.symm_symm,← prev_tgt] at v
  have low := (C.role_ne ℓ G h.2.2.1).2.2.1 u
  refine ⟨low,v,fun p => ?_⟩
  have h₁ := C.layer_le ℓ r.2.2.1
  have h₂ := C.layer_le ℓ r.2.2.2
  rw [prev_src, prev_tgt] at h₁
  rw [next_src,nextSpoke,Dart.symm_symm,← prev_tgt] at h₂
  exact (h.2.2.2 p).2 low _ (C.supp_info ℓ r.1) h₁.symm h₂.symm

private lemma chosen_marks {d : (C.tri ℓ).graph.Dart} (h : C.chosen ℓ G d) :
    (C.markR ℓ G (C.facePerm ℓ d)) ∨
    (C.markS ℓ G (C.prevSpoke ℓ d) ∧ C.original ℓ d) ∨
    (C.markS ℓ G (C.prevSpoke ℓ (C.prevSpoke ℓ d)) ∧ ¬ C.original ℓ (C.prevSpoke ℓ d)) := by
  obtain ⟨ho,hn,hr,hp,hq⟩ := h
  by_cases p : C.original ℓ (C.prevSpoke ℓ d)
  · left
    rw [markR, face_cube, face_end,face_src]
    have hother := hp p
    rw [prev_tgt] at hother
    exact ⟨fun u => hn ((C.good_iff ℓ d).mpr ⟨ho,u,p⟩), (C.orig_symm ℓ _).mp p,
      ho,hr,hother⟩
  right
  have f : C.fan ℓ G (C.prevSpoke ℓ d) := by
    rw [fan,next_prev,prev_src]
    exact ⟨p,ho,hr,hq p⟩
  by_cases r : C.request ℓ (C.prevSpoke ℓ d).symm
  · right
    refine ⟨Or.inr ?_,p⟩
    rw [next_prev]
    exact ⟨(C.fan_shift ℓ G f r).2.2,f,r⟩
  exact Or.inl ⟨Or.inl ⟨f,r⟩,ho⟩


private lemma fan_free {d : (C.tri ℓ).graph.Dart} (h : C.fan ℓ G d) :
    ¬ C.bare ℓ d ∧ ¬ C.bare ℓ d.symm ∧ ¬ C.besideUnit ℓ d ∧
      ¬ C.markR ℓ G d ∧ ¬ C.markR ℓ G d.symm := by
  have p (ho : C.original ℓ (C.facePerm ℓ (C.facePerm ℓ d))) :
      C.role ℓ G d.fst (C.facePerm ℓ d).snd := by
    rw [← prev_tgt]
    exact (h.2.2.2 ((C.orig_symm ℓ _).mpr ho)).1
  have n := C.role_ne ℓ G h.2.2.1
  refine ⟨fun b => (C.role_ne ℓ G (p b.2.2.2)).2.1 b.1,fun b => n.2.1 b.1,?_,
    fun r => (C.role_ne ℓ G (p r.2.2.1)).2.2.2 r.2.2.2.1,
    fun r => n.2.2.2 r.2.2.2.2.1⟩
  rintro (⟨o,u⟩ | ⟨_,u⟩)
  · exact (C.role_ne ℓ G (h.2.2.2 o).1).2.1 u
  · exact n.2.1 u

private lemma markS_start {d : (C.tri ℓ).graph.Dart} (h : C.markS ℓ G d) :
    ¬ C.original ℓ d ∧ ¬ M.IsUnitVert d.fst ∧
    ¬ C.bare ℓ d.symm ∧ ¬ C.markR ℓ G d ∧ ¬ C.markR ℓ G d.symm := by
  rcases h with ⟨f,_⟩|⟨n,f,r⟩
  · have b := C.fan_free ℓ G f
    exact ⟨f.1,(C.role_ne ℓ G f.2.2.1).1,b.2.1,b.2.2.2⟩
  obtain ⟨hl,hb,_⟩ := C.fan_shift ℓ G f r
  rw [next_src] at hl
  rw [prev_next] at hb
  have ho : ¬ C.original ℓ (C.facePerm ℓ d.symm) := f.1
  unfold LoadedMinFailure.IsLowCenter at hl
  unfold LoadedMinFailure.IsDoubleVert at hb
  refine ⟨n, by unfold LoadedMinFailure.IsUnitVert; omega,
    fun b => ho b.2.2.1, ?_,fun b => ho b.2.1⟩
  intro h
  have h₁ := h.2.2.2.1
  have h₂ := h.2.2.2.2.1
  unfold role LoadedMinFailure.IsLowCenter LoadedMinFailure.IsCenterVert
    LoadedMinFailure.IsDoubleVert at h₁ h₂
  grind

private lemma markS_cost {d : (C.tri ℓ).graph.Dart} (h : C.markS ℓ G d) :
    C.spoke ℓ d = 0 ∧ C.rim ℓ d.symm = 0 ∧ C.spoke ℓ d.symm + C.rim ℓ d ≤ 1 := by
  obtain ⟨_,nu,nb,_⟩ := C.markS_start ℓ G h
  refine ⟨by simp [spoke,nu],by simp [rim,nb],?_⟩
  rcases h with ⟨f,n⟩|⟨_,f,r⟩
  · have k := C.fan_free ℓ G f
    simp only [rim,k.1,spoke,n,Dart.symm_symm,k.2.2.1,and_false,or_self,↓reduceIte]
    split_ifs <;> omega
  obtain ⟨hl,hb,_⟩ := C.fan_shift ℓ G f r
  rw [next_src] at hl
  rw [prev_next] at hb
  have hn : ¬ M.IsUnitVert d.symm.fst := by
    change ¬ M.IsUnitVert d.snd
    unfold LoadedMinFailure.IsDoubleVert at hb
    unfold LoadedMinFailure.IsUnitVert
    omega
  simp only [spoke,hn,false_and,↓reduceIte,ite_self,zero_add,rim]
  split
  next bare =>
    split
    next hs =>
      have hd := (C.bare_ends ℓ bare hs).2.2.2.1
      unfold LoadedMinFailure.IsDoubleVert at hd
      unfold LoadedMinFailure.IsLowCenter at hl
      omega
    · omega
  · omega


private lemma markR_cost {d : (C.tri ℓ).graph.Dart} (h : C.markR ℓ G d) :
    C.spoke ℓ d = 0 ∧ C.spoke ℓ d.symm = 0 ∧ C.rim ℓ d = 0 ∧ C.rim ℓ d.symm ≤ 1 := by
  have a := C.role_ne ℓ G h.2.2.2.1
  have b := C.role_ne ℓ G h.2.2.2.2.1
  have n : ¬ C.bare ℓ d := fun k => a.1 k.1
  refine ⟨by simp [spoke,a.2.1], by simp [spoke,b.2.1], by simp [rim,n],?_⟩
  unfold rim
  split
  next k =>
    split
    next hs =>
      have hd := (C.bare_ends ℓ k hs).2.2.2.2
      have ad := C.bare_adj ℓ k
      exact (h.2.2.2.2.2 (a.2.2.1 hd) _ (C.supp_info ℓ hs) ad.2.symm ad.1.symm).elim
    · omega
  · omega

private noncomputable def marks (d : (C.tri ℓ).graph.Dart) : ℕ :=
  (if C.markS ℓ G d then 1 else 0) + (if C.markR ℓ G d then 1 else 0)

private lemma markS_pay {d : (C.tri ℓ).graph.Dart} (h : C.markS ℓ G d) :
    C.marks ℓ G d + C.marks ℓ G d.symm ≤ C.free ℓ d := by
  have a := C.markS_cost ℓ G h
  obtain ⟨n,_,_,r,s⟩ := C.markS_start ℓ G h
  simp only [marks,h,r,s,free,missing,n,↓reduceIte]
  split
  next k =>
    have b := C.markS_cost ℓ G k
    rw [Dart.symm_symm] at b
    omega
  · omega

private lemma markR_pay {d : (C.tri ℓ).graph.Dart} (h : C.markR ℓ G d) :
    C.marks ℓ G d + C.marks ℓ G d.symm ≤ C.free ℓ d := by
  have a := C.markR_cost ℓ G h
  have p : ¬ C.markS ℓ G d := fun k => (C.markS_start ℓ G k).2.2.2.1 h
  have q : ¬ C.markS ℓ G d.symm := fun k =>
    (C.markS_start ℓ G k).2.2.2.2 (by rwa [Dart.symm_symm])
  simp only [marks,h,p,q,free,missing,h.1,↓reduceIte]
  split
  next k =>
    have b := C.markR_cost ℓ G k
    rw [Dart.symm_symm] at b
    omega
  · omega

private lemma marks_bound (d : (C.tri ℓ).graph.Dart) :
    C.marks ℓ G d + C.marks ℓ G d.symm ≤ C.free ℓ d := by
  have e : C.free ℓ d.symm = C.free ℓ d := by
    simp only [free,missing,orig_symm,Dart.symm_symm]
    omega
  by_cases h : C.markS ℓ G d
  · exact C.markS_pay ℓ G h
  by_cases k : C.markR ℓ G d
  · exact C.markR_pay ℓ G k
  rw [← e,add_comm]
  by_cases a : C.markS ℓ G d.symm
  · simpa only [Dart.symm_symm] using C.markS_pay ℓ G a
  by_cases b : C.markR ℓ G d.symm
  · simpa only [Dart.symm_symm] using C.markR_pay ℓ G b
  simp [marks,h,k,a,b]


private lemma count_marks (Q : Finset (C.tri ℓ).graph.Dart)
    (hG : ∀ d ∈ G, C.FundedTransition ℓ d)
    (hQ : ∀ d ∈ Q, C.FundedSector ℓ G d) :
    G.card + Q.card ≤ ∑ d, C.marks ℓ G d := by
  classical
  have sub (d) (h : d ∈ G ∪ Q) : C.chosen ℓ G d :=
    (mem_union.mp h).elim (fun k => C.chosen_g ℓ G k (hG d k))
      (fun k => C.chosen_c ℓ G (hQ d k))
  have dis : Disjoint G Q := by
    refine disjoint_left.mpr fun d hd dq => ?_
    have a : M.demand d.fst = 2 := (hG d hd).1
    have b : M.demand d.fst = 3 := (hQ d dq).1
    omega
  let A := fun d => if C.markR ℓ G d then 1 else 0
  let B := fun d => if C.markS ℓ G d ∧ C.original ℓ (C.nextSpoke ℓ d) then 1 else 0
  let E := fun d => if C.markS ℓ G d ∧ ¬ C.original ℓ (C.nextSpoke ℓ d) then 1 else 0
  have cnt (d) (hd : d ∈ G ∪ Q) :
      1 ≤ A (C.facePerm ℓ d) + B (C.prevSpoke ℓ d) + E (C.prevSpoke ℓ (C.prevSpoke ℓ d)) := by
    simp only [A,B,E,next_prev]
    rcases C.chosen_marks ℓ G (sub d hd) with h|h|h <;>
      rw [ite_eq_left h] <;> omega
  have m (d) : A d + B d + E d = C.marks ℓ G d := by
    by_cases h : C.markS ℓ G d <;> by_cases k : C.original ℓ (C.nextSpoke ℓ d) <;>
      simp [A,B,E,marks,h,k,add_comm]
  have one := sum_le_sum cnt
  rw [sum_const,smul_eq_mul,mul_one,card_union_of_disjoint dis] at one
  refine one.trans ((sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans ?_)
  simp only [← prev_eq,sum_add_distrib,Equiv.sum_comp]
  rw [Equiv.sum_comp (C.tri ℓ).map.rot.symm (fun d => E ((C.tri ℓ).map.rot.symm d)),
    Equiv.sum_comp (C.tri ℓ).map.rot.symm E]
  rw [← sum_add_distrib, ← sum_add_distrib, sum_congr rfl (fun d _ => m d)]

/-- Selected center transitions at doubles and tight low-center sectors
    fit simultaneously into the places left by path, empty and J requests. -/
theorem sectorReserve (Q : Finset (C.tri ℓ).graph.Dart)
    (hG : ∀ d ∈ G, C.FundedTransition ℓ d)
    (hQ : ∀ d ∈ Q, C.FundedSector ℓ G d) :
    G.card + Q.card ≤ C.layerReserve ℓ := by
  have h := C.count_marks ℓ G Q hG hQ
  have hm : ∑ d, (C.marks ℓ G d + C.marks ℓ G (dartSymmEquiv (C.tri ℓ).graph d)) ≤
      ∑ d, C.free ℓ d := sum_le_sum fun d _ => C.marks_bound ℓ G d
  rw [sum_add_distrib, Equiv.sum_comp] at hm
  have := C.layer_spare ℓ
  unfold layerReserve
  omega

end


/-- A simultaneous choice of placements covering all J supplements and
    all prescribed transitions and low-center sectors in each layer. -/
theorem geometricRequests
    (G Q : ∀ ℓ, Finset (C.tri ℓ).graph.Dart)
    (hG : ∀ ℓ, ∀ d ∈ G ℓ, C.FundedTransition ℓ d)
    (hQ : ∀ ℓ, ∀ d ∈ Q ℓ, C.FundedSector ℓ (G ℓ) d) :
    ∃ sys : ∀ ℓ, LayerRequestSystem C ℓ,
      C.setJ ⊆ (sys 0).jUnits ∪ (sys 1).jUnits ∧
      ∀ ℓ, (sys ℓ).gReqs = G ℓ ∧ (sys ℓ).cSectors = Q ℓ := by
  choose sys eq using fun i => C.layerRequests i ∅ (G i) ∅ (Q i)
    (by simp) (fun d hd => (hG i d hd).1) (by simp) (fun d hd => (hQ i d hd).1)
    (by simpa using C.sectorReserve i (G i) (Q i) (hG i) (hQ i))
  refine ⟨sys, ?_, fun i => ⟨(eq i).2.2.1,(eq i).2.2.2.2⟩⟩
  rw [(eq 0).1,(eq 1).1]
  intro x hx
  have hf := (mem_filter.mp hx).2.2.2.1
  unfold f at hf
  simp only [mem_union,mem_filter,hx,true_and]
  omega


/-- One unused orientation at an added spoke on the other side of a
    private double pair. It cannot be an isolated supplement spoke. -/
def OppositeGap (G : Finset (C.tri ℓ).graph.Dart) (d : (C.tri ℓ).graph.Dart) : Prop :=
  let p := (C.facePerm ℓ d).snd
  let q := (C.facePerm ℓ d.symm).snd
  let safe := fun i => (C.layerGraph ℓ).Adj d.fst i → ¬ M.IsUnitVert i
  let partner := fun i => M.IsDoubleVert i ∧
    (M.IsUnitVert d.snd → ¬ (C.layerGraph ℓ).Adj d.snd i)
  ¬ (C.layerGraph ℓ).Adj d.fst d.snd ∧ M.IsDoubleVert d.fst ∧
    (∀ g ∈ G, g.fst ≠ d.fst) ∧ safe p ∧ safe q ∧ (partner p ∨ partner q)

section
variable (G : Finset (C.tri ℓ).graph.Dart)

private def openSpoke (d : (C.tri ℓ).graph.Dart) : Prop :=
  ¬ C.original ℓ d ∧ M.IsDoubleVert d.fst ∧ (∀ g ∈ G, g.fst ≠ d.fst) ∧
  (C.original ℓ (C.prevSpoke ℓ d) → ¬ M.IsUnitVert (C.prevSpoke ℓ d).snd) ∧
  (C.original ℓ (C.nextSpoke ℓ d) → ¬ M.IsUnitVert (C.nextSpoke ℓ d).snd) ∧
  ¬ C.request ℓ d.symm ∧
  (¬ C.markR ℓ G d ∨ ¬ C.markR ℓ G d.symm)

private def openRim (d : (C.tri ℓ).graph.Dart) : Prop :=
  ¬ C.original ℓ d ∧ M.IsDoubleVert d.fst ∧ M.IsDoubleVert d.snd ∧
  M.IsDoubleVert (C.facePerm ℓ d).snd ∧ (∀ g ∈ G, g.fst ≠ (C.facePerm ℓ d).snd) ∧
  C.original ℓ (C.facePerm ℓ d) ∧ C.original ℓ (C.facePerm ℓ (C.facePerm ℓ d)) ∧
  ¬(C.bare ℓ d.symm ∧ C.supplement ℓ (C.facePerm ℓ d.symm).snd)

/-- A double can use a spare third either at an incident addition or
    at an added rim between two original spokes to doubles. -/
noncomputable def oppositeDoubles :=
  (univ.filter (C.openSpoke ℓ G)).image (fun d => d.fst) ∪
  (univ.filter (C.openRim ℓ G)).image (fun d => (C.facePerm ℓ d).snd)

private lemma role_doubles {a b : M.Vert} (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (h : C.role ℓ G a b) : False := by
  unfold LoadedMinFailure.IsDoubleVert at da db
  unfold role LoadedMinFailure.IsCenterVert LoadedMinFailure.IsLowCenter at h
  grind

lemma spoke_gap (d : (C.tri ℓ).graph.Dart)
    (n : ¬ (C.layerGraph ℓ).Adj d.fst d.snd)
    (dd : M.IsDoubleVert d.fst) (none : ∀ g ∈ G, g.fst ≠ d.fst)
    (p : (C.layerGraph ℓ).Adj d.fst (C.facePerm ℓ d).snd → ¬ M.IsUnitVert (C.facePerm ℓ d).snd)
    (q : (C.layerGraph ℓ).Adj d.fst (C.facePerm ℓ d.symm).snd → ¬ M.IsUnitVert (C.facePerm ℓ d.symm).snd)
    (partner : M.IsDoubleVert (C.facePerm ℓ d).snd ∨ M.IsDoubleVert (C.facePerm ℓ d.symm).snd ∨
      ¬ (C.layerGraph ℓ).Adj d.fst (C.facePerm ℓ d).snd ∨ ¬ (C.layerGraph ℓ).Adj d.fst (C.facePerm ℓ d.symm).snd) :
    d.fst ∈ C.oppositeDoubles ℓ G ∨
      (M.IsIsolatedUnit d.snd ∧ (C.layerGraph ℓ).Adj d.snd (C.facePerm ℓ d).snd ∧
        (C.layerGraph ℓ).Adj d.snd (C.facePerm ℓ d.symm).snd ∧
        M.IsDoubleVert (C.facePerm ℓ d).snd ∧ M.IsDoubleVert (C.facePerm ℓ d.symm).snd) := by
  by_cases r : C.request ℓ d.symm
  · have u := (C.req_ends ℓ r)
    have a := r.2.2.2
    have b := r.2.2.1
    unfold original at a b
    rw [next_src,nextSpoke,Dart.symm_symm] at a
    rw [prev_src,prev_tgt] at b
    rw [prev_tgt,nextSpoke,Dart.symm_symm] at u
    exact .inr ⟨C.supp_info ℓ r.1,a,b,u.2.1,u.1⟩
  left
  refine mem_union_left _ (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,n,dd,none,?_,?_,r,?_⟩,rfl⟩)
  · unfold original
    rw [prev_src,prev_tgt]
    exact p
  · unfold original
    rw [next_src]
    exact q
  rcases partner with a|b|a|b
  · exact .inl (fun m => C.role_doubles ℓ G a dd m.2.2.2.1)
  · exact .inr (fun m => C.role_doubles ℓ G b dd m.2.2.2.2.1)
  · left
    intro m
    have h := m.2.2.1
    unfold original at h
    rw [face_src,face_end] at h
    exact a h.symm
  · right
    intro m
    have h := m.2.1
    unfold original at h
    rw [face_src] at h
    exact b h

lemma gap_mem (d : (C.tri ℓ).graph.Dart) (h : C.OppositeGap ℓ G d) :
    d.fst ∈ C.oppositeDoubles ℓ G := by
  obtain ⟨n,dd,none,p,q,partner⟩ := h
  exact (C.spoke_gap ℓ G d n dd none p q (partner.imp And.left (fun e => .inl e.1))).resolve_right
    (fun r => partner.elim (fun h => h.2 r.1.1 r.2.1) (fun h => h.2 r.1.1 r.2.2.1))

lemma rim_gap (d : (C.tri ℓ).graph.Dart)
    (n : ¬ (C.layerGraph ℓ).Adj d.fst d.snd)
    (a : M.IsDoubleVert d.fst) (b : M.IsDoubleVert d.snd)
    (h : M.IsDoubleVert (C.facePerm ℓ d).snd)
    (none : ∀ g ∈ G, g.fst ≠ (C.facePerm ℓ d).snd)
    (p : (C.layerGraph ℓ).Adj (C.facePerm ℓ d).snd d.fst)
    (q : (C.layerGraph ℓ).Adj (C.facePerm ℓ d).snd d.snd) :
    (C.facePerm ℓ d).snd ∈ C.oppositeDoubles ℓ G ∨
      ∃ u, M.IsIsolatedUnit u ∧ M.Y.Adj u d.fst ∧ M.Y.Adj u d.snd := by
  by_cases e : C.bare ℓ d.symm ∧ C.supplement ℓ (C.facePerm ℓ d.symm).snd
  · exact .inr ⟨_,C.supp_info ℓ e.2,(C.bare_adj ℓ e.1).2,(C.bare_adj ℓ e.1).1⟩
  left
  refine mem_union_right _ (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,n,a,b,h,none,?_,?_,e⟩,rfl⟩)
  · unfold original
    rw [face_src]
    exact q.symm
  · unfold original
    rw [face_src,face_end]
    exact p

private lemma gap_extra (d : (C.tri ℓ).graph.Dart) (h : C.openSpoke ℓ G d) :
    C.marks ℓ G d + C.marks ℓ G d.symm + 1 ≤ C.free ℓ d := by
  obtain ⟨n,dd,none,pe,qe,nr,one⟩ := h
  have nb : ¬ C.besideUnit ℓ d := fun e =>
    e.elim (fun k => pe k.1 k.2) (fun k => qe k.1 k.2)
  have no : ¬C.bare ℓ d := fun k =>
    pe ((C.orig_symm ℓ _).mpr k.2.2.2) (by rw [prev_tgt];exact k.1)
  have no' : ¬C.bare ℓ d.symm := fun k =>
    qe k.2.2.1 k.1
  have nu : ¬M.IsUnitVert d.fst := by
    unfold LoadedMinFailure.IsDoubleVert at dd
    unfold LoadedMinFailure.IsUnitVert
    omega
  have ns : ¬ C.markS ℓ G d := by
    intro m
    have fan : ∃ a, C.fan ℓ G a ∧ a.fst = d.fst := by
      rcases m with ⟨f,_⟩|⟨_,f,_⟩
      · exact ⟨d,f,rfl⟩
      exact ⟨_,f,C.next_src ℓ d⟩
    obtain ⟨a,f,eq⟩ := fan
    have r := f.2.2.1
    rw [eq] at r
    rcases r with ⟨_,_,g,hg,e⟩|⟨l,_⟩
    · exact none g hg e
    unfold LoadedMinFailure.IsDoubleVert at dd
    unfold LoadedMinFailure.IsLowCenter at l
    omega
  have fr : C.free ℓ d = 2 - C.spoke ℓ d.symm := by
    change ¬C.original ℓ d at n
    simp [free,spoke,nu,missing,n,rim,no,no']
  have t : C.spoke ℓ d.symm ≤ 1 := by
    simp only [spoke,nr,Dart.symm_symm,nb,and_false,or_self,↓reduceIte]
    split_ifs <;> omega
  have zero (h : ¬M.IsUnitVert d.symm.fst) : C.spoke ℓ d.symm = 0 := by simp only [spoke,h,false_and,↓reduceIte,ite_self]
  rw [fr]
  unfold marks
  rw [ite_eq_right ns]
  by_cases ms : C.markS ℓ G d.symm
  · obtain ⟨_,hu,_,l,r⟩ := C.markS_start ℓ G ms
    rw [Dart.symm_symm] at r
    rw [ite_eq_right l,ite_eq_right r,ite_eq_left ms,zero hu]
  rw [ite_eq_right ms]
  by_cases m : C.markR ℓ G d
  · rw [ite_eq_left m,ite_eq_right (one.resolve_left (not_not.mpr m)),
      (C.markR_cost ℓ G m).2.1]
  rw [ite_eq_right m]
  split
  · next f => rw [(C.markR_cost ℓ G f).1]
  · omega

set_option maxHeartbeats 800000 in
private lemma rim_extra (d : (C.tri ℓ).graph.Dart) (h : C.openRim ℓ G d) :
    C.marks ℓ G d = 0 ∧ C.rim ℓ d = 0 ∧
      C.free ℓ d = 2 - C.rim ℓ d.symm ∧
      C.marks ℓ G d.symm + C.rim ℓ d.symm ≤ 1 := by
  obtain ⟨n,a,b,u,_,p,q,r⟩ := h
  have nu : ¬ M.IsUnitVert (C.facePerm ℓ d).snd := by
    unfold LoadedMinFailure.IsDoubleVert at u
    unfold LoadedMinFailure.IsUnitVert
    omega
  have nr : ¬ C.markR ℓ G d := fun e => C.role_doubles ℓ G u a e.2.2.2.1
  have f {e : (C.tri ℓ).graph.Dart} (de : M.IsDoubleVert e.fst) (m : C.markS ℓ G e) :
      C.fan ℓ G e := by
    rcases m with m|⟨_,m,h⟩
    · exact m.1
    have l := (C.fan_shift ℓ G m h).1
    rw [next_src] at l
    unfold LoadedMinFailure.IsLowCenter at l
    unfold LoadedMinFailure.IsDoubleVert at de
    omega
  have nm : ¬ C.markS ℓ G d := by
    intro m
    have w := ((f (e := d) a m).2.2.2 ((C.orig_symm ℓ _).mpr q)).1
    rw [prev_tgt] at w
    exact C.role_doubles ℓ G a u w
  have ns : ¬ C.markS ℓ G d.symm := by
    intro m
    have w := (f (e := d.symm) b m).2.2.1
    rw [nextSpoke,Dart.symm_symm] at w
    exact C.role_doubles ℓ G b u w
  have z {e : (C.tri ℓ).graph.Dart} (de : M.IsDoubleVert e.fst) : C.spoke ℓ e = 0 := by
    have no : ¬ M.IsUnitVert e.fst := by
      unfold LoadedMinFailure.IsDoubleVert at de
      unfold LoadedMinFailure.IsUnitVert
      omega
    simp [spoke,no]
  have zero : C.rim ℓ d = 0 := by simp [rim,bare,nu]
  refine ⟨by simp [marks,nm,nr],zero,by simp [free,missing,n,z (e := d) a,z (e := d.symm) b,zero],?_⟩
  simp only [marks,ns,↓reduceIte,zero_add]
  split
  · next m =>
    have e := (C.markR_cost ℓ G m).2.2.1
    omega
  · unfold rim
    split_ifs <;> first | omega | exact (r ⟨by assumption,by assumption⟩).elim

private noncomputable def claimsAt (d : (C.tri ℓ).graph.Dart) : ℕ :=
  (if C.openSpoke ℓ G d then 1 else 0) + (if C.openRim ℓ G d then 1 else 0)

private lemma combined (d : (C.tri ℓ).graph.Dart) :
    3 * (C.marks ℓ G d + C.marks ℓ G d.symm) +
      (C.claimsAt ℓ G d + C.claimsAt ℓ G d.symm) ≤ 3 * C.free ℓ d := by
  have eq : C.free ℓ d.symm = C.free ℓ d := by
    simp only [free,missing,orig_symm,Dart.symm_symm]
    omega
  have e := C.marks_bound ℓ G d
  have h (p : C.openSpoke ℓ G d) := C.gap_extra ℓ G d p
  have h' (p : C.openSpoke ℓ G d.symm) := C.gap_extra ℓ G d.symm p
  simp only [Dart.symm_symm,eq] at h'
  have a (p : C.openRim ℓ G d) := C.rim_extra ℓ G d p
  have b (p : C.openRim ℓ G d.symm) := C.rim_extra ℓ G d.symm p
  simp only [Dart.symm_symm,eq] at b
  unfold claimsAt
  split_ifs <;> grind

theorem oppositeReserve (Q : Finset (C.tri ℓ).graph.Dart)
    (hG : ∀ d ∈ G, C.FundedTransition ℓ d)
    (hQ : ∀ d ∈ Q, C.FundedSector ℓ G d) :
    G.card + Q.card + ((C.oppositeDoubles ℓ G).card + 2) / 3 ≤ C.layerReserve ℓ := by
  have k : (C.oppositeDoubles ℓ G).card ≤ ∑ d, C.claimsAt ℓ G d := by
    unfold oppositeDoubles claimsAt
    rw [sum_add_distrib,← card_filter,← card_filter]
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have h := C.count_marks ℓ G Q hG hQ
  have hm : ∑ d, (3 * (C.marks ℓ G d + C.marks ℓ G (dartSymmEquiv (C.tri ℓ).graph d)) +
      (C.claimsAt ℓ G d + C.claimsAt ℓ G (dartSymmEquiv (C.tri ℓ).graph d))) ≤
        ∑ d, 3 * C.free ℓ d := sum_le_sum fun d _ => C.combined ℓ G d
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,Equiv.sum_comp,sum_add_distrib,Equiv.sum_comp,
    ← mul_sum] at hm
  have := C.layer_spare ℓ
  unfold layerReserve
  omega

end

theorem requestsWithOpposites
    (G Q : ∀ ℓ, Finset (C.tri ℓ).graph.Dart)
    (hG : ∀ ℓ, ∀ d ∈ G ℓ, C.FundedTransition ℓ d)
    (hQ : ∀ ℓ, ∀ d ∈ Q ℓ, C.FundedSector ℓ (G ℓ) d) :
    ∃ sys : ∀ ℓ, LayerRequestSystem C ℓ,
      C.setJ ⊆ (sys 0).jUnits ∪ (sys 1).jUnits ∧
      ∀ ℓ, (sys ℓ).gReqs = G ℓ ∧ (sys ℓ).cSectors = Q ℓ ∧
        (sys ℓ).dDoubles = C.oppositeDoubles ℓ (G ℓ) := by
  have pay (ℓ) (w) (hw : w ∈ C.oppositeDoubles ℓ (G ℓ)) :
      M.IsDoubleVert w ∧ ∀ d ∈ G ℓ, d.fst ≠ w := by
    rcases mem_union.mp hw with a|a
    · obtain ⟨d,m,rfl⟩ := mem_image.mp a
      have t := (mem_filter.mp m).2
      exact ⟨t.2.1,t.2.2.1⟩
    obtain ⟨d,m,rfl⟩ := mem_image.mp a
    have t := (mem_filter.mp m).2
    exact ⟨t.2.2.2.1,t.2.2.2.2.1⟩
  choose sys eq using fun i => C.layerRequests i ∅ (G i) (C.oppositeDoubles i (G i)) (Q i)
    (by simp) (fun d hd => (hG i d hd).1) (pay i) (fun d hd => (hQ i d hd).1)
    (by simpa using C.oppositeReserve i (G i) (Q i) (hG i) (hQ i))
  refine ⟨sys, ?_, fun i => ⟨(eq i).2.2.1,(eq i).2.2.2.2,(eq i).2.2.2.1⟩⟩
  rw [(eq 0).1,(eq 1).1]
  intro x hx
  have hf := (mem_filter.mp hx).2.2.2.1
  unfold f at hf
  simp only [mem_union,mem_filter,hx,true_and]
  omega

end TwoLayerCompletion
end EarthMoon
