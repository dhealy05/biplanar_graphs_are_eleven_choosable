import EarthMoon.Allocation.Base

/-!
# Payments from simultaneous lists of owners

The local compatibility and owner coverage hypotheses are collected in
`OwnerLists`. This module converts such lists to a funded allocation and
proves the recipient bounds.
-/

namespace EarthMoon.OwnerAccounts

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

/-- The only low-center counts that can require a transfer. The arguments count
    unit neighbors, exclusive raises, ordinary full spokes and deferred positions. -/
def tightRotation (l a b d : ℕ) : Prop :=
  (l = 4 ∧ a = 4 ∧ d = 1) ∨
  (l = 5 ∧ a = 3 ∧ b = 2 ∧ d = 0) ∨
  (l = 5 ∧ a = 2 ∧ b = 3 ∧ d = 1) ∨
  (l = 6 ∧ a = 0 ∧ b = 6 ∧ d = 1)

/-- Direct offers in sixths. For three unit neighbors, each additional sixth
    either uses a center side or forces two nondeferred double spokes. -/
def lowPositions (l π p h a b c d t e : ℕ) : Prop :=
  l + π + p + 2 * a + d ≤ 13 ∧ 3 * t ≤ d ∧ e ≤ 6 * t ∧ e ≤ 2 * π ∧
  (l = 0 → h = 0) ∧
  (l = 1 → h ≤ 6 ∨ (h ≤ 8 ∧ 2 ≤ π ∧ e + 2 * d ≤ 22)) ∧
  (l = 2 → h ≤ 4 ∨ (h ≤ 8 ∧ d ≤ 9)) ∧
  (l = 3 → h ≤ 6 ∨ (h ≤ 9 ∧ d ≤ 8 ∧ e + 2 * d + h ≤ 26)) ∧
  (l = 4 → a ≤ 4 ∧ h ≤ 8 + a ∧ (a = 3 → d = 3 → h ≤ 9)) ∧
  (5 ≤ l → a + b + c ≤ l ∧ h ≤ 3 * a + 2 * b + c ∧
    2 * (l + p + 2 * a + b + d) + c ≤ 26 ∧ (6 ≤ l → p = 0 → a = 0))

/-- At scale 144 the common face, standard deferred, identical-exterior
    and eligible deferred rates are respectively 24, 9, 8 and 16. -/
lemma low_pricing {l π p h a b c d t e : ℕ}
    (pos : lowPositions l π p h a b c d t e) :
    24 * h + (if l = 0 ∨ 6 ≤ π then 16 * d else 9 * (d - 3 * t) + 8 * e) ≤
      288 + (if p = 0 ∧ tightRotation l a b d then 24 else 0) := by
  obtain ⟨hn, ht, he, heπ, h0, h1, h2, h3, h4, h5⟩ := pos
  have small (hl : l ≤ 4) :
      24 * h + (if l = 0 ∨ 6 ≤ π then 16 * d else 9 * (d - 3 * t) + 8 * e) ≤
        288 + (if p = 0 ∧ tightRotation l a b d then 24 else 0) := by
    interval_cases l
    · simp only [true_or, ↓reduceIte]
      omega
    · specialize h1 rfl
      split <;> omega
    · specialize h2 rfl
      split <;> omega
    · specialize h3 rfl
      split
      · omega
      · by_cases ht0 : t = 0 <;> omega
    · obtain ⟨ha, hh, hsp⟩ := h4 rfl
      by_cases hs : p = 0 ∧ tightRotation 4 a b d
      · simp only [hs, and_self, ↓reduceIte]; split <;> omega
      · have hx : ¬(p = 0 ∧ a = 4 ∧ d = 1) := fun h => hs ⟨h.1, Or.inl ⟨rfl, h.2⟩⟩
        simp only [hs, ↓reduceIte]; split <;> omega
  by_cases hl : l ≤ 4
  · exact small hl
  obtain ⟨hl', hh, hp, ha⟩ := h5 (by omega)
  have hu : h + d + p ≤ 13 := by omega
  have hdef : (if l = 0 ∨ 6 ≤ π then 16 * d else 9 * (d - 3 * t) + 8 * e) ≤
      16 * d := by split <;> omega
  by_cases hgood : 24 * h + 16 * d ≤ 288
  · omega
  have hp0 : p = 0 := by omega
  have hd : d ≤ 2 := by omega
  by_cases hd2 : d = 2
  · have hπ : ¬ (l = 0 ∨ 6 ≤ π) := by omega
    simp only [hπ, ↓reduceIte]
    omega
  have heq : h + d = 13 := by omega
  have hf : c = 0 ∧ h = 3 * a + 2 * b ∧ l = a + b := by omega
  have htight : tightRotation l a b d := by
    unfold tightRotation
    have hd1 : d ≤ 1 := by omega
    interval_cases d <;> omega
  simp only [hp0, htight, and_self, ↓reduceIte]
  omega

/-- Each of the four unit neighbors receives an extra twelfth when the load and
    center degree leave enough room. The total cost is bounded in `bonus_gross`. -/
noncomputable def bonusPrice {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (z x : M.Vert) : ℚ :=
  if M.IsLowCenter z ∧ M.unitDeg z = 4 ∧ 3 ≤ M.load z ∧ 2 ≤ M.centerDeg z ∧ M.Y.Adj z x
    then 1/12 else 0

lemma bonus_nonneg {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (z x : M.Vert) : 0 ≤ bonusPrice M z x := by
  unfold bonusPrice
  split <;> norm_num

/-- Four additional twelfths fit at a loaded low center with two center neighbors. -/
lemma bonus_bound {l π p h a b c d t e : ℕ}
    (pos : lowPositions l π p h a b c d t e) (hl : l = 4) (hp : 3 ≤ p) (hπ : 2 ≤ π) :
    24 * h + (if l = 0 ∨ 6 ≤ π then 16 * d else 9 * (d - 3 * t) + 8 * e) + 48 ≤ 288 := by
  obtain ⟨hn, ht, he, heπ, _, _, _, _, h4, _⟩ := pos
  specialize h4 hl
  split
  · omega
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl|rfl <;> omega

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} {C : TwoLayerCompletion M} (S : AllocationSchedule C)

-- A two-cycle at a vertex would exhaust its rotation and force degree at most two.
lemma rotation_pair {W : Type*} [Fintype W] (T : SphereTriangulation W)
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

lemma link_degree_bound (C : TwoLayerCompletion M) (x z : M.Vert)
    (ℓ : Fin 2) : deg (C.origLink ℓ x) z ≤
      if (C.layerGraph ℓ).Adj x z then 2 else 0 := by
  classical
  let φ := C.facePerm ℓ
  have src (d : (C.tri ℓ).graph.Dart) : (φ d).fst = d.snd :=
    (C.tri ℓ).map.rot_fst d.symm
  have cub (d : (C.tri ℓ).graph.Dart) : φ (φ (φ d)) = d :=
    (C.tri ℓ).facePerm_cubed d
  let A := univ.filter fun d : (C.tri ℓ).graph.Dart =>
    d.fst = x ∧ d.snd = z ∧ (C.layerGraph ℓ).Adj x z
  have hA : A.card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    obtain ⟨_, h₁, h₂, _⟩ := mem_filter.mp ha
    obtain ⟨_, h₃, h₄, _⟩ := mem_filter.mp hb
    exact Dart.ext _ _ (Prod.ext (h₁.trans h₃.symm) (h₂.trans h₄.symm)))
  have sub : (C.origLink ℓ x).neighborFinset z ⊆
      A.image (fun d => (φ d).snd) ∪ A.image (fun d => (φ d.symm).snd) := by
    intro y hy
    have h := (mem_neighborFinset _ _ _).mp hy
    rcases h.2 with ⟨d, hx, ho, hz, he⟩ | ⟨d, hx, ho, he, hz⟩
    · refine mem_union_left _ (mem_image.mpr ⟨d,
        mem_filter.mpr ⟨mem_univ _, hx, hz, ?_⟩, (src (φ d)).symm.trans he⟩)
      rw [← hx, ← hz]
      exact ho.1
    · have hs : (φ (φ d)).snd = x :=
        (src (φ (φ d))).symm.trans
          ((congrArg (fun v : (C.tri ℓ).graph.Dart => v.fst) (cub d)).trans hx)
      refine mem_union_right _ (mem_image.mpr ⟨(φ (φ d)).symm,
        mem_filter.mpr ⟨mem_univ _, hs, hz, ?_⟩, ?_⟩)
      · rw [← hs, ← hz]
        exact ho.2.2.symm
      · rw [Dart.symm_symm, cub, he]
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans ?_))
  split
  · omega
  · rename_i hn
    simp [A, hn]

/-- In either completed layer, the two orientations of a spoke determine
    the only possible neighbors in the original link. -/
lemma spoke_bound (C : TwoLayerCompletion M) (x z : M.Vert) :
    C.spokeOrigFaces x z ≤ 2 := by
  classical
  have h₀ := link_degree_bound C x z 0
  have h₁ := link_degree_bound C x z 1
  rw [TwoLayerCompletion.spokeOrigFaces, Fin.sum_univ_two]
  have hn := SimpleGraph.disjoint_left.mp C.layers_disjoint (x := x) (y := z)
  split_ifs at h₀ h₁ <;> first | omega | exact (hn (by assumption) (by assumption)).elim

/-- Counting both ends of every original link edge bounds the total number
    of missing center incidences in a layer by twice its path count. -/
lemma layer_face_count (C : TwoLayerCompletion M) (x : M.Vert) (ℓ : Fin 2)
    (N : Finset M.Vert) :
    2 * (N.filter ((C.layerGraph ℓ).Adj x)).card ≤
      (∑ z ∈ N, deg (C.origLink ℓ x) z) + 2 * C.fLayer ℓ x := by
  classical
  let φ := C.facePerm ℓ
  let G := C.origLink ℓ x
  let A := {d : (C.tri ℓ).graph.Dart // d.fst = x ∧ C.IsWhollyOriginalDart ℓ d}
  have src (d : (C.tri ℓ).graph.Dart) : (φ d).fst = d.snd :=
    (C.tri ℓ).map.rot_fst d.symm
  have last (d : (C.tri ℓ).graph.Dart) : (φ (φ d)).snd = d.fst := by
    rw [← src]
    exact congrArg (fun t : (C.tri ℓ).graph.Dart => t.fst) ((C.tri ℓ).facePerm_cubed d)
  let edge : A → G.edgeSet := fun d => ⟨s(d.val.snd, (φ d.val).snd), by
    rw [mem_edgeSet]
    exact ⟨by rw [← src]; exact (φ d.val).adj.ne,
      Or.inl ⟨d.val, d.property.1, d.property.2, rfl, src _⟩⟩⟩
  have inj : Function.Injective edge := by
    intro d e he
    have he' : s(d.val.snd, (φ d.val).snd) = s(e.val.snd, (φ e.val).snd) :=
      congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with h | h
    · exact Subtype.ext (Dart.ext _ _ (Prod.ext (d.property.1.trans e.property.1.symm) h.1))
    have rot (a b : A) (ha : (φ a.val).snd = b.val.snd) :
        (C.tri ℓ).map.rot b.val = a.val := by
      have heq : (φ (φ a.val)).symm = b.val := by
        apply Dart.ext
        exact Prod.ext ((last _).trans (a.property.1.trans b.property.1.symm))
          ((src _).trans ha)
      rw [← heq]
      change φ (φ (φ a.val)) = a.val
      exact (C.tri ℓ).facePerm_cubed _
    exact (rotation_pair (C.tri ℓ) d.val e.val (rot e d h.1.symm) (rot d e h.2)).elim
  have hsum : 2 * C.whollyOriginalFacesAt ℓ x ≤ ∑ z, deg G z := by
    have he : C.whollyOriginalFacesAt ℓ x ≤ Nat.card G.edgeSet :=
      Nat.card_le_card_of_injective edge inj
    simp only [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
      sum_degrees_eq_twice_card_edges, edgeFinset_card]
    rw [Nat.card_eq_fintype_card] at he
    omega
  let T := univ \ N
  let P := (C.layerGraph ℓ).Adj x
  have hout : (∑ z ∈ T, deg G z) ≤ 2 * (T.filter P).card := by
    rw [card_filter, mul_sum]
    exact sum_le_sum fun z _ => by
      have h := link_degree_bound C x z ℓ
      simpa [P] using h
  have splitN : N ∪ T = univ := by
    ext z
    simp only [T, mem_union, mem_sdiff, mem_univ]
    tauto
  have dis : Disjoint N T := Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have hcard : (N.filter P).card + (T.filter P).card = deg (C.layerGraph ℓ) x := by
    rw [← card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
      ← filter_union, splitN]
    have he : univ.filter P = (C.layerGraph ℓ).neighborFinset x := by ext; simp [P]
    rw [he, card_neighborFinset_eq_degree, deg, Nat.card_eq_fintype_card,
      card_neighborSet_eq_degree]
  have heq : (∑ z ∈ N, deg G z) + (∑ z ∈ T, deg G z) = ∑ z, deg G z := by
    rw [← sum_union dis, splitN]
  change 2 * (N.filter P).card ≤ (∑ z ∈ N, deg G z) + 2 * C.fLayer ℓ x
  unfold TwoLayerCompletion.fLayer
  omega

lemma center_face_count (C : TwoLayerCompletion M) (x : M.Vert) :
    2 * (M.centers.filter (M.Y.Adj x)).card ≤
      (∑ z ∈ M.centers.filter (M.Y.Adj x), C.spokeOrigFaces x z) + 2 * C.f x := by
  let N := M.centers.filter (M.Y.Adj x)
  have h := layer_face_count C x 0 N
  have k := layer_face_count C x 1 N
  have sub : N ⊆ N.filter ((C.layerGraph 0).Adj x) ∪ N.filter ((C.layerGraph 1).Adj x) := by
    intro z hz
    have he := (mem_filter.mp hz).2
    rw [← C.layers_sup, sup_adj] at he
    simpa only [mem_union, mem_filter, hz, true_and] using he
  have hn := (card_le_card sub).trans (card_union_le _ _)
  change 2 * N.card ≤ (∑ z ∈ N, C.spokeOrigFaces x z) + 2 * C.f x
  simp only [TwoLayerCompletion.spokeOrigFaces, Fin.sum_univ_two, sum_add_distrib,
    TwoLayerCompletion.f]
  omega

/-- Each selected pair with first coordinate x contributes at a different center. -/
lemma pairs_paid (x : M.Vert) (P : Finset (M.Vert × M.Vert))
    (hp : ∀ p ∈ P, p.2 ∈ M.centers ∧ 1 ≤ S.directSpokePay p.2 p.1) :
    ((P.filter (fun p => p.1 = x)).card : ℚ) ≤ ∑ z ∈ M.centers, S.directSpokePay z x := by
  classical
  let F := P.filter (fun p => p.1 = x)
  have inj : Set.InjOn Prod.snd (F : Set (M.Vert × M.Vert)) := by
    intro p h q k he
    exact Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm) he
  have sub : F.image Prod.snd ⊆ M.centers := by
    intro z hz
    obtain ⟨p, h, rfl⟩ := mem_image.mp hz
    exact (hp p (mem_filter.mp h).1).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun z _ _ => S.nonneg_direct z x))
  rw [sum_image inj]
  simpa [F] using (sum_le_sum (s := F) (f := fun _ => (1 : ℚ))
    (g := fun p => S.directSpokePay p.2 x) (fun p h => by
      rw [← (mem_filter.mp h).2]
      exact (hp p (mem_filter.mp h).1).2))

/-- The only ordinary units needing additional offers are open triples
    and closed units with three to five center neighbors. -/
lemma owner_coverage (hm : S.IsMasterTableSchedule)
    (hextra : ∀ x ∈ M.units, x ∉ C.setJ →
      x ∉ C.setE0 → x ∉ S.prelim.fourPathOwners → x ∉ S.prelim.identTriOwners →
      (C.IsOpenUnit x ∧ (M.centers.filter (M.Y.Adj x)).card = 3 ∨
        C.IsClosedUnit x ∧ 3 ≤ (M.centers.filter (M.Y.Adj x)).card ∧
          (M.centers.filter (M.Y.Adj x)).card ≤ 5) → S.CoversUnit x) :
    ∀ x ∈ M.units, S.CoversUnit x := by
  classical
  intro x hx
  obtain ⟨hE, hJ, base, res, six, path, tri⟩ := hm
  have hi := S.nonneg_insert x
  have hd := sum_nonneg (s := M.centers) (fun z _ => S.nonneg_direct z x)
  have hf := sum_nonneg (s := M.centers) (fun z _ => S.nonneg_deferred z x)
  have two : (C.deficit x : ℚ) ≤ 2 := by
    exact_mod_cast (Nat.sub_le 2 (C.f x))
  unfold AllocationSchedule.CoversUnit AllocationSchedule.rawUnitOffer
  rw [sum_add_distrib]
  by_cases hz : C.deficit x = 0
  · rw [hz, Nat.cast_zero]
    exact add_nonneg (add_nonneg hd hf) hi
  by_cases he : x ∈ C.setE0
  · linarith only [two, hE x he, hd, hf]
  by_cases hj : x ∈ C.setJ
  · have hone : C.f x = 1 := (mem_filter.mp hj).2.2.2.1
    rw [TwoLayerCompletion.deficit, hone]
    norm_num
    linarith only [hJ x hj he, hd, hf]
  by_cases hp : x ∈ S.prelim.fourPathOwners
  · linarith only [two, path x hp, hd, hi]
  by_cases ht : x ∈ S.prelim.identTriOwners
  · linarith only [tri x ht, hd]
  let N := M.centers.filter (M.Y.Adj x)
  by_cases hn : N.card ≤ 2
  · have pay (P : Finset (M.Vert × M.Vert))
        (hle : C.deficit x ≤ (P.filter fun p => p.1 = x).card)
        (valid : ∀ p ∈ P, p.2 ∈ M.centers ∧ 1 ≤ S.directSpokePay p.2 p.1) :
        (C.deficit x : ℚ) ≤ ∑ z ∈ M.centers, S.directSpokePay z x :=
      (Nat.cast_le.mpr hle).trans (pairs_paid S x P valid)
    rcases S.prelim.exhausts_le_two_centers x hx he hj (Nat.pos_of_ne_zero hz) hn with
      h | h | h | h
    · contradiction
    · contradiction
    · have hpay := pay _ h (fun p h => by
        obtain ⟨_, _, hh, _, _, hpay⟩ := res p (S.prelim_res_sub h)
        exact ⟨mem_filter.mpr ⟨mem_univ _, le_trans (by decide : (3 : ℤ) ≤ 4) hh⟩, hpay⟩)
      linarith only [hpay, hf, hi]
    · have hpay := pay _ h (fun p h =>
        ⟨mem_filter.mpr ⟨mem_univ _, (S.prelim.sixContact_has_triangle p h).2.2.2.1⟩, six p h⟩)
      linarith only [hpay, hf, hi]
  have hdeg : 0 < deg (C.layerGraph 0) x ∧ 0 < deg (C.layerGraph 1) x := by
    simp only [TwoLayerCompletion.setE0, mem_filter, hx, true_and, not_or] at he
    omega
  have hsmall : C.f x ≤ 1 := by unfold TwoLayerCompletion.deficit at hz; omega
  by_cases hcase : C.IsOpenUnit x ∧ N.card = 3 ∨ C.IsClosedUnit x ∧ 3 ≤ N.card ∧ N.card ≤ 5
  · have hh := hextra x hx hj he hp ht hcase
    unfold AllocationSchedule.CoversUnit AllocationSchedule.rawUnitOffer at hh
    rwa [sum_add_distrib] at hh
  suffices h : 6 * C.deficit x ≤ ∑ z ∈ N, C.spokeOrigFaces x z by
    have h' : 6 * (C.deficit x : ℚ) ≤ ∑ z ∈ N, (C.spokeOrigFaces x z : ℚ) := by
      exact_mod_cast h
    have hb : (∑ z ∈ N, (C.spokeOrigFaces x z : ℚ) / 6) ≤
        ∑ z ∈ M.centers, S.directSpokePay z x := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show N ⊆ M.centers from filter_subset _ _)
        (fun z _ _ => S.nonneg_direct z x))
      apply sum_le_sum
      intro z hz
      by_cases hr : (x,z) ∈ S.unitReservations
      · have h₁ : 1 ≤ S.directSpokePay z x := (res (x,z) hr).2.2.2.2.2
        have h₂ : (C.spokeOrigFaces x z : ℚ) ≤ 2 := by exact_mod_cast spoke_bound C x z
        linarith only [h₁, h₂]
      exact base x hx z (mem_filter.mp hz).1 (mem_filter.mp hz).2 hr hp ht
    simp only [div_eq_mul_inv, ← sum_mul] at hb
    linarith only [hb, h', hf, hi]
  have unit : M.IsUnitVert x := (mem_filter.mp hx).2
  have faces := center_face_count C x
  change 2 * N.card ≤ (∑ z ∈ N, C.spokeOrigFaces x z) + 2 * C.f x at faces
  unfold TwoLayerCompletion.deficit
  rcases (show C.f x = 0 ∨ C.f x = 1 by omega) with h | h
  · have hn5 : ¬ N.card ≤ 5 := fun hl =>
      hcase (Or.inr ⟨⟨unit, h, hdeg⟩, by omega, hl⟩)
    omega
  · have hn3 : N.card ≠ 3 := fun heq => hcase (Or.inl ⟨⟨unit, h, hdeg⟩, heq⟩)
    omega

/-- A low center's direct sixths, deferred double positions, and triangle sides
    with a booked sector for an unloaded tight rotation. -/
def lowAccount (z : M.Vert) : Prop :=
  ∃ h a b c d t e : ℕ,
    lowPositions (M.unitDeg z) (M.centerDeg z) (M.load z) h a b c d t e ∧
    (∑ x ∈ M.units, S.directSpokePay z x) ≤ (h : ℚ) / 6 ∧
    (∑ x ∈ M.units, S.deferredListPay z x) ≤
      (if M.unitDeg z = 0 ∨ 6 ≤ M.centerDeg z then (d : ℚ) / 9
       else ((d - 3 * t : ℕ) : ℚ) / 16 + (e : ℚ) / 18) ∧
    (M.load z = 0 → tightRotation (M.unitDeg z) a b d →
      ∃ ℓ, ∃ u ∈ (S.reqSys ℓ).cSectors, u.fst = z)

lemma low_gross (z : M.Vert) (hz : lowAccount S z) :
    S.rawCenterSpend z ≤ 2 + 1 / 6 ∧
      (2 < S.rawCenterSpend z → ∃ ℓ, ∃ u ∈ (S.reqSys ℓ).cSectors, u.fst = z) := by
  obtain ⟨h, a, b, c, d, t, e, pos, hd, hf, hr⟩ := hz
  have hq := Nat.cast_le (α := ℚ) |>.mpr (low_pricing pos)
  have cost : S.rawCenterSpend z ≤ 2 +
      (if M.load z = 0 ∧ tightRotation (M.unitDeg z) a b d then 1 / 6 else 0) := by
    rw [AllocationSchedule.rawCenterSpend, sum_add_distrib]
    split_ifs at hq hf ⊢ <;> push_cast at hq <;> linarith only [hq, hd, hf]
  split at cost
  · rename_i h
    exact ⟨cost, fun _ => hr h.1 h.2⟩
  · constructor
    · linarith only [cost]
    · intro h
      linarith only [cost, h]

/-- An exclusive replacement can use both halves even if the double also
    has unit neighbors outside the neighborhood of z. A private deferred
    contact can use both halves regardless of adjacency to z. -/
def wholeClaim (M : LoadedMinFailure D) (z w x : M.Vert) : Prop :=
  M.IsPrivateTo w x ∨ (M.Y.Adj z x ∧ M.IsExclusiveAt z w x)

def faceClaim (C : TwoLayerCompletion M) (z w x : M.Vert) : Prop :=
  M.Y.Adj z x ∧ M.Y.Adj w x ∧ ∃ ℓ, (C.origLink ℓ z).Adj w x

noncomputable def spokeHalves (C : TwoLayerCompletion M) (z w x : M.Vert) : ℕ :=
  if M.IsUnitVert w then (if w = x then 2 else 0)
  else if wholeClaim M z w x then 2 else if faceClaim C z w x then 1 else 0

lemma whole_unique (z w x y : M.Vert) (hx : M.IsUnitVert x)
    (hy : M.IsUnitVert y) (h : wholeClaim M z w x)
    (k : wholeClaim M z w y ∨ faceClaim C z w y) : x = y := by
  have wx : M.Y.Adj w x := by
    rcases h with p | ⟨e, p⟩
    · exact (p x hx).mpr rfl
    · exact (p x hx e).mpr rfl
  rcases k with (p | ⟨ey, p⟩) | ⟨ey, wy, _⟩
  · exact (p x hx).mp wx
  · have wy := (p y hy ey).mpr rfl
    rcases h with q | ⟨_, q⟩
    · exact ((q y hy).mp wy).symm
    · exact ((q y hy ey).mp wy).symm
  · rcases h with q | ⟨_, q⟩
    · exact ((q y hy).mp wy).symm
    · exact ((q y hy ey).mp wy).symm

/-- The two sides of a spoke can be shared only by the two original faces.
    Reserving the entire spoke excludes every other claimant. -/
lemma spoke_halves_bound (C : TwoLayerCompletion M) (z w : M.Vert) :
    ∑ x ∈ M.units, spokeHalves C z w x ≤ 2 := by
  classical
  by_cases hw : M.IsUnitVert w
  · simp [spokeHalves, hw, LoadedMinFailure.units]
  by_cases hex : ∃ x ∈ M.units, wholeClaim M z w x
  · obtain ⟨x, hx, hc⟩ := hex
    rw [sum_eq_single_of_mem x hx]
    · simp [spokeHalves, hw, hc]
    intro y hy hne
    have h := mt (whole_unique (C := C) z w x y (mem_filter.mp hx).2
      (mem_filter.mp hy).2 hc) (Ne.symm hne)
    simp [spokeHalves, hw, (not_or.mp h).1, (not_or.mp h).2]
  push Not at hex
  let N := fun ℓ => (C.origLink ℓ z).neighborFinset w
  have hsub : M.units.filter (faceClaim C z w) ⊆ N 0 ∪ N 1 := by
    intro x hx
    obtain ⟨_, _, _, i, hi⟩ := mem_filter.mp hx
    fin_cases i
    · exact mem_union_left _ ((mem_neighborFinset _ _ _).mpr hi)
    · exact mem_union_right _ ((mem_neighborFinset _ _ _).mpr hi)
  calc
    _ = (M.units.filter (faceClaim C z w)).card := by
      rw [card_filter]
      exact sum_congr rfl fun x hx => by simp only [spokeHalves, hw, hex x hx, ↓reduceIte]
    _ ≤ (N 0).card + (N 1).card := (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ 2 := by
      simpa only [N, card_neighborFinset_eq_degree, TwoLayerCompletion.spokeOrigFaces,
        Fin.sum_univ_two, deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
        using spoke_bound C z w

noncomputable def centerHalves (C : TwoLayerCompletion M) (z x : M.Vert) : ℕ :=
  ∑ w ∈ NFinset M.Y z, spokeHalves C z w x

lemma center_halves_bound (C : TwoLayerCompletion M) (z : M.Vert) :
    ∑ x ∈ M.units, centerHalves C z x ≤ 2 * deg M.Y z := by
  classical
  unfold centerHalves
  rw [sum_comm]
  refine (sum_le_sum fun w _ => spoke_halves_bound C z w).trans_eq ?_
  simp only [sum_const, smul_eq_mul, NFinset, card_neighborFinset_eq_degree, deg,
    Nat.card_eq_fintype_card, card_neighborSet_eq_degree, mul_comm]

/-- At demand four, count half-positions to allow flank shifts of an eighth.
    Rates are a quarter per position, plus a quarter for a reservation or
    a twelfth for a raised full spoke. -/
noncomputable def raisedSpokes (C : TwoLayerCompletion M) (z : M.Vert) :=
  M.units.filter fun x => 4 ≤ centerHalves C z x ∧ 0 < M.load z

noncomputable def fourPrice (C : TwoLayerCompletion M)
    (R : Finset (M.Vert × M.Vert)) (z x : M.Vert) : ℚ :=
  (centerHalves C z x : ℚ) / 8 + (if (x, z) ∈ R then 1 / 4 else 0) +
    (if x ∈ raisedSpokes C z then 1 / 12 else 0)

def fourAccount (z : M.Vert) : Prop :=
  S.reservationCountAt z ≤ 1 ∧
  ∀ x ∈ M.units, S.directSpokePay z x + S.deferredListPay z x ≤
    fourPrice C S.unitReservations z x

lemma four_capacity (hm : S.IsMasterTableSchedule) (z : M.Vert)
    (h4 : M.demand z = 4) (hz : fourAccount S z) :
    S.netCenterSpend z ≤ 15 / 4 := by
  classical
  obtain ⟨hk, hpay⟩ := hz
  let n := centerHalves C z
  let r := raisedSpokes C z
  have hn : (∑ x ∈ M.units, n x) ≤ 2 * deg M.Y z := center_halves_bound C z
  have hr : r ⊆ M.units := filter_subset _ _
  have hs (x) (hx : x ∈ r) : 4 ≤ n x ∧ 0 < M.load z := (mem_filter.mp hx).2
  have hdeg : deg M.Y z + M.load z = 14 := by
    unfold LoadedMinFailure.demand at h4
    omega
  let K := M.units.filter (fun x => (x,z) ∈ S.unitReservations)
  have hK : K.card ≤ 1 := by
    refine le_trans ?_ hk
    apply card_le_card_of_injOn (fun x => (x,z))
    · exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
    · exact fun _ _ _ _ h => (Prod.mk.inj h).1
  have hr' : r.card * 4 ≤ ∑ x ∈ M.units, n x := by
    rw [← smul_eq_mul, ← sum_const]
    exact (sum_le_sum (s := r) (fun x hx => (hs x hx).1)).trans
      (sum_le_sum_of_subset hr)
  have hcost : 3 * (∑ x ∈ M.units, n x) + 6 * K.card + 2 * r.card ≤ 90 := by
    by_cases he : M.load z = 0
    · have hr0 : r = ∅ := eq_empty_of_forall_notMem fun x hx => by
        have := (hs x hx).2
        omega
      rw [hr0, card_empty]
      omega
    · have hk0 : K = ∅ := eq_empty_of_forall_notMem fun x hx =>
        he (hm.2.2.2.1 (x,z) (mem_filter.mp hx).2).2.2.2.1
      rw [hk0, card_empty]
      omega
  unfold fourPrice at hpay
  have hb := sum_le_sum hpay
  have eqr : M.units.filter (· ∈ r) = r := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => hr hx))
  rw [sum_add_distrib (s := M.units) (f := fun x => (n x : ℚ) / 8 +
      (if (x, z) ∈ S.unitReservations then 1 / 4 else 0)),
    sum_add_distrib (s := M.units) (f := fun x => (n x : ℚ) / 8),
    ← sum_filter, ← sum_filter, eqr, sum_const, sum_const] at hb
  have hq := Nat.cast_le (α := ℚ) |>.mpr hcost
  simp only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hq
  simp only [nsmul_eq_mul, div_eq_mul_inv, ← sum_mul] at hb
  unfold AllocationSchedule.netCenterSpend AllocationSchedule.rawCenterSpend
  linarith only [hb, hq, S.nonneg_relief z]

def highAccount (z : M.Vert) : Prop :=
  ∀ x ∈ M.units, S.directSpokePay z x + S.deferredListPay z x ≤ (centerHalves C z x : ℚ) / 6

lemma high_capacity (z : M.Vert) (hm : 5 ≤ M.demand z) (hz : highAccount S z) :
    S.netCenterSpend z ≤ (10 + (M.demand z : ℚ) - (M.load z : ℚ)) / 3 ∧
    S.netCenterSpend z ≤ 2 * ((M.demand z : ℚ) - 2) - 1 := by
  have hq := Nat.cast_le (α := ℚ) |>.mpr (center_halves_bound C z)
  have hb := sum_le_sum hz
  have he : (M.demand z : ℚ) = (deg M.Y z : ℚ) + (M.load z : ℚ) - 10 := by
    unfold LoadedMinFailure.demand
    push_cast
    rfl
  have h5 : (5 : ℚ) ≤ M.demand z := by exact_mod_cast hm
  have hl : (0 : ℚ) ≤ M.load z := Nat.cast_nonneg _
  push_cast at hq
  simp only [div_eq_mul_inv, ← sum_mul] at hb
  unfold AllocationSchedule.netCenterSpend AllocationSchedule.rawCenterSpend
  constructor <;> linarith only [hq, hb, he, h5, hl, S.nonneg_relief z]

/-- Changing the corner at which an original triangle is read preserves its three edges. -/
lemma turn_corner (C : TwoLayerCompletion M) (ℓ : Fin 2) (x z w : M.Vert)
    (h : (C.origLink ℓ x).Adj z w) :
    M.Y.Adj z w ∧ faceClaim C z w x := by
  let φ := C.facePerm ℓ
  have src (d : (C.tri ℓ).graph.Dart) : (φ d).fst = d.snd :=
    (C.tri ℓ).map.rot_fst d.symm
  have cub (d : (C.tri ℓ).graph.Dart) : φ (φ (φ d)) = d :=
    (C.tri ℓ).facePerm_cubed d
  have next (d : (C.tri ℓ).graph.Dart) (ho : C.IsWhollyOriginalDart ℓ d) :
      C.IsWhollyOriginalDart ℓ (φ d) :=
    ⟨ho.2.1, ho.2.2, show (C.layerGraph ℓ).Adj (φ (φ (φ d))).fst (φ (φ (φ d))).snd
      by rw [cub]; exact ho.1⟩
  have sub : C.layerGraph ℓ ≤ M.Y := by
    rw [← C.layers_sup]
    fin_cases ℓ
    · exact le_sup_left
    · exact le_sup_right
  have edge (d : (C.tri ℓ).graph.Dart) (ho : C.IsWhollyOriginalDart ℓ d) :
      M.Y.Adj d.fst (φ d).fst := by rw [src]; exact sub ho.1
  have link (d : (C.tri ℓ).graph.Dart) (ho : C.IsWhollyOriginalDart ℓ d) :
      (C.origLink ℓ d.fst).Adj (φ d).fst (φ (φ d)).fst :=
    ⟨(edge _ (next _ ho)).ne, Or.inl ⟨d, rfl, ho, (src d).symm, rfl⟩⟩
  rcases h.2 with ⟨d, rfl, ho, rfl, rfl⟩ | ⟨d, rfl, ho, rfl, rfl⟩
  all_goals
    have h₁ := edge d ho
    have h₂ := edge _ (next d ho)
    have h₃ := edge _ (next _ (next _ ho))
    rw [cub] at h₃
    rw [← src d]
  · have h₄ := link _ (next d ho)
    rw [cub] at h₄
    exact ⟨h₂, h₁.symm, h₃, ℓ, h₄⟩
  · have h₄ := link _ (next _ (next d ho))
    rw [cub] at h₄
    exact ⟨h₂.symm, h₃, h₁.symm, ℓ, h₄.symm⟩

noncomputable def flanks (C : TwoLayerCompletion M) (x z : M.Vert) :=
  NFinset (C.origLink 0 x) z ∪ NFinset (C.origLink 1 x) z

lemma flank_mem (C : TwoLayerCompletion M) (x z w : M.Vert) :
    w ∈ flanks C x z ↔ ∃ ℓ, (C.origLink ℓ x).Adj z w := by
  simp only [flanks, mem_union, NFinset, mem_neighborFinset, Fin.exists_fin_two]

lemma flank_card (C : TwoLayerCompletion M) (x z : M.Vert) :
    (flanks C x z).card = C.spokeOrigFaces x z := by
  classical
  have dis : Disjoint (NFinset (C.origLink 0 x) z) (NFinset (C.origLink 1 x) z) := by
    apply Finset.disjoint_left.mpr
    intro w h k
    have pos (ℓ : Fin 2) (hw : w ∈ NFinset (C.origLink ℓ x) z) :
        (C.layerGraph ℓ).Adj x z := by
      have hc := card_pos.mpr (show (NFinset (C.origLink ℓ x) z).Nonempty from ⟨w, hw⟩)
      have hd := link_degree_bound C x z ℓ
      simp only [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hd
      simp only [NFinset, card_neighborFinset_eq_degree] at hc
      split at hd
      · assumption
      · omega
    exact SimpleGraph.disjoint_left.mp C.layers_disjoint x z (pos 0 h) (pos 1 k)
  rw [flanks, card_union_of_disjoint dis]
  simp only [TwoLayerCompletion.spokeOrigFaces, Fin.sum_univ_two, NFinset,
    card_neighborFinset_eq_degree, deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

lemma flank_halves (C : TwoLayerCompletion M) {x z : M.Vert} (hx : M.IsUnitVert x)
    (hxz : M.Y.Adj x z) :
    2 + C.spokeOrigFaces x z ≤
      centerHalves C z x + (flanks C x z ∩ M.units).card := by
  classical
  let F := flanks C x z \ M.units
  have info (w : M.Vert) (hw : w ∈ F) : M.Y.Adj z w ∧ faceClaim C z w x ∧ ¬ M.IsUnitVert w := by
    obtain ⟨h, h'⟩ := mem_sdiff.mp hw
    obtain ⟨ℓ, hh⟩ := (flank_mem C x z w).mp h
    have ht := turn_corner C ℓ x z w hh
    exact ⟨ht.1, ht.2, fun hu => h' (mem_filter.mpr ⟨mem_univ _, hu⟩)⟩
  have hsub : insert x F ⊆ NFinset M.Y z := by
    intro w hw
    apply (mem_neighborFinset _ _ _).mpr
    rcases mem_insert.mp hw with rfl | h
    · exact hxz.symm
    · exact (info w h).1
  have hl : F.card ≤ ∑ w ∈ F, spokeHalves C z w x := by
    simpa using sum_le_sum (s := F) (f := fun _ => (1 : ℕ))
      (g := fun w => spokeHalves C z w x) (fun w h => by
        obtain ⟨_, hf, hn⟩ := info w h
        simp only [spokeHalves, hn, hf, ↓reduceIte]
        split <;> decide)
  have h := sum_le_sum_of_subset (f := fun w => spokeHalves C z w x) hsub
  rw [sum_insert (fun hw => (info x hw).2.2 hx),
    show spokeHalves C z x x = 2 by simp [spokeHalves, hx]] at h
  have hc : F.card + (flanks C x z ∩ M.units).card = C.spokeOrigFaces x z :=
    (card_sdiff_add_card_inter _ _).trans (flank_card C x z)
  unfold centerHalves
  omega

/-- A unit mate costs at most two flank halves in total across all centers. -/
lemma mate_flanks (C : TwoLayerCompletion M) (x : M.Vert) :
    (∑ z ∈ M.centers.filter (M.Y.Adj x), (flanks C x z ∩ M.units).card) ≤
      2 * M.unitDeg x := by
  classical
  let N := M.centers.filter (M.Y.Adj x)
  let L := NFinset M.Y x ∩ M.units
  change (∑ z ∈ N, (flanks C x z ∩ M.units).card) ≤ 2 * L.card
  have he (z : M.Vert) : flanks C x z ∩ M.units = L.filter (fun w => z ∈ flanks C x w) := by
    ext w
    simp only [L, mem_filter, mem_inter, flank_mem, NFinset, mem_neighborFinset]
    constructor
    · rintro ⟨⟨ℓ, h⟩, hu⟩
      exact ⟨⟨(turn_corner C ℓ x z w h).2.2.1.symm, hu⟩, ℓ, h.symm⟩
    · rintro ⟨⟨_, hu⟩, ℓ, h⟩
      exact ⟨⟨ℓ, h.symm⟩, hu⟩
  simp only [he, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun w _ => ?_
  rw [← card_filter]
  exact (card_le_card (show N.filter (· ∈ flanks C x w) ⊆ flanks C x w from
    fun _ h => (mem_filter.mp h).2)).trans ((flank_card C x w).le.trans (spoke_bound C x w))

noncomputable def highOffer (z x : M.Vert) : ℚ :=
  if M.demand z = 4 then fourPrice C S.unitReservations z x else (centerHalves C z x : ℚ) / 6

lemma unit_deg_le_one {x : M.Vert} (hx : M.IsUnitVert x) :
    M.unitDeg x ≤ 1 := by
  classical
  have h := (unit_sites_matching M).1 x hx
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at h
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨ha, hb⟩ := mem_inter.mp hy
  obtain ⟨hc, hd⟩ := mem_inter.mp hz
  exact congrArg Subtype.val (h.elim
    ⟨y, (mem_filter.mp hb).2, (mem_neighborFinset _ _ _).mp ha⟩
    ⟨z, (mem_filter.mp hd).2, (mem_neighborFinset _ _ _).mp hc⟩)

lemma high_offer_nonneg (z x : M.Vert) : 0 ≤ highOffer S z x := by
  unfold highOffer fourPrice
  split_ifs <;> positivity

lemma high_offer_basic {x z : M.Vert} (hx : M.IsUnitVert x) (ha : M.Y.Adj x z) :
    (C.spokeOrigFaces x z : ℚ) / 6 ≤ highOffer S z x := by
  classical
  have hm : (flanks C x z ∩ M.units).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (unit_deg_le_one hx)
    intro w hw
    obtain ⟨hw, hu⟩ := mem_inter.mp hw
    obtain ⟨ℓ, hh⟩ := (flank_mem C x z w).mp hw
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      (turn_corner C ℓ x z w hh).2.2.1.symm, hu⟩
  have hh := flank_halves C hx ha
  have hj := spoke_bound C x z
  have hn : 4 * (C.spokeOrigFaces x z : ℚ) ≤ 3 * (centerHalves C z x : ℚ) := by
    exact_mod_cast (show 4 * C.spokeOrigFaces x z ≤ 3 * centerHalves C z x by omega)
  have hp : (0 : ℚ) ≤ centerHalves C z x := Nat.cast_nonneg _
  unfold highOffer fourPrice
  split_ifs <;> linarith only [hn, hp]

/-- Counting the owner spoke along with whole private or exclusive double spokes. -/
lemma whole_halves (C : TwoLayerCompletion M) {x z : M.Vert}
    (hx : M.IsUnitVert x) (ha : M.Y.Adj x z) (A : Finset M.Vert)
    (hd : ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj z w ∧ wholeClaim M z w x) :
    2 + 2 * A.card ≤ centerHalves C z x := by
  classical
  have hnu (w) (hw : w ∈ A) : ¬ M.IsUnitVert w := by
    have : M.demand w = 2 := (hd w hw).1
    change M.demand w ≠ 1
    omega
  have sub : insert x A ⊆ NFinset M.Y z := by
    intro w hw
    apply (mem_neighborFinset _ _ _).mpr
    rcases mem_insert.mp hw with rfl | h
    · exact ha.symm
    · exact (hd w h).2.1
  have h := sum_le_sum_of_subset (f := fun w => spokeHalves C z w x) sub
  rw [sum_insert (fun hw => hnu x hw hx), show spokeHalves C z x x = 2 by simp [spokeHalves, hx],
      sum_congr (s₂ := A) (g := fun _ => 2) rfl (fun w hw => by
        simp [spokeHalves, hnu w hw, (hd w hw).2.2]), sum_const, smul_eq_mul, mul_comm] at h
  exact h

lemma high_offer_group {x z : M.Vert} (hx : M.IsUnitVert x) (ha : M.Y.Adj x z)
    (A : Finset M.Vert)
    (hd : ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj z w ∧ wholeClaim M z w x)
    (ht : 2 ≤ A.card)
    (hf : M.demand z = 4 → 3 ≤ A.card ∨ (x,z) ∈ S.unitReservations) :
    1 ≤ highOffer S z x := by
  have he := whole_halves C hx ha A hd
  have h6 : (6 : ℚ) ≤ centerHalves C z x :=
    by exact_mod_cast (show 6 ≤ centerHalves C z x by omega)
  by_cases hz : M.demand z = 4
  · simp only [highOffer, hz, ↓reduceIte, fourPrice]
    rcases hf hz with h | h
    · have h8 : (8 : ℚ) ≤ centerHalves C z x :=
        by exact_mod_cast (show 8 ≤ centerHalves C z x by omega)
      split_ifs <;> linarith only [h8]
    · simp only [h, ↓reduceIte]
      split <;> linarith only [h6]
  simp only [highOffer, hz, ↓reduceIte]
  linarith only [h6]

/-- Path and identical-triangle owners collect their offers on the deferred
    list. Reservations and six-contact groups are always direct. -/
def directOwner (z x : M.Vert) : Prop :=
  M.Y.Adj z x ∧ ((x,z) ∈ S.unitReservations ∨ (x,z) ∈ S.prelim.sixContactGroups ∨
    (x ∉ S.prelim.fourPathOwners ∧ x ∉ S.prelim.identTriOwners))

/-- The ordinary low-center offers, measured in sixths. -/
noncomputable def lowSixths (C : TwoLayerCompletion M) (z x : M.Vert) : ℕ :=
  let full := C.spokeOrigFaces x z = 2 ∧ (flanks C x z ∩ M.units).card = 0
  if M.unitDeg z = 1 then
    if 2 ≤ M.centerDeg z ∧ full then 8 else 6
  else if M.unitDeg z = 2 ∧ (2 ≤ M.centerDeg z ∨ full) then 4
  else if M.unitDeg z ≤ 3 then (if full then 3 else 2)
  else C.spokeOrigFaces x z

lemma low_sixths_basic (C : TwoLayerCompletion M) (z x : M.Vert) :
    C.spokeOrigFaces x z ≤ lowSixths C z x := by
  have hj := spoke_bound C x z
  unfold lowSixths
  dsimp only
  split_ifs <;> omega

/-- Selected raises at a low center supplement the ordinary offers.
    Deferred-only owners omit these direct offers. -/
noncomputable def lowDirect (z x : M.Vert) : ℚ :=
  if z ∈ M.lowCenters ∧ x ∈ M.units ∧ directOwner S z x then
    max (S.directSpokePay z x) ((lowSixths C z x : ℚ) / 6)
  else S.directSpokePay z x

lemma low_direct_nonneg (z x : M.Vert) : 0 ≤ lowDirect S z x := by
  unfold lowDirect
  split
  · exact (S.nonneg_direct z x).trans (le_max_left _ _)
  · exact S.nonneg_direct z x

/-- Base schedule after low raises and high-center offers, before the four
    extra twelfths at eligible low centers. -/
noncomputable def baseOffers : AllocationSchedule C :=
  { S with
    directSpokePay := fun z x =>
      if 4 ≤ M.demand z then
        if x ∈ M.units ∧ directOwner S z x then highOffer S z x else 0
      else lowDirect S z x
    deferredListPay := fun z x =>
      if 4 ≤ M.demand z then
        if x ∈ M.units ∧ ¬ directOwner S z x then highOffer S z x else 0
      else S.deferredListPay z x
    nonneg_direct := by
      intro z x
      split_ifs <;> first | exact high_offer_nonneg S z x | exact le_rfl | exact low_direct_nonneg S z x
    nonneg_deferred := by
      intro z x
      split_ifs <;> first | exact high_offer_nonneg S z x | exact le_rfl | exact S.nonneg_deferred z x
    support_centers := by
      intro z x h
      by_cases hz : 4 ≤ M.demand z
      · have hx := h.resolve_left (not_not.mpr (mem_filter.mpr
          ⟨mem_univ _, show 3 ≤ M.demand z by omega⟩))
        simp [hz, hx]
      · have hn : ¬(z ∈ M.lowCenters ∧ x ∈ M.units ∧ directOwner S z x) := by
          rintro ⟨hl, hx, _⟩
          have hd : M.demand z = 3 := (mem_filter.mp hl).2
          exact h.elim (fun hh => hh (mem_filter.mpr ⟨mem_univ _, hd.ge⟩)) (fun hh => hh hx)
        simpa only [hz, lowDirect, hn, ↓reduceIte] using S.support_centers z x h
    direct_adj := by
      intro z x hn
      simp [lowDirect, directOwner, hn, S.direct_adj z x hn] }

lemma extend_payment (z x : M.Vert) (hz : 4 ≤ M.demand z) (hx : x ∈ M.units) :
    (baseOffers S).directSpokePay z x + (baseOffers S).deferredListPay z x = highOffer S z x := by
  by_cases h : directOwner S z x <;> simp [baseOffers, hz, hx, h]

lemma extend_direct {z x : M.Vert} (hz : 4 ≤ M.demand z) (hx : M.IsUnitVert x)
    (ho : directOwner S z x) :
    (baseOffers S).directSpokePay z x = highOffer S z x := by
  simp [baseOffers, hz, ho, LoadedMinFailure.units, hx]

lemma extend_low_payment {z x : M.Vert} (hz : z ∈ M.lowCenters) (hx : x ∈ M.units)
    (ho : directOwner S z x) :
    (lowSixths C z x : ℚ) / 6 ≤ (baseOffers S).directSpokePay z x := by
  have he : M.demand z = 3 := (mem_filter.mp hz).2
  simp only [baseOffers, he, show ¬(4 : ℤ) ≤ 3 by decide, ↓reduceIte, lowDirect, hz, hx,
    ho, and_self]
  exact le_max_right _ _

lemma extend_four (z : M.Vert) (hz : M.demand z = 4) (hh : S.reservationCountAt z ≤ 1) :
    fourAccount (baseOffers S) z := by
  refine ⟨hh, fun x hx => ?_⟩
  rw [extend_payment S z x hz.ge hx]
  exact le_of_eq (ite_eq_left hz)

lemma extend_high (z : M.Vert) (hz : 5 ≤ M.demand z) :
    highAccount (baseOffers S) z := by
  intro x hx
  rw [extend_payment S z x (by omega) hx]
  exact le_of_eq (ite_eq_right (show M.demand z ≠ 4 by omega))

/-- In twenty-fourths, a center of demand four gives six extra points above
    three per non-mate face, or four extra above four per non-mate face.
    Larger demands give eight extra above four per non-mate face. -/
noncomputable def extraPoints (C : TwoLayerCompletion M) (x : M.Vert)
    (q : ℕ) (z : M.Vert) : ℕ :=
  if 5 ≤ M.demand z then 8 else if M.demand z = 4 then 12 - 2 * q
  else 4 * (lowSixths C z x - (C.spokeOrigFaces x z - (flanks C x z ∩ M.units).card))

lemma spoke_points (x : M.Vert) (hx : x ∈ M.units)
    (hp : x ∉ S.prelim.fourPathOwners) (ht : x ∉ S.prelim.identTriOwners)
    (q : ℕ) (hq : q = 3 ∨ q = 4) (z : M.Vert) (hz : z ∈ M.centers) (ha : M.Y.Adj x z) :
    ((q * C.spokeOrigFaces x z + extraPoints C x q z : ℕ) : ℚ) ≤
      24 * ((baseOffers S).directSpokePay z x + (baseOffers S).deferredListPay z x) +
        ((q * (flanks C x z ∩ M.units).card : ℕ) : ℚ) := by
  classical
  have hj := spoke_bound C x z
  by_cases high : 4 ≤ M.demand z
  · have hf := flank_halves C (mem_filter.mp hx).2 ha
    have hc : (flanks C x z ∩ M.units).card ≤ C.spokeOrigFaces x z :=
      (card_le_card inter_subset_left).trans_eq (flank_card C x z)
    have ho : highOffer S z x ≤
        (baseOffers S).directSpokePay z x + (baseOffers S).deferredListPay z x := by
      exact (extend_payment S z x high hx).symm.le
    by_cases hz4 : M.demand z = 4
    · have num : ((q * C.spokeOrigFaces x z + extraPoints C x q z : ℕ) : ℚ) ≤
          ((3 * centerHalves C z x + q * (flanks C x z ∩ M.units).card : ℕ) : ℚ) := by
        apply Nat.cast_le.mpr
        simp only [extraPoints, hz4, show ¬(5 : ℤ) ≤ 4 by decide, ↓reduceIte]
        rcases hq with rfl | rfl <;> omega
      have rate : (centerHalves C z x : ℚ) / 8 ≤ highOffer S z x := by
        simp only [highOffer, hz4, ↓reduceIte, fourPrice]
        split_ifs <;> linarith
      push_cast at num ⊢
      linarith only [rate, num, ho]
    · have h5 : 5 ≤ M.demand z := by omega
      have num : ((q * C.spokeOrigFaces x z + extraPoints C x q z : ℕ) : ℚ) ≤
          ((4 * centerHalves C z x + q * (flanks C x z ∩ M.units).card : ℕ) : ℚ) := by
        apply Nat.cast_le.mpr
        simp only [extraPoints, h5, ↓reduceIte]
        rcases hq with rfl | rfl <;> omega
      simp only [highOffer, hz4, ↓reduceIte] at ho
      push_cast at num ⊢
      linarith only [num, ho]
  have h3 : 3 ≤ M.demand z := (mem_filter.mp hz).2
  have hl : z ∈ M.lowCenters := mem_filter.mpr ⟨mem_univ _, show M.demand z = 3 by omega⟩
  have hd := extend_low_payment S hl hx ⟨ha.symm, Or.inr (Or.inr ⟨hp, ht⟩)⟩
  have num : ((q * C.spokeOrigFaces x z + extraPoints C x q z : ℕ) : ℚ) ≤
      ((4 * lowSixths C z x + q * (flanks C x z ∩ M.units).card : ℕ) : ℚ) := by
    apply Nat.cast_le.mpr
    have hb := low_sixths_basic C z x
    simp only [extraPoints, show ¬5 ≤ M.demand z by omega, show M.demand z ≠ 4 by omega,
      ↓reduceIte]
    rcases hq with rfl | rfl <;> omega
  push_cast at num ⊢
  linarith only [num, hd, (baseOffers S).nonneg_deferred z x]

def enoughPoints (C : TwoLayerCompletion M) (x : M.Vert) : Prop :=
  ∃ q : ℕ, (q = 3 ∨ q = 4) ∧
    24 * C.deficit x + q * (2 * C.f x + 2 * M.unitDeg x) ≤
      q * (2 * (M.centers.filter (M.Y.Adj x)).card) +
        ∑ z ∈ M.centers.filter (M.Y.Adj x), extraPoints C x q z

lemma points_cover (x : M.Vert) (hx : x ∈ M.units)
    (hp : x ∉ S.prelim.fourPathOwners) (ht : x ∉ S.prelim.identTriOwners)
    (suff : enoughPoints C x) : (C.deficit x : ℚ) ≤
      ∑ z ∈ M.centers, ((baseOffers S).directSpokePay z x + (baseOffers S).deferredListPay z x) := by
  obtain ⟨q, hq, h⟩ := suff
  let N := M.centers.filter (M.Y.Adj x)
  have hf := center_face_count C x
  have hm' := mate_flanks C x
  have cost : 24 * C.deficit x + (∑ z ∈ N, q * (flanks C x z ∩ M.units).card) ≤
      ∑ z ∈ N, (q * C.spokeOrigFaces x z + extraPoints C x q z) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    dsimp only [N]
    rcases hq with rfl | rfl <;> omega
  have credit := sum_le_sum (s := N) (fun z hz =>
    spoke_points S x hx hp ht q hq z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
  let T := baseOffers S
  have upper : (∑ z ∈ N, (T.directSpokePay z x + T.deferredListPay z x)) ≤
      ∑ z ∈ M.centers, (T.directSpokePay z x + T.deferredListPay z x) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun z _ _ => add_nonneg (T.nonneg_direct z x) (T.nonneg_deferred z x))
  rw [sum_add_distrib (f := fun z => 24 *
    ((baseOffers S).directSpokePay z x + (baseOffers S).deferredListPay z x)),
    ← mul_sum] at credit
  have c := Nat.cast_le (α := ℚ) |>.mpr cost
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_sum] at c
  dsimp only [T] at upper
  linarith only [upper, c, credit]

/-- Bonus in sixths above the rate of one sixth per non-mate face.
    At high centers use the guaranteed minimum bonus. -/
noncomputable def bonusSixths (C : TwoLayerCompletion M) (x : M.Vert) : ℕ :=
  ∑ z ∈ M.centers.filter (M.Y.Adj x),
    if 5 ≤ M.demand z then 2 else if M.demand z = 4 then 1
    else lowSixths C z x - (C.spokeOrigFaces x z - (flanks C x z ∩ M.units).card)

lemma weight_bound (C : TwoLayerCompletion M) (x : M.Vert)
    (h : ¬ enoughPoints C x) :
    2 * (M.centers.filter (M.Y.Adj x)).card + bonusSixths C x <
      6 * C.deficit x + 2 * C.f x + 2 * M.unitDeg x := by
  have he : (∑ z ∈ M.centers.filter (M.Y.Adj x), extraPoints C x 4 z) =
      4 * bonusSixths C x := by
    unfold bonusSixths
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    unfold extraPoints
    split_ifs <;> omega
  by_contra! hn
  apply h
  refine ⟨4, Or.inr rfl, ?_⟩
  rw [he]
  omega

noncomputable def crowdedCount (M : LoadedMinFailure D) (x : M.Vert) : ℕ :=
  ((M.centers.filter (M.Y.Adj x)).filter (fun z => M.IsLowCenter z ∧ 4 ≤ M.unitDeg z)).card

/-- Each uncrowded neighbor has at least one bonus sixth. In particular
    an isolated closed five-center unit can only fall short if at least
    four of its centers are low with at least four unit neighbors. -/
lemma bonus_count (C : TwoLayerCompletion M) (x : M.Vert) :
    (M.centers.filter (M.Y.Adj x)).card ≤ bonusSixths C x + crowdedCount M x := by
  let N := M.centers.filter (M.Y.Adj x)
  have he : N.card = ∑ _z ∈ N, 1 := by simp
  unfold bonusSixths crowdedCount
  refine le_trans he.le ?_
  rw [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  have hd : 3 ≤ M.demand z := (mem_filter.mp (mem_filter.mp hz).1).2
  have hj := spoke_bound C x z
  unfold LoadedMinFailure.IsLowCenter lowSixths
  dsimp only
  split_ifs <;> omega

/-- Open triples still needing a special offer have a low neighbor.
    Closed owners with three, four and five centers have progressively
    smaller upper bounds on the total bonus from their neighbors. -/
def needsExtra (C : TwoLayerCompletion M) (x : M.Vert) : Prop :=
  let N := M.centers.filter (M.Y.Adj x)
  (C.IsOpenUnit x ∧ N.card = 3 ∧ (∃ z ∈ N, M.IsLowCenter z) ∧
    bonusSixths C x ≤ 1 + 2 * M.unitDeg x ∧ 2 ≤ crowdedCount M x + 2 * M.unitDeg x) ∨
  (C.IsClosedUnit x ∧ 3 ≤ N.card ∧ N.card ≤ 5 ∧
    2 * N.card + bonusSixths C x ≤ 11 + 2 * M.unitDeg x ∧
    3 * N.card ≤ 11 + crowdedCount M x + 2 * M.unitDeg x)

lemma extra_cases (C : TwoLayerCompletion M) (x : M.Vert) (h : ¬ enoughPoints C x)
    (hc : C.IsOpenUnit x ∧ (M.centers.filter (M.Y.Adj x)).card = 3 ∨
      C.IsClosedUnit x ∧ 3 ≤ (M.centers.filter (M.Y.Adj x)).card ∧
        (M.centers.filter (M.Y.Adj x)).card ≤ 5) : needsExtra C x := by
  have hw := weight_bound C x h
  have hb := bonus_count C x
  unfold TwoLayerCompletion.deficit at hw
  rcases hc with ⟨ho, h3⟩ | ⟨hc, hlo, hhi⟩
  · have hf := ho.2.1
    refine Or.inl ⟨ho, h3, ?_, by omega, by omega⟩
    by_contra! hn
    let N := M.centers.filter (M.Y.Adj x)
    have he : N.card * 6 ≤ ∑ z ∈ N, extraPoints C x 3 z := by
      rw [← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro z hz
      have hd : 3 ≤ M.demand z := (mem_filter.mp (mem_filter.mp hz).1).2
      have hne : M.demand z ≠ 3 := hn z hz
      unfold extraPoints
      split_ifs <;> omega
    have hm := unit_deg_le_one ho.1
    apply h
    refine ⟨3, Or.inl rfl, ?_⟩
    unfold TwoLayerCompletion.deficit
    dsimp only [N] at he
    omega
  · have hf := hc.2.1
    exact Or.inr ⟨hc, hlo, hhi, by omega, by omega⟩

/-- Two requests for an empty layer order and one for a member of J. -/
noncomputable def ordinaryInsertion (C : TwoLayerCompletion M) (x : M.Vert) : ℚ :=
  (if x ∈ C.setE0 then 2 else 0) + (if x ∈ C.setJ then 1 else 0)

/-- The amount still to be booked after using the center positions.
    Identical-triangle owners must be covered by deferred payments and
    insertions alone. The other exceptional owners may use both accounts. -/
noncomputable def extraInsertion (x : M.Vert) : ℚ :=
  if x ∈ M.units ∧ x ∉ C.setE0 ∧ x ∉ C.setJ then
    if x ∈ S.prelim.identTriOwners then
      max 0 ((C.deficit x : ℚ) - ∑ z ∈ M.centers, S.deferredListPay z x)
    else if needsExtra C x ∧ x ∉ S.prelim.fourPathOwners then
      max 0 ((C.deficit x : ℚ) - ∑ z ∈ M.centers, (S.directSpokePay z x + S.deferredListPay z x))
    else 0
  else 0

noncomputable def reliefNeeded (z : M.Vert) : ℚ :=
  if z ∈ M.lowCenters then max 0 (S.rawCenterSpend z - 2) else 0

lemma ordinary_nonneg (C : TwoLayerCompletion M) (x : M.Vert) :
    0 ≤ ordinaryInsertion C x := by
  unfold ordinaryInsertion
  split_ifs <;> norm_num

lemma extra_nonneg (x : M.Vert) : 0 ≤ extraInsertion S x := by
  unfold extraInsertion
  split_ifs <;> first | exact le_rfl | exact le_max_left _ _

lemma ordinary_cost (C : TwoLayerCompletion M) :
    (∑ x ∈ M.units, ordinaryInsertion C x) =
      2 * (C.setE0.card : ℚ) + (C.setJ.card : ℚ) := by
  have e : M.units.filter (· ∈ C.setE0) = C.setE0 := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp h).1))
  have j : M.units.filter (· ∈ C.setJ) = C.setJ := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp h).1))
  unfold ordinaryInsertion
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, e, j]
  simp [mul_comm]

lemma empty_cost (C : TwoLayerCompletion M) (sys : ∀ ℓ, LayerRequestSystem C ℓ) :
    2 * C.setE0.card ≤ ∑ ℓ : Fin 2, (sys ℓ).eReqs.card := by
  classical
  have he (ℓ : Fin 2) : (sys ℓ).eReqs.card =
      ∑ x ∈ M.units, if deg (C.layerGraph ℓ) x = 0 then 2 else 0 := by
    rw [(sys ℓ).eReqs_eq, card_filter, Fintype.sum_prod_type, LoadedMinFailure.units, sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : M.IsUnitVert x <;> simp [h]
  rw [Fin.sum_univ_two, he, he, ← sum_add_distrib, TwoLayerCompletion.setE0, card_filter, mul_sum]
  apply sum_le_sum
  intro x _
  split_ifs <;> omega

/-- Slots left after the two automatic request families. -/
noncomputable def additionalSlots (ℓ : Fin 2) : ℚ :=
  ((S.reqSys ℓ).hUnits.card : ℚ) + (S.reqSys ℓ).gReqs.card +
    (S.reqSys ℓ).cSectors.card + ((S.reqSys ℓ).dDoubles.card : ℚ) / 3

def bookingsFit : Prop :=
  C.setJ ⊆ (S.reqSys 0).jUnits ∪ (S.reqSys 1).jUnits ∧
    (∑ x ∈ M.units, extraInsertion S x) + (∑ z ∈ M.lowCenters, reliefNeeded S z) ≤
      ∑ ℓ, additionalSlots S ℓ

/-- A request contributes to at most one owner. -/
lemma count_disjoint_lists {A B : Type*} (U : Finset A) (R : Finset B)
    (p : A → B → Prop) [∀ x, DecidablePred (p x)]
    (hu : ∀ x ∈ U, ∀ y ∈ U, ∀ r ∈ R, p x r → p y r → x = y) :
    (∑ x ∈ U, ((R.filter (p x)).card : ℚ)) ≤ R.card := by
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  simp only [card_filter]
  rw [sum_comm]
  have eq : R.card = ∑ _ ∈ R, 1 := by simp
  refine le_trans ?_ eq.ge
  apply sum_le_sum
  intro r hr
  rw [← card_filter]
  apply card_le_one.mpr
  intro x hx y hy
  exact hu x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 r hr
    (mem_filter.mp hx).2 (mem_filter.mp hy).2

lemma single_owner {x y w : M.Vert} (hx : x ∈ M.units)
    (h : M.IsPrivateTo w x) (k : M.IsPrivateTo w y) : x = y :=
  (k x (mem_filter.mp hx).2).mp ((h x (mem_filter.mp hx).2).mpr rfl)

/-- A booking pays at most one. A transition or a private-member request
    pays a third to its double's unique unit owner. -/
noncomputable def ownerCredit (ℓ : Fin 2) (x : M.Vert) : ℚ :=
  let R := S.reqSys ℓ
  (if x ∈ R.hUnits then 1 else 0) +
    ((R.gReqs.filter (fun d => M.IsPrivateTo d.fst x)).card : ℚ) / 3 +
    ((R.dDoubles.filter (fun w => M.IsPrivateTo w x)).card : ℚ) / 3

noncomputable def reliefCredit (ℓ : Fin 2) (z : M.Vert) : ℚ :=
  (((S.reqSys ℓ).cSectors.filter (fun d => d.fst = z)).card : ℚ) / 6

lemma credit_cost (ℓ : Fin 2) :
    (∑ x ∈ M.units, ownerCredit S ℓ x) + (∑ z ∈ M.lowCenters, reliefCredit S ℓ z) ≤
      additionalSlots S ℓ := by
  classical
  let R := S.reqSys ℓ
  have hc := count_disjoint_lists M.lowCenters R.cSectors (fun z d => d.fst = z)
    (fun _ _ _ _ _ _ h k => h.symm.trans k)
  have hg := count_disjoint_lists M.units R.gReqs (fun x d => M.IsPrivateTo d.fst x)
    (fun _ hx _ _ _ _ => single_owner hx)
  have hd := count_disjoint_lists M.units R.dDoubles (fun x w => M.IsPrivateTo w x)
    (fun _ hx _ _ _ _ => single_owner hx)
  have hh : (∑ x ∈ M.units, if x ∈ R.hUnits then (1 : ℚ) else 0) ≤ R.hUnits.card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (card_le_card (fun x hx => (mem_filter.mp hx).2))
  simp only [ownerCredit, reliefCredit, additionalSlots, sum_add_distrib, div_eq_mul_inv,
    ← sum_mul]
  dsimp only [R] at hc hg hd hh
  linarith only [hc, hg, hd, hh, Nat.cast_nonneg (α := ℚ) (S.reqSys ℓ).cSectors.card,
    Nat.cast_nonneg (α := ℚ) (S.reqSys ℓ).gReqs.card]

lemma booking_cost (h : bookingsFit S) :
    (∑ x ∈ M.units, (ordinaryInsertion C x + extraInsertion S x)) +
      (∑ z ∈ M.lowCenters, reliefNeeded S z) ≤
      ∑ ℓ : Fin 2,
        ((((S.reqSys ℓ).eReqs.card + (S.reqSys ℓ).jUnits.card + (S.reqSys ℓ).hUnits.card +
           (S.reqSys ℓ).gReqs.card + (S.reqSys ℓ).cSectors.card : ℕ) : ℚ) +
          ((S.reqSys ℓ).dDoubles.card : ℚ) / 3) := by
  obtain ⟨hj, he⟩ := h
  have hJ := Nat.cast_le (α := ℚ) |>.mpr ((card_le_card hj).trans (card_union_le _ _))
  have hE := Nat.cast_le (α := ℚ) |>.mpr (empty_cost C S.reqSys)
  rw [sum_add_distrib, ordinary_cost, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, additionalSlots] at he hE
  push_cast at hE hJ ⊢
  linarith only [hE, hJ, he]

/-- On a preliminary four-double path the four private doubles each
    supply at least eight contacts. We count contacts separately at
    each recipient, even when their center sets overlap. -/
def pathContacts (x : M.Vert) : Prop :=
  x ∈ M.units ∧
  (∀ z, (x,z) ∉ S.unitReservations ∧ (x,z) ∉ S.prelim.sixContactGroups) ∧
  ∃ A : Finset M.Vert, A.card = 4 ∧
    (∀ w ∈ A, M.IsDoubleVert w ∧ M.IsPrivateTo w x ∧
      8 ≤ (M.centers.filter (M.Y.Adj w)).card) ∧
    ∀ z ∈ M.lowCenters, ((A.filter (M.Y.Adj z)).card : ℚ) / 16 ≤ S.deferredListPay z x

lemma private_halves (C : TwoLayerCompletion M) (z x : M.Vert)
    (A : Finset M.Vert) (hd : ∀ w ∈ A, M.IsDoubleVert w ∧ M.IsPrivateTo w x) :
    2 * (A.filter (M.Y.Adj z)).card ≤ centerHalves C z x := by
  classical
  let F := A.filter (M.Y.Adj z)
  have sub : F ⊆ NFinset M.Y z :=
    fun w hw => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hw).2
  have he (w) (hw : w ∈ F) : spokeHalves C z w x = 2 := by
    obtain ⟨hd, hp⟩ := hd w (mem_filter.mp hw).1
    have hn : ¬ M.IsUnitVert w := by
      change M.demand w = 2 at hd
      change M.demand w ≠ 1
      omega
    simp [spokeHalves, hn, show wholeClaim M z w x from Or.inl hp]
  have h := sum_le_sum_of_subset (f := fun w => spokeHalves C z w x) sub
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm] at h
  exact h

lemma path_payment (x : M.Vert) (hx : x ∈ S.prelim.fourPathOwners)
    (hp : pathContacts S x) : 2 ≤ ∑ z ∈ M.centers, (baseOffers S).deferredListPay z x := by
  classical
  obtain ⟨hu, hfree, A, ha, hd, hl⟩ := hp
  have count : 32 ≤ ∑ z ∈ M.centers, (A.filter (M.Y.Adj z)).card := by
    have h : (∑ _ ∈ A, 8) ≤ ∑ w ∈ A, (M.centers.filter (M.Y.Adj w)).card :=
      sum_le_sum fun w hw => (hd w hw).2.2
    rw [sum_const, smul_eq_mul, ha] at h
    simp only [card_filter] at h ⊢
    rw [sum_comm]
    refine h.trans_eq (sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_)
    rw [adj_comm]
  have each (z) (hz : z ∈ M.centers) : ((A.filter (M.Y.Adj z)).card : ℚ) / 16 ≤
      (baseOffers S).deferredListPay z x := by
    by_cases h4 : 4 ≤ M.demand z
    · have ho : ¬ directOwner S z x := by
        simp [directOwner, (hfree z).1, (hfree z).2, hx]
      simp only [baseOffers, h4, hu, ho, not_false_eq_true, and_self, ↓reduceIte]
      have n := private_halves C z x A (fun w hw => ⟨(hd w hw).1, (hd w hw).2.1⟩)
      have n' := Nat.cast_le (α := ℚ) |>.mpr n
      push_cast at n'
      have nn : (0 : ℚ) ≤ centerHalves C z x := Nat.cast_nonneg _
      unfold highOffer fourPrice
      split_ifs <;> linarith only [nn, n']
    · have h3 : 3 ≤ M.demand z := (mem_filter.mp hz).2
      have hz' : z ∈ M.lowCenters :=
        mem_filter.mpr ⟨mem_univ _, show M.demand z = 3 by omega⟩
      simpa only [baseOffers, h4, ↓reduceIte] using hl z hz'
  have h := sum_le_sum each
  have n := Nat.cast_le (α := ℚ) |>.mpr count
  push_cast at n
  simp only [div_eq_mul_inv, ← sum_mul] at h
  linarith only [n, h]

/-- The additional choices at low centers. Single contacts and triangle
    positions are recorded separately because they have different rates. -/
structure LowLists (M : LoadedMinFailure D) where
  raises : Finset (M.Vert × M.Vert)
  singles : M.Vert → M.Vert → Finset M.Vert
  triples : M.Vert → M.Vert → ℕ
  sides : M.Vert → M.Vert → ℕ

noncomputable def listPay (L : LowLists M) (z x : M.Vert) : ℚ :=
  if M.unitDeg z = 0 ∨ 6 ≤ M.centerDeg z then
    ((L.singles z x).card + 3 * (L.triples z x : ℚ)) / 9
  else ((L.singles z x).card : ℚ) / 16 + (L.sides z x : ℚ) / 18

lemma list_min (L : LowLists M) (z x : M.Vert) :
    ((L.singles z x).card : ℚ) / 16 ≤ listPay L z x := by
  unfold listPay
  split
  · linarith only [Nat.cast_nonneg (α := ℚ) (L.singles z x).card,
      Nat.cast_nonneg (α := ℚ) (L.triples z x)]
  · exact le_add_of_nonneg_right (by positivity)

/-- Fill the low-center rows before pricing the high positions and
    booking any insertion requests. -/
noncomputable def seed (P : PreliminaryClassification C)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ) (R : Finset (M.Vert × M.Vert))
    (hR : P.prelimReservations ⊆ R) (L : LowLists M) : AllocationSchedule C where
  reqSys := sys
  prelim := P
  unitReservations := R
  prelim_res_sub := hR
  directSpokePay := fun z x =>
    if z ∈ M.lowCenters ∧ x ∈ M.units ∧ M.Y.Adj z x ∧ (x,z) ∈ L.raises then 1 / 2 else 0
  deferredListPay := fun z x =>
    if z ∈ M.lowCenters ∧ x ∈ M.units then listPay L z x else 0
  insertUnitPay := fun _ => 0
  lowSectorRelief := fun _ => 0
  nonneg_direct := fun _ _ => by split <;> norm_num
  nonneg_deferred := by
    intro z x
    split
    · exact le_trans (by positivity) (list_min L z x)
    · exact le_rfl
  nonneg_insert := fun _ => le_rfl
  nonneg_relief := fun _ => le_rfl
  support_centers := by
    intro z x h
    have hn : ¬(z ∈ M.lowCenters ∧ x ∈ M.units) := by
      rintro ⟨hz, hx⟩
      have he : M.demand z = 3 := (mem_filter.mp hz).2
      exact h.elim (fun h => h (mem_filter.mpr ⟨mem_univ _, he.ge⟩)) (fun h => h hx)
    split_ifs <;> tauto
  direct_adj := fun _ _ hn => by simp [hn]
  support_insert := fun _ _ => rfl
  relief_low_only := fun _ _ => rfl
  relief_bound := fun _ _ => by norm_num
  insert_budget_accounting := by
    simp only [sum_const_zero, add_zero]
    apply sum_nonneg
    intro ℓ _
    positivity

noncomputable def directSixths (P : PreliminaryClassification C)
    (R : Finset (M.Vert × M.Vert)) (L : LowLists M) (z x : M.Vert) : ℕ :=
  if M.Y.Adj z x then
    max (if (x,z) ∈ L.raises then 3 else 0)
      (if (x,z) ∈ R ∨ (x,z) ∈ P.sixContactGroups ∨
          (x ∉ P.fourPathOwners ∧ x ∉ P.identTriOwners)
        then lowSixths C z x else 0)
  else 0

lemma seed_direct (P : PreliminaryClassification C)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ) (R : Finset (M.Vert × M.Vert))
    (hR : P.prelimReservations ⊆ R) (L : LowLists M)
    (z x : M.Vert) (hz : z ∈ M.lowCenters) (hx : x ∈ M.units) :
    (baseOffers (seed P sys R hR L)).directSpokePay z x =
      (directSixths P R L z x : ℚ) / 6 := by
  have he : M.demand z = 3 := (mem_filter.mp hz).2
  simp only [baseOffers, he, show ¬(4 : ℤ) ≤ 3 by decide, ↓reduceIte,
    lowDirect, directOwner, seed, hz, hx, true_and, directSixths]
  by_cases ha : M.Y.Adj z x
  · simp only [ha, true_and, ↓reduceIte]
    split_ifs <;> rw [Nat.cast_max] <;> push_cast <;> simp only [max_def] <;>
      split_ifs <;> linarith [Nat.cast_nonneg (α := ℚ) (lowSixths C z x)]
  · simp [ha]

def fitsLow (P : PreliminaryClassification C) (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (R : Finset (M.Vert × M.Vert)) (L : LowLists M) (z : M.Vert) : Prop :=
  let h := ∑ x ∈ M.units, directSixths P R L z x
  let t := ∑ x ∈ M.units, L.triples z x
  let d := (∑ x ∈ M.units, (L.singles z x).card) + 3 * t
  let e := ∑ x ∈ M.units, L.sides z x
  ∃ a b c : ℕ, lowPositions (M.unitDeg z) (M.centerDeg z) (M.load z) h a b c d t e ∧
    (M.load z = 0 → tightRotation (M.unitDeg z) a b d →
      ∃ ℓ, ∃ u ∈ (sys ℓ).cSectors, u.fst = z)

/-- The whole spokes available at a center are disjoint between owners,
    and are disjoint from the unit and center spokes. -/
noncomputable def available (M : LoadedMinFailure D) (z x : M.Vert) : ℕ :=
  ((NFinset M.Y z ∩ M.doubles).filter fun w => wholeClaim M z w x).card

lemma available_bound (C : TwoLayerCompletion M) (z : M.Vert) :
    M.unitDeg z + M.centerDeg z + (∑ x ∈ M.units, available M z x) ≤ deg M.Y z := by
  classical
  let N := NFinset M.Y z
  have hd := count_disjoint_lists M.units (N ∩ M.doubles)
    (fun x w => wholeClaim M z w x) (fun x hx y hy w _ h k =>
      whole_unique (C := C) z w x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 h (Or.inl k))
  rw [← Nat.cast_sum, Nat.cast_le] at hd
  have e : N.card = deg M.Y z := by
    simp only [N, NFinset, card_neighborFinset_eq_degree, deg,
      Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have d₁ : Disjoint (N ∩ M.units) (N ∩ M.centers) := by
    refine Finset.disjoint_left.mpr fun w hu hc => ?_
    have a : M.demand w = 1 := (mem_filter.mp (mem_inter.mp hu).2).2
    have b : 3 ≤ M.demand w := (mem_filter.mp (mem_inter.mp hc).2).2
    omega
  have d₂ : Disjoint ((N ∩ M.units) ∪ (N ∩ M.centers)) (N ∩ M.doubles) := by
    refine Finset.disjoint_left.mpr fun w hu hc => ?_
    have a : M.demand w = 2 := (mem_filter.mp (mem_inter.mp hc).2).2
    rcases mem_union.mp hu with h | h
    · have b : M.demand w = 1 := (mem_filter.mp (mem_inter.mp h).2).2
      omega
    · have b : 3 ≤ M.demand w := (mem_filter.mp (mem_inter.mp h).2).2
      omega
  have sub : (N ∩ M.units) ∪ (N ∩ M.centers) ∪ (N ∩ M.doubles) ⊆ N :=
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
  have k := card_le_card sub
  rw [card_union_of_disjoint d₂, card_union_of_disjoint d₁, e] at k
  exact (Nat.add_le_add_left hd _).trans k

lemma count_unit_spokes (M : LoadedMinFailure D) (z : M.Vert) :
    (∑ x ∈ M.units, if M.Y.Adj z x then 1 else 0) = M.unitDeg z := by
  rw [← card_filter]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, mem_inter, NFinset, mem_neighborFinset, and_comm]

noncomputable def lowRate (l : ℕ) : ℕ :=
  if l = 1 then 8 else if l = 2 then 4 else if l = 3 then 3 else 2

lemma one_spoke_counts (P : PreliminaryClassification C)
    (R : Finset (M.Vert × M.Vert)) (L : LowLists M) (z x : M.Vert) (hx : x ∈ M.units) :
    let u : ℕ := if M.Y.Adj z x then 1 else 0
    let q := directSixths P R L z x
    let a : ℕ := if 4 ≤ M.unitDeg z ∧ q = 3 then 1 else 0
    let b : ℕ := if q = 2 then 1 else 0
    let c : ℕ := if q = 1 then 1 else 0
    q ≤ lowRate (M.unitDeg z) * u + a ∧ a + b + c ≤ u ∧
    (5 ≤ M.unitDeg z → q = 3 * a + 2 * b + c) := by
  have hj := spoke_bound C x z
  by_cases ha : M.Y.Adj z x
  · have hp : 0 < M.unitDeg z := card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ha, hx⟩⟩
    have hh : directSixths P R L z x ≤ max 3 (lowSixths C z x) := by
      simp only [directSixths, ha, ↓reduceIte]
      exact max_le_max (by split <;> omega) (by split <;> omega)
    have hmax : max 3 (lowSixths C z x) ≤
        if M.unitDeg z = 1 then 8 else if M.unitDeg z = 2 then 4 else 3 := by
      unfold lowSixths
      dsimp only
      split_ifs <;> omega
    simp only [ha, ↓reduceIte, mul_one, lowRate]
    split_ifs at hmax ⊢ <;> omega
  · simp [directSixths, ha]

/-- Local requirements on the lists. An exclusive raise uses two double
    spokes. At a crowded center each ordinary face needs a half-position.
    The remaining conditions track the free center sides and sector. -/
def compatibleLow (P : PreliminaryClassification C) (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (R : Finset (M.Vert × M.Vert)) (L : LowLists M) (z : M.Vert) : Prop :=
  let l := M.unitDeg z
  let q := directSixths P R L z
  let a := fun x => if 4 ≤ l ∧ q x = 3 then 1 else 0
  let b := fun x => if q x = 2 then 1 else 0
  let d := fun x => (L.singles z x).card + 3 * L.triples z x
  let h := ∑ x ∈ M.units, q x
  let A := ∑ x ∈ M.units, a x
  let B := ∑ x ∈ M.units, b x
  let D := ∑ x ∈ M.units, d x
  let e := ∑ x ∈ M.units, L.sides z x
  (∀ x ∈ M.units,
    2 * a x + d x ≤ available M z x ∧
    L.sides z x ≤ 6 * L.triples z x ∧
    (5 ≤ l → 2 * ((if M.Y.Adj z x then 1 else 0) + 2 * a x + b x + d x) +
      (if q x = 1 then 1 else 0) ≤ centerHalves C z x) ∧
    (6 ≤ l → M.load z = 0 → a x = 0)) ∧
  e ≤ 2 * M.centerDeg z ∧
  (l = 1 → 6 < h → 2 ≤ M.centerDeg z ∧ e + 2 * D ≤ 22) ∧
  (l = 2 → 4 < h → D ≤ 9) ∧
  (l = 3 → 6 < h → D ≤ 8 ∧ e + 2 * D + h ≤ 26) ∧
  (l = 4 → A = 3 → D = 3 → h ≤ 9) ∧
  (M.load z = 0 → tightRotation l A B D → ∃ ℓ, ∃ u ∈ (sys ℓ).cSectors, u.fst = z)

lemma compatible_fits (P : PreliminaryClassification C)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ) (R : Finset (M.Vert × M.Vert))
    (L : LowLists M) (z : M.Vert) (hz : z ∈ M.lowCenters)
    (hl : compatibleLow P sys R L z) : fitsLow P sys R L z := by
  let q := directSixths P R L z
  let a := fun x => if 4 ≤ M.unitDeg z ∧ q x = 3 then 1 else 0
  let b := fun x => if q x = 2 then 1 else 0
  let c := fun x => if q x = 1 then 1 else 0
  let A := ∑ x ∈ M.units, a x
  let B := ∑ x ∈ M.units, b x
  let F := ∑ x ∈ M.units, c x
  let d := (∑ x ∈ M.units, (L.singles z x).card) + 3 * ∑ x ∈ M.units, L.triples z x
  let h := ∑ x ∈ M.units, q x
  obtain ⟨cost, hπ, h₁, h₂, h₃, h₄, transfer⟩ := hl
  simp only [sum_add_distrib, ← mul_sum] at h₁ h₂ h₃ h₄ transfer
  have degz : deg M.Y z + M.load z = 13 := by
    have hd : M.demand z = 3 := (mem_filter.mp hz).2
    unfold LoadedMinFailure.demand at hd
    omega
  have total := sum_le_sum (s := M.units) fun x hx => (cost x hx).1
  have sides := sum_le_sum (s := M.units) fun x hx => (cost x hx).2.1
  have cnt := sum_le_sum (s := M.units) fun x hx => (one_spoke_counts P R L z x hx).2.1
  have rate := sum_le_sum (s := M.units) fun x hx => (one_spoke_counts P R L z x hx).1
  simp only [sum_add_distrib, ← mul_sum, count_unit_spokes] at total sides cnt rate
  change 2 * A + d ≤ _ at total
  change A + B + F ≤ M.unitDeg z at cnt
  change h ≤ lowRate (M.unitDeg z) * M.unitDeg z + A at rate
  have noA (hs : M.unitDeg z < 4) : A = 0 := by
    simp only [A, a, not_le.mpr hs, false_and, ↓reduceIte, sum_const_zero]
  refine ⟨A, B, F, ?_, transfer⟩
  change lowPositions _ _ _ h A B F d _ _
  refine ⟨?_, Nat.le_add_left _ _, sides, hπ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hv := available_bound C z
    omega
  · intro he
    rw [he, mul_zero] at rate
    have := noA (by omega)
    omega
  · intro he
    by_cases hs : h ≤ 6
    · exact Or.inl hs
    refine Or.inr ⟨?_, h₁ he (lt_of_not_ge hs)⟩
    rw [he, noA (by omega)] at rate
    exact rate
  · intro he
    by_cases hs : h ≤ 4
    · exact Or.inl hs
    refine Or.inr ⟨?_, h₂ he (lt_of_not_ge hs)⟩
    rw [he, noA (by omega)] at rate
    exact rate
  · intro he
    by_cases hs : h ≤ 6
    · exact Or.inl hs
    refine Or.inr ⟨?_, h₃ he (lt_of_not_ge hs)⟩
    rw [he, noA (by omega)] at rate
    exact rate
  · intro he
    rw [he] at rate
    exact ⟨by omega, rate, h₄ he⟩
  · intro he
    refine ⟨cnt, ?_, ?_, ?_⟩
    · have heq := sum_congr (s₁ := M.units) rfl
        (fun x hx => (one_spoke_counts P R L z x hx).2.2 he)
      simp only [sum_add_distrib, ← mul_sum] at heq
      exact heq.le
    · have hh := (sum_le_sum (s := M.units) fun x hx => (cost x hx).2.2.1 he).trans
        (center_halves_bound C z)
      simp only [sum_add_distrib, ← mul_sum, count_unit_spokes] at hh
      change 2 * (M.unitDeg z + 2 * A + B + d) + F ≤ 2 * deg M.Y z at hh
      omega
    · intro h6 hp
      exact sum_eq_zero fun x hx => (cost x hx).2.2.2 h6 hp

lemma seed_low (P : PreliminaryClassification C)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ) (R : Finset (M.Vert × M.Vert))
    (hR : P.prelimReservations ⊆ R) (L : LowLists M)
    (z : M.Vert) (hz : z ∈ M.lowCenters) (hp : fitsLow P sys R L z) :
    lowAccount (baseOffers (seed P sys R hR L)) z := by
  obtain ⟨a, b, c, pos, relief⟩ := hp
  refine ⟨_, a, b, c, _, _, _, pos, ?_, ?_, relief⟩
  · rw [Nat.cast_sum, div_eq_mul_inv, sum_mul]
    exact sum_le_sum fun x hx => by rw [seed_direct P sys R hR L z x hz hx, div_eq_mul_inv]
  · have he : M.demand z = 3 := (mem_filter.mp hz).2
    have hf (x) (hx : x ∈ M.units) :
        (baseOffers (seed P sys R hR L)).deferredListPay z x = listPay L z x := by
      simp only [baseOffers, seed, he, show ¬(4 : ℤ) ≤ 3 by decide, ↓reduceIte, hz, hx, and_self]
    rw [sum_congr rfl hf]
    unfold listPay
    by_cases h : M.unitDeg z = 0 ∨ 6 ≤ M.centerDeg z
    · simp only [h, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
        Nat.cast_ofNat, div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum, le_refl]
    · simp only [h, ↓reduceIte, Nat.add_sub_cancel,
        Nat.cast_sum, div_eq_mul_inv, ← sum_mul, sum_add_distrib, le_refl]

lemma seed_path (P : PreliminaryClassification C)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ) (R : Finset (M.Vert × M.Vert))
    (hR : P.prelimReservations ⊆ R) (L : LowLists M)
    (x : M.Vert) (hx : x ∈ M.units)
    (hfree : ∀ z, (x,z) ∉ R ∧ (x,z) ∉ P.sixContactGroups)
    (A : Finset M.Vert) (ha : A.card = 4)
    (hd : ∀ w ∈ A, M.IsDoubleVert w ∧ M.IsPrivateTo w x ∧
      8 ≤ (M.centers.filter (M.Y.Adj w)).card)
    (hl : ∀ z ∈ M.lowCenters, A.filter (M.Y.Adj z) ⊆ L.singles z x) :
    pathContacts (seed P sys R hR L) x := by
  refine ⟨hx, hfree, A, ha, hd, ?_⟩
  intro z hz
  simp only [seed, hx, hz, and_self, ↓reduceIte]
  refine le_trans ?_ (list_min L z x)
  gcongr
  exact hl z hz

/-- The transition count for an owner counts only private doubles. -/
noncomputable def transitions (sys : ∀ ℓ, LayerRequestSystem C ℓ) (x : M.Vert) : ℕ :=
  ∑ ℓ, ((sys ℓ).gReqs.filter (fun d => M.IsPrivateTo d.fst x)).card

lemma transition_credit (x : M.Vert) :
    (transitions S.reqSys x : ℚ) / 9 ≤ ∑ ℓ, ownerCredit S ℓ x := by
  unfold transitions
  rw [Nat.cast_sum, div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro ℓ _
  simp only [ownerCredit]
  have h := Nat.cast_nonneg (α := ℚ)
    (((S.reqSys ℓ).gReqs.filter (fun d => M.IsPrivateTo d.fst x)).card)
  have k := Nat.cast_nonneg (α := ℚ)
    (((S.reqSys ℓ).dDoubles.filter (fun w => M.IsPrivateTo w x)).card)
  split <;> linarith only [h, k]

/-- An identical-exterior triangle gives three private spokes at each
    exterior center. Each original side gives a payment of one eighteenth.
    Each broken transition replaces two sides. -/
def triangleContacts (P : PreliminaryClassification C)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ) (R : Finset (M.Vert × M.Vert))
    (L : LowLists M) (x : M.Vert) : Prop :=
  x ∈ M.units ∧ (∀ z, (x,z) ∉ R ∧ (x,z) ∉ P.sixContactGroups) ∧
  ∃ (A E : Finset M.Vert) (e : M.Vert → ℕ),
    A.card = 3 ∧ (∀ w ∈ A, M.IsDoubleVert w ∧ M.IsPrivateTo w x) ∧
    E ⊆ M.centers ∧ (∀ z ∈ E, (∀ w ∈ A, M.Y.Adj z w) ∧ e z ≤ 6 ∧
      (z ∈ M.lowCenters → 1 ≤ L.triples z x ∧ e z ≤ L.sides z x)) ∧
    18 * C.deficit x ≤ (∑ z ∈ E, e z) + 2 * transitions sys x

lemma seed_triangle (P : PreliminaryClassification C)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ) (R : Finset (M.Vert × M.Vert))
    (hR : P.prelimReservations ⊆ R) (L : LowLists M)
    (x : M.Vert) (hx : x ∈ P.identTriOwners) (hc : triangleContacts P sys R L x) :
    let T := seed P sys R hR L
    (C.deficit x : ℚ) ≤ (∑ z ∈ M.centers, (baseOffers T).deferredListPay z x) +
      ∑ ℓ, ownerCredit T ℓ x := by
  classical
  intro T
  obtain ⟨hu, hfree, A, E, e, ha, hd, hsub, he, count⟩ := hc
  have each (z) (hz : z ∈ E) : (e z : ℚ) / 18 ≤ (baseOffers T).deferredListPay z x := by
    obtain ⟨hw, hb, hl⟩ := he z hz
    have hb' : (e z : ℚ) ≤ 6 := by exact_mod_cast hb
    by_cases h4 : 4 ≤ M.demand z
    · have ho : ¬ directOwner T z x := by
        simp [T, directOwner, seed, (hfree z).1, (hfree z).2, hx]
      simp only [baseOffers, h4, hu, ho, not_false_eq_true, and_self, ↓reduceIte]
      have n := private_halves C z x A hd
      rw [filter_true_of_mem hw, ha] at n
      have n' : (6 : ℚ) ≤ centerHalves C z x := by exact_mod_cast n
      unfold highOffer fourPrice
      split_ifs <;> linarith only [hb', n']
    have h3 : 3 ≤ M.demand z := (mem_filter.mp (hsub hz)).2
    have hz' : z ∈ M.lowCenters := mem_filter.mpr ⟨mem_univ _, show M.demand z = 3 by omega⟩
    obtain ⟨ht, hs⟩ := hl hz'
    have ht' : (1 : ℚ) ≤ L.triples z x := by exact_mod_cast ht
    have hs' := Nat.cast_le (α := ℚ) |>.mpr hs
    simp only [T, baseOffers, h4, seed, hz', hu, and_self, ↓reduceIte, listPay]
    split <;> linarith only [ht', hs', hb', Nat.cast_nonneg (α := ℚ) (L.singles z x).card]
  have n := Nat.cast_le (α := ℚ) |>.mpr count
  push_cast at n
  have h := (sum_le_sum each).trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun z _ _ => (baseOffers T).nonneg_deferred z x))
  simp only [div_eq_mul_inv, ← sum_mul] at h
  have t := transition_credit T x
  change (transitions sys x : ℚ) / 9 ≤ _ at t
  linarith only [n, h, t]

/-- Add the extra twelfth to the four unit spokes of a qualifying low center. -/
noncomputable def extendOffers : AllocationSchedule C :=
  let T := baseOffers S
  { T with
    directSpokePay := fun z x => T.directSpokePay z x + if x ∈ M.units then bonusPrice M z x else 0
    nonneg_direct := by
      intro z x
      exact add_nonneg (T.nonneg_direct z x) (by split; exact bonus_nonneg M z x; exact le_rfl)
    support_centers := by
      intro z x h
      obtain ⟨l,r⟩ := T.support_centers z x h
      refine ⟨?_,r⟩
      rw [l,zero_add]
      split
      · next hx =>
          apply ite_eq_right
          rintro ⟨lo,_⟩
          have k : M.demand z = 3 := lo
          exact h.elim (fun hn => hn (mem_filter.mpr ⟨mem_univ _,k.ge⟩)) (fun hn => hn hx)
      · rfl
    direct_adj := by
      intro z x h
      simp [T.direct_adj z x h,bonusPrice,h] }

lemma bonus_direct (z x : M.Vert) :
    (baseOffers S).directSpokePay z x ≤ (extendOffers S).directSpokePay z x :=
  le_add_of_nonneg_right (by
    change 0 ≤ if x ∈ M.units then bonusPrice M z x else 0
    split
    · exact bonus_nonneg M z x
    · exact le_rfl)

lemma bonus_high (z x : M.Vert) (hz : 4 ≤ M.demand z) :
    (extendOffers S).directSpokePay z x = (baseOffers S).directSpokePay z x := by
  have n : ¬M.IsLowCenter z := by
    unfold LoadedMinFailure.IsLowCenter
    omega
  simp only [extendOffers,bonusPrice,n,false_and,↓reduceIte,ite_self,add_zero]

lemma bonus_sum (x : M.Vert) (hx : x ∈ M.units) :
    (∑ z ∈ M.centers, ((extendOffers S).directSpokePay z x + (extendOffers S).deferredListPay z x)) =
    (∑ z ∈ M.centers, ((baseOffers S).directSpokePay z x + (baseOffers S).deferredListPay z x)) +
      ∑ z ∈ M.centers, bonusPrice M z x := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun z _ => by simp only [extendOffers,hx,↓reduceIte,add_right_comm]

lemma bonus_gross (z : M.Vert) (hz : lowAccount (baseOffers S) z) :
    (extendOffers S).rawCenterSpend z ≤ 2 + 1 / 6 ∧
      (2 < (extendOffers S).rawCenterSpend z →
        ∃ ℓ, ∃ u ∈ (S.reqSys ℓ).cSectors, u.fst = z) := by
  let T := baseOffers S
  have eq : (extendOffers S).rawCenterSpend z =
      T.rawCenterSpend z + ∑ x ∈ M.units, bonusPrice M z x := by
    unfold AllocationSchedule.rawCenterSpend
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => by simp only [extendOffers,T,hx,↓reduceIte,add_right_comm]
  rw [eq]
  by_cases h : M.IsLowCenter z ∧ M.unitDeg z = 4 ∧ 3 ≤ M.load z ∧ 2 ≤ M.centerDeg z
  · obtain ⟨lo,l,p,π⟩ := h
    have cost : (∑ x ∈ M.units, bonusPrice M z x) = 1 / 3 := by
      have e : (M.units.filter (M.Y.Adj z)).card = 4 := by
        rw [card_filter,count_unit_spokes,l]
      simp only [bonusPrice,lo,l,p,π,true_and,← sum_filter,sum_const,nsmul_eq_mul,e]
      norm_num
    rw [cost]
    obtain ⟨m, a, b, c, d, t, e, pos, hd, hf, _⟩ := hz
    have hq := Nat.cast_le (α := ℚ) |>.mpr (bonus_bound pos l p π)
    have bound : T.rawCenterSpend z + 1 / 3 ≤ 2 := by
      rw [AllocationSchedule.rawCenterSpend,sum_add_distrib]
      unfold T
      split_ifs at hq hf <;> push_cast at hq <;> linarith only [hq,hd,hf]
    exact ⟨bound.trans (le_add_of_nonneg_right (by norm_num)),fun g => (g.not_ge bound).elim⟩
  · have zero (x) : bonusPrice M z x = 0 := by
      apply ite_eq_right
      exact fun ⟨lo,l,p,π,_⟩ => h ⟨lo,l,p,π⟩
    simp only [zero,sum_const_zero,add_zero]
    exact low_gross T z hz

/-- Data for the low centers, insertions, and the choice of private positions.
    Payments in the initial schedule at centers of demand four or higher are
    immaterial. They are recomputed from the available positions. -/
structure InitialAccounts : Prop where
  j : C.setJ ⊆ (S.reqSys 0).jUnits ∪ (S.reqSys 1).jUnits
  owners : ∀ x ∈ M.units, extraInsertion (extendOffers S) x ≤ ∑ ℓ, ownerCredit S ℓ x
  reservations : ∀ p ∈ S.unitReservations,
    M.IsIsolatedUnit p.1 ∧ 2 ≤ M.load p.1 ∧ M.IsHighCenter p.2 ∧
      M.load p.2 = 0 ∧ M.Y.Adj p.1 p.2 ∧
      ∃ A : Finset M.Vert, 2 ≤ A.card ∧
        ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj p.2 w ∧ M.IsPrivateTo w p.1
  six : ∀ p ∈ S.prelim.sixContactGroups,
    ∃ A : Finset M.Vert, 2 ≤ A.card ∧ (M.demand p.2 = 4 → 3 ≤ A.card) ∧
      ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj p.2 w ∧ wholeClaim M p.2 w p.1
  paths : ∀ x ∈ S.prelim.fourPathOwners, pathContacts S x
  triangles : S.prelim.identTriOwners ⊆ M.units
  low : ∀ z ∈ M.lowCenters, lowAccount (baseOffers S) z
  one : ∀ z ∈ M.centers, M.demand z = 4 → S.reservationCountAt z ≤ 1

/-- Simultaneous choices of positions and requests. Only the exceptional
    owners outside the preliminary lists need a separate point count. -/
structure OwnerLists (C : TwoLayerCompletion M) where
  P : PreliminaryClassification C
  sys : ∀ ℓ, LayerRequestSystem C ℓ
  R : Finset (M.Vert × M.Vert)
  hR : P.prelimReservations ⊆ R
  L : LowLists M
  j : C.setJ ⊆ (sys 0).jUnits ∪ (sys 1).jUnits
  reservations : ∀ p ∈ R,
    M.IsIsolatedUnit p.1 ∧ 2 ≤ M.load p.1 ∧ M.IsHighCenter p.2 ∧
      M.load p.2 = 0 ∧ M.Y.Adj p.1 p.2 ∧
      ∃ A : Finset M.Vert, 2 ≤ A.card ∧
        ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj p.2 w ∧ M.IsPrivateTo w p.1
  six : ∀ p ∈ P.sixContactGroups,
    ∃ A : Finset M.Vert, 2 ≤ A.card ∧ (M.demand p.2 = 4 → 3 ≤ A.card) ∧
      ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj p.2 w ∧ wholeClaim M p.2 w p.1
  paths : ∀ x ∈ P.fourPathOwners, x ∈ M.units ∧
    (∀ z, (x,z) ∉ R ∧ (x,z) ∉ P.sixContactGroups) ∧
    ∃ A : Finset M.Vert, A.card = 4 ∧
      (∀ w ∈ A, M.IsDoubleVert w ∧ M.IsPrivateTo w x ∧
        8 ≤ (M.centers.filter (M.Y.Adj w)).card) ∧
      ∀ z ∈ M.lowCenters, A.filter (M.Y.Adj z) ⊆ L.singles z x
  triangles : ∀ x ∈ P.identTriOwners, triangleContacts P sys R L x
  low : ∀ z ∈ M.lowCenters, compatibleLow P sys R L z
  one : ∀ z ∈ M.centers, M.demand z = 4 → ∀ x y, (x,z) ∈ R → (y,z) ∈ R → x = y
  exceptional : ∀ x ∈ M.units, x ∉ C.setE0 → x ∉ C.setJ →
    x ∉ P.fourPathOwners → x ∉ P.identTriOwners → needsExtra C x →
    let T := seed P sys R hR L
    (C.deficit x : ℚ) ≤
      (∑ z ∈ M.centers, ((extendOffers T).directSpokePay z x +
        (extendOffers T).deferredListPay z x)) + ∑ ℓ, ownerCredit T ℓ x

lemma seed_accounts (W : OwnerLists C) :
    InitialAccounts (seed W.P W.sys W.R W.hR W.L) := by
  let T := seed W.P W.sys W.R W.hR W.L
  refine ⟨W.j, ?_, W.reservations, W.six, ?_, fun x hx => (W.triangles x hx).1,
    fun z hz => seed_low _ _ _ _ _ z hz (compatible_fits _ _ _ _ z hz (W.low z hz)), ?_⟩
  · intro x hx
    have nn : 0 ≤ ∑ ℓ, ownerCredit T ℓ x :=
      le_trans (by positivity) (transition_credit T x)
    change extraInsertion (extendOffers T) x ≤ ∑ ℓ, ownerCredit T ℓ x
    unfold extraInsertion
    split
    · next h =>
        split
        · next ht =>
            apply max_le nn
            rw [sub_le_iff_le_add, add_comm]
            exact seed_triangle W.P W.sys W.R W.hR W.L x ht (W.triangles x ht)
        · next ht =>
            split
            · next he =>
                apply max_le nn
                rw [sub_le_iff_le_add, add_comm]
                exact W.exceptional x hx h.2.1 h.2.2 he.2 ht he.1
            · exact nn
    · exact nn
  · intro x hx
    obtain ⟨hu, hf, A, ha, hd, hl⟩ := W.paths x hx
    exact seed_path W.P W.sys W.R W.hR W.L x hu hf A ha hd hl
  · intro z hz h4
    apply card_le_one.mpr
    rintro ⟨x,a⟩ hp ⟨y,b⟩ hq
    obtain ⟨hx, ha⟩ := mem_filter.mp hp
    obtain ⟨hy, hb⟩ := mem_filter.mp hq
    change a = z at ha
    change b = z at hb
    subst a b
    exact Prod.ext (W.one z hz h4 x y hx hy) rfl

lemma local_bookings (hh : InitialAccounts S) : bookingsFit (extendOffers S) := by
  let T := extendOffers S
  have hrel (z : M.Vert) (hz : z ∈ M.lowCenters) :
      reliefNeeded T z ≤ ∑ ℓ, reliefCredit S ℓ z := by
    simp only [reliefNeeded, hz, ↓reduceIte]
    have hn (ℓ) : 0 ≤ reliefCredit S ℓ z := by unfold reliefCredit; positivity
    have nn := sum_nonneg (s := univ) (fun ℓ _ => hn ℓ)
    apply max_le nn
    by_cases h : T.rawCenterSpend z ≤ 2
    · exact (sub_nonpos.mpr h).trans nn
    obtain ⟨hg, ht⟩ := bonus_gross S z (hh.low z hz)
    obtain ⟨ℓ, u, hu, he⟩ := ht (lt_of_not_ge h)
    have hcount : 1 ≤ ((S.reqSys ℓ).cSectors.filter (fun d => d.fst = z)).card :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, he⟩⟩
    refine le_trans ?_ (single_le_sum (f := fun k => reliefCredit S k z)
      (fun k _ => hn k) (mem_univ ℓ))
    have hq := Nat.cast_le (α := ℚ) |>.mpr hcount
    rw [Nat.cast_one] at hq
    unfold reliefCredit
    linarith only [hg, hq]
  refine ⟨hh.j, (add_le_add (sum_le_sum hh.owners) (sum_le_sum hrel)).trans ?_⟩
  rw [sum_comm (s := M.units), sum_comm (s := M.lowCenters), ← sum_add_distrib]
  exact sum_le_sum fun ℓ _ => credit_cost S ℓ

noncomputable def funded (hh : InitialAccounts S) : AllocationSchedule C :=
  let T := extendOffers S
  { T with
    insertUnitPay := fun x => ordinaryInsertion C x + extraInsertion T x
    lowSectorRelief := reliefNeeded T
    nonneg_insert := fun x => add_nonneg (ordinary_nonneg C x) (extra_nonneg T x)
    nonneg_relief := by
      intro z
      unfold reliefNeeded
      split
      · exact le_max_left _ _
      · exact le_rfl
    support_insert := by
      intro x hx
      have he : x ∉ C.setE0 := fun h => hx (mem_filter.mp h).1
      have hj : x ∉ C.setJ := fun h => hx (mem_filter.mp h).1
      simp [ordinaryInsertion, he, hj, extraInsertion, hx]
    relief_low_only := fun z hz => by simp [reliefNeeded, hz]
    relief_bound := by
      intro z hz
      have hg := (bonus_gross S z (hh.low z hz)).1
      simp only [reliefNeeded, hz, ↓reduceIte, max_le_iff]
      constructor <;> linarith
    insert_budget_accounting := booking_cost T (local_bookings S hh) }

lemma low_capacity (hh : InitialAccounts S) (z : M.Vert) (hz : z ∈ M.lowCenters) :
    (funded S hh).netCenterSpend z ≤ 2 := by
  change (extendOffers S).rawCenterSpend z - reliefNeeded (extendOffers S) z ≤ 2
  simp only [reliefNeeded, hz, ↓reduceIte]
  linarith only [le_max_right (0 : ℚ) ((extendOffers S).rawCenterSpend z - 2)]

lemma extend_master (hh : InitialAccounts S) : (funded S hh).IsMasterTableSchedule := by
  let T := extendOffers S
  have e (x) (he : x ∈ C.setE0) : 2 ≤ (funded S hh).insertUnitPay x := by
    change 2 ≤ ordinaryInsertion C x + extraInsertion T x
    simp only [ordinaryInsertion, he, ↓reduceIte]
    split <;> linarith only [extra_nonneg T x]
  have j (x) (hj : x ∈ C.setJ) (he : x ∉ C.setE0) : 1 ≤ (funded S hh).insertUnitPay x := by
    change 1 ≤ ordinaryInsertion C x + extraInsertion T x
    simp only [ordinaryInsertion, he, hj, ↓reduceIte]
    linarith only [extra_nonneg T x]
  refine ⟨e, j, ?_, ?_, ?_, fun x hx => path_payment S x hx (hh.paths x hx), ?_⟩
  · intro x hx z hz ha _ hp ht
    refine le_trans ?_ (bonus_direct S z x)
    by_cases h : 4 ≤ M.demand z
    · rw [extend_direct S h (mem_filter.mp hx).2 ⟨ha.symm, Or.inr (Or.inr ⟨hp, ht⟩)⟩]
      exact high_offer_basic S (mem_filter.mp hx).2 ha
    have hd : 3 ≤ M.demand z := (mem_filter.mp hz).2
    have hl : z ∈ M.lowCenters := mem_filter.mpr ⟨mem_univ _, show M.demand z = 3 by omega⟩
    refine le_trans ?_ (extend_low_payment S hl hx ⟨ha.symm, Or.inr (Or.inr ⟨hp, ht⟩)⟩)
    gcongr
    exact low_sixths_basic C z x
  · intro p hp
    obtain ⟨hi, hl, hz, h0, ha, A, ht, hd⟩ := hh.reservations p hp
    refine ⟨hi, hl, hz, h0, ha, ?_⟩
    refine le_trans ?_ (bonus_direct S p.2 p.1)
    rw [extend_direct S hz hi.1 ⟨ha.symm, Or.inl hp⟩]
    refine high_offer_group S hi.1 ha A ?_ ht (fun _ => Or.inr hp)
    intro w hw
    obtain ⟨dw, zw, priv⟩ := hd w hw
    exact ⟨dw, zw, Or.inl priv⟩
  · intro p hp
    obtain ⟨hi, _, _, _, hz, ha, _⟩ := S.prelim.sixContact_has_triangle p hp
    obtain ⟨A, ht, hf, hd⟩ := hh.six p hp
    refine le_trans ?_ (bonus_direct S p.2 p.1)
    rw [extend_direct S hz hi.1 ⟨ha.symm, Or.inr (Or.inl hp)⟩]
    exact high_offer_group S hi.1 ha A hd ht (fun h => Or.inl (hf h))

  · intro x hx
    have ht : x ∈ T.prelim.identTriOwners := hx
    have hu := hh.triangles hx
    have nn := sum_nonneg (s := M.centers) (fun z _ => T.nonneg_deferred z x)
    change (C.deficit x : ℚ) ≤ (∑ z ∈ M.centers, T.deferredListPay z x) +
      (funded S hh).insertUnitPay x
    by_cases he : x ∈ C.setE0
    · have htwo : (C.deficit x : ℚ) ≤ 2 := by exact_mod_cast (Nat.sub_le 2 (C.f x))
      linarith only [nn, htwo, e x he]
    by_cases hj : x ∈ C.setJ
    · have hf : C.f x = 1 := (mem_filter.mp hj).2.2.2.1
      rw [TwoLayerCompletion.deficit, hf]
      norm_num
      linarith only [nn, j x hj he]
    change _ ≤ _ + (ordinaryInsertion C x + extraInsertion T x)
    simp only [extraInsertion, hu, he, hj, ht, not_false_eq_true, and_self, ↓reduceIte]
    linarith only [ordinary_nonneg C x, le_max_right (0 : ℚ)
      ((C.deficit x : ℚ) - ∑ z ∈ M.centers, T.deferredListPay z x)]

/-- With the placements and local position counts fixed, the same schedule
    realizes every owner guarantee and every recipient bound. -/
theorem funded_accounts (hm : InitialAccounts S) :
    ∃ S : AllocationSchedule C,
      S.IsMasterTableSchedule ∧
      (∀ x ∈ M.units, S.CoversUnit x) ∧
      (∀ z ∈ M.lowCenters, S.netCenterSpend z ≤ 2) ∧
      (∀ z ∈ M.centers, M.demand z = 4 → S.netCenterSpend z ≤ (15 : ℚ) / 4) ∧
      (∀ z ∈ M.centers, 5 ≤ M.demand z →
        S.netCenterSpend z ≤ ((10 : ℚ) + (M.demand z : ℚ) - (M.load z : ℚ)) / 3 ∧
        S.netCenterSpend z ≤ 2 * ((M.demand z : ℚ) - 2) - 1) ∧
      (∀ z ∈ M.centers, S.netCenterSpend z ≤ 2 * ((M.demand z : ℚ) - 2)) := by
  classical
  let T := funded S hm
  have master := extend_master S hm
  have covers : ∀ x ∈ M.units, T.CoversUnit x := by
    apply owner_coverage T master
    intro x hx hj he hp ht hcase
    by_cases hen : enoughPoints C x
    · refine (points_cover S x hx hp ht hen).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_right (T.nonneg_insert x))
      exact sum_le_sum fun z _ => add_le_add (bonus_direct S z x) le_rfl
    have h := extra_cases C x hen hcase
    let U := extendOffers S
    change x ∉ U.prelim.identTriOwners at ht
    change x ∉ U.prelim.fourPathOwners at hp
    change (C.deficit x : ℚ) ≤ (∑ z ∈ M.centers,
      (U.directSpokePay z x + U.deferredListPay z x)) + (ordinaryInsertion C x + extraInsertion U x)
    simp only [extraInsertion, hx, he, hj, hp, ht, h, not_false_eq_true, and_self, ↓reduceIte]
    linarith only [ordinary_nonneg C x, le_max_right (0 : ℚ)
      ((C.deficit x : ℚ) - ∑ z ∈ M.centers, (U.directSpokePay z x + U.deferredListPay z x))]
  have low := low_capacity S hm
  have four (z) (hz : z ∈ M.centers) (h : M.demand z = 4) :
      T.netCenterSpend z ≤ 15 / 4 := by
    apply four_capacity T master z h
    refine ⟨hm.one z hz h, fun x hx => ?_⟩
    change (extendOffers S).directSpokePay z x + _ ≤ _
    rw [bonus_high S z x h.ge]
    exact (extend_four S z h (hm.one z hz h)).2 x hx
  have high := fun z (_ : z ∈ M.centers) (h : 5 ≤ M.demand z) =>
    high_capacity T z h (fun x hx => by
      change (extendOffers S).directSpokePay z x + _ ≤ _
      rw [bonus_high S z x (by omega)]
      exact extend_high S z h x hx)
  refine ⟨T, master, covers, low, four, high, ?_⟩
  intro z hz
  have hd : 3 ≤ M.demand z := (mem_filter.mp hz).2
  rcases (show M.demand z = 3 ∨ M.demand z = 4 ∨ 5 ≤ M.demand z by omega) with h | h | h
  · have hs := low z (mem_filter.mpr ⟨mem_univ _, h⟩)
    norm_num [h]
    exact hs
  · have hs := four z hz h
    norm_num [h]
    linarith
  · exact (high z hz h).2.trans (sub_le_self _ (by norm_num))

end

end EarthMoon.OwnerAccounts
