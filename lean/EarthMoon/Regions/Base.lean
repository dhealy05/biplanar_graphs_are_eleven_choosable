import EarthMoon.Polynomial.Base
import EarthMoon.Planar.Triangulation
import EarthMoon.Polynomial.LoadedMin

/-!
# Two-Layer Sphere-Triangulation Completions, Deficit Identity, and Layer Request Systems

Main declarations:
- `EarthMoon.TwoLayerCompletion`
- `EarthMoon.unit_deficit_identity`
- `EarthMoon.LayerRequestSystem`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

/-- **Definition: Counting-Only Two-Layer Sphere-Triangulation
    Completion and Unit Deficit Invariants on `(Y, p)`.** -/
structure TwoLayerCompletion {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) where
  layerGraph : Fin 2 → SimpleGraph M.Vert
  layer_planar : ∀ ℓ : Fin 2, IsPlanar (layerGraph ℓ)
  layers_disjoint : Disjoint (layerGraph 0) (layerGraph 1)
  layers_sup : layerGraph 0 ⊔ layerGraph 1 = M.Y
  tri : Fin 2 → SphereTriangulation M.Vert
  layer_le_tri : ∀ ℓ : Fin 2, layerGraph ℓ ≤ (tri ℓ).graph

namespace TwoLayerCompletion

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (C : TwoLayerCompletion M)

/-- Directed face permutation `φ_ℓ = rot_ℓ ∘ symm` of completed layer `ℓ`. -/
def facePerm (ℓ : Fin 2) : Equiv.Perm (C.tri ℓ).graph.Dart :=
  (dartSymmEquiv (C.tri ℓ).graph).trans (C.tri ℓ).map.rot

/-- Quotient type of directed triangular faces of `tri ℓ`. -/
abbrev Face (ℓ : Fin 2) : Type _ :=
  Quotient (FaceSetoid (C.tri ℓ).graph (C.facePerm ℓ))

/-- Predicate for added completion edges `A_ℓ = E(H̃_ℓ) \ E_ℓ(Y)`. -/
def IsAddedEdge (ℓ : Fin 2) (e : Sym2 M.Vert) : Prop :=
  e ∈ (C.tri ℓ).graph.edgeSet ∧ e ∉ (C.layerGraph ℓ).edgeSet

/-- Finite set `A_ℓ` of added edges in layer `ℓ`. -/
noncomputable def addedEdges (ℓ : Fin 2) : Finset (Sym2 M.Vert) :=
  Finset.univ.filter (C.IsAddedEdge ℓ)

/-- Layer insertion count `σ_ℓ = |A_ℓ|`. -/
noncomputable def sigmaLayer (ℓ : Fin 2) : ℕ :=
  (C.addedEdges ℓ).card

/-- Total two-layer insertion count `σ = σ₁ + σ₂`. -/
noncomputable def sigma : ℕ :=
  C.sigmaLayer 0 + C.sigmaLayer 1

/-- Whether the triangular face of `tri ℓ` traversed by dart `d` has all three edges in `E_ℓ(Y)`. -/
def IsWhollyOriginalDart (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) : Prop :=
  let φ := C.facePerm ℓ
  (C.layerGraph ℓ).Adj d.fst d.snd ∧
  (C.layerGraph ℓ).Adj (φ d).fst (φ d).snd ∧
  (C.layerGraph ℓ).Adj (φ (φ d)).fst (φ (φ d)).snd

/-- Number of wholly original triangular faces of `tri ℓ` incident to vertex `v`
    (each incident face has a unique outgoing corner dart `d` with `d.fst = v`). -/
noncomputable def whollyOriginalFacesAt (ℓ : Fin 2) (v : M.Vert) : ℕ :=
  Nat.card { d : (C.tri ℓ).graph.Dart // d.fst = v ∧ C.IsWhollyOriginalDart ℓ d }

/-- Original layer-`ℓ` link graph `L_ℓ(v)` on `M.Vert` (supported on `N_{E_ℓ}(v)`): `u₁ ≠ u₂`
    are adjacent iff `{v, u₁, u₂}` bounds a wholly original face of `tri ℓ`. -/
def origLink (ℓ : Fin 2) (v : M.Vert) : SimpleGraph M.Vert :=
  SimpleGraph.fromRel fun u₁ u₂ =>
    ∃ d : (C.tri ℓ).graph.Dart,
      d.fst = v ∧ C.IsWhollyOriginalDart ℓ d ∧
      d.snd = u₁ ∧ ((C.facePerm ℓ) ((C.facePerm ℓ) d)).fst = u₂

/-- Path-component count `f_{x, ℓ} = d_{E_ℓ}(x) - #{wholly original faces at x in layer ℓ}`. -/
noncomputable def fLayer (ℓ : Fin 2) (x : M.Vert) : ℕ :=
  deg (C.layerGraph ℓ) x - C.whollyOriginalFacesAt ℓ x

/-- Total link path-component count `f_x = f_{x, 1} + f_{x, 2}`. -/
noncomputable def f (x : M.Vert) : ℕ :=
  C.fLayer 0 x + C.fLayer 1 x

/-- Unit deficit `δ_x = (2 - f_x)_+` (truncated `ℕ` subtraction `2 - f_x`). -/
noncomputable def deficit (x : M.Vert) : ℕ :=
  2 - C.f x

/-- Global link slack `s = ∑_{x ∈ L} (f_x - 2)_+`. -/
noncomputable def slack : ℕ :=
  ∑ x ∈ M.units, (C.f x - 2)

/-- Insertion budget `a = 2σ - ∑_{x ∈ L} f_x`. -/
noncomputable def insertionBudget : ℤ :=
  2 * (C.sigma : ℤ) - ∑ x ∈ M.units, (C.f x : ℤ)

/-- Active center budget `ξ = ∑_{z ∈ T} (b_z - 2)`. -/
noncomputable def centerBudget (_ : TwoLayerCompletion M) : ℤ :=
  ∑ z ∈ M.centers, (M.demand z - 2)

/-- Set `E_emp` of empty unit layer orders `(x, ℓ) ∈ L × {0, 1}` with `d_{E_ℓ}(x) = 0`. -/
noncomputable def emptyUnitLayerOrders : Finset (M.Vert × Fin 2) :=
  Finset.univ.filter fun p => M.IsUnitVert p.1 ∧ deg (C.layerGraph p.2) p.1 = 0

/-- Set `E₀ = {x ∈ L : d_{E₁}(x) = 0 ∨ d_{E₂}(x) = 0}` of units with an empty layer order. -/
noncomputable def setE0 : Finset M.Vert :=
  M.units.filter fun x => deg (C.layerGraph 0) x = 0 ∨ deg (C.layerGraph 1) x = 0

/-- Number `j(x, z) ∈ {0, 1, 2}` of wholly original faces incident to original spoke `xz`. -/
noncomputable def spokeOrigFaces (x z : M.Vert) : ℕ :=
  ∑ ℓ : Fin 2, deg (C.origLink ℓ x) z

/-- Unit `x ∈ L` is closed (`f_x = 0` with both layer orders nonempty). -/
def IsClosedUnit (x : M.Vert) : Prop :=
  M.IsUnitVert x ∧ C.f x = 0 ∧ 0 < deg (C.layerGraph 0) x ∧ 0 < deg (C.layerGraph 1) x

/-- Unit `x ∈ L` is open (`f_x = 1` with both layer orders nonempty). -/
def IsOpenUnit (x : M.Vert) : Prop :=
  M.IsUnitVert x ∧ C.f x = 1 ∧ 0 < deg (C.layerGraph 0) x ∧ 0 < deg (C.layerGraph 1) x

/-- Set `J` of isolated open units whose unique link path has ends `w₁, w₂ ∈ W` sharing no
    other unit (`w₁ = w₂` or `N_Y(w₁) ∩ N_Y(w₂) ∩ L = {u}`). -/
noncomputable def setJ : Finset M.Vert :=
  M.units.filter fun u =>
    u ∉ C.setE0 ∧ M.IsIsolatedUnit u ∧ C.f u = 1 ∧
    ∃ (ℓ : Fin 2) (w₁ w₂ : M.Vert),
      C.fLayer ℓ u = 1 ∧
      M.IsDoubleVert w₁ ∧ M.IsDoubleVert w₂ ∧
      (C.layerGraph ℓ).Adj u w₁ ∧ (C.layerGraph ℓ).Adj u w₂ ∧
      deg (C.origLink ℓ u) w₁ ≤ 1 ∧ deg (C.origLink ℓ u) w₂ ≤ 1 ∧
      (deg (C.layerGraph ℓ) u = 1 → w₁ = w₂) ∧
      (2 ≤ deg (C.layerGraph ℓ) u → w₁ ≠ w₂) ∧
      (w₁ = w₂ ∨ ∀ y : M.Vert, M.IsUnitVert y → M.Y.Adj w₁ y → M.Y.Adj w₂ y → y = u)

/-- Dual adjacency graph on faces of `tri ℓ` across a chosen subset `S ⊆ A_ℓ` of added edges. -/
def dualSubgraph (ℓ : Fin 2) (S : Finset (Sym2 M.Vert)) : SimpleGraph (C.Face ℓ) :=
  SimpleGraph.fromRel fun F₁ F₂ =>
    ∃ d : (C.tri ℓ).graph.Dart,
      d.edge ∈ S ∧
      Quotient.mk (FaceSetoid (C.tri ℓ).graph (C.facePerm ℓ)) d = F₁ ∧
      Quotient.mk (FaceSetoid (C.tri ℓ).graph (C.facePerm ℓ)) d.symm = F₂

open Finset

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
  have h := (unit_sites_matching M).1 x hx
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at h
  exact congrArg Subtype.val (h.elim ⟨y, hy, hxy⟩ ⟨z, hz, hxz⟩)

private def original (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) : Prop :=
  (C.layerGraph ℓ).Adj d.fst d.snd

-- We may count every unit opposite an added rim with both spokes in Y.
private def rim (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) : Prop :=
  M.IsUnitVert (C.facePerm ℓ d).snd ∧
    M.Y.Adj (C.facePerm ℓ d).snd d.fst ∧ M.Y.Adj (C.facePerm ℓ d).snd d.snd

private noncomputable def missing (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) : ℕ :=
  if C.original ℓ d then 0 else 1

private noncomputable def spokeCost (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) : ℕ :=
  if C.original ℓ d then 0 else if M.IsUnitVert d.snd then 1 else 0

private noncomputable def rimCost (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) : ℕ :=
  if C.original ℓ d then 0 else if C.rim ℓ d then 1 else 0

-- Among the two endpoints and two opposite corners, at most two can claim a token.
private lemma four_costs (u v r s : Prop)
    (h₁ : u → v → r → False) (h₂ : v → u → s → False)
    (h₃ : r → s → ¬u ∧ ¬v) :
    ((if v then 1 else 0) + (if r then 1 else 0)) +
    ((if u then 1 else 0) + (if s then 1 else 0)) ≤ 2 := by
  grind

private lemma pair_bound (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) :
    (C.spokeCost ℓ d + C.rimCost ℓ d) +
    (C.spokeCost ℓ d.symm + C.rimCost ℓ d.symm) ≤ 2 * C.missing ℓ d := by
  have hs : C.original ℓ d.symm ↔ C.original ℓ d := adj_comm _ _ _
  have both (e : (C.tri ℓ).graph.Dart) (hu : M.IsUnitVert e.fst)
      (hv : M.IsUnitVert e.snd) (hr : C.rim ℓ e) : False :=
    e.fst_ne_snd (mate_unique hr.1 hu hv hr.2.1 hr.2.2)
  have one (hr : C.rim ℓ d) (hs' : C.rim ℓ d.symm) :
      ¬ M.IsUnitVert d.fst ∧ ¬ M.IsUnitVert d.snd :=
    ⟨fun h => C.opposite_ne ℓ d
      (mate_unique h hr.1 hs'.1 hr.2.1.symm hs'.2.2.symm),
     fun h => C.opposite_ne ℓ d
      (mate_unique h hr.1 hs'.1 hr.2.2.symm hs'.2.1.symm)⟩
  have h₁ := both d
  have h₂ : M.IsUnitVert d.snd → M.IsUnitVert d.fst → C.rim ℓ d.symm → False := both d.symm
  have he : d.symm.snd = d.fst := rfl
  simp only [spokeCost, rimCost, missing, hs, he]
  split
  · decide
  · exact four_costs _ _ _ _ h₁ h₂ one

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

-- For a corner starting at x, φ² d enters x and φ d is the opposite rim.
-- Each of these reindexings is a permutation of the completed darts.
private noncomputable def cornerCost (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) : ℕ :=
  C.spokeCost ℓ (C.facePerm ℓ (C.facePerm ℓ d)) + C.rimCost ℓ (C.facePerm ℓ d)

private lemma cost_bound (ℓ : Fin 2) :
    ∑ d, C.cornerCost ℓ d ≤ 2 * C.sigmaLayer ℓ := by
  have h := sum_le_sum (s := univ) (fun d _ => C.pair_bound ℓ d)
  let g := fun d => C.spokeCost ℓ d + C.rimCost ℓ d
  change (∑ d, (g d + g ((dartSymmEquiv (C.tri ℓ).graph) d))) ≤ _ at h
  rw [sum_add_distrib, Equiv.sum_comp, ← mul_sum, missing_count] at h
  have hg : ∑ d, g d ≤ 2 * C.sigmaLayer ℓ := by omega
  unfold g at hg
  rw [sum_add_distrib] at hg
  unfold cornerCost
  rw [sum_add_distrib, Equiv.sum_comp (C.facePerm ℓ) (fun d => C.spokeCost ℓ (C.facePerm ℓ d)),
    Equiv.sum_comp, Equiv.sum_comp]
  exact hg

private lemma layer_le (ℓ : Fin 2) : C.layerGraph ℓ ≤ M.Y := by
  rw [← C.layers_sup]
  fin_cases ℓ
  · exact le_sup_left
  · exact le_sup_right

-- An original outgoing dart either belongs to a wholly original triangle,
-- has an added incoming spoke, or sees an added edge opposite its source.
private lemma corner_bound (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart)
    (hu : M.IsUnitVert d.fst) :
    (if C.original ℓ d then 1 else 0) ≤
      (if C.IsWhollyOriginalDart ℓ d then 1 else 0) + C.cornerCost ℓ d := by
  by_cases hd : C.original ℓ d
  · rw [ite_eq_left hd]
    by_cases hp : C.original ℓ (C.facePerm ℓ (C.facePerm ℓ d))
    · by_cases hq : C.original ℓ (C.facePerm ℓ d)
      · have ho : C.IsWhollyOriginalDart ℓ d := ⟨hd, hq, hp⟩
        rw [ite_eq_left ho]
        omega
      have hr : C.rim ℓ (C.facePerm ℓ d) := by
        unfold rim
        rw [face_end, face_src]
        refine ⟨hu, C.layer_le ℓ hd, ?_⟩
        have he := C.layer_le ℓ hp
        rw [face_end, face_src] at he
        exact he.symm
      simp only [cornerCost, rimCost, hq, hr, ↓reduceIte]
      omega
    · simp only [cornerCost, spokeCost, hp, face_end, hu, ↓reduceIte]
      omega
  · simp [hd]

private lemma unit_bound (ℓ : Fin 2) (x : M.Vert) (hx : M.IsUnitVert x) :
    C.fLayer ℓ x + (if deg (C.layerGraph ℓ) x = 0 then 3 else 0) ≤
      ∑ d : (C.tri ℓ).graph.Dart with d.fst = x, C.cornerCost ℓ d := by
  classical
  unfold fLayer
  by_cases h : deg (C.layerGraph ℓ) x = 0
  · simp only [h, Nat.zero_sub, ↓reduceIte, zero_add]
    have hmin := (exists_sphereTriangulation_completion.1 (C.tri ℓ)).2.2.1 x
    rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
      ← dart_fst_fiber_card_eq_degree] at hmin
    refine hmin.trans ?_
    -- Every incoming spoke was added, so each corner contributes at least one.
    have hzero : ∀ y, ¬ (C.layerGraph ℓ).Adj x y := by
      rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
        degree_eq_zero_iff_notMem_support] at h
      exact fun y hy => h ⟨y, hy⟩
    have hc : ∀ d : (C.tri ℓ).graph.Dart, d.fst = x → 1 ≤ C.cornerCost ℓ d := by
      intro d hd
      have hn : ¬ C.original ℓ (C.facePerm ℓ (C.facePerm ℓ d)) := by
        unfold original
        rw [face_end, hd]
        exact fun he => hzero _ he.symm
      simp [cornerCost, spokeCost, hn, face_end, hd, hx]
    simpa using sum_le_sum (s := univ.filter (fun d : (C.tri ℓ).graph.Dart => d.fst = x))
      (fun d hd => hc d (mem_filter.mp hd).2)
  · simp only [h, ↓reduceIte, add_zero]
    have he : C.whollyOriginalFacesAt ℓ x =
        ∑ d : (C.tri ℓ).graph.Dart with d.fst = x,
          if C.IsWhollyOriginalDart ℓ d then 1 else 0 := by
      rw [whollyOriginalFacesAt, Nat.card_eq_fintype_card, Fintype.card_subtype,
        ← card_filter, filter_filter]
    rw [he, ← orig_count, Nat.sub_le_iff_le_add, add_comm, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    apply C.corner_bound
    rwa [(mem_filter.mp hd).2]

private lemma layer_bound (ℓ : Fin 2) :
    (∑ x ∈ M.units, C.fLayer ℓ x) +
      (∑ x ∈ M.units, if deg (C.layerGraph ℓ) x = 0 then 3 else 0) ≤
        2 * C.sigmaLayer ℓ := by
  classical
  rw [← sum_add_distrib]
  refine (sum_le_sum (fun x hx => C.unit_bound ℓ x (mem_filter.mp hx).2)).trans ?_
  refine le_trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) ?_
  rw [sum_fiberwise]
  exact C.cost_bound ℓ

private lemma budget_bound :
    3 * (C.emptyUnitLayerOrders.card : ℤ) ≤ C.insertionBudget := by
  have emp : 3 * C.emptyUnitLayerOrders.card =
      (∑ x ∈ M.units, if deg (C.layerGraph 0) x = 0 then 3 else 0) +
      (∑ x ∈ M.units, if deg (C.layerGraph 1) x = 0 then 3 else 0) := by
    rw [emptyUnitLayerOrders, card_filter, Fintype.sum_prod_type, mul_sum,
      ← sum_add_distrib, LoadedMinFailure.units, sum_filter]
    apply sum_congr rfl
    intro x _
    rw [Fin.sum_univ_two]
    by_cases hx : M.IsUnitVert x
    · simp only [hx, true_and, ↓reduceIte]
      split_ifs <;> decide
    · simp [hx]
  have h₀ := C.layer_bound 0
  have h₁ := C.layer_bound 1
  rw [insertionBudget, ← Nat.cast_sum, sigma]
  simp only [f, sum_add_distrib]
  omega

private lemma sigma_count :
    C.sigma + numEdges M.Y + 12 = 6 * M.verts.card := by
  classical
  have hs : numEdges M.Y = numEdges (C.layerGraph 0) + numEdges (C.layerGraph 1) := by
    rw [← C.layers_sup]
    simp only [numEdges, Nat.card_eq_fintype_card, ← edgeFinset_card, edgeFinset_sup,
      card_union_of_disjoint (disjoint_edgeFinset.mpr C.layers_disjoint)]
  have h₀ := C.edge_split 0
  have h₁ := C.edge_split 1
  have ht₀ := (exists_sphereTriangulation_completion.1 (C.tri 0)).1
  have ht₁ := (exists_sphereTriangulation_completion.1 (C.tri 1)).1
  have hv : Fintype.card M.Vert = M.verts.card := Fintype.card_coe _
  unfold sigma
  omega

private lemma units_count (hpos : ∀ x, 1 ≤ M.demand x) :
    (M.units.card : ℤ) = 12 - M.excess + (C.sigma : ℤ) + C.centerBudget := by
  have hv : Fintype.card M.Vert = M.verts.card := Fintype.card_coe _
  have hsum : (∑ x, M.demand x) =
      2 * (M.verts.card : ℤ) - M.units.card + C.centerBudget := by
    have eq (x : M.Vert) : M.demand x =
        2 - (if M.IsUnitVert x then 1 else 0) +
          (if M.IsCenterVert x then M.demand x - 2 else 0) := by
      have := hpos x
      unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.IsCenterVert
      split_ifs <;> omega
    calc
      _ = ∑ x, (2 - (if M.IsUnitVert x then 1 else 0) +
          (if M.IsCenterVert x then M.demand x - 2 else 0)) :=
        sum_congr rfl fun x _ => eq x
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, hv,
          mul_comm, sum_boole, centerBudget, LoadedMinFailure.centers, sum_filter]
        rfl
  have hd : (∑ x, (deg M.Y x : ℤ)) = 2 * (numEdges M.Y : ℤ) := by
    exact_mod_cast handshake M.Y
  simp only [LoadedMinFailure.demand, sum_sub_distrib, sum_add_distrib,
    sum_const, nsmul_eq_mul, card_univ, hv, hd] at hsum
  have := C.sigma_count
  unfold LoadedMinFailure.excess
  omega

private lemma deficit_sum
    (hu : (M.units.card : ℤ) = 12 - M.excess + (C.sigma : ℤ) + C.centerBudget) :
    (∑ x ∈ M.units, (C.deficit x : ℤ)) =
      2 * C.centerBudget + C.insertionBudget + (C.slack : ℤ) + 24 - 2 * M.excess := by
  have eq (x : M.Vert) : (C.deficit x : ℤ) = 2 - (C.f x : ℤ) + ↑(C.f x - 2) := by
    unfold deficit
    omega
  rw [sum_congr rfl (fun x (_ : x ∈ M.units) => eq x), sum_add_distrib,
    sum_sub_distrib, sum_const, nsmul_eq_mul, insertionBudget, slack, Nat.cast_sum]
  omega

private lemma exists_completion (M : LoadedMinFailure D) (hsize : 9 ≤ M.verts.card) :
    Nonempty (TwoLayerCompletion M) := by
  have hb : IsBiplanar M.Y :=
    isPlanar_induce_and_deleteEdges.{_, 0}.2.2.2.2.2.2.1 D (M.verts : Set V) M.isBiplanar_D
  obtain ⟨A, B, ha, hb, hd, hs⟩ := hb
  have hn : 4 ≤ Fintype.card M.Vert := by
    rw [show Fintype.card M.Vert = M.verts.card from Fintype.card_coe _]
    omega
  obtain ⟨S, hS⟩ := exists_sphereTriangulation_completion.2 A hn ha
  obtain ⟨T, hT⟩ := exists_sphereTriangulation_completion.2 B hn hb
  refine ⟨⟨![A, B], ?_, hd, hs, ![S, T], ?_⟩⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
  · intro i
    fin_cases i
    · exact hS
    · exact hT

end TwoLayerCompletion

/-- **Lemma: Existence of a Two-Layer Completion and
    Exact Unit Deficit Identity.** -/
theorem unit_deficit_identity {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    Nonempty (TwoLayerCompletion M) ∧
    ∀ C : TwoLayerCompletion M,
      (M.units.card : ℤ) = 12 - M.excess + (C.sigma : ℤ) + C.centerBudget ∧
      (∑ x ∈ M.units, (C.deficit x : ℤ)) =
        2 * C.centerBudget + C.insertionBudget + (C.slack : ℤ) + 24 - 2 * M.excess ∧
      2 * C.centerBudget + C.insertionBudget + 2 ≤ ∑ x ∈ M.units, (C.deficit x : ℤ) ∧
      3 * (C.emptyUnitLayerOrders.card : ℤ) ≤ C.insertionBudget ∧
      0 ≤ C.insertionBudget := by
  obtain ⟨hn, _, hh, hp, _⟩ := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  refine ⟨TwoLayerCompletion.exists_completion M hn, ?_⟩
  intro C
  have hu := C.units_count fun x => (hp x).1
  have hs := C.deficit_sum hu
  have hb := C.budget_bound
  exact ⟨hu, hs, by omega, hb, by omega⟩

/-- **Definition: Valid Seven-Family Layer Insertion Request
    System $(\mathcal{P}_\ell, \mathcal{E}_\ell, \mathcal{J}_\ell, \mathcal{H}_\ell,
    \mathcal{G}_\ell, \mathcal{D}_\ell, \mathcal{C}_\ell)$ in Layer $\ell$.** -/
structure LayerRequestSystem {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) (ℓ : Fin 2) where
  /-- Mandatory unit broken-sector path debits `P_ℓ` (keyed by sector boundary dart). -/
  pReqs : Finset (C.tri ℓ).graph.Dart
  pList : (C.tri ℓ).graph.Dart → Finset (Sym2 M.Vert)
  pReqs_card : pReqs.card = ∑ x ∈ M.units, C.fLayer ℓ x
  pList_sub : ∀ d ∈ pReqs, (pList d).Nonempty ∧ pList d ⊆ C.addedEdges ℓ
  /-- Empty unit-order requests `E_ℓ` (two per unit with `d_{E_ℓ}(x) = 0`). -/
  eReqs : Finset (M.Vert × Bool)
  eList : (M.Vert × Bool) → Finset (Sym2 M.Vert)
  eReqs_eq :
    eReqs = Finset.univ.filter (fun p : M.Vert × Bool => M.IsUnitVert p.1 ∧ deg (C.layerGraph ℓ) p.1 = 0)
  eList_eq :
    ∀ p ∈ eReqs, eList p = (C.addedEdges ℓ).filter (fun e => p.1 ∈ e)
  /-- `J_ℓ` break supplements for isolated double-end open units whose unique break is in `ℓ`. -/
  jUnits : Finset M.Vert
  jList : M.Vert → Finset (Sym2 M.Vert)
  jUnits_sub : jUnits ⊆ C.setJ.filter (fun u => C.fLayer ℓ u = 1)
  jList_sub : ∀ u ∈ jUnits, (jList u).Nonempty ∧ jList u ⊆ C.addedEdges ℓ
  /-- `H_ℓ` private exterior opposite-face bookings across private `3`-cycle double links. -/
  hUnits : Finset M.Vert
  hEdge : M.Vert → Sym2 M.Vert
  hEdge_mem : ∀ x ∈ hUnits, M.IsIsolatedUnit x ∧ hEdge x ∈ C.addedEdges ℓ
  /-- `G_ℓ` selected broken center-to-center transitions at doubles `w ∈ W`. -/
  gReqs : Finset (C.tri ℓ).graph.Dart
  gEdge : (C.tri ℓ).graph.Dart → Sym2 M.Vert
  gReqs_valid : ∀ d ∈ gReqs, M.IsDoubleVert d.fst ∧ gEdge d ∈ C.addedEdges ℓ
  /-- `D_ℓ` undivided private-member thirds at doubles `i ∈ W_{D, ℓ}`. -/
  dDoubles : Finset M.Vert
  dList : M.Vert → Finset (Sym2 M.Vert)
  dDoubles_valid :
    ∀ i ∈ dDoubles,
      M.IsDoubleVert i ∧ (∀ d ∈ gReqs, d.fst ≠ i) ∧
      (dList i).Nonempty ∧ dList i ⊆ C.addedEdges ℓ
  /-- `C_ℓ` low-center broken double-flanked tight sectors. -/
  cSectors : Finset (C.tri ℓ).graph.Dart
  cList : (C.tri ℓ).graph.Dart → Finset (Sym2 M.Vert)
  cSectors_valid :
    ∀ d ∈ cSectors,
      M.IsLowCenter d.fst ∧ (cList d).Nonempty ∧ cList d ⊆ C.addedEdges ℓ
  /-- Local boundary-corner / dual-component compatibility conditions (Definition 5.7(2)(i)-(vii))
      certifying that on every subset `S ⊆ A_ℓ`, requests completely trapped inside `S` respect
      the dual cut-component corner, empty-wheel, and `1`-addition `J`-quadrilateral exclusions. -/
  trapped_capacity_bound :
    ∀ S : Finset (Sym2 M.Vert), S ⊆ C.addedEdges ℓ →
      let pIn := (pReqs.filter (fun d => pList d ⊆ S)).card
      let eIn := (eReqs.filter (fun p => eList p ⊆ S)).card
      let jIn := (jUnits.filter (fun u => jList u ⊆ S)).card
      let hIn := (hUnits.filter (fun x => hEdge x ∈ S)).card
      let gIn := (gReqs.filter (fun d => gEdge d ∈ S)).card
      let cIn := (cSectors.filter (fun d => cList d ⊆ S)).card
      let dIn := (dDoubles.filter (fun i => dList i ⊆ S)).card
      pIn + eIn + jIn + hIn + gIn + cIn + (dIn + 2) / 3 ≤ 2 * S.card

end EarthMoon
