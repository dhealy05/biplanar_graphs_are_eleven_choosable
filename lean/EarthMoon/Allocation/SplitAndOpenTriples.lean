import EarthMoon.Allocation.Base
import EarthMoon.Local.ClawAndLowCommonPair
import EarthMoon.Local.DoubleTriangles
import EarthMoon.Local.DoubleLinks
import EarthMoon.Local.ExcessTwelveThirteen

/-!
# Ordinary Half Offers, Split Closed Triples, and Open Triples Without Optional Breaks

Main declarations:
- `EarthMoon.ordinary_full_spoke_half_offers`
- `EarthMoon.s5a_excess14_triangle_four_centers`
- `EarthMoon.split_closed_triples_coverage`
- `EarthMoon.open_triples_no_optional_breaks_coverage`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

open Finset

namespace TwoLayerCompletion

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (C : TwoLayerCompletion M)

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

private lemma link_edges (ℓ : Fin 2) (x z w : M.Vert)
    (h : (C.origLink ℓ x).Adj z w) : M.Y.Adj x w ∧ M.Y.Adj z w := by
  have face (d : (C.tri ℓ).graph.Dart) (ho : C.IsWhollyOriginalDart ℓ d) :
      M.Y.Adj d.fst d.snd ∧ M.Y.Adj d.snd (C.facePerm ℓ (C.facePerm ℓ d)).fst ∧
      M.Y.Adj d.fst (C.facePerm ℓ (C.facePerm ℓ d)).fst := by
    have h₁ := C.layer_le ℓ ho.2.1
    have h₂ := C.layer_le ℓ ho.2.2
    rw [face_src] at h₁
    rw [face_end] at h₂
    exact ⟨C.layer_le ℓ ho.1, by rw [face_src]; exact h₁, h₂.symm⟩
  rcases h.2 with ⟨d,rfl,ho,rfl,rfl⟩ | ⟨d,rfl,ho,rfl,rfl⟩
  · exact ⟨(face d ho).2.2,(face d ho).2.1⟩
  · exact ⟨(face d ho).1,(face d ho).2.1.symm⟩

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

-- Count empty-order and path debits per layer, as in Regions.Base.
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

end TwoLayerCompletion

/-- **Lemma: Simultaneous $1/2$ Full-Spoke Offers
    at $b_z \ge 4$ and at Low Centers With $l_z \le 3$ or Nonadjacent Nonunit Flanks.** -/
theorem ordinary_full_spoke_half_offers {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) :
    ∀ (x z w₁ w₂ : M.Vert) (ℓ : Fin 2),
      M.IsUnitVert x → M.IsLowCenter z → (C.layerGraph ℓ).Adj x z →
      w₁ ≠ w₂ → ¬ M.IsUnitVert w₁ → ¬ M.IsUnitVert w₂ →
      (C.origLink ℓ x).Adj z w₁ → (C.origLink ℓ x).Adj z w₂ →
      ¬ M.Y.Adj w₁ w₂ →
      M.unitDeg z ≤ 3 := by
  classical
  intro x z r s ℓ hx hz e hrs nr ns hr hs hn
  obtain ⟨xr,zr⟩ := C.link_edges ℓ x z r hr
  obtain ⟨xs,zs⟩ := C.link_edges ℓ x z s hs
  have xz := C.layer_le ℓ e
  have h := ((attached_leaf_zero_charge_and_low_common_pair M).2 x z r s
    hx hz xz nr ns hrs hn xr xs zr zs).2
  rcases h with h|h
  · have sub : (NFinset M.Y z ∩ M.units).erase x ⊆ univ.filter (fun w : M.Vert =>
        w ∉ ({r,s,x} : Finset M.Vert) ∧ ((M.IsUnitVert w ∧ M.Y.Adj z w) ∨
          (M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w))) := by
      intro i hi
      obtain ⟨ne,hi⟩ := mem_erase.mp hi
      obtain ⟨hz',hu⟩ := mem_inter.mp hi
      have ui : M.IsUnitVert i := (mem_filter.mp hu).2
      refine mem_filter.mpr ⟨mem_univ _,?_,.inl ⟨ui,(M.Y.mem_neighborFinset _ _).mp hz'⟩⟩
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun h => nr (h ▸ ui),fun h => ns (h ▸ ui),ne⟩
    have hc := (card_le_card sub).trans h
    rw [card_erase_of_mem (show x ∈ NFinset M.Y z ∩ M.units from
      mem_inter.mpr ⟨(M.Y.mem_neighborFinset _ _).mpr xz.symm,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)] at hc
    unfold LoadedMinFailure.unitDeg
    omega
  · exact h.2.1.le.trans (by decide)

namespace TripleMarks

-- Work with a minimal failed restriction after merging two marks. The private
-- transport and budget proofs here follow ExcessTwelveThirteen and DoubleLinks.
namespace Floor
-- Isomorphisms keep the cap and payment tests independent of nesting of subtypes.
section
variable {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph A} {J : SimpleGraph B}

private noncomputable def orient (G : SimpleGraph A) : EdgeOrientation G := by
  have h : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y), he⟩, rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

private theorem survives_of_not_fails {a : A → ℕ} (h : ¬ GraphCapFails G a) :
    GraphCapSurvivesInt G (fun i => a i) := by
  refine ⟨fun i => Int.natCast_nonneg _, fun ω => ?_⟩
  unfold GraphCapFails CapFails at h
  push Not at h
  obtain ⟨ω', t, ht, hn⟩ := h
  obtain ⟨ε, _, he⟩ := capFails_iff_coeff_zero.1 G ω ω'
  refine ⟨t, fun i => Int.ofNat_le.mpr (ht i), fun hz => hn ?_⟩
  simp [he, hz]

private theorem incompatible {a : A → ℕ} (h : GraphCapFails G a)
    (hs : GraphCapSurvivesInt G (fun i => a i)) : False := by
  obtain ⟨t, ht, hn⟩ := hs.2 (orient G)
  exact hn (h _ _ fun i => Int.ofNat_le.mp (ht i))

private theorem rename_orientation (e : G ≃g J) (ω : EdgeOrientation J) :
    ∃ ω' : EdgeOrientation G,
      MvPolynomial.rename e (graphPolynomial G ω') = graphPolynomial J ω := by
  classical
  let ω' : EdgeOrientation G :=
    { chooseDart := fun d => e.symm.toHom.mapDart (ω.chooseDart (e.mapEdgeSet d))
      edge_eq := by
        intro d
        change Sym2.map e.symm (ω.chooseDart (e.mapEdgeSet d)).edge = _
        rw [ω.edge_eq]
        exact congrArg Subtype.val (e.mapEdgeSet.symm_apply_apply d) }
  have hp : MvPolynomial.rename e (graphPolynomial G ω') = graphPolynomial J ω := by
    unfold graphPolynomial
    rw [map_prod]
    apply Fintype.prod_equiv e.mapEdgeSet
    intro d
    simp [ω', Hom.mapDart]
  exact ⟨ω', hp⟩

private theorem transport_survival (e : G ≃g J) {a : A → ℤ} {b : B → ℤ}
    (hc : ∀ i, a i = b (e i)) (hs : GraphCapSurvivesInt G a) :
    GraphCapSurvivesInt J b := by
  refine ⟨?_, fun ω => ?_⟩
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [← hc]
    exact hs.1 i
  obtain ⟨ω', hp⟩ := rename_orientation e ω
  obtain ⟨t, ht, hn⟩ := hs.2 ω'
  refine ⟨t.mapDomain e, ?_, ?_⟩
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [Finsupp.mapDomain_apply_of_injective e.injective, ← hc]
    exact ht i
  · rwa [← hp, MvPolynomial.coeff_rename_mapDomain e e.injective]

private theorem deg_sum (G : SimpleGraph A) : ∑ i, deg G i = 2 * numEdges G := by
  classical
  simpa only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    card_edgeSet] using G.sum_degrees_eq_twice_card_edges

private theorem deg_induced (G : SimpleGraph A) (S : Finset A) (x : S) :
    deg (G.induce (S : Set A)) x = degIn G S x := by
  apply Nat.card_congr
  exact ⟨fun y => ⟨y.1.1, y.1.2, y.2⟩, fun y => ⟨⟨y.1,y.2.1⟩,y.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem degIn_card (G : SimpleGraph A) (S : Finset A) (x : A) :
    degIn G S x = (S.filter (G.Adj x)).card := by
  classical
  unfold degIn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext
  simp

private theorem deg_card (G : SimpleGraph A) (x : A) :
    deg G x = (Finset.univ.filter (G.Adj x)).card := by
  classical
  unfold deg
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private theorem sum_degIn (G : SimpleGraph A) (S : Finset A) :
    ∑ i ∈ S, degIn G S i = 2 * inducedEdges G S := by
  rw [Finset.sum_subtype S (p := fun i => i ∈ (S : Set A)) (fun _ => Iff.rfl)]
  simpa only [deg_induced, numEdges, inducedEdges] using deg_sum (G.induce (S : Set A))

private theorem twice_edges_le (G : SimpleGraph A) (S : Finset A) :
    2 * (inducedEdges G S : ℤ) ≤ (S.card : ℤ) * (S.card - 1 : ℤ) := by
  classical
  have h : 2 * inducedEdges G S + S.card ≤ S.card * S.card := by
    rw [← sum_degIn]
    calc
      _ = ∑ i ∈ S, (degIn G S i + 1) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ _i ∈ S, S.card := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [degIn_card]
        exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hh =>
          (G.loopless.irrefl i) (Finset.mem_filter.mp (hh hi)).2⟩
      _ = _ := by simp
  rw [mul_sub, mul_one, le_sub_iff_add_le]
  exact_mod_cast h

private theorem degIn_sdiff (G : SimpleGraph A) {Z S : Finset A} [DecidableEq A]
    (h : Z ⊆ S) (x : A) : degIn G (S \ Z) x + degIn G Z x = degIn G S x := by
  simp only [degIn_card]
  rw [show (S \ Z).filter (G.Adj x) = S.filter (G.Adj x) \ Z.filter (G.Adj x) by
        ext; simp; tauto]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ h)

private theorem cross_symm (G : SimpleGraph A) (S Z : Finset A) :
    ∑ x ∈ S, degIn G Z x = ∑ y ∈ Z, degIn G S y := by
  have h (T : Finset A) (x : A) : degIn G T x =
      ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
    rw [degIn_card, ← Finset.sum_filter]
    simp
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => by rw [adj_comm]

private theorem diff_edges (G : SimpleGraph A) {Z S : Finset A} [DecidableEq A]
    (h : Z ⊆ S) :
    inducedEdges G S + inducedEdges G Z =
      inducedEdges G (S \ Z) + ∑ x ∈ Z, degIn G S x := by
  have h₁ := Finset.sum_sdiff (f := degIn G S) h
  have h₂ (T : Finset A) : ∑ x ∈ T, degIn G (S \ Z) x + ∑ x ∈ T, degIn G Z x =
      ∑ x ∈ T, degIn G S x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => degIn_sdiff G h x
  have ha := h₂ (S \ Z)
  have hb := h₂ Z
  rw [sum_degIn, cross_symm G (S \ Z) Z] at ha
  rw [sum_degIn] at hb h₁
  omega

private noncomputable def pot (G : SimpleGraph A) (c : A → ℤ) (S : Finset A) :=
  4 * (S.card : ℤ) + ∑ i ∈ S, c i - (inducedEdges G S : ℤ)

private theorem diff_pot (G : SimpleGraph A) (c : A → ℤ)
    {Z S : Finset A} [DecidableEq A] (h : Z ⊆ S) :
    pot G c S - pot G c (S \ Z) =
      inducedEdges G Z + (∑ x ∈ Z, (c x + 10 - (degIn G S x : ℤ))) - 6 * (Z.card : ℤ) := by
  have he := diff_edges G h
  have hc := Finset.card_sdiff_add_card_eq_card h
  have hs := Finset.sum_sdiff (f := c) h
  simp only [pot, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Nat.cast_sum]
  omega

private theorem degIn_univ (G : SimpleGraph A) (x : A) : degIn G Finset.univ x = deg G x := by
  rw [degIn_card, deg_card]

private theorem edges_univ (G : SimpleGraph A) : inducedEdges G Finset.univ = numEdges G := by
  have h := sum_degIn G Finset.univ
  simp only [degIn_univ, deg_sum] at h
  omega

private theorem pot_univ (G : SimpleGraph A) (q : A → ℕ) :
    pot G (fun i => deg G i + (q i : ℤ) - 10) Finset.univ =
      numEdges G + (∑ i, (q i : ℤ)) - 6 * (Fintype.card A : ℤ) := by
  simp only [pot, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, edges_univ, ← Nat.cast_sum, deg_sum]
  omega

private noncomputable def mapIso (e : G ↪g J) (S : Finset A) :
    G.induce (S : Set A) ≃g J.induce (↑(S.map e.toEmbedding) : Set B) where
  toFun x := ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
  left_inv x := Subtype.ext (e.injective (Finset.mem_map.mp
    (show e x.1 ∈ S.map e.toEmbedding from Finset.mem_map.mpr ⟨x.1,x.2,rfl⟩)).choose_spec.2)
  right_inv y := Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2
  map_rel_iff' := e.map_rel_iff

private theorem map_edges (e : G ↪g J) (S : Finset A) :
    inducedEdges J (S.map e.toEmbedding) = inducedEdges G S :=
  (Nat.card_congr (mapIso e S).mapEdgeSet).symm

private theorem map_pay (e : G ↪g J) {S : Finset A} {c : B → ℤ}
    (hp : PaysDemands G S (fun i => c (e i))) :
    PaysDemands J (S.map e.toEmbedding) c := by
  refine ⟨hp.1.map, fun ω => ?_⟩
  let f := mapIso e S
  obtain ⟨ω', he⟩ := rename_orientation f ω
  obtain ⟨t, hn, ht⟩ := hp.2 ω'
  refine ⟨t.mapDomain f, ?_, ?_⟩
  · rwa [← he, MvPolynomial.coeff_rename_mapDomain f f.injective]
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [Finsupp.mapDomain_apply_of_injective f.injective]
  exact ht x

private theorem fail_of_nonpay (G : SimpleGraph A) (q : A → ℕ) (hne : Nonempty A)
    (hq : ∀ i, q i ≤ 10)
    (hn : ∀ U, ¬ PaysDemands G U (fun i => (deg G i : ℤ) + q i - 10)) :
    GraphCapFails G (fun i => 10 - q i) := by
  apply (reciprocal_reversal_and_cut_gluing G).2.2.2 hne
  have he : (fun v => (deg G v : ℤ) - ((10 - q v : ℕ) : ℤ)) =
      fun v => (deg G v : ℤ) + q v - 10 := by
    funext v
    have := hq v
    omega
  rwa [he]

private theorem minimal_budget {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (e : G ↪g D) (q : A → ℕ)
    (hc : Fintype.card A < M.verts.card) (hq : ∀ i, q i ≤ 10)
    (hl : ∀ i, q i + deg G i ≤ deg D (e i))
    (hb : ∀ Z : Finset A, inducedEdges G Z + (∑ i ∈ Z, q i) ≤ 6 * Z.card + excessCapK Z.card) :
    ¬ GraphCapFails G (fun i => 10 - q i) := by
  classical
  intro hf
  let S := Finset.univ.map e.toEmbedding
  let f : G ≃g D.induce (S : Set V) :=
    { toFun := fun x => ⟨e x, Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
      invFun := fun y => (Finset.mem_map.mp y.2).choose
      left_inv := fun x => e.injective (Finset.mem_map.mp
        (show e x ∈ S from Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩)).choose_spec.2
      right_inv := fun y => Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2
      map_rel_iff' := e.map_rel_iff }
  let q' : S → ℕ := fun i => q (f.symm i)
  suffices M.verts.card ≤ S.card by
    simp only [S, Finset.card_map, Finset.card_univ] at this
    omega
  refine M.least_order {
    verts := S, load := q', load_le_ten := fun i => hq _,
    load_le_deg_loss := ?_, subset_budget := ?_, fails_loaded_caps := ?_ }
  · intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    have hd : deg G j = deg (D.induce (S : Set V)) (f j) := Nat.card_congr (f.mapNeighborSet j)
    change q (f.symm (f j)) + _ ≤ _
    rw [f.symm_apply_apply, ← hd]
    exact hl j
  · intro Z
    have h := hb (Z.map f.symm.toRelEmbedding.toEmbedding)
    rw [map_edges f.symm.toRelEmbedding, Finset.sum_map, Finset.card_map] at h
    exact h
  · by_contra hn
    apply incompatible hf
    refine transport_survival (a := fun i => ((10 - q' i : ℕ) : ℤ)) f.symm
      (fun _ => rfl) (survives_of_not_fails hn)

private theorem transfer_failure {B : Type*} [Fintype B] {G : SimpleGraph A}
    {J : SimpleGraph B} (e : G ≃g J) {a : A → ℤ} {b : B → ℕ}
    (hb : ∀ i, a i = (b (e i) : ℤ)) (hf : GraphCapFailsInt G a) : GraphCapFails J b := by
  by_contra hn
  have hs := transport_survival (a := fun j => (b j : ℤ)) (b := a) e.symm (by
    intro j
    rw [hb, e.apply_symm_apply]) (survives_of_not_fails hn)
  obtain ⟨t, ht, hne⟩ := hs.2 (orient G)
  rcases hf (orient G) with ⟨x,hx⟩ | hz
  · exact hx.not_ge (hs.1 x)
  exact hne (hz t ht)

private theorem fail_cast {G : SimpleGraph A} {a : A → ℕ} (hf : GraphCapFails G a) :
    GraphCapFailsInt G (fun i => (a i : ℤ)) :=
  fun ω => Or.inr fun t ht => hf ω t fun i => Int.ofNat_le.mp (ht i)

private theorem small_budget (G : SimpleGraph A) (q : A → ℕ) (Z : Finset A)
    (hq : ∀ i ∈ Z, q i ≤ 9) (hz : Z.card < 3) :
    inducedEdges G Z + (∑ i ∈ Z, q i) ≤ 6 * Z.card + excessCapK Z.card := by
  have he := twice_edges_le G Z
  have hs := Finset.sum_le_card_nsmul Z (fun i => q i) 9 hq
  simp only [smul_eq_mul, excessCapK] at *
  have : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 := by omega
  rcases this with h | h | h
  · have he0 : inducedEdges G Z = 0 := by rw [h] at he; norm_num at he; omega
    have hs0 : (∑ i ∈ Z, q i) ≤ 0 := by simpa [h] using hs
    omega
  all_goals rw [h] at he hs ⊢; norm_num at he hs ⊢; omega

open MvPolynomial Finsupp in
private theorem detect_pair {V : Type*} [Fintype V] (a : V → ℕ) (Q : MvPolynomial V ℚ) (x y : V) (hne : x ≠ y)
    (α : V →₀ ℕ) (ha : ∀ v, α v ≤ a v) (hx : α x = 0) (hy : α y = 0) (hc : Q.coeff α ≠ 0)
    (k : ℕ) (hk : k ≤ a x + a y)
    (h : (∑ j ∈ range (k + 1), X x ^ j * X y ^ (k-j)) * Q ∈ cappedIdeal a) : False := by
  let m := min k (a x)
  let d := fun j : ℕ => Finsupp.single x j + Finsupp.single y (k - j)
  have dx (j) : d j x = j := by simp [d, hne.symm]
  have dy (j) : d j y = k - j := by simp [d, hne]
  have hm : m ≤ k := min_le_left _ _
  have hf := (capFails_iff_coeff_zero.2.1 a _).mp h (d m + α) (by
    intro v
    rw [add_apply]
    by_cases vx : v = x
    · subst v; rw [dx, hx, add_zero]; exact min_le_right _ _
    by_cases vy : v = y
    · subst v; rw [dy, hy, add_zero]; unfold m; omega
    simpa [d, Ne.symm vx, Ne.symm vy] using ha v)
  rw [Finset.sum_mul, coeff_sum, sum_eq_single_of_mem m (mem_range.mpr (by omega))] at hf
  · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      coeff_monomial_mul, one_mul] at hf
    exact hc hf
  · intro j hj hjm
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, coeff_monomial_mul', ite_eq_right]
    intro hle
    have hx' : d j x ≤ (d m + α) x := hle x
    have hy' : d j y ≤ (d m + α) y := hle y
    rw [dx j, add_apply, dx, hx] at hx'
    rw [dy j, add_apply, dy, hy] at hy'
    omega
private theorem clique_edges (G : SimpleGraph A) (C : Finset A) (hc : G.IsClique (C : Set A)) :
    inducedEdges G C = C.card.choose 2 := by
  have he : G.induce (C : Set A) = ⊤ := by
    ext x y
    exact ⟨fun h => h.ne, fun h => hc x.2 y.2 (fun e => h (Subtype.ext e))⟩
  unfold inducedEdges
  rw [he, Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  have eq : Fintype.card (↑C : Set A) = C.card := Fintype.card_coe C
  rw [eq]

end

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (R : ProperChargedRestriction M)

-- Charge every lost edge to its endpoint in S.
private noncomputable def q (S : Finset R.FVert) (v : R.FVert) : ℕ :=
  R.charge v + deg R.F v - degIn R.F S v

private theorem qeq (S : Finset R.FVert) (v : R.FVert) :
    (q R S v : ℤ) = R.cDemand v + 10 - degIn R.F S v := by
  have h : degIn R.F S v ≤ deg R.F v := by
    rw [degIn_card, deg_card]
    exact card_le_card (filter_subset_filter _ (subset_univ S))
  unfold q ProperChargedRestriction.cDemand
  omega

private theorem qdiff {Z S : Finset R.FVert} (h : Z ⊆ S) (v : R.FVert) :
    q R (S \ Z) v = q R S v + degIn R.F Z v := by
  have := degIn_sdiff R.F h v
  have := qeq R S v
  have := qeq R (S \ Z) v
  omega

private theorem delta {Z S : Finset R.FVert} (h : Z ⊆ S) :
    R.piPot S - R.piPot (S \ Z) =
      inducedEdges R.F Z + (∑ x ∈ Z, (q R S x : ℤ)) - 6 * (Z.card : ℤ) := by
  simp_rw [qeq]
  exact diff_pot _ _ h

private theorem total : R.piPot univ = R.H := by
  have h := pot_univ R.F R.charge
  rw [show Fintype.card R.FVert = R.fVerts.card from Fintype.card_coe _] at h
  exact h

private theorem one (i : R.FVert) : inducedEdges R.F {i} = 0 := by
  have h := twice_edges_le R.F {i}
  simp at h
  omega

private theorem erase (S : Finset R.FVert) (i : R.FVert) (hi : i ∈ S) :
    R.piPot (S.erase i) = R.piPot S + 6 - (q R S i : ℤ) := by
  have h := delta R (singleton_subset_iff.mpr hi)
  rw [sdiff_singleton_eq_erase, one, sum_singleton, card_singleton] at h
  omega

private def Failed (S : Finset R.FVert) (p : R.FVert → ℕ) :=
  GraphCapFails (R.F.induce (S : Set R.FVert)) (fun x => 10 - p x.val)

private theorem initial {S : Finset R.FVert} (hs : 1 ≤ S.card) (hp : ∀ i ∈ S, q R S i ≤ 10) :
    Failed R S (q R S) := by
  let e : R.F.induce (S : Set R.FVert) ↪g R.F := Embedding.induce _
  apply fail_of_nonpay _ (fun i : S => q R S i.val)
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨⟨v,hv⟩⟩
  · exact fun i => hp _ i.property
  intro Z hz
  apply R.nonpaying (Z.map e.toEmbedding)
  apply map_pay (c := R.cDemand) e
  have he : (fun i : S => R.cDemand (e i)) = fun i : S =>
      (deg (R.F.induce (S : Set R.FVert)) i : ℤ) + q R S i.val - 10 := by
    funext i
    change R.cDemand i.val = _
    rw [deg_induced, qeq]
    omega
  exact (congrArg (PaysDemands _ Z) he).mpr hz

-- A minimal failed subgraph has positive demands. Least order then forces a
-- budget violation inside it, even when the original failure was not minimal.
private theorem witness {T : Finset R.FVert} {p : R.FVert → ℕ}
    (hf : Failed R T p) (hp : ∀ i ∈ T, p i ≤ 9 ∧ p i ≤ q R T i) :
    ∃ W ⊆ T, (∀ i ∈ W, 11 ≤ degIn R.F W i + p i) ∧
      ∃ Z ⊆ W, 12 + 6 * Z.card ≤ inducedEdges R.F Z + ∑ i ∈ Z, p i := by
  classical
  obtain ⟨W,hw,hmin⟩ := (T.powerset.filter fun U => Failed R U p).exists_min_image
    Finset.card ⟨T,by simp [hf]⟩
  obtain ⟨hs,hfw⟩ := mem_filter.mp hw
  have hwt := mem_powerset.mp hs
  let G := R.F.induce (W : Set R.FVert)
  let e : G ↪g R.F := Embedding.induce _
  let a (i : W) := 10 - p i.val
  have surv (U : Finset W) (hu : U.card < Fintype.card W) :
      GraphCapSurvivesInt (G.induce (U : Set W)) (fun i => (a i.val : ℤ)) := by
    apply survives_of_not_fails
    intro hu'
    have hsub : U.map e.toEmbedding ⊆ W := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.property
    have hh := hmin (U.map e.toEmbedding) (mem_filter.mpr
      ⟨mem_powerset.mpr (hsub.trans hwt),transfer_failure (mapIso e U)
        (fun _ => rfl) (fail_cast hu')⟩)
    rw [card_map] at hh
    rw [Fintype.card_coe] at hu
    omega
  refine ⟨W,hwt,?_,?_⟩
  · intro i hi
    have h := ((reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hfw,surv⟩).1 ⟨i,hi⟩
    change 1 ≤ (deg (R.F.induce (W : Set R.FVert)) ⟨i,hi⟩ : ℤ) - ((10 - p i : ℕ) : ℤ) at h
    rw [deg_induced] at h
    have := (hp i (hwt hi)).1
    dsimp at h
    omega
  · by_contra! bad
    let d : R.F ↪g D := (Embedding.induce (R.fVerts : Set M.Vert)).trans
      (Embedding.induce (M.verts : Set V))
    apply minimal_budget M (e.trans d) (fun i => p i.val) _ _ _ _ hfw
    · change Fintype.card W < _
      rw [Fintype.card_coe]
      exact (card_le_univ W).trans_lt ((show Fintype.card R.FVert = R.fVerts.card from
        Fintype.card_coe _).trans_lt R.proper)
    · exact fun i => ((hp _ (hwt i.2)).1).trans (by decide)
    · intro i
      change p i.val + deg (R.F.induce (W : Set R.FVert)) i ≤ deg D i.val.val.val
      rw [deg_induced]
      have h : degIn R.F W i.val ≤ degIn R.F T i.val := by
        rw [degIn_card,degIn_card]
        exact card_le_card (filter_subset_filter _ hwt)
      have h' := (hp _ (hwt i.2)).2
      have := qeq R T i.val
      have hl : R.charge i.val + deg R.F i.val ≤ deg D i.val.val.val := R.charge_le_deg_loss _
      unfold ProperChargedRestriction.cDemand at *
      omega
    · intro U
      have hsub : U.map e.toEmbedding ⊆ W := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        exact j.property
      have hb : inducedEdges R.F (U.map e.toEmbedding) + ∑ i ∈ U.map e.toEmbedding, p i ≤
          6 * (U.map e.toEmbedding).card + excessCapK (U.map e.toEmbedding).card := by
        by_cases h : (U.map e.toEmbedding).card < 3
        · exact small_budget _ _ _ (fun i hi => (hp i (hwt (hsub hi))).1) h
        have := bad _ hsub
        unfold excessCapK
        omega
      rw [map_edges, sum_map, card_map] at hb
      exact hb

-- A smallest violation of the floor inherits caps in range. Its budget
-- witness would leave a smaller violation, or a set of size at most two.
private theorem parabola (S : Finset R.FVert) :
    2 * R.piPot S ≥ (S.card : ℤ) * (11 - S.card : ℤ) := by
  have hsum : (S.card : ℤ) ≤ ∑ i ∈ S, R.cDemand i := by
    simpa using (sum_le_sum (s := S) (f := fun _ => (1 : ℤ)) (g := R.cDemand)
      (fun i _ => R.pos_demands i))
  unfold ProperChargedRestriction.piPot
  linarith [twice_edges_le R.F S]

private theorem floor12 {U : Finset R.FVert} (hu : 3 ≤ U.card) : 12 ≤ R.piPot U := by
  by_contra! h
  let P (S : Finset R.FVert) := 3 ≤ S.card ∧ R.piPot S < 12
  obtain ⟨S,hs,hm⟩ := (univ.filter P).exists_min_image Finset.card
    ⟨U,mem_filter.mpr ⟨mem_univ _,hu,h⟩⟩
  obtain ⟨hk,hp⟩ := (mem_filter.mp hs).2
  have hl (A : Finset R.FVert) (lt : A.card < S.card) :
      0 ≤ R.piPot A ∧ (2 ≤ A.card → 9 ≤ R.piPot A) := by
    by_cases ha : 3 ≤ A.card
    · have he : 12 ≤ R.piPot A := le_of_not_gt fun bad =>
        lt.not_ge (hm A (mem_filter.mpr ⟨mem_univ _,ha,bad⟩))
      omega
    have := parabola R A
    interval_cases A.card <;> norm_num at this <;> omega
  have hq (i) (hi : i ∈ S) : q R S i ≤ 8 := by
    have hi' := (hl _ (card_erase_lt_of_mem hi)).2 (by rw [card_erase_of_mem hi]; omega)
    rw [erase R S _ hi] at hi'
    omega
  have hf := initial R (show 1 ≤ S.card by omega) (fun i hi => (hq i hi).trans (by decide))
  obtain ⟨W,hw,_,Z,hz,hbad⟩ := witness R hf (fun i hi => ⟨(hq i hi).trans (by decide),le_rfl⟩)
  have hd := delta R (hz.trans hw)
  rw [← Nat.cast_sum] at hd
  have hz' : Z.card ≠ 0 := by
    intro h0
    rw [card_eq_zero.mp h0,sum_empty] at hbad
    have he := twice_edges_le R.F ∅
    simp at he hbad
    omega
  have := card_sdiff_add_card_eq_card (hz.trans hw)
  have := (hl (S \ Z) (by omega)).1
  omega

private theorem lower (S : Finset R.FVert) :
    (S.Nonempty → 5 ≤ R.piPot S) ∧ (2 ≤ S.card → 9 ≤ R.piPot S) ∧
    (3 ≤ S.card → 12 ≤ R.piPot S) ∧ (4 ≤ S.card → S.card ≤ 7 → 14 ≤ R.piPot S) := by
  have d := parabola R S
  have c := @floor12 _ _ _ _ R S
  have a (h : S.card = 1) : 5 ≤ R.piPot S := by rw [h] at d; norm_num at d; omega
  have b (h : S.card = 2) : 9 ≤ R.piPot S := by rw [h] at d; norm_num at d; omega
  refine ⟨fun h => ?_, fun h => ?_, c, fun h k => ?_⟩
  · have := card_pos.mpr h
    omega
  · omega
  · interval_cases S.card <;> norm_num at d <;> omega

private theorem start {S : Finset R.FVert} (hs : 4 ≤ S.card) (_hp : R.piPot S ≤ 14)
    (h7 : ∀ i ∈ S, q R S i ≤ 7) :
    Failed R S (q R S) := by
  exact initial R (by omega) (fun _ hi => (h7 _ hi).trans (by decide))

set_option maxHeartbeats 450000

section Slice
variable {A B : Type*} [Fintype A] [Fintype B]
section
variable {R : Type*} [CommRing R]
private noncomputable def gval {G : SimpleGraph A} (ω : EdgeOrientation G)
    (f : A → R) : R := by
  classical exact ∏ e : G.edgeSet, (f (ω.chooseDart e).fst - f (ω.chooseDart e).snd)

private theorem factor_one {G : SimpleGraph A} {J : SimpleGraph B} (e : J ↪g G)
    (x : A) (hx : ∀ i, e i ≠ x) (he : ∀ i, i ≠ x → ∃ j, e j = i)
    (ω : EdgeOrientation J) (f : A → R) :
    ∃ ω' : EdgeOrientation G, gval ω' f =
      (∏ j ∈ Finset.univ.filter (fun i => G.Adj x (e i)), (f x - f (e j))) *
        gval ω (f ∘ e) := by
  classical
  let N := Finset.univ.filter (fun i => G.Adj x (e i))
  let d : (↥N ⊕ J.edgeSet) → G.Dart := Sum.elim
    (fun i => ⟨(x,e i.val),(Finset.mem_filter.mp i.2).2⟩)
    (fun w => e.toHom.mapDart (ω.chooseDart w))
  let E (u : ↥N ⊕ J.edgeSet) : G.edgeSet := ⟨(d u).edge, (d u).adj⟩
  have hL (i : N) : (E (.inl i)).val = s(x, e i.val) := rfl
  have hR (w : J.edgeSet) : E (.inr w) = e.mapEdgeSet w := by
    apply Subtype.ext
    change Sym2.map e (ω.chooseDart w).edge = Sym2.map e w.val
    rw [ω.edge_eq]
  have hne (i : N) (w : J.edgeSet) : E (.inl i) ≠ E (.inr w) := by
    intro h
    have h' : s(x,e i.val) = s(e (ω.chooseDart w).fst, e (ω.chooseDart w).snd) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.mp h' with h'' | h'' <;> exact hx _ h''.1.symm
  have hinj : Function.Injective E := by
    rintro (i|w) (j|u) h
    · have h' := congrArg Subtype.val h
      rw [hL,hL] at h'
      rcases Sym2.eq_iff.mp h' with h'' | h''
      · exact congrArg Sum.inl (Subtype.ext (e.injective h''.2))
      exact (hx _ h''.1.symm).elim
    · exact (hne i u h).elim
    · exact (hne j w h.symm).elim
    · rw [hR,hR] at h
      exact congrArg Sum.inr (e.mapEdgeSet.injective h)
  have hsurj : Function.Surjective E := by
    rintro ⟨w,hw⟩
    induction w using Sym2.ind with
    | _ i j =>
      change G.Adj i j at hw
      by_cases hi : i = x
      · subst i
        obtain ⟨b,rfl⟩ := he j hw.ne'
        exact ⟨.inl ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩, rfl⟩
      obtain ⟨b,rfl⟩ := he i hi
      by_cases hj : j = x
      · subst j
        exact ⟨.inl ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw.symm⟩⟩,
          Subtype.ext Sym2.eq_swap⟩
      obtain ⟨c,rfl⟩ := he j hj
      exact ⟨.inr ⟨s(b,c),e.map_rel_iff.mp hw⟩,hR _⟩
  let E' := Equiv.ofBijective E ⟨hinj,hsurj⟩
  let ω' : EdgeOrientation G := ⟨fun w => d (E'.symm w),
    fun w => congrArg Subtype.val (E'.apply_symm_apply w)⟩
  refine ⟨ω', ?_⟩
  unfold gval
  rw [← E'.prod_comp, Fintype.prod_sum_type]
  simp only [ω', Equiv.symm_apply_apply]
  rw [Finset.prod_subtype N (p := fun i => i ∈ N) (fun _ => Iff.rfl)]
  rfl

private theorem val_in_ideal [Algebra ℚ R] (G : SimpleGraph A) (a : A → ℕ)
    (hf : GraphCapFails G a) (I : Ideal R) (f : A → R) (h : ∀ i, f i ^ (a i+1) ∈ I)
    (ω : EdgeOrientation G) : gval ω f ∈ I := by
  classical
  let φ := (MvPolynomial.aeval (R := ℚ) f).toRingHom
  have hm : cappedIdeal a ≤ I.comap φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap,_root_.map_pow]
    exact (show φ (MvPolynomial.X i) = f i from MvPolynomial.aeval_X _ _).symm ▸ h i
  have hφ := Ideal.mem_comap.mp (hm ((capFails_iff_coeff_zero.2.1 _ _).mpr (hf ω)))
  unfold graphPolynomial at hφ
  simpa only [gval, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, _root_.map_prod,
    _root_.map_sub, MvPolynomial.aeval_X] using hφ

private theorem residue_nonzero (G : SimpleGraph A) (a b : A → ℕ) (S : Finset A)
    (hs : ∀ i, a i = b i + (if i ∈ S then 1 else 0))
    (hb : GraphCapSurvivesInt G (fun i => b i)) (ω : EdgeOrientation G) :
    let z := fun i => Ideal.Quotient.mk (cappedIdeal a) (MvPolynomial.X i)
    (∏ i ∈ S, z i) * gval ω z ≠ 0 := by
  classical
  let t : A →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1
  have ht (i) : t i = if i ∈ S then 1 else 0 := by
    simp [t,Finsupp.single_apply]
  obtain ⟨u,hu,hne⟩ := hb.2 ω
  have hh : Ideal.Quotient.mk (cappedIdeal a)
      (MvPolynomial.monomial t (1 : ℚ) * graphPolynomial G ω) ≠ 0 := by
    intro h
    have hf := (capFails_iff_coeff_zero.2.1 a _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have h' := hf (t + u) (by
      intro i
      rw [add_apply,ht,hs]
      have := Int.ofNat_le.mp (hu i)
      omega)
    rw [MvPolynomial.coeff_monomial_mul, one_mul] at h'
    exact hne h'
  have hm : MvPolynomial.monomial t (1 : ℚ) = ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial A ℚ) :=
    MvPolynomial.monomial_sum_one _ _
  rw [hm] at hh
  simpa only [graphPolynomial, gval, _root_.map_mul, _root_.map_sub, _root_.map_prod] using hh

end

/- Keeping one variable free converts failure into divisibility by a power of that variable.
The leading and constant coefficients give the two release rules used below. -/
open Polynomial in
private theorem vertex_slice (G : SimpleGraph A) (a : A → ℕ)
    (x : A) (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ x)
    (hf : GraphCapFails G a) (ω : EdgeOrientation (G.induce W)) :
    let I := cappedIdeal (fun i : W => a i.val)
    let z := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
    X ^ (a x + 1) ∣ (∏ i ∈ Finset.univ.filter (fun i : W => G.Adj x i.val),
      (X - C (z i))) * C (gval ω z) := by
  classical
  let I := cappedIdeal (fun i : W => a i.val)
  let R := MvPolynomial W ℚ ⧸ I
  let z := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
  let f (i : A) : R[X] := if h : i ∈ W then C (z ⟨i,h⟩) else X
  have hw' (i : W) : f i.val = C (z i) := by simp [f,i.property]
  have hx : f x = X := by simp [f,hw]
  let J := Ideal.span ({X ^ (a x + 1)} : Set R[X])
  let alg : Algebra ℚ R := ((Ideal.Quotient.mk I).comp MvPolynomial.C).toAlgebra
  have h (i : A) : f i ^ (a i + 1) ∈ J := by
    by_cases hi : i = x
    · subst i; rw [hx]; exact Ideal.subset_span rfl
    let w : W := ⟨i,(hw i).mpr hi⟩
    have hz : z w ^ (a w.val + 1) = 0 := by
      unfold z
      rw [← _root_.map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨w,rfl⟩
    change f w.val ^ (a w.val + 1) ∈ J
    rw [hw',← _root_.map_pow,hz,_root_.map_zero]
    exact J.zero_mem
  let e : G.induce W ↪g G := Embedding.induce W
  obtain ⟨ω',he⟩ := factor_one e x (fun i => (hw i.val).mp i.property)
    (fun i hi => ⟨⟨i,(hw _).mpr hi⟩,rfl⟩) ω f
  have hm := val_in_ideal G a hf J f h ω'
  rw [he, hx] at hm
  have he' (i : W) : f (e i) = C (z i) := hw' i
  unfold J at hm
  have hdiv := (Ideal.mem_span_singleton (α := R[X]) (y := X ^ (a x + 1))).mp hm
  simpa only [gval, Function.comp_apply, he', _root_.map_prod, _root_.map_sub,
    show (fun i : W => G.Adj x (e i)) = fun i : W => G.Adj x i.val from rfl] using! hdiv

section
open Polynomial
variable {R : Type*} [CommRing R]

private noncomputable def kernel (x y : R) (n : ℕ) :=
  ∑ j ∈ range n, x ^ j * y ^ (n - 1 - j)

private lemma kernel_succ (x y : R) (n : ℕ) :
    kernel x y (n+1) = x ^ n + y * kernel x y n := by
  unfold kernel
  rw [sum_range_succ,Finset.mul_sum,add_comm]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show n - j = n - 1 - j + 1 by omega,pow_succ]
  ring

private lemma recur (x : R) (P : R[X]) (n : ℕ)
    (h : X ^ (n+1) ∣ (X - C x) * P) : P.coeff 0 = x ^ n * P.coeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := X_pow_dvd_iff.mp h (n+1) (by omega)
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,sub_eq_zero] at he
    rw [ih ((pow_dvd_pow X (by omega : n+1 ≤ n+1+1)).trans h), he, pow_succ,mul_assoc]

private lemma recur₂ (x y : R) (P : R[X]) (n : ℕ)
    (h : X ^ (n+1) ∣ (X - C y) * ((X - C x) * P)) :
    P.coeff 0 = x ^ n * P.coeff n + kernel x y n * ((X - C x) * P).coeff n := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    have he := X_pow_dvd_iff.mp h (n+1) (by omega)
    let Q := (X - C x) * P
    change ((X - C y) * Q).coeff (n+1) = 0 at he
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,sub_eq_zero] at he
    have hh := ih ((pow_dvd_pow X (by omega : n+1 ≤ n+1+1)).trans h)
    change P.coeff 0 = x ^ n * P.coeff n + kernel x y n * Q.coeff n at hh
    rw [hh,he,kernel_succ]
    unfold Q
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,pow_succ]
    ring

private lemma two_roots [Nontrivial R] (x y : R) (P : R[X]) (n : ℕ) (z : R)
    (hm : P.Monic) (hn : P.natDegree + 1 = n)
    (h : X ^ (n+1) ∣ (X - C y) * ((X - C x) * (P * C z))) :
    kernel x y (n+1) * z = 0 := by
  have hd : X ^ (n+1+1) ∣ (X - C y) * ((X - C x) * (X * (P * C z))) := by
    rw [pow_succ',← mul_assoc (X - C x),mul_comm (X - C x) X,mul_assoc X,
      mul_left_comm (X - C y) X]
    exact mul_dvd_mul_left _ h
  have hh := recur₂ x y _ _ hd
  have hz : (P * C z).coeff n = 0 := by
    rw [coeff_mul_C,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  have hu : (X * (P * C z)).coeff n = z := by
    rw [← hn,coeff_X_mul,coeff_mul_C,hm.coeff_natDegree,one_mul]
  rw [coeff_X_mul_zero,coeff_X_mul,hz,sub_mul,coeff_sub,coeff_X_mul,hu,
    coeff_C_mul,coeff_X_mul,hz,mul_zero,mul_zero,sub_zero,zero_add] at hh
  exact hh.symm

end

open Polynomial in
private lemma annihilate (G : SimpleGraph A) (a : A → ℕ) (u : A)
    (hu : (deg G u : ℤ) - a u = 1) (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ u)
    (hf : GraphCapFails G a) (ω : EdgeOrientation (G.induce W))
    (r s : W) (hne : r ≠ s) (hr : G.Adj u r.val) (hs : G.Adj u s.val) :
    (∑ j ∈ range (a u + 1), MvPolynomial.X r ^ j * MvPolynomial.X s ^ (a u - j)) *
      graphPolynomial (G.induce W) ω ∈ cappedIdeal (fun i : W => a i.val) := by
  classical
  let I := cappedIdeal (fun i : W => a i.val)
  let R := MvPolynomial W ℚ ⧸ I
  let z := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
  let N := univ.filter (fun i : W => G.Adj u i.val)
  have hc : N.card = deg G u := by
    rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact ⟨fun i => ⟨i.val.val,(mem_filter.mp i.2).2⟩,
      fun j => ⟨⟨j.val,(hw _).mpr (show G.Adj u j.val from j.property).ne.symm⟩,
        mem_filter.mpr ⟨mem_univ _,j.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
  have sn : s ∈ N := mem_filter.mpr ⟨mem_univ _,hs⟩
  have rn : r ∈ N.erase s := mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  let P := ∏ i ∈ (N.erase s).erase r, (X - C (z i))
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [graphPolynomial,_root_.map_mul,_root_.map_sum,_root_.map_prod,
    _root_.map_sub,_root_.map_pow]
  change kernel (z r) (z s) (a u + 1) * gval ω z = 0
  rcases subsingleton_or_nontrivial R with ht|ht
  · exact Subsingleton.elim _ _
  apply two_roots _ _ P _ _ (monic_prod_X_sub_C _ _)
  · unfold P
    rw [natDegree_finsetProd_X_sub_C_eq_card,card_erase_of_mem rn,card_erase_of_mem sn,hc]
    have := card_pos.mpr ⟨r,rn⟩
    rw [card_erase_of_mem sn,hc] at this
    omega
  · have h := vertex_slice G a u W hw hf ω
    change X ^ (a u + 1) ∣ (∏ i ∈ N, (X - C (z i))) * C (gval ω z) at h
    rw [← mul_prod_erase _ _ sn, ← mul_prod_erase _ _ rn,mul_assoc,mul_assoc] at h
    exact h

open Polynomial in
private lemma omit_pair {R : Type*} [CommRing R] (x y : R) (P : R[X]) (n : ℕ)
    (hx : x ^ n = 0) (hy : y ^ n = 0) (hd : C (x - y) ∣ P)
    (h : X ^ (n+1) ∣ (X - C y) * ((X - C x) * P)) : P.coeff 0 = 0 := by
  rw [recur₂ x y P n h,hx,zero_mul,zero_add]
  have hd' : C (x-y) ∣ (X - C x) * P := dvd_mul_of_dvd_right hd _
  obtain ⟨Q,hQ⟩ := hd'
  rw [hQ,coeff_C_mul,← mul_assoc,kernel,geom_sum₂_mul,hx,hy,sub_self,zero_mul]

open Polynomial in
private lemma omit_clique {R : Type*} [CommRing R] (J : SimpleGraph B)
    (ω : EdgeOrientation J) (z : B → R) (K : Finset B) (n : ℕ) (P : R[X])
    (hK : K.card ≤ 2) (hc : J.IsClique (K : Set B))
    (hz : ∀ i ∈ K, z i ^ n = 0)
    (h : X ^ (n+1) ∣ (∏ i ∈ K, (X - C (z i))) * (P * C (gval ω z))) :
    (P * C (gval ω z)).coeff 0 = 0 := by
  classical
  rcases (show K.card = 0 ∨ K.card = 1 ∨ K.card = 2 by omega) with e | e | e
  · rw [card_eq_zero.mp e,prod_empty,one_mul] at h
    exact X_pow_dvd_iff.mp h 0 (by omega)
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    rw [prod_singleton] at h
    rw [recur _ _ _ h,hz _ (mem_singleton_self _),zero_mul]
  obtain ⟨y,x,ne,rfl⟩ := card_eq_two.mp e
  have hxy : J.Adj x y := hc (by simp) (by simp) ne.symm
  rw [prod_insert (by simp [ne]),prod_singleton,mul_assoc] at h
  apply omit_pair _ _ _ _ (hz x (by simp)) (hz y (by simp)) _ h
  apply dvd_mul_of_dvd_right
  apply _root_.map_dvd
  let e : J.edgeSet := ⟨s(x,y),hxy⟩
  have he : s((ω.chooseDart e).fst,(ω.chooseDart e).snd) = s(x,y) := ω.edge_eq e
  unfold gval
  rw [← mul_prod_erase _ _ (mem_univ e)]
  apply dvd_mul_of_dvd_left
  rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b]
  exact ⟨-1,by ring⟩

omit [Fintype B] in
private lemma prod_sign_zero {R : Type*} [CommRing R] (s : Finset B) (z : B → R) (x : R)
    (h : (∏ i ∈ s, -z i) * x = 0) : s.prod z * x = 0 := by
  rw [Finset.prod_neg,mul_assoc] at h
  exact ((IsUnit.neg isUnit_one).pow _).mul_right_eq_zero.mp h

open Polynomial in
private lemma omit_spokes [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ) (u : A)
    (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ u)
    (hf : GraphCapFails G a) (K : Finset W)
    (hK : K.card ≤ 2) (hc : (G.induce W).IsClique (K : Set W))
    (hk : ∀ i ∈ K, G.Adj u i.val ∧ a i.val < a u)
    (b : W → ℕ) (hb : ∀ i, a i.val = b i + if G.Adj u i.val ∧ i ∉ K then 1 else 0) :
    GraphCapFails (G.induce W) b := by
  classical
  by_contra h
  let I := cappedIdeal (fun i : W => a i.val)
  let z := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
  let N := univ.filter (fun i : W => G.Adj u i.val)
  let ω := orient (G.induce W)
  have sub : K ⊆ N := fun i hi => mem_filter.mpr ⟨mem_univ _,(hk i hi).1⟩
  have hv := vertex_slice G a u W hw hf ω
  change X ^ (a u + 1) ∣ (∏ i ∈ N, (X - C (z i))) * C (gval ω z) at hv
  let P := ∏ i ∈ N \ K, (X - C (z i))
  rw [← prod_sdiff sub,mul_assoc] at hv
  have hh := omit_clique (G.induce W) ω z K (a u) P hK hc (by
    intro i hi
    have hz : z i ^ (a i.val + 1) = 0 := by
      unfold z
      rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i,rfl⟩
    exact pow_eq_zero_of_le (hk i hi).2 hz) (dvd_trans hv (dvd_of_eq (mul_left_comm _ _ _)))
  have hn := residue_nonzero (G.induce W) (fun i => a i.val) b (N \ K)
    (by intro i; simpa [N] using hb i) (survives_of_not_fails h) ω
  rw [coeff_mul_C,← constantCoeff_apply] at hh
  simp only [P,_root_.map_prod,_root_.map_sub,show constantCoeff (X : (MvPolynomial W ℚ ⧸ I)[X]) = 0 by simp [constantCoeff_apply],
    show ∀ i : W, constantCoeff (C (z i)) = z i by simp [constantCoeff_apply],zero_sub] at hh
  apply hn
  exact prod_sign_zero (N \ K) z _ hh

end Slice

-- A unit root and two independent neighbors give a failure after marking both neighbors.
private theorem pairFail {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ)
    (hf : GraphCapFails G a)
    (u r s : A) (hu : (deg G u : ℤ) - a u = 1) (hr : G.Adj u r) (hs : G.Adj u s)
    (hne : r ≠ s) (hna : ¬G.Adj r s) (hsum : a u ≤ a r + a s) :
    let B : Set A := (↑({u} : Finset A) : Set A)ᶜ
    let I : Finset B := {⟨r,by simpa [B] using hr.ne.symm⟩,⟨s,by simpa [B] using hs.ne.symm⟩}
    ¬ GraphCapSurvivesInt ((G.induce B).induce (↑I : Set B)ᶜ)
        (fun w => (a w.val.val : ℤ) - degIn (G.induce B) I w.val) := by
  classical
  intro B I h
  let x : B := ⟨r,by simpa [B] using hr.ne.symm⟩
  let y : B := ⟨s,by simpa [B] using hs.ne.symm⟩
  have hxy : x ≠ y := fun e => hne (congrArg Subtype.val e)
  have hi : (G.induce B).IsIndepSet (I : Set B) := by
    change (G.induce B).IsIndepSet (↑({x,y} : Finset B) : Set B)
    intro i h₁ j h₂ hij
    simp only [mem_coe,mem_insert,mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact (hij rfl).elim
    · exact hna
    · exact fun h => hna h.symm
    · exact (hij rfl).elim
  obtain ⟨ω,t,ht,hz,hn⟩ := (capFails_iff_coeff_zero.2.2.2 (G.induce B)
    (fun i => a i.val) I hi).mpr (by convert! h using 1)
  have hmul := annihilate G a u hu B (by simp [B]) hf ω x y hxy hr hs
  exact detect_pair (fun i : B => a i.val) _ x y hxy t ht
    (hz x (mem_insert_self ..)) (hz y (mem_insert_of_mem (mem_singleton_self _))) hn
    (a u) hsum (by convert! hmul using 1)

private theorem twoDeg {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) {r s : A}
    (h : r ≠ s) (x : A) :
    degIn G {r,s} x = (if G.Adj r x then 1 else 0) + (if G.Adj s x then 1 else 0) := by
  have hh : degIn G {r,s} x = ∑ z ∈ ({r,s} : Finset A), if G.Adj x z then 1 else 0 := by rw [degIn_card,card_filter]
  rw [hh, sum_insert (by simp [h]), sum_singleton, adj_comm (u := x) (v := r), adj_comm (u := x) (v := s)]

set_option maxHeartbeats 320000 in
private theorem marked {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : R.piPot S ≤ 14)
    (h7 : ∀ i ∈ S, q R S i ≤ 7)
    {u r s : R.FVert} (hu : u ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hc : R.IsCUnit u) (hur : R.F.Adj u r) (hus : R.F.Adj u s)
    (hne : r ≠ s) (hna : ¬R.F.Adj r s) (hle : q R S r + q R S s ≤ 10 + q R S u) :
    Failed R ((S \ {r,s}).erase u) (q R (S \ {r,s})) := by
  classical
  let G := R.F.induce (S : Set R.FVert)
  let a (v : S) := 10 - q R S v.val
  let v : S := ⟨u,hu⟩
  let x : S := ⟨r,hr⟩
  let y : S := ⟨s,ht⟩
  have he (i : S) : (deg G i : ℤ) - a i = R.cDemand i.val := by
    change (deg (R.F.induce (S : Set R.FVert)) i : ℤ) - ((10 - q R S i.val : ℕ) : ℤ) = _
    rw [deg_induced]
    have := qeq R S i.val
    have := h7 _ i.2
    omega
  have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
  have hn := pairFail G a (start R hs hp h7)
    v x y ((he v).trans hc) hur hus hxy hna (by
      change 10 - q R S u ≤ 10 - q R S r + (10 - q R S s)
      have := h7 _ hu
      omega)
  let B : Set S := (↑({v} : Finset S) : Set S)ᶜ
  let xx : B := ⟨x,by simp [B,x,v,hur.ne.symm]⟩
  let yy : B := ⟨y,by simp [B,y,v,hus.ne.symm]⟩
  let I : Finset B := {xx,yy}
  let T := (S \ {r,s}).erase u
  let C := (↑I : Set B)ᶜ
  have mem (i : B) : i ∈ C ↔ i.val.val ≠ r ∧ i.val.val ≠ s := by
    simp only [C,I,Set.mem_compl_iff,mem_coe,mem_insert,mem_singleton,not_or]
    exact and_congr (not_congr ⟨fun h => congrArg (fun z : B => z.val.val) h,fun h => Subtype.ext (Subtype.ext h)⟩) (not_congr ⟨fun h => congrArg (fun z : B => z.val.val) h,fun h => Subtype.ext (Subtype.ext h)⟩)
  let e : R.F.induce (T : Set R.FVert) ≃g (G.induce B).induce C := by
    refine RelIso.mk (Equiv.ofBijective (fun i : T => ?_) ?_) ?_
    · have h := mem_erase.mp i.2
      have h' := mem_sdiff.mp h.2
      let j : B := ⟨⟨i.val,h'.1⟩,by simp [B,v,h.1]⟩
      exact ⟨j,(mem j).mpr (by simpa [j] using h'.2)⟩
    · constructor
      · intro i j hij
        exact Subtype.ext (congrArg (fun z : C => z.val.val.val) hij)
      · intro i
        have h : i.val.val.val ≠ u := by
          exact fun h => i.val.property (mem_singleton.mpr (Subtype.ext h))
        exact ⟨⟨i.val.val.val,mem_erase.mpr ⟨h,mem_sdiff.mpr
          ⟨i.val.val.property,by simpa using (mem i.val).mp i.property⟩⟩⟩,rfl⟩
    · exact Iff.rfl
  by_contra h
  apply hn
  exact transport_survival (a := fun i : T => ((10 - q R (S \ {r,s}) i.val : ℕ) : ℤ)) (b := fun z : C => (a z.val.val : ℤ) - degIn (G.induce B) I z.val) e (by
    intro i
    have hsub : ({r,s} : Finset R.FVert) ⊆ S := insert_subset hr (singleton_subset_iff.mpr ht)
    change _ = (a (e i).val.val : ℤ) - (degIn (G.induce B) {xx,yy} (e i).val : ℤ)
    rw [twoDeg _ (show xx ≠ yy from fun h => hxy (congrArg Subtype.val h)),qdiff R hsub]
    change _ = ((10 - q R S i.val : ℕ) : ℤ) - ((if R.F.Adj r i.val then 1 else 0) +
      (if R.F.Adj s i.val then 1 else 0) : ℕ)
    rw [twoDeg _ hne]
    have := h7 _ (mem_sdiff.mp (mem_erase.mp i.property).2).1
    split_ifs <;> omega
    ) (survives_of_not_fails h)

private theorem mono {S T : Finset R.FVert} (h : S ⊆ T) (i : R.FVert) :
    degIn R.F S i ≤ degIn R.F T i := by
  rw [degIn_card, degIn_card]
  exact card_le_card (filter_subset_filter _ h)

private theorem touch {S : Finset R.FVert} {u i : R.FVert} (h : u ∈ S) (ha : R.F.Adj i u) :
    1 ≤ degIn R.F S i := by
  rw [degIn_card]
  exact card_pos.mpr ⟨u,mem_filter.mpr ⟨h,ha⟩⟩

-- No vertex outside B can be released using only vertices of B.
private def Closed (T B : Finset R.FVert) :=
  ∀ i ∈ T, i ∉ B → (degIn R.F B i : ℤ) < R.cDemand i

private theorem spread {T B : Finset R.FVert} (hc : Closed R T B) {u v : R.FVert}
    (hu : u ∈ B) (hv : v ∈ T) (h : R.IsCUnit v) (e : R.F.Adj u v) : v ∈ B := by
  by_contra hn
  have hh := hc _ hv hn
  rw [show R.cDemand v = 1 from h] at hh
  have := touch R hu e.symm
  omega

-- B is the complement of a minimal failure. A is the complement of its budget witness.
-- Equality of potentials forces every exempted vertex into A.
private theorem obstruction {T U : Finset R.FVert} {p : R.FVert → ℕ}
    (hu : U ⊆ T) (hf : Failed R U p) (hp : ∀ i ∈ U, p i ≤ 9 ∧ p i ≤ q R T i) :
    ∃ A ⊆ T, ∃ B ⊆ A, T \ U ⊆ B ∧ Closed R T B ∧
      R.piPot A + 12 ≤ R.piPot T ∧
      (∀ i ∈ T, p i < q R T i → R.piPot A + 12 = R.piPot T → i ∈ A) ∧
      (∀ i ∈ T, p i < q R T i → R.IsCUnit i → i ∈ B) := by
  obtain ⟨W,hw,hpos,Z,hz,hbad⟩ := witness R hf (fun i hi => by
    have := mono R hu i
    have := qeq R U i
    have := qeq R T i
    obtain ⟨h₁,h₂⟩ := hp i hi
    exact ⟨h₁,by omega⟩)
  have hwt := hw.trans hu
  have hzt := hz.trans hwt
  have hd := delta R hzt
  rw [← Nat.cast_sum] at hd
  have hle := sum_le_sum (s := Z) (f := p) (g := q R T)
    (fun i hi => (hp i (hw (hz hi))).2)
  refine ⟨T \ Z,sdiff_subset,T \ W,sdiff_subset_sdiff (Subset.refl _) hz,
    sdiff_subset_sdiff (Subset.refl _) hw,?_,by omega,?_,?_⟩
  · intro i hi hn
    have hiw : i ∈ W := by by_contra h; exact hn (mem_sdiff.mpr ⟨hi,h⟩)
    have := hpos _ hiw
    have := (hp _ (hw hiw)).2
    have := qeq R T i
    have := degIn_sdiff R.F hwt i
    omega
  · intro i hi hiq he
    refine mem_sdiff.mpr ⟨hi,fun hiz => ?_⟩
    have := sum_lt_sum (s := Z) (f := p) (g := q R T)
      (fun j hj => (hp j (hw (hz hj))).2) ⟨i,hiz,hiq⟩
    omega
  · intro i hi hiq hc
    refine mem_sdiff.mpr ⟨hi,fun hiw => ?_⟩
    have := hpos _ hiw
    have := qeq R T i
    have := mono R hwt i
    unfold ProperChargedRestriction.IsCUnit at hc
    omega

private theorem pairBound {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : R.piPot S ≤ 14)
    (h7 : ∀ i ∈ S, q R S i ≤ 7)
    {u r s : R.FVert} (hu : u ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hc : R.IsCUnit u) (hur : R.F.Adj u r) (hus : R.F.Adj u s)
    (hne : r ≠ s) (hna : ¬R.F.Adj r s) (hle : q R S r + q R S s ≤ 10 + q R S u) :
    ∃ A ⊆ S \ {r,s}, ∃ B ⊆ A, u ∈ B ∧ Closed R (S \ {r,s}) B ∧
      R.piPot A + q R S r + q R S s ≤ R.piPot S := by
  have hf := marked R hs hp h7 hu hr ht hc hur hus hne hna hle
  have hsub : ({r,s} : Finset R.FVert) ⊆ S := insert_subset hr (singleton_subset_iff.mpr ht)
  have he : inducedEdges R.F {r,s} = 0 := by
    have h := sum_degIn R.F {r,s}
    simp [twoDeg R.F hne,hne,hna,show ¬ R.F.Adj s r from fun e => hna e.symm] at h
    omega
  have hd := delta R hsub
  simp only [he, sum_insert (show r ∉ ({s} : Finset R.FVert) by simp [hne]),sum_singleton,
    card_insert_of_notMem (show r ∉ ({s} : Finset R.FVert) by simp [hne]),card_singleton] at hd
  obtain ⟨A,ha,B,hb,hu',hcl,hp',_⟩ := obstruction R (erase_subset _ _) hf (fun i hi => by
    have h := h7 _ (mem_sdiff.mp (mem_erase.mp hi).2).1
    refine ⟨?_,le_rfl⟩
    rw [qdiff R hsub,twoDeg _ hne]
    split_ifs <;> omega)
  exact ⟨A,ha,B,hb,hu' (by simp [hu,hur.ne,hus.ne]),hcl,by omega⟩

private noncomputable def chargeAfter (p : R.FVert → ℕ) (v : R.FVert)
    (E : Finset R.FVert) (i : R.FVert) := p i + if R.F.Adj v i ∧ i ∉ E then 1 else 0

private theorem delete {S E : Finset R.FVert} {v : R.FVert} {p : R.FVert → ℕ}
    (hf : Failed R S p) (hp : ∀ i ∈ S, p i ≤ 9) (hv : v ∈ S)
    (hsmall : E.card ≤ 2) (he : R.F.IsClique (E : Set R.FVert))
    (hle : ∀ i ∈ E, R.F.Adj v i ∧ p v < p i) :
    Failed R (S.erase v) (chargeAfter R p v E) := by
  classical
  let G := R.F.induce (S : Set R.FVert)
  let a (i : S) := 10 - p i.val
  let x : S := ⟨v,hv⟩
  let W : Set S := {i | i ≠ x}
  let K := univ.filter (fun i : W => i.val.val ∈ E)
  let b (i : W) := 10 - chargeAfter R p v E i.val.val
  have hcard : K.card ≤ 2 := by
    apply le_trans _ hsmall
    exact card_le_card_of_injOn (fun i : W => i.val.val)
      (fun i hi => (mem_filter.mp hi).2) (fun i _ j _ eq => Subtype.ext (Subtype.ext eq))
  have hcl : (G.induce W).IsClique (K : Set W) := by
    intro i hi j hj ne
    exact he (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (fun h => ne (Subtype.ext (Subtype.ext h)))
  have hdel := omit_spokes G a x W (fun _ => Iff.rfl) hf K hcard hcl (by
    intro i hi
    obtain ⟨adj,le⟩ := hle _ (mem_filter.mp hi).2
    have := hp _ i.val.property
    exact ⟨adj,show 10 - p i.val.val < 10 - p v by omega⟩) b (by
      intro i
      change 10 - p i.val.val = b i + if R.F.Adj v i.val.val ∧ i ∉ K then 1 else 0
      simp only [b,K,mem_filter,mem_univ,true_and,chargeAfter]
      have := hp _ i.val.property
      split_ifs <;> omega)
  let g : G.induce W ≃g R.F.induce (↑(S.erase v) : Set R.FVert) := {
    toFun := fun i => ⟨i.val.val,mem_erase.mpr
      ⟨fun e => i.property (Subtype.ext e),i.val.property⟩⟩
    invFun := fun j => ⟨⟨j.val,(mem_erase.mp j.property).2⟩,
      fun h => (mem_erase.mp j.property).1 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact transfer_failure g (fun _ => rfl) (fail_cast hdel)

private theorem size : (univ : Finset R.FVert).card = R.fVerts.card :=
  card_univ.trans (Fintype.card_coe _)
private theorem cliqueBound (K : Finset R.FVert) (h : R.F.IsClique (K : Set R.FVert)) :
    K.card ≤ 8 := by
  let e : R.F ↪g D := (Embedding.induce (R.fVerts : Set M.Vert)).trans
    (Embedding.induce (M.verts : Set V))
  rw [← card_map (f := e.toEmbedding)]
  apply not_isBiplanar_completeGraph_nine.2.2 D M.isBiplanar_D
  intro x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact e.map_rel_iff.mpr (h ha hb (fun h => hne (congrArg _ h)))

private noncomputable def side (S U : Finset R.FVert) (i : R.FVert) :=
  (S \ U).filter (R.F.Adj i)

private theorem sideSize {U S : Finset R.FVert} (h : U ⊆ S) {i : R.FVert}
    (hi : R.IsCUnit i) :
    (side R S U i).card + degIn R.F U i + q R S i = 11 := by
  have := degIn_sdiff R.F h i
  rw [degIn_card R.F (S \ U)] at this
  have he := qeq R S i
  rw [show R.cDemand i = 1 from hi] at he
  unfold side
  omega

private theorem compareLoss {S : Finset R.FVert} (hs : 4 ≤ S.card)
    (h7 : ∀ i ∈ S, q R S i ≤ 8)
    {u v r : R.FVert} (hu : u ∈ S) (hv : v ∈ S) (hr : r ∈ S)
    (cu : R.IsCUnit u) (cv : R.IsCUnit v) (uv : R.F.Adj u v)
    (ur : R.F.Adj u r) (ne : v ≠ r)
    (hp : R.piPot S ≤ 14 + q R S r) : q R S u ≤ q R S r := by
  by_contra! bad
  have hf := delete R (E := {u}) (initial R (by omega) (fun i hi => (h7 i hi).trans (by decide)))
    (fun _ hi => (h7 _ hi).trans (by decide)) hr
    (by simp) (by simp) (by simpa using And.intro ur.symm bad)
  have hq (i : R.FVert) : q R (S.erase r) i =
      q R S i + if R.F.Adj r i then 1 else 0 := by
    rw [← sdiff_singleton_eq_erase, qdiff R (singleton_subset_iff.mpr hr),degIn_card,
      filter_singleton,adj_comm (u := i) (v := r)]
    split <;> simp
  obtain ⟨A,ha,B,hb,_,cl,le,_,hroot⟩ :=
    obstruction R (Subset.refl _) hf (fun i hi => by
      have := h7 _ (mem_erase.mp hi).2
      rw [hq]
      unfold chargeAfter
      split_ifs <;> first | omega | tauto)
  have ub := hroot u (mem_erase.mpr ⟨ur.ne,hu⟩) (by simp [hq,chargeAfter,ur.symm]) cu
  have vb := spread R cl ub (mem_erase.mpr ⟨ne,hv⟩) cv uv
  have hk := card_le_card (insert_subset (hb ub) (singleton_subset_iff.mpr (hb vb)))
  rw [card_pair uv.ne] at hk
  have := (lower R A).2.1 hk
  rw [erase R S _ hr] at le
  omega

private theorem compareQ {S : Finset R.FVert} (hs : 4 ≤ S.card) (_hp : R.piPot S ≤ 14)
    (h7 : ∀ i ∈ S, q R S i ≤ 8)
    {u v r : R.FVert} (hu : u ∈ S) (hv : v ∈ S) (hr : r ∈ S)
    (cu : R.IsCUnit u) (cv : R.IsCUnit v) (uv : R.F.Adj u v)
    (ur : R.F.Adj u r) (ne : v ≠ r) : q R S u ≤ q R S r := by
  exact compareLoss R hs h7 hu hv hr cu cv uv ur ne (by omega)

private theorem heavy {S K : Finset R.FVert} (sub : K ⊆ S)
    (cl : R.F.IsClique (K : Set R.FVert)) {a : ℕ} (ha : ∀ i ∈ K, a ≤ q R S i) :
    R.piPot (S \ K) + K.card.choose 2 + (K.card : ℤ) * a ≤ R.piPot S + 6 * K.card := by
  have hs := sum_le_sum (s := K) (f := fun _ => a) ha
  rw [sum_const,smul_eq_mul] at hs
  have := delta R sub
  rw [clique_edges _ _ cl,← Nat.cast_sum] at this
  have hm : (K.card : ℤ) * a ≤ ↑(∑ i ∈ K, q R S i) := by exact_mod_cast hs
  omega

-- A heavily charged unit endpoint forces a dense exterior neighborhood.

private theorem edgeBound {S : Finset R.FVert} (hs : 9 ≤ S.card) (hp : R.piPot S ≤ 14)
    (h7 : ∀ i ∈ S, q R S i ≤ 7)
    {u v : R.FVert} (hu : u ∈ S) (hv : v ∈ S) (cu : R.IsCUnit u)
    (cv : R.IsCUnit v) (ha : R.F.Adj u v) (neg : 3 ≤ q R S u)
    (pair : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → ¬ R.F.Adj r s → r ≠ v → r ≠ u →
        R.F.Adj u r → q R S r + q R S s ≤ 10 + q R S u) :
    ∃ K : Finset R.FVert, K ⊆ S ∧ R.F.IsClique (K : Set R.FVert) ∧ u ∈ K ∧
      K.card = 8 ∧ S.card ≤ 10 ∧ q R S u = 3 ∧ v ∉ K := by
  let K := insert u (side R S {u,v} u)
  have sub : K ⊆ S := insert_subset hu (fun i hi => (mem_sdiff.mp (mem_filter.mp hi).1).1)
  have le (i) (hi : i ∈ K) : q R S u ≤ q R S i := by
    rcases mem_insert.mp hi with e|h
    · rw [e]
    exact compareQ R (by omega) hp (fun i h => (h7 i h).trans (by decide)) hu hv (sub hi) cu cv ha
      (mem_filter.mp h).2 (fun eq => (mem_sdiff.mp (mem_filter.mp h).1).2
        (mem_insert_of_mem (mem_singleton.mpr eq.symm)))
  have cl : R.F.IsClique (K : Set R.FVert) := by
    intro r hr s ht ne
    have hqr := le _ hr
    have hqs := le _ ht
    have h₁ := sub hr
    have h₂ := sub ht
    rcases mem_insert.mp hr with er|er <;> rcases mem_insert.mp ht with es|es
    · exact (ne (er.trans es.symm)).elim
    · subst r; exact (mem_filter.mp es).2
    · subst s; exact (mem_filter.mp er).2.symm
    by_contra hn
    obtain ⟨A,a,B,b,ub,hc,hd⟩ := pairBound R (by omega) hp h7
      hu h₁ h₂ cu (mem_filter.mp er).2 (mem_filter.mp es).2 ne hn
      (pair r h₁ s h₂ ne hn (by
        rintro rfl
        exact (mem_sdiff.mp (mem_filter.mp er).1).2 (by simp)) (mem_filter.mp er).2.ne'
        (mem_filter.mp er).2)
    have vr : v ≠ r := by
      rintro rfl
      exact (mem_sdiff.mp (mem_filter.mp er).1).2 (by simp)
    have vs : v ≠ s := by
      rintro rfl
      exact (mem_sdiff.mp (mem_filter.mp es).1).2 (by simp)
    have vb := spread R hc ub (show v ∈ S \ {r,s} by simp [hv,vr,vs]) cv ha
    have ht := card_le_card (insert_subset (b ub) (singleton_subset_iff.mpr (b vb)))
    rw [card_pair ha.ne] at ht
    have := (lower R A).2.1 ht
    omega
  have hk : K.card + q R S u = 11 := by
    have ht := sideSize R (insert_subset hu (singleton_subset_iff.mpr hv)) cu
    simp [twoDeg R.F ha.ne,ha.symm] at ht
    unfold K
    rw [card_insert_of_notMem (fun h => (mem_filter.mp h).2.ne rfl)]
    omega
  have := h7 u hu
  have hb := cliqueBound R K cl
  have hi := heavy R sub cl le
  have hl := lower R (S \ K)
  rw [card_sdiff_of_subset sub] at hl
  have h4 : 4 ≤ K.card := by omega
  refine ⟨K,sub,cl,mem_insert_self ..,?_⟩
  by_cases h : K.card = 8
  · have := hl.2.2.1
    rw [h] at hi
    norm_num [Nat.choose] at hi
    exact ⟨h,by omega,by omega,by simp [K,side,ha.ne.symm]⟩
  have := hl.2.1 (by omega)
  interval_cases K.card <;> norm_num [Nat.choose] at hi <;> omega

private theorem highEndpoint (hs : 10 ≤ R.fVerts.card) (hp : R.H ≤ 14)
    (h7 : ∀ i, R.charge i ≤ 7) (u v : R.FVert) (cu : R.IsCUnit u)
    (cv : R.IsCUnit v) (ha : R.F.Adj u v) (neg : 3 ≤ R.charge u) :
    ∃ K : Finset R.FVert, R.F.IsClique (K : Set R.FVert) ∧ u ∈ K ∧
      K.card = 8 ∧ R.fVerts.card = 10 ∧ v ∉ K := by
  have eq (i) : q R univ i = R.charge i := by simp only [q,degIn_univ,Nat.add_sub_cancel]
  have ns := size R
  have hv := total R
  have q7 (i) (_ : i ∈ (univ : Finset R.FVert)) : q R univ i ≤ 7 := by rw [eq]; exact h7 _
  obtain ⟨K,_,hc,hu,h8,hl,_,hn⟩ := edgeBound R (S := univ) (by omega) (by omega)
    q7 (mem_univ u) (mem_univ v) cu cv ha (by rwa [eq]) (by
      intro r hr t ht _ _ rv ru er
      have := q7 r hr
      have := q7 t ht
      by_contra! bad
      have he : R.piPot (univ.erase r) ≤ 13 := by
        rw [erase R _ _ hr]; rw [eq u] at bad; omega
      have q' (i) (hi : i ∈ univ.erase r) : q R (univ.erase r) i ≤ 7 := by
        have := (lower R ((univ.erase r).erase i)).2.2.1
          (by rw [card_erase_of_mem hi,card_erase_of_mem hr]; omega)
        rw [erase R _ _ hi] at this
        omega
      have h4 : 4 ≤ q R (univ.erase r) u := by
        rw [← sdiff_singleton_eq_erase,qdiff R (singleton_subset_iff.mpr hr),eq,
          degIn_card,filter_singleton,ite_eq_left er,card_singleton]
        omega
      obtain ⟨_,_,_,_,_,_,eq',_⟩ := edgeBound R (S := univ.erase r)
        (by rw [card_erase_of_mem hr]; omega) (by omega) q'
        (mem_erase.mpr ⟨ru.symm,mem_univ _⟩) (mem_erase.mpr ⟨rv.symm,mem_univ _⟩)
        cu cv ha (by omega) (fun a ha b hb _ _ _ _ _ => by
          have := q' a ha
          have := q' b hb
          omega)
      omega)
  exact ⟨K,hc,hu,h8,by omega,hn⟩

end Floor

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V}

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

private lemma bounds (M : LoadedMinFailure D) :
    9 ≤ M.verts.card ∧ M.excess ≤ 11 ∧
    ∀ v : M.Vert, 1 ≤ M.demand v ∧ M.load v ≤ 5 := by
  obtain ⟨h,_,k,l,_⟩ := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  exact ⟨h,k,fun v => ⟨(l v).1,(l v).2.2⟩⟩
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma outsideDegree (F B : Finset M.Vert) (hc : ∀ w, w ∈ F ↔ w ∉ B)
    (v : {v // v ∈ F}) :
    deg (M.Y.induce (F : Set M.Vert)) v + (B.filter (M.Y.Adj v.val)).card = deg M.Y v.val := by
  classical
  rw [degSet, ← degAll]
  have hu : F ∪ B = Finset.univ := by ext; simp [hc]; tauto
  have hd : Disjoint F B := Finset.disjoint_left.mpr (fun a h => (hc a).mp h)
  rw [← hu, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]

end

section
open MvPolynomial
variable {A B : Type*} [Fintype A] [Fintype B]

private noncomputable def orientation (G : SimpleGraph A) : EdgeOrientation G := by
  have h (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y),he⟩,rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

private lemma signProd {E R : Type*} [Fintype E] [CommRing R]
    (f g : E → R) (h : ∀ e, f e = g e ∨ f e = -g e) :
    (∏ e, f e) = ∏ e, g e ∨ (∏ e, f e) = -(∏ e, g e) := by
  classical
  induction (Finset.univ : Finset E) using Finset.induction_on with
  | empty => simp
  | @insert e t he ih =>
    rw [Finset.prod_insert he, Finset.prod_insert he]
    rcases h e with h' | h' <;> rcases ih with ih | ih <;> simp [h', ih]

private lemma isoRow {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H)
    (ω : EdgeOrientation G) (η : EdgeOrientation H) (t : A →₀ ℕ) :
    (graphPolynomial G ω).coeff t ≠ 0 ↔ (graphPolynomial H η).coeff (t.mapDomain f) ≠ 0 := by
  classical
  let p (e : G.edgeSet) : MvPolynomial B ℚ :=
    X (f (ω.chooseDart e).fst) - X (f (ω.chooseDart e).snd)
  let q (e : H.edgeSet) : MvPolynomial B ℚ :=
    X (η.chooseDart e).fst - X (η.chooseDart e).snd
  have eq := signProd (fun e => q (f.mapEdgeSet e)) p (by
    intro e
    have he : s((η.chooseDart (f.mapEdgeSet e)).fst,(η.chooseDart (f.mapEdgeSet e)).snd) =
        s(f (ω.chooseDart e).fst,f (ω.chooseDart e).snd) :=
      (η.edge_eq _).trans (congrArg (Sym2.map f) (ω.edge_eq e).symm)
    rcases Sym2.eq_iff.mp he with ⟨u,v⟩|⟨u,v⟩ <;> simp only [p,q,u,v,neg_sub,or_true,true_or])
  have hp : (∏ e, p e) = rename f (graphPolynomial G ω) := by
    simp [p,graphPolynomial]
  rw [Fintype.prod_equiv f.mapEdgeSet _ q (fun _ => rfl),hp] at eq
  change _ ↔ (∏ e, q e).coeff (t.mapDomain f) ≠ 0
  rcases eq with eq|eq <;> rw [eq] <;> simp [coeff_rename_mapDomain f f.injective]

private lemma failIso {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H)
    {a : A → ℕ} {b : B → ℕ} (h : GraphCapFails H b) (ha : ∀ i, a i = b (f i)) :
    GraphCapFails G a := by
  classical
  intro ω t ht
  let η := orientation H
  have hh := h η (t.mapDomain f) (by
    intro v
    obtain ⟨i,rfl⟩ := f.surjective v
    rw [Finsupp.mapDomain_apply_of_injective f.injective,← ha]
    exact ht i)
  by_contra hn
  exact ((isoRow f ω η t).mp hn) hh

private lemma survived {G : SimpleGraph A} {a : A → ℕ} (h : ¬ GraphCapFails G a) :
    GraphCapSurvivesInt G (fun v => (a v : ℤ)) := by
  classical
  unfold GraphCapFails CapFails at h
  push Not at h
  obtain ⟨ω,t,ht,hn⟩ := h
  refine ⟨fun _ => by simp,fun η => ⟨t,fun v => Int.ofNat_le.mpr (ht _),?_⟩⟩
  obtain ⟨ε,hε,e⟩ := capFails_iff_coeff_zero.1 G ω η
  rw [e]
  rcases hε with rfl|rfl <;> simp [hn]
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private def failed (F : Finset M.Vert) (q : M.Vert → ℕ) :=
  GraphCapFails (M.Y.induce (F : Set M.Vert)) (fun v => 10 - q v.val)

private lemma minimalFailed (F : Finset M.Vert) (q : M.Vert → ℕ) (hf : failed M F q)
    (hlt : F.card < M.verts.card) (l : ℕ) (hl : l ≤ 9) (hq : ∀ v, q v ≤ l)
    (hdeg : ∀ v ∈ F, q v + (F.filter (M.Y.Adj v)).card ≤ deg D v.val) :
    ∃ R : ProperChargedRestriction M, R.fVerts ⊆ F ∧ (∀ v : R.FVert, R.charge v = q v.val) ∧
      12 ≤ R.H ∧ 12 - l ≤ R.fVerts.card := by
  classical
  let L := F.powerset.filter (fun s => failed M s q)
  have hm (s) : s ∈ L ↔ s ⊆ F ∧ failed M s q := by simp [L]
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image L Finset.card ⟨F,(hm _).mpr ⟨by rfl,hf⟩⟩
  obtain ⟨hs,hf'⟩ := (hm S).mp hS
  let G := M.Y.induce (S : Set M.Vert)
  let a (v : {v // v ∈ S}) := 10 - q v.val
  have proper (U : Finset {v // v ∈ S}) (hu : U.card < Fintype.card {v // v ∈ S}) :
      GraphCapSurvivesInt (G.induce (U : Set _)) (fun u => (a u.val : ℤ)) := by
    apply survived
    intro h
    let g : {v // v ∈ S} ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
    let T := U.map g
    have ts (v) (hv : v ∈ T) : v ∈ S := by
      obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
      exact w.property
    let f : M.Y.induce (T : Set M.Vert) ≃g G.induce (U : Set _) :=
      { toFun := fun v => ⟨⟨v.val,ts _ v.property⟩,by
          obtain ⟨w,hw,e⟩ := Finset.mem_map.mp v.property
          exact (show w = ⟨v.val,ts _ v.property⟩ from Subtype.ext e) ▸ hw⟩
        invFun := fun w => ⟨w.val.val,Finset.mem_map.mpr ⟨w.val,w.property,rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have ht : failed M T q := failIso f h (fun _ => rfl)
    have le := hmin T ((hm T).mpr ⟨fun v hv => hs (ts v hv),ht⟩)
    rw [Fintype.card_coe] at hu
    unfold T at le
    rw [Finset.card_map] at le
    omega
  obtain ⟨hp,hn⟩ := (reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hf',proper⟩
  have eq : (fun v => (deg G v : ℤ) - (a v : ℤ)) =
      (fun v => (deg G v : ℤ) + q v.val - 10) := by
    funext v
    have := hq v.val
    unfold a
    omega
  rw [eq] at hn
  have hpos (v) : 1 ≤ (deg G v : ℤ) + q v.val - 10 := by
    have := hp v
    have := hq v.val
    unfold a at *
    omega
  let R : ProperChargedRestriction M :=
    { fVerts := S
      proper := lt_of_le_of_lt (Finset.card_le_card hs) hlt
      charge := fun v => q v.val
      charge_le_ten := fun v => (hq _).trans (by omega)
      charge_le_deg_loss := fun v => by
        rw [degSet]
        exact le_trans (Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset_filter _ hs)) _)
          (hdeg _ (hs v.property))
      pos_demands := hpos
      nonpaying := hn }
  have ne : S.Nonempty := by
    by_contra h
    have : IsEmpty {v // v ∈ S} := ⟨fun v => h ⟨_,v.property⟩⟩
    have : IsEmpty G.edgeSet := ⟨fun e => isEmptyElim ((orientation G).chooseDart e).fst⟩
    have hh := hf' (orientation G) 0 (by simp)
    have he : graphPolynomial G (orientation G) = 1 := by
      unfold graphPolynomial
      exact Fintype.prod_empty _
    change (graphPolynomial G (orientation G)).coeff 0 = 0 at hh
    simp [he] at hh
  obtain ⟨w,hw⟩ := ne
  have hc : 12 - l ≤ S.card := by
    have h := hpos ⟨w,hw⟩
    unfold G at h
    rw [degSet] at h
    have lt : (S.filter (M.Y.Adj w)).card < S.card :=
      lt_of_le_of_lt (Finset.card_le_card (show S.filter (M.Y.Adj w) ⊆ S.erase w from
        fun a ha => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2.ne',(Finset.mem_filter.mp ha).1⟩))
        (Finset.card_erase_lt_of_mem hw)
    have := hq w
    dsimp only at h
    omega
  refine ⟨R,hs,fun _ => rfl,?_,hc⟩
  rw [Floor.total R |>.symm]
  apply Floor.floor12 R
  rw [Finset.card_univ,Fintype.card_coe]
  change 3 ≤ S.card
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma unionEdges [DecidableEq V] (S B : Finset V) (hd : Disjoint S B) :
    inducedEdges D (S ∪ B) = inducedEdges D S + inducedEdges D B +
       ∑ w ∈ S, (B.filter (D.Adj w)).card := by
  classical
  have eq := doubleEdges D (S ∪ B)
  have h (w : V) : ((S ∪ B).filter (D.Adj w)).card =
      (S.filter (D.Adj w)).card + (B.filter (D.Adj w)).card := by
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
  simp_rw [h] at eq
  rw [Finset.sum_union hd,Finset.sum_add_distrib, Finset.sum_add_distrib,← doubleEdges,
    ← doubleEdges] at eq
  have cross : ∑ w ∈ S, (B.filter (D.Adj w)).card = ∑ w ∈ B, (S.filter (D.Adj w)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [adj_comm]
  omega

noncomputable def markedQ (B E : Finset M.Vert) (v : M.Vert) :=
  M.load v + (B.filter (M.Y.Adj v)).card - (if v ∈ E then 1 else 0)

lemma markedCore (B E : Finset M.Vert) (hb : B.Nonempty) (hb3 : B.card ≤ 3)
    (hf : failed M (Finset.univ \ B) (markedQ M B E))
    (he : ∀ v ∈ E, ∃ w ∈ B, M.Y.Adj v w) :
    ∃ (R : ProperChargedRestriction M) (A : Finset M.Vert),
      (∀ v, v ∈ R.fVerts ↔ v ∉ B ∧ v ∉ A) ∧ (∀ v ∈ A, v ∉ B) ∧
      (∀ v : R.FVert, R.charge v = markedQ M B E v.val) ∧
      (∀ v : R.FVert, R.charge v ≤ 8) ∧
      (∀ v : R.FVert, R.cDemand v = M.demand v.val -
        (A.filter (M.Y.Adj v.val)).card - if v.val ∈ E then 1 else 0) ∧
      12 ≤ R.H ∧ 4 ≤ R.fVerts.card ∧
      R.H ≤ 11 + 6 * (B.card : ℤ) - (∑ b ∈ B, (M.load b : ℤ)) -
        M.potential A - ((R.fVerts.filter (· ∈ E)).card : ℤ) := by
  classical
  let F := Finset.univ \ B
  have mem (v) : v ∈ F ↔ v ∉ B := by simp [F]
  have lt : F.card < M.verts.card := by
    obtain ⟨v,hv⟩ := hb
    simpa only [Fintype.card_coe] using Finset.card_lt_univ_of_notMem
      (show v ∉ F from fun h => (mem v).mp h hv)
  have bound (v) : markedQ M B E v ≤ 8 := by
    have := ((bounds M).2.2 v).2
    have := Finset.card_filter_le B (M.Y.Adj v)
    unfold markedQ
    omega
  have hdeg (v) (hv : v ∈ F) :
      markedQ M B E v + (F.filter (M.Y.Adj v)).card ≤ deg D v.val := by
    have h := outsideDegree M F B mem ⟨v,hv⟩
    rw [degSet] at h
    have h' : M.load v + deg M.Y v ≤ deg D v.val := M.load_le_deg_loss v
    dsimp only at h
    unfold markedQ
    omega
  obtain ⟨R,sub,q,hl,hs⟩ := minimalFailed M F _ hf lt 8 (by decide) bound hdeg
  let S := R.fVerts
  let A := Finset.univ \ (S ∪ B)
  have hb' (v) (h : v ∈ S) := (mem v).mp (sub h)
  have ma (v) : v ∈ A ↔ v ∉ S ∧ v ∉ B := by simp [A,not_or]
  have ms (v) : v ∈ S ↔ v ∉ B ∧ v ∉ A := by
    rw [ma]
    exact ⟨fun h => ⟨hb' _ h,fun a => a.1 h⟩, fun h => by_contra fun hn => h.2 ⟨hn,h.1⟩⟩
  have hd : Disjoint S B := Finset.disjoint_left.mpr hb'
  have heq (v : R.FVert) : (R.charge v : ℤ) = (M.load v.val : ℤ) +
      (B.filter (M.Y.Adj v.val)).card - (if v.val ∈ E then 1 else 0) := by
    rw [q,markedQ]
    split
    next h =>
      obtain ⟨w,hw,ha⟩ := he _ h
      have := Finset.card_pos.mpr (show (B.filter (M.Y.Adj v.val)).Nonempty from
        ⟨w,Finset.mem_filter.mpr ⟨hw,ha⟩⟩)
      omega
    next => omega
  refine ⟨R,A,ms,fun _ h => ((ma _).mp h).2,q,fun v => (q v).trans_le (bound _),?_,hl,hs,?_⟩
  · intro v
    have h := outsideDegree M S (A ∪ B) (by intro w; simp [ms w,not_or,and_comm]) v
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun w hw => ((ma w).mp hw).2
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (dis.mono (Finset.filter_subset ..) (Finset.filter_subset ..))] at h
    change deg R.F v + _ = _ at h
    have := heq v
    unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
    omega
  · have ht := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2 (S ∪ B)
    rw [unionEdges S B hd,Finset.card_union_of_disjoint hd,Finset.sum_union hd] at ht
    have sum : ∑ v : R.FVert, (R.charge v : ℤ) =
        (∑ v ∈ S, (M.load v : ℤ)) + ((∑ v ∈ S, (B.filter (M.Y.Adj v)).card : ℕ) : ℤ) -
        ((S.filter (· ∈ E)).card : ℤ) := by
      simp_rw [heq]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.card_filter (· ∈ E),
        Nat.cast_sum,Nat.cast_sum]
      simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      congr 1
      · congr 1 <;> symm <;> apply Finset.sum_subtype <;> exact fun _ => Iff.rfl
      · symm; apply Finset.sum_subtype; exact fun _ => Iff.rfl
    unfold ProperChargedRestriction.H
    rw [sum]
    change (inducedEdges M.Y S : ℤ) + _ - 6 * (S.card : ℤ) ≤ _ - _ - M.potential A - _
    have := (bounds M).2.1
    unfold A S at *
    omega
end
section
open MvPolynomial Finset
variable {A : Type*} [Fintype A]
-- Use the simple-to-multigraph translation from LowerNeighbor, allowing
-- suppression at an arbitrary common clique.
private noncomputable def simpleMulti (G : SimpleGraph A) : MultiGraph A where
  mult u v := if G.Adj u v then 1 else 0
  symm u v := by rw [adj_comm]
  loopless v := by simp

private lemma multiPoly (G : SimpleGraph A) (r : A → A → Prop)
    (hr : ∀ u v : A, u ≠ v → (r u v ↔ ¬ r v u)) :
    ∃ ω : EdgeOrientation G, graphPolynomial G ω =
      ∏ p : {z : A × A // z.1 ≠ z.2 ∧ r z.1 z.2},
        (X p.1.1 - X p.1.2) ^ (simpleMulti G).mult p.1.1 p.1.2 := by
  classical
  let P := {z : A × A // z.1 ≠ z.2 ∧ r z.1 z.2}
  let R := {p : P // G.Adj p.1.1 p.1.2}
  let f : R → G.edgeSet := fun p => ⟨s(p.1.1.1,p.1.1.2),p.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨⟨u,v⟩,hn,hu⟩,h⟩ ⟨⟨⟨w,z⟩,hm,hw⟩,g⟩ he
      have he' : s(u,v) = s(w,z) := congrArg Subtype.val he
      rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact ((hr _ _ hn).mp hu hw).elim
    · rintro ⟨e,he⟩
      induction e using Sym2.ind with
      | _ u v =>
        change G.Adj u v at he
        by_cases h : r u v
        · exact ⟨⟨⟨(u,v),he.ne,h⟩,he⟩,rfl⟩
        · exact ⟨⟨⟨(v,u),he.ne.symm,(hr _ _ he.ne.symm).mpr h⟩,he.symm⟩,
            Subtype.ext (Sym2.eq_swap ..)⟩
  let e := Equiv.ofBijective f hf
  let ω : EdgeOrientation G := {
    chooseDart := fun a => ⟨(e.symm a).1.1,(e.symm a).2⟩
    edge_eq := fun a => congrArg Subtype.val (e.apply_symm_apply a) }
  refine ⟨ω,?_⟩
  rw [graphPolynomial,← Equiv.prod_comp e]
  simp only [ω,Equiv.symm_apply_apply,simpleMulti]
  rw [← prod_subtype (univ.filter fun p : P => G.Adj p.1.1 p.1.2)
    (p := fun p : P => G.Adj p.1.1 p.1.2) (by simp)
    (fun p => (X p.1.1 - X p.1.2 : MvPolynomial A ℚ)),prod_filter]
  refine prod_congr rfl fun p _ => ?_
  split_ifs <;> simp_all only [pow_one,pow_zero]

private lemma toMulti (G : SimpleGraph A) (a : A → ℕ) (h : GraphCapFails G a) :
    multiGraphCapFails (simpleMulti G) (fun u => (a u : ℤ)) := by
  intro r hr
  obtain ⟨o,ho⟩ := multiPoly G r hr
  rw [← ho]
  exact Or.inr fun t ht => h o t (fun v => Int.ofNat_le.mp (ht v))

private lemma fromMulti (G : SimpleGraph A) (a : A → ℕ)
    (h : multiGraphCapFails (simpleMulti G) (fun u => (a u : ℤ))) : GraphCapFails G a := by
  classical
  let _ := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have hr (u v : A) (hn : u ≠ v) : u < v ↔ ¬ v < u := by
    rw [not_lt,lt_iff_le_and_ne]; simp [hn]
  obtain ⟨o,ho⟩ := multiPoly G (· < ·) hr
  have hh := h (· < ·) hr
  rw [← ho] at hh
  intro ω t ht
  obtain ⟨ε,he,hw⟩ := capFails_iff_coeff_zero.1 G o ω
  rcases hh with ⟨v,hv⟩|hh
  · change (a v : ℤ) < 0 at hv; omega
  · have hz := hh t (fun v => Int.ofNat_le.mpr (ht v))
    rw [hw]
    rcases he with rfl|rfl <;> simp [hz]

private lemma extractHub (G : MultiGraph A) (a : A → ℕ)
    (h : multiGraphCapFails G (fun u => (a u : ℤ))) (z : A)
    (J : SimpleGraph {v : A // v ≠ z}) (b : {v : A // v ≠ z} → ℕ)
    (he : ∀ u v : {v : A // v ≠ z}, G.mult u.val v.val = (simpleMulti J).mult u v)
    (hc : ∀ v : {v : A // v ≠ z}, b v + G.mult z v.val = a v.val) :
    GraphCapFails J b := by
  classical
  have h' := clique_merge_and_cyclic_omissions.2.1 G a z ∅ h (notMem_empty _)
    (by simp) (Or.inl (by simp))
  let g : MultiGraph {v : A // v ≠ z} := {
    mult := fun u v => G.mult u.1 v.1
    symm := fun u v => G.symm _ _
    loopless := fun u => G.loopless _ }
  have eg : g = simpleMulti J := by
    cases hh : simpleMulti J with
    | mk m s l =>
      have em := funext fun u => funext (he u)
      rw [hh] at em
      change (fun u v : {v : A // v ≠ z} => G.mult u.val v.val) = m at em
      subst m
      rfl
  apply fromMulti
  rw [← eg]
  change multiGraphCapFails g (fun v => (a v.1 : ℤ) - if v.1 ∈ (∅ : Finset A)
    then ((G.mult z v.1 - 1 : ℕ) : ℤ) else (G.mult z v.1 : ℤ)) at h'
  convert h' using 1
  funext v
  simp only [notMem_empty,↓reduceIte]
  have := hc v
  omega

private lemma mergedSimple (G : SimpleGraph A) (a : A → ℕ) (h : GraphCapFails G a)
    (r s : A) (U : Finset A) (hrs : r ≠ s) (hn : ¬ G.Adj r s) (hu : ∀ u ∈ U, G.Adj r u ∧ G.Adj s u) (cl : G.IsClique U)
    (hl : ∀ u ∈ U, a u ≤ a r + a s) :
    let B := {v : A // v ≠ r}
    let z : B := ⟨s,hrs.symm⟩
    let C := {v : B // v ≠ z}
    ∀ b : C → ℕ, (∀ v, b v +
      ((if G.Adj r v.val.val then 1 else 0) + (if G.Adj s v.val.val then 1 else 0) -
        (if v.val.val ∈ U then 1 else 0)) = a v.val.val) →
    GraphCapFails ((G.induce {v | v ≠ r}).induce {v | v ≠ z}) b := by
  classical
  intro B z C b hb
  let L := max (max (a r) (a s)) (U.sup a)
  have hL : L ≤ a r + a s := by simp [L,Finset.sup_le_iff]; exact hl
  have h' := clique_merge_and_cyclic_omissions.1 (simpleMulti G) a r s U
    (toMulti G a h) hrs (by simp [simpleMulti,hn]) (fun h => (hu _ h).1.ne rfl) (fun h => (hu _ h).2.ne rfl)
    (fun w hw => by simp [simpleMulti,(hu _ hw).1,(hu _ hw).2]) hL
  let a' : B → ℕ := fun v => if v.1 = s then a r + a s - L else a v.1
  have ea : (fun v : B => if v.val = s then ((a r + a s - L : ℕ) : ℤ) else (a v.val : ℤ)) =
      (fun v => (a' v : ℤ)) := by
    funext v
    unfold a'
    split <;> rfl
  dsimp only at h'
  erw [ea] at h'
  have hub := extractHub (A := B) _ a' h' z
  convert! hub ((G.induce {v | v ≠ r}).induce {v | v ≠ z}) b ?_ ?_ using 1
  · intro v w
    have hv : v.1.1 ≠ s := fun h => v.property (Subtype.ext h)
    have hw : w.1.1 ≠ s := fun h => w.property (Subtype.ext h)
    by_cases e : v.val = w.val
    · have ev : v = w := Subtype.ext e
      subst w
      simp [simpleMulti]
    by_cases huv : v.1.1 ∈ U ∧ w.1.1 ∈ U
    · have edge := cl huv.1 huv.2 (fun h => e (Subtype.ext h))
      simp [e,hv,hw,huv,simpleMulti,edge]
    simp [e,hv,hw,huv,simpleMulti]
  · intro v
    have hv : v.1.1 ≠ s := fun h => v.property (Subtype.ext h)
    have he : z ≠ v.val := v.property.symm
    have hz : z.val = s := rfl
    have hh := hb v
    by_cases h : v.val.val ∈ U <;> simp [he,hz,hv,a',simpleMulti,h] at hh ⊢ <;> exact hh

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma mergeCharge (r s : M.Vert) (E : Finset M.Vert) (rs : r ≠ s)
    (he : ∀ v ∈ E, M.Y.Adj r v ∧ M.Y.Adj s v) (v : M.Vert) :
    10 - markedQ M {r,s} E v +
      ((if M.Y.Adj r v then 1 else 0) + (if M.Y.Adj s v then 1 else 0) -
        (if v ∈ E then 1 else 0)) = M.cap v := by
  have := ((bounds M).2.2 v).2
  simp only [markedQ,Finset.card_filter,Finset.sum_pair rs,
    adj_comm (u := v) (v := r),adj_comm (u := v) (v := s),LoadedMinFailure.cap]
  by_cases h : v ∈ E
  · simp only [h,(he _ h).1,(he _ h).2,↓reduceIte]; omega
  simp only [h,↓reduceIte]
  split <;> split <;> omega

private lemma mergedFlat {A : Type*} [Fintype A]
    (J : SimpleGraph A) (a Q : A → ℕ) (hf : GraphCapFails J a)
    (r s : A) (E : Finset A) (rs : r ≠ s) (hn : ¬ J.Adj r s)
    (he : ∀ v ∈ E, J.Adj r v ∧ J.Adj s v) (cl : J.IsClique E)
    (hl : ∀ v ∈ E, a v ≤ a r + a s)
    (hc : ∀ v, 10 - Q v + ((if J.Adj r v then 1 else 0) + (if J.Adj s v then 1 else 0) -
        (if v ∈ E then 1 else 0)) = a v) :
    ∀ F : Finset A, (∀ w, w ∈ F ↔ w ≠ r ∧ w ≠ s) →
      GraphCapFails (J.induce (F : Set A)) (fun w => 10 - Q w.val) := by
  classical
  intro F mem
  let T := {v : A // v ≠ r}
  let i : T := ⟨s,rs.symm⟩
  let G := (J.induce {v | v ≠ r}).induce {v | v ≠ i}
  let e : J.induce (F : Set A) ≃g G :=
    { toFun := fun w => ⟨⟨w.val,((mem _).mp w.property).1⟩,
        fun h => ((mem _).mp w.property).2 (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨v.val.val,(mem _).mpr ⟨v.val.property,fun h => v.property (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine failIso e (b := fun w => 10 - Q w.val.val) ?_ (fun _ => rfl)
  refine mergedSimple J a hf r s E rs hn he cl hl (fun w => 10 - Q w.val.val) ?_
  exact fun w => hc w.val.val

set_option maxHeartbeats 500000 in
lemma mergeFail (r s : M.Vert) (E : Finset M.Vert)
    (rs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (he : ∀ v ∈ E, M.Y.Adj r v ∧ M.Y.Adj s v) (cl : M.Y.IsClique E) :
    failed M (Finset.univ \ {r,s}) (markedQ M {r,s} E) := by
  classical
  have hc := mergeCharge M r s E rs he
  have hl : ∀ v ∈ E, M.cap v ≤ M.cap r + M.cap s := by
    intro v _
    have := ((bounds M).2.2 r).2
    have := ((bounds M).2.2 s).2
    unfold LoadedMinFailure.cap
    omega
  have hf := mergedFlat M.Y M.cap (markedQ M {r,s} E) M.fails_loaded_caps r s E rs hn he cl hl (by
    intro v
    specialize hc v
    by_cases g : v ∈ E <;> simpa only [g,↓reduceIte] using hc)
  exact hf _ (by simp [not_or])
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert}

-- At total load at least four there is only room to release x. Every
-- additional common clique exemption reduces the remaining excess by one.
private lemma suppress (hx : M.IsUnitVert x) {r s : M.Vert}
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (rs : r ≠ s) (hn : ¬M.Y.Adj r s)
    (hl : 4 ≤ M.load r + M.load s) (E : Finset M.Vert)
    (ex : x ∈ E) (cl : M.Y.IsClique (E : Set M.Vert))
    (edges : ∀ i ∈ E, M.Y.Adj r i ∧ M.Y.Adj s i) :
    ∃ R : ProperChargedRestriction M,
      (∀ i, i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ r ∧ i ≠ s) ∧
      R.fVerts.card + 3 = M.verts.card ∧
      (∀ i : R.FVert, M.load i.val ≤ R.charge i ∧ R.charge i ≤ 7 ∧
        (M.Y.Adj r i.val → i.val ∉ E → M.load i.val < R.charge i)) ∧
      (∀ i : R.FVert, M.Y.Adj x i.val → M.IsDoubleVert i.val → i.val ∉ E ∧ R.IsCUnit i) ∧
      12 ≤ R.H ∧ R.H + M.load r + M.load s + E.card ≤ 19 := by
  classical
  obtain ⟨R,A,mem,off,q,_,d,h12,_,le⟩ :=
    markedCore M {r,s} E (by simp) (by simp [rs])
      (mergeFail M r s E rs hn edges cl) (fun i hi => ⟨r,by simp,(edges _ hi).1.symm⟩)
  rw [card_pair rs,sum_pair rs] at le
  have xa : x ∈ A := by
    by_contra e
    let i : R.FVert := ⟨x,(mem x).mpr ⟨by simp [xr.ne,xs.ne],e⟩⟩
    have hi : 1 ≤ R.cDemand i := R.pos_demands i
    rw [d i,ite_eq_left (show i.val ∈ E from ex),show M.demand i.val = 1 from hx] at hi
    omega
  have hp := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
    A ⟨x,xa⟩ (by simpa only [Fintype.card_coe] using
      card_lt_univ_of_notMem (show r ∉ A from fun h => off r h (by simp)))
  unfold excessCapK at hp
  have ha : A = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr xa)
    (by rw [card_singleton]; omega) |>.symm
  subst A
  have mm (i) : i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ r ∧ i ≠ s := by
    simp only [mem,mem_insert,mem_singleton]; tauto
  have hcard : R.fVerts.card + 3 = M.verts.card := by
    have eq : R.fVerts = univ \ {x,r,s} := by ext; simp [mm]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe,
      card_insert_of_notMem (by simp [xr.ne,xs.ne]),card_pair rs]
    have := (bounds M).1
    omega
  have ef : R.fVerts.filter (· ∈ E) = E.erase x := by
    ext i
    simp only [mem_filter,mm,mem_erase]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(edges _ h.2).1.ne',(edges _ h.2).2.ne'⟩,h.2⟩⟩
  rw [ef,card_erase_of_mem ex] at le
  refine ⟨R,mm,hcard,?_,?_,h12,by simp only [card_singleton] at hp; omega⟩
  · intro i
    rw [q,markedQ,card_filter,sum_pair rs,adj_comm (u := i.val) (v := r),
      adj_comm (u := i.val) (v := s)]
    have := ((bounds M).2.2 i.val).2
    by_cases e : i.val ∈ E
    · simp [e,(edges _ e).1,(edges _ e).2]; omega
    simp only [e,↓reduceIte]
    split_ifs <;> grind
  · intro i hi hd
    have he : i.val ∉ E := by
      have h : 1 ≤ R.cDemand i := R.pos_demands i
      rw [d,show M.demand i.val = 2 from hd,filter_singleton,ite_eq_left hi.symm,card_singleton] at h
      intro e
      rw [ite_eq_left e] at h
      omega
    refine ⟨he,?_⟩
    rw [ProperChargedRestriction.IsCUnit,d,show M.demand i.val = 2 from hd,
      filter_singleton,ite_eq_left hi.symm,ite_eq_right he,card_singleton]
    decide

private lemma common (hx : M.IsUnitVert x) (hl : 2 ≤ M.load x)
    (hm : ∀ i, M.Y.Adj x i → M.load x ≤ M.load i)
    {w r s : M.Vert} (hw : M.IsDoubleVert w) (xw : M.Y.Adj x w)
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (wr : M.Y.Adj w r) (ws : M.Y.Adj w s) (ne : r ≠ s) : M.Y.Adj r s := by
  by_contra hn
  obtain ⟨R,mem,_,_,hd,_,_⟩ := suppress hx xr xs ne hn
    (by have := hm r xr; have := hm s xs; omega) {x,w} (by simp) (by simp [xw])
    (by simp [xr.symm,xs.symm,wr.symm,ws.symm])
  let i : R.FVert := ⟨w,(mem _).mpr ⟨xw.ne',wr.ne,ws.ne⟩⟩
  -- Suppressing the extra double would force it to be released as well.
  exact (hd i xw hw).1 (mem_insert_of_mem (mem_singleton_self _))

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma smallClique (K : Finset M.Vert) (h : M.Y.IsClique (K : Set M.Vert)) :
    K.card ≤ 8 := by
  classical
  let f : M.Vert ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map (f := f)]
  apply not_isBiplanar_completeGraph_nine.2.2 D M.isBiplanar_D
  intro a ha b hb ne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
  exact h hu hv (fun e => ne (congrArg f e))

private lemma closedNotClique (x : M.Vert) (hx : M.IsUnitVert x)
    (hmin : ∀ v : M.Vert, M.Y.Adj x v → M.load x ≤ M.load v)
    (K : Finset M.Vert) (hk : ∀ v, v ∈ K ↔ v = x ∨ M.Y.Adj x v)
    (hc : M.Y.IsClique (K : Set M.Vert)) : False := by
  classical
  have ha : K = insert x (Finset.univ.filter (M.Y.Adj x)) := by ext; simp [hk]
  have hs : K.card + M.load x = 12 := by
    rw [ha,Finset.card_insert_of_notMem (by simp),degAll]
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
    omega
  have h8 := smallClique M K hc
  have h7 := ((bounds M).2.2 x).2
  have hl : K.card * M.load x ≤ ∑ v ∈ K, M.load v := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro v hv
    rcases (hk v).mp hv with h|h
    · rw [h]
    · exact hmin _ h
  have eq : 2 * inducedEdges M.Y K = K.card * (K.card - 1) := by
    rw [doubleEdges, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl ?_
    intro v hv
    have he : K.filter (M.Y.Adj v) = K.erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.2.ne',h.1⟩,fun h => ⟨h.2,hc hv h.2 h.1.symm⟩⟩
    rw [he,Finset.card_erase_of_mem hv]
  have hb := M.subset_budget K
  change inducedEdges M.Y K + (∑ v ∈ K, M.load v) ≤ 6 * K.card + excessCapK K.card at hb
  unfold excessCapK at hb
  rcases (show K.card = 7 ∨ K.card = 8 by omega) with e|e <;>
    rw [e] at eq hl <;> omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert}

private structure Local (M : LoadedMinFailure D) (x : M.Vert) : Prop where
  iso : M.IsIsolatedUnit x
  three : (M.centers.filter (M.Y.Adj x)).card = 3
  high : 2 ≤ M.load x
  least : ∀ i, M.Y.Adj x i → M.load x ≤ M.load i

private lemma Local.units (h : Local M x) : 4 ≤ M.units.card := by
  obtain ⟨⟨C⟩,hi⟩ := unit_deficit_identity M
  have b : (M.centers.card : ℤ) ≤ C.centerBudget := by
    simpa [TwoLayerCompletion.centerBudget] using sum_le_sum (s := M.centers) (f := fun _ => (1 : ℤ))
      (g := fun z => M.demand z - 2) (fun z hz => by
        have : 3 ≤ M.demand z := (mem_filter.mp hz).2
        omega)
  have := (hi C).1
  have := (bounds M).2.1
  have := card_filter_le M.centers (M.Y.Adj x)
  have := h.three
  omega

private lemma Local.size (h : Local M x) : 15 ≤ M.verts.card + M.load x := by
  have hd := h.iso.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hd
  have hdis : Disjoint M.units (univ.filter (M.Y.Adj x)) :=
    disjoint_left.mpr fun i hi he => h.iso.2 i (mem_filter.mp hi).2 (mem_filter.mp he).2
  have hc := card_le_univ (M.units ∪ univ.filter (M.Y.Adj x))
  rw [card_union_of_disjoint hdis,degAll,Fintype.card_coe] at hc
  have := h.units
  omega

private lemma Local.gap (h : Local M x) :
    ∃ r s, M.Y.Adj x r ∧ M.Y.Adj x s ∧ r ≠ s ∧ ¬ M.Y.Adj r s := by
  by_contra! hn
  apply closedNotClique M x h.iso.1 h.least (insert x (univ.filter (M.Y.Adj x))) (by simp)
  rw [coe_insert]
  exact IsClique.insert (fun _ ha _ hb ne => hn _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2 ne)
    (fun _ hv _ => (mem_filter.mp hv).2)

private lemma Local.le_three (h : Local M x) : M.load x ≤ 3 := by
  obtain ⟨r,s,xr,xs,ne,hn⟩ := h.gap
  have := h.high
  have := h.least _ xr
  have := h.least _ xs
  obtain ⟨_,_,_,_,_,_,_⟩ := suppress h.iso.1 xr xs ne hn (by omega) {x}
    (by simp) (by simp) (by simp [xr.symm,xs.symm])
  omega

private def DoubleAt (M : LoadedMinFailure D) (x i : M.Vert) :=
  M.IsDoubleVert i ∧ M.Y.Adj x i

private lemma Local.noPair (h : Local M x) {r s a b : M.Vert}
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (rs : r ≠ s) (hn : ¬M.Y.Adj r s)
    (ha : DoubleAt M x a) (hb : DoubleAt M x b) (ab : M.Y.Adj a b)
    (ar : a ≠ r) (as' : a ≠ s) (br : b ≠ r) (bs : b ≠ s)
    (E : Finset M.Vert) (ex : x ∈ E) (cl : M.Y.IsClique (E : Set M.Vert))
    (edges : ∀ i ∈ E, M.Y.Adj r i ∧ M.Y.Adj s i)
    (large : 7 ≤ M.load r + M.load s + E.card ∨ M.Y.Adj r a) : False := by
  classical
  have hg := h.high
  have hr := h.least _ xr
  have hs := h.least _ xs
  have pa := h.least _ ha.2
  have hsize := h.size
  have hu := h.units
  have h3 := h.le_three
  obtain ⟨R,mem,size,q,c,h12,hle⟩ := suppress h.iso.1 xr xs rs hn (by omega) E ex cl edges
  let u : R.FVert := ⟨a,(mem _).mpr ⟨ha.2.ne',ar,as'⟩⟩
  let v : R.FVert := ⟨b,(mem _).mpr ⟨hb.2.ne',br,bs⟩⟩
  obtain ⟨ae,cu⟩ := c u ha.2 ha.1
  have cv := (c v hb.2 hb.1).2
  have pq : M.load a ≤ R.charge u := (q u).1
  by_cases eq : R.H = 12
  · have := (((excess_thirteen_no_unit_k8_and_edge_charge M R (by omega) (by omega)).2
      eq).1 u v cu cv ab).1
    omega
  have pe := card_pos.mpr (show E.Nonempty from ⟨x,ex⟩)
  have p : M.load a < R.charge u := (q u).2.2 (large.resolve_left (by omega)) ae
  obtain ⟨K,ck,uk,hk,nk,vn⟩ := Floor.highEndpoint R (by omega) (by omega)
    (fun i => (q i).2.1) u v cu cv ab (by omega)
  let A := K.map (Function.Embedding.subtype _)
  have sub : A ⊆ R.fVerts := by
    intro i hi
    obtain ⟨w,_,rfl⟩ := mem_map.mp hi
    exact w.property
  have ca : M.Y.IsClique (A : Set M.Vert) := by
    intro i hi j hj ne
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hj
    exact ck hw hz (fun e => ne (congrArg _ e))
  have am : a ∈ A := mem_map.mpr ⟨u,uk,rfl⟩
  have bn : b ∉ A := by
    intro e
    obtain ⟨w,hw,ew⟩ := mem_map.mp e
    exact vn ((Subtype.ext ew : w = v) ▸ hw)
  have one : (M.units ∩ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have adj (i) (hi : i ∈ M.units ∩ A) : M.Y.Adj i a := by
      have h₁ : M.demand i = 1 := (mem_filter.mp (mem_inter.mp hi).1).2
      have h₂ : M.demand a = 2 := ha.1
      exact ca (mem_inter.mp hi).2 am (fun e => by rw [e] at h₁; omega)
    exact ((short_clique_boundary M).2 i j (mem_filter.mp (mem_inter.mp hi).1).2
      (mem_filter.mp (mem_inter.mp hj).1).2 (ca (mem_inter.mp hi).2 (mem_inter.mp hj).2 ne)).1
        a ha.1 ⟨adj _ hi,adj _ hj⟩
  have sub' : M.units \ A ⊆ insert x ((R.fVerts \ A).erase b) := by
    intro i hi
    obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
    have no := h.iso.2 i (mem_filter.mp hi).2
    by_cases e : i = x
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => no (e.symm ▸ hb.2),
      mem_sdiff.mpr ⟨(mem _).mpr ⟨e,fun e => no (e.symm ▸ xr),fun e => no (e.symm ▸ xs)⟩,ni⟩⟩)
  have hcard := (card_le_card sub').trans (card_insert_le _ _)
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨(mem _).mpr ⟨hb.2.ne',br,bs⟩,bn⟩),
    card_sdiff_of_subset sub] at hcard
  have := card_sdiff_add_card_inter M.units A
  have : A.card = 8 := (card_map _).trans hk
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert}

private lemma Local.matching (h : Local M x) {j a b : M.Vert}
    (hj : DoubleAt M x j) (ha : DoubleAt M x a) (hb : DoubleAt M x b)
    (ja : M.Y.Adj j a) (jb : M.Y.Adj j b) : a = b := by
  by_contra ne
  have ab := common h.iso.1 h.high h.least hj.1 hj.2 ha.2 hb.2 ja jb ne
  have gap : ∃ t, M.Y.Adj x t ∧ t ≠ j ∧ ¬ M.Y.Adj j t := by
    by_contra! hn
    obtain ⟨r,s,xr,xs,n,ns⟩ := h.gap
    by_cases e : r = j
    · subst r; exact ns (hn s xs n.symm)
    by_cases e' : s = j
    · subst s; exact ns (hn r xr n).symm
    exact ns (common h.iso.1 h.high h.least hj.1 hj.2 xr xs (hn _ xr e) (hn _ xs e') n)
  obtain ⟨t,xt,tj,nt⟩ := gap
  exact h.noPair hj.2 xt tj.symm nt ha hb ab ja.ne' (fun e => nt (e ▸ ja))
    jb.ne' (fun e => nt (e ▸ jb)) {x} (by simp) (by simp)
    (by simp [hj.2.symm,xt.symm]) (.inr ja)

private lemma Local.kind (h : Local M x) {i : M.Vert} (xi : M.Y.Adj x i) :
    i ∈ M.centers ∨ DoubleAt M x i := by
  have := ((bounds M).2.2 i).1
  have nt : M.demand i ≠ 1 := fun e => h.iso.2 i e xi
  by_cases e : 3 ≤ M.demand i
  · exact .inl (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact .inr ⟨show M.demand i = 2 by omega, xi⟩

private lemma Local.doubles (h : Local M x) :
    (univ.filter (DoubleAt M x)).card + M.load x = 8 := by
  have hd := h.iso.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hd
  have eq : univ.filter (M.Y.Adj x) =
      (M.centers.filter (M.Y.Adj x)) ∪ (univ.filter (DoubleAt M x)) := by
    ext i
    simp only [mem_union,mem_filter,mem_univ,true_and]
    exact ⟨fun xi => (h.kind xi).imp_left (fun he => ⟨he,xi⟩),fun h => h.elim And.right And.right⟩
  have dis : Disjoint (M.centers.filter (M.Y.Adj x)) (univ.filter (DoubleAt M x)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have : 3 ≤ M.demand i := (mem_filter.mp (mem_filter.mp hi).1).2
    have : M.demand i = 2 := (mem_filter.mp hj).2.1
    omega
  rw [← degAll,eq,card_union_of_disjoint dis,h.three] at hd
  omega

private lemma Local.independent (h : Local M x) (hg : 3 ≤ M.load x)
    {a b : M.Vert} (ha : DoubleAt M x a) (hb : DoubleAt M x b) : ¬M.Y.Adj a b := by
  classical
  intro ab
  let W := univ.filter (DoubleAt M x)
  have hw : 2 < (W \ {a,b}).card := by
    have := le_card_sdiff ({a,b} : Finset M.Vert) W
    rw [card_pair ab.ne] at this
    have h1 := h.doubles
    have := h.le_three
    unfold W at *
    omega
  obtain ⟨r,hr,s,hs,t,ht,rs,rt,st⟩ := two_lt_card.mp hw
  have mem (i) (hi : i ∈ W \ {a,b}) : DoubleAt M x i ∧ a ≠ i ∧ b ≠ i := by
    obtain ⟨h,n⟩ := mem_sdiff.mp hi
    exact ⟨(mem_filter.mp h).2,fun e => n (by simp [e]),fun e => n (by simp [e])⟩
  have adj (s) (hs : s ∈ W \ {a,b}) (ne : r ≠ s) : M.Y.Adj r s := by
    by_contra hn
    obtain ⟨dr,ar,br⟩ := mem _ hr
    obtain ⟨ds,as',bs⟩ := mem _ hs
    exact h.noPair dr.2 ds.2 ne hn ha hb ab ar as' br bs {x} (by simp) (by simp)
      (by simp [dr.2.symm,ds.2.symm])
      (.inl (by have := h.least _ dr.2; have := h.least _ ds.2; simp; omega))
  exact st (h.matching (mem _ hr).1 (mem _ hs).1 (mem _ ht).1 (adj s hs rs) (adj t ht rt))

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert} (C : TwoLayerCompletion M)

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
  simpa only [mem_univ,filter_true,degAll] using spoke_image C ℓ x univ

private lemma split_count (x : M.Vert) (A : Finset M.Vert) :
    (A.filter ((C.layerGraph 0).Adj x)).card + (A.filter ((C.layerGraph 1).Adj x)).card =
      (A.filter (M.Y.Adj x)).card := by
  have h : Disjoint (A.filter ((C.layerGraph 0).Adj x)) (A.filter ((C.layerGraph 1).Adj x)) :=
    Finset.disjoint_left.mpr fun i hi hj =>
      SimpleGraph.disjoint_left.mp C.layers_disjoint x i (mem_filter.mp hi).2 (mem_filter.mp hj).2
  rw [← card_union_of_disjoint h,← C.layers_sup,← filter_or]
  congr 1
  ext i
  simp

private lemma whole_count (ℓ : Fin 2) (x : M.Vert) :
    ((spokes C ℓ x).filter (C.IsWhollyOriginalDart ℓ)).card =
      C.whollyOriginalFacesAt ℓ x := by
  rw [TwoLayerCompletion.whollyOriginalFacesAt,Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext d
  simp only [mem_filter,spoke_mem,mem_univ,true_and]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.1 ▸ h.2.1⟩,h.2⟩⟩

private lemma step {ℓ : Fin 2} {d : (C.tri ℓ).graph.Dart}
    (hd : d ∈ spokes C ℓ x) (ho : C.IsWhollyOriginalDart ℓ d) :
    let e := (C.tri ℓ).map.rot.symm d
    e ∈ spokes C ℓ x ∧ M.Y.Adj d.snd e.snd := by
  intro e
  have eq : e = (C.facePerm ℓ (C.facePerm ℓ d)).symm :=
    (Equiv.symm_apply_eq _).mpr (C.face_cube ℓ d).symm
  have hx := ((spoke_mem C).mp hd).1
  have h := ho.2.1
  rw [C.face_src] at h
  rw [eq,spoke_mem]
  have hf := ho.2.2
  rw [C.face_end,hx] at hf
  exact ⟨⟨(C.face_end ℓ d).trans hx,hf.symm⟩, by
    change M.Y.Adj d.snd (C.facePerm ℓ (C.facePerm ℓ d)).fst
    rw [C.face_src]
    exact C.layer_le ℓ h⟩

private lemma no_three (h : Local M x) (hf : C.f x ≤ 1) : M.load x = 2 := by
  by_contra en
  have g := h.high
  have ind := fun {a b} => h.independent (a := a) (b := b) (by omega)
  have bound (ℓ : Fin 2) : deg (C.layerGraph ℓ) x ≤
      2 * (M.centers.filter ((C.layerGraph ℓ).Adj x)).card + C.fLayer ℓ x := by
    let A := (spokes C ℓ x).filter (C.IsWhollyOriginalDart ℓ)
    let P := fun d : (C.tri ℓ).graph.Dart => d.snd ∈ M.centers
    have h1 : (A.filter P).card ≤ (M.centers.filter ((C.layerGraph ℓ).Adj x)).card :=
      (card_le_card (filter_subset_filter P (filter_subset _ _))).trans_eq (spoke_image C ℓ x _)
    have h2 : (A.filter (fun d => ¬P d)).card ≤
        (M.centers.filter ((C.layerGraph ℓ).Adj x)).card := by
      rw [← spoke_image C ℓ x M.centers]
      apply card_le_card_of_injOn (C.tri ℓ).map.rot.symm _ (C.tri ℓ).map.rot.symm.injective.injOn
      intro d hd
      obtain ⟨hd,hn⟩ := mem_filter.mp hd
      obtain ⟨hd,ho⟩ := mem_filter.mp hd
      obtain ⟨he,ha⟩ := step C hd ho
      exact mem_filter.mpr ⟨he,(h.kind (C.layer_le ℓ ((spoke_mem C).mp he).2)).resolve_right
        (fun a => ind ((h.kind (C.layer_le ℓ ((spoke_mem C).mp hd).2)).resolve_left hn) a ha)⟩
    have h3 := card_filter_add_card_filter_not (s := A) P
    have hw : A.card = C.whollyOriginalFacesAt ℓ x := whole_count C ℓ x
    unfold TwoLayerCompletion.fLayer
    omega
  have := split_count C x M.centers
  have hd := split_count C x univ
  simp only [degAll] at hd
  have := h.three
  have := bound 0
  have := bound 1
  have ex := h.iso.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at ex
  unfold TwoLayerCompletion.f at hf
  have := h.le_three
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert} (C : TwoLayerCompletion M)

-- Each spoke to a double is either one or two rotation steps from a
-- center. Each of those two classes injects into the center spokes.
private lemma pack (h : Local M x) (ℓ : Fin 2) (hf : C.fLayer ℓ x = 0) :
    let n := (M.centers.filter ((C.layerGraph ℓ).Adj x)).card
    deg (C.layerGraph ℓ) x ≤ 3*n ∧
    (0 < n → 3*n = deg (C.layerGraph ℓ) x →
      ∃ z a b, z ∈ M.centers ∧ (C.layerGraph ℓ).Adj x z ∧ DoubleAt M x a ∧
        DoubleAt M x b ∧ M.Y.Adj a b ∧ M.Y.Adj z a) := by
  classical
  intro n
  let α := (C.tri ℓ).map.rot.symm
  let A := spokes C ℓ x
  let P := fun d : (C.tri ℓ).graph.Dart => d.snd ∈ M.centers
  have card : A.card = deg (C.layerGraph ℓ) x := spoke_card C ℓ x
  have all : A.filter (C.IsWhollyOriginalDart ℓ) = A := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [card,whole_count]
    unfold TwoLayerCompletion.fLayer at hf
    omega
  have shift (d) (hd : d ∈ A) : α d ∈ A ∧ M.Y.Adj d.snd (α d).snd :=
    step C hd ((filter_eq_self.mp all) d hd)
  have dbl (d) (hd : d ∈ A) (hp : ¬P d) := (h.kind
    (C.layer_le ℓ ((spoke_mem C).mp hd).2)).resolve_left hp
  let B := A.filter (fun d => ¬P d)
  let Q := fun d => P (α d)
  have pair (d) (hd : d ∈ B.filter (fun d => ¬Q d)) :
      α (α d) ∈ A.filter P ∧ DoubleAt M x (α d).snd ∧ DoubleAt M x d.snd := by
    obtain ⟨hB,nq⟩ := mem_filter.mp hd
    obtain ⟨ha,np⟩ := mem_filter.mp hB
    obtain ⟨he,de⟩ := shift d ha
    obtain ⟨hf,ef⟩ := shift _ he
    refine ⟨mem_filter.mpr ⟨hf,?_⟩,dbl _ he nq,dbl _ ha np⟩
    by_contra hp
    have e := h.matching (dbl _ he nq) (dbl _ hf hp) (dbl _ ha np) ef de.symm
    have eq : α (α d) = d := Dart.ext _ _ (Prod.ext
      (((spoke_mem C).mp hf).1.trans ((spoke_mem C).mp ha).1.symm) e)
    exact TwoLayerCompletion.no_swap (C.tri ℓ) d (α d)
      ((Equiv.symm_apply_eq _).mp eq).symm (Equiv.apply_symm_apply _ _)
  have cn : (A.filter P).card = n := spoke_image C ℓ x _
  have hq : (B.filter Q).card ≤ (A.filter P).card := by
    apply card_le_card_of_injOn α _ α.injective.injOn
    intro d hd
    obtain ⟨hb,q⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(shift d (mem_filter.mp hb).1).1,q⟩
  have hp : (B.filter (fun d => ¬Q d)).card ≤ (A.filter P).card := by
    apply card_le_card_of_injOn (α ∘ α) _ (α.injective.comp α.injective).injOn
    exact fun d hd => (pair _ hd).1
  have hb : (A.filter P).card + B.card = A.card := card_filter_add_card_filter_not P
  have := card_filter_add_card_filter_not (s := B) Q
  refine ⟨by omega,fun hn eq => ?_⟩
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (B.filter (fun d => ¬Q d)).card by omega)
  obtain ⟨hc,he,hb⟩ := pair _ hd
  obtain ⟨ha,de⟩ := shift d (mem_filter.mp (mem_filter.mp hd).1).1
  exact ⟨_,_,_,(mem_filter.mp hc).2,((spoke_mem C).mp (mem_filter.mp hc).1).2,
    he,hb,de.symm,(shift _ ha).2.symm⟩

private lemma Local.universal (h : Local M x) {z a b : M.Vert}
    (hz : z ∈ M.centers) (xz : M.Y.Adj x z) (ha : DoubleAt M x a)
    (hb : DoubleAt M x b) (ab : M.Y.Adj a b) (za : M.Y.Adj z a)
    (i : M.Vert) (xi : M.Y.Adj x i) (zn : z ≠ i) : M.Y.Adj z i := by
  have bz : b ≠ z := by
    have : M.demand b = 2 := hb.1
    have : 3 ≤ M.demand z := (mem_filter.mp hz).2
    grind
  have zb := common h.iso.1 h.high h.least ha.1 ha.2 xz hb.2 za.symm ab bz.symm
  by_contra no
  exact h.noPair xz xi zn no ha hb ab za.ne' (fun e => no (e ▸ za)) bz
    (fun e => no (e ▸ zb)) {x} (by simp) (by simp) (by simp [xz.symm,xi.symm]) (.inr za)

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x : M.Vert} (C : TwoLayerCompletion M)

-- If the load is two, all nine spokes must attain the packing bound.
-- The two layers then give distinct centers adjacent to every other
-- neighbor. Their common clique with x allows two extra suppressions.
private lemma closed (h : Local M x) (hf : C.f x = 0)
    (hs : ∀ ℓ : Fin 2, ∃ z ∈ M.centers, (C.layerGraph ℓ).Adj x z) : False := by
  classical
  have g := no_three C h (by omega)
  have hd := split_count C x univ
  simp only [degAll] at hd
  have eq := h.iso.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at eq
  have ct := (split_count C x M.centers).trans h.three
  have pos (ℓ : Fin 2) : 0 < (M.centers.filter ((C.layerGraph ℓ).Adj x)).card := by
    obtain ⟨z,hz,az⟩ := hs ℓ
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,az⟩⟩
  unfold TwoLayerCompletion.f at hf
  obtain ⟨h₀,k₀⟩ := pack C h 0 (by omega)
  obtain ⟨h₁,k₁⟩ := pack C h 1 (by omega)
  obtain ⟨z,a,b,hz,ez,ha,hb,ab,za⟩ := k₀ (pos _) (by omega)
  obtain ⟨t,c,d,ht,et,hc,hD,cd,tc⟩ := k₁ (pos _) (by omega)
  have zt : z ≠ t := fun e => SimpleGraph.disjoint_left.mp C.layers_disjoint x t (e ▸ ez) et
  have xz := C.layer_le 0 ez
  have xt := C.layer_le 1 et
  have az := h.universal hz xz ha hb ab za
  have at' := h.universal ht xt hc hD cd tc
  let W := univ.filter (DoubleAt M x)
  have hw : 2 < (W \ {a,b}).card := by
    have := le_card_sdiff ({a,b} : Finset M.Vert) W
    rw [card_pair ab.ne] at this
    have h1 := h.doubles
    unfold W at *
    omega
  obtain ⟨r,hr,s,hs',u,hu,rs,ru,su⟩ := two_lt_card.mp hw
  have mem (i) (hi : i ∈ W \ {a,b}) : DoubleAt M x i ∧ a ≠ i ∧ b ≠ i ∧
      M.Y.Adj i z ∧ M.Y.Adj i t := by
    obtain ⟨hi,n⟩ := mem_sdiff.mp hi
    have v := (mem_filter.mp hi).2
    have ne (w) (hw : w ∈ M.centers) : w ≠ i := by
      have : 3 ≤ M.demand w := (mem_filter.mp hw).2
      have : M.demand i = 2 := v.1
      grind
    exact ⟨v,fun e => n (by simp [e]),fun e => n (by simp [e]),
      (az _ v.2 (ne z hz)).symm,(at' _ v.2 (ne t ht)).symm⟩
  have adj (j) (hj : j ∈ W \ {a,b}) (ne : r ≠ j) : M.Y.Adj r j := by
    by_contra hn
    obtain ⟨dr,ar,br,rz,rt⟩ := mem _ hr
    obtain ⟨dj,aj,bj,jz,jt⟩ := mem _ hj
    exact h.noPair dr.2 dj.2 ne hn ha hb ab ar aj br bj {x,z,t} (by simp)
      (by simp [xz,xt,az t xt zt]) (by simp [dr.2.symm,dj.2.symm,rz,rt,jz,jt])
      (.inl (by
        rw [card_insert_of_notMem (by simp [xz.ne,xt.ne]),card_pair zt]
        have := h.least _ dr.2
        have := h.least _ dj.2
        omega))
  exact su (h.matching (mem _ hr).1 (mem _ hs').1 (mem _ hu).1 (adj s hs' rs) (adj u hu ru))

-- Raising a single owner's offer preserves the support and insertion accounts.
private lemma cover (S : AllocationSchedule C) (hx : M.IsUnitVert x)
    (ht : (M.centers.filter (M.Y.Adj x)).card = 3) :
    ∃ S' : AllocationSchedule C, S'.CoversUnit x := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (M.centers.filter (M.Y.Adj x)).card by omega)
  obtain ⟨hz,xz⟩ := mem_filter.mp hz
  have xu : x ∈ M.units := mem_filter.mpr ⟨mem_univ _,hx⟩
  let T : AllocationSchedule C := { S with
    directSpokePay := fun i u => if i = z ∧ u = x then 2 else S.directSpokePay i u
    nonneg_direct := by intros; split; norm_num; apply S.nonneg_direct
    support_centers := by
      intro i u hi
      split
      · grind
      exact S.support_centers i u hi
    direct_adj := by
      intro i u hi
      split
      · exact (hi (by obtain ⟨rfl,rfl⟩ := ‹i = z ∧ u = x›; exact xz.symm)).elim
      exact S.direct_adj i u hi }
  refine ⟨T,?_⟩
  unfold AllocationSchedule.CoversUnit AllocationSchedule.rawUnitOffer
  have le := single_le_sum (s := M.centers)
    (f := fun i => T.directSpokePay i x + T.deferredListPay i x)
    (fun i _ => add_nonneg (T.nonneg_direct i x) (T.nonneg_deferred i x)) hz
  have eq : T.directSpokePay z x = 2 := by simp [T]
  have hd : (C.deficit x : ℚ) ≤ 2 := by
    exact_mod_cast (show C.deficit x ≤ 2 by unfold TwoLayerCompletion.deficit; omega)
  linarith [T.nonneg_deferred z x,T.nonneg_insert x]
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  (C : TwoLayerCompletion M) (ℓ : Fin 2)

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
      rw [← degAll] at hn
      exact (card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,ha⟩⟩).ne' hn
    refine ⟨mem_filter.mpr ⟨mem_univ _,(f p).adj,nd⟩,?_⟩
    exact Sym2.mem_mk_left _ _

private noncomputable def leftOver : ℕ :=
  2 * C.sigmaLayer ℓ - (∑ x ∈ M.units, C.fLayer ℓ x) - (emptyReqs C ℓ).card

private lemma spend :
    leftOver C ℓ + (∑ x ∈ M.units, C.fLayer ℓ x) + (emptyReqs C ℓ).card =
      2 * (C.addedEdges ℓ).card := by
  have h := C.layer_bound ℓ
  rw [← sum_filter,sum_const,smul_eq_mul] at h
  unfold leftOver
  rw [count_empty]
  unfold TwoLayerCompletion.sigmaLayer at *
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  (C : TwoLayerCompletion M) (ℓ : Fin 2)

-- Reserve the two places of each empty order first. Remaining bookings use
-- distinct free darts, so every cut has enough places for its trapped requests.
private lemma bookings (H : Finset M.Vert) (hk : H.card ≤ leftOver C ℓ) :
    ∃ b : M.Vert → Sym2 M.Vert, (∀ x ∈ H, b x ∈ C.addedEdges ℓ) ∧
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
    have := spend C ℓ
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le le
  obtain ⟨defaultD⟩ : Nonempty (C.tri ℓ).graph.Dart := by
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < M.verts.card by have := (bounds M).1; omega)
    exact ⟨f (⟨x,by assumption⟩,true)⟩
  let g := fun x => if h : x ∈ H then (j ⟨x,h⟩).val else defaultD
  have hg (x) (hx : x ∈ H) : g x ∈ A ∧ g x ∉ E := by
    simp only [g,dite_eq_left hx]
    exact mem_sdiff.mp (j ⟨x,hx⟩).property
  have inj : Set.InjOn g (H : Set M.Vert) := by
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
    card_image_of_injOn (inj.mono (show (B : Set M.Vert) ⊆ H from fun _ h => (mem_filter.mp h).1))] at h
  exact h

private lemma requests (H : Finset M.Vert) (hs : H ⊆ C.setJ) (hk : H.card ≤ leftOver C ℓ) :
    ∃ R : LayerRequestSystem C ℓ, R.eReqs = emptyReqs C ℓ ∧ R.hUnits = H := by
  classical
  have h := spend C ℓ
  have le : (∑ x ∈ M.units, C.fLayer ℓ x) ≤ (places C ℓ (C.addedEdges ℓ)).card := by
    rw [count_places C ℓ (Subset.refl _)]
    omega
  obtain ⟨P,_,pc⟩ := le_card_iff_exists_subset_card.mp le
  obtain ⟨b,hb,bound⟩ := bookings C ℓ H hk
  refine ⟨{
    pReqs := P
    pList := fun _ => C.addedEdges ℓ
    pReqs_card := pc
    pList_sub := ?_
    eReqs := emptyReqs C ℓ
    eList := fun p => (C.addedEdges ℓ).filter (fun e => p.1 ∈ e)
    eReqs_eq := rfl
    eList_eq := by intros; rfl
    jUnits := ∅
    jList := fun _ => ∅
    jUnits_sub := empty_subset _
    jList_sub := by simp
    hUnits := H
    hEdge := b
    hEdge_mem := fun x hx => ⟨(mem_filter.mp (hs hx)).2.2.1,hb x hx⟩
    gReqs := ∅
    gEdge := Dart.edge
    gReqs_valid := by simp
    dDoubles := ∅
    dList := fun _ => ∅
    dDoubles_valid := by simp
    cSectors := ∅
    cList := fun _ => ∅
    cSectors_valid := by simp
    trapped_capacity_bound := ?_
  },rfl,rfl⟩
  · intro d hd
    have := card_pos.mpr (show P.Nonempty from ⟨d,hd⟩)
    exact ⟨card_pos.mp (by omega),Subset.refl _⟩
  · intro S sub
    simp only [filter_empty,card_empty,Nat.zero_add,Nat.add_zero,show (2:ℕ) / 3 = 0 by decide]
    by_cases e : C.addedEdges ℓ ⊆ S
    · have := card_le_card e
      exact le_trans (Nat.add_le_add (Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _))
        (card_filter_le _ _)) (by omega)
    · simpa [e] using bound S sub
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  (C : TwoLayerCompletion M)

private noncomputable def credit (i : M.Vert) : ℚ :=
  (if i ∈ C.setE0 then 2 else 0) + (if i ∈ C.setJ then 1 else 0)

private lemma accounts :
    ∃ R : ∀ ℓ, LayerRequestSystem C ℓ,
      (∑ i ∈ M.units, credit C i) ≤
        ∑ ℓ : Fin 2, ((((R ℓ).eReqs.card + (R ℓ).jUnits.card + (R ℓ).hUnits.card +
          (R ℓ).gReqs.card + (R ℓ).cSectors.card : ℕ) : ℚ) + ((R ℓ).dDoubles.card : ℚ) / 3) := by
  classical
  have he : 2*C.setE0.card ≤ (emptyReqs C 0).card + (emptyReqs C 1).card := by
    rw [count_empty,count_empty,← mul_add,TwoLayerCompletion.setE0,filter_or]
    exact Nat.mul_le_mul_left _ (card_union_le _ _)
  have eq := (preliminary_owner_assignments M C).1
  rw [TwoLayerCompletion.insertionBudget,TwoLayerCompletion.sigma,← Nat.cast_sum] at eq
  simp only [TwoLayerCompletion.f,sum_add_distrib,TwoLayerCompletion.sigmaLayer] at eq
  have h0 := spend C 0
  have h1 := spend C 1
  have need : 2*C.setE0.card + C.setJ.card ≤
      (emptyReqs C 0).card + (emptyReqs C 1).card + leftOver C 0 + leftOver C 1 := by omega
  obtain ⟨H,sub,ch⟩ := le_card_iff_exists_subset_card.mp (min_le_left C.setJ.card (leftOver C 0))
  obtain ⟨K,sub',ck⟩ := le_card_iff_exists_subset_card.mp (min_le_left (C.setJ \ H).card (leftOver C 1))
  rw [card_sdiff_of_subset sub] at ck
  obtain ⟨A,ea,ha⟩ := requests C 0 H sub (by omega)
  obtain ⟨B,eb,hb⟩ := requests C 1 K (sub'.trans sdiff_subset) (by omega)
  let R : ∀ ℓ, LayerRequestSystem C ℓ := fun ℓ => match ℓ with
    | 0 => A
    | 1 => B
  refine ⟨R,?_⟩
  have s : (∑ i ∈ M.units, credit C i) = 2*(C.setE0.card : ℚ) + C.setJ.card := by
    unfold credit
    rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr (show C.setE0 ⊆ M.units from filter_subset _ _),
      inter_eq_right.mpr (show C.setJ ⊆ M.units from filter_subset _ _)]
    simp [mul_comm]
  rw [s,Fin.sum_univ_two]
  have bound : 2*C.setE0.card + C.setJ.card ≤
      (A.eReqs.card + A.jUnits.card + A.hUnits.card + A.gReqs.card + A.cSectors.card) +
      (B.eReqs.card + B.jUnits.card + B.hUnits.card + B.gReqs.card + B.cSectors.card) := by
    rw [ea,ha,eb,hb]
    omega
  apply le_trans (b := (((A.eReqs.card + A.jUnits.card + A.hUnits.card + A.gReqs.card +
    A.cSectors.card) + (B.eReqs.card + B.jUnits.card + B.hUnits.card + B.gReqs.card +
    B.cSectors.card) : ℕ) : ℚ))
  · exact_mod_cast bound
  · rw [Nat.cast_add]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  (C : TwoLayerCompletion M)

private noncomputable def primary :=
  M.units.filter fun x => x ∉ C.setE0 ∧ x ∉ C.setJ ∧ 0 < C.deficit x ∧
    (M.centers.filter (M.Y.Adj x)).card ≤ 2

private noncomputable def preliminary : PreliminaryClassification C where
  fourPathOwners := primary C
  identTriOwners := ∅
  prelimReservations := ∅
  sixContactGroups := ∅
  exhausts_le_two_centers := fun _ hx he hj hd hn =>
    .inl (mem_filter.mpr ⟨hx,he,hj,hd,hn⟩)
  sixContact_has_triangle := by simp
  center_prelim_bound := by
    intro z hz
    have : 3 ≤ M.demand z := (mem_filter.mp hz).2
    simp
    omega

private lemma schedule (x : M.Vert) (hx : C.IsOpenUnit x) (hj : x ∉ C.setJ)
    (ht : (M.centers.filter (M.Y.Adj x)).card = 3) :
    ∃ S : AllocationSchedule C, S.IsMasterTableSchedule ∧ S.CoversUnit x := by
  classical
  obtain ⟨R,hr⟩ := accounts C
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (M.centers.filter (M.Y.Adj x)).card by omega)
  have cz := (mem_filter.mp hz).1
  have xu : x ∈ M.units := mem_filter.mpr ⟨mem_univ _,hx.1⟩
  let direct := fun i u => if i ∈ M.centers ∧ u ∈ M.units ∧ M.Y.Adj u i then
      max ((C.spokeOrigFaces u i : ℚ)/6) (if u = x then 1/3 else 0) else 0
  let deferred := fun i u => if i = z ∧ u ∈ primary C then (2 : ℚ) else 0
  let S : AllocationSchedule C := {
    reqSys := R
    prelim := preliminary C
    unitReservations := ∅
    prelim_res_sub := Subset.refl _
    directSpokePay := direct
    deferredListPay := deferred
    insertUnitPay := credit C
    lowSectorRelief := fun _ => 0
    nonneg_direct := by
      intro i u
      unfold direct
      split
      · exact le_max_of_le_left (by positivity)
      · exact le_rfl
    nonneg_deferred := by intros; unfold deferred; split <;> norm_num
    nonneg_insert := by intro u; unfold credit; split_ifs <;> norm_num
    nonneg_relief := by simp
    support_centers := by
      intro i u h
      have m : u ∈ primary C → u ∈ M.units := fun hu => (mem_filter.mp hu).1
      unfold direct deferred
      split_ifs <;> grind
    direct_adj := by intro i u hn; simp [direct,mt Adj.symm hn]
    support_insert := by
      intro i hi
      simp [credit,TwoLayerCompletion.setE0,TwoLayerCompletion.setJ,hi]
    relief_low_only := by simp
    relief_bound := by intros; norm_num
    insert_budget_accounting := by simpa using hr
  }
  refine ⟨S,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro u he
    change 2 ≤ credit C u
    unfold credit
    split_ifs <;> norm_num
  · intro u hj he
    change 1 ≤ credit C u
    simp [credit,hj,he]
  · intro u hu i hi a _ _ _
    change _ ≤ direct i u
    rw [show direct i u = _ from ite_eq_left (show i ∈ M.centers ∧ u ∈ M.units ∧ M.Y.Adj u i
      from ⟨hi,hu,a⟩)]
    exact le_max_left _ _
  · simp [S]
  · simp [S,preliminary]
  · intro u hu
    have e : S.deferredListPay z u = 2 := by simp [S,deferred,show u ∈ primary C from hu]
    exact e.ge.trans (single_le_sum (f := fun i => S.deferredListPay i u)
      (fun i _ => S.nonneg_deferred i u) cz)
  · simp [S,preliminary]
  · unfold AllocationSchedule.CoversUnit AllocationSchedule.rawUnitOffer
    have le : (∑ _i ∈ M.centers.filter (M.Y.Adj x), (1:ℚ)/3) ≤
        ∑ i ∈ M.centers, (S.directSpokePay i x + S.deferredListPay i x) := by
      rw [sum_filter]
      apply sum_le_sum
      intro i hi
      split
      · next a =>
        apply le_add_of_le_of_nonneg _ (S.nonneg_deferred i x)
        change _ ≤ direct i x
        simp [direct,hi,xu,a]
      exact add_nonneg (S.nonneg_direct i x) (S.nonneg_deferred i x)
    have he : x ∉ C.setE0 := by
      intro h
      rcases (mem_filter.mp h).2 with e|e
      · exact hx.2.2.1.ne' e
      · exact hx.2.2.2.ne' e
    rw [show S.insertUnitPay x = 0 by simp [S,credit,he,hj],add_zero]
    refine le_trans ?_ le
    rw [sum_const,ht,TwoLayerCompletion.deficit,hx.2.1]
    norm_num

end

namespace Floor
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  (R : ProperChargedRestriction M)
private theorem gap {u : R.FVert} {K : Finset R.FVert} (hk : 8 ≤ K.card)
    (ha : ∀ i ∈ K, R.F.Adj u i) : ∃ r ∈ K, ∃ s ∈ K, r ≠ s ∧ ¬ R.F.Adj r s := by
  by_contra! h
  have hn : u ∉ K := fun hu => (ha _ hu).ne rfl
  have hb := cliqueBound R (insert u K) (by
    intro i hi j hj ne
    rcases mem_insert.mp hi with hi₁|hi₁ <;> rcases mem_insert.mp hj with hj₁|hj₁
    · exact (ne (hi₁.trans hj₁.symm)).elim
    · subst i; exact ha _ hj₁
    · subst j; exact (ha _ hi₁).symm
    · exact h _ hi₁ _ hj₁ ne)
  rw [card_insert_of_notMem hn] at hb
  omega

-- Choose a smallest superset of U of order at least five below the potential ceiling.
private structure Tight (U S : Finset R.FVert) (n : ℤ) : Prop where
  sub : U ⊆ S
  large : 5 ≤ S.card
  top : R.piPot S ≤ n
  strict : ∀ A : Finset R.FVert, U ⊆ A → 5 ≤ A.card → A.card < S.card → n < R.piPot A

private theorem minimal {U : Finset R.FVert} {n : ℤ}
    (h : 5 ≤ R.fVerts.card) (hh : R.H ≤ n) : ∃ S, Tight R U S n := by
  let P (A : Finset R.FVert) := U ⊆ A ∧ 5 ≤ A.card ∧ R.piPot A ≤ n
  have hp : P univ := ⟨subset_univ _,by rwa [size],by rwa [total]⟩
  obtain ⟨S,hs,hm⟩ := (univ.filter P).exists_min_image Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  obtain ⟨a,b,c⟩ := (mem_filter.mp hs).2
  exact ⟨S,a,b,c,fun A ha hk hl => lt_of_not_ge fun hn =>
    hl.not_ge (hm A (mem_filter.mpr ⟨mem_univ _,ha,hk,hn⟩))⟩

private theorem off {U S : Finset R.FVert} {n : ℤ} (h : Tight R U S n) (hs : 8 ≤ S.card)
    {i : R.FVert} (hi : i ∈ S) (hx : i ∉ U) : q R S i ≤ 5 := by
  have hh := h.strict (S.erase i) (by
    intro j hj
    exact mem_erase.mpr ⟨fun e => hx (e ▸ hj), h.sub hj⟩)
    (by rw [card_erase_of_mem hi]; omega) (card_erase_lt_of_mem hi)
  rw [erase R S i hi] at hh
  have := h.top
  omega

private theorem inClique {K : Finset R.FVert} (h : R.F.IsClique (K : Set R.FVert))
    {u : R.FVert} (hu : u ∈ K) : degIn R.F K u = K.card - 1 := by
  have he : K.filter (R.F.Adj u) = K.erase u := by
    ext i
    rw [mem_filter,mem_erase]
    exact ⟨fun hh => ⟨hh.2.ne.symm,hh.1⟩,fun hh => ⟨hh.2,h hu hh.2 hh.1.symm⟩⟩
  rw [degIn_card,he,card_erase_of_mem hu]

private structure Triangle (U S : Finset R.FVert) : Prop where
  tight : Tight R U S 14
  card : U.card = 3
  units : ∀ i ∈ U, R.IsCUnit i ∧ 1 ≤ R.charge i
  clique : R.F.IsClique (U : Set R.FVert)
  few : Nat.card {v : R.FVert // v ∉ U ∧ R.IsCUnit v ∧ ∀ i ∈ U, R.F.Adj v i} ≤ 2

variable {R} {U S : Finset R.FVert}
namespace Triangle

-- For a vertex outside the triangle, c - d_U is at least -1 unless
-- it is a common residual unit. At most two such units can cost -2.
private lemma large (h : Triangle R U S) : 9 ≤ S.card := by
  classical
  let W := S \ U
  let P := fun v => v ∉ U ∧ R.IsCUnit v ∧ ∀ i ∈ U, R.F.Adj v i
  have few : (W.filter (fun x => P x)).card ≤ 2 := by
    have hf : Nat.card {v // P v} ≤ 2 := h.few
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hf
    exact (card_le_card (filter_subset_filter (fun x => P x) (subset_univ W))).trans hf
  have cost (i) (hi : i ∈ W) :
      (9 : ℤ) - (if P i then 1 else 0) ≤ q R S i + (degIn R.F W i : ℤ) := by
    have eq := qeq R S i
    have hd : degIn R.F W i + degIn R.F U i = degIn R.F S i := degIn_sdiff R.F h.tight.sub i
    have le : degIn R.F U i ≤ 3 := by rw [degIn_card,← h.card]; apply card_filter_le
    have pos : 1 ≤ R.cDemand i := R.pos_demands i
    split
    · omega
    · next hn =>
      by_contra! bad
      apply hn
      refine ⟨(mem_sdiff.mp hi).2,show R.cDemand i = 1 by omega,?_⟩
      have he : U.filter (R.F.Adj i) = U := by
        rw [degIn_card R.F U] at le hd
        apply eq_of_subset_of_card_le (filter_subset _ _)
        rw [h.card]
        omega
      exact filter_eq_self.mp he
  have sum := sum_le_sum cost
  rw [sum_sub_distrib,sum_boole P,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← Nat.cast_sum (s := W) (f := degIn R.F W),sum_degIn] at sum
  have eq := delta R (show W ⊆ S from sdiff_subset)
  rw [show S \ W = U from Finset.sdiff_sdiff_eq_self h.tight.sub] at eq
  have hc : W.card + 3 = S.card := by rw [← h.card]; exact card_sdiff_add_card_eq_card h.tight.sub
  have := floor12 R (show 3 ≤ U.card from h.card.ge)
  have := h.tight.top
  have := h.tight.large
  have hb := twice_edges_le R.F W
  have hp := parabola R S
  by_contra! lt
  have hw : W.card ≤ 5 := by omega
  interval_cases S.card <;> norm_num at hp <;>
    first | omega | (interval_cases W.card <;> norm_num at hb <;> omega)

private lemma count (h : Triangle R U S) {i} (hi : i ∈ U) :
    (side R S U i).card + q R S i = 9 := by
  have he := sideSize R h.tight.sub (h.units i hi).1
  rw [inClique R h.clique hi,h.card] at he
  omega

private lemma compare (h : Triangle R U S) {i r} (hi : i ∈ U) (hr : r ∈ S)
    (ir : R.F.Adj i r) : q R S i ≤ q R S r := by
  have n := h.large
  have hc := h.card
  have hp := h.tight.top
  have sub : ¬U ⊆ ({i,r} : Finset R.FVert) := by
    intro sub
    have := card_le_card sub
    rw [card_pair ir.ne] at this
    omega
  obtain ⟨v,hv,ne⟩ := not_subset.mp sub
  simp only [mem_insert,mem_singleton,not_or] at ne
  apply compareQ R (by omega) hp _ (h.tight.sub hi) (h.tight.sub hv) hr
    (h.units _ hi).1 (h.units _ hv).1 (h.clique hi hv (Ne.symm ne.1)) ir ne.2
  intro a ha
  have le := floor12 R (show 3 ≤ (S.erase a).card by rw [card_erase_of_mem ha]; omega)
  rw [erase R _ _ ha] at le
  omega

private lemma q5 (h : Triangle R U S) : ∀ i ∈ S, q R S i ≤ 5 := by
  intro i hi
  have n := h.large
  by_cases e : i ∈ U
  · have le := floor12 R (show 3 ≤ (S.erase i).card by rw [card_erase_of_mem hi]; omega)
    rw [erase R _ _ hi] at le
    have := h.tight.top
    have := h.count e
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (side R S U i).card by omega)
    obtain ⟨hr,ir⟩ := mem_filter.mp hr
    obtain ⟨hr,nr⟩ := mem_sdiff.mp hr
    exact (h.compare e hr ir).trans (off R h.tight (by omega) hr nr)
  exact off R h.tight (by omega) hi e

private lemma equal (h : Triangle R U S) {i j} (hi : i ∈ U) (hj : j ∈ U) :
    q R S i = q R S j := by
  by_cases ne : i = j
  · rw [ne]
  have e := h.clique hi hj ne
  exact le_antisymm (h.compare hi (h.tight.sub hj) e) (h.compare hj (h.tight.sub hi) e.symm)

private lemma lowerQ (h : Triangle R U S) {i} (hi : i ∈ U) :
    1 ≤ R.charge i ∧ R.charge i ≤ q R S i := by
  have le := mono R (subset_univ S) i
  rw [degIn_univ] at le
  exact ⟨(h.units i hi).2,by unfold q; omega⟩

private lemma inside (h : Triangle R U S) {i r} (hi : i ∈ U) (hr : r ∈ side R S U i) :
    r ∈ S ∧ r ∉ U ∧ R.F.Adj i r ∧ q R S i ≤ q R S r := by
  obtain ⟨hr,a⟩ := mem_filter.mp hr
  obtain ⟨hr,n⟩ := mem_sdiff.mp hr
  exact ⟨hr,n,a,h.compare hi hr a⟩

-- A missing edge between two exterior neighbors forces the triangle to be
-- exactly the released set, and both marks to have charge one.
private lemma nonedge (h : Triangle R U S) {i r s} (hi : i ∈ U)
    (hr : r ∈ side R S U i) (hs : s ∈ side R S U i) (ne : r ≠ s) (no : ¬R.F.Adj r s) :
    q R S i = 1 ∧ Closed R (S \ {r,s}) U := by
  obtain ⟨rm,rn,ir,qr⟩ := h.inside hi hr
  obtain ⟨sm,sn,is',qs⟩ := h.inside hi hs
  obtain ⟨lo,hi'⟩ := h.lowerQ hi
  have hp := h.tight.top
  have n := h.large
  obtain ⟨A,ha,B,hb,ib,hc,le⟩ := pairBound R (by omega) hp
    (fun j hj => (h.q5 _ hj).trans (by decide)) (h.tight.sub hi) rm sm (h.units _ hi).1
    ir is' ne no (by have := h.q5 r rm; have := h.q5 s sm; omega)
  have sub : U ⊆ B := by
    intro j hj
    by_cases e : i = j
    · rwa [← e]
    have jr : j ≠ r := fun he => rn (he ▸ hj)
    have js : j ≠ s := fun he => sn (he ▸ hj)
    exact spread R hc ib (by simp [h.tight.sub hj,jr,js]) (h.units _ hj).1 (h.clique hi hj e)
  have lt : A.card < S.card := card_lt_card ⟨ha.trans sdiff_subset,
    fun e => (mem_sdiff.mp (ha (e rm))).2 (mem_insert_self ..)⟩
  have ca := card_le_card (sub.trans hb)
  have hu := h.card
  have ha12 := floor12 R (show 3 ≤ A.card by omega)
  have e : A.card ≤ 3 := by
    have := h.tight.strict A (sub.trans hb)
    have := (lower R A).2.2.2
    omega
  rw [eq_of_subset_of_card_le sub (by have := card_le_card hb; omega)]
  exact ⟨by omega,hc⟩

private lemma highClique (h : Triangle R U S) {i} (hi : i ∈ U) (hh : 2 ≤ q R S i) :
    R.F.IsClique (side R S U i : Set R.FVert) := by
  intro r hr s hs ne
  by_contra no
  have := (h.nonedge hi hr hs ne no).1
  omega

private lemma q2 (h : Triangle R U S) {i} (hi : i ∈ U) : q R S i ≤ 2 := by
  by_contra! bad
  have n := h.large
  have hp := h.tight.top
  have hu := h.card
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (U.erase i).card by
    rw [card_erase_of_mem hi]; omega)
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  have ij := h.clique hi hj ji.symm
  have bound (j) (hj : j ∈ U) (ne : i ≠ j) :=
    edgeBound R (by omega) hp (fun u ma => (h.q5 u ma).trans (by decide))
      (h.tight.sub hi) (h.tight.sub hj) (h.units _ hi).1 (h.units _ hj).1
      (h.clique hi hj ne) bad (fun a ha b hb _ _ _ _ _ => by
        have := h.q5 _ ha; have := h.q5 _ hb; omega)
  obtain ⟨K,subK,ck,ik,sz,_,qi,jn⟩ := bound j hj ji.symm
  -- A partial contact with j would leave two released units and excess below twelve.
  have all (r) (hr : r ∈ K) : R.F.Adj j r := by
    by_cases e : r = i
    · rw [e]; exact ij.symm
    have jr : j ≠ r := fun e => jn (e.symm ▸ hr)
    by_cases ur : r ∈ U
    · exact h.clique hj ur jr
    have ir := ck ik hr (Ne.symm e)
    have rm : r ∈ S := subK hr
    by_contra no
    obtain ⟨A,ha,B,hb,ib,hc,le⟩ := pairBound R (by omega) hp
      (fun u ma => (h.q5 u ma).trans (by decide)) (h.tight.sub hi) (h.tight.sub hj) rm
      (h.units _ hi).1 ij ir jr no (by have := h.q5 _ rm; have := h.q5 _ (h.tight.sub hj); omega)
    have sub : U.erase j ⊆ B := by
      intro k hk
      obtain ⟨kj,hk⟩ := mem_erase.mp hk
      by_cases eq : i = k
      · rwa [← eq]
      have kr : k ≠ r := fun e => ur (e ▸ hk)
      exact spread R hc ib (by simp [h.tight.sub hk,kj,kr]) (h.units _ hk).1 (h.clique hi hk eq)
    have := card_le_card (sub.trans hb)
    rw [card_erase_of_mem hj] at this
    have := (lower R A).2.1 (by omega)
    have := h.equal hi hj
    have := h.compare hi rm ir
    omega
  obtain ⟨r,hr,s,hs,ne,no⟩ := gap R sz.ge all
  exact no (ck hr hs ne)

private lemma partialContact (h : Triangle R U S) {i j} (hi : i ∈ U) (hj : j ∈ U)
    (ne : i ≠ j) (qi : q R S i = 2) :
    ∃ r ∈ side R S U i, ¬R.F.Adj j r := by
  by_contra! ha
  have cl := h.highClique hi qi.ge
  let K := insert i (side R S U i)
  have kc : R.F.IsClique (K : Set R.FVert) := by
    rw [show (K : Set R.FVert) = insert i (side R S U i : Set R.FVert) from coe_insert ..]
    exact cl.insert fun _ hy _ => (mem_filter.mp hy).2
  have sz : 8 ≤ K.card := by
    have := h.count hi
    unfold K
    rw [card_insert_of_notMem (fun e => (mem_filter.mp e).2.ne rfl)]
    omega
  obtain ⟨r,hr,s,hs,rs,no⟩ := gap R (u := j) sz (by
    intro r hr
    rcases mem_insert.mp hr with e|e
    · rw [e]; exact (h.clique hi hj ne).symm
    exact ha r e)
  exact no (kc hr hs rs)

private lemma completeDemand (h : Triangle R U S) {i} (hi : i ∈ U) (qi : q R S i = 2)
    {v} (hv : v ∈ S) (vn : v ∉ U) (all : ∀ u ∈ U, R.F.Adj v u) : 3 ≤ R.cDemand v := by
  have n := h.large
  have hp := h.tight.top
  have hu := h.card
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (U.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨r,hr,no⟩ := h.partialContact hi hj ji.symm qi
  obtain ⟨rm,rn,ir,le⟩ := h.inside hi hr
  have jr : j ≠ r := fun e => rn (e ▸ hj)
  have ij := h.clique hi hj ji.symm
  obtain ⟨A,ha,B,hb,ib,hc,cost⟩ := pairBound R (by omega) hp
    (fun u ma => (h.q5 u ma).trans (by decide)) (h.tight.sub hi) (h.tight.sub hj) rm
    (h.units _ hi).1 ij ir jr no (by have := h.q5 _ rm; have := h.q5 _ (h.tight.sub hj); omega)
  have sub : U.erase j ⊆ B := by
    intro k hk
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    by_cases eq : i = k
    · rwa [← eq]
    have kr : k ≠ r := fun e => rn (e ▸ hk)
    exact spread R hc ib (by simp [h.tight.sub hk,kj,kr]) (h.units _ hk).1 (h.clique hi hk eq)
  have vb : v ∉ B := by
    intro vb
    have sz := card_le_card ((insert_subset vb sub).trans hb)
    rw [card_insert_of_notMem (by simp [vn]),card_erase_of_mem hj] at sz
    have := floor12 R (show 3 ≤ A.card by omega)
    have := h.equal hi hj
    omega
  have vr : v ≠ r := fun e => no (e ▸ (all j hj).symm)
  have hh := hc v (by simp [hv,(all j hj).ne,vr]) vb
  have d := mono R sub v
  rw [degIn_card R.F (U.erase j),filter_eq_self.mpr (fun x hx => all _ (mem_erase.mp hx).2),
    card_erase_of_mem hj] at d
  omega

private lemma lowSides (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v) :
    ∀ i ∈ U, ((side R S U i).erase v).card = 7 ∧
      R.F.IsClique (((side R S U i).erase v) : Set R.FVert) := by
  have pos : 1 ≤ R.cDemand v := R.pos_demands v
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (U.filter (R.F.Adj v)).card by omega)
  obtain ⟨hu,vu⟩ := mem_filter.mp hu
  have vs : v ∈ S := by
    have eq := lo u hu
    have := h.lowerQ hu
    unfold q at eq
    have sub : S.filter (R.F.Adj u) ⊆ univ.filter (R.F.Adj u) :=
      filter_subset_filter _ (subset_univ S)
    have he : S.filter (R.F.Adj u) = univ.filter (R.F.Adj u) := by
      apply eq_of_subset_of_card_le sub
      rw [← degIn_card R.F S,← deg_card]
      omega
    exact (mem_filter.mp (he.symm ▸ (mem_filter.mpr ⟨mem_univ _,vu.symm⟩ :
      v ∈ univ.filter (R.F.Adj u)) : v ∈ S.filter (R.F.Adj u))).1
  intro i hi
  let K := (side R S U i).erase v
  have cl : R.F.IsClique (K : Set R.FVert) := by
    intro r hr s hs ne
    obtain ⟨rv,hr⟩ := mem_erase.mp hr
    obtain ⟨sv,hs⟩ := mem_erase.mp hs
    by_contra no
    have hb := (h.nonedge hi hr hs ne no).2 v (by simp [vs,Ne.symm rv,Ne.symm sv]) vn
    rw [degIn_card] at hb
    omega
  refine ⟨?_,cl⟩
  have h8 : (side R S U i).card = 8 := by have := lo i hi; have := h.count hi; omega
  by_cases he : v ∈ side R S U i
  · rw [card_erase_of_mem he,h8]
  unfold K at cl
  rw [Finset.erase_eq_of_notMem he] at cl
  obtain ⟨r,hr,s,hs,rs,no⟩ := gap R h8.ge (fun j hj => (mem_filter.mp hj).2)
  exact (no (cl hr hs rs)).elim

-- Transport a minimal set back to a restriction on vertices of Y.
private lemma restrictTo (h : Triangle R U S) :
    ∃ T : ProperChargedRestriction M, ∃ e : T.F ↪g R.F,
      T.fVerts.card = S.card ∧ T.H = R.piPot S ∧
      (∀ i, e i ∈ S ∧ (e i).val = i.val ∧ T.charge i = q R S (e i) ∧
        T.cDemand i = R.cDemand (e i)) ∧ ∀ i ∈ S, ∃ j, e j = i := by
  classical
  let f : R.F ↪g M.Y := Embedding.induce _
  let A := S.map f.toEmbedding
  let G := M.Y.induce (A : Set M.Vert)
  let iso : R.F.induce (S : Set R.FVert) ≃g G := mapIso f S
  let e : G ↪g R.F := iso.symm.toEmbedding.trans (Embedding.induce _)
  have mem (i : A) : e i ∈ S := (iso.symm i).property
  have val (i : A) : (e i).val = i.val := congrArg Subtype.val (iso.apply_symm_apply i)
  have onto (i) (hi : i ∈ S) : ∃ j, e j = i := by
    refine ⟨iso ⟨i,hi⟩,?_⟩
    exact congrArg Subtype.val (iso.symm_apply_apply ⟨i,hi⟩)
  have rng : univ.map e.toEmbedding = S := by
    ext i
    exact ⟨fun h => by obtain ⟨j,_,rfl⟩ := mem_map.mp h; exact mem j,
      fun h => by obtain ⟨j,eq⟩ := onto i h; exact mem_map.mpr ⟨j,mem_univ _,eq⟩⟩
  let p := fun i : A => q R S (e i)
  have de (i : A) : deg G i = degIn R.F S (e i) := by
    rw [degIn_card,← rng,deg_card]
    apply card_bij (fun j _ => e j)
    · intro j hj
      exact mem_filter.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,e.map_rel_iff.mpr (mem_filter.mp hj).2⟩
    · exact fun _ _ _ _ he => e.injective he
    · intro j hj
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      obtain ⟨w,_,rfl⟩ := mem_map.mp hj
      exact ⟨w,mem_filter.mpr ⟨mem_univ _,e.map_rel_iff.mp hij⟩,rfl⟩
  have dem (i : A) : (deg G i : ℤ) + p i - 10 = R.cDemand (e i) := by
    rw [de,show p i = q R S (e i) from rfl,qeq]
    omega
  let T : ProperChargedRestriction M := {
    fVerts := A
    charge := p
    proper := by
      rw [show A.card = S.card from card_map _]
      exact (card_le_univ S).trans_lt ((Fintype.card_coe _).trans_lt R.proper)
    charge_le_ten := fun i => (h.q5 _ (mem i)).trans (by decide)
    charge_le_deg_loss := by
      intro i
      have d := dem i
      have b : R.charge (e i) + deg R.F (e i) ≤ deg D (e i).val.val := R.charge_le_deg_loss (e i)
      rw [val] at b
      unfold ProperChargedRestriction.cDemand at d
      change p i + deg G i ≤ _
      omega
    pos_demands := fun i => (dem i).symm ▸ R.pos_demands (e i)
    nonpaying := by
      intro X hx
      apply R.nonpaying (X.map e.toEmbedding)
      apply map_pay e
      exact (congrArg (PaysDemands G X) (funext dem)).mp hx
  }
  refine ⟨T,e,card_map _,?_,fun i => ⟨mem i,val i,rfl,dem i⟩,onto⟩
  rw [← total,← rng,ProperChargedRestriction.piPot,ProperChargedRestriction.piPot,
    card_map,sum_map,map_edges]
  have he : T.cDemand = fun i => R.cDemand (e i) := funext dem
  rw [he]
  rfl

-- Move a charge-two triangle from the minimal set to an actual
-- restriction. The exterior-unit bound is preserved by the embedding.
private lemma highRestriction (h : Triangle R U S) (hi : ∀ i ∈ U, q R S i = 2) :
    ∃ T : ProperChargedRestriction M, ∃ W X : Finset T.FVert, ∃ e : T.F ↪g R.F,
      T.fVerts.card = S.card ∧ T.H ≤ 14 ∧ Triangle T W X ∧
      (∀ j ∈ W, T.charge j = 2) ∧
      (∀ j, e j ∈ S ∧ (e j).val = j.val ∧ (j ∈ W ↔ e j ∈ U)) ∧
      ∀ i ∈ U, ∃ j ∈ W, e j = i := by
  classical
  obtain ⟨T,e,ct,ht,prop,onto⟩ := h.restrictTo
  let W := univ.filter (fun j => e j ∈ U)
  have mem (j) : j ∈ W ↔ e j ∈ U := by simp [W]
  have cover (i) (a : i ∈ U) : ∃ j ∈ W, e j = i := by
    obtain ⟨j,rfl⟩ := onto i (h.tight.sub a)
    exact ⟨j,(mem _).mpr a,rfl⟩
  have size : W.card = 3 := by
    rw [← h.card]
    exact card_bij (fun j _ => e j) (fun j hj => (mem _).mp hj)
      (fun _ _ _ _ eq => e.injective eq) (by
        intro i a; obtain ⟨j,hj,eq⟩ := cover _ a; exact ⟨j,hj,eq⟩)
  have units (j) (hj : j ∈ W) : T.IsCUnit j := by
    rw [ProperChargedRestriction.IsCUnit,(prop j).2.2.2]
    exact (h.units _ ((mem _).mp hj)).1
  have cl : T.F.IsClique (W : Set T.FVert) := by
    intro i a j b ne
    exact e.map_rel_iff.mp (h.clique ((mem _).mp a) ((mem _).mp b) (fun eq => ne (e.injective eq)))
  have high (j) (hj : j ∈ W) : T.charge j = 2 := by
    rw [(prop j).2.2.1,hi _ ((mem _).mp hj)]
  have few : Nat.card {v : T.FVert // v ∉ W ∧ T.IsCUnit v ∧ ∀ i ∈ W, T.F.Adj v i} ≤ 2 := by
    refine le_trans ?_ h.few
    let f : {v : T.FVert // v ∉ W ∧ T.IsCUnit v ∧ ∀ i ∈ W, T.F.Adj v i} →
        {v : R.FVert // v ∉ U ∧ R.IsCUnit v ∧ ∀ i ∈ U, R.F.Adj v i} := by
      intro v
      refine ⟨e v.val,fun eq => v.property.1 ((mem _).mpr eq),?_,?_⟩
      · rw [ProperChargedRestriction.IsCUnit,← (prop _).2.2.2]
        exact v.property.2.1
      · intro i a
        obtain ⟨j,hj,rfl⟩ := cover i a
        exact e.map_rel_iff.mpr (v.property.2.2 _ hj)
    exact Nat.card_le_card_of_injective f fun a b eq =>
      Subtype.ext (e.injective (congrArg Subtype.val eq))
  have hh : T.H ≤ 14 := ht.trans_le h.tight.top
  have big := h.large
  obtain ⟨X,xx⟩ := minimal T (U := W) (by omega) hh
  refine ⟨T,W,X,e,ct,hh,⟨xx,size,?_,cl,few⟩,high,fun j =>
    ⟨(prop j).1,(prop j).2.1,mem j⟩,cover⟩
  exact fun j hj => ⟨units _ hj,by rw [high j hj]; decide⟩

-- A mark deletion may leave a failure on a smaller set. Re-index the
-- minimal failed restriction and account for the full complement.
private lemma core {A : Finset R.FVert} {u} (_hu : u ∈ A)
    (hf : Failed R (A.erase u) (q R A)) (hq : ∀ i ∈ A, q R A i ≤ 7) :
    ∃ T : ProperChargedRestriction M, ∃ e : T.F ↪g R.F,
      let W := univ.map e.toEmbedding
      W ⊆ A.erase u ∧ 12 ≤ T.H ∧ T.H + R.piPot (A \ W) = R.piPot A ∧
      (∀ i, T.charge i = q R A (e i) ∧
        T.cDemand i = R.cDemand (e i) - degIn R.F (A \ W) (e i)) := by
  classical
  let f : R.F ↪g M.Y := Embedding.induce _
  let B := (A.erase u).map f.toEmbedding
  let p := fun v : M.Vert => if hv : v ∈ R.fVerts then min 7 (q R A ⟨v,hv⟩) else 0
  have mem (v : R.FVert) : v.val ∈ B ↔ v ∈ A.erase u := by
    change f.toEmbedding v ∈ _ ↔ _
    constructor
    · intro h
      obtain ⟨w,hw,e⟩ := mem_map.mp h
      exact (f.injective e) ▸ hw
    exact fun h => mem_map.mpr ⟨v,h,rfl⟩
  have pe (v : R.FVert) (hv : v ∈ A) : p v.val = q R A v := by
    simp [p,v.property,min_eq_right (hq v hv)]
  have fail : failed M B p := by
    apply failIso (mapIso f (A.erase u)).symm hf
    intro i
    obtain ⟨j,rfl⟩ := (mapIso f (A.erase u)).surjective i
    rw [(mapIso f (A.erase u)).symm_apply_apply]
    exact congrArg (fun z => 10-z) (pe j.val (mem_erase.mp j.property).2)
  have bd (v) (hv : v ∈ B) : p v + (B.filter (M.Y.Adj v)).card ≤ deg D v.val := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    change p i.val + (B.filter (M.Y.Adj i.val)).card ≤ deg D i.val.val
    rw [pe _ (mem_erase.mp hi).2]
    have le : (B.filter (M.Y.Adj i.val)).card ≤ degIn R.F A i := by
      rw [degIn_card]
      have sub : B.filter (M.Y.Adj i.val) ⊆ (A.filter (R.F.Adj i)).map f.toEmbedding := by
        intro v hv
        obtain ⟨vh,a⟩ := mem_filter.mp hv
        obtain ⟨j,hj,rfl⟩ := mem_map.mp vh
        exact mem_map.mpr ⟨j,mem_filter.mpr ⟨(mem_erase.mp hj).2,a⟩,rfl⟩
      exact (card_le_card sub).trans_eq (card_map _)
    have := qeq R A i
    have : R.charge i + deg R.F i ≤ deg D i.val.val := R.charge_le_deg_loss i
    unfold ProperChargedRestriction.cDemand at *
    omega
  obtain ⟨T,sub,charge,le,_⟩ := minimalFailed M B p fail (by
    unfold B
    rw [card_map]
    exact (card_le_univ _).trans_lt ((Fintype.card_coe _).trans_lt R.proper))
    7 (by decide) (by intro i; unfold p; split <;> omega) bd
  have inR (i : T.FVert) : i.val ∈ R.fVerts := by
    obtain ⟨v,_,e⟩ := mem_map.mp (sub i.property)
    exact e ▸ v.property
  let e : T.F ↪g R.F := {
    toFun i := ⟨i.val,inR i⟩
    inj' := fun _ _ eq => Subtype.ext (congrArg (fun v : R.FVert => v.val) eq)
    map_rel_iff' := Iff.rfl }
  let W := univ.map e.toEmbedding
  have inA (i : T.FVert) := (mem (e i)).mp (sub i.property)
  have ws : W ⊆ A.erase u := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact inA i
  have wa := ws.trans (erase_subset _ _)
  have eq (i) : T.charge i = q R A (e i) := (charge i).trans (pe _ (mem_erase.mp (inA i)).2)
  refine ⟨T,e,ws,le,?_,fun i => ⟨eq i,?_⟩⟩
  · have d := delta R wa
    unfold W at d
    rw [map_edges,sum_map,card_map,card_univ,Fintype.card_coe,edges_univ] at d
    unfold ProperChargedRestriction.H
    simp_rw [eq]
    change (numEdges T.F : ℤ) + (∑ i, (q R A (e i) : ℤ)) - 6 * (T.fVerts.card : ℤ) +
      R.piPot (A \ W) = _
    exact add_eq_of_eq_sub d.symm
  · have de : deg T.F i = degIn R.F W (e i) := by
      rw [degIn_card,deg_card]
      apply card_bij (fun j _ => e j)
      · intro j hj
        exact mem_filter.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,e.map_rel_iff.mpr (mem_filter.mp hj).2⟩
      · exact fun _ _ _ _ he => e.injective he
      · intro j hj
        obtain ⟨hj,hij⟩ := mem_filter.mp hj
        obtain ⟨w,_,rfl⟩ := mem_map.mp hj
        exact ⟨w,mem_filter.mpr ⟨mem_univ _,e.map_rel_iff.mp hij⟩,rfl⟩
    have := degIn_sdiff R.F wa (e i)
    rw [ProperChargedRestriction.cDemand,de,eq,qeq]
    unfold W at *
    omega

private lemma afterPair (h : Triangle R U S) {i r s} (hi : i ∈ U)
    (hr : r ∈ side R S U i) (hs : s ∈ side R S U i) (ne : r ≠ s) (no : ¬ R.F.Adj r s) :
    ∃ T : ProperChargedRestriction M, ∃ e : T.F ↪g R.F,
      univ.map e.toEmbedding = (S \ {r,s}) \ U ∧ T.H = 12 ∧
      ∀ j, T.charge j = q R (S \ {r,s}) (e j) ∧
        T.cDemand j = R.cDemand (e j) - degIn R.F U (e j) := by
  classical
  obtain ⟨rm,rn,ir,qr⟩ := h.inside hi hr
  obtain ⟨sm,sn,is',qs⟩ := h.inside hi hs
  have qi := (h.nonedge hi hr hs ne no).1
  have n := h.large
  have hp := h.tight.top
  have sub : ({r,s} : Finset R.FVert) ⊆ S := insert_subset rm (singleton_subset_iff.mpr sm)
  let A := S \ {r,s}
  have ua : U ⊆ A := by
    intro j hj
    simp [A,h.tight.sub hj,show j ≠ r from fun e => rn (e ▸ hj),
      show j ≠ s from fun e => sn (e ▸ hj)]
  have ah : R.piPot A ≤ 24 := by
    have he := sum_degIn R.F {r,s}
    simp [twoDeg R.F ne,ne,no,show ¬R.F.Adj s r from fun e => no e.symm] at he
    have d := delta R sub
    rw [sum_pair ne,card_pair ne] at d
    unfold A
    omega
  have hf := marked R (by omega) hp (fun a ha => (h.q5 a ha).trans (by decide))
    (h.tight.sub hi) rm sm (h.units _ hi).1 ir is' ne no (by
      have := h.q5 _ rm; have := h.q5 _ sm; omega)
  obtain ⟨T,e,w,h12,eq,dem⟩ := core (ua hi) hf (by
    intro j hj
    have := h.q5 j (mem_sdiff.mp hj).1
    unfold A
    rw [qdiff R sub,twoDeg _ ne]
    split_ifs <;> omega)
  let W := univ.map e.toEmbedding
  have subA : W ⊆ A := w.trans (erase_subset _ _)
  have un : U ⊆ A \ W := by
    intro j hj
    refine mem_sdiff.mpr ⟨ua hj,?_⟩
    intro hj'
    have ni := (mem_erase.mp (w hj')).1
    obtain ⟨k,_,rfl⟩ := mem_map.mp hj'
    have a : 1 ≤ T.cDemand k := T.pos_demands k
    rw [(dem k).2,show R.cDemand (e k) = 1 from (h.units _ hj).1] at a
    have le := touch R (show i ∈ A \ univ.map e.toEmbedding from mem_sdiff.mpr
      ⟨ua hi,fun e => (mem_erase.mp (w e)).1 rfl⟩) (h.clique hj hi ni)
    change 1 ≤ degIn R.F (A \ univ.map e.toEmbedding) (e k) at le
    omega
  have hu := h.card
  have le := card_le_card un
  have hw : R.piPot (A \ W) ≤ 12 := by unfold W; omega
  have lo := floor12 R (show 3 ≤ (A \ W).card by omega)
  have lt : (A \ W).card < S.card := card_lt_card ⟨sdiff_subset.trans sdiff_subset,
    fun hh => (mem_sdiff.mp (mem_sdiff.mp (hh rm)).1).2 (mem_insert_self ..)⟩
  have ae : A \ W = U := by
    have := (lower R (A \ W)).2.2.2
    have := h.tight.strict _ un
    exact (eq_of_subset_of_card_le un (by omega)).symm
  refine ⟨T,e,?_,?_,?_⟩
  · change W = A \ U
    rw [← ae,Finset.sdiff_sdiff_eq_self subA]
  · unfold W at lo
    omega
  · unfold W at ae
    rw [ae] at dem
    exact dem

-- Suppressing a clique of common neighbors costs one unit of excess for
-- each exempted vertex that survives in the budget witness.
private lemma pairExempt (h : Triangle R U S) {r j : R.FVert}
    (rm : r ∈ S) (jm : j ∈ S) (ne : r ≠ j) (no : ¬R.F.Adj r j)
    (E : Finset R.FVert) (he : ∀ w ∈ E, R.F.Adj r w ∧ R.F.Adj j w)
    (cl : R.F.IsClique (E : Set R.FVert)) :
    Failed R (S \ {r,j}) (fun w => q R (S \ {r,j}) w - if w ∈ E then 1 else 0) := by
  classical
  let A := S \ {r,j}
  let G := R.F.induce (S : Set R.FVert)
  let x : S := ⟨r,rm⟩
  let y : S := ⟨j,jm⟩
  let L := univ.filter (fun w : S => w.val ∈ E)
  let p (w : S) := q R A w.val - if w.val ∈ E then 1 else 0
  let F := univ.filter (fun w : S => w ≠ x ∧ w ≠ y)
  have sub : ({r,j} : Finset R.FVert) ⊆ S := insert_subset rm (singleton_subset_iff.mpr jm)
  have n := h.large
  have hf := start R (by omega) h.tight.top (fun i hi => (h.q5 i hi).trans (by decide))
  have eq (w : S) : w ∈ F ↔ w.val ≠ r ∧ w.val ≠ j := by
    simp only [F,mem_filter,mem_univ,true_and]
    exact and_congr (not_congr (Subtype.ext_iff (a1 := w) (a2 := x)))
      (not_congr (Subtype.ext_iff (a1 := w) (a2 := y)))
  let e : R.F.induce (A : Set R.FVert) ≃g G.induce (F : Set S) := {
    toFun w := ⟨⟨w.val,(mem_sdiff.mp w.property).1⟩,(eq _).mpr (by
      have := (mem_sdiff.mp w.property).2
      simpa [not_or] using this)⟩
    invFun w := ⟨w.val.val,mem_sdiff.mpr ⟨w.val.property,by
      simpa [not_or] using (eq _).mp w.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }
  refine failIso e (mergedFlat G (fun w => 10 - q R S w.val) p hf x y L
    (fun z => ne (congrArg Subtype.val z)) no (fun w hw => he _ (mem_filter.mp hw).2)
    (fun a ha b hb ab => cl (mem_filter.mp ha).2 (mem_filter.mp hb).2
      (fun z => ab (Subtype.ext z))) ?_ ?_ F (by simp [F])) (fun _ => rfl)
  · intro w _
    have := h.q5 r rm
    have := h.q5 j jm
    simp only [x,y]
    omega
  · intro w
    simp only [L,mem_filter,mem_univ,true_and]
    change 10 - p w + ((if R.F.Adj r w.val then 1 else 0) +
      (if R.F.Adj j w.val then 1 else 0) - (if w.val ∈ E then 1 else 0)) = _
    simp only [p,A,qdiff R sub,twoDeg R.F ne]
    have := h.q5 w.val w.property
    by_cases m : w.val ∈ E
    · simp only [m,(he _ m).1,(he _ m).2,↓reduceIte]
      omega
    simp only [m,↓reduceIte]
    split_ifs <;> omega

set_option maxHeartbeats 800000 in
private lemma sharedBound (h : Triangle R U S) {i j}
    (hi : i ∈ U) (hj : j ∈ U) (ij : i ≠ j) (qi : q R S i = 2) :
    ((side R S U i).filter (R.F.Adj j)).card ≤ 1 := by
  classical
  obtain ⟨r,hr,no⟩ := h.partialContact hi hj ij qi
  obtain ⟨rm,rn,ir,lr⟩ := h.inside hi hr
  have jm := h.tight.sub hj
  have jr : j ≠ r := fun e => rn (e ▸ hj)
  let L := (side R S U i).filter (R.F.Adj j)
  let E := insert i L
  have cl := h.highClique hi qi.ge
  have he (w) (hw : w ∈ E) : R.F.Adj j w ∧ R.F.Adj r w := by
    rcases mem_insert.mp hw with e|m
    · subst w
      exact ⟨(h.clique hi hj ij).symm,ir.symm⟩
    obtain ⟨hw,jw⟩ := mem_filter.mp m
    exact ⟨jw,cl hr hw (fun e => no (e.symm ▸ jw))⟩
  have ce : R.F.IsClique (E : Set R.FVert) := by
    have c : R.F.IsClique (L : Set R.FVert) := by
      intro w hw u hu ne
      exact cl (mem_filter.mp hw).1 (mem_filter.mp hu).1 ne
    rw [show (E : Set R.FVert) = insert i (L : Set R.FVert) from coe_insert ..]
    exact c.insert fun w hw _ => (mem_filter.mp (mem_filter.mp hw).1).2
  let A := S \ {j,r}
  let p (w) := q R A w - if w ∈ E then 1 else 0
  have hf : Failed R A p := h.pairExempt jm rm jr no E he ce
  have sub : ({j,r} : Finset R.FVert) ⊆ S := insert_subset jm (singleton_subset_iff.mpr rm)
  have pay (w) (hw : w ∈ E) : p w + 1 = q R A w := by
    have pos := touch R (mem_insert_self j {r}) (he _ hw).1.symm
    simp only [p,A,qdiff R sub,hw,↓reduceIte]
    omega
  have le (w) : p w ≤ q R A w := Nat.sub_le ..
  obtain ⟨W,hw,pos,Z,hz,bad⟩ := witness R hf (by
    intro w mw
    refine ⟨(le _).trans ?_,le _⟩
    have := h.q5 w (mem_sdiff.mp mw).1
    unfold A
    rw [qdiff R sub,twoDeg _ jr]
    split_ifs <;> omega)
  have dis : Disjoint U W := by
    have noti : i ∉ W := by
      intro m
      have := pos i m
      have := mono R hw i
      have := qeq R A i
      have := pay i (mem_insert_self ..)
      have : R.cDemand i = 1 := (h.units _ hi).1
      omega
    refine disjoint_left.mpr fun k hk kw => ?_
    have ik := h.clique hi hk (fun e => noti (e.symm ▸ kw))
    have cost := touch R (mem_sdiff.mpr ⟨show i ∈ A by simp [A,h.tight.sub hi,ij,ir.ne],noti⟩) ik.symm
    have := degIn_sdiff R.F hw k
    have := qeq R A k
    have := le k
    have := pos k kw
    have : R.cDemand k = 1 := (h.units _ hk).1
    omega
  have us : U.erase j ⊆ A \ Z := by
    intro k hk
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    exact mem_sdiff.mpr ⟨by simp [A,h.tight.sub hk,kj,show k ≠ r from fun e => rn (e ▸ hk)],
      fun m => disjoint_left.mp dis hk (hz m)⟩
  have upper : R.piPot A ≤ 22 := by
    have edge := sum_degIn R.F {j,r}
    simp [twoDeg R.F jr,jr,no,show ¬R.F.Adj r j from fun e => no e.symm] at edge
    have d := delta R sub
    rw [sum_pair jr,card_pair jr] at d
    have := h.tight.top
    have := h.equal hi hj
    unfold A
    omega
  have d := delta R (hz.trans hw)
  rw [← Nat.cast_sum] at d
  have zle := sum_le_sum (s := Z) (fun w _ => le w)
  have len := card_le_card us
  rw [card_erase_of_mem hj,h.card] at len
  have lo := (lower R (A \ Z)).2.1 (by omega)
  have eq : U.erase j = A \ Z := by
    apply eq_of_subset_of_card_le us
    rw [card_erase_of_mem hj,h.card]
    have := (lower R (A \ Z)).2.2.1
    omega
  have lz : L ⊆ Z := by
    intro w mw
    obtain ⟨wm,wn,iw,_⟩ := h.inside hi (mem_filter.mp mw).1
    by_contra nz
    have wa : w ∈ A := by simp [A,wm,(he _ (mem_insert_of_mem mw)).1.ne',(he _ (mem_insert_of_mem mw)).2.ne']
    exact wn (mem_erase.mp (show w ∈ U.erase j by rw [eq]; exact mem_sdiff.mpr ⟨wa,nz⟩)).2
  have save : ∑ w ∈ Z, (p w + if w ∈ L then 1 else 0) ≤ ∑ w ∈ Z, q R A w := by
    apply sum_le_sum
    intro w _
    by_cases m : w ∈ L
    · rw [ite_eq_left m,pay w (mem_insert_of_mem m)]
    rw [ite_eq_right m,add_zero]
    exact le w
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr lz,sum_const,
    smul_eq_mul,mul_one] at save
  change L.card ≤ 1
  omega

-- A universal list implication on seven entries would rule out
-- charge-two triangles altogether. No center transfer is used here.
private lemma forcedContact (h : Triangle R U S) (hq : ∀ i ∈ U, R.charge i = 2) :
    ∃ v ∉ U, ¬ ((∀ i ∈ U, R.charge i = 1) ∨
      ∃ L : R.FVert → Finset R.FVert,
        (∀ i ∈ U, (L i).card = 7 ∧ (∀ w ∈ L i, w ∉ U ∧ R.F.Adj i w) ∧
          4 ≤ ((L i).filter (fun w => M.IsCenterVert w.val)).card) ∧
        ((∃ i ∈ U, v ∈ L i ∧ M.IsCenterVert v.val) → ∀ j ∈ U, R.F.Adj v j)) := by
  classical
  have two (i) (hi : i ∈ U) : q R S i = 2 :=
    le_antisymm (h.q2 hi) ((hq i hi).symm.trans_le (h.lowerQ hi).2)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by rw [h.card]; decide)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (U.erase i).card by
    rw [card_erase_of_mem hi,h.card]; decide)
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  let K := side R S U i
  have size := sideSize R (subset_univ U) (h.units i hi).1
  rw [inClique R h.clique hi,h.card,show q R univ i = R.charge i by
    simp only [q,degIn_univ,Nat.add_sub_cancel],hq i hi] at size
  have full (L : Finset R.FVert) (len : L.card = 7)
      (sub : ∀ w ∈ L, w ∉ U ∧ R.F.Adj i w) : L = side R univ U i := by
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro w hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(sub w hw).1⟩,(sub w hw).2⟩
  have len : K.card = 7 := by
    have := h.count hi
    rw [two i hi] at this
    unfold K
    omega
  have fixed := full K len (fun w hw => ⟨(h.inside hi hw).2.1,(h.inside hi hw).2.2.1⟩)
  by_contra! always
  have cover (v) (vn : v ∉ U) : 4 ≤ (K.filter (fun w => M.IsCenterVert w.val)).card ∧
      (v ∈ K → M.IsCenterVert v.val → R.F.Adj j v) := by
    rcases always v vn with one|⟨L,hl,imp⟩
    · have := one _ hi
      have := hq _ hi
      omega
    obtain ⟨lc,la,num⟩ := hl i hi
    have ek := (full (L i) lc la).trans fixed.symm
    rw [ek] at num
    exact ⟨num,fun vk z => (imp ⟨i,hi,ek.symm ▸ vk,z⟩ j hj).symm⟩
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < K.card by omega)
  have c := (cover r (h.inside hi hr).2.1).1
  have b := h.sharedBound hi hj ji.symm (two i hi)
  apply absurd (c.trans (le_trans (card_le_card ?_) b)) (by decide)
  intro a ma
  obtain ⟨ma,ha⟩ := mem_filter.mp ma
  exact mem_filter.mpr ⟨ma,(cover a (h.inside hi ma).2.1).2 ma ha⟩

-- Delete a contact of i missing j and release the other two triangle
-- vertices. Of the six survivors at most one can have demand below three.
private lemma highAfterMark (h : Triangle R U S) (two : ∀ i ∈ U, q R S i = 2)
    {i j r} (hi : i ∈ U) (hj : j ∈ U) (ji : j ≠ i)
    (hr : r ∈ side R S U i) (no : ¬ R.F.Adj j r) :
    5 ≤ (((side R S U i).erase r).filter (fun w => 3 ≤ R.cDemand w)).card ∧
    ∀ w ∈ (side R S U i).erase r, 2 ≤ R.cDemand w := by
  classical
  have hu := h.card
  obtain ⟨rm,rn,ir,qr⟩ := h.inside hi hr
  have jm := h.tight.sub hj
  have jr : j ≠ r := fun e => rn (e ▸ hj)
  have sub : ({j,r} : Finset R.FVert) ⊆ S := insert_subset jm (singleton_subset_iff.mpr rm)
  let K := side R S U
  have sk (k) (hk : k ∈ U) : (K k).card = 7 := by
    have := h.count hk
    rw [two _ hk] at this
    unfold K
    omega
  have big : 16 ≤ S.card := by
    have b : (K i ∩ K j).card ≤ 1 := by
      refine le_trans (card_le_card ?_) (h.sharedBound hi hj ji.symm (two _ hi))
      exact fun w hw => mem_filter.mpr ⟨(mem_inter.mp hw).1,(mem_filter.mp (mem_inter.mp hw).2).2⟩
    have su : K i ∪ K j ⊆ S \ U := union_subset (filter_subset ..) (filter_subset ..)
    have bs := card_le_card su
    rw [card_sdiff_of_subset h.tight.sub] at bs
    have d := card_union_add_card_inter (K i) (K j)
    rw [sk i hi,sk j hj] at d
    omega
  let A := S \ {j,r}
  have im : i ∈ A := by simp [A,h.tight.sub hi,ji.symm,ir.ne]
  have hp := h.tight.top
  have qi := two i hi
  have qj := two j hj
  have ah : R.piPot A ≤ 22 := by
    have he := sum_degIn R.F {j,r}
    simp [twoDeg R.F jr,jr,no,show ¬R.F.Adj r j from fun e => no e.symm] at he
    have d := delta R sub
    rw [sum_pair jr,card_pair jr] at d
    unfold A
    omega
  have hf := marked R (by omega) hp (fun a ha => (h.q5 a ha).trans (by decide))
    (h.tight.sub hi) jm rm (h.units _ hi).1 (h.clique hi hj ji.symm) ir jr no (by
      have := h.q5 _ rm; omega)
  have q7 (k) (hk : k ∈ A) : q R A k ≤ 7 := by
    have := h.q5 _ (mem_sdiff.mp hk).1
    unfold A
    rw [qdiff R sub,twoDeg _ jr]
    split_ifs <;> omega
  obtain ⟨T,e,w,h12,eq,dem⟩ := core im hf q7
  let W := univ.map e.toEmbedding
  have subA : W ⊆ A := w.trans (erase_subset _ _)
  have un : U.erase j ⊆ A \ W := by
    intro k hk
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    refine mem_sdiff.mpr ⟨by simp [A,h.tight.sub hk,kj,show k ≠ r from fun e => rn (e ▸ hk)],?_⟩
    intro hw
    have ni := (mem_erase.mp (w hw)).1
    obtain ⟨l,_,rfl⟩ := mem_map.mp hw
    have a : 1 ≤ T.cDemand l := T.pos_demands l
    rw [(dem l).2,show R.cDemand (e l) = 1 from (h.units _ hk).1] at a
    have le := touch R (show i ∈ A \ univ.map e.toEmbedding from mem_sdiff.mpr
      ⟨im,fun e => (mem_erase.mp (w e)).1 rfl⟩) (h.clique hk hi ni)
    change 1 ≤ degIn R.F (A \ univ.map e.toEmbedding) (e l) at le
    omega
  have le := card_le_card un
  rw [card_erase_of_mem hj,hu] at le
  have l := lower R (A \ W)
  change T.H + R.piPot (A \ W) = R.piPot A at eq
  have ae : A \ W = U.erase j := by
    symm
    apply eq_of_subset_of_card_le un
    rw [card_erase_of_mem hj,hu]
    have := l.2.2.1
    omega
  have high : 11 ≤ T.fVerts.card := by
    have d := congrArg Finset.card ae
    rw [card_sdiff_of_subset subA,card_erase_of_mem hj,hu] at d
    unfold W A at d
    rw [card_map,card_univ,Fintype.card_coe,card_sdiff_of_subset sub,card_pair jr] at d
    omega
  let L := (K i).erase r
  have pre (a) (ha : a ∈ L) : ∃ k, e k = a := by
    obtain ⟨ar,ha⟩ := mem_erase.mp ha
    obtain ⟨am,an,ia,_⟩ := h.inside hi ha
    have aw : a ∈ W := by
      by_contra na
      have m : a ∈ A \ W := mem_sdiff.mpr ⟨by
        simp [A,am,ar,show a ≠ j from fun e => an (e.symm ▸ hj)],na⟩
      rw [ae] at m
      exact an (mem_erase.mp m).2
    obtain ⟨k,_,rfl⟩ := mem_map.mp aw
    exact ⟨k,rfl⟩
  have light (k) : T.charge k ≤ 7 := by
    rw [(dem k).1]
    exact q7 _ (subA (mem_map.mpr ⟨k,mem_univ _,rfl⟩))
  have cl := h.highClique hi qi.ge
  let P := fun a => 3 ≤ R.cDemand a
  have unit (k) (hk : e k ∈ L) (hn : ¬ P (e k)) :
      T.IsCUnit k ∧ 3 ≤ T.charge k := by
    obtain ⟨ne,ai⟩ := mem_erase.mp hk
    obtain ⟨_,_,ia,qa⟩ := h.inside hi ai
    have d := touch R (show i ∈ A \ W by rw [ae]; exact mem_erase.mpr ⟨ji.symm,hi⟩) ia.symm
    have pos : 1 ≤ T.cDemand k := T.pos_demands k
    have de : T.cDemand k = R.cDemand (e k) - degIn R.F (A \ W) (e k) := (dem k).2
    unfold P at hn
    refine ⟨show T.cDemand k = 1 by omega,?_⟩
    rw [(dem k).1,qdiff R sub,twoDeg _ jr,ite_eq_left (cl hr ai ne.symm)]
    omega
  have few : (L.filter (fun a => ¬ P a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,na⟩ := mem_filter.mp ha
    obtain ⟨hb,nb⟩ := mem_filter.mp hb
    obtain ⟨k,rfl⟩ := pre a ha
    obtain ⟨m,rfl⟩ := pre b hb
    by_contra n
    have km := cl (mem_erase.mp ha).2 (mem_erase.mp hb).2 n
    obtain ⟨uk,qk⟩ := unit k ha na
    have := l.2.1 (by omega)
    obtain ⟨_,_,_,_,ct,_⟩ := highEndpoint T (by omega) (by omega) light _ _ uk
      (unit m hb nb).1 (e.map_rel_iff.mp km) qk
    omega
  have sz : L.card = 6 := by unfold L; rw [card_erase_of_mem hr,sk i hi]
  have := card_filter_add_card_filter_not (s := L) P
  refine ⟨show 5 ≤ (L.filter P).card by omega,?_⟩
  intro a ha
  obtain ⟨k,rfl⟩ := pre a ha
  have pos : 1 ≤ T.cDemand k := T.pos_demands k
  rw [(dem k).2] at pos
  have d := touch R (show i ∈ A \ univ.map e.toEmbedding by
    exact mem_sdiff.mpr ⟨im,fun b => (mem_erase.mp (w b)).1 rfl⟩)
    (h.inside hi (mem_erase.mp ha).2).2.2.1.symm
  omega

-- The mark can itself be chosen among the five large-demand vertices.
private lemma highResidual (h : Triangle R U S) (two : ∀ i ∈ U, q R S i = 2)
    {i} (hi : i ∈ U) :
    6 ≤ ((side R S U i).filter (fun w => 3 ≤ R.cDemand w)).card ∧
    ∀ w ∈ side R S U i, 2 ≤ R.cDemand w := by
  classical
  have hu := h.card
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (U.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨r,hr,no⟩ := h.partialContact hi hj ji.symm (two _ hi)
  have lower := (h.highAfterMark two hi hj ji hr no).1
  let P := fun w => 3 ≤ R.cDemand w
  let K := side R S U i
  obtain ⟨a,ha,pa,na⟩ : ∃ a ∈ K, P a ∧ ¬ R.F.Adj j a := by
    by_contra! all
    have b := h.sharedBound hi hj ji.symm (two _ hi)
    apply absurd (lower.trans (le_trans (card_le_card ?_) b)) (by decide)
    intro w hw
    obtain ⟨m,p⟩ := mem_filter.mp hw
    have k := (mem_erase.mp m).2
    exact mem_filter.mpr ⟨k,all _ k p⟩
  obtain ⟨le,pos⟩ := h.highAfterMark two hi hj ji ha na
  refine ⟨?_,?_⟩
  · have eq : ((K.erase a).filter P) = (K.filter P).erase a := by
      ext w
      simp only [mem_filter,mem_erase,and_assoc]
    change 5 ≤ ((K.erase a).filter P).card at le
    rw [eq,card_erase_of_mem (mem_filter.mpr ⟨ha,pa⟩)] at le
    change 6 ≤ (K.filter P).card
    omega
  intro w mw
  by_cases e : w = a
  · subst w; exact le_trans (by decide : (2:ℤ) ≤ 3) pa
  exact pos w (mem_erase.mpr ⟨e,mw⟩)

-- At adjusted charge one the erased vertex has no neighbors among
-- the seven remaining entries. In particular their charges are one.
set_option maxHeartbeats 800000 in
private lemma lowCharge (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    {i w} (hi : i ∈ U) (hw : w ∈ (side R S U i).erase v) :
    q R S w = 1 ∧ ¬R.F.Adj v w ∧ R.piPot S = 14 := by
  classical
  obtain ⟨size,cl⟩ := h.lowSides lo vn bad i hi
  have c8 : (side R S U i).card = 8 := by have := h.count hi; have := lo i hi; omega
  have hv : v ∈ side R S U i := by
    by_contra hn
    rw [Finset.erase_eq_of_notMem hn,c8] at size
    contradiction
  obtain ⟨vm,_,iv,qv⟩ := h.inside hi hv
  obtain ⟨wv,ws⟩ := mem_erase.mp hw
  obtain ⟨wm,wn,iw,qw⟩ := h.inside hi ws
  have qi := lo i hi
  have non : ¬ R.F.Adj v w := by
    intro vw
    obtain ⟨r,hr,no⟩ : ∃ r ∈ (side R S U i).erase v, ¬ R.F.Adj v r := by
      by_contra! all
      obtain ⟨r,hr,s,hs,rs,no⟩ := gap R (u := i) c8.ge (fun _ hx => (mem_filter.mp hx).2)
      by_cases er : r = v
      · subst r; exact no (all _ (mem_erase.mpr ⟨rs.symm,hs⟩))
      by_cases es : s = v
      · subst s; exact no (all _ (mem_erase.mpr ⟨rs,hr⟩)).symm
      exact no (cl (mem_erase.mpr ⟨er,hr⟩) (mem_erase.mpr ⟨es,hs⟩) rs)
    obtain ⟨rv,rs⟩ := mem_erase.mp hr
    obtain ⟨rm,rn,ir,qr⟩ := h.inside hi rs
    have wr : w ≠ r := fun e => no (e ▸ vw)
    let A := S \ {v,r}
    let E : Finset R.FVert := {i,w}
    have sub : ({v,r} : Finset R.FVert) ⊆ S := insert_subset vm (singleton_subset_iff.mpr rm)
    have he (x) (hx : x ∈ E) : R.F.Adj v x ∧ R.F.Adj r x := by
      simp only [E,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact ⟨iv.symm,ir.symm⟩
      exact ⟨vw,cl hr hw wr.symm⟩
    have ce : R.F.IsClique (E : Set R.FVert) := by
      intro x hx y hy ne
      simp only [mem_coe,E,mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact iw | exact iw.symm | exact (ne rfl).elim
    have hf := h.pairExempt vm rm rv.symm no E he ce
    obtain ⟨X,xs,B,bx,_,closed,cost,save,unit⟩ := obstruction R (Subset.refl A) hf (by
      intro k mk
      have := h.q5 _ (mem_sdiff.mp mk).1
      refine ⟨(Nat.sub_le ..).trans ?_,Nat.sub_le ..⟩
      rw [qdiff R sub,twoDeg _ rv.symm]
      split_ifs <;> omega)
    have strict (k) (hk : k ∈ E) : q R A k - (if k ∈ E then 1 else 0) < q R A k := by
      unfold A
      rw [qdiff R sub,twoDeg _ rv.symm,ite_eq_left hk,ite_eq_left (he _ hk).1]
      omega
    have im : i ∈ A := by simp [A,h.tight.sub hi,iv.ne,ir.ne]
    have ib := unit i im (strict i (mem_insert_self ..)) (h.units _ hi).1
    have us : U ⊆ X := by
      intro k hk
      apply bx
      by_cases eq : i = k
      · rwa [← eq]
      exact spread R closed ib (by simp [A,h.tight.sub hk,show k ≠ v from fun e => vn (e ▸ hk),
        show k ≠ r from fun e => rn (e ▸ hk)]) (h.units _ hk).1 (h.clique hi hk eq)
    have len := card_le_card us
    have hu := h.card
    have min := floor12 R (show 3 ≤ X.card by omega)
    have d := delta R sub
    rw [sum_pair rv.symm,card_pair rv.symm] at d
    have hp := h.tight.top
    change R.piPot X + 12 ≤ R.piPot (S \ {v,r}) at cost
    have wx := save w (by simp [A,wm,wv,wr]) (strict w (by simp [E])) (by unfold A; omega)
    have lt : X.card < S.card := card_lt_card ⟨xs.trans sdiff_subset,
      fun e => (mem_sdiff.mp (xs (e vm))).2 (mem_insert_self ..)⟩
    have := h.tight.strict _ us
    have := (lower R X).2.2.2
    have := card_le_card (insert_subset wx us)
    rw [card_insert_of_notMem wn] at this
    omega
  have n := h.large
  obtain ⟨X,_,B,bx,ib,closed,cost⟩ := pairBound R (by omega) h.tight.top
    (fun k hk => (h.q5 _ hk).trans (by decide)) (h.tight.sub hi) vm wm (h.units _ hi).1
    iv iw wv.symm non (by have := h.q5 _ vm; have := h.q5 _ wm; omega)
  have us : U ⊆ X := by
    intro k hk
    apply bx
    by_cases eq : i = k
    · rwa [← eq]
    exact spread R closed ib (by simp [h.tight.sub hk,show k ≠ v from fun e => vn (e ▸ hk),
      show k ≠ w from fun e => wn (e ▸ hk)]) (h.units _ hk).1 (h.clique hi hk eq)
  have len := card_le_card us
  have hu := h.card
  have := floor12 R (show 3 ≤ X.card by omega)
  have := h.tight.top
  exact ⟨by omega,non,by omega⟩

private lemma lowAfterMark (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    {i r} (hi : i ∈ U) (hr : r ∈ (side R S U i).erase v) :
    5 ≤ ((((side R S U i).erase v).erase r).filter (fun y => 3 ≤ R.cDemand y)).card := by
  classical
  let K := fun j => (side R S U j).erase v
  have sizes := h.lowSides lo vn bad
  obtain ⟨ki,cl⟩ := sizes i hi
  have c8 : (side R S U i).card = 8 := by have := h.count hi; have := lo i hi; omega
  have rv : v ∈ side R S U i := by
    by_contra hn
    rw [Finset.erase_eq_of_notMem hn,c8] at ki
    contradiction
  have no : ¬R.F.Adj r v := fun e => (h.lowCharge lo vn bad hi hr).2.1 e.symm
  obtain ⟨ne,rm⟩ := mem_erase.mp hr
  obtain ⟨T,e,rng,h12,dem⟩ := h.afterPair hi rm rv ne no
  let W := (S \ {r,v}) \ U
  let L := fun j => (K j).erase r
  have sub (j) : L j ⊆ W := by
    intro a ha
    obtain ⟨ar,ha⟩ := mem_erase.mp ha
    obtain ⟨av,ha⟩ := mem_erase.mp ha
    obtain ⟨as',an⟩ := mem_sdiff.mp (mem_filter.mp ha).1
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨as',by simp [ar,av]⟩,an⟩
  have touchL (j a) (ha : a ∈ L j) : R.F.Adj a j :=
    (mem_filter.mp (mem_erase.mp (mem_erase.mp ha).2).2).2.symm
  have sz : (L i).card = 6 := by unfold L; rw [card_erase_of_mem hr]; exact congrArg (· - 1) ki
  have pre (a) (ha : a ∈ L i) : ∃ k, e k = a := by
    have he : a ∈ univ.map e.toEmbedding := rng.symm ▸ sub i ha
    obtain ⟨k,_,rfl⟩ := mem_map.mp he
    exact ⟨k,rfl⟩
  let P := fun a => 3 ≤ R.cDemand a
  have big : 9 ≤ T.fVerts.card := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (L i).card by omega)
    obtain ⟨k,rfl⟩ := pre a ha
    have sr := (h.inside hi rm).1
    have sv := (h.inside hi rv).1
    have ai := (mem_erase.mp ha).2
    obtain ⟨qa,va,_⟩ := h.lowCharge lo vn bad hi ai
    have adj := cl hr ai (mem_erase.mp ha).1.symm
    have eq := (dem k).1
    rw [qdiff R (insert_subset sr (singleton_subset_iff.mpr sv)),twoDeg _ ne,
      ite_eq_left adj,ite_eq_right va,qa] at eq
    have b : deg T.F k ≤ T.fVerts.card := by
      rw [deg_card,← size T]
      exact card_filter_le ..
    have := T.pos_demands k
    change 1 ≤ (deg T.F k : ℤ) + T.charge k - 10 at this
    omega
  have light := ((excess_thirteen_no_unit_k8_and_edge_charge M T big (by omega)).2 h12).1
  have unit (k) (hk : e k ∈ L i) (hn : ¬ P (e k)) :
      T.IsCUnit k ∧ 2 ≤ T.charge k := by
    have d := touch R hi (touchL _ _ hk)
    have pos : 1 ≤ T.cDemand k := T.pos_demands k
    have eq := (dem k).2
    unfold P at hn
    refine ⟨show T.cDemand k = 1 by omega,?_⟩
    have sr := (h.inside hi rm).1
    have sv := (h.inside hi rv).1
    have ai := (mem_erase.mp hk).2
    have adj := cl hr ai (mem_erase.mp hk).1.symm
    have qa := (h.inside hi (mem_erase.mp ai).2).2.2.2
    rw [(dem k).1,qdiff R (insert_subset sr (singleton_subset_iff.mpr sv)),
      twoDeg _ ne,ite_eq_left adj]
    have := lo i hi
    split <;> omega
  have few : ((L i).filter (fun a => ¬ P a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,na⟩ := mem_filter.mp ha
    obtain ⟨hb,nb⟩ := mem_filter.mp hb
    obtain ⟨k,rfl⟩ := pre a ha
    obtain ⟨l,rfl⟩ := pre b hb
    by_contra n
    have kl := cl (mem_erase.mp ha).2 (mem_erase.mp hb).2 n
    obtain ⟨uk,qk⟩ := unit k ha na
    have := (light _ _ uk (unit l hb nb).1 (e.map_rel_iff.mp kl)).1
    omega
  have := card_filter_add_card_filter_not (s := L i) P
  change 5 ≤ ((L i).filter P).card
  omega

-- The mark may be chosen again among the five large-demand entries.
private lemma lowResidual (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    {i} (hi : i ∈ U) :
    6 ≤ (((side R S U i).erase v).filter (fun y => 3 ≤ R.cDemand y)).card := by
  classical
  let K := (side R S U i).erase v
  let P := fun y => 3 ≤ R.cDemand y
  have sz : K.card = 7 := (h.lowSides lo vn bad i hi).1
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < K.card by omega)
  have le : 5 ≤ ((K.erase r).filter P).card := h.lowAfterMark lo vn bad hi hr
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((K.erase r).filter P).card by omega)
  obtain ⟨am,pa⟩ := mem_filter.mp ha
  have ak := (mem_erase.mp am).2
  have le' : 5 ≤ ((K.erase a).filter P).card := h.lowAfterMark lo vn bad hi ak
  have eq : ((K.erase a).filter P) = (K.filter P).erase a := by
    ext w
    simp only [mem_filter,mem_erase,and_assoc]
  rw [eq,card_erase_of_mem (mem_filter.mpr ⟨ak,pa⟩)] at le'
  change 6 ≤ (K.filter P).card
  omega

-- The contact sets, as distinct from their containing cliques, can
-- always avoid the specified vertex. The comparison hypothesis is
-- only needed when interpreting the residual demands in Y.
lemma residualContacts (hCard : 9 ≤ R.fVerts.card) (hH : R.H ≤ 14)
    (hU : U.card = 3) (hUnits : ∀ i ∈ U, R.IsCUnit i ∧ 1 ≤ R.charge i)
    (hTri : R.F.IsClique (U : Set R.FVert))
    (hCompUnits : Nat.card {w : R.FVert // w ∉ U ∧ R.IsCUnit w ∧ ∀ i ∈ U, R.F.Adj w i} ≤ 2)
    {v} (hv : v ∉ U) :
    ((∀ i ∈ U, R.charge i = 1) ∧
      1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v) ∨
    ∀ i ∈ U, ∃ K T : Finset R.FVert,
      K.card = 7 ∧ R.F.IsClique (K : Set R.FVert) ∧
      (∀ w ∈ K, w ∉ U ∧ R.F.Adj i w) ∧ T.card = 4 ∧ T ⊆ K ∧ v ∉ T ∧
      ∀ w ∈ T, 3 ≤ R.cDemand w := by
  classical
  obtain ⟨S,hs⟩ := minimal R (U := U) (by omega) hH
  have h : Triangle R U S := ⟨hs,hU,hUnits,hTri,hCompUnits⟩
  by_cases d : (∀ i ∈ U, R.charge i = 1) ∧
      1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v
  · exact Or.inl d
  right
  intro i hi
  let K := side R S U i
  let P := fun w => 3 ≤ R.cDemand w
  obtain ⟨L,sub,sz,cl,num⟩ : ∃ L ⊆ K, L.card = 7 ∧ R.F.IsClique (L : Set R.FVert) ∧
      4 ≤ ((L.filter P).erase v).card := by
    by_cases lo : ∀ j ∈ U, q R S j = 1
    · have bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v := by
        intro le
        apply d
        refine ⟨fun j hj => ?_,le⟩
        have := lo _ hj
        have := h.lowerQ hj
        omega
      obtain ⟨sz,cl⟩ := h.lowSides lo hv bad _ hi
      refine ⟨K.erase v,erase_subset ..,sz,cl,?_⟩
      rw [Finset.erase_eq_of_notMem (fun m => notMem_erase _ _ (mem_filter.mp m).1)]
      exact le_trans (by decide : 4 ≤ 6) (h.lowResidual lo hv bad hi)
    push Not at lo
    obtain ⟨j,hj,ne⟩ := lo
    have two (k) (hk : k ∈ U) : q R S k = 2 := by
      rw [h.equal hk hj]
      have := h.lowerQ hj
      have := h.q2 hj
      omega
    refine ⟨K,Subset.refl _,?_,h.highClique hi (two _ hi).ge,?_⟩
    · have e := h.count hi
      rw [two _ hi] at e
      unfold K
      omega
    have le : 6 ≤ (K.filter P).card := (h.highResidual two hi).1
    by_cases m : v ∈ K.filter P
    · rw [card_erase_of_mem m]; omega
    rw [Finset.erase_eq_of_notMem m]
    omega
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq num
  refine ⟨L,T,sz,cl,?_,tc,ts.trans ((erase_subset ..).trans (filter_subset ..)),
    fun vt => notMem_erase _ _ (ts vt),fun w hw => (mem_filter.mp (mem_erase.mp (ts hw)).2).2⟩
  · intro w hw
    obtain ⟨_,wn,iw,_⟩ := h.inside hi (sub hw)
    exact ⟨wn,iw⟩

-- The four selected contacts are original centers if demand does
-- not increase under restriction, as in the two-mark applications.
private lemma selectedContacts (hCard : 9 ≤ R.fVerts.card) (hH : R.H ≤ 14)
    (hU : U.card = 3) (hUnits : ∀ i ∈ U, R.IsCUnit i ∧ 1 ≤ R.charge i)
    (hTri : R.F.IsClique (U : Set R.FVert))
    (hCompUnits : Nat.card {w : R.FVert // w ∉ U ∧ R.IsCUnit w ∧ ∀ i ∈ U, R.F.Adj w i} ≤ 2)
    (chargeBound : ∀ w : R.FVert, R.charge w + deg R.F w ≤ M.load w.val + deg M.Y w.val)
    {v} (hv : v ∉ U) :
    ((∀ i ∈ U, R.charge i = 1) ∧
      1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v) ∨
    ∀ i ∈ U, ∃ K T : Finset R.FVert,
      K.card = 7 ∧ R.F.IsClique (K : Set R.FVert) ∧
      (∀ w ∈ K, w ∉ U ∧ R.F.Adj i w) ∧ T.card = 4 ∧ T ⊆ K ∧ v ∉ T ∧
      ∀ w ∈ T, M.IsCenterVert w.val := by
  rcases residualContacts hCard hH hU hUnits hTri hCompUnits hv with first|lists
  · exact .inl first
  right
  intro i hi
  obtain ⟨L,T,sz,cl,prop,tc,sub,avoid,big⟩ := lists i hi
  refine ⟨L,T,sz,cl,prop,tc,sub,avoid,?_⟩
  intro w hw
  have le := big w hw
  have bound := chargeBound w
  unfold LoadedMinFailure.IsCenterVert LoadedMinFailure.demand
  unfold ProperChargedRestriction.cDemand at le
  omega

-- A four-clique consisting of the triangle and a vertex of demand
-- three costs at least sixteen. In a larger set of potential fifteen
-- the unit cannot have lost every exterior neighbor.
private lemma fourCost (h : Triangle R U S) {v i : R.FVert} (vn : v ∉ U)
    (vd : R.cDemand v = 3) (all : ∀ j ∈ U, R.F.Adj v j) (hi : i ∈ U)
    {A : Finset R.FVert} (sub : insert v U ⊆ A) (small : A.card < S.card) :
    8 + (q R A i : ℤ) ≤ R.piPot A := by
  classical
  have us : U ⊆ A := (subset_insert _ _).trans sub
  have hu := h.card
  have four : (insert v U).card = 4 := by rw [card_insert_of_notMem vn,hu]
  have big : 4 ≤ A.card := four ▸ card_le_card sub
  have ai := us hi
  have deg : 3 ≤ degIn R.F A i := by
    have le := mono R sub i
    rw [degIn_card R.F (insert v U),filter_insert,ite_eq_left (all i hi).symm,
      card_insert_of_notMem (by simp [vn]),← degIn_card,inClique R h.clique hi] at le
    omega
  have qi : q R A i ≤ 8 := by
    have e := qeq R A i
    rw [show R.cDemand i = 1 from (h.units i hi).1] at e
    omega
  by_cases eq : A.card = 4
  · have d : A = insert v U := (eq_of_subset_of_card_le sub (by omega)).symm
    have one : ∑ w ∈ U, R.cDemand w = 3 := by
      rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun w hw => (h.units w hw).1),
        sum_const,nsmul_eq_mul,hu]; norm_num
    have e := twice_edges_le R.F A
    rw [eq] at e
    norm_num at e
    unfold ProperChargedRestriction.piPot
    rw [eq,show ∑ w ∈ A, R.cDemand w = 6 by rw [d,sum_insert vn,vd,one]; norm_num]
    omega
  have top := h.tight.strict A us (by omega) small
  by_contra! bad
  have eight : q R A i = 8 := by omega
  have other (j) (hj : j ∈ A) (ji : j ≠ i) : q R A j ≤ 7 := by
    have m := mem_erase.mpr ⟨ji,hj⟩
    have le := floor12 R (show 3 ≤ ((A.erase i).erase j).card by
      rw [card_erase_of_mem m,card_erase_of_mem ai]; omega)
    rw [erase R _ _ m,erase R _ _ ai] at le
    have := mono R (erase_subset i A) j
    have := qeq R A j
    have := qeq R (A.erase i) j
    omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (U.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((U.erase i).erase j).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ji,hj⟩),card_erase_of_mem hi]; omega)
  obtain ⟨kj,hk⟩ := mem_erase.mp hk
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  have p := mono R (subset_univ A) j
  rw [degIn_univ] at p
  have pos : 1 ≤ q R A j := by have := (h.units j hj).2; unfold q; omega
  have bound (a) (ha : a ∈ A) : q R A a ≤ 8 := by
    by_cases e : a = i
    · rwa [e]
    exact (other a ha e).trans (by decide)
  have := compareLoss R big bound ai (us hk) (us hj) (h.units i hi).1 (h.units k hk).1
    (h.clique hi hk ki.symm) (h.clique hi hj ji.symm) kj (by omega)
  have := other j (us hj) ji
  omega

-- Specializing at most one additional vertex outside the four-clique
-- costs at most six. The loss at i pays for every remaining contact.
private lemma fourSurv (h : Triangle R U S) {v i : R.FVert} (vn : v ∉ U)
    (vd : R.cDemand v = 3) (all : ∀ j ∈ U, R.F.Adj v j) (hi : i ∈ U)
    (one : q R S i = 1) (W B : Finset R.FVert)
    (bs : B ⊆ S) (cb : B.card ≤ 1) (ws : W ⊆ S \ B)
    (dis : ∀ w ∈ insert v U, w ∈ S \ B ∧ w ∉ W) :
    ¬ Failed R W (fun a => q R (S \ B) a + if R.F.Adj i a then 1 else 0) := by
  classical
  intro fail
  let P := S \ B
  let p := fun a => q R P a + if R.F.Adj i a then 1 else 0
  have ip := dis i (mem_insert_of_mem hi)
  obtain ⟨X,xw,_,Z,zx,large⟩ := witness R fail (by
    intro a ha
    have b : q R P a ≤ 6 := by
      have := h.q5 a (mem_sdiff.mp (ws ha)).1
      have d : degIn R.F B a ≤ 1 := by rw [degIn_card]; exact (card_filter_le ..).trans cb
      unfold P
      rw [qdiff R bs]
      omega
    have e := touch R (mem_sdiff.mpr ip) (i := a)
    have := degIn_sdiff R.F ws a
    have := qeq R P a
    have := qeq R W a
    change q R P a + _ ≤ 9 ∧ q R P a + _ ≤ _
    split_ifs with edge
    · have := e edge.symm; unfold P at *; omega
    unfold P at *; omega)
  have zp : Z ⊆ P := zx.trans (xw.trans ws)
  let A := P \ Z
  have sub : insert v U ⊆ A := fun a ha => mem_sdiff.mpr
    ⟨(dis a ha).1,fun m => (dis a ha).2 (xw (zx m))⟩
  have lt : A.card < S.card := by
    have z : Z.Nonempty := by
      by_contra! empty
      have e := twice_edges_le R.F Z
      simp [empty] at large e
      omega
    obtain ⟨a,ha⟩ := z
    apply card_lt_card
    exact ⟨sdiff_subset.trans sdiff_subset,fun e =>
      (mem_sdiff.mp (e (mem_sdiff.mp (zp ha)).1)).2 ha⟩
  have cost := h.fourCost vn vd all hi sub lt
  have top : R.piPot P ≤ 20 := by
    have := delta R bs
    have := h.tight.top
    have pos : 0 ≤ ∑ a ∈ B, (q R S a : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
    unfold P
    omega
  have qi : 1 ≤ q R P i := by unfold P; rw [qdiff R bs]; omega
  have d := delta R zp
  rw [← Nat.cast_sum] at d
  have eq : q R A i = q R P i + degIn R.F Z i := qdiff R zp i
  change 12 + 6 * Z.card ≤ inducedEdges R.F Z + ∑ a ∈ Z, p a at large
  unfold p at large
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,← degIn_card] at large
  change R.piPot P - R.piPot A = _ at d
  omega

private lemma fourTransport (h : Triangle R U S) {v i : R.FVert} (vn : v ∉ U)
    (vd : R.cDemand v = 3) (all : ∀ j ∈ U, R.F.Adj v j) (hi : i ∈ U)
    (one : q R S i = 1) {T : ProperChargedRestriction M} (e : T.F ↪g R.F)
    (W : Set T.FVert) [Fintype W] (b : W → ℤ) (B : Finset R.FVert)
    (bs : B ⊆ S) (cb : B.card ≤ 1)
    (keep : ∀ w ∈ insert v U, w ∈ S \ B)
    (ws : ∀ w : W, e w.val ∈ S \ B ∧ e w.val ∉ insert v U)
    (bc : ∀ w : W, b w = 10 - (q R (S \ B) (e w.val) : ℤ) -
      if R.F.Adj i (e w.val) then 1 else 0) :
    GraphCapSurvivesInt (T.F.induce W) b := by
  classical
  let g : T.F.induce W ↪g R.F := (Embedding.induce _).trans e
  let A := univ.map g.toEmbedding
  have m (a) (ha : a ∈ A) : a ∈ S \ B ∧ a ∉ insert v U := by
    obtain ⟨w,_,rfl⟩ := mem_map.mp ha
    exact ws w
  have ok := survives_of_not_fails (h.fourSurv vn vd all hi one A B bs cb
    (fun a ha => (m a ha).1) (fun w hw => ⟨keep w hw,fun ha => (m w ha).2 hw⟩))
  let f : T.F.induce W ≃g R.F.induce (A : Set R.FVert) := {
    toFun := fun a => ⟨g a,mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩
    invFun := fun a => (mem_map.mp a.property).choose
    left_inv := fun a => g.injective (mem_map.mp (show g a ∈ A from
      mem_map.mpr ⟨a,mem_univ _,rfl⟩)).choose_spec.2
    right_inv := fun a => Subtype.ext (mem_map.mp a.property).choose_spec.2
    map_rel_iff' := g.map_rel_iff }
  refine transport_survival f.symm ?_ ok
  intro u
  obtain ⟨w,rfl⟩ := f.surjective u
  rw [f.symm_apply_apply,bc]
  have d : q R (S \ B) (e w.val) ≤ 6 := by
    have := h.q5 _ (mem_sdiff.mp (ws w).1).1
    have c : degIn R.F B (e w.val) ≤ 1 := by rw [degIn_card]; exact (card_filter_le ..).trans cb
    rw [qdiff R bs]
    omega
  change ((10 - (q R (S \ B) (e w.val) + if R.F.Adj i (e w.val) then 1 else 0) : ℕ) : ℤ) = _
  split_ifs <;> omega

set_option maxHeartbeats 1100000 in
private lemma noThree (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    (all : ∀ i ∈ U, R.F.Adj v i) (vd : R.cDemand v = 3) : False := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp h.card
  have ha : a ∈ U := by simp [eq]
  have hb : b ∈ U := by simp [eq]
  have hc : c ∈ U := by simp [eq]
  obtain ⟨sz,cl⟩ := h.lowSides lo vn bad a ha
  have vm : v ∈ S := by
    by_contra n
    have m : v ∉ side R S U a := fun m => n (h.inside ha m).1
    rw [Finset.erase_eq_of_notMem m] at sz
    have := h.count ha
    have := lo a ha
    omega
  obtain ⟨T,e,_,_,p,onto⟩ := h.restrictTo
  obtain ⟨x,ex⟩ := onto a (h.tight.sub ha)
  obtain ⟨y,ey⟩ := onto b (h.tight.sub hb)
  obtain ⟨z,ez⟩ := onto c (h.tight.sub hc)
  obtain ⟨d,ed⟩ := onto v vm
  let L : Finset T.FVert := {x,y,z,d}
  have mem (w : T.FVert) : w ∈ L ↔ e w ∈ insert v U := by
    simp only [L,eq,mem_insert,mem_singleton,← ex,← ey,← ez,← ed,e.injective.eq_iff]
    tauto
  have xl : x ∈ L := by simp [L]
  have yl : y ∈ L := by simp [L]
  have xy : x ≠ y := fun m => ab (ex.symm.trans ((congrArg e m).trans ey))
  have zd : z ≠ d := by
    intro m
    apply vn
    rwa [← ed,← m,ez]
  have clL : T.F.IsClique (L : Set T.FVert) := by
    have ci : R.F.IsClique (↑(insert v U) : Set R.FVert) := by
      rw [coe_insert]
      exact h.clique.insert fun w hw _ => all _ hw
    exact fun i hi j hj ne => e.map_rel_iff.mp (ci ((mem i).mp hi) ((mem j).mp hj)
      (fun m => ne (e.injective m)))
  have card : L.card = 4 := by
    have val : L.map e.toEmbedding = insert v U := by
      ext i
      constructor
      · intro m
        obtain ⟨w,hw,rfl⟩ := mem_map.mp m
        exact (mem _).mp hw
      intro hi
      obtain ⟨w,rfl⟩ := onto i (insert_subset vm h.tight.sub hi)
      exact mem_map.mpr ⟨w,(mem w).mpr hi,rfl⟩
    rw [← card_map (f := e.toEmbedding),val,card_insert_of_notMem vn,h.card]
  have dem (w) := (p w).2.2.2
  have cx : T.cDemand x = 1 := by rw [dem,ex]; exact (h.units a ha).1
  have cy : T.cDemand y = 1 := by rw [dem,ey]; exact (h.units b hb).1
  have cz : T.cDemand z = 1 := by rw [dem,ez]; exact (h.units c hc).1
  have cd : T.cDemand d = 3 := by rw [dem,ed,vd]
  have eqL : (L.erase x).erase y = {z,d} := by
    have zx : z ≠ x := by intro n; apply ac; rw [← ex,← ez,n]
    have zy : z ≠ y := by intro n; apply bc; rw [← ey,← ez,n]
    have dx : d ≠ x := by intro n; apply vn; rw [← ed,n,ex]; exact ha
    have dy : d ≠ y := by intro n; apply vn; rw [← ed,n,ey]; exact hb
    ext w
    simp only [L,mem_erase,mem_insert,mem_singleton]
    grind
  have surv (u : T.FVert) (hu : e u ∈ U) :
      GraphCapSurvivesInt (T.F.induce (L : Set T.FVert)ᶜ)
        (fun w => (10 - T.charge w.val : ℤ) - if T.F.Adj u w.val then 1 else 0) := by
    apply h.fourTransport vn vd all hu (lo _ hu) e _ _ ∅ (empty_subset _) (by simp)
    · intro w hw; simp [insert_subset vm h.tight.sub hw]
    · intro w
      exact ⟨by simp [(p w.val).1],fun m => w.property ((mem _).mpr m)⟩
    intro w
    simp only [sdiff_empty,(p w.val).2.2.1,e.map_rel_iff]
  have contact : ∀ w : T.FVert, w ∉ L → (T.F.Adj x w ↔ T.F.Adj y w) := by
    refine master_symmetric_contact_polynomial M T.fVerts T.charge L x y T.charge_le_ten
      (fail_of_nonpay T.F T.charge ⟨x⟩ T.charge_le_ten T.nonpaying) xl yl xy clL
      cx.le cy.le ?_ (surv x (ex.symm ▸ ha)) (surv y (ey.symm ▸ hb)) ?_
    · rw [eqL,card]
      let f : Fin 2 → {w : T.FVert // w ∈ ({z,d} : Finset T.FVert)} :=
        fun r => if r = 0 then ⟨z,by simp⟩ else ⟨d,by simp⟩
      have bij : Function.Bijective f := by
        constructor
        · intro i j eq'
          have := congrArg Subtype.val eq'
          fin_cases i <;> fin_cases j <;> simp_all only [f,Fin.zero_eta,Fin.mk_one] <;> grind
        rintro ⟨w,hw⟩
        rcases mem_insert.mp hw with rfl|m
        · exact ⟨0,rfl⟩
        exact ⟨1,Subtype.ext (mem_singleton.mp m).symm⟩
      refine ⟨Equiv.ofBijective f bij,?_⟩
      intro r
      change T.cDemand (f r).val ≤ (r.val : ℤ) + 2
      fin_cases r
      · change T.cDemand z ≤ 0 + 2; omega
      · change T.cDemand d ≤ 1 + 2; omega
    · intro u un _
      apply h.fourTransport vn vd all (show e x ∈ U by rwa [ex]) (lo _ (by rwa [ex]))
        e _ _ {e u} (singleton_subset_iff.mpr (p u).1) (by simp)
      · intro w hw
        exact mem_sdiff.mpr ⟨insert_subset vm h.tight.sub hw,fun m =>
          un ((mem u).mpr (mem_singleton.mp m ▸ hw))⟩
      · intro w
        exact ⟨mem_sdiff.mpr ⟨(p w.val).1,fun m => w.property.2 (e.injective (mem_singleton.mp m))⟩,
          fun m => w.property.1 ((mem w.val).mpr m)⟩
      intro w
      change (10 - (T.charge w.val : ℤ) - (if T.F.Adj x w.val then 1 else 0) -
        (if T.F.Adj u w.val then 1 else 0)) = _
      rw [qdiff R (singleton_subset_iff.mpr (p u).1),degIn_card,filter_singleton,
        adj_comm (u := e w.val) (v := e u)]
      simp only [e.map_rel_iff,(p w.val).2.2.1]
      split_ifs <;> simp <;> omega
  let K := (side R S U a).erase v
  have edge (w) (hw : w ∈ K) : R.F.Adj b w := by
    obtain ⟨nv,hm⟩ := mem_erase.mp hw
    obtain ⟨ws,wn,aw,_⟩ := h.inside ha hm
    obtain ⟨u,rfl⟩ := onto w ws
    have nu : u ∉ L := fun m => (mem_insert.mp ((mem u).mp m)).elim nv wn
    rw [← ey,e.map_rel_iff,← contact _ nu,← e.map_rel_iff,ex]
    exact aw
  have eight : 8 ≤ (insert a K).card := by
    rw [card_insert_of_notMem (fun m => (mem_filter.mp (mem_erase.mp m).2).2.ne rfl)]
    exact Nat.le_of_eq (congrArg (· + 1) sz.symm)
  have big : R.F.IsClique (↑(insert a K) : Set R.FVert) := by
    rw [coe_insert]
    exact cl.insert fun _ m _ => (mem_filter.mp (mem_erase.mp m).2).2
  obtain ⟨r,hr,s,hs,rs,no⟩ := gap R (u := b) eight (by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact h.clique hb ha ab.symm
    exact edge _ hw)
  exact no (big hr hs rs)

-- The omitted vertex is common to the triangle. If it were a
-- residual double, merging a partial contact with a triangle vertex
-- would release a three-vertex set of potential at least thirteen.
private lemma lowDemand (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v) :
    (∀ i ∈ U, R.F.Adj v i) ∧ (R.cDemand v = 1 ∨ R.cDemand v = 3) := by
  classical
  have atSide (i) (hi : i ∈ U) : v ∈ side R S U i := by
    by_contra n
    have eq := (h.lowSides lo vn bad i hi).1
    rw [Finset.erase_eq_of_notMem n] at eq
    have := h.count hi
    have := lo i hi
    omega
  have all (i) (hi : i ∈ U) := (mem_filter.mp (atSide _ hi)).2.symm
  refine ⟨all,?_⟩
  have hu := h.card
  have cv : 1 ≤ R.cDemand v := R.pos_demands v
  have hd := card_filter_le U (R.F.Adj v)
  by_contra! other
  have vd : R.cDemand v = 2 := by omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (U.erase i).card by
    rw [card_erase_of_mem hi]; omega)
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  have ij := h.clique hi hj ji.symm
  obtain ⟨sz,cl⟩ := h.lowSides lo vn bad i hi
  let K := (side R S U i).erase v
  obtain ⟨r,hr,no⟩ : ∃ r ∈ K, ¬R.F.Adj j r := by
    by_contra! every
    have size : 8 ≤ (insert i K).card := by
      rw [card_insert_of_notMem (fun m => (mem_filter.mp (mem_erase.mp m).2).2.ne rfl)]
      exact Nat.le_of_eq (congrArg (· + 1) sz.symm)
    have clique : R.F.IsClique (↑(insert i K) : Set R.FVert) := by
      rw [coe_insert]
      exact cl.insert fun _ m _ => (mem_filter.mp (mem_erase.mp m).2).2
    obtain ⟨x,hx,y,hy,ne,n⟩ := gap R (u := j) size (by
      intro w m
      rcases mem_insert.mp m with e|m
      · rw [e]; exact ij.symm
      exact every _ m)
    exact n (clique hx hy ne)
  obtain ⟨rv,rs⟩ := mem_erase.mp hr
  obtain ⟨rm,rn,ir,qr⟩ := h.inside hi rs
  have jr : j ≠ r := fun e => rn (e ▸ hj)
  have qj := lo j hj
  have qi := lo i hi
  have n := h.large
  have hp := h.tight.top
  obtain ⟨X,xs,B,bx,ib,closed,cost⟩ := pairBound R (by omega) hp
    (fun k hk => (h.q5 _ hk).trans (by decide)) (h.tight.sub hi) (h.tight.sub hj) rm
    (h.units _ hi).1 ij ir jr no (by have := h.q5 _ rm; omega)
  have sub : U.erase j ⊆ B := by
    intro k hk
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    by_cases eq : i = k
    · rwa [← eq]
    exact spread R closed ib (by simp [h.tight.sub hk,kj,show k ≠ r from fun e => rn (e ▸ hk)])
      (h.units _ hk).1 (h.clique hi hk eq)
  have vb : v ∈ B := by
    by_contra nv
    have vm := (h.inside hi (atSide _ hi)).1
    have lt := closed v (by simp [vm,(all j hj).ne,rv.symm]) nv
    have le := mono R sub v
    rw [degIn_card R.F (U.erase j),filter_eq_self.mpr (fun x hx => all _ (mem_erase.mp hx).2),
      card_erase_of_mem hj] at le
    omega
  have vx := bx vb
  have len := card_le_card ((insert_subset vb sub).trans bx)
  rw [card_insert_of_notMem (by simp [vn]),card_erase_of_mem hj] at len
  have jn : j ∉ X := fun m => (mem_sdiff.mp (xs m)).2 (mem_insert_self ..)
  have small : X.card = 3 := by
    have us : U ⊆ insert j X := by
      intro k hk
      by_cases kj : k = j
      · exact mem_insert.mpr (.inl kj)
      exact mem_insert_of_mem (bx (sub (mem_erase.mpr ⟨kj,hk⟩)))
    have lt : (insert j X).card < S.card := by
      apply card_lt_card
      refine ⟨insert_subset (h.tight.sub hj) (xs.trans sdiff_subset),fun e => ?_⟩
      have m := (mem_insert.mp (e rm)).resolve_left jr.symm
      exact (mem_sdiff.mp (xs m)).2 (by simp)
    have deltaJ := delta R (singleton_subset_iff.mpr (mem_insert_self j X))
    rw [one,sum_singleton,card_singleton,sdiff_singleton_eq_erase,erase_insert jn] at deltaJ
    have d := mono R (insert_subset (mem_insert_of_mem vx) us) j
    rw [degIn_card R.F (insert v U),filter_insert,ite_eq_left (all j hj).symm,
      card_insert_of_notMem (by simp [vn]),← degIn_card R.F U,inClique R h.clique hj] at d
    have eq := qeq R (insert j X) j
    rw [show R.cDemand j = 1 from (h.units _ hj).1] at eq
    have := h.tight.strict _ us
    have cs := card_insert_of_notMem jn
    omega
  have demand : (X.card : ℤ) < ∑ w ∈ X, R.cDemand w := by
    have lt := sum_lt_sum (s := X) (f := fun _ => (1 : ℤ)) (g := R.cDemand)
      (fun w _ => R.pos_demands w) ⟨v,vx,by omega⟩
    simpa using lt
  have e := twice_edges_le R.F X
  rw [small] at e demand
  have le : R.piPot X ≤ 12 := by omega
  unfold ProperChargedRestriction.piPot at le
  rw [small] at le
  norm_num at e
  omega

-- The only remaining common neighbor below the demand threshold
-- completes a four-clique of residual units. This forces excess fourteen.
private lemma lowFour (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    (top : R.H ≤ 14) :
    (∀ i ∈ U, R.F.Adj v i) ∧ R.IsCUnit v ∧ R.H = 14 := by
  classical
  obtain ⟨adj,opt⟩ := h.lowDemand lo vn bad
  have vu : R.IsCUnit v := opt.resolve_right (h.noThree lo vn bad adj)
  refine ⟨adj,vu,?_⟩
  by_contra! ne
  have n := h.large.trans (card_le_univ S)
  rw [Fintype.card_coe] at n
  let G := R.F.induce (R.cUnits : Set R.FVert)
  let u : { i : R.FVert // i ∈ R.cUnits } := ⟨v,mem_filter.mpr ⟨mem_univ _,vu⟩⟩
  let C := G.connectedComponentMk u
  let K := insert v U
  have units (i : K) : i.val ∈ R.cUnits := by
    rcases mem_insert.mp i.property with e|m
    · rw [e]; exact u.property
    exact mem_filter.mpr ⟨mem_univ _,(h.units _ m).1⟩
  let f : K → {w : {i : R.FVert // i ∈ R.cUnits} // G.connectedComponentMk w = C} :=
    fun i => ⟨⟨i.val,units i⟩,by
      rcases mem_insert.mp i.property with e|m
      · exact congrArg G.connectedComponentMk (show (⟨i.val,units i⟩ : {i // i ∈ R.cUnits}) = u
          from Subtype.ext e)
      exact ConnectedComponent.sound (show G.Adj ⟨i.val,units i⟩ u from (adj _ m).symm).reachable⟩
  have size := (Nat.card_le_card_of_injective f (by
    intro i j e
    exact Subtype.ext (congrArg (fun w => w.val.val) e))).trans
      ((excess_thirteen_unit_component_le_three M R n (by omega)).1 C)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at size
  unfold K at size
  rw [card_insert_of_notMem vn,h.card] at size
  omega

private lemma lowException (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    {i w} (hi : i ∈ U) (hw : w ∈ (side R S U i).erase v)
    (hc : 3 ≤ R.cDemand w) (hn : ¬ M.IsCenterVert w.val) :
    M.IsDoubleVert w.val ∧ M.load w.val = 0 ∧ R.cDemand w = 3 ∧
      degIn R.F S w = 12 ∧ deg R.F w = 12 ∧ deg M.Y w.val = 12 := by
  have a := (h.lowCharge lo vn bad hi hw).1
  have b := qeq R S w
  have c := mono R (subset_univ S) w
  rw [degIn_univ] at c
  have d : deg R.F w ≤ deg M.Y w.val := by
    change deg (M.Y.induce (R.fVerts : Set M.Vert)) w ≤ _
    rw [deg_induced,degIn_card,deg_card]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  unfold LoadedMinFailure.IsCenterVert LoadedMinFailure.demand at hn
  unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand
  omega

-- Two sides meeting in w give disjoint sets of seven neighbors at w.
private lemma highMultiplicity (h : Triangle R U S) (two : ∀ i ∈ U, q R S i = 2)
    (w : R.FVert) (wm : w ∈ S) :
    7 * (U.filter (R.F.Adj w)).card ≤ degIn R.F S w ∨ w ∈ U := by
  classical
  by_cases m : w ∈ U
  · exact .inr m
  left
  let L := U.filter (R.F.Adj w)
  let K := side R S U
  let N := fun i => insert i ((K i).erase w)
  have mem (i) (hi : i ∈ L) : i ∈ U ∧ R.F.Adj w i := mem_filter.mp hi
  have wk (i) (hi : i ∈ L) : w ∈ K i :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨wm,m⟩,(mem _ hi).2.symm⟩
  have sz (i) (hi : i ∈ L) : (N i).card = 7 := by
    have e := h.count (mem _ hi).1
    rw [two i (mem _ hi).1] at e
    unfold N
    rw [card_insert_of_notMem (fun b => (mem_filter.mp (mem_erase.mp b).2).2.ne rfl),
      card_erase_of_mem (wk i hi)]
    unfold K
    omega
  have dis : Set.PairwiseDisjoint (L : Set R.FVert) N := by
    intro i hi j hj ne
    refine disjoint_left.mpr fun a ai aj => ?_
    rcases mem_insert.mp ai with ei|ai
    · subst a
      rcases mem_insert.mp aj with ej|aj
      · exact ne ej
      exact (h.inside (mem _ hj).1 (mem_erase.mp aj).2).2.1 (mem _ hi).1
    rcases mem_insert.mp aj with ej|aj
    · subst a
      exact (h.inside (mem _ hi).1 (mem_erase.mp ai).2).2.1 (mem _ hj).1
    have b := h.sharedBound (mem _ hi).1 (mem _ hj).1 ne (two _ (mem _ hi).1)
    exact (mem_erase.mp ai).1 (card_le_one.mp b a
      (mem_filter.mpr ⟨(mem_erase.mp ai).2,(mem_filter.mp (mem_erase.mp aj).2).2⟩)
      w (mem_filter.mpr ⟨wk i hi,(mem _ hj).2.symm⟩))
  have sub : L.biUnion N ⊆ S.filter (R.F.Adj w) := by
    intro a ha
    obtain ⟨i,hi,ai⟩ := mem_biUnion.mp ha
    obtain ⟨iu,wi⟩ := mem i hi
    rcases mem_insert.mp ai with ei|ai
    · subst a; exact mem_filter.mpr ⟨h.tight.sub iu,wi⟩
    obtain ⟨aw,ai⟩ := mem_erase.mp ai
    exact mem_filter.mpr ⟨(h.inside iu ai).1,h.highClique iu (two _ iu).ge (wk i hi) ai aw.symm⟩
  have d := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl sz,sum_const,smul_eq_mul,mul_comm] at d
  rw [degIn_card]
  exact d

-- The excess formula counts a contribution of -1 precisely at
-- uncharged residual units. Each side contributes at least twenty,
-- even counting intersections once per incident triangle vertex.
set_option maxHeartbeats 600000 in
private lemma highSize (h : Triangle R U S) (two : ∀ i ∈ U, q R S i = 2) :
    35 ≤ (S.filter (fun w => R.IsCUnit w ∧ q R S w = 0)).card ∧ 56 ≤ S.card := by
  classical
  let P := fun w => R.IsCUnit w ∧ q R S w = 0
  let g := fun w => (2 : ℤ) + if 3 ≤ R.cDemand w then 1 else 0
  let A := S \ U
  let f := fun w => R.cDemand w + (q R S w : ℤ) - 2
  have lower (i) (hi : i ∈ U) :
      (20 : ℤ) ≤ ∑ w ∈ A, if R.F.Adj w i then g w else 0 := by
    have ct := h.count hi
    rw [two i hi] at ct
    have sz : (side R S U i).card = 7 := by omega
    have eq : A.filter (fun w => R.F.Adj w i) = side R S U i := by
      ext w
      simp only [side,A,mem_filter,adj_comm (u := w) (v := i)]
    rw [← sum_filter,eq]
    unfold g
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,sz]
    have := (h.highResidual two hi).1
    omega
  have total : 2 * R.piPot S = ∑ w ∈ S, f w := by
    unfold f
    simp_rw [qeq]
    have ds := sum_degIn R.F S
    rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,
      ← Nat.cast_sum (s := S) (f := degIn R.F S),ds,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    unfold ProperChargedRestriction.piPot
    push_cast
    ring
  have hu := h.card
  have base : ∑ w ∈ U, f w = 3 := by
    have one (w) (hw : w ∈ U) : f w = 1 := by
      unfold f
      rw [two _ hw,show R.cDemand w = 1 from (h.units _ hw).1]
      norm_num
    rw [sum_congr rfl one,sum_const,hu]
    norm_num
  rw [← sum_sdiff h.tight.sub,base] at total
  have per (w) (hw : w ∈ A) :
      (∑ i ∈ U, if R.F.Adj w i then g w else 0) ≤ f w + if P w then 1 else 0 := by
    obtain ⟨wm,wn⟩ := mem_sdiff.mp hw
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have n := (h.highMultiplicity two w wm).resolve_right wn
    have d := qeq R S w
    have pos : 1 ≤ R.cDemand w := R.pos_demands w
    unfold f g
    by_cases m : (U.filter (R.F.Adj w)).card = 0
    · rw [m,Nat.cast_zero,zero_mul]
      unfold P ProperChargedRestriction.IsCUnit
      split_ifs <;> omega
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero m)
    obtain ⟨hi,wi⟩ := mem_filter.mp hi
    have wk : w ∈ side R S U i := mem_filter.mpr ⟨mem_sdiff.mpr ⟨wm,wn⟩,wi.symm⟩
    have qw := (h.inside hi wk).2.2.2
    rw [two i hi] at qw
    have := (h.highResidual two hi).2 _ wk
    change ((U.filter (R.F.Adj w)).card : ℤ) * _ ≤ _
    split_ifs <;> norm_num <;> omega
  have bound := (sum_le_sum lower).trans (by rw [sum_comm]; exact sum_le_sum per :
    (∑ i ∈ U, ∑ w ∈ A, if R.F.Adj w i then g w else 0) ≤
      ∑ w ∈ A, (f w + if P w then 1 else 0))
  rw [sum_const,nsmul_eq_mul,hu,sum_add_distrib,sum_boole] at bound
  change (3:ℤ) * 20 ≤ (∑ w ∈ A, f w) + ((A.filter P).card : ℤ) at bound
  have hp := h.tight.top
  change 2 * R.piPot S = ∑ w ∈ A, f w + 3 at total
  have large : 35 ≤ (A.filter P).card := by omega
  refine ⟨large.trans (card_le_card (filter_subset_filter _ sdiff_subset)),?_⟩
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp hu
  have hi : i ∈ U := by simp [eq]
  have hj : j ∈ U := by simp [eq]
  have hk : k ∈ U := by simp [eq]
  let K := side R S U
  have len (a) (ha : a ∈ U) : (K a).card = 7 := by
    have d := h.count ha
    rw [two _ ha] at d
    unfold K
    omega
  have overlap (a b) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b) : (K a ∩ K b).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (h.sharedBound ha hb ne (two _ ha))
    exact fun w hw => mem_filter.mpr ⟨(mem_inter.mp hw).1,(mem_filter.mp (mem_inter.mp hw).2).2⟩
  have sub (a) (ha : a ∈ U) : K a ⊆ A.filter (fun w => ¬ P w) := by
    intro w hw
    have := (h.inside ha hw).2.2.2
    rw [two _ ha] at this
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,fun e => (by have := e.2; omega)⟩
  have u := card_le_card (union_subset (union_subset (sub i hi) (sub j hj)) (sub k hk))
  have a := card_union_add_card_inter (K i) (K j)
  have b := card_union_add_card_inter (K i ∪ K j) (K k)
  rw [union_inter_distrib_right] at b
  have := card_union_le (K i ∩ K k) (K j ∩ K k)
  have := overlap i j hi hj ij
  have := overlap i k hi hk ik
  have := overlap j k hj hk jk
  have := len _ hi
  have := len _ hj
  have := len _ hk
  have split := card_filter_add_card_filter_not (s := A) P
  have sa : A.card + U.card = S.card := card_sdiff_add_card_eq_card h.tight.sub
  omega

-- If the seven-clique contains too few original centers, three or
-- more entries have the precise charge discrepancy of lowException.
private lemma lowDiscrepancy (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    {i} (hi : i ∈ U)
    (few : (((side R S U i).erase v).filter (fun s => M.IsCenterVert s.val)).card < 4) :
    ∃ B : Finset R.FVert, B.card = 3 ∧
      B ⊆ (side R S U i).erase v ∧ R.F.IsClique (B : Set R.FVert) ∧
      ∀ w ∈ B, M.IsDoubleVert w.val ∧ M.load w.val = 0 ∧ R.cDemand w = 3 ∧
        degIn R.F S w = 12 ∧ deg R.F w = 12 ∧ deg M.Y w.val = 12 := by
  classical
  let K := (side R S U i).erase v
  let P := fun w : R.FVert => M.IsCenterVert w.val
  let T := K.filter (fun w => 3 ≤ R.cDemand w)
  have six : 6 ≤ T.card := h.lowResidual lo vn bad hi
  have ex : 3 ≤ (T.filter fun w => ¬ P w).card := by
    have small : (T.filter P).card < 4 :=
      lt_of_le_of_lt (card_le_card (filter_subset_filter P (filter_subset ..))) few
    have := card_filter_add_card_filter_not (s := T) P
    omega
  obtain ⟨B,sub,cb⟩ := exists_subset_card_eq ex
  have bk : B ⊆ K := sub.trans ((filter_subset ..).trans (filter_subset ..))
  have data (w) (hw : w ∈ B) := h.lowException lo vn bad hi (bk hw)
    (mem_filter.mp (mem_filter.mp (sub hw)).1).2 (mem_filter.mp (sub hw)).2
  obtain ⟨_,cl⟩ := h.lowSides lo vn bad i hi
  exact ⟨B,cb,bk,fun _ a _ b n => cl (bk a) (bk b) n,data⟩

private lemma lowObstruction (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    {i} (hi : i ∈ U)
    (few : (((side R S U i).erase v).filter (fun s => M.IsCenterVert s.val)).card < 4) :
    ¬ M.IsUnitVert i.val ∧ ∃ B : Finset R.FVert, B.card = 3 ∧
      B ⊆ (side R S U i).erase v ∧ R.F.IsClique (B : Set R.FVert) ∧
      ∀ w ∈ B, M.IsDoubleVert w.val ∧ M.load w.val = 0 ∧ R.cDemand w = 3 ∧
        degIn R.F S w = 12 ∧ deg R.F w = 12 ∧ deg M.Y w.val = 12 := by
  classical
  let K := (side R S U i).erase v
  let P := fun w : R.FVert => M.IsCenterVert w.val
  obtain ⟨B,cb,bk,clb,data⟩ := h.lowDiscrepancy lo vn bad hi few
  obtain ⟨size,cl⟩ := h.lowSides lo vn bad i hi
  refine ⟨?_,B,cb,bk,clb,data⟩
  intro iu
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < B.card by omega)
  have wd := (data w hw).1
  have edge (a) (ha : a ∈ K) : M.Y.Adj i.val a.val := (h.inside hi (mem_erase.mp ha).2).2.2.1
  let L := K.filter fun a => ¬ P a
  have dbl (a) (ha : a ∈ L) : M.IsDoubleVert a.val := by
    obtain ⟨ak,an⟩ := mem_filter.mp ha
    by_cases e : a = w
    · exact e.symm ▸ wd
    have nu : ¬M.IsUnitVert a.val := fun au =>
      ((short_clique_boundary M).2 _ _ iu au (edge a ak)).1 _ wd ⟨edge _ (bk hw),cl ak (bk hw) e⟩
    have := ((bounds M).2.2 a.val).1
    unfold P LoadedMinFailure.IsCenterVert at an
    unfold LoadedMinFailure.IsUnitVert at nu
    unfold LoadedMinFailure.IsDoubleVert
    omega
  let f : R.F ↪g M.Y := Embedding.induce _
  have le : (L.map f.toEmbedding).card ≤ 3 := by
    apply unit_double_neighbors_clique_le_three M _ iu
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      exact ⟨dbl _ ha,edge _ (mem_filter.mp ha).1⟩
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact f.map_rel_iff.mpr (cl (mem_filter.mp ha).1 (mem_filter.mp hb).1
      (fun e => ne (congrArg _ e)))
  rw [card_map] at le
  have total : (K.filter P).card + L.card = K.card := card_filter_add_card_filter_not P
  change (K.filter P).card < 4 at few
  change K.card = 7 at size
  omega

-- In the exceptional charge-one case the exterior neighborhood has
-- size eight, with v isolated. This determines the entire seven-clique.
private lemma fullLowSide (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {i} (hi : i ∈ U) : side R S U i = side R univ U i := by
  classical
  have sub : side R S U i ⊆ side R univ U i := by
    intro w hw
    obtain ⟨_,n,e,_⟩ := h.inside hi hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,n⟩,e⟩
  apply eq_of_subset_of_card_le sub
  have card := sideSize R (subset_univ U) (h.units i hi).1
  rw [inClique R h.clique hi,h.card,show q R univ i = R.charge i by
    simp only [q,degIn_univ,Nat.add_sub_cancel]] at card
  have := h.count hi
  have := h.lowerQ hi
  have := lo _ hi
  omega

-- A second mark in the same seven-clique keeps w in the
-- restriction after releasing the triangle.
private lemma lowMin (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    {i w} (hi : i ∈ U) (hw : w ∈ (side R univ U i).erase v) :
    2 ≤ R.cDemand w := by
  classical
  rw [← h.fullLowSide lo hi] at hw
  let K := (side R S U i).erase v
  have sz : K.card = 7 := (h.lowSides lo vn bad i hi).1
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (K.erase w).card by
    rw [card_erase_of_mem hw,sz]; decide)
  obtain ⟨rw,hr⟩ := mem_erase.mp hr
  have vm : v ∈ side R S U i := by
    by_contra a
    have := h.count hi
    have := lo _ hi
    unfold K at sz
    rw [erase_eq_of_notMem a] at sz
    omega
  have c := (h.nonedge hi vm (mem_erase.mp hr).2 (mem_erase.mp hr).1.symm
    (h.lowCharge lo vn bad hi hr).2.1).2
  obtain ⟨wv,hw⟩ := mem_erase.mp hw
  obtain ⟨wm,wn,iw,_⟩ := h.inside hi hw
  have := c w (by simp [wm,wv,rw.symm]) wn
  have := touch R hi iw.symm
  omega

-- Omit each of the four units in turn. Below order 56 none of the
-- resulting triangles can have adjusted charge two.
private lemma rotateFour {L : Finset R.FVert} (sz : L.card = 4)
    (unit : ∀ i ∈ L, R.IsCUnit i ∧ 1 ≤ R.charge i)
    (cl : R.F.IsClique (L : Set R.FVert))
    (sep : ∀ v ∈ L, ∀ w ∉ L, (∀ i ∈ L.erase v, R.F.Adj w i) → 2 ≤ R.cDemand w)
    (top : R.H ≤ 14) (n : 9 ≤ R.fVerts.card) (small : R.fVerts.card < 56)
    {i v} (hi : i ∈ L) (hv : v ∈ L) (ne : i ≠ v) :
    let K := side R univ L i
    K.card = 7 ∧ 6 ≤ (K.filter (fun w => 3 ≤ R.cDemand w)).card ∧
      ∀ w ∈ K, ¬ R.F.Adj v w ∧ 2 ≤ R.cDemand w ∧ 1 ≤ R.charge w := by
  classical
  let A := L.erase v
  have ca : A.card = 3 := by unfold A; rw [card_erase_of_mem hv,sz]
  have ai : i ∈ A := mem_erase.mpr ⟨ne,hi⟩
  have sub : A ⊆ L := erase_subset ..
  obtain ⟨X,t⟩ := minimal R (U := A) (by omega) top
  have few : Nat.card {w : R.FVert // w ∉ A ∧ R.IsCUnit w ∧ ∀ j ∈ A, R.F.Adj w j} ≤ 2 := by
    have uniq (w : R.FVert) (p : w ∉ A ∧ R.IsCUnit w ∧ ∀ j ∈ A, R.F.Adj w j) : w = v := by
      by_contra ne
      have := sep v hv w (fun wl => p.1 (mem_erase.mpr ⟨ne,wl⟩)) p.2.2
      have : R.cDemand w = 1 := p.2.1
      omega
    rw [Nat.card_eq_fintype_card]
    exact le_trans (Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun a b => Subtype.ext ((uniq _ a.property).trans (uniq _ b.property).symm)⟩) (by decide)
  have h : Triangle R A X :=
    ⟨t,ca,fun j hj => unit j (sub hj),fun _ a _ b => cl (sub a) (sub b),few⟩
  have lo (j) (hj : j ∈ A) : q R X j = 1 := by
    by_contra no
    have two (k) (hk : k ∈ A) : q R X k = 2 := by
      rw [h.equal hk hj]
      have := h.q2 hj
      have := h.lowerQ hj
      omega
    have le := (h.highSize two).2.trans (card_le_univ X)
    rw [Fintype.card_coe] at le
    omega
  have bad : ¬ 1 + ((A.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v := by
    have := card_pos.mpr (show (A.filter (R.F.Adj v)).Nonempty from
      ⟨i,mem_filter.mpr ⟨ai,cl hv hi ne.symm⟩⟩)
    have : R.cDemand v = 1 := (unit _ hv).1
    omega
  have vn : v ∉ A := notMem_erase _ _
  have eq : side R univ L i = (side R univ A i).erase v := by
    ext w
    simp only [side,A,mem_filter,mem_sdiff,mem_erase,mem_univ]
    by_cases wv : w = v
    · subst w; simp [hv]
    simp [wv]
  dsimp only
  rw [eq,← h.fullLowSide lo ai]
  refine ⟨(h.lowSides lo vn bad i ai).1,h.lowResidual lo vn bad ai,?_⟩
  intro w hw
  have no := (h.lowCharge lo vn bad ai hw).2.1
  have d := h.lowMin lo vn bad ai (w := w) (by rwa [← h.fullLowSide lo ai])
  obtain ⟨_,wn,iw,_⟩ := h.inside ai (mem_erase.mp hw).2
  have cmp := compareQ R (S := univ) (by rw [size]; omega) (by rwa [total])
    (by
      intro a _
      have := floor12 R (show 3 ≤ (univ.erase a).card by
        rw [card_erase_of_mem (mem_univ _),size]; omega)
      rw [erase R _ _ (mem_univ _),total] at this
      omega)
    (mem_univ i) (mem_univ v) (mem_univ w)
    (unit _ hi).1 (unit _ hv).1 (cl hi hv ne) iw (mem_erase.mp hw).1.symm
  simp only [q,degIn_univ,Nat.add_sub_cancel] at cmp
  exact ⟨no,d,(unit _ hi).2.trans cmp⟩

private lemma fourSize {L : Finset R.FVert} (sz : L.card = 4)
    (unit : ∀ i ∈ L, R.IsCUnit i ∧ 1 ≤ R.charge i)
    (cl : R.F.IsClique (L : Set R.FVert))
    (sep : ∀ v ∈ L, ∀ w ∉ L, (∀ i ∈ L.erase v, R.F.Adj w i) → 2 ≤ R.cDemand w)
    (top : R.H ≤ 14) (n : 9 ≤ R.fVerts.card) : 56 ≤ R.fVerts.card := by
  classical
  by_contra! small
  let K := side R univ L
  let f := fun w => R.cDemand w + (R.charge w : ℤ) - 1
  have dis : Set.PairwiseDisjoint (L : Set R.FVert) K := by
    intro i hi j hj ij
    exact disjoint_left.mpr fun w wi wj =>
      ((rotateFour sz unit cl sep top n small hi hj ij).2.2 w wi).1 (mem_filter.mp wj).2
  have each (i) (hi : i ∈ L) : (20:ℤ) ≤ ∑ w ∈ K i, f w := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (L.erase i).card by
      rw [card_erase_of_mem hi,sz]; decide)
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    obtain ⟨c,m,b⟩ := rotateFour sz unit cl sep top n small hi hj ji.symm
    let g := fun w => (2:ℤ) + if 3 ≤ R.cDemand w then 1 else 0
    apply le_trans (b := ∑ w ∈ K i, g w)
    · unfold g K
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,c]
      omega
    apply sum_le_sum
    intro w hw
    have := (b w hw).2
    unfold f g
    split <;> omega
  have sides : L.biUnion K ⊆ univ \ L := by
    intro w hw
    obtain ⟨i,_,wi⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp wi).1
  have se := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,sz,← sum_biUnion dis] at se
  have all := se.trans (sum_le_sum_of_subset_of_nonneg sides (by
    intro w _ _
    have : 1 ≤ R.cDemand w := R.pos_demands w
    unfold f
    omega))
  have base : (4:ℤ) ≤ ∑ w ∈ L, f w := by
    calc
      _ = ∑ _w ∈ L, (1:ℤ) := by simp [sz]
      _ ≤ _ := by
        apply sum_le_sum
        intro w hw
        have : R.cDemand w = 1 := (unit _ hw).1
        have := (unit _ hw).2
        unfold f
        omega
  have totalF : ∑ w, f w = 2 * R.H + R.fVerts.card := by
    have ds := sum_degIn R.F univ
    simp only [degIn_univ] at ds
    unfold f ProperChargedRestriction.cDemand
    rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,
      ← Nat.cast_sum (s := univ) (f := deg R.F),ds,sum_const,sum_const,size,
      ← total,ProperChargedRestriction.piPot,size]
    simp only [ProperChargedRestriction.cDemand,sum_sub_distrib,sum_add_distrib,sum_const,
      size,← Nat.cast_sum (s := univ) (f := deg R.F),ds]
    push_cast
    ring
  rw [← sum_sdiff (subset_univ L)] at totalF
  omega

private lemma lowSize (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    (adj : ∀ i ∈ U, R.F.Adj v i) (vu : R.IsCUnit v) : 56 ≤ S.card := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp (h.card.symm ▸ (by decide : 0 < 3) : 0 < U.card)
  have vm : v ∈ S := by
    have m : v ∈ side R univ U i :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,vn⟩,(adj _ hi).symm⟩
    rw [← h.fullLowSide lo hi] at m
    exact (h.inside hi m).1
  obtain ⟨T,e,ct,ht,p,onto⟩ := h.restrictTo
  let A := insert v U
  let L := univ.filter (fun w => e w ∈ A)
  have mem (w) : w ∈ L ↔ e w ∈ A := by simp [L]
  have cover (w) (hw : w ∈ A) : ∃ j ∈ L, e j = w := by
    obtain ⟨j,rfl⟩ := onto w (insert_subset vm h.tight.sub hw)
    exact ⟨j,(mem _).mpr hw,rfl⟩
  have len : L.card = A.card := card_bij (fun j _ => e j)
    (fun j hj => (mem _).mp hj) (fun _ _ _ _ eq => e.injective eq) (by
      intro w hw
      obtain ⟨j,hj,eq⟩ := cover w hw
      exact ⟨j,hj,eq⟩)
  unfold A at len
  rw [card_insert_of_notMem vn,h.card] at len
  have c : R.F.IsClique (A : Set R.FVert) := by
    rw [show (A : Set R.FVert) = insert v (U : Set R.FVert) from coe_insert ..]
    exact h.clique.insert fun w hw _ => adj w hw
  rw [← ct]
  refine fourSize len ?_ ?_ ?_ (ht.trans_le h.tight.top) (ct.symm ▸ h.large)
  · intro w hw
    rw [ProperChargedRestriction.IsCUnit,(p w).2.2.2,(p w).2.2.1]
    rcases mem_insert.mp ((mem _).mp hw) with eq|a
    · rw [eq]
      exact ⟨vu,(lo i hi).symm.trans_le (h.compare hi vm (adj i hi).symm)⟩
    exact ⟨(h.units _ a).1,(lo _ a).ge⟩
  · exact fun x hx y hy ne => e.map_rel_iff.mp
      (c ((mem _).mp hx) ((mem _).mp hy) (fun eq => ne (e.injective eq)))
  intro x hx w wn near
  have out := mt (mem w).mpr wn
  obtain ⟨wv,wu⟩ := not_or.mp (mt mem_insert.mpr out)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (U.erase (e x)).card by
    by_cases m : e x ∈ U
    · rw [card_erase_of_mem m,h.card]; decide
    · rw [erase_eq_of_notMem m,h.card]; decide)
  obtain ⟨jx,hj⟩ := mem_erase.mp hj
  obtain ⟨y,hy,ey⟩ := cover j (mem_insert_of_mem hj)
  have edge := e.map_rel_iff.mpr (near y (mem_erase.mpr ⟨fun eq => jx (ey.symm.trans (congrArg _ eq)),hy⟩))
  rw [ey] at edge
  rw [(p w).2.2.2]
  exact h.lowMin lo vn bad hj (mem_erase.mpr ⟨wv,mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,wu⟩,edge.symm⟩⟩)

private lemma uniqueLowList (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v)
    {i} (hi : i ∈ U) (L : Finset R.FVert)
    (sz : L.card = 7) (cl : R.F.IsClique (L : Set R.FVert))
    (ext : ∀ w ∈ L, w ∉ U ∧ R.F.Adj i w) :
    L = (side R S U i).erase v := by
  classical
  have eq := h.fullLowSide lo hi
  have incl : L ⊆ side R S U i := by
    rw [eq]
    intro w hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(ext _ hw).1⟩,(ext _ hw).2⟩
  have nv : v ∉ L := by
    intro m
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (L.erase v).card by
      rw [card_erase_of_mem m,sz]; decide)
    obtain ⟨ne,mw⟩ := mem_erase.mp hw
    exact (h.lowCharge lo vn bad hi (mem_erase.mpr ⟨ne,incl mw⟩)).2.1 (cl m mw ne.symm)
  apply eq_of_subset_of_card_le _ (by rw [(h.lowSides lo vn bad i hi).1,sz])
  exact fun w hw => mem_erase.mpr ⟨fun e => nv (e ▸ hw),incl hw⟩

-- The exact conclusion, without any assumptions on the triangle.
private def Lists (R : ProperChargedRestriction M) (U : Finset R.FVert)
    (v : R.FVert) : Prop :=
    ((∀ i ∈ U, R.charge i = 1) ∧
      1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v) ∨
    (∃ S' : R.FVert → Finset R.FVert,
      (∀ i ∈ U, (S' i).card = 7 ∧ R.F.IsClique ((S' i) : Set R.FVert) ∧
        (∀ s ∈ S' i, s ∉ U ∧ R.F.Adj i s) ∧
        4 ≤ ((S' i).filter (fun s => M.IsCenterVert s.1)).card) ∧
      ((∀ i ∈ U, v ∉ S' i ∧ ¬ M.IsCenterVert v.1 → True) ∧
       ((∃ i ∈ U, v ∈ S' i ∧ M.IsCenterVert v.1) →
         ((∀ i ∈ U, R.F.Adj v i) ∧ 3 ≤ R.cDemand v))))

-- This is a necessary condition even if different lists may be
-- chosen for different v and the initial charges were all one.
private lemma highObstruction (h : Triangle R U S) (two : ∀ i ∈ U, q R S i = 2) :
    ∃ T : ProperChargedRestriction M, ∃ W : Finset T.FVert,
      56 ≤ T.fVerts.card ∧ T.H ≤ 14 ∧ W.card = 3 ∧
      (∀ j ∈ W, T.IsCUnit j ∧ T.charge j = 2) ∧ T.F.IsClique (W : Set T.FVert) ∧
      Nat.card { w : T.FVert // w ∉ W ∧ T.IsCUnit w ∧ ∀ j ∈ W, T.F.Adj w j } ≤ 2 ∧
      ∃ v ∉ W, ¬ Lists T W v := by
  obtain ⟨T,W,X,_,ct,ht,t,hq,_⟩ := h.highRestriction two
  obtain ⟨v,vn,n⟩ := t.forcedContact hq
  refine ⟨T,W,ct.symm ▸ (h.highSize two).2,ht,t.card,
    fun j hj => ⟨(t.units j hj).1,hq j hj⟩,t.clique,t.few,v,vn,?_⟩
  rintro (first|⟨L,prop,_,imp⟩)
  · exact n (.inl first.1)
  apply n
  exact .inr ⟨L,fun j hj =>
    ⟨(prop j hj).1,(prop j hj).2.2⟩,fun e => (imp e).1⟩

private lemma lowIff (h : Triangle R U S) (lo : ∀ i ∈ U, q R S i = 1)
    {v} (vn : v ∉ U) (bad : ¬ 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v) :
    Lists R U v ↔ ∀ i ∈ U,
      4 ≤ (((side R S U i).erase v).filter (fun w => M.IsCenterVert w.val)).card := by
  classical
  constructor
  · rintro (first|⟨L,prop,_⟩)
    · exact (bad first.2).elim
    intro i hi
    obtain ⟨sz,cl,ext,num⟩ := prop i hi
    rw [h.uniqueLowList lo vn bad hi _ sz cl ext] at num
    exact num
  intro num
  refine .inr ⟨fun i => (side R S U i).erase v,?_,fun _ _ _ => trivial,?_⟩
  · intro i hi
    obtain ⟨sz,cl⟩ := h.lowSides lo vn bad i hi
    refine ⟨sz,cl,?_,num i hi⟩
    intro s hm
    obtain ⟨_,n,e,_⟩ := h.inside hi (mem_erase.mp hm).2
    exact ⟨n,e⟩
  · rintro ⟨i,_,m,_⟩
    exact (notMem_erase _ _ m).elim

-- In fact the first disjunct alone holds for every choice of v
-- when the restriction has fewer than 56 vertices.
private lemma smallOrder (h : Triangle R U S) (top : R.H ≤ 14) (small : R.fVerts.card < 56)
    {v} (vn : v ∉ U) :
    (∀ i ∈ U, R.charge i = 1) ∧
      1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v := by
  have lt := (card_le_univ S).trans_lt ((Fintype.card_coe _).trans_lt small)
  have lo (j) (hj : j ∈ U) : q R S j = 1 := by
    by_contra no
    apply lt.not_ge
    apply And.right (h.highSize ?_)
    intro k hk
    rw [h.equal hk hj]
    have := h.q2 hj
    have := h.lowerQ hj
    omega
  refine ⟨fun i hi => ?_,?_⟩
  · have := lo i hi
    have := h.lowerQ hi
    omega
  by_contra bad
  obtain ⟨common,unit,_⟩ := h.lowFour lo vn bad top
  exact lt.not_ge (h.lowSize lo vn bad common unit)

-- State the remaining alternatives directly in the original restriction,
-- without referring to a choice of a minimal extension or of any lists.
private def Exceptional (R : ProperChargedRestriction M) (U : Finset R.FVert) : Prop :=
  (56 ≤ R.fVerts.card ∧ ∀ i ∈ U, R.charge i = 2) ∨
  ((∀ i ∈ U, R.charge i = 1) ∧ ∃ v ∉ U,
    (∀ i ∈ U, R.F.Adj v i) ∧ (R.cDemand v = 1 ∨ R.cDemand v = 3) ∧
    ∃ i ∈ U, let K := (side R univ U i).erase v
             K.card = 7 ∧ R.F.IsClique (K : Set R.FVert) ∧
             (∀ w ∈ K, ¬ R.F.Adj v w) ∧
             (K.filter (fun w => M.IsCenterVert w.val)).card < 4 ∧
             ∃ B ⊆ K, B.card = 3 ∧ ∀ w ∈ B, M.IsDoubleVert w.val ∧
               M.load w.val = 0 ∧ R.cDemand w = 3 ∧ deg R.F w = 12 ∧ deg M.Y w.val = 12)

private def ForTriangles (M : LoadedMinFailure D)
    (P : ∀ R : ProperChargedRestriction M, Finset R.FVert → Prop) : Prop :=
  ∀ (R : ProperChargedRestriction M) (U : Finset R.FVert),
    9 ≤ R.fVerts.card → R.H ≤ 14 → U.card = 3 →
    (∀ i ∈ U, R.IsCUnit i ∧ 1 ≤ R.charge i) → R.F.IsClique (U : Set R.FVert) →
    Nat.card { w : R.FVert // w ∉ U ∧ R.IsCUnit w ∧ ∀ i ∈ U, R.F.Adj w i } ≤ 2 → P R U

private lemma criterion (M : LoadedMinFailure D) :
    ForTriangles M (fun R U => ∀ v ∉ U, Lists R U v) ↔
    ForTriangles M (fun R U => ¬ Exceptional R U) := by
  classical
  constructor
  · intro given R U n top sz units cl few exc
    have ok := given R U n top sz units cl few
    obtain ⟨S,t⟩ := minimal R (U := U) (by omega) top
    have h : Triangle R U S := ⟨t,sz,units,cl,few⟩
    rcases exc with ⟨_,two⟩|⟨_,v,vn,common,cv,i,hi,m⟩
    · obtain ⟨v,vn,no⟩ := h.forcedContact two
      apply no
      rcases ok v vn with left|⟨L,p,_,imp⟩
      · exact .inl left.1
      exact .inr ⟨L,fun j hj => ⟨(p j hj).1,(p j hj).2.2⟩,fun e => (imp e).1⟩
    rcases ok v vn with left|⟨L,p,_⟩
    · have le := left.2
      rw [filter_eq_self.mpr common,sz] at le
      omega
    obtain ⟨len,lc,adj,num⟩ := p i hi
    obtain ⟨k,_,isolated,small,_⟩ := m
    have sub : L i ⊆ side R univ U i := by
      intro w hw
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(adj w hw).1⟩,(adj w hw).2⟩
    have nv : v ∉ L i := by
      intro mv
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((L i).erase v).card by
        rw [card_erase_of_mem mv,len]; decide)
      obtain ⟨ne,wm⟩ := mem_erase.mp hw
      exact isolated w (mem_erase.mpr ⟨ne,sub wm⟩) (lc mv wm ne.symm)
    have eq : L i = (side R univ U i).erase v :=
      eq_of_subset_of_card_le (fun w hw => mem_erase.mpr ⟨fun e => nv (e ▸ hw),sub hw⟩)
        (by rw [k,len])
    rw [eq] at num
    exact small.not_ge num
  intro none R U n top sz units cl few v vn
  obtain ⟨S,t⟩ := minimal R (U := U) (by omega) top
  have h : Triangle R U S := ⟨t,sz,units,cl,few⟩
  by_cases lo : ∀ i ∈ U, q R S i = 1
  · have one (i) (hi : i ∈ U) : R.charge i = 1 := by
      have := lo i hi
      have := h.lowerQ hi
      omega
    by_cases bad : 1 + ((U.filter (R.F.Adj v)).card : ℤ) ≤ R.cDemand v
    · exact .inl ⟨one,bad⟩
    apply (h.lowIff lo vn bad).mpr
    intro i hi
    by_contra! small
    apply none R U n top sz units cl few
    obtain ⟨common,cv⟩ := h.lowDemand lo vn bad
    refine .inr ⟨one,v,vn,common,cv,i,hi,?_⟩
    rw [← h.fullLowSide lo hi]
    obtain ⟨k,c⟩ := h.lowSides lo vn bad i hi
    obtain ⟨B,cb,sb,_,data⟩ := h.lowDiscrepancy lo vn bad hi small
    refine ⟨k,c,fun w hw => (h.lowCharge lo vn bad hi hw).2.1,small,B,sb,cb,?_⟩
    intro w hw
    obtain ⟨dw,lw,cw,_,rest⟩ := data w hw
    exact ⟨dw,lw,cw,rest⟩
  push Not at lo
  obtain ⟨i,hi,ne⟩ := lo
  have two (j) (hj : j ∈ U) : q R S j = 2 := by
    rw [h.equal hj hi]
    have := h.q2 hi
    have := h.lowerQ hi
    omega
  obtain ⟨T,W,ct,ht,cw,uw,tw,fw,_⟩ := h.highObstruction two
  exact (none T W (by omega) ht cw (fun j hj => ⟨(uw j hj).1,by rw [(uw j hj).2]; decide⟩)
    tw fw (.inl ⟨ct,fun j hj => (uw j hj).2⟩)).elim

end Triangle
end
end Floor
end TripleMarks

/-- **Lemma: Positively Charged Residual Unit Triangle
    Four-Center List Dichotomy at Order $\ge 9$, Excess $\le 14$.** -/
theorem s5a_excess14_triangle_four_centers {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M)
    (hCard : 9 ≤ R.fVerts.card) (hH : R.H ≤ 14)
    (hCharge : ∀ w : R.FVert, R.charge w + deg R.F w ≤ M.load w.1 + deg M.Y w.1)
    (U : Finset R.FVert) (hU : U.card = 3)
    (hUnits : ∀ i ∈ U, R.IsCUnit i ∧ 1 ≤ R.charge i)
    (hTri : R.F.IsClique (U : Set R.FVert))
    (hCompUnits : Nat.card { v : R.FVert // v ∉ U ∧ R.IsCUnit v ∧ ∀ i ∈ U, R.F.Adj v i } ≤ 2)
    (vStar : R.FVert) (hvStar : vStar ∉ U) :
    ((∀ i ∈ U, R.charge i = 1) ∧
      1 + ((U.filter (R.F.Adj vStar)).card : ℤ) ≤ R.cDemand vStar) ∨
    (∃ S' T' : R.FVert → Finset R.FVert,
      (∀ i ∈ U, (S' i).card = 7 ∧ R.F.IsClique ((S' i) : Set R.FVert) ∧
        (∀ s ∈ S' i, s ∉ U ∧ R.F.Adj i s) ∧
        T' i ⊆ S' i ∧ (T' i).card = 4 ∧ (∀ s ∈ T' i, M.IsCenterVert s.1)) ∧
      ((∀ i ∈ U, vStar ∉ T' i) ∨
       ((∀ i ∈ U, R.F.Adj vStar i) ∧ 3 ≤ R.cDemand vStar))) := by
  classical
  rcases TripleMarks.Floor.Triangle.selectedContacts (R := R) (U := U)
      hCard hH hU hUnits hTri hCompUnits hCharge hvStar with h1 | h2
  · exact .inl h1
  · right
    let S' : R.FVert → Finset R.FVert := fun i =>
      if hi : i ∈ U then (h2 i hi).choose else ∅
    let T' : R.FVert → Finset R.FVert := fun i =>
      if hi : i ∈ U then (h2 i hi).choose_spec.choose else ∅
    refine ⟨S', T', ?_, .inl ?_⟩
    · intro i hi
      have hs := (h2 i hi).choose_spec.choose_spec
      simp only [S', T', hi, ↓reduceDIte]
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2⟩
    · intro i hi
      have hs := (h2 i hi).choose_spec.choose_spec
      simp only [T', hi, ↓reduceDIte]
      exact hs.2.2.2.2.2.1

/-- **Lemma: Locally Minimal Split Closed
    Three-Center Owners Have $p_x \in \{0, 1\}$ and Full Schedule Coverage.** -/
theorem split_closed_triples_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (hxClosed : C.IsClosedUnit x) (hxIso : M.IsIsolatedUnit x)
    (hThree : (M.centers.filter (M.Y.Adj x)).card = 3)
    (hSplit : ∀ ℓ : Fin 2, ∃ z ∈ M.centers, (C.layerGraph ℓ).Adj x z)
    (hMin : ∀ s : M.Vert, M.Y.Adj x s → M.load x ≤ M.load s) :
    (M.load x = 0 ∨ M.load x = 1) ∧
    ∀ S : AllocationSchedule C, S.IsMasterTableSchedule →
      ∃ S' : AllocationSchedule C, S'.CoversUnit x := by
  constructor
  · by_contra! hn
    exact TripleMarks.closed C ⟨hxIso,hThree,by omega,hMin⟩ hxClosed.2.1 hSplit
  · exact fun S _ => TripleMarks.cover C S hxClosed.1 hThree

/-- **Lemma: Coverage of
    All Mated and Isolated Open Three-Center Units Without Optional Break or Rim Supplements.** -/
theorem open_triples_no_optional_breaks_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (hxOpen : C.IsOpenUnit x) (hxNotJ : x ∉ C.setJ)
    (hThree : (M.centers.filter (M.Y.Adj x)).card = 3) :
    -- If x is isolated with p_x >= 2 and locally minimal load fails, x has an unloaded 3-cycle
    -- link (z, a, b) or lower-load opposite triangle; in all cases zero optional breaks outside
    -- setJ and zero unbooked rim thirds outside hUnits suffice to cover delta_x = 1:
    (M.IsMatedUnit x → M.load x ≤ 1) ∧
    (M.IsIsolatedUnit x → 2 ≤ M.load x → (∀ s : M.Vert, M.Y.Adj x s → M.load x ≤ M.load s) →
      M.load x = 2) ∧
    ∃ S : AllocationSchedule C,
      S.IsMasterTableSchedule ∧ S.CoversUnit x := by
  constructor
  · rintro ⟨hx,y,hy,xy⟩
    exact ((unit_edge_loads_le_one M).1 x y hx hy xy).1
  constructor
  · exact fun hi hg hm => TripleMarks.no_three C ⟨hi,hThree,hg,hm⟩ (by rw [hxOpen.2.1])
  exact TripleMarks.schedule C x hxOpen hxNotJ hThree

end EarthMoon
