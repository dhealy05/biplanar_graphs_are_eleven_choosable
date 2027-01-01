import EarthMoon.Allocation.Base
import EarthMoon.Local.DoubleLinks
import EarthMoon.Local.ExcessTwelveThirteen
import EarthMoon.Local.LowerNeighbor
import EarthMoon.Local.LeafAndPath

/-!
# Mated Closed Triples and Opposite Double-Triangle Coverage

Main declarations:
- `EarthMoon.closed_triple_mated_coverage`
- `EarthMoon.marked_opposite_triangle_coverage`
- `EarthMoon.lower_opposite_triangle_coverage`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

/-- Predicate that `K ⊆ N_Y(x) ∩ W` forms a complete `3`-cycle link of `x` in layer `ℓ`. -/
def IsFullDoubleTriangleLink {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (ℓ : Fin 2) (K : Finset M.Vert) : Prop :=
  K.card = 3 ∧
  (∀ w : M.Vert, (C.layerGraph ℓ).Adj x w ↔ w ∈ K) ∧
  (∀ w ∈ K, M.IsDoubleVert w ∧ deg (C.origLink ℓ x) w = 2) ∧
  M.Y.IsClique (K : Set M.Vert)

-- The closed case uses the unloaded branch of the coverage statement.
-- For a positive opposite triangle, marking a member would force its load
-- to be one. Exempting a common center of two other marks forces it to be two.

-- Local versions of the induced-copy and deletion arguments from DoubleComponents.
-- Here we retain the minimal failed restriction as well as the violating set.
open Finset MvPolynomial

section
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

omit [Fintype V] in
private theorem orientation_exists (G : SimpleGraph V) : Nonempty (EdgeOrientation G) := by
  have h : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨⟨(u,v), he⟩, rfl⟩
  exact ⟨⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩⟩

private theorem fail_iso (f : G ≃g H) {a : V → ℕ} {b : W → ℕ}
    (h : GraphCapFails H b) (he : ∀ v, b (f v) = a v) : GraphCapFails G a := by
  intro ω α ha
  let ω' : EdgeOrientation H :=
    { chooseDart := fun e => f.toHom.mapDart (ω.chooseDart (f.mapEdgeSet.symm e))
      edge_eq := by
        intro e
        change Sym2.map f (ω.chooseDart _).edge = _
        rw [ω.edge_eq]
        exact congrArg Subtype.val (f.mapEdgeSet.apply_symm_apply e) }
  have eq : rename f (graphPolynomial G ω) = graphPolynomial H ω' := by
    unfold graphPolynomial
    rw [map_prod]
    refine Fintype.prod_equiv f.mapEdgeSet _ _ ?_
    intro e
    simp only [map_sub, rename_X, ω', Equiv.symm_apply_apply]
    rfl
  rw [← coeff_rename_mapDomain _ f.injective, eq]
  apply h
  intro w
  obtain ⟨v, rfl⟩ := f.surjective w
  rw [Finsupp.mapDomain_apply_of_injective f.injective, he]
  exact ha v

private theorem survive_of_not_fail {a : V → ℕ} (h : ¬GraphCapFails G a) :
    GraphCapSurvivesInt G (fun v => (a v : ℤ)) := by
  unfold GraphCapFails CapFails at h
  push Not at h
  obtain ⟨ω, α, ha, hc⟩ := h
  refine ⟨fun v => by simp, fun ω' => ⟨α, fun v => Int.ofNat_le.mpr (ha v), ?_⟩⟩
  obtain ⟨ε, hε, eq⟩ := capFails_iff_coeff_zero.1 G ω ω'
  rcases hε with rfl | rfl <;> simp [eq, hc]

private theorem edges_image [DecidableEq W] (f : V ↪ W)
    (hf : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) (Z : Finset V) :
    inducedEdges H (Z.image f) = inducedEdges G Z := by
  let e : (G.induce (Z : Set V)) ≃g H.induce (↑(Z.image f) : Set W) :=
    { toEquiv := Equiv.ofBijective
        (fun x : ↥Z => (⟨f x.1, mem_image_of_mem _ x.2⟩ : ↥(Z.image f))) (by
          constructor
          · intro x y h
            exact Subtype.ext (f.injective (congrArg Subtype.val h))
          · rintro ⟨y, hy⟩
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
            exact ⟨⟨x,hx⟩,rfl⟩)
      map_rel_iff' := by intro x y; exact hf x.1 y.1 }
  exact (Nat.card_congr e.mapEdgeSet).symm

-- Flatten an induced copy back to a finset of the original vertices.
private theorem realize (f : W ↪ V) (hf : ∀ x y, G.Adj (f x) (f y) ↔ H.Adj x y)
    (p : W → ℕ) (hp : ∀ v, p v ≤ 10) (hd : ∀ v, p v + deg H v ≤ deg G (f v))
    (hb : ∀ Z, inducedEdges H Z + ∑ v ∈ Z, p v ≤ 6 * Z.card + excessCapK Z.card)
    (h : GraphCapFails H (fun v => 10 - p v)) :
    ∃ F : AdmissibleLoadedFailure G, F.verts.card = Fintype.card W := by
  classical
  let S := univ.image f
  let e : H ≃g G.induce (S : Set V) :=
    { toEquiv := Equiv.ofBijective
        (fun x => (⟨f x, mem_image_of_mem _ (mem_univ x)⟩ : ↥S)) (by
          constructor
          · intro x y hxy
            exact f.injective (congrArg Subtype.val hxy)
          · rintro ⟨y, hy⟩
            obtain ⟨x, _, rfl⟩ := mem_image.mp hy
            exact ⟨x,rfl⟩)
      map_rel_iff' := by intro x y; exact hf x y }
  refine ⟨⟨S, fun x => p (e.symm x), fun x => hp _, ?_, ?_, fail_iso e.symm h (fun _ => rfl)⟩,
    (card_image_of_injective _ f.injective).trans card_univ⟩
  · intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [RelIso.symm_apply_apply]
    have eq : deg H x = deg _ (e x) := Nat.card_congr (e.mapNeighborSet x)
    rw [← eq]
    exact hd x
  · intro Z
    let g : ↥S ↪ W := e.symm.toEquiv.toEmbedding
    have hz := hb (Z.image g)
    rw [edges_image (G := G.induce (S : Set V)) g (fun _ _ => e.symm.map_rel_iff) Z,
      sum_image g.injective.injOn, card_image_of_injective _ g.injective] at hz
    exact hz

private theorem degIn_sum (G : SimpleGraph V) (S : Finset V) (v : V) :
    degIn G S v = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
  rw [← card_filter, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w => (mem_filter).symm)

private theorem deg_ind (G : SimpleGraph V) (S : Finset V) (v : ↥S) :
    deg (G.induce (S : Set V)) v = degIn G S v := by
  apply Nat.card_congr
  exact ⟨fun w => ⟨w.1.1, w.1.2, w.2⟩, fun w => ⟨⟨w.1,w.2.1⟩, w.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem deg_univ (G : SimpleGraph V) (v : V) : degIn G univ v = deg G v :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_right (mem_univ _))

private theorem handshake (G : SimpleGraph V) :
    ∑ v, deg G v = 2 * numEdges G := by
  simpa only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    edgeFinset_card] using G.sum_degrees_eq_twice_card_edges

private theorem handshake_in (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, degIn G S v = 2 * inducedEdges G S := by
  rw [sum_subtype S (p := fun v => v ∈ S) (fun _ => Iff.rfl)]
  have h := handshake (G.induce (S : Set V))
  simp only [deg_ind] at h
  exact h

private theorem edge_le (G : SimpleGraph V) (S : Finset V) :
    inducedEdges G S ≤ S.card.choose 2 := by
  have h := (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  have hc : Fintype.card (↑S : Set V) = S.card := Fintype.card_coe S
  rw [hc] at h
  exact h

private theorem cross (G : SimpleGraph V) (A B : Finset V) :
    ∑ v ∈ A, degIn G B v = ∑ v ∈ B, degIn G A v := by
  simp only [degIn_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]

private theorem edge_add [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (h : Disjoint A B) :
    inducedEdges G (A ∪ B) = inducedEdges G A + inducedEdges G B + ∑ v ∈ A, degIn G B v := by
  have hadd (v : V) : degIn G (A ∪ B) v = degIn G A v + degIn G B v := by
    simp only [degIn_sum, sum_union h]
  have e := handshake_in G (A ∪ B)
  simp only [sum_union h, hadd, sum_add_distrib, handshake_in, cross G B A] at e
  omega

variable {D : SimpleGraph V} (M : LoadedMinFailure D)

private theorem size_eq : Fintype.card M.Vert = M.verts.card := Fintype.card_coe _

-- Least order applies to arbitrary induced copies, including nested subtypes.
-- The singleton budget supplies the bound needed for natural subtraction.
private theorem restriction (f : W ↪ M.Vert)
    (hf : ∀ x y, M.Y.Adj (f x) (f y) ↔ H.Adj x y)
    (hs : Fintype.card W < M.verts.card)
    (p : M.Vert → ℕ)
    (hd : ∀ v, p (f v) + deg H v ≤ deg D (f v).1)
    (hb : ∀ Z : Finset M.Vert, (∀ v ∈ Z, v ∈ Set.range f) →
      inducedEdges M.Y Z + ∑ v ∈ Z, p v ≤ 6 * Z.card + excessCapK Z.card) :
    (∀ v, p (f v) ≤ 10) ∧ GraphCapSurvivesInt H (fun v => ((10 - p (f v) : ℕ) : ℤ)) := by
  classical
  have hp (v : W) : p (f v) ≤ 10 := by
    have h := hb {f v} (by simp)
    simp [excessCapK] at h
    omega
  refine ⟨hp, survive_of_not_fail (a := fun v => 10 - p (f v)) ?_⟩
  intro h
  have hb' (Z : Finset W) :
      inducedEdges H Z + ∑ v ∈ Z, p (f v) ≤ 6 * Z.card + excessCapK Z.card := by
    have e := hb (Z.image f) (fun v hv => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      exact ⟨x,rfl⟩)
    rwa [edges_image f hf, sum_image f.injective.injOn, card_image_of_injective _ f.injective] at e
  obtain ⟨F, he⟩ := realize (G := D) (f.trans (Function.Embedding.subtype _)) hf
    (fun v => p (f v)) hp hd hb' h
  exact hs.not_ge (he ▸ M.least_order F)

end

section
variable {V : Type*} [Fintype V]

noncomputable def bit (G : SimpleGraph V) (x y : V) : ℕ :=
  if G.Adj x y then 1 else 0

omit [Fintype V] in
private lemma bit_swap (G : SimpleGraph V) (x y : V) : bit G x y = bit G y x := by
  simp only [bit, adj_comm]

variable {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma load_five (i : M.Vert) : M.load i ≤ 5 :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M |>.2.2.2.1 i).2.2

private lemma upper : M.excess ≤ 11 :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1

private def FailsOff (B : Finset M.Vert) (q : M.Vert → ℕ) : Prop :=
  GraphCapFails (M.Y.induce ((B : Set M.Vert)ᶜ)) (fun i => 10 - q i.val)

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma fails_copy {W : Type*} [Fintype W] (H : SimpleGraph W)
    (f : W ↪ M.Vert) (hf : ∀ i j, M.Y.Adj (f i) (f j) ↔ H.Adj i j)
    (q : M.Vert → ℕ) (h : GraphCapFails H (fun i => 10 - q (f i))) :
    ∃ Z : Finset M.Vert, (∀ i ∈ Z, i ∈ Set.range f) ∧
      GraphCapFails (M.Y.induce (Z : Set M.Vert)) (fun i => 10 - q i.val) := by
  classical
  let Z := univ.image f
  let e : H ≃g M.Y.induce (Z : Set M.Vert) :=
    { toEquiv := Equiv.ofBijective
        (fun i => (⟨f i, mem_image_of_mem _ (mem_univ i)⟩ : ↥Z)) (by
          constructor
          · intro i j he
            exact f.injective (congrArg Subtype.val he)
          · rintro ⟨j,hj⟩
            obtain ⟨i,_,rfl⟩ := mem_image.mp hj
            exact ⟨i,rfl⟩)
      map_rel_iff' := fun {i j} => hf i j }
  refine ⟨Z,fun i hi => ?_,fail_iso e.symm h ?_⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨j,rfl⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [RelIso.symm_apply_apply]
    rfl

private lemma deg_compl [DecidableEq V] (G : SimpleGraph V) (B : Finset V) (v : V) :
    degIn G B v + degIn G (univ \ B) v = deg G v := by
  rw [← deg_univ]
  simp only [degIn_sum]
  rw [add_comm, sum_sdiff (subset_univ B)]

private lemma deg_mon (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) (i : V) :
    degIn G A i ≤ degIn G B i := by
  simp only [degIn_sum]
  exact sum_le_sum_of_subset h

-- A least failed subset F has positive demands. Some Z inside F breaks the
-- hereditary budget, since otherwise F would contradict least order in D.
private lemma violation (B : Finset M.Vert) (q : M.Vert → ℕ)
    (hb : B.Nonempty) (hc : B.card ≤ 3)
    (hq : ∀ i, q i ≤ M.load i + degIn M.Y B i) (h : FailsOff M B q) :
    ∃ (R : ProperChargedRestriction M) (Z : Finset M.Vert),
      let F := R.fVerts
      (∀ i : R.FVert, R.charge i = q i.val) ∧ Disjoint F B ∧ Z ⊆ F ∧
      (∀ i ∈ F, 11 ≤ degIn M.Y F i + q i) ∧
      3 ≤ Z.card ∧ 6 * Z.card + 12 ≤ inducedEdges M.Y Z + ∑ i ∈ Z, q i := by
  classical
  let P := fun F : Finset M.Vert => GraphCapFails (M.Y.induce (F : Set M.Vert))
    (fun i => 10 - q i.val)
  let S := univ.filter fun F => Disjoint F B ∧ P F
  have hne : S.Nonempty := by
    obtain ⟨Z,hZ,hf⟩ := fails_copy M (M.Y.induce ((B : Set M.Vert)ᶜ))
      (Function.Embedding.subtype _) (fun _ _ => Iff.rfl) q h
    refine ⟨Z,mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_,hf⟩⟩
    intro i hi
    obtain ⟨j,rfl⟩ := hZ i hi
    exact j.property
  obtain ⟨F,hF,hmin⟩ := S.exists_min_image Finset.card hne
  obtain ⟨hd,hf⟩ := (mem_filter.mp hF).2
  let G := M.Y.induce (F : Set M.Vert)
  let a := fun j : ↥F => 10 - q j.val
  have hp := (reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hf,by
    intro U hu
    apply survive_of_not_fail
    intro hh
    let f : ↥U ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    obtain ⟨Z,hz,hz'⟩ := fails_copy M (G.induce (U : Set ↥F)) f (fun _ _ => Iff.rfl) q hh
    have hs : Z ⊆ univ.image f := by
      intro j hj
      obtain ⟨k,rfl⟩ := hz j hj
      exact mem_image_of_mem _ (mem_univ _)
    have hd' : Disjoint Z B := Disjoint.mono_left (by
      intro j hj
      obtain ⟨k,rfl⟩ := hz j hj
      exact k.val.property) hd
    have := hmin Z (mem_filter.mpr ⟨mem_univ _,hd',hz'⟩)
    have hzle := (card_le_card hs).trans card_image_le
    rw [card_univ,Fintype.card_coe] at hzle
    change U.card < Fintype.card ↥F at hu
    rw [Fintype.card_coe] at hu
    omega⟩
  have hpos (i : M.Vert) (hi : i ∈ F) : 11 ≤ degIn M.Y F i + q i := by
    have hi' := hp.1 ⟨i,hi⟩
    change 1 ≤ (deg (M.Y.induce (F : Set M.Vert)) ⟨i,hi⟩ : ℤ) - ((10 - q i : ℕ) : ℤ) at hi'
    rw [deg_ind] at hi'
    dsimp only at hi'
    omega
  have bad : ∃ Z ⊆ F, 6 * Z.card + excessCapK Z.card < inducedEdges M.Y Z + ∑ i ∈ Z, q i := by
    by_contra! hbudget
    have hsize : Fintype.card ↥F < M.verts.card := by
      obtain ⟨x,hx⟩ := hb
      rw [Fintype.card_coe, ← size_eq]
      exact card_lt_univ_of_notMem (x := x) (fun hi => disjoint_left.mp hd hi hx)
    have hr := restriction M (H := M.Y.induce (F : Set M.Vert))
      (Function.Embedding.subtype _) (fun _ _ => Iff.rfl) hsize q (by
        intro i
        change q i.val + deg (M.Y.induce (F : Set M.Vert)) i ≤ deg D i.val.val
        rw [deg_ind]
        have hle := deg_mon M.Y (show F ⊆ univ \ B from fun j hj =>
          mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd hj⟩) i.val
        have := deg_compl M.Y B i.val
        have := hq i.val
        have : M.load i.val + deg M.Y i.val ≤ deg D i.val.val := M.load_le_deg_loss i.val
        omega) (by
        intro Z hz
        apply hbudget
        intro i hi
        obtain ⟨j,rfl⟩ := hz i hi
        exact j.property)
    obtain ⟨ω⟩ := orientation_exists (M.Y.induce (F : Set M.Vert))
    obtain ⟨α,ha,hn⟩ := hr.2.2 ω
    exact hn (hf ω α fun i => Int.ofNat_le.mp (ha i))
  obtain ⟨Z,hz,he⟩ := bad
  have h3 : 3 ≤ Z.card := by
    have he' := edge_le M.Y Z
    have hsum : ∑ i ∈ Z, q i ≤ Z.card * 8 := by
      rw [← show (Z.card • (8 : ℕ)) = Z.card * 8 by simp, ← sum_const]
      apply sum_le_sum
      intro i _
      have hi : degIn M.Y B i ≤ B.card := by
        rw [degIn_sum, ← card_filter]
        exact card_filter_le _ _
      have := hq i
      have := load_five M i
      omega
    by_contra! hlt
    generalize Z.card = n at *
    interval_cases n <;> norm_num only [Nat.choose,excessCapK] at he he' <;> omega
  have bound (i) : q i ≤ 8 := by
    have hi : degIn M.Y B i ≤ B.card := by
      rw [degIn_sum, ← card_filter]
      exact card_filter_le _ _
    have := hq i
    have := load_five M i
    omega
  have eq : (fun i : ↥(F : Set M.Vert) => (deg G i : ℤ) - a i) =
      fun i => (deg G i : ℤ) + q i.val - 10 := by
    funext i
    have := bound i.val
    unfold a
    omega
  have hnp := hp.2
  rw [eq] at hnp
  have size : F.card < M.verts.card := by
    obtain ⟨x,hx⟩ := hb
    rw [← size_eq]
    exact card_lt_univ_of_notMem (x := x) (fun hi => disjoint_left.mp hd hi hx)
  have loss (i : ↥F) : q i.val + deg (M.Y.induce (F : Set M.Vert)) i ≤ deg D i.val.val := by
    rw [deg_ind]
    have hle := deg_mon M.Y (show F ⊆ univ \ B from fun j hj =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd hj⟩) i.val
    have := deg_compl M.Y B i.val
    have := hq i.val
    have : M.load i.val + deg M.Y i.val ≤ deg D i.val.val := M.load_le_deg_loss i.val
    omega
  exact ⟨⟨F,size,fun i => q i.val,fun i => (bound _).trans (by decide),loss,fun i => (congrFun eq i) ▸ hp.1 i,hnp⟩,
    Z,fun _ => rfl,hd,hz,hpos,h3,by unfold excessCapK at he; omega⟩

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma bad_potential (B Z : Finset M.Vert) (hd : Disjoint Z B)
    (hb : 6 * Z.card + 12 ≤ inducedEdges M.Y Z + ∑ i ∈ Z, (M.load i + degIn M.Y B i)) :
    M.potential (univ \ (Z ∪ B)) + (∑ i ∈ B, (M.load i : ℤ)) + inducedEdges M.Y B ≤
      6 * (B.card : ℤ) - 1 := by
  have ht := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2 (Z ∪ B)
  rw [edge_add _ _ _ hd,sum_union hd,card_union_of_disjoint hd,← Nat.cast_sum] at ht
  rw [sum_add_distrib] at hb
  have := upper M
  omega

private lemma pot_floor (A : Finset M.Vert) (ha : A.card < M.verts.card)
    (hn : A.Nonempty) : (excessCapK A.card : ℤ) < M.potential A :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1 A hn ha

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma simple_product (G : SimpleGraph V) (r : V → V → Prop)
    (hr : ∀ x y, x ≠ y → (r x y ↔ ¬ r y x)) :
    ∃ ω : EdgeOrientation G, graphPolynomial G ω =
      ∏ p : { q : V × V // q.1 ≠ q.2 ∧ r q.1 q.2 },
        (X p.1.1 - X p.1.2) ^ bit G p.1.1 p.1.2 := by
  classical
  have hd (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val ∧ r d.fst d.snd := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      change G.Adj x y at he
      by_cases h : r x y
      · exact ⟨⟨(x,y), he⟩, rfl, h⟩
      · exact ⟨⟨(y,x), he.symm⟩, Sym2.eq_swap, (hr y x he.ne').mpr h⟩
  let ω : EdgeOrientation G := ⟨fun e => (hd e).choose, fun e => (hd e).choose_spec.1⟩
  have ho (e : G.edgeSet) : r (ω.chooseDart e).fst (ω.chooseDart e).snd := (hd e).choose_spec.2
  refine ⟨ω, ?_⟩
  unfold graphPolynomial
  let P := {q : V × V // q.1 ≠ q.2 ∧ r q.1 q.2}
  let S := univ.filter fun p : P => G.Adj p.1.1 p.1.2
  apply Eq.trans _ (prod_subset (subset_univ S) (by
    intro p _ hp
    have hn : ¬ G.Adj p.1.1 p.1.2 := fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [bit,hn]))
  refine prod_bij (fun e _ => (⟨(ω.chooseDart e).toProd,
    (ω.chooseDart e).adj.ne,ho e⟩ : P)) (fun e _ =>
      mem_filter.mpr ⟨mem_univ _,(ω.chooseDart e).adj⟩) ?_ ?_ ?_
  · intro a _ b _ h
    apply Subtype.ext
    rw [← ω.edge_eq, ← ω.edge_eq]
    exact congrArg (fun p : P => s(p.val.1,p.val.2)) h
  · rintro ⟨⟨x,y⟩,hxy,hrxy⟩ hp
    let e : G.edgeSet := ⟨s(x,y),(mem_filter.mp hp).2⟩
    refine ⟨e,mem_univ _,Subtype.ext ?_⟩
    rcases Sym2.eq_iff.mp (show s((ω.chooseDart e).fst,(ω.chooseDart e).snd) = s(x,y)
        from ω.edge_eq e) with ⟨h,k⟩ | ⟨h,k⟩
    · exact Prod.ext h k
    · have he := ho e
      rw [h,k] at he
      exact ((hr x y hxy).mp hrxy he).elim
  · intro e _
    change _ = (X (ω.chooseDart e).fst - X (ω.chooseDart e).snd : MvPolynomial V ℚ) ^ _
    rw [show bit G (ω.chooseDart e).fst (ω.chooseDart e).snd = 1 from
      ite_eq_left (ω.chooseDart e).adj, pow_one]

private lemma multi_simple (G : SimpleGraph V) (T : MultiGraph V) (a : V → ℕ)
    (ht : ∀ x y, T.mult x y = bit G x y) :
    multiGraphCapFails T (fun v => (a v : ℤ)) ↔ GraphCapFails G a := by
  constructor
  · intro h
    let f := Fintype.equivFin V
    let r := fun x y => f x < f y
    have hr (x y : V) (hn : x ≠ y) : r x y ↔ ¬ r y x := by
      exact ⟨lt_asymm,fun h => lt_of_le_of_ne (le_of_not_gt h) (f.injective.ne hn)⟩
    obtain ⟨ω,he⟩ := simple_product G r hr
    have hh := h r hr
    simp only [ht, ← he] at hh
    rcases hh with ⟨v,hv⟩ | hh
    · simp at hv; omega
    intro ω' α ha
    have hz := hh α (fun v => Int.ofNat_le.mpr (ha v))
    obtain ⟨ε,hε,eq⟩ := capFails_iff_coeff_zero.1 G ω ω'
    rcases hε with rfl | rfl <;> simp [eq,hz]
  · intro h r hr
    obtain ⟨ω,he⟩ := simple_product G r hr
    simp only [ht, ← he]
    exact Or.inr fun α ha => h ω α (fun v => Int.ofNat_le.mp (ha v))

private lemma strict_omit {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (g : W → ℕ) (v : W) (S : Finset W)
    (hG : GraphCapFails G g) (hv : v ∉ S) (hc : G.IsClique (S : Set W))
    (hs : ∀ i ∈ S, G.Adj v i ∧ g i < g v) (b : {i // i ≠ v} → ℕ)
    (hb : ∀ i : {i // i ≠ v}, (g i.val : ℤ) -
      (if G.Adj v i.val ∧ i.val ∉ S then 1 else 0) = (b i : ℤ)) :
    GraphCapFails (G.induce {i | i ≠ v}) b := by
  classical
  let T : MultiGraph W := ⟨bit G, bit_swap G,fun i => by simp [bit]⟩
  have h := clique_merge_and_cyclic_omissions.2.1 T g v S
    ((multi_simple G T g (fun _ _ => rfl)).mpr hG) hv
    (fun i hi j hj ne => by simp [T,bit,hc hi hj ne])
    (.inr fun i hi => ⟨(hs i hi).2,by simp [T,bit,(hs i hi).1]⟩)
  have eq : (fun i : {i // i ≠ v} => (g i.val : ℤ) -
      if i.val ∈ S then ((T.mult v i.val - 1 : ℕ) : ℤ) else (T.mult v i.val : ℤ)) =
      fun i => (b i : ℤ) := by
    funext i
    rw [← hb]
    by_cases h : i.val ∈ S
    · simp [T,bit,h,(hs _ h).1]
    · simp [T,bit,h]
  dsimp only at h
  rw [eq] at h
  exact (multi_simple (G.induce {i | i ≠ v})
    ⟨fun i j => T.mult i.val j.val,fun i j => T.symm _ _,fun i => T.loopless _⟩
    b (fun _ _ => rfl)).mp h

private lemma initial : FailsOff M ∅ M.load := by
  let T := ((↑(∅ : Finset M.Vert) : Set M.Vert)ᶜ)
  let e : (M.Y.induce T) ≃g M.Y :=
    { toEquiv := ⟨Subtype.val,fun i => ⟨i,by simp [T]⟩,fun _ => rfl,fun _ => rfl⟩
      map_rel_iff' := Iff.rfl }
  exact fail_iso e M.fails_loaded_caps fun _ => rfl

set_option maxHeartbeats 500000 in
private lemma omit_clique (B : Finset M.Vert) (a : M.Vert) (K : Finset M.Vert)
    (hc : B.card ≤ 2) (ha : a ∉ B)
    (hcl : M.Y.IsClique (K : Set M.Vert))
    (hk : ∀ i ∈ K, M.Y.Adj a i ∧ M.load a + degIn M.Y B a < M.load i + degIn M.Y B i)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i)) :
    FailsOff M (insert a B) (fun i => M.load i + degIn M.Y (insert a B) i -
      if i ∈ K then 1 else 0) := by
  classical
  let F := univ \ B
  let q := fun i => M.load i + degIn M.Y B i
  let g := fun i : ↥F => 10 - q i.val
  let G := M.Y.induce (F : Set M.Vert)
  let e : G ≃g M.Y.induce ((B : Set M.Vert)ᶜ) :=
    { toEquiv := ⟨fun i => ⟨i.val,(mem_sdiff.mp i.property).2⟩,
        fun i => ⟨i.val,mem_sdiff.mpr ⟨mem_univ _,i.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
      map_rel_iff' := Iff.rfl }
  have hG : GraphCapFails G g := by
    unfold FailsOff at hf
    exact fail_iso e hf fun _ => rfl
  let v : ↥F := ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩
  let S := univ.filter fun i : ↥F => i.val ∈ K
  have hq (i : M.Vert) : q i ≤ 7 := by
    have ht : degIn M.Y B i ≤ B.card := by rw [degIn_sum,← card_filter]; exact card_filter_le _ _
    have := load_five M i
    unfold q
    omega
  have ht := strict_omit G g v S hG
    (fun h => (hk a (mem_filter.mp h).2).1.ne rfl)
    (fun _ hi _ hj hne => hcl (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (fun h => hne (Subtype.ext h))) (by
        intro i hi
        obtain ⟨h₁,h₂⟩ := hk i.val (mem_filter.mp hi).2
        refine ⟨h₁,?_⟩
        change q a < q i.val at h₂
        change 10 - q i.val < 10 - q a
        have := hq a
        omega)
  let L := {i : ↥F | i ≠ v}
  let p := fun i => M.load i + degIn M.Y (insert a B) i - if i ∈ K then 1 else 0
  have he : (fun i : ↥L => (g i.val : ℤ) - if G.Adj v i.val ∧ i.val ∉ S then 1 else 0) =
      fun i => ((10 - p i.val.val : ℕ) : ℤ) := by
    funext i
    have hd : degIn M.Y (insert a B) i.val.val =
        degIn M.Y B i.val.val + bit M.Y a i.val.val := by
      rw [degIn_sum,sum_insert ha,add_comm,degIn_sum,bit_swap]
      rfl
    have hm : i.val ∈ S ↔ i.val.val ∈ K := by simp [S]
    have hr : G.Adj v i.val ↔ M.Y.Adj a i.val.val := Iff.rfl
    have := hq i.val.val
    unfold g q p at *
    simp only [hd,hm,hr]
    unfold bit
    by_cases h : i.val.val ∈ K
    · simp only [h,(hk _ h).1,↓reduceIte,not_true_eq_false,and_false]; omega
    · simp only [h,not_false_eq_true,and_true,↓reduceIte]
      split <;> omega
  let H := M.Y.induce ((↑(insert a B) : Set M.Vert)ᶜ)
  let j : (G.induce L) ≃g H :=
    { toEquiv :=
        { toFun := fun i => ⟨i.val.val,fun h => (mem_insert.mp h).elim
            (fun hi => i.property (Subtype.ext hi)) (mem_sdiff.mp i.val.property).2⟩
          invFun := fun i => ⟨⟨i.val,mem_sdiff.mpr ⟨mem_univ _,fun h => i.property (mem_insert_of_mem h)⟩⟩,
            fun h => i.property (mem_insert.mpr (Or.inl (congrArg Subtype.val h)))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  exact fail_iso j.symm (ht (fun i => 10 - p i.val.val) (congrFun he)) fun _ => rfl

private lemma delete_two (r s : M.Vert) (h : r ≠ s) :
    FailsOff M {r,s} (fun i => M.load i + degIn M.Y {r,s} i) := by
  have h₁ := omit_clique M ∅ s ∅ (by simp) (by simp) (by simp) (by simp)
    (by simpa only [degIn_sum,sum_empty,add_zero] using initial M)
  have h₂ := omit_clique M {s} r ∅ (by simp) (by simp [h]) (by simp) (by simp)
    (by simpa using h₁)
  simpa using h₂

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma cascade (B K : Finset M.Vert) (hc : B.card ≤ 3) (hn : B.Nonempty)
    (hk : ∀ i ∈ K, ∃ j ∈ B, M.Y.Adj i j)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i - if i ∈ K then 1 else 0)) :
    ∃ (A U : Finset M.Vert) (R : ProperChargedRestriction M),
      (∀ i, i ∈ R.fVerts ↔ i ∉ U ∧ i ∉ B) ∧
      (∀ i : R.FVert, R.charge i = M.load i.val + degIn M.Y B i.val -
        if i.val ∈ K then 1 else 0) ∧ U ⊆ A ∧ Disjoint A B ∧ A.card < M.verts.card ∧
      M.potential A + (∑ i ∈ B, (M.load i : ℤ)) ≤ 6 * (B.card : ℤ) - 1 ∧
      (A = U → 12 ≤ R.H) ∧
      (∀ i, i ∉ B → M.demand i ≤ (degIn M.Y U i : ℤ) + (if i ∈ K then 1 else 0) → i ∈ U) := by
  classical
  let q := fun i => M.load i + degIn M.Y B i - if i ∈ K then 1 else 0
  obtain ⟨R,Z,hcharge,hd,hz,hp,h3,hbad⟩ := violation M B q hn hc (fun i => Nat.sub_le _ _) hf
  let F := R.fVerts
  change Disjoint F B at hd
  change ∀ i ∈ F, 11 ≤ degIn M.Y F i + q i at hp
  let A := univ \ (Z ∪ B)
  let U := univ \ (F ∪ B)
  have hdis : Disjoint A B := disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp hi).2 (mem_union_right _ hi')
  refine ⟨A,U,R,?_,hcharge,sdiff_subset_sdiff (Subset.refl _) (union_subset_union hz (Subset.refl _)),hdis,?_,?_,?_,?_⟩
  · intro i
    change i ∈ F ↔ _
    simp only [U,mem_sdiff,mem_univ,true_and,not_not,mem_union]
    exact ⟨fun h => ⟨.inl h,Finset.disjoint_left.mp hd h⟩,
      fun h => h.1.resolve_right h.2⟩
  · obtain ⟨i,hi⟩ := hn
    rw [← size_eq]
    exact card_lt_univ_of_notMem (x := i) fun h => disjoint_left.mp hdis h hi
  · have h := bad_potential M B Z (Disjoint.mono_left hz hd)
      (hbad.trans (Nat.add_le_add_left (sum_le_sum (fun i _ => Nat.sub_le _ _)) _))
    have hq : 0 ≤ ∑ i ∈ B, (M.load i : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
    unfold A
    omega
  · intro e
    have ze : Z = R.fVerts := by
      refine Subset.antisymm hz ?_
      intro i hi
      by_contra nz
      have h : i ∈ A := mem_sdiff.mpr ⟨mem_univ _,fun h =>
        (mem_union.mp h).elim nz (disjoint_left.mp hd hi)⟩
      rw [e] at h
      exact (mem_sdiff.mp h).2 (mem_union_left _ hi)
    have eq : ∑ i : R.FVert, (R.charge i : ℤ) = ∑ i ∈ Z, (q i : ℤ) := by
      rw [ze,sum_subtype R.fVerts (p := fun i => i ∈ R.fVerts) (fun _ => Iff.rfl)]
      simp_rw [hcharge]
      infer_instance
    have ed : numEdges R.F = inducedEdges M.Y Z := congrArg (inducedEdges M.Y) ze.symm
    unfold ProperChargedRestriction.H
    rw [eq,ed,← Nat.cast_sum,← show Z.card = R.fVerts.card from congrArg Finset.card ze]
    omega
  intro i hi hl
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  have hp' := hp i ((mem_union.mp h).resolve_right hi)
  have hdeg : degIn M.Y F i + degIn M.Y B i + degIn M.Y U i = deg M.Y i := by
    have he : degIn M.Y (F ∪ B) i = degIn M.Y F i + degIn M.Y B i := by
      simp only [degIn_sum,sum_union hd]
    rw [← he]
    exact deg_compl _ _ _
  unfold q at hp'
  unfold LoadedMinFailure.demand at hl
  by_cases hK : i ∈ K
  · obtain ⟨j,hj,hij⟩ := hk i hK
    have hh := deg_mon M.Y (singleton_subset_iff.mpr hj) i
    rw [degIn_sum,sum_singleton,ite_eq_left hij] at hh
    simp only [hK,↓reduceIte] at hl hp'
    omega
  · simp only [hK,↓reduceIte] at hl hp'
    omega

private lemma one_deg {U : Finset M.Vert} {i j : M.Vert} (hj : j ∈ U)
    (h : M.Y.Adj i j) : 1 ≤ degIn M.Y U i := by
  have ht := deg_mon M.Y (singleton_subset_iff.mpr hj) i
  rwa [degIn_sum,sum_singleton,ite_eq_left h] at ht

private lemma two_deg {U : Finset M.Vert} {i j k : M.Vert} (hj : j ∈ U) (hk : k ∈ U)
    (hne : j ≠ k) (h : M.Y.Adj i j) (h' : M.Y.Adj i k) : 2 ≤ degIn M.Y U i := by
  have ht := deg_mon M.Y (insert_subset hj (singleton_subset_iff.mpr hk)) i
  rw [degIn_sum,sum_insert (by simp [hne]),sum_singleton,ite_eq_left h,ite_eq_left h'] at ht
  exact ht

private lemma omit_pair (x b r s : M.Vert) (hxb : M.Y.Adj x b) (hr : M.Y.Adj x r)
    (hs : M.Y.Adj x s) (hbs : M.Y.Adj b s)
    (B : Finset M.Vert) (hrB : r ∈ B) (hsB : s ∉ B) (hc : B.card ≤ 2)
    (hn : degIn M.Y B s = 0) (hl : M.load s = 0) (hb : 0 < M.load b + degIn M.Y B b)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i)) :
    FailsOff M (insert s B) (fun i => M.load i + degIn M.Y (insert s B) i -
      if i ∈ ({x,b} : Finset M.Vert) then 1 else 0) := by
  refine omit_clique M B s {x,b} hc hsB ?_ ?_ hf
  · simp [hxb]
  · have := one_deg M hrB hr
    simp [hl,hn,hs.symm,hbs.symm]
    omega

private lemma pair_chain (x b r s c : M.Vert)
    (hu : M.IsUnitVert x) (hb : M.IsDoubleVert b) (hc : M.IsDoubleVert c)
    (hxb : M.Y.Adj x b) (hxc : M.Y.Adj x c) (hbc : M.Y.Adj b c)
    (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) (hbs : M.Y.Adj b s)
    (hrs : r ≠ s) (hbr : b ≠ r) (hcr : c ≠ r) (hcs : c ≠ s)
    (hf : FailsOff M {s,r} (fun i => M.load i + degIn M.Y {s,r} i -
      if i ∈ ({x,b} : Finset M.Vert) then 1 else 0)) : False := by
  classical
  obtain ⟨A,U,_,_,_,hsub,_,hsize,hp,_,step⟩ := cascade M {s,r} {x,b} (by simp [hrs.symm]) (by simp)
    (by simp [hs,hbs]) hf
  have hx := step x (by simp [hs.ne,hr.ne]) (by simp [show M.demand x = 1 from hu])
  have hb' := step b (by simp [hbs.ne,hbr]) (by
    have := one_deg M hx hxb.symm
    simp only [show M.demand b = 2 from hb,mem_insert,mem_singleton,or_true,↓reduceIte]
    omega)
  have hc' := step c (by simp [hcs,hcr]) (by
    have := two_deg M hx hb' hxb.ne hxc.symm hbc.symm
    unfold LoadedMinFailure.IsDoubleVert at hc
    omega)
  have hcard : 3 ≤ A.card := by
    have hh := card_le_card (show ({x,b,c} : Finset M.Vert) ⊆ A by
      simp only [insert_subset_iff,singleton_subset_iff,hsub hx,hsub hb',hsub hc',and_self])
    simpa [hxb.ne,hxc.ne,hbc.ne] using hh
  have hl := pot_floor M A hsize ⟨_,hsub hx⟩
  simp [hrs.symm] at hp
  unfold excessCapK at hl
  omega

private lemma propagate_zero (x b r s c : M.Vert)
    (hu : M.IsUnitVert x) (hb : M.IsDoubleVert b) (hc : M.IsDoubleVert c)
    (hxb : M.Y.Adj x b) (hxc : M.Y.Adj x c) (hbc : M.Y.Adj b c)
    (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) (hbs : M.Y.Adj b s)
    (hrs : r ≠ s) (hbr : b ≠ r) (hcr : c ≠ r) (hcs : c ≠ s)
    (hn : ¬ M.Y.Adj r s) (hl : M.load s = 0) : M.load b = 0 := by
  by_contra! h
  apply pair_chain M x b r s c hu hb hc hxb hxc hbc hr hs hbs hrs hbr hcr hcs
  apply omit_pair M x b r s hxb hr hs hbs {r} (by simp) (by simp [hrs.symm]) (by simp)
    (by rw [degIn_sum,sum_singleton,ite_eq_right (fun h => hn h.symm)]) hl (by omega)
  have h₁ := omit_clique M ∅ r ∅ (by simp) (by simp) (by simp) (by simp)
    (by simpa only [degIn_sum,sum_empty,add_zero] using initial M)
  simpa using h₁

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}

private lemma layer_sub (C : TwoLayerCompletion M) (ℓ : Fin 2) : C.layerGraph ℓ ≤ M.Y := by
  rw [← C.layers_sup]
  fin_cases ℓ
  · exact le_sup_left
  · exact le_sup_right

abbrev DX (M : LoadedMinFailure D) (x w : M.Vert) :=
  M.IsDoubleVert w ∧ M.Y.Adj x w

private lemma sub_link {C : TwoLayerCompletion M} {ℓ : Fin 2} {K : Finset M.Vert}
    {x : M.Vert} (h : IsFullDoubleTriangleLink C x ℓ K) :
    ∀ w ∈ K, DX M x w :=
  fun w hw => ⟨(h.2.2.1 w hw).1, layer_sub C ℓ ((h.2.1 w).mpr hw)⟩

private lemma cardN {W : Type*} [Fintype W] (G : SimpleGraph W) (w : W) :
    (NFinset G w).card = deg G w := by
  classical
  rw [NFinset,card_neighborFinset_eq_degree,deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]

private lemma memN {W : Type*} [Fintype W] {G : SimpleGraph W} {u v : W} :
    v ∈ NFinset G u ↔ G.Adj u v := by
  classical
  exact mem_neighborFinset _ _ _

-- The nine common centers, x and the two other triangle members
-- exhaust all twelve neighbors of each unloaded double.
private lemma nine_private {K : Finset M.Vert} {x : M.Vert}
    (hx : M.IsUnitVert x) (hc : K.card = 3) (hs : ∀ w ∈ K, DX M x w)
    (ht : M.Y.IsClique (K : Set M.Vert))
    (h : (∀ i ∈ K, M.load i = 0) ∧ ∃ T : Finset M.Vert,
      T.card = 9 ∧ T ⊆ M.centers ∧ ∀ i ∈ K, ∀ z ∈ T, M.Y.Adj i z) :
    ∀ w ∈ K, M.IsPrivateTo w x := by
  classical
  obtain ⟨hz,T,ct,sub,common⟩ := h
  intro w hw u hu
  have dw := hs w hw
  refine ⟨fun a => ?_,fun e => e.symm ▸ dw.2.symm⟩
  by_contra ne
  let S := insert x (K.erase w)
  have xn : x ∉ K := fun h => (hs _ h).2.ne rfl
  have cs : S.card = 3 := by
    unfold S
    rw [card_insert_of_notMem (by simp [xn]),card_erase_of_mem hw,hc]
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    have d : 3 ≤ M.demand i := (mem_filter.mp (sub hi')).2
    rcases mem_insert.mp hi with rfl|h
    · exact absurd (show M.demand i = 1 from hx) (by omega)
    have : M.demand i = 2 := (hs i (mem_erase.mp h).2).1
    omega
  have nu : u ∉ S ∪ T := by
    intro e
    have du : M.demand u = 1 := hu
    rcases mem_union.mp e with e|e
    · have : M.demand u = 2 := (hs u (mem_erase.mp ((mem_insert.mp e).resolve_left ne)).2).1
      omega
    have : 3 ≤ M.demand u := (mem_filter.mp (sub e)).2
    omega
  have le := card_le_card (show insert u (S ∪ T) ⊆ M.Y.neighborFinset w by
    apply insert_subset ((mem_neighborFinset _ _ _).mpr a)
    apply union_subset _ (fun i hi => (mem_neighborFinset _ _ _).mpr (common w hw i hi))
    apply insert_subset ((mem_neighborFinset _ _ _).mpr dw.2.symm)
    intro i hi
    exact (mem_neighborFinset _ _ _).mpr (ht hw (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm))
  rw [card_insert_of_notMem nu,card_union_of_disjoint dis,cs,ct,
    card_neighborFinset_eq_degree,← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] at le
  change 3 + 9 + 1 ≤ deg M.Y w at le
  have d : M.demand w = 2 := dw.1
  have := hz w hw
  unfold LoadedMinFailure.demand at d
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}

private lemma dx_ne_unit {x w u : M.Vert} (h : DX M x w) (hu : M.IsUnitVert u) : w ≠ u := by
  intro e
  have hd : M.demand w = 2 := h.1
  subst u
  exact absurd (show M.demand w = 1 from hu) (by omega)

private lemma large_order (C : TwoLayerCompletion M) (x : M.Vert)
    (hn : 9 ≤ Nat.card { w : M.Vert // ¬ M.IsUnitVert w ∧ M.Y.Adj x w })
    (hc : 3 ≤ (M.centers.filter (M.Y.Adj x)).card) : 13 ≤ M.verts.card := by
  classical
  have hu := ((unit_deficit_identity M).2 C).1
  have ht : (M.centers.card : ℤ) ≤ C.centerBudget := by
    calc
      _ = ∑ _ ∈ M.centers, (1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun z hz => by
        have h : 3 ≤ M.demand z := (mem_filter.mp hz).2
        omega
  have := upper M
  have := card_filter_le M.centers (M.Y.Adj x)
  have hb : 4 ≤ M.units.card := by omega
  let N := univ.filter fun w => ¬ M.IsUnitVert w ∧ M.Y.Adj x w
  have hd : Disjoint N M.units :=
    disjoint_left.mpr fun _ h k => (mem_filter.mp h).2.1 (mem_filter.mp k).2
  have h := card_le_univ (N ∪ M.units)
  rw [card_union_of_disjoint hd,size_eq] at h
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hn
  change 9 ≤ N.card at hn
  omega

lemma four_size (R : ProperChargedRestriction M) {x y r s : M.Vert}
    (hv : ∀ u, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y ∧ u ≠ r ∧ u ≠ s)
    (hn : 13 ≤ M.verts.card) : 9 ≤ R.fVerts.card := by
  classical
  have h : R.fVerts = univ \ {x,y,r,s} := by ext; simp [hv]
  rw [h,card_sdiff_of_subset (subset_univ _),card_univ,size_eq]
  have := card_insert_le x ({y,r,s} : Finset M.Vert)
  have := card_insert_le y ({r,s} : Finset M.Vert)
  have := card_insert_le r ({s} : Finset M.Vert)
  rw [card_singleton] at this
  omega

lemma four_demand (R : ProperChargedRestriction M) {x y r s : M.Vert}
    (hxy : M.Y.Adj x y) (hrs : r ≠ s) (hxr : M.Y.Adj x r) (hxs : M.Y.Adj x s)
    (hyr : y ≠ r) (hys : y ≠ s)
    (hv : ∀ u, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y ∧ u ≠ r ∧ u ≠ s)
    (i : R.FVert)
    (hq : R.charge i = M.load i.val + (bit M.Y r i.val + bit M.Y s i.val)) :
    R.cDemand i = M.demand i.val - bit M.Y x i.val - bit M.Y y i.val := by
  classical
  have he : R.fVerts = univ \ {x,y,r,s} := by ext; simp [hv]
  have hd := deg_compl M.Y {x,y,r,s} i.val
  rw [← he,degIn_sum] at hd
  simp only [sum_insert (show x ∉ ({y,r,s} : Finset M.Vert) by simp [hxy.ne,hxr.ne,hxs.ne]),
    sum_insert (show y ∉ ({r,s} : Finset M.Vert) by simp [hyr,hys]),
    sum_insert (show r ∉ ({s} : Finset M.Vert) by simp [hrs]), sum_singleton] at hd
  have hi : deg R.F i = degIn M.Y R.fVerts i.val := deg_ind _ _ _
  simp only [ProperChargedRestriction.cDemand,LoadedMinFailure.demand,hq,hi,
    bit_swap M.Y x, bit_swap M.Y y,bit_swap M.Y r, bit_swap M.Y s]
  unfold bit
  omega

lemma lift_triangle (R : ProperChargedRestriction M) {K : Finset M.Vert}
    (hc : K.card = 3) (ht : M.Y.IsClique (K : Set M.Vert))
    (hsub : K ⊆ R.fVerts) :
    ∃ U : Finset R.FVert, U.card = 3 ∧ R.F.IsClique (U : Set R.FVert) ∧
      (∀ i : R.FVert, i ∈ U ↔ i.val ∈ K) := by
  classical
  let U := univ.filter fun i : R.FVert => i.val ∈ K
  have mem (i : R.FVert) : i ∈ U ↔ i.val ∈ K := by simp [U]
  refine ⟨U,?_,fun i hi j hj hn => ht ((mem i).mp hi) ((mem j).mp hj)
    (fun e => hn (Subtype.ext e)),mem⟩
  have eq : U.image Subtype.val = K := by
    ext w
    exact ⟨fun h => by obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact (mem i).mp hi,
      fun h => mem_image.mpr ⟨⟨w,hsub h⟩,(mem _).mpr h,rfl⟩⟩
  rw [← card_image_of_injective _ Subtype.val_injective,eq,hc]

-- A single lower mark releases exactly x. The violation occupies the entire
-- remainder, so the charge bound on residual unit edges applies directly.
private lemma single_lower {x k : M.Vert} (hx : M.IsUnitVert x) (hk : M.Y.Adj x k) (hl : M.load k < M.load x) :
    M.load k = 0 ∧ ∃ R : ProperChargedRestriction M, 9 ≤ R.fVerts.card ∧ R.H = 12 ∧
      (∀ u, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ k) ∧
      (∀ i : R.FVert, R.charge i = M.load i.val + bit M.Y k i.val) ∧
      (∀ i : R.FVert, R.cDemand i = M.demand i.val - bit M.Y x i.val) := by
  classical
  have hf := omit_clique M ∅ k {x} (by simp) (by simp) (by simp)
    (by simp [hk.symm,degIn_sum,hl]) (by simpa [degIn_sum] using initial M)
  obtain ⟨A,U,R,hv,hq,sub,_,size,hp,lo,step⟩ :=
    cascade M {k} {x} (by simp) (by simp) (by simp [hk]) hf
  have xu := step x (by simp [hk.ne]) (by simp [show M.demand x = 1 from hx])
  have floor := pot_floor M A size ⟨x,sub xu⟩
  have pos := card_pos.mpr (show A.Nonempty from ⟨x,sub xu⟩)
  unfold excessCapK at floor
  simp only [sum_singleton,card_singleton,Nat.cast_one] at hp
  have zero : M.load k = 0 := by omega
  have hu : U = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr xu)
    (by rw [card_singleton]; have := card_le_card sub; omega)).symm
  have same : A = U := (eq_of_subset_of_card_le sub (by
    have := card_pos.mpr (show U.Nonempty from ⟨x,xu⟩)
    omega)).symm
  have vertices (u) : u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ k := by simp [hv,hu]
  have eq : R.fVerts = univ \ {x,k} := by ext; simp [vertices]
  have charge (i : R.FVert) : R.charge i = M.load i.val + bit M.Y k i.val := by
    rw [hq,bit_swap]
    rw [degIn_sum,sum_singleton]
    simp [bit,((vertices _).mp i.property).1]
  refine ⟨zero,R,?_,?_,vertices,charge,?_⟩
  · have h := card_le_univ (NFinset M.Y k)
    rw [cardN,size_eq] at h
    have d := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 k).1
    unfold LoadedMinFailure.demand at d
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,size_eq,card_pair hk.ne]
    omega
  · have h := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2
      (R.fVerts ∪ {k})
    have dis : Disjoint R.fVerts {k} := by simp [vertices]
    have e : univ \ (R.fVerts ∪ {k}) = {x} := by ext i; simp [vertices]; grind [hk.ne]
    rw [e,edge_add _ _ _ dis,sum_union dis,card_union_of_disjoint dis,card_singleton] at h
    have sumq : ∑ i : R.FVert, (R.charge i : ℤ) =
        (∑ i ∈ R.fVerts, (M.load i : ℤ)) + ↑(∑ i ∈ R.fVerts, degIn M.Y {k} i) := by
      rw [Nat.cast_sum,← sum_add_distrib,
        sum_subtype R.fVerts (p := fun i => i ∈ R.fVerts) (fun _ => Iff.rfl)]
      apply sum_congr rfl
      intro i _
      rw [charge,bit_swap]
      rw [degIn_sum,sum_singleton]
      simp [bit]
    have edge : numEdges R.F = inducedEdges M.Y R.fVerts := rfl
    have lower := lo same
    have top := upper M
    have pf := pot_floor M {x} (by
      have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
      rw [card_singleton]; omega) (singleton_nonempty _)
    norm_num [excessCapK] at pf
    unfold ProperChargedRestriction.H at lower ⊢
    rw [edge,sumq] at lower ⊢
    rw [sum_singleton] at h
    omega
  · intro i
    have h := deg_compl M.Y {x,k} i.val
    rw [← eq,degIn_sum,sum_insert (by simp [hk.ne]),sum_singleton] at h
    have he : deg R.F i = degIn M.Y R.fVerts i.val := deg_ind _ _ _
    unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
    rw [he,charge,bit_swap M.Y k,bit_swap M.Y x]
    unfold bit
    omega

private lemma lower_outside {x y : M.Vert} {K : Finset M.Vert}
    (hx : M.IsIsolatedUnit x) (hy : M.Y.Adj x y) (hl : M.load y < M.load x)
    (hn : y ∉ K) (hc : K.card = 3) (hs : ∀ w ∈ K, DX M x w)
    (ht : M.Y.IsClique (K : Set M.Vert)) :
    (∀ w ∈ K, M.load w = 0) ∧ ∃ T : Finset M.Vert, T.card = 9 ∧ T ⊆ M.centers ∧
      ∀ w ∈ K, ∀ z ∈ T, M.Y.Adj w z := by
  classical
  obtain ⟨_,R,_,_,hv,hq,dem⟩ := single_lower hx.1 hy hl
  have sub : K ⊆ R.fVerts := fun w hw =>
    (hv w).mpr ⟨(hs w hw).2.ne',fun e => hn (e ▸ hw)⟩
  obtain ⟨U,hU,cl,mem⟩ := lift_triangle R hc ht sub
  have unit (i : R.FVert) (hi : i ∈ U) : R.IsCUnit i := by
    obtain ⟨hd,ha⟩ := hs _ ((mem i).mp hi)
    unfold ProperChargedRestriction.IsCUnit
    simp [dem,bit,ha,show M.demand i.val = 2 from hd]
  obtain ⟨_,_,_,_,A,hA,_,_,_,he,ha,_⟩ :=
    lower_neighbor_triangle_nine_centers M x y hx hy hl R hv hq U hU unit cl
  have high z (hz : z ∈ A) : 4 ≤ M.demand z := (ha z hz).1
  refine ⟨fun w hw => (he ⟨w,sub hw⟩ ((mem _).mpr hw)).2.1,
    A,hA,fun z hz => mem_filter.mpr ⟨mem_univ _,le_trans (by decide : (3 : ℤ) ≤ 4) (high z hz)⟩,?_⟩
  intro w hw z hz
  refine ((he ⟨w,sub hw⟩ ((mem _).mpr hw)).2.2 z ?_).mpr (.inr hz)
  intro hz'
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hz'
  have hd : M.demand i.val = 2 := (hs _ ((mem i).mp hi)).1
  have := high i.val hz
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}

private lemma no_four (R : ProperChargedRestriction M) (hs : 9 ≤ R.fVerts.card)
    (he : R.H ≤ 13) (A : Finset R.FVert) (w : R.FVert) (hw : R.IsCUnit w)
    (hu : ∀ i ∈ A, R.IsCUnit i) (ha : ∀ i ∈ A, i ≠ w → R.F.Adj i w) :
    A.card ≤ 3 := by
  classical
  let G := R.F.induce (R.cUnits : Set R.FVert)
  let b : ↥R.cUnits := ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  let B := {i : ↥R.cUnits // G.connectedComponentMk i = G.connectedComponentMk b}
  have eq (i : ↥R.cUnits) (hi : i.val ∈ A) : G.connectedComponentMk i = G.connectedComponentMk b := by
    by_cases h : i.val = w
    · rw [show i = b from Subtype.ext h]
    exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := G) (ha i.val hi h)
  let f : ↥A → B := fun i =>
    ⟨⟨i.val,mem_filter.mpr ⟨mem_univ _,hu i.val i.property⟩⟩,eq _ i.property⟩
  have h := Nat.card_le_card_of_injective f (fun i j e =>
    Subtype.ext (congrArg (fun k : B => k.val.val) e))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h.trans ((excess_thirteen_unit_component_le_three M R hs he).1 _)

end

namespace TwoLayerCompletion
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  (C : TwoLayerCompletion M)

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

private def original (ℓ : Fin 2) (d : (C.tri ℓ).graph.Dart) : Prop :=
  (C.layerGraph ℓ).Adj d.fst d.snd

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


private lemma mate_unique {x y z : M.Vert} (hx : M.IsUnitVert x)
    (hy : M.IsUnitVert y) (hz : M.IsUnitVert z) (hxy : M.Y.Adj x y)
    (hxz : M.Y.Adj x z) : y = z := by
  have h := (unit_sites_matching M).1 x hx
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at h
  exact congrArg Subtype.val (h.elim ⟨y, hy, hxy⟩ ⟨z, hz, hxz⟩)

private lemma whole {x : M.Vert} (hx : C.IsClosedUnit x) (l : Fin 2)
    (d : (C.tri l).graph.Dart) (hd : d.fst = x) (ho : C.original l d) :
    C.IsWhollyOriginalDart l d := by
  classical
  let A := (univ.filter fun e : (C.tri l).graph.Dart => e.fst = x).filter (C.original l)
  let B := univ.filter fun e : (C.tri l).graph.Dart =>
    e.fst = x ∧ C.IsWhollyOriginalDart l e
  have sub : B ⊆ A := by
    intro e h
    obtain ⟨he,hf⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩,hf.1⟩
  have eq : B = A := by
    apply eq_of_subset_of_card_le sub
    have h := hx.2.1
    unfold f fLayer whollyOriginalFacesAt at h
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.card_eq_fintype_card,
      Fintype.card_subtype] at h
    unfold A B
    rw [card_filter, C.orig_count]
    fin_cases l <;> simp only [Fin.zero_eta,Fin.isValue,Fin.reduceFinMk] <;> omega
  have h : d ∈ A := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,ho⟩
  rw [← eq] at h
  exact (mem_filter.mp h).2.2

private lemma link_step {x : M.Vert} (hx : C.IsClosedUnit x) (l : Fin 2)
    (d : (C.tri l).graph.Dart) (hd : d.fst = x) (ho : C.original l d) :
    let e := (C.tri l).map.rot⁻¹ d
    e.fst = x ∧ C.original l e ∧ (C.origLink l x).Adj d.snd e.snd ∧
    M.Y.Adj d.snd e.snd := by
  let φ := C.facePerm l
  have eq : (C.tri l).map.rot⁻¹ d = (φ (φ d)).symm := by
    apply (C.tri l).map.rot.injective
    rw [show (C.tri l).map.rot ((C.tri l).map.rot⁻¹ d) = d from Equiv.apply_symm_apply _ _]
    have h := C.face_cube l d
    change (C.tri l).map.rot (φ (φ d)).symm = _ at h
    exact h.symm
  have hf := C.whole hx l d hd ho
  have a : M.Y.Adj d.snd (φ (φ d)).fst := by
    rw [show (φ (φ d)).fst = (φ d).snd from C.face_src l _,
      ← show (φ d).fst = d.snd from C.face_src l _]
    exact layer_sub C l hf.2.1
  dsimp only
  rw [eq]
  exact ⟨(C.face_end l d).trans hd,hf.2.2.symm,
    ⟨a.ne,.inl ⟨d,hd,hf,rfl,rfl⟩⟩,a⟩

private lemma link_degree {x w : M.Vert} (hx : C.IsClosedUnit x) (l : Fin 2)
    (hw : (C.layerGraph l).Adj x w) : deg (C.origLink l x) w = 2 := by
  classical
  let d : (C.tri l).graph.Dart := ⟨(x,w),C.layer_le_tri l hw⟩
  let φ := C.facePerm l
  let a := (φ d).snd
  let b := (φ d.symm).snd
  have ne : a ≠ b := C.opposite_ne l d
  have hrot : φ d.symm = (C.tri l).map.rot d := by
    change (C.tri l).map.rot d.symm.symm = _
    rw [Dart.symm_symm]
  have hr : (φ d.symm).fst = x := C.face_src l _
  have ha : (C.origLink l x).Adj w a := by
    have h := C.whole hx l d rfl hw
    have na : w ≠ a := by
      have hh := (φ d).adj.ne
      rwa [show (φ d).fst = w from C.face_src l d] at hh
    exact ⟨na,.inl ⟨d,rfl,h,rfl,C.face_src l _⟩⟩
  have eq : (C.origLink l x).neighborFinset w = {a,b} := by
    ext v
    rw [mem_neighborFinset,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,(⟨e,hx',_,hw',hv⟩|⟨e,hx',_,hv,hw'⟩)⟩
      · have h : e = d := Dart.ext _ _ (Prod.ext hx' hw')
        subst e
        exact .inl (hv.symm.trans (C.face_src l _))
      · have h : φ (φ e) = d.symm :=
          Dart.ext _ _ (Prod.ext hw' ((C.face_end l e).trans hx'))
        have h' : φ d.symm = e := by rw [← h]; exact C.face_cube l e
        exact .inr (hv.symm.trans (congrArg (fun t : (C.tri l).graph.Dart => t.snd) h'.symm))
    · rintro (rfl|rfl)
      · exact ha
      · have horg : C.original l (φ d.symm) := by
          -- All successors of original darts are original by finiteness.
          let p := (C.tri l).map.rot⁻¹
          obtain ⟨n,hn⟩ := ((C.tri l).map.rot_single_cycle d (φ d.symm) hr.symm).inv.exists_nat_pow_eq
          have aux (m : ℕ) : ((p ^ m) d).fst = x ∧ C.original l ((p ^ m) d) := by
            induction m with
            | zero => exact ⟨rfl,hw⟩
            | succ m ih =>
              rw [pow_succ',Equiv.Perm.mul_apply]
              exact ⟨(C.link_step hx l _ ih.1 ih.2).1,(C.link_step hx l _ ih.1 ih.2).2.1⟩
          rw [← hn]
          exact (aux n).2
        have hh' := (C.link_step hx l _ hr horg).2.2.1
        rw [hrot,show (C.tri l).map.rot⁻¹ ((C.tri l).map.rot d) = d from Equiv.symm_apply_apply _ _] at hh'
        rw [show b = ((C.tri l).map.rot d).snd from congrArg (fun t : (C.tri l).graph.Dart => t.snd) hrot]
        exact hh'.symm
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree,
    eq,card_pair ne]

end TwoLayerCompletion

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {x y : M.Vert} {l : Fin 2}

private lemma link_info {a b : M.Vert} (h : (C.origLink l x).Adj a b) :
    (C.layerGraph l).Adj x a ∧ (C.layerGraph l).Adj x b ∧ M.Y.Adj a b := by
  have aux (d : (C.tri l).graph.Dart) (hd : d.fst = x) (ho : C.IsWhollyOriginalDart l d) :
      (C.layerGraph l).Adj x d.snd ∧ (C.layerGraph l).Adj x (C.facePerm l (C.facePerm l d)).fst ∧
        M.Y.Adj d.snd (C.facePerm l (C.facePerm l d)).fst := by
    subst x
    refine ⟨ho.1,?_,?_⟩
    · rw [← C.face_end l d]
      exact ho.2.2.symm
    · rw [C.face_src,← C.face_src l d]
      exact layer_sub C l ho.2.1
  rcases h with ⟨_,(⟨d,hd,ho,rfl,rfl⟩|⟨d,hd,ho,rfl,rfl⟩)⟩
  · exact aux d hd ho
  · obtain ⟨a,b,c⟩ := aux d hd ho
    exact ⟨b,a,c.symm⟩

-- A cut of a cycle with at least two vertices on each side cannot have
-- all its crossing edges incident to one vertex on the outside.
private lemma crosses {a b z : M.Vert} (hx : C.IsClosedUnit x)
    (ha : (C.layerGraph l).Adj x a) (hb : (C.layerGraph l).Adj x b)
    (P : M.Vert → Prop) (pa : P a) (pb : ¬ P b) (na : a ≠ z) (nb : b ≠ z) :
    ∃ u v, P u ∧ ¬ P v ∧ (C.origLink l x).Adj u v ∧ v ≠ z ∧ u ≠ z := by
  classical
  by_contra! bad
  let T := C.tri l
  let p := T.map.rot⁻¹
  have walk (d : T.graph.Dart) (hd : d.fst = x) (ho : C.original l d)
      (Q : Prop) (start : d.snd ≠ z → (P d.snd ↔ Q))
      (restart : ∀ e : T.graph.Dart, e.fst = x → e.snd = z → (C.layerGraph l).Adj x z →
        (P (p e).snd ↔ Q)) (w) (hw : (C.layerGraph l).Adj x w) (nw : w ≠ z) : P w ↔ Q := by
    let t : T.graph.Dart := ⟨(x,w),C.layer_le_tri l hw⟩
    obtain ⟨n,hn⟩ := (T.map.rot_single_cycle d t hd).inv.exists_nat_pow_eq
    have aux (m : ℕ) :
        let e := (p ^ m) d
        e.fst = x ∧ C.original l e ∧ (e.snd ≠ z → (P e.snd ↔ Q)) := by
      induction m with
      | zero => exact ⟨hd,ho,start⟩
      | succ m ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        let e := (p ^ m) d
        obtain ⟨h1,h2,h3⟩ := ih
        obtain ⟨h4,h5,h6,_⟩ := C.link_step hx l e h1 h2
        refine ⟨h4,h5,fun ne => ?_⟩
        by_cases h : e.snd = z
        · exact restart e h1 h (by rw [← h,← h1]; exact h2)
        refine Iff.trans ?_ (h3 h)
        exact ⟨fun u => Classical.byContradiction fun v => ne (bad _ _ u v h6.symm h),
          fun v => Classical.byContradiction fun u => h (bad _ _ v u h6 ne)⟩
    have h := aux n
    change (p ^ n) d = t at hn
    rw [hn] at h
    exact h.2.2 nw
  by_cases hz : (C.layerGraph l).Adj x z
  · let d : T.graph.Dart := ⟨(x,z),C.layer_le_tri l hz⟩
    have h := walk d rfl hz (P (p d).snd) (fun h => (h rfl).elim) (by
      intro e he he' _
      rw [show e = d from Dart.ext _ _ (Prod.ext he he')])
    exact pb ((h b hb nb).mpr ((h a ha na).mp pa))
  · let d : T.graph.Dart := ⟨(x,a),C.layer_le_tri l ha⟩
    exact pb ((walk d rfl ha (P a) (fun _ => Iff.rfl)
      (fun _ _ _ e => (hz e).elim) b hb nb).mpr pa)

private lemma same_clique (hm : M.IsMatedUnit x) {a b c : M.Vert}
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c)
    (hab : a = b ∨ M.Y.Adj a b) (hbc : M.Y.Adj b c) : a = c ∨ M.Y.Adj a c := by
  rcases hab with rfl|hab
  · exact .inr hbc
  exact ((double_neighborhood_link_bounds M x hm.1).2.2 (.inl hm) a b c
    ha hb hc hbc.ne hab hbc).symm

private noncomputable def boundary (C : TwoLayerCompletion M) (l : Fin 2) (x a : M.Vert) :=
  (M.centers.filter (M.Y.Adj x)).filter fun z =>
    ∃ u, DX M x u ∧ (a = u ∨ M.Y.Adj a u) ∧ (C.origLink l x).Adj u z

private lemma two_boundary (hx : C.IsClosedUnit x) (hm : M.IsMatedUnit x)
    {a b : M.Vert} (ha : (C.layerGraph l).Adj x a) (hb : (C.layerGraph l).Adj x b)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (ne : a ≠ b) (hn : ¬ M.Y.Adj a b) :
    2 ≤ (boundary C l x a).card := by
  classical
  let P := fun u => DX M x u ∧ (a = u ∨ M.Y.Adj a u)
  have pa : P a := ⟨⟨da,layer_sub C l ha⟩,.inl rfl⟩
  have pb : ¬ P b := fun h => h.2.elim ne hn
  have go (z) (az : a ≠ z) (bz : b ≠ z) : ∃ v ∈ boundary C l x a, v ≠ z := by
    obtain ⟨u,v,hu,hv,h,hnz,_⟩ := crosses hx ha hb P pa pb az bz
    have hvx := layer_sub C l (link_info h).2.1
    have huv := (link_info h).2.2
    have nd : M.demand v ≠ 2 := fun dv =>
      hv ⟨⟨dv,hvx⟩,same_clique hm pa.1 hu.1 ⟨dv,hvx⟩ hu.2 huv⟩
    have nu : M.demand v ≠ 1 := fun uv =>
      ((short_clique_boundary M).2 x v hm.1 uv hvx).1 u hu.1.1 ⟨hu.1.2,huv.symm⟩
    have pos := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).1
    exact ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by
      change 3 ≤ M.demand v; omega⟩,hvx⟩,u,hu.1,hu.2,h⟩,hnz⟩
  obtain ⟨z,hz,_⟩ := go x (layer_sub C l ha).ne' (layer_sub C l hb).ne'
  have dz : 3 ≤ M.demand z := (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
  unfold LoadedMinFailure.IsDoubleVert at da db
  obtain ⟨v,hv,hvz⟩ := go z (by rintro rfl; omega) (by rintro rfl; omega)
  exact (card_pair hvz).symm.le.trans (card_le_card (insert_subset hv (singleton_subset_iff.mpr hz)))

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {x y : M.Vert} {l t : Fin 2}

private lemma unique_layer {a : M.Vert} (hne : l ≠ t)
    (ha : (C.layerGraph l).Adj x a) (hb : (C.layerGraph t).Adj x a) : False := by
  have h := SimpleGraph.disjoint_left.mp C.layers_disjoint x a
  fin_cases l <;> fin_cases t
  · exact hne rfl
  · exact h ha hb
  · exact h hb ha
  · exact hne rfl

private lemma overlap_three {W : Type*} {A B T : Finset W} (ha : A ⊆ T)
    (hb : B ⊆ T) (ca : 2 ≤ A.card) (cb : 2 ≤ B.card) (ct : T.card = 3) :
    ∃ z ∈ A, z ∈ B := by
  classical
  by_contra! hn
  have hd : Disjoint A B := Finset.disjoint_left.mpr hn
  have := card_le_card (union_subset ha hb)
  rw [card_union_of_disjoint hd] at this
  omega

private noncomputable def wing (C : TwoLayerCompletion M) (l : Fin 2) (x : M.Vert) :=
  (NFinset (C.layerGraph l) x).filter M.IsDoubleVert

private lemma wing_sub (C : TwoLayerCompletion M) (l : Fin 2) (x : M.Vert) :
    ∀ w ∈ wing C l x, DX M x w :=
  fun _ hw => ⟨(mem_filter.mp hw).2,layer_sub C l (memN.mp (mem_filter.mp hw).1)⟩

private lemma wing_count (C : TwoLayerCompletion M) (hne : l ≠ t)
    (hm : M.IsMatedUnit x) (hc : (M.centers.filter (M.Y.Adj x)).card = 3) :
    (wing C l x).card + (wing C t x).card + M.load x = 7 := by
  classical
  obtain ⟨hu,y,hy,hxy⟩ := hm
  let A := univ.filter (DX M x)
  let T := M.centers.filter (M.Y.Adj x)
  have eq : A = wing C l x ∪ wing C t x := by
    ext w
    simp only [A,mem_filter,mem_univ,true_and,mem_union,wing,memN,DX]
    have h : M.Y.Adj x w ↔ (C.layerGraph l).Adj x w ∨ (C.layerGraph t).Adj x w := by
      rw [← C.layers_sup,sup_adj]
      fin_cases l <;> fin_cases t
      · exact (hne rfl).elim
      · rfl
      · exact or_comm
      · exact (hne rfl).elim
    tauto
  have dis : Disjoint (wing C l x) (wing C t x) :=
    Finset.disjoint_left.mpr fun _ a b =>
      unique_layer hne (memN.mp (mem_filter.mp a).1) (memN.mp (mem_filter.mp b).1)
  have dT : Disjoint A T := Finset.disjoint_left.mpr fun w a b => by
    have h : M.demand w = 2 := (mem_filter.mp a).2.1
    have g : 3 ≤ M.demand w := (mem_filter.mp (mem_filter.mp b).1).2
    omega
  have ny : y ∉ A ∪ T := by
    simp [A,T,DX,LoadedMinFailure.centers,LoadedMinFailure.IsCenterVert,
      LoadedMinFailure.IsDoubleVert,show M.demand y = 1 from hy]
  have e : NFinset M.Y x = insert y (A ∪ T) := by
    ext w
    simp only [A,T,memN,mem_insert,mem_union,LoadedMinFailure.centers,mem_filter,
      mem_univ,true_and,DX,LoadedMinFailure.IsDoubleVert,LoadedMinFailure.IsCenterVert]
    constructor
    · intro h
      by_cases hw : M.demand w = 1
      · exact .inl (TwoLayerCompletion.mate_unique hu hw hy h hxy)
      have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 w).1
      exact .inr (if e : M.demand w = 2 then .inl ⟨e,h⟩ else .inr ⟨by omega,h⟩)
    · rintro (rfl|h|h)
      · exact hxy
      · exact h.2
      · exact h.2
  have hh := cardN M.Y x
  rw [e,card_insert_of_notMem ny,card_union_of_disjoint dT,eq,card_union_of_disjoint dis] at hh
  change T.card = 3 at hc
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hu
  omega

private lemma wing_geometry (hx : C.IsClosedUnit x) (hy : M.IsUnitVert y)
    (hxy : (C.layerGraph l).Adj x y) (hne : l ≠ t)
    (hc : (M.centers.filter (M.Y.Adj x)).card = 3) :
    M.Y.IsClique (wing C t x : Set M.Vert) ∧
    (4 ≤ (wing C l x).card →
      (∀ z ∈ M.centers.filter (M.Y.Adj x), (C.layerGraph l).Adj x z) ∧
      ∃ r ∈ wing C l x, ∃ s ∈ wing C l x, ∃ z : M.Vert,
        r ≠ s ∧ ¬ M.Y.Adj r s ∧ M.IsCenterVert z ∧ M.Y.Adj x z ∧ M.Y.Adj r z ∧ M.Y.Adj s z) := by
  classical
  have hm : M.IsMatedUnit x := ⟨hx.1,y,hy,layer_sub C l hxy⟩
  let F := NFinset (C.origLink l x) y
  let T := M.centers.filter (M.Y.Adj x)
  have cf : F.card = 2 := (cardN _ _).trans (C.link_degree hx l hxy)
  have layer (z) (hz : z ∈ F) := (link_info (memN.mp hz)).2.1
  have sub : F ⊆ T := by
    intro z hz
    have a := layer_sub C l (layer z hz)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,((unit_edge_loads_le_one M).1 x y
      hx.1 hy (layer_sub C l hxy)).2.2 z a (link_info (memN.mp hz)).2.2⟩,a⟩
  constructor
  · intro a ha b hb ne
    by_contra hn
    obtain ⟨z,hz,hz'⟩ := overlap_three sub (filter_subset _ _)
      cf.ge (two_boundary hx hm (memN.mp (mem_filter.mp ha).1) (memN.mp (mem_filter.mp hb).1)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2 ne hn) hc
    obtain ⟨u,_,_,hu⟩ := (mem_filter.mp hz').2
    exact unique_layer hne (layer z hz) (link_info hu).2.1
  intro h4
  have notcl : ¬ M.Y.IsClique (wing C l x : Set M.Vert) := fun h =>
    (show ¬ (wing C l x).card ≤ 3 by omega)
      (unit_double_neighbors_clique_le_three M x hx.1 _ (wing_sub C l x) h)
  unfold SimpleGraph.IsClique Set.Pairwise at notcl
  push Not at notcl
  obtain ⟨a,ha,b,hb,ne,hn⟩ := notcl
  have h1 := memN.mp (mem_filter.mp ha).1
  have h2 := memN.mp (mem_filter.mp hb).1
  have da := (mem_filter.mp ha).2
  have db := (mem_filter.mp hb).2
  obtain ⟨z,hz,hz'⟩ := overlap_three (filter_subset _ _) (filter_subset _ _)
    (two_boundary hx hm h1 h2 da db ne hn)
    (two_boundary hx hm h2 h1 db da ne.symm (fun h => hn h.symm)) hc
  obtain ⟨zt,r,dr,ar,rz⟩ := mem_filter.mp hz
  obtain ⟨_,s,ds,bs,sz⟩ := mem_filter.mp hz'
  have dz : M.IsCenterVert z := (mem_filter.mp (mem_filter.mp zt).1).2
  have xz := (link_info rz).2.1
  have na : ¬ (r = s ∨ M.Y.Adj r s) := by
    intro h
    have as : a = s ∨ M.Y.Adj a s := by
      rcases h with rfl|h
      · exact ar
      exact same_clique hm (wing_sub C l x a ha) dr ds ar h
    rcases bs with rfl|bs
    · exact as.elim ne hn
    exact (same_clique hm (wing_sub C l x a ha) ds (wing_sub C l x b hb) as bs.symm).elim ne hn
  have rs : r ≠ s := fun e => na (.inl e)
  refine ⟨?_,r,mem_filter.mpr ⟨memN.mpr (link_info rz).1,dr.1⟩,
    s,mem_filter.mpr ⟨memN.mpr (link_info sz).1,ds.1⟩,z,rs,fun h => na (.inr h),
    dz,layer_sub C l xz,(link_info rz).2.2,(link_info sz).2.2⟩
  have nz : z ∉ F := by
    intro hz
    have le := card_le_card (show ({r,s,y} : Finset M.Vert) ⊆ NFinset (C.origLink l x) z by
      simp only [insert_subset_iff,singleton_subset_iff,memN]
      exact ⟨rz.symm,sz.symm,(memN.mp hz).symm⟩)
    rw [cardN,C.link_degree hx l xz] at le
    simp [rs,dx_ne_unit dr hy,dx_ne_unit ds hy] at le
  have eq : insert z F = T := eq_of_subset_of_card_le (insert_subset zt sub)
    (by rw [card_insert_of_notMem nz,cf]; exact hc.le)
  intro w hw
  change w ∈ T at hw
  rw [← eq] at hw
  rcases mem_insert.mp hw with rfl|hw
  · exact xz
  · exact layer w hw

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x y r s : M.Vert} {K : Finset M.Vert}

private lemma no_unit {w : M.Vert} (h : DX M x w) : ¬ M.IsUnitVert w :=
  fun hu => dx_ne_unit h hu rfl

private lemma third (hc : K.card = 3) {a b : M.Vert} :
    ∃ c ∈ K, c ≠ a ∧ c ≠ b := by
  classical
  by_contra! h
  have sub : K ⊆ ({a,b} : Finset M.Vert) := by
    intro c h'
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (h c h')
  have := card_le_card sub
  have := card_insert_le a ({b} : Finset M.Vert)
  rw [card_singleton] at this
  omega

lemma no_touch {w : M.Vert} (hx : M.IsUnitVert x) (hc : K.card = 3)
    (hs : ∀ i ∈ K, DX M x i) (ht : M.Y.IsClique (K : Set M.Vert))
    (dw : DX M x w) (hw : w ∉ K) (i) (hi : i ∈ K) : ¬ M.Y.Adj w i := by
  classical
  intro e
  have all (j) (hj : j ∈ K) : M.Y.Adj w j := by
    by_cases ij : i = j
    · exact ij ▸ e
    by_contra hn
    have wj : w ≠ j := fun h => hw (h.symm ▸ hj)
    obtain ⟨_,_,no,_⟩ := master_nonedge_merger_suppression M x i w j ∅ hx
      (hs i hi).1 (hs i hi).2 wj hn dw.2 (hs j hj).2 e.symm (ht hi hj ij)
      (by simp) (by simp)
    obtain ⟨k,hk,ki,kj⟩ := third (a := i) (b := j) hc
    exact no k (fun h => hw (h ▸ hk)) kj (hs k hk).1 ⟨(hs k hk).2,ht hi hk ki.symm⟩
  have bound := unit_double_neighbors_clique_le_three M x hx (insert w K)
    (by
      intro v h
      rcases mem_insert.mp h with rfl|hv
      · exact dw
      · exact hs v hv) (by
      intro a ha b hb ne
      rcases mem_insert.mp ha with rfl|haK <;> rcases mem_insert.mp hb with rfl|hbK
      · exact (ne rfl).elim
      · exact all b hbK
      · exact (all a haK).symm
      · exact ht haK hbK ne)
  rw [card_insert_of_notMem hw,hc] at bound
  omega

lemma other_two (hc : K.card = 3) (hr : r ∈ K) :
    ∃ a ∈ K, ∃ b ∈ K, a ≠ r ∧ b ≠ r ∧ a ≠ b := by
  classical
  obtain ⟨a,b,ab,h⟩ := card_eq_two.mp (show (K.erase r).card = 2 by
    rw [card_erase_of_mem hr,hc])
  obtain ⟨na,ha⟩ := mem_erase.mp (show a ∈ K.erase r by simp [h])
  obtain ⟨nb,hb⟩ := mem_erase.mp (show b ∈ K.erase r by simp [h])
  exact ⟨a,ha,b,hb,na,nb,ab⟩

private lemma mate_demand (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (hxy : M.Y.Adj x y)
    (dr : DX M x r) (ds : DX M x s) (hrs : r ≠ s)
    (R : ProperChargedRestriction M)
    (hv : ∀ u, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y ∧ u ≠ r ∧ u ≠ s)
    (i : R.FVert) (di : DX M x i.val)
    (hq : R.charge i = M.load i.val + (bit M.Y r i.val + bit M.Y s i.val)) : R.IsCUnit i := by
  have hn : ¬ M.Y.Adj y i.val := fun h =>
    ((short_clique_boundary M).2 x y hx hy hxy).1 _ di.1 ⟨di.2,h⟩
  unfold ProperChargedRestriction.IsCUnit
  rw [four_demand R hxy hrs dr.2 ds.2 (dx_ne_unit dr hy).symm (dx_ne_unit ds hy).symm hv i hq]
  simp [bit,hn,di.2,show M.demand i.val = 2 from di.1]

-- Mark one triangle member and a double in a different component. If the
-- other two members have positive load, their residual edge excludes H = 12.
lemma mark_bound (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (hxy : M.Y.Adj x y)
    (hn : 13 ≤ M.verts.card) (hc : K.card = 3)
    (hs : ∀ i ∈ K, DX M x i) (ht : M.Y.IsClique (K : Set M.Vert))
    (hp : ∀ i ∈ K, 0 < M.load i) (hr : r ∈ K) (ds : DX M x s) (ns : s ∉ K) :
    M.load r = 1 ∧ M.load s = 0 := by
  classical
  have dr := hs r hr
  have hrs : r ≠ s := fun e => ns (e ▸ hr)
  obtain ⟨R,hH,hlo,_,hv,hq,_⟩ := matched_unit_pair_path_endpoints_zero M x y r s
    hx hy hxy (no_unit dr) (no_unit ds) hrs
      (fun h => no_touch hx hc hs ht ds ns r hr h.symm) dr.2 ds.2
  have mem (i) (hi : i ∈ K) (ne : i ≠ r) : i ∈ R.fVerts :=
    (hv i).mpr ⟨(hs i hi).2.ne',dx_ne_unit (hs i hi) hy,ne,fun e => ns (e ▸ hi)⟩
  have unit (i : R.FVert) (hi : i.val ∈ K) :=
    mate_demand hx hy hxy dr ds hrs R hv i (hs _ hi) (hq i)
  have hne : R.H ≠ 12 := by
    intro h
    obtain ⟨a,ha,b,hb,ar,br,ab⟩ := other_two hc hr
    let u : R.FVert := ⟨a,mem a ha ar⟩
    let v : R.FVert := ⟨b,mem b hb br⟩
    have bd := (((excess_thirteen_no_unit_k8_and_edge_charge M R (four_size R hv hn)
      (by omega)).2 h).1 u v (unit u ha) (unit v hb) (ht ha hb ab)).1
    rw [hq] at bd
    simp only [u,ht hr ha ar.symm,↓reduceIte] at bd
    have := hp a ha
    omega
  have := upper M
  have := hp r hr
  omega

private lemma opposite_size {C : TwoLayerCompletion M} {l t : Fin 2}
    (hx : C.IsClosedUnit x) (hy : M.IsUnitVert y)
    (hxy : (C.layerGraph l).Adj x y) (hne : l ≠ t)
    (hc : (M.centers.filter (M.Y.Adj x)).card = 3) :
    (wing C t x).card = 3 ∧ M.Y.IsClique (wing C t x : Set M.Vert) ∧
    M.load x = 0 ∧ (wing C l x).card = 4 ∧ IsFullDoubleTriangleLink C x t (wing C t x) := by
  classical
  have a := layer_sub C l hxy
  have hm : M.IsMatedUnit x := ⟨hx.1,y,hy,a⟩
  have count := wing_count C hne hm hc
  obtain ⟨hcl,geom⟩ := wing_geometry hx hy hxy hne hc
  have le := unit_double_neighbors_clique_le_three M x hx.1 _ (wing_sub C t x) hcl
  have low := ((unit_edge_loads_le_one M).1 x y hx.1 hy a).1
  have full (h4 : 4 ≤ (wing C l x).card) (w : M.Vert) :
      (C.layerGraph t).Adj x w ↔ w ∈ wing C t x := by
    refine ⟨fun hw => mem_filter.mpr ⟨memN.mpr hw,?_⟩,fun hw => memN.mp (mem_filter.mp hw).1⟩
    have e := layer_sub C t hw
    have nu : M.demand w ≠ 1 := fun hu =>
      unique_layer hne hxy ((TwoLayerCompletion.mate_unique hx.1 hu hy e a) ▸ hw)
    have nt : ¬ 3 ≤ M.demand w := fun hz =>
      unique_layer hne ((geom h4).1 w (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,e⟩)) hw
    have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 w).1
    change M.demand w = 2
    omega
  have eq : (wing C t x).card = 3 := by
    by_cases h4 : 4 ≤ (wing C l x).card
    · have pos : 0 < deg (C.layerGraph t) x := by
        fin_cases t
        · exact hx.2.2.1
        · exact hx.2.2.2
      rw [← cardN] at pos
      obtain ⟨w,hw⟩ := card_pos.mp pos
      have ha := memN.mp hw
      let S := NFinset (C.origLink t x) w
      have sub : insert w S ⊆ wing C t x := insert_subset ((full h4 w).mp ha)
        (fun i hi => (full h4 i).mp (link_info (memN.mp hi)).2.1)
      have h := card_le_card sub
      rw [card_insert_of_notMem (show w ∉ S from fun h => (memN.mp h).ne rfl),
        show S.card = 2 from (cardN _ _).trans (C.link_degree hx t ha)] at h
      omega
    omega
  have hl : M.load x = 0 := by
    by_contra! nz
    have hp (w) (hw : DX M x w) : 0 < M.load w :=
      ((short_clique_boundary M).2 x y hx.1 hy a).2 (by omega) w (dx_ne_unit hw hy) hw.2
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (wing C l x).card by omega)
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (wing C t x).card by omega)
    have size := large_order C x ((unit_edge_loads_le_one M).2.1 x hm) hc.ge
    have ds := wing_sub C l x s hs
    have := (mark_bound hx.1 hy a size eq (wing_sub C t x) hcl
      (fun i hi => hp _ (wing_sub C t x i hi)) hr ds (fun h =>
        unique_layer hne (memN.mp (mem_filter.mp hs).1) (memN.mp (mem_filter.mp h).1))).2
    have := hp s ds
    omega
  have h4 : (wing C l x).card = 4 := by omega
  exact ⟨eq,hcl,hl,h4,eq,full h4.ge,
    fun w hw => ⟨(wing_sub C t x w hw).1,C.link_degree hx t ((full h4.ge w).mpr hw)⟩,hcl⟩

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x y r s z : M.Vert} {K : Finset M.Vert}

private lemma excess_drop (R S : ProperChargedRestriction M)
    (eq : R.fVerts = S.fVerts) (hz : z ∈ R.fVerts) (p : M.Vert → ℕ)
    (hr : ∀ i : R.FVert, R.charge i + (if i.val = z then 1 else 0) = p i.val)
    (hs : ∀ i : S.FVert, S.charge i = p i.val) :
    R.H + 1 = S.H := by
  classical
  have edge : numEdges R.F = numEdges S.F := congrArg (inducedEdges M.Y) eq
  have h1 : ∑ i : R.FVert, (R.charge i : ℤ) + 1 = ∑ i ∈ R.fVerts, (p i : ℤ) := by
    let a : R.FVert := ⟨z,hz⟩
    have e (i : R.FVert) : (p i.val : ℤ) =
        (R.charge i : ℤ) + (if i = a then 1 else 0) := by
      rw [← hr i]
      have iff : i = a ↔ i.val = z := Subtype.ext_iff
      simp only [Nat.cast_add,iff]
      split <;> simp
    rw [sum_subtype R.fVerts (p := fun i => i ∈ R.fVerts) (fun _ => Iff.rfl)]
    simp only [e,sum_add_distrib]
    simp
    infer_instance
  have h2 : ∑ i : S.FVert, (S.charge i : ℤ) = ∑ i ∈ S.fVerts, (p i : ℤ) := by
    simp_rw [hs]
    rw [sum_subtype S.fVerts (p := fun i => i ∈ S.fVerts) (fun _ => Iff.rfl)]
  have ec := congrArg Finset.card eq
  have es := congrArg (fun A : Finset M.Vert => ∑ i ∈ A, (p i : ℤ)) eq
  unfold ProperChargedRestriction.H
  omega

-- Successively delete the two unloaded marks, exempting x and their
-- common center at the second deletion. Exactly the mate pair releases.
private lemma exempt_center (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (hxy : M.Y.Adj x y)
    (dr : DX M x r) (ds : DX M x s) (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (dz : M.IsCenterVert z) (xz : M.Y.Adj x z) (rz : M.Y.Adj r z) (sz : M.Y.Adj s z)
    (hs : M.load s = 0) :
    ∃ R : ProperChargedRestriction M, R.H ≤ 13 ∧
      (∀ i, i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ y ∧ i ≠ r ∧ i ≠ s) ∧
      ∀ i : R.FVert, i.val ≠ z →
        R.charge i = M.load i.val + (bit M.Y r i.val + bit M.Y s i.val) := by
  classical
  let B : Finset M.Vert := {s,r}
  have hf := omit_pair M x z r s xz dr.2 ds.2 sz.symm {r} (by simp)
    (by simp [hrs.symm]) (by simp)
    (by rw [degIn_sum,sum_singleton,ite_eq_right (fun h => hn h.symm)]) hs
    (by rw [degIn_sum,sum_singleton,ite_eq_left rz.symm]; omega) (by
      have h := omit_clique M ∅ r ∅ (by simp) (by simp) (by simp) (by simp)
        (by simpa only [degIn_sum,sum_empty,add_zero] using initial M)
      simpa using h)
  obtain ⟨A,U,R,hv,hq,hsub,_,hsize,hp,_,step⟩ :=
    cascade M B {x,z} (by simp [B,hrs.symm]) (by simp [B])
      (by simp [B,ds.2,sz.symm]) hf
  have xu := step x (by simp [B,dr.2.ne,ds.2.ne]) (by simp [show M.demand x = 1 from hx])
  have yu := step y (by simp [B,(dx_ne_unit dr hy).symm,(dx_ne_unit ds hy).symm]) (by
    have := one_deg M xu hxy.symm
    unfold LoadedMinFailure.IsUnitVert at hy
    split <;> omega)
  have floor := pot_floor M A hsize ⟨x,hsub xu⟩
  unfold excessCapK at floor
  simp [B,hrs.symm] at hp
  have eq : ({x,y} : Finset M.Vert) = U := eq_of_subset_of_card_le
    (insert_subset xu (singleton_subset_iff.mpr yu)) (by
      rw [card_pair hxy.ne]
      have := card_le_card hsub
      omega)
  have verts (i) : i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ y ∧ i ≠ r ∧ i ≠ s := by
    rw [hv,← eq]
    simp [B]
    tauto
  obtain ⟨S,_,_,he,hv',hq',_⟩ := matched_unit_pair_path_endpoints_zero M x y r s hx hy hxy
    (no_unit dr) (no_unit ds) hrs hn dr.2 ds.2
  let p := fun i => M.load i + (bit M.Y r i + bit M.Y s i)
  have charge (i : R.FVert) : R.charge i + (if i.val = z then 1 else 0) = p i.val := by
    have ix := ((verts _).mp i.property).1
    rw [hq]
    simp only [p,B,degIn_sum,sum_insert (by simp [hrs.symm] : s ∉ ({r} : Finset M.Vert)),
      sum_singleton,mem_insert,mem_singleton,ix,false_or,bit,adj_comm (u := r) (v := i.val),adj_comm (u := s) (v := i.val)]
    by_cases h : i.val = z
    · simp [h,rz.symm,sz.symm,add_assoc]
    · simp [h,add_comm]
  have zy : z ≠ y := by
    unfold LoadedMinFailure.IsCenterVert at dz
    unfold LoadedMinFailure.IsUnitVert at hy
    rintro rfl; omega
  have h := excess_drop R S (by ext i; rw [verts,hv'])
    ((verts z).mpr ⟨xz.ne',zy,rz.ne',sz.ne'⟩) p charge hq'
  exact ⟨R,by omega,verts,fun i ne => by simpa [ne] using charge i⟩

private lemma positive_impossible (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (hxy : M.Y.Adj x y)
    (size : 13 ≤ M.verts.card) (hc : K.card = 3)
    (sub : ∀ i ∈ K, DX M x i) (ht : M.Y.IsClique (K : Set M.Vert))
    (hp : ∀ i ∈ K, 0 < M.load i)
    (dr : DX M x r) (ds : DX M x s) (nr : r ∉ K) (ns : s ∉ K)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (dz : M.IsCenterVert z) (xz : M.Y.Adj x z) (rz : M.Y.Adj r z) (sz : M.Y.Adj s z)
    (W : Finset M.Vert) (cw : W.card = 4) (dw : ∀ w ∈ W, DX M x w ∧ w ∉ K) : False := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by omega)
  have bound := mark_bound hx hy hxy size hc sub ht hp ha ds ns
  obtain ⟨R,he,hv,hq⟩ := exempt_center hx hy hxy dr ds hrs hn dz xz rz sz bound.2
  have subR : K ⊆ R.fVerts := fun i hi => (hv i).mpr
    ⟨(sub i hi).2.ne',dx_ne_unit (sub i hi) hy,fun e => nr (e ▸ hi),fun e => ns (e ▸ hi)⟩
  obtain ⟨U,cu,cl,mem⟩ := lift_triangle R hc ht subR
  have q (i : R.FVert) (hi : i ∈ U) : R.charge i = M.load i.val := by
    have hi' := (mem i).mp hi
    have ne : i.val ≠ z := by
      have hd : M.demand i.val = 2 := (sub _ hi').1
      unfold LoadedMinFailure.IsCenterVert at dz
      intro e; rw [e] at hd; omega
    rw [hq i ne]
    simp [bit,no_touch hx hc sub ht dr nr _ hi',no_touch hx hc sub ht ds ns _ hi']
  have units (i : R.FVert) (hi : i ∈ U) : R.IsCUnit i ∧ 1 ≤ R.charge i := by
    have hi' := (mem i).mp hi
    refine ⟨mate_demand hx hy hxy dr ds hrs R hv i (sub _ hi') ?_,by rw [q i hi]; exact hp _ hi'⟩
    rw [q i hi]
    simp [bit,no_touch hx hc sub ht dr nr _ hi',no_touch hx hc sub ht ds ns _ hi']
  let A := W \ {r,s}
  let T := { w : R.FVert // w ∉ U ∧ ∀ o ∈ U, ¬ R.F.Adj w o }
  have lift (w : ↥A) : ∃ t : T, t.val.val = w.val := by
    obtain ⟨hw,ne⟩ := mem_sdiff.mp w.property
    obtain ⟨d,n⟩ := dw _ hw
    simp only [mem_insert,mem_singleton,not_or] at ne
    let i : R.FVert := ⟨w.val,(hv _).mpr ⟨d.2.ne',dx_ne_unit d hy,ne.1,ne.2⟩⟩
    exact ⟨⟨i,fun h => n ((mem i).mp h),fun o h => no_touch hx hc sub ht d n _ ((mem o).mp h)⟩,rfl⟩
  choose f hf using lift
  have hcard : 2 ≤ Nat.card T := by
    have h := Nat.card_le_card_of_injective f (fun u v h => Subtype.ext
      ((hf u).symm.trans ((congrArg (fun t : T => t.val.val) h).trans (hf v))))
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
    have h' := le_card_sdiff ({r,s} : Finset M.Vert) W
    rw [cw,card_pair hrs] at h'
    exact h'.trans h
  let i : R.FVert := ⟨a,subR ha⟩
  have hi := (mem i).mpr ha
  have e := (((two_unit_triangles_excess_ge_eighteen M).1 R U cu cl units).2 he hcard i hi).1
  rw [q i hi] at e
  exact (by decide : (1 : ℕ) ≠ 2) (bound.1.symm.trans e)

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x y r s : M.Vert} {K : Finset M.Vert}

-- Outside two nonadjacent marks, removing the mate edge costs nine
-- potential. At least two more vertices cost at least another nine.
private lemma mate_floor (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (hxy : M.Y.Adj x y)
    (dr : DX M x r) (ds : DX M x s) (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (A : Finset M.Vert) (ha : 4 ≤ A.card) (xa : x ∈ A) (ya : y ∈ A)
    (ra : r ∉ A) (sa : s ∉ A) : 18 ≤ M.potential A := by
  classical
  obtain ⟨R,_,_,_,hv,hq,_⟩ := matched_unit_pair_path_endpoints_zero M x y r s
    hx hy hxy (no_unit dr) (no_unit ds) hrs hn dr.2 ds.2
  let B := univ.filter fun i : R.FVert => i.val ∈ A
  let f : R.FVert ↪ M.Vert := Function.Embedding.subtype _
  let E : Finset M.Vert := {x,y}
  have eq : A = B.image f ∪ E := by
    ext i
    constructor
    · intro hi
      by_cases e : i = x ∨ i = y
      · exact mem_union_right _ (by simpa [E] using e)
      push Not at e
      have ir := (hv i).mpr ⟨e.1,e.2,fun h => ra (h ▸ hi),fun h => sa (h ▸ hi)⟩
      exact mem_union_left _ (mem_image.mpr ⟨⟨i,ir⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
    · intro hi
      rcases mem_union.mp hi with h|h
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hw).2
      · exact (show E ⊆ A from insert_subset xa (singleton_subset_iff.mpr ya)) h
  have dis : Disjoint (B.image f) E := by
    apply Finset.disjoint_left.mpr
    intro i hi
    obtain ⟨w,_,rfl⟩ := mem_image.mp hi
    obtain ⟨h1,h2,_⟩ := (hv _).mp w.property
    simp [E,f,h1,h2]
  have ce : E.card = 2 := card_pair hxy.ne
  have c := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_image_of_injective _ f.injective,ce] at c
  have demand (i : R.FVert) : R.cDemand i = M.demand (f i) - degIn M.Y E (f i) := by
    rw [four_demand R hxy hrs dr.2 ds.2 (dx_ne_unit dr hy).symm (dx_ne_unit ds hy).symm
      hv i (hq i),degIn_sum,sum_insert (by simp [hxy.ne] : x ∉ ({y} : Finset M.Vert)),sum_singleton]
    rw [bit_swap M.Y x,bit_swap M.Y y]
    change _ = M.demand i.val - ((if M.Y.Adj i.val x then 1 else 0) +
      (if M.Y.Adj i.val y then 1 else 0) : ℕ)
    unfold bit
    omega
  have floor := ((master_charged_restriction_floor M).2 R).2.1 B
  have bound : 9 ≤ R.piPot B := by
    by_cases e : B.card = 2
    · exact floor.2.1 e
    have := floor.2.2.1 (by omega)
    omega
  have small := edge_le M.Y E
  rw [ce] at small
  have se : ∑ i ∈ E, M.demand i = 2 := by
    simp [E,hxy.ne,show M.demand x = 1 from hx,show M.demand y = 1 from hy]
  unfold LoadedMinFailure.potential
  rw [eq,card_union_of_disjoint dis,card_image_of_injective _ f.injective,ce,
    edge_add _ _ _ dis,edges_image (G := R.F) f (fun _ _ => Iff.rfl),
    sum_union dis,se,sum_image f.injective.injOn,sum_image f.injective.injOn]
  unfold ProperChargedRestriction.piPot at bound
  simp only [demand,sum_sub_distrib,← Nat.cast_sum] at bound
  change inducedEdges M.Y E ≤ 1 at small
  omega

private lemma force_contact {b c v : M.Vert} (hx : M.IsUnitVert x) (hy : M.IsUnitVert y)
    (hxy : M.Y.Adj x y) (dr : DX M x r) (ds : DX M x s) (db : DX M x b) (dc : DX M x c)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hl : M.load s = 0)
    (bs : M.Y.Adj b s) (bc : M.Y.Adj b c) (br : b ≠ r) (cr : c ≠ r) (cs : c ≠ s)
    (bv : M.Y.Adj b v) (vx : v ≠ x) (vc : v ≠ c) (vs : v ≠ s) (vr : v ≠ r) :
    M.Y.Adj s v := by
  classical
  by_contra nsv
  have vy : v ≠ y := by
    intro e
    subst v
    exact ((short_clique_boundary M).2 x y hx hy hxy).1 b db.1 ⟨db.2,bv.symm⟩
  let B : Finset M.Vert := {r,v}
  have hf := omit_pair M x b r s db.2 dr.2 ds.2 bs B (by simp [B])
    (by simp [B,hrs.symm,vs.symm]) (by simp [B,vr.symm])
    (by rw [degIn_sum,sum_insert (by simp [vr.symm]),sum_singleton,
            ite_eq_right (fun h => hn h.symm),ite_eq_right nsv])
    hl (by have := one_deg M (show v ∈ B by simp [B]) bv; omega) (delete_two M r v vr.symm)
  obtain ⟨A,U,_,_,_,sub,dis,_,hp,_,step⟩ := cascade M (insert s B) {x,b}
    (by simp [B,hrs.symm,vs.symm,vr.symm]) (by simp)
    (by simp [ds.2,bs]) hf
  have xu := step x (by simp [B,ds.2.ne,dr.2.ne,vx.symm]) (by simp [show M.demand x = 1 from hx])
  have yu := step y (by simp [B,(dx_ne_unit ds hy).symm,(dx_ne_unit dr hy).symm,vy.symm]) (by
    have := one_deg M xu hxy.symm
    unfold LoadedMinFailure.IsUnitVert at hy
    split <;> omega)
  have bu := step b (by simp [B,bs.ne,br,bv.ne]) (by
    have := one_deg M xu db.2.symm
    simp only [show M.demand b = 2 from db.1,mem_insert,mem_singleton,or_true,↓reduceIte]
    omega)
  have cu := step c (by simp [B,cs,cr,vc.symm]) (by
    have := two_deg M xu bu db.2.ne dc.2.symm bc.symm
    have : M.demand c = 2 := dc.1
    split <;> omega)
  have hcard := card_le_card (show ({x,y,b,c} : Finset M.Vert) ⊆ A by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨sub xu,sub yu,sub bu,sub cu⟩)
  simp [hxy.ne,db.2.ne,dc.2.ne,(dx_ne_unit db hy).symm,(dx_ne_unit dc hy).symm,bc.ne] at hcard
  have := mate_floor hx hy hxy dr ds hrs hn A hcard (sub xu) (sub yu)
    (Finset.disjoint_right.mp dis (by simp [B])) (Finset.disjoint_right.mp dis (by simp))
  simp [B,hrs.symm,vs.symm,vr.symm] at hp
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x y r : M.Vert} {K : Finset M.Vert}

lemma unloaded (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (hxy : M.Y.Adj x y)
    (hc : K.card = 3) (sub : ∀ i ∈ K, DX M x i) (ht : M.Y.IsClique (K : Set M.Vert))
    (dr : DX M x r) (nr : r ∉ K) (zero : ∃ s ∈ K, M.load s = 0) :
    (∀ i ∈ K, M.load i = 0) ∧ ∃ T : Finset M.Vert,
      T.card = 9 ∧ T ⊆ M.centers ∧ ∀ i ∈ K, ∀ z ∈ T, M.Y.Adj i z := by
  classical
  obtain ⟨b,hb,hb0⟩ := zero
  have ne (i) (hi : i ∈ K) : i ≠ r := fun e => nr (e ▸ hi)
  have miss := no_touch hx hc sub ht dr nr
  have db := sub b hb
  have hz (i) (hi : i ∈ K) : M.load i = 0 := by
    by_cases h : i = b
    · exact h.symm ▸ hb0
    obtain ⟨c,hh,ci,cb⟩ := third (a := i) (b := b) hc
    have di := sub i hi
    have dc := sub c hh
    exact propagate_zero M x i r b c hx di.1 dc.1 di.2 dc.2 (ht hi hh ci.symm)
      dr.2 db.2 (ht hi hb h) (ne b hb).symm (ne i hi) (ne c hh) cb (miss b hb) hb0
  let E := insert x (K.erase b)
  let T := NFinset M.Y b \ E
  have xn : x ∉ K := fun h => (sub x h).2.ne rfl
  have ce : E.card = 3 := by
    rw [show E = insert x (K.erase b) from rfl,card_insert_of_notMem (by simp [xn]),
      card_erase_of_mem hb,hc]
  have se : E ⊆ NFinset M.Y b := by
    apply insert_subset (memN.mpr db.2.symm)
    intro i hi
    exact memN.mpr (ht hb (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm)
  have nine : T.card = 9 := by
    unfold T
    rw [card_sdiff_of_subset se,ce,cardN]
    have h : M.demand b = 2 := db.1
    unfold LoadedMinFailure.demand at h
    omega
  have outside (v) (hv : v ∈ T) : M.Y.Adj b v ∧ v ≠ x ∧ v ∉ K ∧ v ≠ r := by
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    have bv := memN.mp h
    exact ⟨bv,fun e => n (mem_insert.mpr (.inl e)),
      fun k => n (mem_insert_of_mem (mem_erase.mpr ⟨bv.ne',k⟩)),
      fun e => miss b hb (e ▸ bv.symm)⟩
  have common (i) (hi : i ∈ K) (v) (hv : v ∈ T) : M.Y.Adj i v := by
    obtain ⟨bv,vx,vk,vr⟩ := outside v hv
    by_cases e : b = i
    · exact e ▸ bv
    obtain ⟨c,hc',cb,ci⟩ := third (a := b) (b := i) hc
    exact force_contact hx hy hxy dr (sub i hi) db (sub c hc') (ne i hi).symm (miss i hi)
      (hz i hi) (ht hb hi e) (ht hb hc' cb.symm) (ne b hb) (ne c hc') ci bv vx
      (fun h => vk (h.symm ▸ hc')) (fun h => vk (h.symm ▸ hi)) vr
  refine ⟨hz,T,nine,?_,common⟩
  intro v hv
  obtain ⟨bv,vx,vk,_⟩ := outside v hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change 3 ≤ M.demand v
  by_cases xv : M.Y.Adj x v
  · have h := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).1
    have nu : M.demand v ≠ 1 := fun u =>
      ((short_clique_boundary M).2 x v hx u xv).1 b db.1 ⟨db.2,bv.symm⟩
    have nd : M.demand v ≠ 2 := fun d =>
      no_touch hx hc sub ht ⟨d,xv⟩ vk b hb bv.symm
    omega
  · have h := common_double_clique_lt_demand_sum M x v vx.symm xv K
      (fun w hw => ⟨(sub w hw).1,(sub w hw).2,(common w hw v hv).symm⟩) ht
    unfold LoadedMinFailure.IsUnitVert at hx
    omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x k : M.Vert} {K : Finset M.Vert}

private lemma lower_pair (hx : M.IsIsolatedUnit x) (hc : K.card = 3)
    (sub : ∀ i ∈ K, DX M x i) (ht : M.Y.IsClique (K : Set M.Vert))
    (hk : k ∈ K) (hl : M.load k < M.load x) :
    M.load k = 0 ∧ ∀ i ∈ K, i ≠ k → M.load i = 0 ∧ M.IsPrivateTo i x := by
  classical
  obtain ⟨z,R,hs,he,hv,hq,hd⟩ := single_lower hx.1 (sub _ hk).2 hl
  obtain ⟨edge,_,tri⟩ := (excess_thirteen_no_unit_k8_and_edge_charge M R hs (by omega)).2 he
  refine ⟨z,?_⟩
  intro i hi ik
  obtain ⟨j,hj,ji,jk⟩ := third (a := i) (b := k) hc
  let a : R.FVert := ⟨i,(hv i).mpr ⟨(sub i hi).2.ne',ik⟩⟩
  let b : R.FVert := ⟨j,(hv j).mpr ⟨(sub j hj).2.ne',jk⟩⟩
  have one (v : R.FVert) (h : v.val ∈ K) : R.IsCUnit v := by
    unfold ProperChargedRestriction.IsCUnit
    simp [hd,bit,(sub _ h).2,show M.demand v.val = 2 from (sub _ h).1]
  have ab : R.F.Adj a b := ht hi hj ji.symm
  have qa : R.charge a = M.load i + 1 := by
    rw [hq]
    exact congrArg _ (ite_eq_left (ht hk hi ik.symm))
  have e := (edge a b (one a hi) (one b hj) ab).1
  refine ⟨by omega,?_⟩
  intro u hu
  refine ⟨fun h => ?_,fun e => e.symm ▸ (sub _ hi).2.symm⟩
  by_contra ux
  let c : R.FVert := ⟨u,(hv u).mpr ⟨ux,(dx_ne_unit (sub k hk) hu).symm⟩⟩
  have cu : R.IsCUnit c := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]
    simp [bit,c,hx.2 u hu,show M.demand u = 1 from hu]
  have ac : R.F.Adj a c := h
  have bc : R.F.Adj b c := (excess_twelve_unit_cliques_and_double_indep M R he).1
    b a c (one b hj) (one a hi) cu (fun e => dx_ne_unit (sub j hj) hu (congrArg Subtype.val e))
      ab.symm ac
  have q0 := (tri {a,b,c} (by simp [ab.ne,ac.ne,bc.ne])
    (by simp [one a hi,one b hj,cu]) (by simp [ab,ac,bc])).1 a (by simp)
  omega

end

/-- **Lemma: Unrestricted Coverage of Mated Closed
    Three-Center Owners.** -/
theorem closed_triple_mated_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (hxClosed : C.IsClosedUnit x) (hxMated : M.IsMatedUnit x)
    (hThree : (M.centers.filter (M.Y.Adj x)).card = 3) :
    M.load x = 0 ∧
    ∃ (ℓ : Fin 2) (K : Finset M.Vert),
      IsFullDoubleTriangleLink C x ℓ K ∧
      (∀ w ∈ K, M.IsPrivateTo w x) ∧
      -- Either K is an unloaded 9-center identical-exterior triangle, or K supplies 18 private
      -- contacts to centers z' with pi_{z'} >= 5 alongside 3 full center spokes of x:
      (((∀ w ∈ K, M.load w = 0) ∧
        ∃ T_K : Finset M.Vert, T_K.card = 9 ∧ T_K ⊆ M.centers ∧
          ∀ w ∈ K, ∀ z ∈ T_K, M.Y.Adj w z) ∨
       ((∀ z ∈ M.centers.filter (M.Y.Adj x), C.spokeOrigFaces x z = 2) ∧
        ∃ L_ext : Finset (M.Vert × M.Vert),
          L_ext.card = 18 ∧
          ∀ p ∈ L_ext, p.1 ∈ K ∧ p.2 ∈ M.centers ∧ ¬ M.Y.Adj x p.2 ∧
            M.Y.Adj p.1 p.2 ∧ 5 ≤ M.centerDeg p.2)) := by
  classical
  obtain ⟨hx,y,hy,hxy⟩ := hxMated
  obtain ⟨l,t,hl,ne⟩ : ∃ l t : Fin 2, (C.layerGraph l).Adj x y ∧ l ≠ t := by
    have e := hxy
    rw [← C.layers_sup,sup_adj] at e
    rcases e with e|e
    · exact ⟨0,1,e,by decide⟩
    · exact ⟨1,0,e,by decide⟩
  obtain ⟨hc,ht,hzero,hfour,link⟩ := opposite_size hxClosed hy hl ne hThree
  have sub := wing_sub C t x
  have hm : M.IsMatedUnit x := ⟨hx,y,hy,hxy⟩
  refine ⟨hzero,t,wing C t x,link,?_⟩
  suffices h : (∀ i ∈ wing C t x, M.load i = 0) ∧ ∃ T : Finset M.Vert,
      T.card = 9 ∧ T ⊆ M.centers ∧ ∀ i ∈ wing C t x, ∀ z ∈ T, M.Y.Adj i z from
    ⟨nine_private hx hc sub ht h,Or.inl h⟩
  have size := large_order C x ((unit_edge_loads_le_one M).2.1 x hm) hThree.ge
  have outside (i) (hi : i ∈ wing C l x) : DX M x i ∧ i ∉ wing C t x :=
    ⟨wing_sub C l x i hi,fun h =>
      unique_layer ne (memN.mp (mem_filter.mp hi).1) (memN.mp (mem_filter.mp h).1)⟩
  obtain ⟨r,hr,s,hs,z,rs,hn,dz,xz,rz,sz⟩ :=
    ((wing_geometry hxClosed hy hl ne hThree).2 hfour.ge).2
  apply unloaded hx hy hxy hc sub ht (outside r hr).1 (outside r hr).2
  by_contra! hp
  exact positive_impossible hx hy hxy size hc sub ht (fun i h => Nat.pos_of_ne_zero (hp i h))
    (outside r hr).1 (outside s hs).1 (outside r hr).2 (outside s hs).2 rs hn dz xz rz sz
    (wing C l x) hfour outside

/-- **Lemma: Unrestricted Coverage of Owners
    With a Marked Opposite Double Triangle, Plus the Low-Center Deferred Envelope.** -/
theorem marked_opposite_triangle_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) :
    -- (1) Low-center deferred envelope (d - 3t)/16 + min(6t, E₀)/18 <= d/16 + 7 E₀/288:
    (∀ (d t E₀ : ℕ), 3 * t ≤ d →
      (((d - 3 * t : ℕ) : ℚ) / 16 + ((min (6 * t) E₀ : ℕ) : ℚ) / 18) ≤
        (d : ℚ) / 16 + 7 * (E₀ : ℚ) / 288) ∧
    -- (2) Marked opposite triangle isolation, privacy, and non-marked clique consequence:
    (∀ (x : M.Vert) (ℓ : Fin 2) (K : Finset M.Vert) (j₀ r₁ r₂ : M.Vert),
      x ∈ M.units → x ∉ C.setJ → (C.IsOpenUnit x ∨ C.IsClosedUnit x) →
      3 ≤ (M.centers.filter (M.Y.Adj x)).card →
      IsFullDoubleTriangleLink C x ℓ K →
      j₀ ∈ M.doubles → j₀ ∉ K → M.Y.Adj x j₀ →
      r₁ ≠ r₂ → ¬ M.Y.Adj r₁ r₂ →
      M.Y.Adj x r₁ → M.Y.Adj x r₂ → M.Y.Adj j₀ r₁ → M.Y.Adj j₀ r₂ →
      M.IsIsolatedUnit x ∧ (∀ w ∈ K, M.IsPrivateTo w x) ∧
      (0 < M.load x →
        (∀ w ∈ K, M.load w = 0) ∧
        ∃ T_K : Finset M.Vert, T_K.card = 9 ∧ T_K ⊆ M.centers ∧
          ∀ w ∈ K, ∀ z ∈ T_K, M.Y.Adj w z)) := by
  classical
  constructor
  · intro d t e h
    rw [Nat.cast_sub h]
    have a : ((min (6 * t) e : ℕ) : ℚ) ≤ ((6 * t : ℕ) : ℚ) := by exact_mod_cast min_le_left _ _
    have b : ((min (6 * t) e : ℕ) : ℚ) ≤ (e : ℚ) := by exact_mod_cast min_le_right _ _
    push_cast at a b ⊢
    linarith
  intro x ℓ K j r s hu _ _ hc hk hj hjk hxj hrs hn hxr hxs hjr hjs
  have hx : M.IsUnitVert x := (mem_filter.mp hu).2
  have hd : M.IsDoubleVert j := (mem_filter.mp hj).2
  have sub := sub_link hk
  have miss := no_touch hx hk.1 sub hk.2.2.2 (w := j) ⟨hd,hxj⟩ hjk
  have hr : r ∉ K := fun h => miss r h hjr
  have hs : s ∉ K := fun h => miss s h hjs
  obtain ⟨hi,hload,_,R,_,he,_,hv,hq,_⟩ :=
    master_nonedge_merger_suppression M x j r s ∅ hx hd hxj hrs hn hxr hxs hjr hjs
      (by simp) (by simp)
  by_cases hz : M.load x = 0
  · refine ⟨hi,?_,by omega⟩
    intro w hw u hunit
    refine ⟨fun hwu => ?_,fun e => e.symm ▸ (sub w hw).2.symm⟩
    by_contra hux
    have hsize := four_size R hv (large_order C x (by
      have eq : Nat.card { v : M.Vert // ¬ M.IsUnitVert v ∧ M.Y.Adj x v } = deg M.Y x :=
        Nat.card_congr (Equiv.subtypeEquivRight fun v =>
          ⟨fun h => h.2,fun h => ⟨fun a => hi.2 v a h,h⟩⟩)
      unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
      omega) hc)
    have subR : K ⊆ R.fVerts := fun i h => (hv i).mpr
      ⟨(sub i h).2.ne',fun e => hjk (e ▸ h),fun e => hr (e ▸ h),fun e => hs (e ▸ h)⟩
    have dem (i : R.FVert) := four_demand R hxj hrs hxr hxs hjr.ne hjs.ne hv i (by
      simp [hq,bit,add_assoc])
    have unit (i : R.FVert) (h : i.val ∈ K) : R.IsCUnit i := by
      unfold ProperChargedRestriction.IsCUnit
      simp [dem,bit,(sub _ h).2,miss _ h,show M.demand i.val = 2 from (sub _ h).1]
    obtain ⟨U,hU,hcl,hmem⟩ := lift_triangle R hk.1 hk.2.2.2 subR
    let a : R.FVert := ⟨w,subR hw⟩
    have hxu := hi.2 u hunit
    let b : R.FVert := ⟨u,(hv u).mpr ⟨hux,(dx_ne_unit (x := x) (w := j) ⟨hd,hxj⟩ hunit).symm,
      fun e => hxu (e.symm ▸ hxr),fun e => hxu (e.symm ▸ hxs)⟩⟩
    have hb : R.IsCUnit b := by
      have hp : 1 ≤ R.cDemand b := R.pos_demands b
      have eq := dem b
      change R.cDemand b = M.demand u - _ - _ at eq
      unfold LoadedMinFailure.IsUnitVert at hunit
      unfold ProperChargedRestriction.IsCUnit
      omega
    have hnot : b ∉ U := fun h => dx_ne_unit (sub _ ((hmem b).mp h)) hunit rfl
    have bound := no_four R hsize (by simp at he; omega) (insert b U) a (unit a hw)
      (by
        intro i h
        rcases mem_insert.mp h with rfl|h
        · exact hb
        · exact unit i ((hmem i).mp h)) (by
        intro i h ne
        rcases mem_insert.mp h with rfl|h
        · exact hwu.symm
        · exact hcl h ((hmem a).mpr hw) ne)
    rw [card_insert_of_notMem hnot,hU] at bound
    omega
  · have := upper M
    have h : (∀ w ∈ K, M.load w = 0) ∧ ∃ T : Finset M.Vert,
        T.card = 9 ∧ T ⊆ M.centers ∧ ∀ w ∈ K, ∀ z ∈ T, M.Y.Adj w z := by
      by_cases h0 : M.load r = 0
      · exact lower_outside hi hxr (by omega) hr hk.1 sub hk.2.2.2
      · exact lower_outside hi hxs (by omega) hs hk.1 sub hk.2.2.2
    exact ⟨hi,nine_private hx hk.1 sub hk.2.2.2 h,fun _ => h⟩

/-- **Lemma: Unrestricted Coverage When an
    Opposite Double Triangle Contains a Lower-Load Member.** -/
theorem lower_opposite_triangle_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (ℓ : Fin 2) (K : Finset M.Vert) (k₀ : M.Vert)
    (hx : x ∈ M.units ∧ x ∉ C.setJ ∧ (C.IsOpenUnit x ∨ C.IsClosedUnit x))
    (hCenters : 3 ≤ (M.centers.filter (M.Y.Adj x)).card)
    (hLink : IsFullDoubleTriangleLink C x ℓ K)
    (hk₀ : k₀ ∈ K ∧ M.load k₀ < M.load x) :
    M.IsIsolatedUnit x ∧
    (∀ w ∈ K, M.load w = 0 ∧ M.IsPrivateTo w x) ∧
    (∀ i ∈ K, ∀ z ∈ M.lowCenters, ¬ M.Y.Adj x z → M.Y.Adj i z →
      M.unitDeg z = 0 ∨ 6 ≤ M.centerDeg z ∨ 1 ≤ M.unitDeg z) := by
  have hu : M.IsUnitVert x := (mem_filter.mp hx.1).2
  have hs := sub_link hLink
  have hk := hs k₀ hk₀.1
  have hi : M.IsIsolatedUnit x := by
    refine ⟨hu, ?_⟩
    intro y hy hxy
    have hle := (unit_edge_loads_le_one M).1 x y hu hy hxy
    have hne : k₀ ≠ y := dx_ne_unit hk hy
    have := ((short_clique_boundary M).2 x y hu hy hxy).2 (by omega) k₀ hne hk.2
    omega
  obtain ⟨z,pair⟩ := lower_pair hi hLink.1 hs hLink.2.2.2 hk₀.1 hk₀.2
  refine ⟨hi, ?_, fun _ _ _ _ _ _ => by omega⟩
  intro w hw
  by_cases h : w = k₀
  · subst w
    obtain ⟨j,hj,_,_,ne,_⟩ := other_two hLink.1 hk₀.1
    have := (pair j hj ne).1
    exact (lower_pair hi hLink.1 hs hLink.2.2.2 hj (by omega)).2 k₀ hk₀.1 ne.symm
  exact pair w hw h

end EarthMoon
