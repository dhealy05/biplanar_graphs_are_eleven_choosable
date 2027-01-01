import EarthMoon.Polynomial.Base
import EarthMoon.Polynomial.Merging
import EarthMoon.Polynomial.LoadedMin
import EarthMoon.Polynomial.Master
import EarthMoon.Local.DoubleLinks
import EarthMoon.Local.ExcessTwelveThirteen

/-!
# $(1, 2)$-Edge Two-Mark Deletions and Classification of Double Components

Main declarations:
- `EarthMoon.unit_double_two_mark_deletion`
- `EarthMoon.five_double_fan_propagation`
- `EarthMoon.three_deletion_triangle_squeeze`
- `EarthMoon.unit_double_neighbors_small_components`

The proof of the five-vertex exclusion uses the three-deletion squeeze directly.
The interior doubles have a common exterior of size nine. Omitting a spoke to
one of these nine vertices gives an excess-twelve restriction, where a second
pair merger contradicts the potential floor. This order makes fan propagation
a consequence of the exclusion. The four-cycle argument uses opposite marks
and propagation of zero loads.
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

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

private theorem edge_sub [DecidableEq V] (G : SimpleGraph V) (X Z : Finset V) (hz : Z ⊆ X) :
    inducedEdges G X + inducedEdges G Z =
      inducedEdges G (X \ Z) + ∑ v ∈ Z, degIn G X v := by
  have hd : Disjoint Z (X \ Z) := disjoint_sdiff_self_right
  have eq := edge_add G Z (X \ Z) hd
  rw [union_sdiff_of_subset hz] at eq
  have hh (v : V) : degIn G X v = degIn G Z v + degIn G (X \ Z) v := by
    simp only [degIn_sum]
    rw [add_comm, sum_sdiff hz]
  simp only [hh, sum_add_distrib, handshake_in]
  omega

private theorem deg_partition (G : SimpleGraph V) (S : Finset V) (v : V) :
    degIn G S v + Nat.card {w // w ∉ S ∧ G.Adj v w} = deg G v := by
  have e : Nat.card {w // w ∉ S ∧ G.Adj v w} = degIn G (univ \ S) v :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
  rw [e, ← deg_univ]
  simp only [degIn_sum]
  rw [add_comm, sum_sdiff (subset_univ S)]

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

private noncomputable def bit (G : SimpleGraph V) (x y : V) : ℕ :=
  if G.Adj x y then 1 else 0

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

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

-- Keep the merged vertex available for a second identification.
private lemma merge_step (T : MultiGraph V) (a : V → ℕ) (x z : V) (S : Finset V)
    (h : multiGraphCapFails T (fun v => a v)) (hne : x ≠ z) (hn : T.mult x z = 0)
    (hx : x ∉ S) (hz : z ∉ S)
    (hs : ∀ i ∈ S, 1 ≤ T.mult x i ∧ 1 ≤ T.mult z i)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ T.mult i j)
    (ha : ∀ i, a i ≤ 10) (hb : ∀ i ∈ S, a i ≤ a x + a z) :
    ∃ (T' : MultiGraph {i // i ≠ x}) (a' : {i // i ≠ x} → ℕ),
      multiGraphCapFails T' (fun v => a' v) ∧
      (∀ i, a' i ≤ 10) ∧ a x + a z ≤ a' ⟨z,hne.symm⟩ + 10 ∧
      (∀ i, i.val ≠ z → a' i = a i.val) ∧
      (∀ i, i.val ≠ z → T'.mult ⟨z,hne.symm⟩ i =
        T.mult x i.val + T.mult z i.val - if i.val ∈ S then 1 else 0) ∧
      (∀ i j, i.val ≠ z → j.val ≠ z → T'.mult i j = T.mult i.val j.val) := by
  let L := max (max (a x) (a z)) (S.sup a)
  have hL : L ≤ 10 := max_le (max_le (ha x) (ha z)) (Finset.sup_le fun i _ => ha i)
  have hlo : a x ≤ L := le_sup_of_le_left (le_max_left _ _)
  let b := fun i : {i // i ≠ x} => if i.val = z then a x + a z - L else a i.val
  have h' := clique_merge_and_cyclic_omissions.1 T a x z S h hne hn hx hz hs
    (max_le (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Finset.sup_le hb))
  simp only [← apply_ite (Nat.cast : ℕ → ℤ)] at h'
  refine ⟨_, b, h', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := ha z
    have := ha i.val
    unfold b
    split <;> omega
  · simp [b]
    omega
  · intro i hi
    simp [b,hi]
  · intro i hi
    have hn' : (⟨z,hne.symm⟩ : {i // i ≠ x}) ≠ i := fun he => hi (congrArg Subtype.val he.symm)
    simp only [hn', ↓reduceIte]
    split <;> simp
  · intro i j hi hj
    by_cases hij : i = j
    · subst j
      simp [T.loopless]
    simp only [hij,hi,hj,↓reduceIte]
    split
    · next hmem => exact max_eq_left (hc _ hmem.1 _ hmem.2 (fun he => hij (Subtype.ext he)))
    · rfl

end

section
variable {V W : Type*} [Fintype V] [Fintype W]

private lemma extract_hub [DecidableEq V] (T : MultiGraph V) (a : V → ℕ)
    (z : V) (h : multiGraphCapFails T (fun i => a i)) (G : SimpleGraph W)
    (b : W → ℕ) (f : {i // i ≠ z} ≃ W)
    (hm : ∀ i j, T.mult i.val j.val = bit G (f i) (f j))
    (hb : ∀ i, b (f i) + T.mult z i.val = a i.val) :
    GraphCapFails G b := by
  let H := G.comap f
  let e : H ≃g G := ⟨f, Iff.rfl⟩
  apply fail_iso (G := G) (H := H) e.symm (b := fun i => b (f i)) _ (fun v => by
    change b (f (f.symm v)) = b v
    rw [Equiv.apply_symm_apply])
  have h' := clique_merge_and_cyclic_omissions.2.1 T a z ∅ h (by simp) (by simp) (Or.inl (by simp))
  have he : (fun i : {i // i ≠ z} => (a i.val : ℤ) -
      if i.val ∈ (∅ : Finset V) then ((T.mult z i.val - 1 : ℕ) : ℤ)
      else (T.mult z i.val : ℤ)) = fun i => (b (f i) : ℤ) := by
    funext i
    simp [← hb i]
  dsimp only at h'
  rw [he] at h'
  exact (multi_simple H ⟨fun i j => T.mult i.val j.val, fun i j => T.symm _ _,
    fun i => T.loopless _⟩ _ hm).mp h'

omit [Fintype V] in
private lemma bit_swap (G : SimpleGraph V) (x y : V) : bit G x y = bit G y x := by
  simp only [bit, adj_comm]

omit [Fintype V] in
private lemma bit_le (G : SimpleGraph V) (x y : V) : bit G x y ≤ 1 := by
  unfold bit
  split <;> decide

variable {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma load_five (i : M.Vert) : M.load i ≤ 5 :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M |>.2.2.2.1 i).2.2

private lemma upper : M.excess ≤ 11 :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1

private def FailsOff (B : Finset M.Vert) (q : M.Vert → ℕ) : Prop :=
  GraphCapFails (M.Y.induce ((B : Set M.Vert)ᶜ)) (fun i => 10 - q i.val)

-- Perform both identifications before any releases. The remaining graph is simple,
-- so the cascade can be read from the positive demands of a minimal failed subset.
set_option maxHeartbeats 800000 in
private lemma three_marks (r s w d : M.Vert) (K : Finset M.Vert)
    (hrs : r ≠ s) (hwr : w ≠ r) (hws : w ≠ s)
    (hn : ¬ M.Y.Adj r s) (hrw : ¬ M.Y.Adj r w) (hsw : ¬ M.Y.Adj s w)
    (hload : M.load r + M.load s + M.load w ≤ 10)
    (hc : M.Y.IsClique (K : Set M.Vert))
    (hk : ∀ i ∈ K, M.Y.Adj r i ∧ M.Y.Adj s i)
    (hdr : d ≠ r) (hds : d ≠ s) (hd : d ∉ K)
    (hdw : M.Y.Adj d w) (ht : M.Y.Adj r d ∨ M.Y.Adj s d) :
    FailsOff M {r,s,w} (fun i => M.load i + bit M.Y r i + bit M.Y s i + bit M.Y w i -
        (if i ∈ K then 1 else 0) - (if i = d then 1 else 0)) := by
  classical
  let T : MultiGraph M.Vert := ⟨bit M.Y,bit_swap _,fun i => by simp [bit]⟩
  have hf := (multi_simple M.Y T M.cap (fun _ _ => rfl)).mpr M.fails_loaded_caps
  obtain ⟨T₁,a,hf₁,ha,haz,hai,hm,ht₁⟩ := merge_step T M.cap r s K hf hrs
    (by simp [T,bit,hn]) (fun h => (hk r h).1.ne rfl) (fun h => (hk s h).2.ne rfl)
    (fun i h => by simp [T,bit,(hk i h).1,(hk i h).2])
    (fun i hi j hj hij => by simp [T,bit,hc hi hj hij])
    (fun i => Nat.sub_le _ _) (by intro i _; unfold LoadedMinFailure.cap; omega)
  let z := (⟨s,hrs.symm⟩ : {i // i ≠ r})
  let w' := (⟨w,hwr⟩ : {i // i ≠ r})
  let d' := (⟨d,hdr⟩ : {i // i ≠ r})
  have hwz : w' ≠ z := fun h => hws (congrArg Subtype.val h)
  have hn' : T₁.mult w' z = 0 := by
    rw [T₁.symm, hm w' hws]
    simp [w',T,bit,hrw,hsw]
  have hd' : 1 ≤ T₁.mult w' d' ∧ 1 ≤ T₁.mult z d' := by
    rw [ht₁ w' d' hws hds,hm d' hds]
    rcases ht with h|h <;> simp [T,w',d',bit,hd,hdw.symm,h]
  have ha' : 10 ≤ a w' + a z := by
    rw [hai w' hws]
    change M.cap r + M.cap s ≤ a z + 10 at haz
    change 10 ≤ M.cap w + a z
    unfold LoadedMinFailure.cap at *
    omega
  obtain ⟨T₂,b,hf₂,_,_,hbi,hm₂,ht₂⟩ := merge_step T₁ a w' z {d'} hf₁ hwz hn'
    (fun h => hdw.ne' (congrArg Subtype.val (mem_singleton.mp h)))
    (fun h => hds (congrArg Subtype.val (mem_singleton.mp h).symm))
    (by simpa) (by simp) ha (fun i _ => (ha i).trans ha')
  let z' := (⟨z,hwz.symm⟩ : {i // i ≠ w'})
  let B : Finset M.Vert := {r,s,w}
  let f : {i // i ≠ z'} ≃ ↥((B : Set M.Vert)ᶜ) :=
    { toFun := fun i => ⟨i.val.val.val, by
        simp only [Set.mem_compl_iff, mem_coe, B,mem_insert,mem_singleton,not_or]
        exact ⟨i.val.val.property, fun h => i.property (Subtype.ext (Subtype.ext h)),
          fun h => i.val.property (Subtype.ext h)⟩⟩
      invFun := fun i => by
        have hi := i.property
        simp only [Set.mem_compl_iff, mem_coe, B,mem_insert,mem_singleton,not_or] at hi
        exact ⟨⟨⟨i.val,hi.1⟩,fun h => hi.2.2 (congrArg Subtype.val h)⟩,
          fun h => hi.2.1 (congrArg (fun j => j.val.val) h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have nz (i : {i // i ≠ z'}) : i.val.val ≠ z := fun h => i.property (Subtype.ext h)
  have ns (i : {i // i ≠ z'}) : i.val.val.val ≠ s := fun h => nz i (Subtype.ext h)
  unfold FailsOff
  apply extract_hub T₂ b z' hf₂ _ _ f
  · intro i j
    rw [ht₂ _ _ (nz i) (nz j),ht₁ _ _ (ns i) (ns j)]
    exact if_congr Iff.rfl rfl rfl
  intro i
  rw [hbi _ (nz i),hai _ (ns i),hm₂ _ (nz i),hm _ (ns i),ht₁ _ _ hws (ns i)]
  let y := i.val.val.val
  have hy : (i.val.val ∈ ({d'} : Finset _)) ↔ y = d := by
    rw [mem_singleton]
    exact Subtype.ext_iff
  rw [if_congr hy rfl rfl]
  change 10 - (M.load y + bit M.Y r y + bit M.Y s y + bit M.Y w y -
    (if y ∈ K then 1 else 0) - (if y = d then 1 else 0)) +
    (bit M.Y w y + (bit M.Y r y + bit M.Y s y - (if y ∈ K then 1 else 0)) -
    (if y = d then 1 else 0)) = 10 - M.load y
  have := load_five M y
  have := bit_le M.Y r y
  have := bit_le M.Y s y
  have := bit_le M.Y w y
  have h₁ : (if y ∈ K then 1 else 0) ≤ bit M.Y r y := by
    split
    · next h => simp [bit,(hk y h).1]
    · omega
  have h₂ : (if y = d then 1 else 0) ≤ bit M.Y w y := by
    split
    · next h => simp [h,bit,hdw.symm]
    · omega
  omega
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
    ∃ F Z : Finset M.Vert, Disjoint F B ∧ Z ⊆ F ∧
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
  have hpos (i : M.Vert) (hi : i ∈ F) : 11 ≤ degIn M.Y F i + q i := by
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
  exact ⟨F,Z,hd,hz,hpos,h3,by unfold excessCapK at he; omega⟩

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}

-- Restricting R to A and charging all lost edges preserves its demands.
private lemma residual_telescope (R : ProperChargedRestriction M)
    (A Z : Finset R.FVert) (hz : Z ⊆ A)
    (q : R.FVert → ℕ) (hq : ∀ i ∈ Z, q i + degIn R.F A i = R.charge i + deg R.F i) :
    (inducedEdges R.F Z : ℤ) + ↑(∑ i ∈ Z, q i) - 6 * (Z.card : ℤ) =
      R.piPot A - R.piPot (A \ Z) := by
  have eq : (∑ i ∈ Z, ((q i : ℤ) + degIn R.F A i - 10)) = ∑ i ∈ Z, R.cDemand i := by
    apply sum_congr rfl
    intro i hi
    have := hq i hi
    unfold ProperChargedRestriction.cDemand
    omega
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← Nat.cast_sum Z (degIn R.F A),← Nat.cast_sum Z q] at eq
  have ed := edge_sub R.F A Z hz
  have es := sum_sdiff hz (f := R.cDemand)
  unfold ProperChargedRestriction.piPot
  rw [card_sdiff_of_subset hz]
  have := card_le_card hz
  omega

private lemma full_potential (R : ProperChargedRestriction M) : R.piPot univ = R.H := by
  have hsum := handshake R.F
  have hed := handshake_in R.F univ
  simp only [deg_univ,hsum] at hed
  have hc : (univ : Finset R.FVert).card = R.fVerts.card := card_univ.trans (Fintype.card_coe _)
  unfold ProperChargedRestriction.piPot ProperChargedRestriction.cDemand ProperChargedRestriction.H
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hc,← Nat.cast_sum]
  omega

private lemma residual_floor (R : ProperChargedRestriction M) (A : Finset R.FVert)
    (ha : A.Nonempty) : (excessCapK A.card : ℤ) < R.piPot A := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_contra! h
    let q := fun i => R.charge i + degIn R.F (univ \ A) i
    have hq (i) : q i + degIn R.F A i = R.charge i + deg R.F i := by
      have := deg_compl R.F A i
      unfold q
      omega
    have hb (Z : Finset R.FVert) (hz : Z ⊆ A) :
        inducedEdges R.F Z + ∑ i ∈ Z, q i ≤ 6 * Z.card + excessCapK Z.card := by
      rcases Z.eq_empty_or_nonempty with rfl | hn
      · simpa [excessCapK] using edge_le R.F ∅
      have ht := residual_telescope R A Z hz q (fun i _ => hq i)
      have hl : (excessCapK (A \ Z).card : ℤ) ≤ R.piPot (A \ Z) := by
        rcases (A \ Z).eq_empty_or_nonempty with he|he
        · rw [he]
          have := edge_le R.F ∅
          simp [ProperChargedRestriction.piPot,excessCapK] at this ⊢
          omega
        have hlt : (A \ Z).card < A.card := by
          rw [card_sdiff_of_subset hz]
          have := card_pos.mpr hn
          have := card_le_card hz
          omega
        exact (ih _ ⟨sdiff_subset, fun hs => hlt.not_ge (card_le_card hs)⟩ he).le
      rw [card_sdiff_of_subset hz] at hl
      have := card_le_card hz
      unfold excessCapK at h hl ⊢
      omega
    let H := R.F.induce (A : Set R.FVert)
    let g : ↥A ↪ R.FVert := Function.Embedding.subtype _
    let f : ↥A ↪ V := (g.trans (Function.Embedding.subtype _)).trans (Function.Embedding.subtype _)
    have hp (i : ↥A) : q i.val ≤ 10 := by
      have := hb {i.val} (singleton_subset_iff.mpr i.property)
      simp [excessCapK] at this
      omega
    have hh : GraphCapFails H (fun i => 10 - q i.val) := by
      by_contra hn
      have hs := survive_of_not_fail hn
      apply R.nonpaying A
      refine ⟨ha,fun ω => ?_⟩
      obtain ⟨t,ht,ht'⟩ := hs.2 ω
      let u := Finsupp.equivFunOnFinite.symm (fun i => deg H i - t i)
      have he (i) : t i + u i = deg H i := by
        have hi := ht i
        have hi' : 1 ≤ R.cDemand i.val := R.pos_demands i.val
        unfold ProperChargedRestriction.cDemand at hi'
        have hq' := hq i.val
        have he' : deg H i = degIn R.F A i.val := deg_ind _ _ _
        change (t i : ℤ) ≤ ((10 - q i.val : ℕ) : ℤ) at hi
        change t i + (deg H i - t i) = _
        omega
      refine ⟨u,?_,?_⟩
      · change (graphPolynomial H ω).coeff u ≠ 0
        rw [(reciprocal_reversal_and_cut_gluing H).1 ω t u he]
        exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ht'
      · intro i
        have hi := ht i
        have hq' := hq i.val
        have he' : deg H i = degIn R.F A i.val := deg_ind _ _ _
        have := he i
        have := hp i
        change (t i : ℤ) ≤ ((10 - q i.val : ℕ) : ℤ) at hi
        change R.cDemand i.val ≤ (u i : ℤ)
        unfold ProperChargedRestriction.cDemand
        omega
    obtain ⟨L,hL⟩ := realize (G := D) (H := H) f (fun _ _ => Iff.rfl) (fun i => q i.val)
      hp (by
        intro i
        change q i.val + deg (R.F.induce (A : Set R.FVert)) i ≤ _
        rw [deg_ind,hq]
        exact R.charge_le_deg_loss i.val) (by
        intro Z
        have ht := hb (Z.image g) (by
          intro i hi
          obtain ⟨j,_,rfl⟩ := mem_image.mp hi
          exact j.property)
        rw [edges_image (G := H) g (fun _ _ => Iff.rfl),sum_image g.injective.injOn,
          card_image_of_injective _ g.injective] at ht
        exact ht) hh
    have hsize := card_le_univ A
    rw [Fintype.card_coe] at hsize
    change L.verts.card = Fintype.card ↥A at hL
    rw [Fintype.card_coe] at hL
    have := M.least_order L
    have := R.proper
    omega

private lemma residual_lower (R : ProperChargedRestriction M) (hc : 3 ≤ R.fVerts.card) :
    12 ≤ R.H := by
  have hcard : (univ : Finset R.FVert).card = R.fVerts.card := card_univ.trans (Fintype.card_coe _)
  have h := residual_floor R univ (card_pos.mp (by omega))
  rw [full_potential] at h
  unfold excessCapK at h
  omega

private lemma charge_six (R : ProperChargedRestriction M) (hsize : 4 ≤ R.fVerts.card)
    (hh : R.H = 12) (i : R.FVert) : R.charge i ≤ 6 := by
  have hc : (univ : Finset R.FVert).card = R.fVerts.card := card_univ.trans (Fintype.card_coe _)
  have h₁ := residual_telescope R univ {i} (subset_univ _) R.charge (by simp only [deg_univ]; simp)
  rw [full_potential,sdiff_singleton_eq_erase,card_singleton,sum_singleton] at h₁
  have h₂ := card_erase_of_mem (mem_univ i)
  have h₃ := residual_floor R (univ.erase i) (card_pos.mp (by omega))
  unfold excessCapK at h₃
  omega

private lemma residual_general (R : ProperChargedRestriction M)
    (d e : R.FVert) (hne : d ≠ e) (B Z : Finset R.FVert) (hdis : Disjoint Z B)
    (hd : d ∉ Z ∪ B) (he : e ∉ Z ∪ B) :
    (inducedEdges R.F Z : ℤ) + ↑(∑ i ∈ Z, (R.charge i + degIn R.F B i)) +
      ↑(∑ i ∈ B, R.charge i) ≤ 6 * (Z.card : ℤ) + R.H + 6 * (B.card : ℤ) - 9 := by
  classical
  let A := univ \ (Z ∪ B)
  have ha : 2 ≤ A.card := by
    have hs : ({d,e} : Finset R.FVert) ⊆ A := by simp only [insert_subset_iff,singleton_subset_iff,A,mem_sdiff,mem_univ,hd,he]; decide
    simpa [hne] using card_le_card hs
  have hp : 9 ≤ R.piPot A := by
    have h := residual_floor R A (card_pos.mp (by omega))
    unfold excessCapK at h
    omega
  have heq : A ∪ (Z ∪ B) = univ := sdiff_union_of_subset (subset_univ _)
  have hs : Disjoint A (Z ∪ B) := sdiff_disjoint
  have hcard := card_union_of_disjoint hs
  have hun : Fintype.card R.FVert = R.fVerts.card := Fintype.card_coe _
  rw [heq,card_univ,hun,card_union_of_disjoint hdis] at hcard
  have hed := edge_add R.F _ _ hs
  have hu : inducedEdges R.F univ = numEdges R.F := by
    have ht := handshake_in R.F univ
    simp only [deg_univ,handshake] at ht
    omega
  rw [heq,hu] at hed
  have hdeg : ∑ i ∈ A, deg R.F i = 2 * inducedEdges R.F A + ∑ i ∈ A, degIn R.F (Z ∪ B) i := by
    rw [← handshake_in, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← deg_univ, ← heq]
    simp only [degIn_sum,sum_union hs]
  have hsum := sum_union hs (f := fun i => R.charge i)
  rw [heq,sum_union hdis] at hsum
  rw [edge_add _ _ _ hdis] at hed
  unfold ProperChargedRestriction.piPot ProperChargedRestriction.cDemand at hp
  unfold ProperChargedRestriction.H
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum] at hp ⊢
  change (∑ i : R.FVert, R.charge i) = (∑ i ∈ A, R.charge i) +
    ((∑ i ∈ Z, R.charge i) + ∑ i ∈ B, R.charge i) at hsum
  omega

private lemma residual_bound (R : ProperChargedRestriction M) (h : R.H ≤ 13)
    (d e w : R.FVert) (hne : d ≠ e) (hdw : d ≠ w) (hew : e ≠ w)
    (Z : Finset R.FVert) (hd : d ∉ Z) (he : e ∉ Z) (hw : w ∉ Z) :
    inducedEdges R.F Z + ∑ i ∈ Z, (R.charge i + bit R.F w i) ≤ 6 * Z.card + 10 := by
  classical
  have ht := residual_general R d e hne {w} Z (by simpa using hw)
    (by simp [hd,hdw]) (by simp [he,hew])
  have eq (i) : degIn R.F {w} i = bit R.F w i := by rw [degIn_sum,sum_singleton,bit_swap]; rfl
  simp only [eq,card_singleton] at ht
  omega

private lemma residual_contra (R : ProperChargedRestriction M) (h : R.H ≤ 13)
    (d e w : R.FVert) (hne : d ≠ e) (hdw : d ≠ w) (hew : e ≠ w)
    (Z : Finset M.Vert) (hz : Z ⊆ R.fVerts)
    (hd : d.val ∉ Z) (he : e.val ∉ Z) (hw : w.val ∉ Z)
    (q : M.Vert → ℕ) (hq : ∀ i : R.FVert, i.val ∈ Z → q i.val = R.charge i + bit M.Y w.val i.val)
    (hbad : 6 * Z.card + 12 ≤ inducedEdges M.Y Z + ∑ i ∈ Z, q i) : False := by
  classical
  let f : R.FVert ↪ M.Vert := Function.Embedding.subtype _
  let U := univ.filter fun i : R.FVert => i.val ∈ Z
  have him : U.image f = Z := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2
    · intro hi
      exact mem_image.mpr ⟨⟨i,hz hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  have ht := residual_bound R h d e w hne hdw hew U (by simp [U,hd])
    (by simp [U,he]) (by simp [U,hw])
  rw [← him,card_image_of_injective _ f.injective,
    edges_image (G := R.F) f (fun _ _ => Iff.rfl), sum_image f.injective.injOn] at hbad
  have eq : ∑ i ∈ U, q (f i) = ∑ i ∈ U, (R.charge i + bit R.F w i) := by
    apply sum_congr rfl
    intro i hi
    exact (hq i (mem_filter.mp hi).2).trans (congrArg (R.charge i + ·) (if_congr Iff.rfl rfl rfl))
  rw [eq] at hbad
  omega

private lemma deg_pair (R : ProperChargedRestriction M) {x v r s : M.Vert}
    (hxv : M.Y.Adj x v) (hrs : r ≠ s)
    (hxr : M.Y.Adj x r) (hxs : M.Y.Adj x s) (hvr : M.Y.Adj v r) (hvs : M.Y.Adj v s)
    (hf : ∀ i, i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ v ∧ i ≠ r ∧ i ≠ s)
    (hq : ∀ i : R.FVert, R.charge i = M.load i.val + (bit M.Y r i.val + bit M.Y s i.val))
    (i : R.FVert) : R.cDemand i = M.demand i.val - bit M.Y x i.val - bit M.Y v i.val := by
  classical
  have he : R.fVerts = univ \ {x,v,r,s} := by ext; simp [hf]
  have hd := deg_compl M.Y {x,v,r,s} i.val
  rw [← he,degIn_sum] at hd
  simp only [sum_insert (show x ∉ ({v,r,s} : Finset M.Vert) by simp [hxv.ne,hxr.ne,hxs.ne]),
    sum_insert (show v ∉ ({r,s} : Finset M.Vert) by simp [hvr.ne,hvs.ne]),
    sum_insert (show r ∉ ({s} : Finset M.Vert) by simp [hrs]), sum_singleton] at hd
  have hi : deg R.F i = degIn M.Y R.fVerts i.val := deg_ind _ _ _
  simp only [ProperChargedRestriction.cDemand,LoadedMinFailure.demand,hq,hi,
    bit_swap M.Y x, bit_swap M.Y v,bit_swap M.Y r, bit_swap M.Y s]
  unfold bit
  omega
end

set_option maxHeartbeats 1600000 in
/-- **Lemma: $(1, 2)$-Edge Common-Pair Deletion
    and Forced Neighbor Contact.** -/
theorem unit_double_two_mark_deletion {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x v r s : M.Vert)
    (hx : M.IsUnitVert x) (hv : M.IsDoubleVert v) (hxv : M.Y.Adj x v)
    (hrs : r ≠ s) (hNonAdj : ¬ M.Y.Adj r s)
    (hxr : M.Y.Adj x r) (hxs : M.Y.Adj x s) (hvr : M.Y.Adj v r) (hvs : M.Y.Adj v s) :
    M.load r + M.load s ≤ 1 ∧
    ∃ R : ProperChargedRestriction M,
      (R.H = 12 ∨ R.H = 13) ∧
      R.H = M.excess + 2 - ((M.load r : ℤ) + (M.load s : ℤ)) ∧
      (∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ v ∧ u ≠ r ∧ u ≠ s) ∧
      (∀ u : R.FVert,
        R.charge u = M.load u.1 +
          (by classical exact (if M.Y.Adj r u.1 then 1 else 0) + (if M.Y.Adj s u.1 then 1 else 0))) ∧
      (∀ d e w : R.FVert,
        R.IsCUnit d → R.IsCUnit e → R.F.Adj d e →
        (M.Y.Adj r d.1 ∨ M.Y.Adj s d.1) →
        w ≠ e → R.F.Adj d w → (M.Y.Adj r w.1 ∨ M.Y.Adj s w.1)) := by
  classical
  obtain ⟨_,hp,_,R,hl,hh,he,hf,hq,_⟩ :=
    master_nonedge_merger_suppression M x v r s ∅ hx hv hxv hrs hNonAdj hxr hxs hvr hvs
      (by simp) (by simp)
  simp only [card_empty,Nat.cast_zero,sub_zero] at hp hh he
  have hload : M.load r + M.load s ≤ 1 := by have := upper M; omega
  have hq' (i : R.FVert) :
      R.charge i = M.load i.val + (bit M.Y r i.val + bit M.Y s i.val) := by
    simpa [bit,add_assoc] using hq i
  refine ⟨hload,R,by omega,he,hf,hq',?_⟩
  intro d e w hd hu hde ht hwe hdw
  by_contra hn
  obtain ⟨hrw,hsw⟩ := not_or.mp hn
  obtain ⟨hdx,hdv,hdr,hds⟩ := (hf _).mp d.property
  obtain ⟨hewx,hevv,her,hes⟩ := (hf _).mp e.property
  obtain ⟨hwx,hwv,hwr,hws⟩ := (hf _).mp w.property
  have hdy : M.Y.Adj d.val w.val := hdw
  have hdy' : M.Y.Adj d.val e.val := hde
  let K : Finset M.Vert := {x,v}
  have hc : M.Y.IsClique (K : Set M.Vert) := by
    intro i hi j hj hn
    simp only [mem_coe,K,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | exact hxv | exact hxv.symm | contradiction
  have hk : ∀ i ∈ K, M.Y.Adj r i ∧ M.Y.Adj s i := by
    simp [K,hxr.symm,hxs.symm,hvr.symm,hvs.symm]
  have hm := three_marks M r s w.val d.val K hrs hwr hws hNonAdj hrw hsw
    (by have := load_five M w.val; omega) hc hk hdr hds (by simp [K,hdx,hdv]) hdy ht
  let B : Finset M.Vert := {r,s,w.val}
  let q := fun i => M.load i + bit M.Y r i + bit M.Y s i + bit M.Y w.val i -
    (if i ∈ K then 1 else 0) - (if i = d.val then 1 else 0)
  have hb (i : M.Vert) : degIn M.Y B i = bit M.Y r i + (bit M.Y s i + bit M.Y w.val i) := by
    rw [bit_swap M.Y r,bit_swap M.Y s,bit_swap M.Y w.val]
    simp only [degIn_sum,B,bit,sum_insert (show r ∉ ({s,w.val} : Finset M.Vert) by simp [hrs,hwr.symm]),sum_insert (show s ∉ ({w.val} : Finset M.Vert) by simp [hws.symm]),sum_singleton]
  obtain ⟨F,Z,hFB,hZ,hpos,_,hbad⟩ := violation M B q (by simp [B])
    (by simp [B,hrs,hwr.symm,hws.symm])
    (fun i => by rw [hb]; unfold q; omega) hm
  have step (i : M.Vert) (hi : i ∈ F) :
      1 + (if i ∈ K then 1 else 0 : ℤ) + (if i = d.val then 1 else 0 : ℤ) +
      degIn M.Y (univ \ (F ∪ B)) i ≤ M.demand i := by
    have h := hpos i hi
    have hg := deg_compl M.Y (F ∪ B) i
    have hadd : degIn M.Y (F ∪ B) i = degIn M.Y F i + degIn M.Y B i := by
      simp only [degIn_sum,sum_union hFB]
    rw [hadd,hb] at hg
    have h₁ : (if i ∈ K then 1 else 0) ≤ bit M.Y r i := by
      split
      · next h => simp [bit,(hk i h).1]
      · omega
    have h₂ : (if i = d.val then 1 else 0) ≤ bit M.Y w.val i := by
      split
      · next h => simp [h,bit,hdy.symm]
      · omega
    unfold LoadedMinFailure.demand
    unfold q at h
    split_ifs at * <;> omega
  let A := univ \ (F ∪ B)
  rw [show univ \ (F ∪ B) = A by rfl] at step
  have hxa : x ∈ A := by
    have hx' : x ∉ F := fun h => by
      have := step x h
      simp only [show x ∈ K by simp [K], ↓reduceIte] at this
      unfold LoadedMinFailure.IsUnitVert at hx
      omega
    simp [A,hx',B,hxr.ne,hxs.ne,hwx.symm]
  have hva : v ∈ A := by
    have hv' : v ∉ F := fun h => by
      have := step v h
      simp only [show v ∈ K by simp [K], ↓reduceIte] at this
      have hg := deg_mon M.Y (singleton_subset_iff.mpr hxa) v
      rw [degIn_sum,sum_singleton,ite_eq_left hxv.symm] at hg
      unfold LoadedMinFailure.IsDoubleVert at hv
      omega
    simp [A,hv',B,hvr.ne,hvs.ne,hwv.symm]
  have hrest (i : R.FVert) (hi : R.IsCUnit i) (hif : i.val ∈ F) :
      1 + (if i.val = d.val then 1 else 0 : ℤ) +
      degIn M.Y (A \ K) i.val ≤ 1 := by
    have hs : K ⊆ A := by simp only [K,insert_subset_iff,singleton_subset_iff,hxa,hva,and_self]
    have hg : degIn M.Y (A \ K) i.val + (bit M.Y x i.val + bit M.Y v i.val) =
        degIn M.Y A i.val := by
      rw [bit_swap M.Y x, bit_swap M.Y v,degIn_sum,degIn_sum,← sum_sdiff hs]
      simp only [K,bit,sum_insert (show x ∉ ({v} : Finset M.Vert) by simp [hxv.ne]),sum_singleton]
    have := step i.val hif
    unfold ProperChargedRestriction.IsCUnit at hi
    rw [deg_pair R hxv hrs hxr hxs hvr hvs hf hq'] at hi
    omega
  have hdf : d.val ∉ F := fun h => by
    have := hrest d hd h
    simp at this; omega
  have hef : e.val ∉ F := fun h => by
    have hda : d.val ∈ A \ K := by simp [A,B,K,hdf,hdr,hds,hdy.ne,hdx,hdv]
    have hg := deg_mon M.Y (singleton_subset_iff.mpr hda) e.val
    rw [degIn_sum,sum_singleton,ite_eq_left hdy'.symm] at hg
    have := hrest e hu h
    omega
  have hsub (i : M.Vert) (hi : i ∈ Z) : i ∈ R.fVerts := by
    have hi' := hZ hi
    have hn' := disjoint_left.mp hFB hi'
    have ha : i ∉ A := by simp [A,hi']
    simp only [B,mem_insert,mem_singleton,not_or] at hn'
    exact (hf i).mpr ⟨fun h => ha (h ▸ hxa),fun h => ha (h ▸ hva),hn'.1,hn'.2.1⟩
  apply residual_contra R hh d e w hde.ne hdw.ne hwe.symm Z (fun {_} => hsub _)
    (fun h => hdf (hZ h)) (fun h => hef (hZ h))
    (fun h => disjoint_left.mp hFB (hZ h) (by simp [B])) q _ hbad
  intro i hi
  obtain ⟨hix,hiv,_⟩ := (hf _).mp i.property
  have hid : i.val ≠ d.val := fun h => hdf (h ▸ hZ hi)
  simp [q,K,hix,hiv,hid,hq',add_assoc]

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma pair_fail {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (p : W → ℕ)
    (hp : ∀ i, p i ≤ 7) (hfail : GraphCapFails G (fun i => 10 - p i))
    (r s : W) (K : Finset W)
    (hrs : r ≠ s) (hn : ¬ G.Adj r s)
    (hc : G.IsClique (K : Set W))
    (hk : ∀ i ∈ K, G.Adj r i ∧ G.Adj s i)
    (hab : ∀ i ∈ K, p r + p s ≤ 10 + p i) :
    GraphCapFails (G.induce ((↑({r,s} : Finset W) : Set W)ᶜ)) (fun i =>
      10 - (p i.val + degIn G {r,s} i.val - if i.val ∈ K then 1 else 0)) := by
  classical
  let T : MultiGraph W := ⟨bit G,bit_swap _,fun i => by simp [bit]⟩
  have hf := (multi_simple G T (fun i => 10 - p i) (fun _ _ => rfl)).mpr hfail
  obtain ⟨T₁,a,hf₁,_,_,hai,hm,ht₁⟩ := merge_step T (fun i => 10 - p i) r s K hf hrs
    (by simp [T,bit,hn]) (fun h => (hk r h).1.ne rfl) (fun h => (hk s h).2.ne rfl)
    (fun i h => by simp [T,bit,(hk i h).1,(hk i h).2])
    (fun i hi j hj hij => by simp [T,bit,hc hi hj hij])
    (fun i => Nat.sub_le _ _) (by
      intro i hi
      have := hp r
      have := hp s
      have := hab i hi
      omega)
  let z := (⟨s,hrs.symm⟩ : {i // i ≠ r})
  let B : Finset W := {r,s}
  let f : {i // i ≠ z} ≃ ↥((B : Set W)ᶜ) :=
    { toFun := fun i => ⟨i.val.val, by
        simp only [Set.mem_compl_iff,mem_coe,B,mem_insert,mem_singleton,not_or]
        exact ⟨i.val.property, fun h => i.property (Subtype.ext h)⟩⟩
      invFun := fun i => by
        have hi := i.property
        simp only [Set.mem_compl_iff,mem_coe,B,mem_insert,mem_singleton,not_or] at hi
        exact ⟨⟨i.val,hi.1⟩,fun h => hi.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have ns (i : {i // i ≠ z}) : i.val.val ≠ s := fun h => i.property (Subtype.ext h)
  apply extract_hub T₁ a z hf₁ _ _ f
  · intro i j
    rw [ht₁ _ _ (ns i) (ns j)]
    exact if_congr Iff.rfl rfl rfl
  intro i
  rw [hai _ (ns i),hm _ (ns i)]
  let y := i.val.val
  change 10 - (p y + degIn G {r,s} y - (if y ∈ K then 1 else 0)) +
    (bit G r y + bit G s y - (if y ∈ K then 1 else 0)) = 10 - p y
  have hd : degIn G {r,s} y = bit G r y + bit G s y := by
    rw [bit_swap G r,bit_swap G s]
    simp only [degIn_sum,bit,sum_insert (show r ∉ ({s} : Finset W) by simp [hrs]),sum_singleton]
  rw [hd]
  have := hp y
  have := bit_le G r y
  have := bit_le G s y
  have h₁ : (if y ∈ K then 1 else 0) ≤ bit G r y := by
    split
    · next h => simp [bit,(hk y h).1]
    · omega
  omega

private lemma two_marks (r s : M.Vert) (K : Finset M.Vert)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (hc : M.Y.IsClique (K : Set M.Vert))
    (hk : ∀ i ∈ K, M.Y.Adj r i ∧ M.Y.Adj s i) :
    FailsOff M {r,s} (fun i => M.load i + degIn M.Y {r,s} i - if i ∈ K then 1 else 0) := by
  classical
  exact pair_fail M.Y M.load (fun i => (load_five M i).trans (by decide))
    M.fails_loaded_caps r s K hrs hn hc hk (by
      intro i _
      have := load_five M r
      have := load_five M s
      omega)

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

private lemma high_budget (A B : Finset M.Vert) (ha : 3 ≤ A.card) (hb : B.card ≤ 2)
    (Z : Finset M.Vert) (hd : Disjoint Z B) (hz : Disjoint A (Z ∪ B)) :
    inducedEdges M.Y Z + ∑ i ∈ Z, (M.load i + degIn M.Y B i) ≤
      6 * Z.card + excessCapK Z.card := by
  by_cases hs : Z.card ≤ 2
  · have he := edge_le M.Y Z
    have hq : ∑ i ∈ Z, (M.load i + degIn M.Y B i) ≤ Z.card * 7 := by
      rw [← show (Z.card • (7 : ℕ)) = Z.card * 7 by simp, ← sum_const]
      apply sum_le_sum
      intro i _
      have := load_five M i
      have hi : degIn M.Y B i ≤ B.card := by
        rw [degIn_sum,← card_filter]
        exact card_filter_le _ _
      omega
    generalize Z.card = n at *
    interval_cases n <;> norm_num only [Nat.choose, excessCapK] at he ⊢ <;> omega
  by_contra! he
  unfold excessCapK at he
  have h := bad_potential M B Z hd (by omega)
  have hc : (univ \ (Z ∪ B)).card = M.verts.card - (Z.card + B.card) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, size_eq, card_union_of_disjoint hd]
  have hs' : A ⊆ univ \ (Z ∪ B) := fun i hi => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hz hi⟩
  have := card_le_card hs'
  have hp := pot_floor M (univ \ (Z ∪ B)) (by omega) (card_pos.mp (by omega))
  have hq : 0 ≤ ∑ i ∈ B, (M.load i : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  unfold excessCapK at hp
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- Cut out A after a two-mark deletion. The exterior survives by the loaded
-- budget, so cut gluing forces A to fail after charging the edges of the cut.
set_option maxHeartbeats 300000 in
private lemma carve (B A : Finset M.Vert) (q p : M.Vert → ℕ)
    (hb : B.card = 2) (ha : 3 ≤ A.card) (hd : Disjoint A B)
    (hf : FailsOff M B q)
    (hout : ∀ i, i ∉ A → q i = M.load i + degIn M.Y B i)
    (hin : ∀ i ∈ A, p i + degIn M.Y A i = q i + degIn M.Y (univ \ B) i)
    (hle : ∀ i ∈ A, p i ≤ 10) :
    GraphCapFails (M.Y.induce (A : Set M.Vert)) (fun i => 10 - p i.val) := by
  classical
  let T := (B : Set M.Vert)ᶜ
  let G := M.Y.induce T
  let U := univ.filter fun i : T => i.val ∈ A
  let L := (U : Set T)ᶜ
  let f : ↥L ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  have hsub (i : L) : f i ∉ B ∧ f i ∉ A :=
    ⟨i.val.property, fun h => i.property (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have hsmall : Fintype.card L < M.verts.card := by
    have hh := card_le_card (show univ.image f ⊆ univ \ B by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_sdiff.mpr ⟨mem_univ _,(hsub j).1⟩)
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ f.injective,
      card_univ,card_univ,size_eq] at hh
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
    omega
  have hs := restriction M (H := G.induce L) f (fun _ _ => Iff.rfl) hsmall q (by
    intro i
    have hl : deg (G.induce L) i ≤ degIn M.Y (univ \ B) (f i) := by
      apply Nat.card_le_card_of_injective (fun j => ⟨f j.val,mem_sdiff.mpr
        ⟨mem_univ _,(hsub j.val).1⟩,j.property⟩)
      intro j k h
      have he : f j.val = f k.val := Subtype.mk.inj h
      exact Subtype.ext (f.injective he)
    rw [hout _ (hsub i).2]
    have := deg_compl M.Y B (f i)
    have : M.load (f i) + deg M.Y (f i) ≤ deg D (f i).val := M.load_le_deg_loss _
    omega) (by
      intro Z hz
      have hz' (i) (hi : i ∈ Z) : i ∉ B ∧ i ∉ A := by
        obtain ⟨j,rfl⟩ := hz i hi
        exact hsub j
      rw [sum_congr rfl (fun i hi => hout i (hz' i hi).2)]
      exact high_budget M A B ha hb.le Z (disjoint_left.mpr fun i hi => (hz' i hi).1)
        (disjoint_union_right.mpr ⟨disjoint_right.mpr fun i hi => (hz' i hi).2,hd⟩))
  let e : (G.induce (U : Set T)) ≃g M.Y.induce (A : Set M.Vert) :=
    { toEquiv :=
        { toFun := fun i => ⟨i.val.val,(mem_filter.mp i.property).2⟩
          invFun := fun i => ⟨⟨i.val,disjoint_left.mp hd i.property⟩,
            mem_filter.mpr ⟨mem_univ _,i.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  by_contra hn
  have hinner : GraphCapSurvivesInt (G.induce (U : Set T))
      (fun i => ((10 - q i.val.val : ℕ) : ℤ) -
        (Nat.card {w : T // w ∉ U ∧ G.Adj i.val w} : ℤ)) := by
    have eq : (fun i : ↥U => ((10 - q i.val.val : ℕ) : ℤ) -
        (Nat.card {w : T // w ∉ U ∧ G.Adj i.val w} : ℤ)) =
        fun i => ((10 - p (e i).val : ℕ) : ℤ) := by
      funext i
      have h₁ : degIn G U i.val = degIn M.Y A (e i).val := by
        rw [← deg_ind G U i,← deg_ind M.Y A (e i)]
        exact Nat.card_congr (e.mapNeighborSet i)
      have h₂ : deg G i.val = degIn M.Y (univ \ B) (e i).val := by
        apply Nat.card_congr
        exact ⟨fun j => ⟨j.val.val,mem_sdiff.mpr ⟨mem_univ _,j.val.property⟩,j.property⟩,
          fun j => ⟨⟨j.val,(mem_sdiff.mp j.property.1).2⟩,j.property.2⟩,
          fun _ => rfl,fun _ => rfl⟩
      have ht := deg_partition G U i.val
      rw [h₁,h₂] at ht
      have := hin _ (e i).property
      have := hle _ (e i).property
      change ((10 - q (e i).val : ℕ) : ℤ) - _ = _
      omega
    change GraphCapSurvivesInt _ ((fun i : ↥U => ((10 - q i.val.val : ℕ) : ℤ) - (Nat.card {w : T // w ∉ U ∧ G.Adj i.val w} : ℤ)))
    rw [eq]
    apply survive_of_not_fail
    intro h
    exact hn (fail_iso e.symm h fun i => by rw [RelIso.apply_symm_apply])
  have hg := (reciprocal_reversal_and_cut_gluing G).2.1
    (fun i => ((10 - q i.val : ℕ) : ℤ)) U (by convert! hs.2 using 1) (Or.inl (by convert! hinner using 1))
  obtain ⟨ω⟩ := orientation_exists G
  have hf' : GraphCapFails G (fun i => 10 - q i.val) := by unfold FailsOff at hf; convert! hf using 1
  obtain ⟨α,hα,hn'⟩ := hg.2 ω
  exact hn' (hf' ω α fun i => Int.ofNat_le.mp (hα i))
end

section
variable {V : Type*} [Fintype V]
variable {D : SimpleGraph V} (M : LoadedMinFailure D)
private theorem telescope (X Z : Finset M.Vert) (hz : Z ⊆ X)
    (q : M.Vert → ℕ) (hq : ∀ v ∈ Z, q v + degIn M.Y X v = M.load v + deg M.Y v) :
    (inducedEdges M.Y Z : ℤ) + (∑ v ∈ Z, (q v : ℤ)) - 6 * (Z.card : ℤ) =
      M.potential X - M.potential (X \ Z) := by
  have eq : (∑ v ∈ Z, ((q v : ℤ) + degIn M.Y X v - 10)) = ∑ v ∈ Z, M.demand v := by
    apply sum_congr rfl
    intro v hv
    have := hq v hv
    unfold LoadedMinFailure.demand
    omega
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum Z (degIn M.Y X)] at eq
  have ed := edge_sub M.Y X Z hz
  have es := sum_sdiff hz (f := M.demand)
  unfold LoadedMinFailure.potential
  rw [card_sdiff_of_subset hz]
  have := card_le_card hz
  omega

private lemma peel {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (A : Finset W) (x : W) (hx : x ∈ A) (p : W → ℕ)
    (h : GraphCapFails (G.induce (A : Set W)) (fun i => 10 - p i.val))
    (hp : degIn G A x + p x ≤ 10) :
    GraphCapFails (G.induce (↑(A.erase x) : Set W)) (fun i => 10 - p i.val) := by
  classical
  let i : ↥A := ⟨x,hx⟩
  let H := G.induce (A : Set W)
  let a := fun j : ↥A => 10 - p j.val
  have hi : (deg H i : ℤ) - a i ≤ 0 := by
    change (deg (G.induce (A : Set W)) i : ℤ) - ((10 - p x : ℕ) : ℤ) ≤ 0
    rw [deg_ind]
    change degIn G A i.val + p x ≤ 10 at hp
    omega
  let L := ((↑({i} : Finset ↥A) : Set ↥A)ᶜ)
  have hf : GraphCapFails (H.induce L) (fun j => a j.val) := by
    by_contra hn
    have hp' : PaysDemands H {i} (fun j => (deg H j : ℤ) - a j) := by
      refine ⟨singleton_nonempty _,fun ω => ⟨0,?_,?_⟩⟩
      · have he : graphPolynomial _ ω = 1 := by
          unfold graphPolynomial
          apply prod_eq_one
          intro e _
          let d := ω.chooseDart e
          exact (d.adj.ne (Subtype.ext ((mem_singleton.mp d.fst.property).trans
            (mem_singleton.mp d.snd.property).symm))).elim
        rw [he]
        simp
      · intro j
        rw [mem_singleton.mp j.property]
        simpa using hi
    have hg := (reciprocal_reversal_and_cut_gluing H).2.1 (fun j => a j) {i}
      (by convert! survive_of_not_fail hn using 1) (Or.inr hp')
    obtain ⟨ω⟩ := orientation_exists H
    obtain ⟨α,hα,hne⟩ := hg.2 ω
    exact hne (h ω α fun j => Int.ofNat_le.mp (hα j))
  let e : (H.induce L) ≃g G.induce (↑(A.erase x) : Set W) :=
    { toEquiv :=
        { toFun := fun j => ⟨j.val.val,mem_erase.mpr
            ⟨fun h => j.property (mem_singleton.mpr (Subtype.ext h)),j.val.property⟩⟩
          invFun := fun j => ⟨⟨j.val,(mem_erase.mp j.property).2⟩,fun h =>
            (mem_erase.mp j.property).1 (congrArg Subtype.val (mem_singleton.mp h))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  apply fail_iso e.symm (b := fun j => a j.val) _ (fun _ => rfl)
  convert! hf using 1

private lemma tight_restriction (F : Finset M.Vert) (p : M.Vert → ℕ)
    (hs : F.card < M.verts.card)
    (hd : ∀ i ∈ F, p i + degIn M.Y F i ≤ deg D i.val)
    (hp : ∀ i ∈ F, p i ≤ 10)
    (hf : GraphCapFails (M.Y.induce (F : Set M.Vert)) (fun i => 10 - p i.val))
    (hb : ∀ Z ⊆ F, Z.card < F.card → inducedEdges M.Y Z + ∑ i ∈ Z, p i ≤
      6 * Z.card + excessCapK Z.card) :
    ∃ R : ProperChargedRestriction M, R.fVerts = F ∧ ∀ i : R.FVert, R.charge i = p i.val := by
  classical
  let G := M.Y.induce (F : Set M.Vert)
  let a := fun i : ↥F => 10 - p i.val
  have hh := (reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hf,by
    intro U hu
    change U.card < Fintype.card ↥F at hu
    rw [Fintype.card_coe] at hu
    let f : ↥U ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    have hu' : Fintype.card ↥U < M.verts.card := by rw [Fintype.card_coe]; omega
    have hr := restriction M (H := G.induce (U : Set ↥F)) f (fun _ _ => Iff.rfl) hu' p (by
      intro i
      have hl : deg (G.induce (U : Set ↥F)) i ≤ deg G i.val := by
        rw [deg_ind]
        exact Nat.le.intro (deg_partition _ _ _)
      have he : deg G i.val = degIn M.Y F (f i) := deg_ind _ _ _
      rw [he] at hl
      exact (Nat.add_le_add_left hl _).trans (hd _ i.val.property)) (by
      intro Z hz
      refine hb Z ?_ ?_
      · intro j hj
        obtain ⟨k,rfl⟩ := hz j hj
        exact k.val.property
      · have hl := (card_le_card (show Z ⊆ univ.image f by
          intro j hj
          obtain ⟨k,rfl⟩ := hz j hj
          exact mem_image_of_mem _ (mem_univ _))).trans card_image_le
        rw [card_univ,Fintype.card_coe] at hl
        omega)
    exact hr.2⟩
  have he : (fun i : ↥(F : Set M.Vert) => (deg G i : ℤ) - a i) =
      fun i => (deg G i : ℤ) + p i.val - 10 := by
    funext i
    have := hp _ i.property
    unfold a
    omega
  have hnp := hh.2
  rw [he] at hnp
  refine ⟨⟨F,hs,fun i => p i.val,fun i => hp i.val i.property,?_,?_,hnp⟩,rfl,fun _ => rfl⟩
  case refine_2 =>
    intro i
    exact (congrFun he i) ▸ hh.1 i
  intro i
  rw [deg_ind]
  exact hd _ i.property

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma single_pot {x : M.Vert} (hu : M.IsUnitVert x) :
    M.potential {x} = 5 := by
  have h := edge_le M.Y {x}
  simp at h
  simp [LoadedMinFailure.potential,h,show M.demand x = 1 from hu]

-- Keep the isolated unit x in A during the cut, then release x at full degree.
-- The potential bound on each one-vertex deletion controls the remaining charges.
set_option maxHeartbeats 600000 in
private lemma tight_core (x r s : M.Vert) (hu : M.IsUnitVert x)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hr : M.Y.Adj x r) (hs : M.Y.Adj x s)
    (A : Finset M.Vert) (hx : x ∈ A) (hxr : r ∉ A) (hxs : s ∉ A)
    (ha : 4 ≤ A.card) (hp : M.potential A ≤ 17)
    (hl : ∀ i ∈ A, i ≠ x → 13 ≤ M.potential (A.erase i)) :
    ∃ R : ProperChargedRestriction M, R.fVerts = A.erase x ∧ R.H = M.potential A - 5 ∧
      ∀ i : R.FVert, R.charge i = M.load i.val + degIn M.Y (univ \ A) i.val ∧
        R.cDemand i = M.demand i.val - bit M.Y x i.val := by
  classical
  let p := fun i => M.load i + degIn M.Y (univ \ A) i
  let F := A.erase x
  have hsize : A.card < M.verts.card := by
    rw [← size_eq]
    exact card_lt_univ_of_notMem hxr
  have hfc : F.card = A.card - 1 := card_erase_of_mem hx
  have hEq (i) : p i + degIn M.Y A i = M.load i + deg M.Y i := by
    unfold p
    have := deg_compl M.Y A i
    omega
  have ht (Z) (hz : Z ⊆ F) := telescope M A Z (hz.trans (erase_subset _ _)) p (fun i _ => hEq i)
  have hten (i) (hi : i ∈ F) : p i ≤ 10 := by
    obtain ⟨hn',hi'⟩ := mem_erase.mp hi
    have h := ht {i} (singleton_subset_iff.mpr hi)
    rw [sum_singleton,card_singleton,sdiff_singleton_eq_erase] at h
    have := hl i hi' hn'
    omega
  let B : Finset M.Vert := {r,s}
  let q := fun i => M.load i + degIn M.Y B i - if i ∈ ({x} : Finset M.Vert) then 1 else 0
  let p' := fun i => p i - if i = x then 1 else 0
  have hpos : 1 ≤ p x := by
    have h := deg_mon M.Y (show ({r} : Finset M.Vert) ⊆ univ \ A by simp [hxr]) x
    rw [degIn_sum,sum_singleton,ite_eq_left hr] at h
    unfold p
    omega
  have hdeg : degIn M.Y A x + p x = 11 := by
    have := hEq x
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hu
    omega
  have hf : FailsOff M B q := two_marks M r s {x} hrs hn (by simp) (by simp [hr.symm,hs.symm])
  have hf' := carve M B A q p' (by simp [B,hrs]) (by omega)
    (by simp [B,hxr,hxs]) hf (by
      intro i hi
      have hix : i ≠ x := fun h => hi (h ▸ hx)
      simp [q,hix]) (by
      intro i _
      have hh := deg_compl M.Y B i
      have := hEq i
      simp only [p',q,mem_singleton]
      split
      · subst i
        have hg : degIn M.Y B x = 2 := by
          simp only [B,degIn_sum,sum_insert (show r ∉ ({s} : Finset M.Vert) by simp [hrs]),
            sum_singleton,hr,hs,↓reduceIte]
        omega
      · omega) (by
      intro i hi
      unfold p'
      split
      · subst i; omega
      · next hn' => have := hten i (mem_erase.mpr ⟨hn',hi⟩); omega)
  have hfail := peel M.Y A x hx p' hf' (by simp [p']; omega)
  have hpp : (fun i : ↥(F : Set M.Vert) => 10 - p' i.val) = fun i => 10 - p i.val := by
    funext i
    simp [p',(mem_erase.mp i.property).1]
  change GraphCapFails (M.Y.induce (F : Set M.Vert)) (fun i => 10 - p' i.val) at hfail
  rw [hpp] at hfail
  have hd (i) (hi : i ∈ F) : p i + degIn M.Y F i ≤ deg D i.val := by
    have hh := deg_mon M.Y (erase_subset x A) i
    exact (Nat.add_le_add_left hh _).trans ((hEq i).le.trans (M.load_le_deg_loss i))
  obtain ⟨R,hF,hq⟩ := tight_restriction M F p (by omega) hd hten hfail (by
    intro Z hz hlt
    rcases Z.eq_empty_or_nonempty with rfl|hz'
    · simpa [excessCapK] using edge_le M.Y ∅
    by_cases h1 : Z.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
      have := hten _ (singleton_subset_iff.mp hz)
      have hh := edge_le M.Y {i}
      simp at hh
      simp [excessCapK,hh,this]
    have h := ht Z hz
    rw [← Nat.cast_sum] at h
    have hc := card_sdiff_of_subset (hz.trans (erase_subset x A))
    have := card_pos.mpr hz'
    have hv := pot_floor M (A \ Z) (by omega) (card_pos.mp (by omega))
    unfold excessCapK at hv ⊢
    omega)
  refine ⟨R,hF,?_,?_⟩
  · have h := ht F (Subset.refl _)
    rw [show A \ F = {x} by ext i; simp [F]; grind,single_pot M hu] at h
    have hnum : numEdges R.F = inducedEdges M.Y F := by
      exact congrArg (inducedEdges M.Y) hF
    have hsum : ∑ i : R.FVert, (R.charge i : ℤ) = ∑ i ∈ F, (p i : ℤ) := by
      simp_rw [hq]
      rw [← hF,sum_subtype R.fVerts (p := fun i => i ∈ R.fVerts) (fun _ => Iff.rfl)]
    unfold ProperChargedRestriction.H
    rw [hnum,hsum,hF]
    exact h
  intro i
  refine ⟨hq i,?_⟩
  have he : deg R.F i = degIn M.Y F i.val := by rw [← hF]; exact deg_ind _ _ _
  have ht' : degIn M.Y F i.val + bit M.Y x i.val = degIn M.Y A i.val := by
    rw [bit_swap,degIn_sum,degIn_sum]
    exact sum_erase_add _ _ hx
  have := hEq i.val
  unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
  rw [he,hq]
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma pos_demand (i : M.Vert) : 1 ≤ M.demand i :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M |>.2.2.2.1 i).1

private lemma core_floor (x r s : M.Vert) (hu : M.IsIsolatedUnit x)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hr : M.Y.Adj x r) (hs : M.Y.Adj x s)
    (A : Finset M.Vert) (hx : x ∈ A) (hxr : r ∉ A) (hxs : s ∉ A)
    (ha : 3 ≤ A.card) : 13 ≤ M.potential A := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h3 : A.card = 3
    · let F := A.erase x
      have hc : F.card = 2 := by unfold F; rw [card_erase_of_mem hx,h3]
      have hsize : (inducedEdges M.Y F : ℤ) ≤ 1 := by
        have := edge_le M.Y F
        rw [hc] at this
        exact_mod_cast this
      have hg := edge_add M.Y F {x} (by simp [F])
      rw [show F ∪ {x} = A by simp [F,hx]] at hg
      have hl : ∑ i ∈ F, ((degIn M.Y {x} i : ℤ) + 1) ≤ ∑ i ∈ F, M.demand i := by
        apply sum_le_sum
        intro i _
        rw [degIn_sum,sum_singleton]
        split
        · next h =>
          have hne : M.demand i ≠ 1 := fun hi => hu.2 i hi h.symm
          have := pos_demand M i
          omega
        · simpa using pos_demand M i
      rw [sum_add_distrib,← Nat.cast_sum,sum_const,hc] at hl
      have ht : ∑ i ∈ F, M.demand i + M.demand x = ∑ i ∈ A, M.demand i :=
        sum_erase_add _ _ hx
      have h₁ := edge_le M.Y {x}
      simp at h₁
      have h₂ : M.demand x = 1 := hu.1
      unfold LoadedMinFailure.potential
      simp only [nsmul_eq_mul,Nat.cast_ofNat,mul_one] at hl
      omega
    by_contra! hp
    obtain ⟨R,hf,he,_⟩ := tight_core M x r s hu.1 hrs hn hr hs A hx hxr hxs (by omega)
      (by omega) (fun i hi hix => ih _ (erase_ssubset hi) (mem_erase.mpr ⟨hix.symm,hx⟩)
        (fun h => hxr (mem_erase.mp h).2) (fun h => hxs (mem_erase.mp h).2)
        (by rw [card_erase_of_mem hi]; omega))
    have hsize : 3 ≤ R.fVerts.card := by rw [hf,card_erase_of_mem hx]; omega
    have := residual_lower R hsize
    omega

-- The last three vertices of a four-step release cannot be a non-clique
-- of residual units, or contain a residual double.
set_option maxHeartbeats 750000 in
private lemma squeeze (x r s t b c d : M.Vert) (hu : M.IsIsolatedUnit x)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hr : M.Y.Adj x r) (hs : M.Y.Adj x s)
    (hb : M.IsDoubleVert b) (hc : M.IsDoubleVert c) (hd : M.IsDoubleVert d)
    (hxb : M.Y.Adj x b) (hxc : M.Y.Adj x c)
    (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d) (hbd : b ≠ d)
    (hbase : ¬ M.Y.Adj b d ∨ ¬ M.Y.Adj x d)
    (hbt : M.Y.Adj b t) (hbs : M.Y.Adj b s)
    (hst : s ≠ t)
    (A : Finset M.Vert) (hx : x ∈ A) (hb' : b ∈ A) (hc' : c ∈ A) (hd' : d ∈ A)
    (hr' : r ∉ A) (hs' : s ∉ A) (ht' : t ∉ A) (hp : M.potential A ≤ 17) : False := by
  classical
  have hdx : d ≠ x := fun h => by
    have h1 : M.demand x = 1 := hu.1
    have h2 : M.demand x = 2 := h ▸ hd
    omega
  have ha : 4 ≤ A.card := by
    have h := card_le_card (show ({x,b,c,d} : Finset M.Vert) ⊆ A by
      simp only [insert_subset_iff,singleton_subset_iff,hx,hb',hc',hd',and_self])
    simpa [hxb.ne,hxc.ne,hdx.symm,hbc.ne,hbd,hcd.ne] using h
  obtain ⟨R,hf,he,hq⟩ := tight_core M x r s hu.1 hrs hn hr hs A hx hr' hs' ha hp
    (fun i hi hix => core_floor M x r s hu hrs hn hr hs _ (mem_erase.mpr ⟨hix.symm,hx⟩)
      (fun h => hr' (mem_erase.mp h).2) (fun h => hs' (mem_erase.mp h).2)
      (by rw [card_erase_of_mem hi]; omega))
  let B : R.FVert := ⟨b,by rw [hf]; exact mem_erase.mpr ⟨hxb.ne',hb'⟩⟩
  let C : R.FVert := ⟨c,by rw [hf]; exact mem_erase.mpr ⟨hxc.ne',hc'⟩⟩
  let E : R.FVert := ⟨d,by rw [hf]; exact mem_erase.mpr ⟨hdx,hd'⟩⟩
  have hB : R.IsCUnit B := by
    rw [ProperChargedRestriction.IsCUnit,(hq B).2]
    simp [B,bit,hxb,show M.demand b = 2 from hb]
  have hC : R.IsCUnit C := by
    rw [ProperChargedRestriction.IsCUnit,(hq C).2]
    simp [C,bit,hxc,show M.demand c = 2 from hc]
  have bad : ¬ (R.F.IsClique (Set.univ : Set R.FVert) ∧ ∀ i : R.FVert, R.IsCUnit i) := by
    rintro ⟨hcl,hu'⟩
    rcases hbase with h|h
    · exact h (hcl (Set.mem_univ B) (Set.mem_univ E) (fun he => hbd (congrArg Subtype.val he)))
    · have h' := hu' E
      rw [ProperChargedRestriction.IsCUnit,(hq E).2] at h'
      simp [E,bit,h,show M.demand d = 2 from hd] at h'
  have hqB : 2 ≤ R.charge B := by
    have hg := deg_mon M.Y (show ({s,t} : Finset M.Vert) ⊆ univ \ A by
      simp only [insert_subset_iff,singleton_subset_iff,mem_sdiff,mem_univ,hs',ht']; simp) b
    rw [degIn_sum,sum_insert (by simp [hst]),sum_singleton,ite_eq_left hbs,ite_eq_left hbt] at hg
    rw [(hq B).1]
    change 2 ≤ M.load b + degIn M.Y (univ \ A) b
    omega
  have hcR : 3 ≤ R.fVerts.card := by rw [hf,card_erase_of_mem hx]; omega
  have hh : R.H = 12 := by
    have := residual_lower R hcR
    omega
  by_cases h4 : 4 ≤ R.fVerts.card
  · have := ((master_short_token_and_clique_release M).2.2.1 R h4 hh).1
      (fun h => bad h.2) B C hB hC hbc
    omega
  have hc3 : Fintype.card R.FVert = 3 := by rw [Fintype.card_coe]; omega
  have hmax (i : R.FVert) : deg R.F i ≤ 2 := by
    have h := R.F.degree_lt_card_verts i
    rw [hc3] at h
    simpa only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] using Nat.le_of_lt_succ h
  have hmin (i : R.FVert) : 11 ≤ deg R.F i + R.charge i := by
    have hi : 1 ≤ R.cDemand i := R.pos_demands i
    unfold ProperChargedRestriction.cDemand at hi
    omega
  have hsum := handshake R.F
  have hlow : ∑ i : R.FVert, 11 ≤ ∑ i, (deg R.F i + R.charge i) :=
    sum_le_sum fun i _ => hmin i
  have heq : ∑ i, deg R.F i ≤ ∑ _ : R.FVert, 2 := sum_le_sum fun i _ => hmax i
  unfold ProperChargedRestriction.H at hh
  rw [← Nat.cast_sum] at hh
  rw [sum_const,card_univ,hc3,smul_eq_mul,sum_add_distrib] at hlow
  rw [sum_const,card_univ,hc3,smul_eq_mul] at heq
  have hdeg (i : R.FVert) : deg R.F i = 2 := by
    by_contra h
    have hl := sum_lt_sum (s := univ) (f := deg R.F) (g := fun _ => 2)
      (fun j _ => hmax j) ⟨i,mem_univ _,lt_of_le_of_ne (hmax i) h⟩
    rw [sum_const,card_univ,hc3,smul_eq_mul] at hl
    omega
  apply bad
  constructor
  · intro i _ j _ hij
    have h := hdeg i
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at h
    exact (R.F.degree_eq_card_sub_one i).mp (by omega) hij
  · intro i
    by_contra hi
    have h : 11 < deg R.F i + R.charge i := by
      unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand at hi
      have := hmin i
      omega
    have hl := sum_lt_sum (s := univ) (f := fun _ => 11) (g := fun j => deg R.F j + R.charge j)
      (fun j _ => hmin j) ⟨i,mem_univ _,h⟩
    rw [sum_const,card_univ,hc3,smul_eq_mul,sum_add_distrib] at hl
    omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma fail_int {W : Type*} [Fintype W] (G : SimpleGraph W) (a : W → ℕ)
    (h : GraphCapFailsInt G (fun i => a i)) : GraphCapFails G a := by
  intro ω α ha
  rcases h ω with ⟨v,hv⟩|hf
  · exact (Int.natCast_nonneg _).not_gt hv |>.elim
  exact hf α fun i => Int.ofNat_le.mpr (ha i)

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
  have ht := (master_short_token_and_clique_release M).1 F g v S hG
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
  change GraphCapFailsInt (G.induce L)
    (fun i => (g i.val : ℤ) - if G.Adj v i.val ∧ i.val ∉ S then 1 else 0) at ht
  rw [he] at ht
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
  exact fail_iso j.symm (fail_int _ _ ht) fun _ => rfl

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
    ∃ A U : Finset M.Vert, U ⊆ A ∧ Disjoint A B ∧ A.card < M.verts.card ∧
      M.potential A ≤ 6 * (B.card : ℤ) - 1 ∧
      (∀ i, i ∉ B → M.demand i ≤ (degIn M.Y U i : ℤ) + (if i ∈ K then 1 else 0) → i ∈ U) := by
  classical
  let q := fun i => M.load i + degIn M.Y B i - if i ∈ K then 1 else 0
  obtain ⟨F,Z,hd,hz,hp,h3,hbad⟩ := violation M B q hn hc (fun i => Nat.sub_le _ _) hf
  let A := univ \ (Z ∪ B)
  let U := univ \ (F ∪ B)
  have hdis : Disjoint A B := disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp hi).2 (mem_union_right _ hi')
  refine ⟨A,U,sdiff_subset_sdiff (Subset.refl _) (union_subset_union hz (Subset.refl _)),hdis,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := hn
    rw [← size_eq]
    exact card_lt_univ_of_notMem (x := i) fun h => disjoint_left.mp hdis h hi
  · have h := bad_potential M B Z (Disjoint.mono_left hz hd)
      (hbad.trans (Nat.add_le_add_left (sum_le_sum (fun i _ => Nat.sub_le _ _)) _))
    have hq : 0 ≤ ∑ i ∈ B, (M.load i : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
    unfold A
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
  obtain ⟨A,U,hsub,_,hsize,hp,step⟩ := cascade M {s,r} {x,b} (by simp [hrs.symm]) (by simp)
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
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- A zero-load mark at one end forces contact with the exterior of b.
private lemma contact (x b c d r s t : M.Vert)
    (hu : M.IsIsolatedUnit x) (hb : M.IsDoubleVert b) (hc : M.IsDoubleVert c)
    (hd : M.IsDoubleVert d) (hxb : M.Y.Adj x b) (hxc : M.Y.Adj x c)
    (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d) (hbd : b ≠ d)
    (hbase : (M.Y.Adj x d ∧ ¬ M.Y.Adj b d) ∨ (M.Y.Adj b d ∧ ¬ M.Y.Adj x d))
    (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) (hbs : M.Y.Adj b s)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hl : M.load s = 0)
    (hbr : b ≠ r) (hcr : c ≠ r) (hdr : d ≠ r) (hcs : c ≠ s) (hds : d ≠ s)
    (ht : M.Y.Adj b t) (htx : t ≠ x) (htc : t ≠ c) (htd : t ≠ d)
    (hts : t ≠ s) (htr : t ≠ r) : M.Y.Adj s t := by
  classical
  by_contra hnt
  let B : Finset M.Vert := {r,t}
  have hf := omit_pair M x b r s hxb hr hs hbs B (by simp [B])
    (by simp [B,hrs.symm,hts.symm]) (by simp [B,htr.symm])
    (by rw [degIn_sum,sum_insert (by simp [htr.symm]),sum_singleton,
            ite_eq_right (fun h => hn h.symm),ite_eq_right hnt])
    hl (by have := one_deg M (show t ∈ B by simp [B]) ht; omega) (delete_two M r t htr.symm)
  obtain ⟨A,U,hsub,hdis,_,hp,step⟩ := cascade M (insert s B) {x,b}
    (by simp [B,hrs.symm,hts.symm,htr.symm]) (by simp)
    (by simp [hs,hbs]) hf
  have hx := step x (by simp [B,hs.ne,hr.ne,htx.symm]) (by simp [show M.demand x = 1 from hu.1])
  have hb' := step b (by simp [B,hbs.ne,hbr,ht.ne]) (by
    have := one_deg M hx hxb.symm
    simp only [show M.demand b = 2 from hb,mem_insert,mem_singleton,or_true,↓reduceIte]
    omega)
  have hc' := step c (by simp [B,hcs,hcr,htc.symm]) (by
    have := two_deg M hx hb' hxb.ne hxc.symm hbc.symm
    unfold LoadedMinFailure.IsDoubleVert at hc
    omega)
  have hd' := step d (by simp [B,hds,hdr,htd.symm]) (by
    unfold LoadedMinFailure.IsDoubleVert at hd
    rcases hbase with h|h
    · have := two_deg M hx hc' hxc.ne h.1.symm hcd.symm
      omega
    · have := two_deg M hb' hc' hbc.ne h.1.symm hcd.symm
      omega)
  exact squeeze M x r s t b c d hu hrs hn hr hs hb hc hd hxb hxc hbc hcd hbd
    (hbase.imp And.right And.right) ht hbs hts.symm A (hsub hx) (hsub hb') (hsub hc')
    (hsub hd') (disjoint_right.mp hdis (by simp [B])) (disjoint_right.mp hdis (by simp))
    (disjoint_right.mp hdis (by simp [B])) (by
      rw [show (insert s B).card = 3 by simp [B,hrs.symm,hts.symm,htr.symm]] at hp
      exact hp)
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
private abbrev DX (x i : M.Vert) := M.IsDoubleVert i ∧ M.Y.Adj x i

private lemma no_extra {x b a c : M.Vert} (hu : M.IsUnitVert x)
    (hb : DX M x b) (ha : M.Y.Adj x a) (hc : M.Y.Adj x c)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hac : a ≠ c) (hn : ¬ M.Y.Adj a c) :
    M.IsIsolatedUnit x ∧ M.load a + M.load c ≤ 1 ∧
    ∀ t, DX M x t → t ≠ a → t ≠ c → ¬ M.Y.Adj b t := by
  obtain ⟨hi,hp,he,_⟩ := master_nonedge_merger_suppression M x b a c ∅ hu hb.1 hb.2
    hac hn ha hc hab.symm hbc (by simp) (by simp)
  exact ⟨hi,by have := upper M; omega,fun t ht hta htc hbt => he t hta htc ht.1 ⟨ht.2,hbt⟩⟩

private lemma exterior {x b a c : M.Vert} (hu : M.IsUnitVert x)
    (hb : DX M x b) (ha : DX M x a) (hc : DX M x c)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hac : a ≠ c) (hn : ¬ M.Y.Adj a c)
    (t : M.Vert) (ht : M.Y.Adj b t) (htx : t ≠ x) (hta : t ≠ a) (htc : t ≠ c) :
    ¬ M.IsUnitVert t ∧ (M.IsDoubleVert t → ¬ M.Y.Adj x t ∧
      (M.load a = 0 → M.load c = 0 → M.Y.Adj a t → ¬ M.Y.Adj c t)) := by
  obtain ⟨_,_,hex,R,_,_,_,hf,hq,hz⟩ := master_nonedge_merger_suppression M x b a c ∅
    hu hb.1 hb.2 hac hn ha.2 hc.2 hab.symm hbc (by simp) (by simp)
  let i : R.FVert := ⟨t,(hf t).mpr ⟨htx,ht.ne',hta,htc⟩⟩
  have hq' (j : R.FVert) :
      R.charge j = M.load j.val + (bit M.Y a j.val + bit M.Y c j.val) := by
    simpa [bit,add_assoc] using hq j
  have he : R.cDemand i = M.demand t - bit M.Y x t - 1 := by
    rw [deg_pair R hb.2 hac ha.2 hc.2 hab.symm hbc hf hq']
    simp [i,bit,ht]
  have hp : 1 ≤ R.cDemand i := R.pos_demands i
  constructor
  · unfold LoadedMinFailure.IsUnitVert
    omega
  intro hd
  have hm : ¬ M.Y.Adj x t := fun h => hex t hta htc hd ⟨h,ht⟩
  refine ⟨hm,fun h₁ h₂ h₃ h₄ => hz h₁ h₂ rfl i ?_ ⟨h₃,h₄⟩⟩
  simp [ProperChargedRestriction.IsCUnit,he,bit,hm,show M.demand t = 2 from hd]

private lemma find_outside (P : M.Vert → Prop) (S : Finset M.Vert)
    (h : S.card < Nat.card {i // P i}) : ∃ i, P i ∧ i ∉ S := by
  by_contra! hn
  have ht := Nat.card_le_card_of_injective (fun i : {i // P i} => (⟨i.val,hn _ i.property⟩ : ↥S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  rw [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe] at ht
  omega

private lemma nonadj_symm {x y : M.Vert} (h : ¬ M.Y.Adj x y) : ¬ M.Y.Adj y x :=
  fun ha => h ha.symm

set_option maxHeartbeats 900000 in
private lemma four_end {x a b c d : M.Vert} (hu : M.IsIsolatedUnit x)
    (hX : 10 ≤ Nat.card {i // DX M x i})
    (hT : ∀ i, M.IsDoubleVert i → Nat.card {z // M.IsCenterVert z ∧ M.Y.Adj i z} ≤ 1)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d)
    (hn : ¬ M.Y.Adj a c) (hn' : ¬ M.Y.Adj b d) : 0 < M.load a := by
  classical
  by_contra! hl
  have hz : M.load a = 0 := by omega
  have he := (no_extra M hu.1 hb ha.2 hc.2 hab hbc hac hn).2.2
  have hr : ∃ r, DX M x r ∧ r ∉ ({a,b,c,d} : Finset M.Vert) ∧ ¬ M.Y.Adj r a := by
    obtain ⟨j,hj,hjo⟩ := find_outside M (DX M x) {a,b,c,d} (by
      apply lt_of_lt_of_le _ hX; simp [hab.ne,hac,had,hbc.ne,hbd,hcd.ne])
    by_cases hj' : M.Y.Adj j a
    · simp only [mem_insert,mem_singleton,not_or] at hjo
      obtain ⟨k,hk,hko⟩ := find_outside M (DX M x) {j,a,b,c,d} (by
        apply lt_of_lt_of_le _ hX; simp [hjo.1,hjo.2.1,hjo.2.2.1,hjo.2.2.2,hab.ne,hac,had,hbc.ne,hbd,hcd.ne])
      obtain ⟨hkj,hk'⟩ := not_or.mp (mt mem_insert.mpr hko)
      have ht := (no_extra M hu.1 ha hb.2 hj.2 hab.symm hj'.symm (Ne.symm hjo.2.1)
        (he j hj hjo.1 hjo.2.2.1)).2.2
      exact ⟨k,hk,hk',nonadj_symm M (ht k hk (by simp at hk'; tauto) hkj)⟩
    exact ⟨j,hj,hjo,hj'⟩
  obtain ⟨r,hr,hro,hrn⟩ := hr
  simp only [mem_insert,mem_singleton,not_or] at hro
  obtain ⟨hra,hrb,hrc,hrd⟩ := hro
  have hbr := he r hr hra hrc
  have hbl := propagate_zero M x b r a c hu.1 hb.1 hc.1 hb.2 hc.2 hbc hr.2 ha.2 hab.symm
    hra (Ne.symm hrb) (Ne.symm hrc) hac.symm hrn hz
  have hcl := propagate_zero M x c r b d hu.1 hc.1 hd.1 hc.2 hd.2 hcd hr.2 hb.2 hbc.symm
    hrb (Ne.symm hrc) (Ne.symm hrd) hbd.symm (nonadj_symm M hbr) hbl
  let T := univ.filter fun z => M.IsCenterVert z ∧ M.Y.Adj b z
  have ht : T.card ≤ 1 := by
    have heq : T.card = Nat.card {z // M.IsCenterVert z ∧ M.Y.Adj b z} := by
      rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp [T])
    exact heq ▸ hT b hb.1
  have hdeg : deg M.Y b = 12 := by
    have := hb.1
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at this
    omega
  have pick (i : M.Vert) : ∃ t, M.Y.Adj b t ∧ t ≠ i ∧ t ≠ x ∧ t ≠ a ∧ t ≠ c ∧
      t ≠ d ∧ t ≠ r ∧ M.IsDoubleVert t ∧ ¬ M.Y.Adj x t ∧ M.Y.Adj a t ∧ ¬ M.Y.Adj c t := by
    obtain ⟨t,hbt,ho⟩ := find_outside M (M.Y.Adj b) (insert i (insert x (insert a (insert c T)))) (by
      change _ < deg M.Y b
      exact lt_of_le_of_lt (card_insert_le _ _) (by
        have := card_insert_le x (insert a (insert c T))
        have := card_insert_le a (insert c T)
        have := card_insert_le c T
        omega))
    simp only [mem_insert,not_or] at ho
    obtain ⟨hti,htx,hta,htc,htT⟩ := ho
    have htd : t ≠ d := fun h => hn' (h ▸ hbt)
    have htr : t ≠ r := fun h => hbr (h ▸ hbt)
    have he' := exterior M hu.1 hb ha hc hab hbc hac hn t hbt htx hta htc
    have hdt : M.IsDoubleVert t := by
      have ht' : ¬ M.IsCenterVert t := fun h => htT (mem_filter.mpr ⟨mem_univ _,h,hbt⟩)
      have := pos_demand M t
      have hne := he'.1
      unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.IsUnitVert LoadedMinFailure.IsCenterVert at *
      omega
    have hat := contact M x b c d r a t hu hb.1 hc.1 hd.1 hb.2 hc.2 hbc hcd hbd
      (.inl ⟨hd.2,hn'⟩) hr.2 ha.2 hab.symm hra hrn hz (Ne.symm hrb) (Ne.symm hrc) (Ne.symm hrd) hac.symm
      had.symm hbt htx htc htd hta htr
    exact ⟨t,hbt,hti,htx,hta,htc,htd,htr,hdt,(he'.2 hdt).1,hat,(he'.2 hdt).2 hz hcl hat⟩
  obtain ⟨t,hbt,_,_,_,htc,_,htr,hdt,hxt,hat,_⟩ := pick x
  obtain ⟨s,hbs,hst,hsx,hsa,hsc,_,hsr,_,_,_,hcs⟩ := pick t
  have hrc' := (no_extra M hu.1 hc hb.2 hd.2 hbc hcd hbd hn').2.2 r hr hrb hrd
  exact hcs (contact M x b a t r c s hu hb.1 ha.1 hdt hb.2 ha.2 hab.symm hat hbt.ne
    (.inr ⟨hbt,hxt⟩) hr.2 hc.2 hbc hrc (nonadj_symm M hrc') hcl (Ne.symm hrb) (Ne.symm hra)
    htr hac htc hbs hsx hsa hst hsc hsr)

end
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- The marks b and d omit the singleton a and the edge xc respectively.
-- The singleton is either strictly heavier or backed by d.
set_option maxHeartbeats 600000 in
private lemma cyclic {x a b c d : M.Vert}
    (hxa : x ≠ a) (hxb : M.Y.Adj x b) (hxc : M.Y.Adj x c) (hxd : M.Y.Adj x d)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hn : ¬ M.Y.Adj b d) (hl : M.load b = 0) (hl' : M.load d = 0)
    (hp : M.load a ≠ 0 ∨ M.Y.Adj a d) :
    FailsOff M {b,d} (fun i => M.load i + degIn M.Y {b,d} i -
      if i ∈ ({x,c,a} : Finset M.Vert) then 1 else 0) := by
  classical
  let Z : Finset M.Vert := {b,d}
  let O := fun i : M.Vert => if i = b then ({a} : Finset M.Vert) else {x,c}
  have ob : O b = {a} := by simp [O]
  have od : O d = {x,c} := by simp [O,hbd.symm]
  have ho (i) (hi : i ∈ Z) : M.Y.IsClique (O i : Set M.Vert) := by
    rcases mem_insert.mp hi with rfl|h
    · simp [ob]
    rw [mem_singleton.mp h,od]
    simp [hxc]
  have hfail := clique_merge_and_cyclic_omissions.2.2 M.Y M.cap 10 Z O M.fails_loaded_caps
    (by
      intro i hi j hj hne
      simp only [mem_coe,Z,mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
        first | exact hn | exact nonadj_symm M hn | contradiction)
    (by simp [Z,LoadedMinFailure.cap,hl,hl']) (fun _ _ => Nat.sub_le _ _)
    (by simp only [Z,forall_mem_insert,mem_singleton,forall_eq,ob,od]; simp [hab.symm,hab.ne,had,hxb.ne,hxd.ne,hbc.ne',hcd.ne,hxd.symm,hcd.symm])
    (by
      intro i hi _
      rcases mem_insert.mp hi with hi|hi
      · subst i
        rcases hp with hp|hp
        · left
          simp [ob,LoadedMinFailure.cap]
          omega
        · right
          refine ⟨d,by simp [Z,hbd.symm],by simp [ob,hp.symm],?_⟩
          simp [ob,od,hxa.symm,hac]
      rw [mem_singleton.mp hi,od]
      right
      refine ⟨b,by simp [Z,hbd],by simp [hxb.symm,hbc],?_⟩
      simp [ob,hxa.symm,hac])
  have he : M.Y ⊔ SimpleGraph.fromRel (fun u w => ∃ i ∈ Z, u ∈ O i ∧ w ∈ O i) = M.Y := by
    apply sup_eq_left.mpr
    intro u w h
    rcases (fromRel_adj _ _ _).mp h with ⟨hne,⟨i,hi,h₁,h₂⟩|⟨i,hi,h₂,h₁⟩⟩ <;>
      exact ho i hi h₁ h₂ hne
  let K : Finset M.Vert := {x,c,a}
  let q := fun i => M.load i + degIn M.Y Z i - if i ∈ K then 1 else 0
  have hf : FailsOff M Z q := by
    dsimp only at hfail
    rw [he] at hfail
    have heq : (fun i : ↥((Z : Set M.Vert)ᶜ) => (M.cap i.val : ℤ) -
        ((Z.filter fun j => M.Y.Adj j i.val ∧ i.val ∉ O j).card : ℤ)) =
        fun i => ((10 - q i.val : ℕ) : ℤ) := by
      funext i
      have hv := load_five M i.val
      unfold q LoadedMinFailure.cap
      rw [degIn_sum,card_filter]
      simp only [Z,sum_insert (show b ∉ ({d} : Finset M.Vert) by simp [hbd]),
        sum_singleton,ob,od,K,mem_insert,mem_singleton,adj_comm M.Y b,adj_comm M.Y d]
      by_cases hx : i.val = x
      · rw [hx] at hv; simp [hx,hxb,hxd,hxa]
        omega
      by_cases hi : i.val = c
      · rw [hi] at hv; simp [hi,hbc.symm,hcd,hac.symm]
        omega
      by_cases hi' : i.val = a
      · rw [hi'] at hv; simp [hi',hab,hxa.symm,hac]
        split_ifs <;> omega
      simp only [hx,hi,hi',not_false_eq_true,and_true,or_false,↓reduceIte]
      split_ifs <;> omega
    rw [heq] at hfail
    exact fail_int _ _ hfail
  exact hf

set_option maxHeartbeats 600000 in
private lemma zero_tip {x a b c d : M.Vert} (hu : M.IsUnitVert x)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hn : ¬ M.Y.Adj b d) (hl : M.load b = 0) (hl' : M.load d = 0) :
    M.load a = 0 := by
  classical
  by_contra! hp
  let Z : Finset M.Vert := {b,d}
  let K : Finset M.Vert := {x,c,a}
  have hf := cyclic M ha.2.ne hb.2 hc.2 hd.2 hab hbc hcd hac had hbd hn hl hl' (.inl hp)
  obtain ⟨A,U,hsub,_,hsize,hpot,step⟩ := cascade M Z K (by simp [Z,hbd]) (by simp [Z])
    (by simp [K,Z,hb.2,hbc.symm,hab]) hf
  have hx := step x (by simp [Z,hb.2.ne,hd.2.ne]) (by simp [K,show M.demand x = 1 from hu])
  have release (i) (hi : DX M x i) (hiz : i ∉ Z) (hik : i ∈ K) : i ∈ U := by
    apply step i hiz
    have := one_deg M hx hi.2.symm
    rw [ite_eq_left hik,show M.demand i = 2 from hi.1]
    omega
  have hc' := release c hc (by simp [Z,hbc.ne',hcd.ne]) (by simp [K])
  have ha' := release a ha (by simp [Z,hab.ne,had]) (by simp [K])
  have hcard : 3 ≤ A.card := by
    have hh := card_le_card (show ({x,a,c} : Finset M.Vert) ⊆ A by
      simp only [insert_subset_iff,singleton_subset_iff,hsub hx,hsub ha',hsub hc',and_self])
    simpa [ha.2.ne,hc.2.ne,hac] using hh
  have h₁ := pot_floor M A hsize ⟨_,hsub hx⟩
  simp [Z,hbd] at hpot
  unfold excessCapK at h₁
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma bipY : IsBiplanar M.Y :=
  isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.1 D _ M.isBiplanar_D

private lemma max_two {x b a c : M.Vert} (hu : M.IsUnitVert x)
    (hb : DX M x b) (ha : DX M x a) (hc : DX M x c)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hac : a ≠ c)
    (t : M.Vert) (ht : DX M x t) (hta : t ≠ a) (htc : t ≠ c) : ¬ M.Y.Adj b t := by
  classical
  intro hbt
  have h₁ : M.Y.Adj a c := by
    by_contra hn
    exact (no_extra M hu hb ha.2 hc.2 hab hbc hac hn).2.2 t ht hta htc hbt
  have h₂ : M.Y.Adj a t := by
    by_contra hn
    exact (no_extra M hu hb ha.2 ht.2 hab hbt hta.symm hn).2.2 c hc hac.symm htc.symm hbc
  have h₃ : M.Y.Adj c t := by
    by_contra hn
    exact (no_extra M hu hb hc.2 ht.2 hbc.symm hbt htc.symm hn).2.2 a ha hac hta.symm hab.symm
  have h := unit_double_neighbors_clique_le_three M x hu {a,b,c,t}
    (by simp only [forall_mem_insert,mem_singleton,forall_eq]; exact ⟨ha,hb,hc,ht⟩)
    (by simp [isClique_insert,hab,hbc,hbt,h₁,h₂,h₃])
  simp [hab.ne,hac,hta.symm,hbc.ne,hbt.ne,htc.symm] at h

-- Any additional neighbor of x meeting an interior vertex must see both flanks.
private lemma fans {x b a c : M.Vert} (hu : M.IsUnitVert x)
    (hb : DX M x b) (ha : DX M x a) (hc : DX M x c)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hac : a ≠ c)
    (t : M.Vert) (ht : M.Y.Adj x t) (hta : t ≠ a) (htc : t ≠ c) (hbt : M.Y.Adj b t) :
    M.Y.Adj a t ∧ M.Y.Adj c t := by
  constructor
  · by_contra hn
    exact (no_extra M hu hb ha.2 ht hab hbt hta.symm hn).2.2 c hc hac.symm htc.symm hbc
  · by_contra hn
    exact (no_extra M hu hb hc.2 ht hbc.symm hbt htc.symm hn).2.2 a ha hac hta.symm hab.symm

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}

private lemma peel_off {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (B : Finset W) (p : W → ℕ) (x y : W) (hx : x ∉ B) (hy : y ∉ B)
    (hxy : G.Adj x y)
    (h : GraphCapFails (G.induce (↑B : Set W)ᶜ) (fun i => 10 - p i.val))
    (hp : deg G x + p x ≤ 10 + degIn G B x)
    (hp' : deg G y + p y ≤ 11 + degIn G B y) :
    GraphCapFails (G.induce (↑(((univ \ B).erase x).erase y) : Set W)) (fun i => 10 - p i.val) := by
  let A := univ \ B
  let e : (G.induce (A : Set W)) ≃g G.induce ((B : Set W)ᶜ) :=
    { toEquiv := ⟨fun i => ⟨i.val,(mem_sdiff.mp i.property).2⟩,
        fun i => ⟨i.val,mem_sdiff.mpr ⟨mem_univ _,i.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
      map_rel_iff' := Iff.rfl }
  have hx' : x ∈ A := mem_sdiff.mpr ⟨mem_univ _,hx⟩
  have h₁ (i) : degIn G B i + degIn G A i = deg G i := deg_compl G B i
  have h₂ : degIn G (A.erase x) y + 1 = degIn G A y := by
    simp only [degIn_sum]
    have ht := sum_erase_add A (fun j => if G.Adj y j then 1 else 0 : W → ℕ) hx'
    rwa [ite_eq_left hxy.symm] at ht
  apply peel G (A.erase x) y (mem_erase.mpr ⟨hxy.ne',mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩)
  · exact peel G A x hx' p (fail_iso e h (fun _ => rfl)) (by have := h₁ x; omega)
  · have := h₁ y
    omega

-- Merging j and k at the common unit d releases the edge de. The residual
-- potential of its two endpoints leaves at most eleven units of excess.
set_option maxHeartbeats 500000 in
private lemma pair_impossible (R : ProperChargedRestriction M)
    (hh : R.H = 12) (hsize : 4 ≤ R.fVerts.card) (d e j k : R.FVert)
    (hd : R.IsCUnit d) (he : R.IsCUnit e) (hde : R.F.Adj d e)
    (hdj : R.F.Adj d j) (hdk : R.F.Adj d k) (hej : e ≠ j) (hek : e ≠ k)
    (hjk : j ≠ k) (hn : ¬ R.F.Adj j k)
    (hlo : 4 ≤ R.charge j + R.charge k) (hhi : R.charge j + R.charge k ≤ 10 + R.charge d) :
    False := by
  classical
  have hq := charge_six R hsize hh
  have hfail : GraphCapFails R.F (fun i => 10 - R.charge i) := by
    apply (reciprocal_reversal_and_cut_gluing R.F).2.2.2 ⟨d⟩
    have eq : (fun i => (deg R.F i : ℤ) - ((10 - R.charge i : ℕ) : ℤ)) = R.cDemand := by
      funext i
      have := hq i
      unfold ProperChargedRestriction.cDemand
      omega
    rw [eq]
    exact R.nonpaying
  let B : Finset R.FVert := {j,k}
  have hb : B.card = 2 := by simp [B,hjk]
  let p := fun i => R.charge i + degIn R.F B i - if i ∈ ({d} : Finset R.FVert) then 1 else 0
  have hf := pair_fail R.F R.charge (fun i => (hq i).trans (by decide))
    hfail j k {d} hjk hn (by simp)
    (by simp [hdj.symm,hdk.symm]) (by simpa)
  let S := ((univ \ B).erase d).erase e
  have hf' := peel_off R.F B p d e (by simp [B,hdj.ne,hdk.ne]) (by simp [B,hej,hek]) hde hf
    (by
      unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand at hd
      have hl : degIn R.F B d = 2 := by
        simp only [B,degIn_sum,sum_insert (show j ∉ ({k} : Finset R.FVert) by simp [hjk]),
          sum_singleton,hdj,hdk,↓reduceIte]
      simp only [p,mem_singleton,hl,↓reduceIte]
      omega)
    (by
      unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand at he
      unfold p
      omega)
  let H := R.F.induce (S : Set R.FVert)
  let f : ↥S ↪ V := ((Function.Embedding.subtype _).trans
    (Function.Embedding.subtype _)).trans (Function.Embedding.subtype _)
  have hle (i) : p i ≤ 8 := by
    have ht : degIn R.F B i ≤ B.card := by rw [degIn_sum,← card_filter]; exact card_filter_le _ _
    have := hq i
    unfold p
    omega
  obtain ⟨L,hL⟩ := realize (G := D) (H := H) f (fun _ _ => Iff.rfl) (fun i => p i.val)
    (fun i => (hle i.val).trans (by decide)) (by
      intro i
      have hS : S ⊆ univ \ B := (erase_subset _ _).trans (erase_subset _ _)
      have := deg_mon R.F hS i.val
      have := deg_compl R.F B i.val
      have : R.charge i.val + deg R.F i.val ≤ deg D (f i) := R.charge_le_deg_loss i.val
      change p i.val + deg (R.F.induce (S : Set R.FVert)) i ≤ _
      rw [deg_ind]
      unfold p
      omega) (by
      intro U
      by_cases hs : U.card ≤ 2
      · have h₁ := edge_le H U
        have h₂ : ∑ i ∈ U, p i.val ≤ U.card * 8 := by
          rw [← show (U.card • (8 : ℕ)) = U.card * 8 by simp,← sum_const]
          exact sum_le_sum fun i _ => hle _
        generalize U.card = n at *
        interval_cases n <;> norm_num only [Nat.choose,excessCapK] at h₁ ⊢ <;> omega
      let g : ↥S ↪ R.FVert := Function.Embedding.subtype _
      have hu : U.image g ⊆ S := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := mem_image.mp hi
        exact j.property
      have hB : Disjoint (U.image g) B := disjoint_left.mpr fun i hi =>
        (mem_sdiff.mp (mem_erase.mp (mem_erase.mp (hu hi)).2).2).2
      have ht := residual_general R d e hde.ne B (U.image g) hB
        (fun h => (mem_union.mp h).elim (fun h => (mem_erase.mp (mem_erase.mp (hu h)).2).1 rfl)
          (by simp [B,hdj.ne,hdk.ne]))
        (fun h => (mem_union.mp h).elim (fun h => (mem_erase.mp (hu h)).1 rfl)
          (by simp [B,hej,hek]))
      rw [edges_image (G := H) g (fun _ _ => Iff.rfl),sum_image g.injective.injOn,
        card_image_of_injective _ g.injective,hb,hh,show ∑ i ∈ B, R.charge i =
          R.charge j + R.charge k by simp [B,hjk]] at ht
      have hl : ∑ i ∈ U, p i.val ≤ ∑ i ∈ U, (R.charge (g i) + degIn R.F B (g i)) :=
        sum_le_sum fun i _ => Nat.sub_le _ _
      change (inducedEdges H U : ℤ) + ↑(∑ i ∈ U, (R.charge (g i) + degIn R.F B (g i))) +
        ↑(R.charge j + R.charge k) ≤ 6 * (U.card : ℤ) + 12 + 6 * ((2 : ℕ) : ℤ) - 9 at ht
      unfold excessCapK
      omega) hf'
  have := M.least_order L
  have hs : S.card ≤ R.fVerts.card := by
    have hh := card_le_univ S
    rw [Fintype.card_coe] at hh
    exact hh
  change L.verts.card = Fintype.card ↥S at hL
  rw [Fintype.card_coe] at hL
  have := R.proper
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- Omit t when identifying a and c at xb. The exemption lowers the excess
-- by one and preserves all residual demands away from t.
set_option maxHeartbeats 600000 in
private lemma omitted_core {x a b c t : M.Vert} (hx : M.IsUnitVert x)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hac : a ≠ c) (hn : ¬ M.Y.Adj a c)
    (hla : M.load a = 0) (hlc : M.load c = 0)
    (htx : t ≠ x) (hat : M.Y.Adj a t) (hbt : M.Y.Adj b t) (hct : M.Y.Adj c t) :
    ∃ R : ProperChargedRestriction M, R.H = 12 ∧ 4 ≤ R.fVerts.card ∧
      (∀ i, i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ b ∧ i ≠ a ∧ i ≠ c) ∧
      (∀ i : R.FVert, R.charge i = M.load i.val + bit M.Y a i.val + bit M.Y c i.val -
        if i.val = t then 1 else 0) ∧
      (∀ i : R.FVert, i.val ≠ t →
        R.cDemand i = M.demand i.val - bit M.Y x i.val - bit M.Y b i.val) := by
  classical
  let B : Finset M.Vert := {a,c}
  let F := ((univ \ B).erase x).erase b
  let p := fun i => M.load i + degIn M.Y B i - if i ∈ ({x,b,t} : Finset M.Vert) then 1 else 0
  have hf (i) : i ∈ F ↔ i ≠ x ∧ i ≠ b ∧ i ≠ a ∧ i ≠ c := by
    simp only [F,B,mem_erase,mem_sdiff,mem_univ,mem_insert,mem_singleton]; tauto
  have hd (i) : degIn M.Y B i = bit M.Y a i + bit M.Y c i := by
    rw [bit_swap M.Y a,bit_swap M.Y c]
    simp only [B,degIn_sum,bit,sum_insert (show a ∉ ({c} : Finset M.Vert) by simp [hac]),sum_singleton]
  have h₀ := cyclic M htx.symm ha.2 hb.2 hc.2 hat.symm hab hbc hbt.ne' hct.ne' hac hn hla hlc (.inr hct.symm)
  have h₁ := peel_off M.Y B p x b (by simp [B,ha.2.ne,hc.2.ne]) (by simp [B,hab.ne',hbc.ne])
    hb.2 h₀ (by
      have hu := hx
      unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hu
      have := one_deg M (show a ∈ B by simp [B]) ha.2
      simp only [p,mem_insert,true_or,↓reduceIte]
      omega) (by
      have hu := hb.1
      unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at hu
      have := one_deg M (show a ∈ B by simp [B]) hab.symm
      simp only [p,mem_insert,true_or,or_true,↓reduceIte]
      omega)
  have hs : F.card + 4 = M.verts.card := by
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
    unfold F
    rw [card_erase_of_mem (by simp [B,hb.2.ne',hab.ne',hbc.ne]),
      card_erase_of_mem (by simp [B,ha.2.ne,hc.2.ne]),card_sdiff_of_subset (subset_univ _),
      card_univ,size_eq,show B.card = 2 by simp [B,hac]]
    omega
  have hdis : Disjoint F B := disjoint_left.mpr fun i hi =>
    (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hi).2).2).2
  obtain ⟨R,hF,hq⟩ := tight_restriction M F p (by omega) (by
    intro i _
    have hle := deg_mon M.Y (show F ⊆ univ \ B from (erase_subset _ _).trans (erase_subset _ _)) i
    have := deg_compl M.Y B i
    have : M.load i + deg M.Y i ≤ deg D i.val := M.load_le_deg_loss i
    unfold p
    omega) (by
    intro i _
    have := load_five M i
    have := bit_le M.Y a i
    have := bit_le M.Y c i
    unfold p
    rw [hd]
    omega) h₁ (by
      intro Z hz hlt
      have hh : Disjoint Z B := Disjoint.mono_left hz hdis
      let A := univ \ (Z ∪ B)
      have hs' : 3 ≤ A.card := by
        unfold A
        rw [card_sdiff_of_subset (subset_univ _),card_univ,size_eq,card_union_of_disjoint hh,
          show B.card = 2 by simp [B,hac]]
        omega
      exact (Nat.add_le_add_left (sum_le_sum (fun i _ => show p i ≤ M.load i + degIn M.Y B i
        from Nat.sub_le _ _)) _).trans (high_budget M A B hs' (by simp [B,hac]) Z hh sdiff_disjoint))
  have hV (i) : i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ b ∧ i ≠ a ∧ i ≠ c := hF ▸ hf i
  have hsz : 4 ≤ R.fVerts.card := by
    rw [hF]
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
    omega
  have hQ (i : R.FVert) : R.charge i = M.load i.val + bit M.Y a i.val + bit M.Y c i.val -
      if i.val = t then 1 else 0 := by
    obtain ⟨hi,hj,_⟩ := (hV _).mp i.property
    simp [hq,p,hi,hj,hd,add_assoc]
  refine ⟨R,?_,hsz,hV,hQ,?_⟩
  · have hl := residual_lower R (by omega)
    have ht : t ∈ F := (hf _).mpr ⟨htx,hbt.ne',hat.ne',hct.ne'⟩
    have hsum : (∑ i : R.FVert, (R.charge i : ℤ)) = ∑ i ∈ F, (p i : ℤ) := by
      simp_rw [hq]
      rw [← hF,sum_subtype R.fVerts (p := fun i => i ∈ R.fVerts) (fun _ => Iff.rfl)]
    have hnum : numEdges R.F = inducedEdges M.Y F := congrArg (inducedEdges M.Y) hF
    have hq' : (∑ i ∈ F, p i) + 1 = ∑ i ∈ F, (M.load i + degIn M.Y B i) := by
      rw [← sum_ite_eq' F t (fun _ => (1 : ℕ)) |>.trans (ite_eq_left ht),← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi',hj,_⟩ := (hf _).mp hi
      simp only [p,mem_insert,hi',hj,false_or,mem_singleton]
      split
      · subst i
        have := one_deg M (show a ∈ B by simp [B]) hat.symm
        omega
      · omega
    have hA : (univ \ (F ∪ B)) = ({x,b} : Finset M.Vert) := by
      ext i
      simp only [mem_sdiff,mem_univ,mem_union,hf,B,mem_insert,mem_singleton]
      grind [ha.2.ne,hc.2.ne,hab.ne',hbc.ne]
    have hlow : 10 ≤ M.potential {x,b} := by
      have := edge_le M.Y {x,b}
      rw [card_pair hb.2.ne] at this
      unfold LoadedMinFailure.potential
      rw [card_pair hb.2.ne,sum_insert (by simp [hb.2.ne]),sum_singleton,hx,hb.1]
      norm_num [Nat.choose] at this ⊢
      omega
    have h := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2 (F ∪ B)
    rw [hA,edge_add _ _ _ hdis,sum_union hdis,card_union_of_disjoint hdis,← Nat.cast_sum,
      show B.card = 2 by simp [B,hac],show ∑ i ∈ B, (M.load i : ℤ) = 0 by simp [B,hac,hla,hlc]] at h
    unfold ProperChargedRestriction.H at hl ⊢
    rw [sum_add_distrib] at hq'
    rw [hsum,hnum,hF,← Nat.cast_sum] at hl ⊢
    have := upper M
    omega
  · intro i hi
    have hdeg := deg_compl M.Y {x,b,a,c} i.val
    have h' : univ \ {x,b,a,c} = R.fVerts := by ext; simp [hV]
    rw [h',degIn_sum] at hdeg
    simp only [sum_insert (show x ∉ ({b,a,c} : Finset M.Vert) by simp [hb.2.ne,ha.2.ne,hc.2.ne]),
      sum_insert (show b ∉ ({a,c} : Finset M.Vert) by simp [hab.ne',hbc.ne]),
      sum_insert (show a ∉ ({c} : Finset M.Vert) by simp [hac]), sum_singleton] at hdeg
    have he : deg R.F i = degIn M.Y R.fVerts i.val := deg_ind _ _ _
    simp only [ProperChargedRestriction.cDemand,LoadedMinFailure.demand,hQ,he,hi,↓reduceIte,
      bit_swap M.Y x, bit_swap M.Y b,bit_swap M.Y a, bit_swap M.Y c]
    unfold bit
    omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma clique8 (S : Finset M.Vert) (hc : M.Y.IsClique (S : Set M.Vert)) :
    S.card ≤ 8 := not_isBiplanar_completeGraph_nine.2.2 M.Y (bipY M) S hc

-- Find a nonedge j,k among eight of the nine common neighbors using the clique
-- bound with b. If both have load four, omit j to keep the second merger viable.
set_option maxHeartbeats 800000 in
private lemma no_common {x a b c d e : M.Vert} (hx : M.IsUnitVert x)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d) (he : DX M x e)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d) (hde : M.Y.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hae : a ≠ e) (hbe : b ≠ e) (hce : c ≠ e)
    (hn : ¬ M.Y.Adj a c) (hbd' : ¬ M.Y.Adj b d) (hbe' : ¬ M.Y.Adj b e)
    (hla : M.load a = 0) (hlc : M.load c = 0)
    (S : Finset M.Vert) (hs : S.card = 9)
    (hall : ∀ i ∈ S, i ≠ x ∧ M.Y.Adj a i ∧ M.Y.Adj b i ∧ M.Y.Adj c i ∧ M.Y.Adj d i) :
    False := by
  classical
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < S.card)
  have core (i) (hi : i ∈ S) := omitted_core M hx ha hb hc hab hbc hac hn hla hlc
    (hall _ hi).1 (hall _ hi).2.1 (hall _ hi).2.2.1 (hall _ hi).2.2.2.1
  have hpair : ∃ j ∈ S.erase t, ∃ k ∈ S.erase t, j ≠ k ∧ ¬ M.Y.Adj j k := by
    by_contra! h
    have hb' : b ∉ S.erase t := fun h' => (hall b (mem_erase.mp h').2).2.2.1.ne rfl
    have hh := clique8 M (insert b (S.erase t)) (by
      rw [coe_insert,isClique_insert]
      exact ⟨fun i hi j hj hne => h i hi j hj hne,
        fun i hi _ => (hall i (mem_erase.mp hi).2).2.2.1⟩)
    rw [card_insert_of_notMem hb',card_erase_of_mem ht,hs] at hh
    omega
  obtain ⟨j,hj,k,hk,hjk,hnot⟩ := hpair
  obtain ⟨hjt,hjs⟩ := mem_erase.mp hj
  obtain ⟨hkt,hks⟩ := mem_erase.mp hk
  have hlow (i) (hi : i ∈ S) (hit : i ≠ t) : M.load i ≤ 4 := by
    obtain ⟨R,hh,hsz,hv,hq,_⟩ := core t ht
    obtain ⟨hix,hai,hbi,hci,_⟩ := hall i hi
    let I : R.FVert := ⟨i,(hv i).mpr ⟨hix,hbi.ne',hai.ne',hci.ne'⟩⟩
    have h' := charge_six R hsz hh I
    rw [hq] at h'
    simp only [I,bit,hai,hci,hit,↓reduceIte] at h'
    omega
  have hjl := hlow j hjs hjt
  have hkl := hlow k hks hkt
  let u := if M.load j + M.load k = 8 then j else t
  have hu : u ∈ S := by unfold u; split <;> assumption
  obtain ⟨R,hh,hsz,hv,hq,hc'⟩ := core u hu
  obtain ⟨_,_,hbu,_,_⟩ := hall u hu
  obtain ⟨hjx,haj,hbj,hcj,hdj⟩ := hall j hjs
  obtain ⟨hkx,hak,hbk,hck,hdk⟩ := hall k hks
  let D' : R.FVert := ⟨d,(hv _).mpr ⟨hd.2.ne',hbd.symm,had.symm,hcd.ne'⟩⟩
  let E : R.FVert := ⟨e,(hv _).mpr ⟨he.2.ne',hbe.symm,hae.symm,hce.symm⟩⟩
  let J : R.FVert := ⟨j,(hv _).mpr ⟨hjx,hbj.ne',haj.ne',hcj.ne'⟩⟩
  let K : R.FVert := ⟨k,(hv _).mpr ⟨hkx,hbk.ne',hak.ne',hck.ne'⟩⟩
  have hdu : d ≠ u := fun h => hbd' (h ▸ hbu)
  have heu : e ≠ u := fun h => hbe' (h ▸ hbu)
  have hD : R.IsCUnit D' := by
    rw [ProperChargedRestriction.IsCUnit,hc' _ hdu]
    simp [D',bit,hd.2,hbd',show M.demand d = 2 from hd.1]
  have hE : R.IsCUnit E := by
    rw [ProperChargedRestriction.IsCUnit,hc' _ heu]
    simp [E,bit,he.2,hbe',show M.demand e = 2 from he.1]
  have hdk' : 1 ≤ R.charge D' := by
    rw [hq]
    simp only [D',bit,hcd,hdu,↓reduceIte]
    omega
  have hbnd : 4 ≤ R.charge J + R.charge K ∧ R.charge J + R.charge K ≤ 11 := by
    rw [hq,hq]
    simp only [J,K,bit,haj,hak,hcj,hck,↓reduceIte]
    unfold u
    by_cases h : M.load j + M.load k = 8
    · simp only [h,↓reduceIte,hjk.symm]; omega
    · simp only [h,↓reduceIte,hjt,hkt]; omega
  exact pair_impossible R hh hsz D' E J K hD hE hde hdj hdk
    (fun h => hbe' ((show e = j from congrArg Subtype.val h) ▸ hbj))
    (fun h => hbe' ((show e = k from congrArg Subtype.val h) ▸ hbk))
    (fun h => hjk (congrArg Subtype.val h)) hnot hbnd.1 (by omega)
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma deg_neigh (i : M.Vert) : (NFinset M.Y i).card = deg M.Y i := by
  simp only [NFinset,deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    card_neighborFinset_eq_degree]

private lemma mem_neigh {i j : M.Vert} : j ∈ NFinset M.Y i ↔ M.Y.Adj i j :=
  mem_neighborFinset _ _ _

private lemma outside_five {x a b c d e : M.Vert} (hx : M.IsUnitVert x)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d) (he : DX M x e)
    (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d) (hbd : b ≠ d)
    (h0 : M.load x = 0) :
    ∃ r, M.Y.Adj x r ∧ r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ d ∧ r ≠ e ∧ ¬ M.Y.Adj c r := by
  classical
  by_contra! h
  let P : Finset M.Vert := {a,b,c,d,e}
  let T := NFinset M.Y x \ P
  have ht (i) (hi : i ∈ T) : M.Y.Adj x i ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ M.Y.Adj c i := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have hi' := (mem_neigh M).mp h₁
    simp only [P,mem_insert,mem_singleton,not_or] at h₂
    obtain ⟨hia,hib,hic,hid,hie⟩ := h₂
    exact ⟨hi',hib,hic,hid,h i hi' hia hib hic hid hie⟩
  have hcl : M.Y.IsClique (T : Set M.Vert) := by
    intro i hi j hj hij
    obtain ⟨hxi,hib,_,_,hci⟩ := ht i hi
    obtain ⟨hxj,hjb,_,_,hcj⟩ := ht j hj
    by_contra hn
    exact (no_extra M hx hc hxi hxj hci.symm hcj hij hn).2.2 b hb hib.symm hjb.symm hbc.symm
  have hcl' : M.Y.IsClique (↑(insert x (insert b (insert c T))) : Set M.Vert) := by
    simp only [coe_insert,isClique_insert,Set.mem_insert_iff]
    have hbi (i) (hi : i ∈ T) := (fans M hx hc hb hd hbc hcd hbd i (ht i hi).1
      (ht i hi).2.1 (ht i hi).2.2.2.1 (ht i hi).2.2.2.2).1
    refine ⟨⟨⟨hcl,fun i hi _ => (ht i hi).2.2.2.2⟩,?_⟩,?_⟩
    · rintro i (rfl|hi) _
      · exact hbc
      · exact hbi i hi
    · rintro i (rfl|rfl|hi) _
      · exact hb.2
      · exact hc.2
      · exact (ht i hi).1
  have hl := clique8 M _ hcl'
  have hxt : x ∉ T := fun hi => (ht x hi).1.ne rfl
  have hbt : b ∉ T := fun hi => (ht b hi).2.1 rfl
  have hct : c ∉ T := fun hi => (ht c hi).2.2.1 rfl
  simp only [card_insert_of_notMem (show x ∉ insert b (insert c T) by simp [hxt,hb.2.ne,hc.2.ne]),
    card_insert_of_notMem (show b ∉ insert c T by simp [hbt,hbc.ne]),
    card_insert_of_notMem hct] at hl
  have hsize : P.card ≤ 5 := by
    unfold P
    have := card_insert_le a ({b,c,d,e} : Finset M.Vert)
    have := card_insert_le b ({c,d,e} : Finset M.Vert)
    have := card_insert_le c ({d,e} : Finset M.Vert)
    have := card_insert_le d ({e} : Finset M.Vert)
    rw [card_singleton] at this
    omega
  have hsub : P ⊆ NFinset M.Y x := by
    simp only [P,insert_subset_iff,singleton_subset_iff,mem_neigh,ha.2,hb.2,hc.2,hd.2,he.2,and_self]
  unfold T at hl
  rw [card_sdiff_of_subset hsub,deg_neigh] at hl
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
  omega

private lemma center_load {x b c d e : M.Vert} (hu : M.IsIsolatedUnit x)
    (hb : DX M x b) (hc : DX M x c) (hd : DX M x d) (he : DX M x e)
    (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d) (hde : M.Y.Adj d e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) (hn : ¬ M.Y.Adj c e)
    (hl : M.load b = 0) : M.load x = 0 := by
  classical
  by_contra! h
  obtain ⟨_,_,_,R,hh,hf,hq⟩ := (master_short_token_and_clique_release M).2.1 x b hu hb.2 (by omega)
  have unit (i : R.FVert) (hi : DX M x i.val) : R.IsCUnit i := by
    have hdeg := deg_compl M.Y {x,b} i.val
    rw [show univ \ {x,b} = R.fVerts by ext; simp [hf],degIn_sum,sum_insert (by simp [hb.2.ne]),
      sum_singleton,ite_eq_left hi.2.symm] at hdeg
    have hd' : deg R.F i = degIn M.Y R.fVerts i.val := deg_ind _ _ _
    unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand
    rw [hd',hq,adj_comm M.Y b i.val] -- the two indicators cancel
    have h' := hi.1
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at h'
    split_ifs at * <;> omega
  let C : R.FVert := ⟨c,(hf c).mpr ⟨hc.2.ne',hbc.ne'⟩⟩
  let D' : R.FVert := ⟨d,(hf d).mpr ⟨hd.2.ne',hbd.symm⟩⟩
  let E : R.FVert := ⟨e,(hf e).mpr ⟨he.2.ne',hbe.symm⟩⟩
  exact hn ((excess_twelve_unit_cliques_and_double_indep M R hh).1 C D' E
    (unit _ hc) (unit _ hd) (unit _ he) (fun h => hce (congrArg Subtype.val h)) hcd hde)
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- Orient the path so b has load zero. A neighbor of x missing c also misses
-- both internal flanks, and supplies the outside mark for the squeeze.
set_option maxHeartbeats 1200000 in
private lemma five_dir {x a b c d e : M.Vert} (hx : M.IsUnitVert x)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d) (he : DX M x e)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d) (hde : M.Y.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hae : a ≠ e) (hbe : b ≠ e) (hce : c ≠ e)
    (hlb : M.load b = 0) : False := by
  classical
  have hn := max_two M hx hc hb hd hbc hcd hbd a ha hab.ne had
  have hac' := nonadj_symm M hn
  have hbd' := max_two M hx hb ha hc hab hbc hac d hd had.symm hcd.ne'
  have hbe' := max_two M hx hb ha hc hab hbc hac e he hae.symm hce.symm
  have hce' := max_two M hx hc hb hd hbc hcd hbd e he hbe.symm hde.ne'
  have hu := (no_extra M hx hb ha.2 hc.2 hab hbc hac hac').1
  have h0 := center_load M hu hb hc hd he hbc hcd hde hbd hbe hce hce' hlb
  obtain ⟨r,hr,hra,hrb,hrc,hrd,hre,hcr⟩ :=
    outside_five M hx ha hb hc hd he hbc hcd hbd h0
  have hbr : ¬ M.Y.Adj b r := fun h => hcr (fans M hx hb ha hc hab hbc hac r hr hra hrc h).2
  have hdr : ¬ M.Y.Adj d r := fun h => hcr (fans M hx hd hc he hcd hde hce r hr hrc hre h).1
  have hlc := propagate_zero M x c r b d hx hc.1 hd.1 hc.2 hd.2 hcd hr hb.2 hbc.symm
    hrb hrc.symm hrd.symm hbd.symm (nonadj_symm M hbr) hlb
  have hld := propagate_zero M x d r c e hx hd.1 he.1 hd.2 he.2 hde hr hc.2 hcd.symm
    hrc hrd.symm hre.symm hce.symm (nonadj_symm M hcr) hlc
  have hla := zero_tip M hx ha hb hc hd hab hbc hcd hac had hbd hbd' hlb hld
  let S := ((NFinset M.Y c).erase x).erase b |>.erase d
  have hs : S.card = 9 := by
    have hdeg : deg M.Y c = 12 := by
      have := hc.1
      unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at this
      omega
    unfold S
    rw [card_erase_of_mem (by simp only [mem_erase,mem_neigh]; exact ⟨hbd.symm,hd.2.ne',hcd⟩),
      card_erase_of_mem (by rw [mem_erase,mem_neigh]; exact ⟨hb.2.ne',hbc.symm⟩),
      card_erase_of_mem ((mem_neigh M).mpr hc.2.symm),deg_neigh,hdeg]
  refine no_common M hx ha hb hc hd he hab hbc hcd hde hac had hbd hae hbe hce
    hac' hbd' hbe' hla hlc S hs ?_
  intro t ht
  simp only [S,mem_erase,mem_neigh] at ht
  obtain ⟨htd,htb,htx,hct⟩ := ht
  have hta : t ≠ a := fun h => hn (h ▸ hct)
  have hte : t ≠ e := fun h => hce' (h ▸ hct)
  have htr : t ≠ r := fun h => hcr (h ▸ hct)
  have hbt := contact M x c d e r b t hu hc.1 hd.1 he.1 hc.2 hd.2 hcd hde hce
    (.inl ⟨he.2,hce'⟩) hr hb.2 hbc.symm hrb (nonadj_symm M hbr) hlb hrc.symm hrd.symm
    hre.symm hbd.symm hbe.symm hct htx htd hte htb htr
  have hdt := contact M x c b a r d t hu hc.1 hb.1 ha.1 hc.2 hb.2 hbc.symm hab.symm hac.symm
    (.inl ⟨ha.2,hn⟩) hr hd.2 hcd hrd (nonadj_symm M hdr) hld hrc.symm hrb.symm
    hra.symm hbd had hct htx htb hta htd htr
  refine ⟨htx,?_,hbt,hct,hdt⟩
  by_cases h : M.Y.Adj a e
  · have har : ¬ M.Y.Adj a r := fun h' =>
      hbr (fans M hx ha hb he hab.symm h hbe r hr hrb hre h').1
    exact contact M x b c d r a t hu hb.1 hc.1 hd.1 hb.2 hc.2 hbc hcd hbd
      (.inl ⟨hd.2,hbd'⟩) hr ha.2 hab.symm hra (nonadj_symm M har) hla hrb.symm hrc.symm
      hrd.symm hac.symm had.symm hbt htx hct.ne' htd hta htr
  · exact contact M x b c d e a t hu hb.1 hc.1 hd.1 hb.2 hc.2 hbc hcd hbd
      (.inl ⟨hd.2,hbd'⟩) he.2 ha.2 hab.symm hae.symm (nonadj_symm M h) hla hbe hce
      hde.ne hac.symm had.symm hbt htx hct.ne' htd hta hte

private lemma no_five {x a b c d e : M.Vert} (hx : M.IsUnitVert x)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d) (he : DX M x e)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d) (hde : M.Y.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hae : a ≠ e) (hbe : b ≠ e) (hce : c ≠ e) :
    False := by
  have hbd' := max_two M hx hb ha hc hab hbc hac d hd had.symm hcd.ne'
  have hload := (no_extra M hx hc hb.2 hd.2 hbc hcd hbd hbd').2.1
  by_cases hz : M.load b = 0
  · exact five_dir M hx ha hb hc hd he hab hbc hcd hde hac had hbd hae hbe hce hz
  exact five_dir M hx he hd hc hb ha hde.symm hcd.symm hbc.symm hab.symm hce.symm
    hbe.symm hbd.symm hae.symm had.symm hac.symm (by omega)
end

/-- **Lemma: Five-Double Path Fan Propagation to Active Centers.** -/
theorem five_double_fan_propagation {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (u z v₁ v₂ v₃ v₄ v₅ : M.Vert)
    (hu : M.IsUnitVert u) (hz : M.IsCenterVert z) (huz : M.Y.Adj u z)
    (hNodup : ([v₁, v₂, v₃, v₄, v₅] : List M.Vert).Nodup)
    (hDoubles : ∀ w ∈ ([v₁, v₂, v₃, v₄, v₅] : List M.Vert), M.IsDoubleVert w ∧ M.Y.Adj u w)
    (hWalk : M.Y.Adj v₁ v₂ ∧ M.Y.Adj v₂ v₃ ∧ M.Y.Adj v₃ v₄ ∧ M.Y.Adj v₄ v₅)
    (hTouch : ∃ w ∈ ([v₁, v₂, v₃, v₄, v₅] : List M.Vert), M.Y.Adj z w) :
    ∀ w ∈ ([v₁, v₂, v₃, v₄, v₅] : List M.Vert), M.Y.Adj z w := by
  -- The path exclusion is independent of the choice of center.
  exfalso
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hWalk
  simp at hNodup
  exact no_five M hu (hDoubles v₁ (by simp)) (hDoubles v₂ (by simp))
    (hDoubles v₃ (by simp)) (hDoubles v₄ (by simp)) (hDoubles v₅ (by simp))
    h₁ h₂ h₃ h₄ (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)

/-- **Lemma: Three-Deletion Triangle Squeeze and Four-Path Load
    Profile $(1, 0, 0, 1)$.** -/
theorem three_deletion_triangle_squeeze {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (u : M.Vert) (hu : M.IsIsolatedUnit u) :
    M.load u = 0 →
    10 ≤ Nat.card { w : M.Vert // M.IsDoubleVert w ∧ M.Y.Adj u w } →
    (∀ w : M.Vert, M.IsDoubleVert w → Nat.card { z : M.Vert // M.IsCenterVert z ∧ M.Y.Adj w z } ≤ 1) →
    ∀ w₁ w₂ w₃ w₄ : M.Vert,
      (∀ w ∈ ([w₁, w₂, w₃, w₄] : List M.Vert), M.IsDoubleVert w ∧ M.Y.Adj u w) →
      IsInducedPath M.Y [w₁, w₂, w₃, w₄] →
      M.load w₁ = 1 ∧ M.load w₂ = 0 ∧ M.load w₃ = 0 ∧ M.load w₄ = 1 := by
  intro _ hX hT a b c d hx hpath
  have ha := hx a (by simp)
  have hb := hx b (by simp)
  have hc := hx c (by simp)
  have hd := hx d (by simp)
  have hab : M.Y.Adj a b := (hpath.2 ⟨0,by simp⟩ ⟨1,by simp⟩).mpr (by simp)
  have hbc : M.Y.Adj b c := (hpath.2 ⟨1,by simp⟩ ⟨2,by simp⟩).mpr (by simp)
  have hcd : M.Y.Adj c d := (hpath.2 ⟨2,by simp⟩ ⟨3,by simp⟩).mpr (by simp)
  have hn : ¬ M.Y.Adj a c := fun h =>
    (by decide : ¬ (0 + 1 = 2 ∨ 2 + 1 = 0)) ((hpath.2 ⟨0,by simp⟩ ⟨2,by simp⟩).mp h)
  have hn' : ¬ M.Y.Adj b d := fun h =>
    (by decide : ¬ (1 + 1 = 3 ∨ 3 + 1 = 1)) ((hpath.2 ⟨1,by simp⟩ ⟨3,by simp⟩).mp h)
  have nd := hpath.1
  simp at nd
  have hac : a ≠ c := by tauto
  have had : a ≠ d := by tauto
  have hbd : b ≠ d := by tauto
  have := four_end M hu hX hT ha hb hc hd hab hbc hcd hac hbd had hn hn'
  have := four_end M hu hX hT hd hc hb ha hcd.symm hbc.symm hab.symm hbd.symm hac.symm
    had.symm (nonadj_symm M hn') (nonadj_symm M hn)
  have := (no_extra M hu.1 hb ha.2 hc.2 hab hbc hac hn).2.1
  have := (no_extra M hu.1 hc hb.2 hd.2 hbc hcd hbd hn').2.1
  omega

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- On a chordless four-cycle, the opposite mark pair has positive total load.
-- A common exterior neighbor would allow one more spoke to be suppressed.
private lemma opposite {x a b c d : M.Vert} (hu : M.IsUnitVert x)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d) (hda : M.Y.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) (hn : ¬ M.Y.Adj a c) (hn' : ¬ M.Y.Adj b d) :
    M.load a + M.load c = 1 ∧
    ∀ r, M.Y.Adj x r → r ≠ a → r ≠ b → r ≠ c → r ≠ d → ¬ M.Y.Adj a r := by
  have hpos : M.load a + M.load c = 1 := by
    have hle := (no_extra M hu hb ha.2 hc.2 hab hbc hac hn).2.1
    by_contra! h
    obtain ⟨_,_,_,R,_,_,_,hf,hq,hz⟩ := master_nonedge_merger_suppression M x b a c ∅ hu
      hb.1 hb.2 hac hn ha.2 hc.2 hab.symm hbc (by simp) (by simp)
    let i : R.FVert := ⟨d,(hf d).mpr ⟨hd.2.ne',hbd.symm,hda.ne,hcd.ne'⟩⟩
    have hq' (j : R.FVert) :
        R.charge j = M.load j.val + (bit M.Y a j.val + bit M.Y c j.val) := by
      simpa [bit,add_assoc] using hq j
    refine hz (by omega) (by omega) rfl i ?_ ⟨hda.symm,hcd⟩
    rw [ProperChargedRestriction.IsCUnit,deg_pair R hb.2 hac ha.2 hc.2 hab.symm hbc hf hq']
    simp [i,bit,hd.2,hn',show M.demand d = 2 from hd.1]
  refine ⟨hpos,?_⟩
  intro r hr hra hrb hrc hrd har
  have hbr := (fans M hu ha hd hb hda hab hbd.symm r hr hrd hrb har).2
  have hcr := (fans M hu hb ha hc hab hbc hac r hr hra hrc hbr).2
  have h := (master_nonedge_merger_suppression M x b a c {r} hu hb.1 hb.2 hac hn
    ha.2 hc.2 hab.symm hbc (by simp) (by simp [hr.ne',hrb,har,hcr,hr,hbr])).2.1
  simp only [card_singleton] at h
  have := upper M
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma no_square {x a b c d : M.Vert} (hu : M.IsUnitVert x)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d) (hn : ¬ M.Y.Adj a c) : ¬ M.Y.Adj a d := by
  classical
  intro had
  have hn' := max_two M hu hb ha hc hab hbc hac d hd had.ne' hcd.ne'
  have h₁ := opposite M hu ha hb hc hd hab hbc hcd had.symm hac hbd hn hn'
  have h₂ := opposite M hu hb hc hd ha hbc hcd had.symm hab hbd hac.symm hn' (nonadj_symm M hn)
  have h₃ := opposite M hu hc hd ha hb hcd had.symm hab hbc hac.symm hbd.symm
    (nonadj_symm M hn) (nonadj_symm M hn')
  obtain ⟨r,hr,hr'⟩ := find_outside M (M.Y.Adj x) {a,b,c,d} (by
    change _ < deg M.Y x
    simp [hab.ne,hac,had.ne,hbc.ne,hbd,hcd.ne]
    have := load_five M x
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hu
    omega)
  simp only [mem_insert,mem_singleton,not_or] at hr'
  obtain ⟨hra,hrb,hrc,hrd⟩ := hr'
  have hna := nonadj_symm M (h₁.2 r hr hra hrb hrc hrd)
  have hnc := nonadj_symm M (h₃.2 r hr hrc hrd hra hrb)
  have hl := h₂.1
  by_cases h : M.load a = 0
  · have := propagate_zero M x b r a c hu hb.1 hc.1 hb.2 hc.2 hbc hr ha.2 hab.symm hra
      (Ne.symm hrb) (Ne.symm hrc) hac.symm hna h
    have := propagate_zero M x d r a c hu hd.1 hc.1 hd.2 hc.2 hcd.symm hr ha.2 had.symm hra
      (Ne.symm hrd) (Ne.symm hrc) hac.symm hna h
    omega
  have hc0 : M.load c = 0 := by have := h₁.1; omega
  have := propagate_zero M x b r c a hu hb.1 ha.1 hb.2 ha.2 hab.symm hr hc.2 hbc hrc
    (Ne.symm hrb) (Ne.symm hra) hac hnc hc0
  have := propagate_zero M x d r c a hu hd.1 ha.1 hd.2 ha.2 had.symm hr hc.2 hcd.symm hrc
    (Ne.symm hrd) (Ne.symm hra) hac hnc hc0
  omega

private lemma path3 {a b c : M.Vert} (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c)
    (hac : a ≠ c) (hn : ¬ M.Y.Adj a c) : IsInducedPath M.Y [a,b,c] := by
  refine ⟨by simp [hab.ne,hac,hbc.ne],?_⟩
  change ∀ i j : Fin 3, _
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hab,hbc,hab.symm,hbc.symm,hn,nonadj_symm M hn]

private lemma path4 {x a b c d : M.Vert} (hu : M.IsUnitVert x)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : IsInducedPath M.Y [a,b,c,d] := by
  have hn := nonadj_symm M (max_two M hu hc hb hd hbc hcd hbd a ha hab.ne had)
  have hn' := max_two M hu hb ha hc hab hbc hac d hd had.symm hcd.ne'
  have hn'' := no_square M hu ha hb hc hd hab hbc hcd hac hbd hn
  refine ⟨by simp [hab.ne,hac,had,hbc.ne,hbd,hcd.ne],?_⟩
  change ∀ i j : Fin 4, _
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hab,hbc,hcd,hab.symm,hbc.symm,hcd.symm,hn,hn',hn'',
    nonadj_symm M hn,nonadj_symm M hn',nonadj_symm M hn'']

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- A proper nonempty part of a connected component has an outgoing edge.
private def ExtendsInside (S : Finset M.Vert) : Prop :=
  ∀ T : Finset M.Vert, T ⊆ S → T.Nonempty → T ≠ S →
    ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ M.Y.Adj i j

private lemma component_edges (X : Set M.Vert) (C : (M.Y.induce X).ConnectedComponent)
    (S : Finset M.Vert) (hs : ∀ i, i ∈ S ↔
      ∃ hi : i ∈ X, (M.Y.induce X).connectedComponentMk ⟨i,hi⟩ = C) :
    ExtendsInside M S := by
  intro T hT ht hn
  by_contra! h
  obtain ⟨i,hi⟩ := ht
  obtain ⟨hi',he⟩ := (hs i).mp (hT hi)
  have follow {a b : X} (p : (M.Y.induce X).Walk a b) :
      (M.Y.induce X).connectedComponentMk a = C → a.val ∈ T → b.val ∈ T := by
    induction p with
    | nil => exact fun _ ha => ha
    | @cons a b c hab _ ih =>
      intro ha ha'
      have hb := (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm.trans ha
      exact ih hb (by
        by_contra hbt
        exact h a.val ha' b.val ((hs _).mpr ⟨b.property,hb⟩) hbt hab)
  apply hn
  refine Subset.antisymm hT ?_
  intro j hj
  obtain ⟨hj',he'⟩ := (hs j).mp hj
  obtain ⟨p⟩ := ConnectedComponent.exact (he.trans he'.symm)
  exact follow p he hi

private lemma whole_four {x a b c d : M.Vert} (hu : M.IsUnitVert x)
    (S : Finset M.Vert) (hs : ∀ i ∈ S, DX M x i) (he : ExtendsInside M S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ i j k l, S = {i,j,k,l} ∧ IsInducedPath M.Y [i,j,k,l] := by
  classical
  have ha' := hs a ha
  have hb' := hs b hb
  have hc' := hs c hc
  have hd' := hs d hd
  refine ⟨a,b,c,d,?_,path4 M hu ha' hb' hc' hd' hab hbc hcd hac had hbd⟩
  by_contra hn
  obtain ⟨i,hi,j,hj,hj',hij⟩ := he {a,b,c,d}
    (by simp only [insert_subset_iff,singleton_subset_iff,ha,hb,hc,hd,and_self])
    (insert_nonempty _ _) (Ne.symm hn)
  simp only [mem_insert,mem_singleton,not_or] at hi hj'
  obtain ⟨hja,hjb,hjc,hjd⟩ := hj'
  rcases hi with rfl | rfl | rfl | rfl
  · exact no_five M hu (hs j hj) ha' hb' hc' hd' hij.symm hab hbc hcd hjb hjc hac hjd had hbd
  · exact max_two M hu hb' ha' hc' hab hbc hac j (hs j hj) hja hjc hij
  · exact max_two M hu hc' hb' hd' hbc hcd hbd j (hs j hj) hjb hjd hij
  · exact no_five M hu ha' hb' hc' hd' (hs j hj) hab hbc hcd hij hac had hbd
      (Ne.symm hja) (Ne.symm hjb) (Ne.symm hjc)

private lemma classify {x : M.Vert} (hu : M.IsUnitVert x)
    (S : Finset M.Vert) (hs : ∀ i ∈ S, DX M x i) (he : ExtendsInside M S) :
    (S.card ≤ 3 ∧ M.Y.IsClique (S : Set M.Vert)) ∨
    (∃ a b c : M.Vert, S = {a, b, c} ∧ IsInducedPath M.Y [a, b, c]) ∨
    (∃ a b c d : M.Vert, S = {a, b, c, d} ∧ IsInducedPath M.Y [a, b, c, d]) := by
  classical
  by_cases hcl : M.Y.IsClique (S : Set M.Vert)
  · exact Or.inl ⟨unit_double_neighbors_clique_le_three M x hu S hs hcl,hcl⟩
  have hpair : ∃ a ∈ S, ∃ z ∈ S, a ≠ z ∧ ¬ M.Y.Adj a z := by
    by_contra! h
    exact hcl fun i hi j hj => h i hi j hj
  obtain ⟨a,ha,z,hz,haz,hn⟩ := hpair
  let T := S.filter fun i => a = i ∨ M.Y.Adj a i
  have hta : a ∈ T := mem_filter.mpr ⟨ha,.inl rfl⟩
  have hts : T ≠ S := by
    intro h
    have : z ∈ T := h.symm ▸ hz
    exact hn ((mem_filter.mp this).2.resolve_left haz)
  obtain ⟨b,hbt,c,hc,hct,hbc⟩ := he T (filter_subset _ _) ⟨_,hta⟩ hts
  obtain ⟨hb,hb'⟩ := mem_filter.mp hbt
  have hnc : ¬ M.Y.Adj a c := fun h => hct (mem_filter.mpr ⟨hc,.inr h⟩)
  have hac : a ≠ c := fun h => hct (h ▸ hta)
  have hab := hb'.resolve_left (fun h => hnc (h ▸ hbc))
  right
  by_cases h3 : S = {a,b,c}
  · exact Or.inl ⟨a,b,c,h3,path3 M hab hbc hac hnc⟩
  right
  obtain ⟨i,hi,d,hd,hd',hid⟩ := he {a,b,c}
    (by simp only [insert_subset_iff,singleton_subset_iff,ha,hb,hc,and_self])
    (insert_nonempty _ _) (Ne.symm h3)
  simp only [mem_insert,mem_singleton,not_or] at hi hd'
  obtain ⟨hda,hdb,hdc⟩ := hd'
  rcases hi with rfl|rfl|rfl
  · exact whole_four M hu S hs he hd ha hb hc hid.symm hab hbc hdb hdc hac
  · exact (max_two M hu (hs _ hb) (hs _ ha) (hs _ hc) hab hbc hac d (hs d hd) hda hdc hid).elim
  · exact whole_four M hu S hs he ha hb hc hd hab hbc hid hac (Ne.symm hda) (Ne.symm hdb)
end

/-- **Lemma: Every Component of `Y[N_Y(u) ∩ W]`
    Is a Clique of Size $\le 3$ or an Induced Path on $3$ or $4$ Vertices.** -/
theorem unit_double_neighbors_small_components {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    -- (1) No six-cycle (z, v₁, v₂, v₃, v₄, v₅) with z ∈ T and v₁..v₅ ∈ W in N_Y(u):
    (∀ (u z v₁ v₂ v₃ v₄ v₅ : M.Vert),
      M.IsUnitVert u → M.IsCenterVert z → M.Y.Adj u z →
      ([v₁, v₂, v₃, v₄, v₅] : List M.Vert).Nodup →
      (∀ w ∈ ([v₁, v₂, v₃, v₄, v₅] : List M.Vert), M.IsDoubleVert w ∧ M.Y.Adj u w) →
      ¬ (M.Y.Adj z v₁ ∧ M.Y.Adj v₁ v₂ ∧ M.Y.Adj v₂ v₃ ∧
         M.Y.Adj v₃ v₄ ∧ M.Y.Adj v₄ v₅ ∧ M.Y.Adj v₅ z)) ∧
    -- (2) Every connected component of Y[N_Y(u) ∩ W] is K₁, K₂, K₃, induced P₃, or induced P₄:
    (∀ (u : M.Vert), M.IsUnitVert u →
      let X : Set M.Vert := { w | M.IsDoubleVert w ∧ M.Y.Adj u w }
      ∀ C : (M.Y.induce X).ConnectedComponent,
        let S : Finset M.Vert := by
          classical exact Finset.univ.filter fun w =>
            ∃ hw : w ∈ X, (M.Y.induce X).connectedComponentMk ⟨w, hw⟩ = C
        (S.card ≤ 3 ∧ M.Y.IsClique (S : Set M.Vert)) ∨
        (∃ a b c : M.Vert, S = {a, b, c} ∧ IsInducedPath M.Y [a, b, c]) ∨
        (∃ a b c d : M.Vert, S = {a, b, c, d} ∧ IsInducedPath M.Y [a, b, c, d])) := by
  classical
  constructor
  · rintro u z a b c d e hu _ _ hn hd ⟨_,hab,hbc,hcd,hde,_⟩
    simp at hn
    exact no_five M hu (hd a (by simp)) (hd b (by simp)) (hd c (by simp))
      (hd d (by simp)) (hd e (by simp)) hab hbc hcd hde
      (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
  · intro u hu X C S
    have hs (i) : i ∈ S ↔ ∃ hi : i ∈ X, (M.Y.induce X).connectedComponentMk ⟨i,hi⟩ = C :=
      mem_filter.trans (and_iff_right (mem_univ _))
    exact classify M hu S (fun i hi => ((hs i).mp hi).choose) (component_edges M X C S hs)

end EarthMoon
