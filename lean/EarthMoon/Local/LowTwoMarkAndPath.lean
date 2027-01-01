import EarthMoon.Local.DoubleComponents
import EarthMoon.Local.LeafAndPath

/-!
# Low-Center Two-Mark Suppression, Double-Unit Sharing, and Four-Double Path Privacy

The two-mark proof first bounds the charge of a nonedge and then uses a third
mark to force contact. Applying contact in both orders reduces the flank proof
to two small coefficient calculations. A third calculation deals with the
cycle in the path-privacy proof.

The residual argument in `Diamond` uses the same potential and charge conventions
as `ExcessTwelveThirteen`. It compares the two exterior products by extracting
one coefficient at each of the four marked vertices.

Main declarations:
- `EarthMoon.low_center_private_flank_matching`
- `EarthMoon.low_center_two_mark_suppression`
- `EarthMoon.no_adjacent_doubles_sharing_independent_units`
- `EarthMoon.four_double_path_private`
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
    (hdr : d ≠ r) (hds : d ≠ s) (hd : d ∈ K)
    (hdw : M.Y.Adj d w)  :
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
    simp [T,w',d',bit,hd,hdw.symm,(hk d hd).1,(hk d hd).2]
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

end
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma single_pot {x : M.Vert} (hu : M.IsUnitVert x) :
    M.potential {x} = 5 := by
  have h := edge_le M.Y {x}
  simp at h
  simp [LoadedMinFailure.potential,h,show M.demand x = 1 from hu]

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- A failed marked deletion gives an exterior potential witness. The vertices
-- released at unchanged caps all lie on the potential side of this cut.
private lemma marked_cut (B : Finset M.Vert) (k : M.Vert → ℕ)
    (hb : B.Nonempty) (hc : B.card ≤ 3)
    (hk : ∀ i, k i ≤ degIn M.Y B i)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i - k i)) :
    ∃ A : Finset M.Vert, Disjoint A B ∧ A.card < M.verts.card ∧
      M.potential A + (∑ i ∈ B, (M.load i : ℤ)) +
        (∑ i ∈ univ \ (A ∪ B), (k i : ℤ)) ≤ 6 * (B.card : ℤ) - 1 ∧
      ∃ U ⊆ A, ∀ i, i ∉ B → M.demand i ≤ (degIn M.Y U i : ℤ) + k i → i ∈ U := by
  classical
  obtain ⟨F,Z,hd,hz,hp,_,hbad⟩ :=
    violation M B _ hb hc (fun i => Nat.sub_le _ _) hf
  let A := univ \ (Z ∪ B)
  let U := univ \ (F ∪ B)
  have hdis : Disjoint A B := disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp hi).2 (mem_union_right _ hi')
  have hd' := Disjoint.mono_left hz hd
  refine ⟨A,hdis,?_,?_,U,sdiff_subset_sdiff (Subset.refl _) (union_subset_union hz (Subset.refl _)),?_⟩
  · obtain ⟨i,hi⟩ := hb
    rw [← size_eq]
    exact card_lt_univ_of_notMem (x := i) fun h => disjoint_left.mp hdis h hi
  · have ht := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2 (Z ∪ B)
    rw [edge_add _ _ _ hd',sum_union hd',card_union_of_disjoint hd',← Nat.cast_sum] at ht
    have he : univ \ (A ∪ B) = Z := by
      ext i
      have : i ∈ Z → i ∉ B := fun h => disjoint_left.mp hd' h
      simp [A]; tauto
    have he' : (∑ i ∈ Z, (M.load i + degIn M.Y B i - k i)) + ∑ i ∈ Z, k i =
        (∑ i ∈ Z, M.load i) + ∑ i ∈ Z, degIn M.Y B i := by
      rw [← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel ((hk i).trans (Nat.le_add_left _ _))
    rw [he,← Nat.cast_sum Z k]
    have := upper M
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
  have := hk i
  unfold LoadedMinFailure.demand at hl
  omega

-- A cut containing x,t and at least two more vertices has potential at least
-- 18. Keep x in the cut while carving, then release it before testing budgets.
set_option maxHeartbeats 800000 in
private lemma low_floor (x t r s : M.Vert)
    (hx : M.IsUnitVert x) (ht : M.IsLowCenter t) (htx : M.Y.Adj t x)
    (hxr : M.Y.Adj x r) (htr : M.Y.Adj t r)
    (hrs : r ≠ s)
    (hf : FailsOff M {r,s} (fun i => M.load i + degIn M.Y {r,s} i -
      if i ∈ ({x,t} : Finset M.Vert) then 1 else 0))
    (A : Finset M.Vert) (hax : x ∈ A) (hat : t ∈ A)
    (hd : Disjoint A {r,s}) (ha : 4 ≤ A.card) : 18 ≤ M.potential A := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_contra! hlt
    let B : Finset M.Vert := {r,s}
    let K : Finset M.Vert := {x,t}
    let p := fun i => M.load i + degIn M.Y (univ \ A) i
    let q := fun i => p i - if i ∈ K then 1 else 0
    have hr : r ∉ A := disjoint_right.mp hd (by simp)
    have hs : A.card < M.verts.card := by rw [← size_eq]; exact card_lt_univ_of_notMem hr
    have he (i) : p i + degIn M.Y A i = M.load i + deg M.Y i := by
      unfold p
      have := deg_compl M.Y A i
      omega
    have hk (i) (hi : i ∈ K) : 1 ≤ p i := by
      have h := deg_mon M.Y (show ({r} : Finset M.Vert) ⊆ univ \ A by simp [hr]) i
      have hir : M.Y.Adj i r := by simp [K] at hi; rcases hi with rfl|rfl <;> assumption
      rw [degIn_sum,sum_singleton,ite_eq_left hir] at h
      unfold p
      omega
    have htZ (Z) (hz : Z ⊆ A) := telescope M A Z hz p (fun i _ => he i)
    have hten (i) (hi : i ∈ A) : q i ≤ 10 := by
      have hh := htZ {i} (singleton_subset_iff.mpr hi)
      rw [sum_singleton,card_singleton,sdiff_singleton_eq_erase] at hh
      have hc := card_erase_of_mem hi
      have hl := pot_floor M (A.erase i) (by omega) (card_pos.mp (by omega))
      unfold excessCapK at hl
      unfold q
      split
      · omega
      next hn =>
        simp [K] at hn
        have hxx := mem_erase.mpr ⟨Ne.symm hn.1,hax⟩
        have htt := mem_erase.mpr ⟨Ne.symm hn.2,hat⟩
        by_cases h4 : 4 ≤ (A.erase i).card
        · have := ih _ (erase_ssubset hi) hxx htt (Disjoint.mono_left (erase_subset _ _) hd) h4
          omega
        have h3 : (A.erase i).card = 3 := by omega
        have hel := edge_le M.Y (A.erase i)
        rw [h3,show Nat.choose 3 2 = 3 by decide] at hel
        have hsum : (M.demand t + M.demand x) ≤ ∑ j ∈ A.erase i, M.demand j := by
          rw [← sum_pair htx.ne]
          exact sum_le_sum_of_subset_of_nonneg (insert_subset htt (singleton_subset_iff.mpr hxx)) (fun j _ _ =>
            le_trans (by decide : (0 : ℤ) ≤ 1)
              ((((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 j).1))
        unfold LoadedMinFailure.IsUnitVert at hx
        unfold LoadedMinFailure.IsLowCenter at ht
        unfold LoadedMinFailure.potential at hh hlt
        omega
    have hfail := carve M B A _ q (by simp [B,hrs]) (by omega) hd hf
      (by intro i hi; simp [B,show i ≠ x by grind,show i ≠ t by grind])
      (by
        intro i _
        have := deg_compl M.Y B i
        have := he i
        change q i + _ = M.load i + degIn M.Y B i - (if i ∈ K then 1 else 0) + _
        unfold q
        split
        · next h =>
          have := hk i h
          have hh := deg_mon M.Y (show ({r} : Finset M.Vert) ⊆ B by simp [B]) i
          have hir : M.Y.Adj i r := by simp [K] at h; rcases h with rfl|rfl <;> assumption
          rw [degIn_sum,sum_singleton,ite_eq_left hir] at hh
          omega
        · omega) hten
    let F := A.erase x
    have hpeel := peel M.Y A x hax q hfail (by
      have := he x
      have := hk x (by simp [K])
      unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
      simp [q,K]; omega)
    have hfc : F.card = A.card - 1 := card_erase_of_mem hax
    have hfa : F ⊆ A := erase_subset _ _
    have hb (Z : Finset M.Vert) (hz : Z ⊆ F) :
        inducedEdges M.Y Z + ∑ i ∈ Z, q i ≤ 6 * Z.card + excessCapK Z.card := by
      rcases Z.eq_empty_or_nonempty with rfl|hz'
      · simpa [excessCapK] using edge_le M.Y ∅
      by_cases h1 : Z.card = 1
      · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
        have := hten _ (hfa (singleton_subset_iff.mp hz))
        have hh := edge_le M.Y {i}
        simp at hh
        simp [excessCapK,hh,this]
      have h := htZ Z (hz.trans hfa)
      rw [← Nat.cast_sum] at h
      have hc := card_sdiff_of_subset (hz.trans hfa)
      have := card_pos.mpr hz'
      by_cases heq : Z = F
      · subst Z
        have lt : ∑ i ∈ F, q i < ∑ i ∈ F, p i :=
          sum_lt_sum (fun i _ => Nat.sub_le _ _) ⟨t,mem_erase.mpr ⟨htx.ne,hat⟩,by
            have := hk t (by simp [K])
            simp [q,K];omega⟩
        rw [show A \ F = {x} by ext i; simp [F]; grind,single_pot M hx] at h
        unfold excessCapK
        omega
      have := card_lt_card (show Z ⊂ F from ⟨hz,fun h => heq (Subset.antisymm hz h)⟩)
      have hv := pot_floor M (A \ Z) (by omega) (card_pos.mp (by omega))
      have hle : ∑ i ∈ Z, q i ≤ ∑ i ∈ Z, p i := sum_le_sum fun _ _ => Nat.sub_le _ _
      unfold excessCapK at hv ⊢
      omega
    have hr' := restriction M (H := M.Y.induce (F : Set M.Vert)) (Function.Embedding.subtype _)
      (fun _ _ => Iff.rfl) (by change Fintype.card ↥F < _; rw [Fintype.card_coe]; omega) q (by
        intro i
        rw [deg_ind]
        exact (Nat.add_le_add (Nat.sub_le _ _) (deg_mon M.Y hfa i.val)).trans
          ((he i.val).le.trans (M.load_le_deg_loss i.val)))
      (by intro Z hz; apply hb; intro i hi; obtain ⟨j,rfl⟩ := hz i hi; exact j.property)
    obtain ⟨ω⟩ := orientation_exists (M.Y.induce (F : Set M.Vert))
    obtain ⟨α,ha',hn⟩ := hr'.2.2 ω
    exact hn (hpeel ω α fun i => Int.ofNat_le.mp (ha' i))
end

set_option maxHeartbeats 800000 in
/-- **Lemma: Low-Center Two-Mark Suppression and

    Forced Contact Corollaries.** -/
theorem low_center_two_mark_suppression {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (t x r s : M.Vert)
    (ht : M.IsLowCenter t) (hx : M.IsUnitVert x) (htx : M.Y.Adj t x)
    (hrs : r ≠ s) (hNonAdj : ¬ M.Y.Adj r s)
    (hxr : M.Y.Adj x r) (hxs : M.Y.Adj x s) (htr : M.Y.Adj t r) (hts : M.Y.Adj t s) :
    M.load r + M.load s ≤ 5 ∧
    (∀ y w u : M.Vert,
      y ∉ ({r, s, x, t} : Finset M.Vert) →
      w ∉ ({r, s, x, t, y} : Finset M.Vert) →
      u ∉ ({r, s, x, t, y, w} : Finset M.Vert) →
      M.demand y ≤ (if M.Y.Adj x y then 1 else 0) + (if M.Y.Adj t y then 1 else 0) →
      M.demand w ≤ (if M.Y.Adj x w then 1 else 0) + (if M.Y.Adj t w then 1 else 0) +
        (if M.Y.Adj y w then 1 else 0) →
      M.Y.Adj t u →
      M.Y.Adj r u ∨ M.Y.Adj s u) := by
  classical
  let K : Finset M.Vert := {x,t}
  have hc : M.Y.IsClique (K : Set M.Vert) := by
    intro i hi j hj h
    simp [K] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | exact htx | exact htx.symm | contradiction
  have hk (i) (hi : i ∈ K) : M.Y.Adj r i ∧ M.Y.Adj s i := by
    simp [K] at hi
    rcases hi with rfl|rfl
    · exact ⟨hxr.symm,hxs.symm⟩
    · exact ⟨htr.symm,hts.symm⟩
  have hf := two_marks M r s K hrs hNonAdj hc hk
  have hl : M.load r + M.load s ≤ 5 := by
    obtain ⟨A,hd,ha,hle,U,hs,hU⟩ := marked_cut M {r,s}
      (fun i => if i ∈ K then 1 else 0) (by simp) (by simp [hrs]) (by
        intro i
        split
        · next h =>
          rw [degIn_sum,sum_pair hrs,ite_eq_left (hk i h).1.symm]; omega
        · omega) hf
    have hxu := hU x (by simp [hxr.ne,hxs.ne]) (by simp [K,show M.demand x = 1 from hx])
    have hxa := hs hxu
    rw [sum_pair hrs,card_pair hrs] at hle
    have hpot := pot_floor M A ha ⟨x,hxa⟩
    have hn : 0 ≤ ∑ i ∈ univ \ (A ∪ {r,s}), ((if i ∈ K then 1 else 0 : ℕ) : ℤ) :=
      sum_nonneg fun _ _ => Int.natCast_nonneg _
    unfold excessCapK at hpot
    by_cases ht' : t ∈ A
    · have hcard := card_le_card (insert_subset ht' (singleton_subset_iff.mpr hxa))
      rw [card_pair htx.ne] at hcard
      omega
    have hpos := single_le_sum (s := univ \ (A ∪ {r,s}))
      (f := fun i => ((if i ∈ K then 1 else 0 : ℕ) : ℤ))
      (fun _ _ => Int.natCast_nonneg _) (show t ∈ univ \ (A ∪ {r,s}) by simp [ht',htr.ne,hts.ne])
    rw [ite_eq_left (show t ∈ K by simp [K])] at hpos
    have := card_pos.mpr (show A.Nonempty from ⟨x,hxa⟩)
    omega
  refine ⟨hl,?_⟩
  intro y w u hy hw hu hdy hdw htu
  by_contra! hn
  simp only [mem_insert,mem_singleton,not_or] at hy hw hu
  obtain ⟨hur,hus,hux,hut,huy,huw⟩ := hu
  let B : Finset M.Vert := {r,s,u}
  let k := fun i => (if i ∈ K then 1 else 0 : ℕ) + if i = t then 1 else 0
  have he (i) : degIn M.Y B i = bit M.Y r i + bit M.Y s i + bit M.Y u i := by
    rw [bit_swap M.Y r,bit_swap M.Y s,bit_swap M.Y u]
    unfold B bit
    rw [degIn_sum,sum_insert (by simp [hrs,Ne.symm hur]),sum_pair (Ne.symm hus),add_assoc]
  have hf' := three_marks M r s u t K hrs hur hus hNonAdj hn.1 hn.2
    (by have := load_five M u; omega) hc hk htr.ne hts.ne (by simp [K]) htu
  obtain ⟨A,hd,_,hle,U,hs,hU⟩ := marked_cut M B k (by simp [B])
    (by simp [B,hrs,Ne.symm hur,Ne.symm hus]) (by
      intro i
      rw [he]
      by_cases hi : i ∈ K
      · simp [bit,(hk i hi).1,(hk i hi).2,k,hi]; split <;> omega
      · simp [k,hi]; split <;> grind) (by
        unfold k; simp only [he,← Nat.sub_sub,← add_assoc]; exact hf')
  have hxu := hU x (by simp [B,hxr.ne,hxs.ne,Ne.symm hux])
    (by simp [k,K,show M.demand x = 1 from hx,htx.ne'])
  have htu' := hU t (by simp [B,htr.ne,hts.ne,htu.ne]) (by
    have h := deg_mon M.Y (singleton_subset_iff.mpr hxu) t
    rw [degIn_sum,sum_singleton,ite_eq_left htx] at h
    simp [k,K,show M.demand t = 3 from ht]; omega)
  have hyu := hU y (by simp [B,hy,Ne.symm huy]) (by
    have h := deg_mon M.Y (insert_subset hxu (singleton_subset_iff.mpr htu')) y
    rw [degIn_sum,sum_pair htx.ne',adj_comm (u := y) (v := x),adj_comm (u := y) (v := t)] at h
    split_ifs at h hdy <;> omega)
  have hwu := hU w (by simp [B,hw,Ne.symm huw]) (by
    have h := deg_mon M.Y (insert_subset hyu (insert_subset hxu (singleton_subset_iff.mpr htu'))) w
    rw [degIn_sum,sum_insert (show y ∉ ({x,t} : Finset M.Vert) by simp [hy]),
      sum_pair htx.ne',adj_comm (u := w) (v := x),adj_comm (u := w) (v := t),
      adj_comm (u := w) (v := y)] at h
    split_ifs at h hdw <;> omega)
  have hcard := card_le_card (insert_subset (hs hwu) (insert_subset (hs hyu)
    (insert_subset (hs hxu) (singleton_subset_iff.mpr (hs htu')))))
  simp [hw,hy,htx.ne'] at hcard
  have := low_floor M x t r s hx ht htx hxr htr hrs hf A (hs hxu) (hs htu')
    (hd.mono_right (by simp [B])) hcard
  rw [show B.card = 3 by simp [B,hrs,Ne.symm hur,Ne.symm hus]] at hle
  have h1 : 0 ≤ ∑ i ∈ B, (M.load i : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have h2 : 0 ≤ ∑ i ∈ univ \ (A ∪ B), (k i : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  omega

section
variable {n : ℕ}

-- Pick either endpoint of each difference, with its sign. An exhausted
-- coordinate prunes that branch of the coefficient calculation.
private def signedCount : List (Fin n × Fin n) → (Fin n → ℕ) → ℤ
  | [], a => if ∀ i, a i = 0 then 1 else 0
  | (x,y)::es, a =>
    (if a x = 0 then 0 else signedCount es (fun i => a i - if i = x then 1 else 0)) -
    (if a y = 0 then 0 else signedCount es (fun i => a i - if i = y then 1 else 0))

private def tickets : List (Fin n × Fin n) → List (Fin n) → ℤ
  | [], a => if a = [] then 1 else 0
  | (x,y)::es, a =>
    (if x ∈ a then tickets es (a.erase x) else 0) -
    (if y ∈ a then tickets es (a.erase y) else 0)

private lemma tally (es : List (Fin n × Fin n)) (l : List (Fin n)) :
    tickets es l = signedCount es (fun i => l.count i) := by
  induction es generalizing l with
  | nil =>
    have eq : (∀ i, l.count i = 0) ↔ l = [] := by
      cases l with
      | nil => simp
      | cons x l => simp; exact ⟨x, by simp⟩
    simp [tickets,signedCount,eq]
  | cons p es ih =>
    rcases p with ⟨x,y⟩
    simp only [tickets,ih,List.count_erase,beq_iff_eq,signedCount,List.count_eq_zero,ite_not]
    simp only [eq_comm]

private lemma signed_coeff {W : Type*} (f : Fin n ≃ W)
    (es : List (Fin n × Fin n)) (m : W →₀ ℕ) :
    ((es.map fun p => (X (f p.1) - X (f p.2) : MvPolynomial W ℚ)).prod).coeff m =
      (signedCount es (fun i => m (f i)) : ℚ) := by
  classical
  induction es generalizing m with
  | nil =>
    have h : m = 0 ↔ ∀ i, m (f i) = 0 := by
      refine ⟨by rintro rfl; simp,fun h => ?_⟩
      ext w
      obtain ⟨i,rfl⟩ := f.surjective w
      exact h i
    simp [signedCount,coeff_one,h]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    simp only [List.map_cons,List.prod_cons,sub_mul,AddMonoidAlgebra.coeff_sub_apply,
      coeff_X_mul',Finsupp.mem_support_iff,ih,signedCount,Int.cast_sub,Int.cast_ite,
      Int.cast_zero,Finsupp.tsub_apply,Finsupp.single_apply,Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all only [ne_eq,not_true_eq_false,not_false_eq_true]

private lemma finite_short {W : Type*} [Fintype W] (G : SimpleGraph W)
    (c : W → ℤ) (U : Finset W) (f : Fin n ≃ ↥U)
    (es : List (Fin n × Fin n)) (a : Fin n → ℕ) (k : Fin n)
    (hn : es.Nodup) (ho : ∀ p ∈ es, p.1 < p.2)
    (he : ∀ i j, i < j → (G.Adj (f i).val (f j).val ↔ (i,j) ∈ es))
    (hrow : signedCount es a ≠ 0)
    (hk : (a k : ℤ) = c (f k).val - 1)
    (ha : ∀ i, i ≠ k → c (f i).val ≤ (a i : ℤ)) :
    HasShortRow G U (f k) 1 c := by
  classical
  let H := G.induce (U : Set W)
  let r := fun x y : ↥U => f.symm x < f.symm y
  obtain ⟨ω,hw⟩ := simple_product H r (fun x y h =>
    ⟨lt_asymm,fun h' => lt_of_le_of_ne (le_of_not_gt h') (f.symm.injective.ne h)⟩)
  let P := {p : ↥U × ↥U // p.1 ≠ p.2 ∧ r p.1 p.2}
  let T := univ.filter fun p : P => H.Adj p.val.1 p.val.2
  have eq : graphPolynomial H ω =
      (es.map fun p => (X (f p.1) - X (f p.2) : MvPolynomial ↥U ℚ)).prod := by
    rw [hw,← List.prod_toFinset _ hn]
    symm
    trans ∏ p : P, (X p.val.1 - X p.val.2 : MvPolynomial ↥U ℚ) ^ bit H p.val.1 p.val.2
    swap
    · congr 1; ext; simp
    apply Eq.trans _ (prod_subset (subset_univ T) (by
      intro p _ hp
      have hn' : ¬ H.Adj p.1.1 p.1.2 := fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [bit,hn']))
    have hlt (p) (hp : p ∈ es.toFinset) := ho p (List.mem_toFinset.mp hp)
    refine prod_bij (fun p hp => (⟨(f p.1,f p.2),f.injective.ne (hlt p hp).ne,
      by simp [r,hlt p hp]⟩ : P)) ?_ ?_ ?_ ?_
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _,(he _ _ (hlt p hp)).mpr (List.mem_toFinset.mp hp)⟩
    · intro p hp q hq h
      exact Prod.ext (f.injective (congrArg (fun v : P => v.val.1) h))
        (f.injective (congrArg (fun v : P => v.val.2) h))
    · rintro ⟨⟨x,y⟩,hxy,hlt⟩ hp
      obtain ⟨i,rfl⟩ := f.surjective x
      obtain ⟨j,rfl⟩ := f.surjective y
      simp [r] at hlt
      exact ⟨(i,j),List.mem_toFinset.mpr ((he i j hlt).mp (mem_filter.mp hp).2),rfl⟩
    · intro p hp
      have h : H.Adj (f p.1) (f p.2) := (he _ _ (hlt p hp)).mpr (List.mem_toFinset.mp hp)
      simp [bit,h]
  let m := Finsupp.equivFunOnFinite.symm (a ∘ f.symm)
  have hm (i) : m (f i) = a i := by simp [m]
  have hne : (graphPolynomial H ω).coeff m ≠ 0 := by
    rw [eq,signed_coeff,show (fun i => m (f i)) = a from funext hm]
    exact_mod_cast hrow
  intro ω'
  refine ⟨m,?_,by rw [hm,Nat.cast_one,hk],?_⟩
  · obtain ⟨ε,hε,e⟩ := capFails_iff_coeff_zero.1 H ω ω'
    change (graphPolynomial H ω').coeff m ≠ 0
    rcases hε with rfl|rfl <;> simp [e,hne]
  intro j hj
  obtain ⟨i,rfl⟩ := f.surjective j
  rw [hm]
  exact ha i (fun h => hj (congrArg f h))

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma forbid_row {n : ℕ} [NeZero n] (v : Fin n → M.Vert)
    (es : List (Fin n × Fin n)) (a : Fin n → ℕ)
    (hn : es.Nodup) (ho : ∀ p ∈ es, p.1 < p.2)
    (hrow : signedCount es a ≠ 0) (hc : 3 ≤ n)
    (hd : (univ.filter fun j => ((0 : Fin n),j) ∈ es).card ≤ 3)
    (hl : M.load (v 0) ≤ 1) (h0 : M.demand (v 0) = 2) (ha0 : a 0 = 1)
    (hinj : Function.Injective v)
    (he : ∀ i j, i < j → (M.Y.Adj (v i) (v j) ↔ (i,j) ∈ es))
    (ha : ∀ i, i ≠ 0 → M.demand (v i) ≤ (a i : ℤ)) : False := by
  classical
  let U := univ.image v
  let f : Fin n ≃ ↥U := Equiv.ofBijective
    (fun i => ⟨v i,mem_image_of_mem _ (mem_univ _)⟩) (by
      constructor
      · intro i j h; exact hinj (congrArg Subtype.val h)
      · rintro ⟨x,hx⟩
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact ⟨i,rfl⟩)
  have hr := finite_short M.Y M.demand U f es a 0 hn ho he hrow
    (by change _ = M.demand (v 0) - _; simp [h0,ha0]) ha
  have hcu : 3 ≤ U.card := by simpa [U,card_image_of_injective _ hinj]
  have hcl := (short_clique_boundary M).1 U (f 0) (by omega) hr |>.2.1 hcu
  let S := (univ \ U).filter (M.Y.Adj (v 0))
  have hs : M.Y.IsClique (↑(insert (v 0) S) : Set M.Vert) := by
    intro i hi j hj h
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · contradiction
    · exact (mem_filter.mp hj).2
    · exact (mem_filter.mp hi).2.symm
    · exact hcl ⟨(mem_sdiff.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩
        ⟨(mem_sdiff.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩ h
  have hb := not_isBiplanar_completeGraph_nine.2.2 M.Y
    (isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.1 D _ M.isBiplanar_D) _ hs
  rw [card_insert_of_notMem (by simp [S])] at hb
  have hi : degIn M.Y U (v 0) ≤ 3 := by
    rw [degIn_sum,sum_image hinj.injOn,← card_filter]
    apply le_trans (card_le_card _) hd
    intro i hi
    have h := (mem_filter.mp hi).2
    have hn : (0 : Fin n) ≠ i := fun e => h.ne (congrArg v e)
    exact mem_filter.mpr ⟨mem_univ _,(he _ _ (lt_of_le_of_ne (Fin.zero_le _) hn)).mp h⟩
  have hp := deg_compl M.Y U (v 0)
  rw [degIn_sum M.Y (univ \ U),← card_filter] at hp
  unfold LoadedMinFailure.demand at h0
  have eq : degIn M.Y U (v 0) + S.card = deg M.Y (v 0) := by convert! hp using 2
  omega

-- The common foreign flank is adjacent to both members of the first pair.
private lemma fork_calc : signedCount (n := 6)
    [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(3,5)]
    ![1,2,2,3,1,1] ≠ 0 := by
  rw [show (![1,2,2,3,1,1] : Fin 6 → ℕ) = fun i => ([0,1,1,2,2,3,3,3,4,5] : List (Fin 6)).count i by
    funext i; fin_cases i <;> decide, ← tally]
  decide +kernel

set_option maxHeartbeats 1600000 in
private lemma fork_row (a d c z x y : M.Vert) (hl : M.load a ≤ 1)
    (ha : M.demand a = 2) (hd : M.demand d = 2) (hc : M.demand c = 2)
    (hz : M.demand z = 3) (hx : M.demand x = 1) (hy : M.demand y = 1)
    (had : ¬ M.Y.Adj a d)
    (hac : M.Y.Adj a c)
    (haz : M.Y.Adj a z)
    (hax : M.Y.Adj a x)
    (hay : ¬ M.Y.Adj a y)
    (hdc : M.Y.Adj d c)
    (hdz : M.Y.Adj d z)
    (hdx : M.Y.Adj d x)
    (hdy : ¬ M.Y.Adj d y)
    (hcz : M.Y.Adj c z)
    (hcx : ¬ M.Y.Adj c x)
    (hcy : M.Y.Adj c y)
    (hzx : M.Y.Adj z x)
    (hzy : M.Y.Adj z y)
    (hxy : ¬ M.Y.Adj x y)
    (hn : [a,d,c,z,x,y].Nodup) : False := by
  simp at hn
  refine forbid_row M ![a,d,c,z,x,y] [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(3,5)]
    ![1,2,2,3,1,1] (by decide +kernel) (by simp) fork_calc (by decide)
    ?_ (by exact hl) (by exact ha) rfl ?_ ?_ ?_
  · apply le_trans (card_le_card (t := ({2,3,4} : Finset (Fin 6))) _) (by decide)
    intro i hi
    have h := (mem_filter.mp hi).2
    simp at h ⊢
    tauto
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [had,hac,haz,hax,hay,hdc,hdz,hdx,hdy,hcz,hcx,hcy,hzx,hzy,hxy]
  · intro i hi
    fin_cases i <;> simp_all

-- Exactly two cross edges form a matching between the pairs.
private lemma match_row_calc : signedCount (n := 7)
    [(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,4),(2,6),(3,4),(3,6),(4,5),(4,6)] ![1,2,2,2,3,1,1] ≠ 0 := by
  rw [show (![1,2,2,2,3,1,1] : Fin 7 → ℕ) = fun i => ([0,1,1,2,2,3,3,4,4,4,5,6] : List (Fin 7)).count i by
    funext i; fin_cases i <;> decide, ← tally]
  decide +kernel

set_option maxHeartbeats 1600000 in
private lemma match_row (a d c e z x y : M.Vert) (hl : M.load a ≤ 1)
    (ha : M.demand a = 2) (hd : M.demand d = 2) (hc : M.demand c = 2) (he : M.demand e = 2)
    (hz : M.demand z = 3) (hx : M.demand x = 1) (hy : M.demand y = 1)
    (had : ¬ M.Y.Adj a d)
    (hac : M.Y.Adj a c)
    (hae : ¬ M.Y.Adj a e)
    (haz : M.Y.Adj a z)
    (hax : M.Y.Adj a x)
    (hay : ¬ M.Y.Adj a y)
    (hdc : ¬ M.Y.Adj d c)
    (hde : M.Y.Adj d e)
    (hdz : M.Y.Adj d z)
    (hdx : M.Y.Adj d x)
    (hdy : ¬ M.Y.Adj d y)
    (hce : ¬ M.Y.Adj c e)
    (hcz : M.Y.Adj c z)
    (hcx : ¬ M.Y.Adj c x)
    (hcy : M.Y.Adj c y)
    (hez : M.Y.Adj e z)
    (hex : ¬ M.Y.Adj e x)
    (hey : M.Y.Adj e y)
    (hzx : M.Y.Adj z x)
    (hzy : M.Y.Adj z y)
    (hxy : ¬ M.Y.Adj x y)
    (hn : [a,d,c,e,z,x,y].Nodup) : False := by
  simp at hn
  refine forbid_row M ![a,d,c,e,z,x,y] [(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,4),(2,6),(3,4),(3,6),(4,5),(4,6)]
    ![1,2,2,2,3,1,1] (by decide +kernel) (by simp) match_row_calc (by decide)
    ?_ (by exact hl) (by exact ha) rfl ?_ ?_ ?_
  · apply le_trans (card_le_card (t := ({2,4,5} : Finset (Fin 7))) _) (by decide)
    intro i hi
    have h := (mem_filter.mp hi).2
    simp at h ⊢
    tauto
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [had,hac,hae,haz,hax,hay,hdc,hde,hdz,hdx,hdy,hce,hcz,hcx,hcy,hez,hex,hey,hzx,hzy,hxy]
  · intro i hi
    fin_cases i <;> simp_all
-- A second unit closes the four-double path into a five-cycle.
private lemma cycle_row_calc : signedCount (n := 6)
    [(0,1),(0,4),(0,5),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5)] ![1,2,2,2,1,1] ≠ 0 := by
  rw [show (![1,2,2,2,1,1] : Fin 6 → ℕ) = fun i => ([0,1,1,2,2,3,3,4,5] : List (Fin 6)).count i by
    funext i; fin_cases i <;> decide, ← tally]
  decide +kernel

set_option maxHeartbeats 1600000 in
private lemma cycle_row (a b c d x y : M.Vert) (hl : M.load a ≤ 1)
    (ha : M.demand a = 2) (hb : M.demand b = 2) (hc : M.demand c = 2) (hd : M.demand d = 2)
    (hx : M.demand x = 1) (hy : M.demand y = 1)
    (hab : M.Y.Adj a b)
    (hac : ¬ M.Y.Adj a c)
    (had : ¬ M.Y.Adj a d)
    (hax : M.Y.Adj a x)
    (hay : M.Y.Adj a y)
    (hbc : M.Y.Adj b c)
    (hbd : ¬ M.Y.Adj b d)
    (hbx : M.Y.Adj b x)
    (hby : ¬ M.Y.Adj b y)
    (hcd : M.Y.Adj c d)
    (hcx : M.Y.Adj c x)
    (hcy : ¬ M.Y.Adj c y)
    (hdx : M.Y.Adj d x)
    (hdy : M.Y.Adj d y)
    (hxy : ¬ M.Y.Adj x y)
    (hn : [a,b,c,d,x,y].Nodup) : False := by
  simp at hn
  refine forbid_row M ![a,b,c,d,x,y] [(0,1),(0,4),(0,5),(1,2),(1,4),(2,3),(2,4),(3,4),(3,5)]
    ![1,2,2,2,1,1] (by decide +kernel) (by simp) cycle_row_calc (by decide)
    ?_ (by exact hl) (by exact ha) rfl ?_ ?_ ?_
  · apply le_trans (card_le_card (t := ({1,4,5} : Finset (Fin 6))) _) (by decide)
    intro i hi
    have h := (mem_filter.mp hi).2
    simp at h ⊢
    tauto
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [hab,hac,had,hax,hay,hbc,hbd,hbx,hby,hcd,hcx,hcy,hdx,hdy,hxy]
  · intro i hi
    fin_cases i <;> simp_all

end

set_option maxHeartbeats 800000 in
/-- **Lemma: At Most One Cross-Edge per Exclusive Nonadjacent
    Double Pair at a Low Center.** -/
theorem low_center_private_flank_matching {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (z : M.Vert) (hz : M.IsLowCenter z)
    (m : ℕ) (x a d : Fin m → M.Vert)
    (hUnits : ∀ i : Fin m, M.IsUnitVert (x i) ∧ M.Y.Adj z (x i))
    (hIndep : ∀ i j : Fin m, i ≠ j → x i ≠ x j ∧ ¬ M.Y.Adj (x i) (x j))
    (hPairs : ∀ i : Fin m,
      M.IsDoubleVert (a i) ∧ M.IsDoubleVert (d i) ∧ a i ≠ d i ∧ ¬ M.Y.Adj (a i) (d i) ∧
      M.load (a i) ≤ 1 ∧ M.load (d i) ≤ 1 ∧
      M.Y.Adj (x i) (a i) ∧ M.Y.Adj (x i) (d i) ∧ M.Y.Adj z (a i) ∧ M.Y.Adj z (d i) ∧
      ∀ j : Fin m, j ≠ i → ¬ M.Y.Adj (x j) (a i) ∧ ¬ M.Y.Adj (x j) (d i)) :
    ∀ i : Fin m,
      Nat.card { p : M.Vert × M.Vert //
        (p.1 = a i ∨ p.1 = d i) ∧
        (∃ j : Fin m, j ≠ i ∧ (p.2 = a j ∨ p.2 = d j)) ∧
        M.Y.Adj p.1 p.2 } ≤ 1 := by
  classical
  intro i
  -- Contact forces edges to both foreign flanks. The fork calculation
  -- excludes shared endpoints, and the matching calculation excludes the rest.
  have no (j : Fin m) (hji : j ≠ i) : False := by
    obtain ⟨ha,hd,had,nad,la,ld,xa,xd,za,zd,hi⟩ := hPairs i
    obtain ⟨hc,he,hce,nce,lc,le,yc,ye,zc,ze,hj⟩ := hPairs j
    obtain ⟨hx,zx⟩ := hUnits i
    obtain ⟨hy,zy⟩ := hUnits j
    obtain ⟨hxy,nxy⟩ := hIndep i j hji.symm
    obtain ⟨nya,nyd⟩ := hi j hji
    obtain ⟨nxc,nxe⟩ := hj i hji.symm
    have contact := (low_center_two_mark_suppression M z (x i) (a i) (d i) hz hx zx
      had nad xa xd za zd).2
    unfold LoadedMinFailure.IsUnitVert at hx hy
    unfold LoadedMinFailure.IsDoubleVert at ha hd hc he
    unfold LoadedMinFailure.IsLowCenter at hz
    clear hi hj hPairs hIndep hUnits
    have hac : a i ≠ a j := fun e => nxc (e ▸ xa)
    have hae : a i ≠ d j := fun e => nxe (e ▸ xa)
    have hdc : d i ≠ a j := fun e => nxc (e ▸ xd)
    have hde : d i ≠ d j := fun e => nxe (e ▸ xd)
    have hay : a i ≠ x j := fun e => absurd (congrArg M.demand e) (by rw [ha,hy]; decide)
    have hdy : d i ≠ x j := fun e => absurd (congrArg M.demand e) (by rw [hd,hy]; decide)
    have hcx : a j ≠ x i := fun e => absurd (congrArg M.demand e) (by rw [hc,hx]; decide)
    have hex : d j ≠ x i := fun e => absurd (congrArg M.demand e) (by rw [he,hx]; decide)
    have cc := contact (x j) (d j) (a j)
      (by simp [hay.symm,hdy.symm,hxy.symm,zy.ne.symm])
      (by simp [hae.symm,hde.symm,hex,ze.ne.symm,ye.ne.symm])
      (by simp [hac.symm,hdc.symm,hcx,zc.ne.symm,yc.ne.symm,hce]) (by simp [hy,zy,nxy]) (by simp [he,ze,ye,nxe]) zc
    have ce := contact (x j) (a j) (d j)
      (by simp [hay.symm,hdy.symm,hxy.symm,zy.ne.symm])
      (by simp [hac.symm,hdc.symm,hcx,zc.ne.symm,yc.ne.symm])
      (by simp [hae.symm,hde.symm,hex,ze.ne.symm,ye.ne.symm,hce.symm]) (by simp [hy,zy,nxy]) (by simp [hc,zc,yc,nxc]) ze
    clear contact
    have symm {p q : M.Vert} (h : ¬ M.Y.Adj p q) : ¬ M.Y.Adj q p := fun e => h e.symm
    have fac : ¬ (M.Y.Adj (a i) (a j) ∧ M.Y.Adj (d i) (a j)) := fun h =>
      fork_row M _ _ _ _ _ _ la ha hd hc hz hx hy nad h.1 za.symm xa.symm (symm nya)
        h.2 zd.symm xd.symm (symm nyd) zc.symm (symm nxc) yc.symm zx zy nxy
        (by simp [had,hac,za.ne.symm,xa.ne.symm,hay,hdc,zd.ne.symm,xd.ne.symm,hdy,
          zc.ne.symm,hcx,yc.ne.symm,zx.ne,zy.ne,hxy])
    have fae : ¬ (M.Y.Adj (a i) (d j) ∧ M.Y.Adj (d i) (d j)) := fun h =>
      fork_row M _ _ _ _ _ _ la ha hd he hz hx hy nad h.1 za.symm xa.symm (symm nya)
        h.2 zd.symm xd.symm (symm nyd) ze.symm (symm nxe) ye.symm zx zy nxy
        (by simp [had,hae,za.ne.symm,xa.ne.symm,hay,hde,zd.ne.symm,xd.ne.symm,hdy,
          ze.ne.symm,hex,ye.ne.symm,zx.ne,zy.ne,hxy])
    have fad : ¬ (M.Y.Adj (a i) (a j) ∧ M.Y.Adj (a i) (d j)) := fun h =>
      fork_row M _ _ _ _ _ _ lc hc he ha hz hy hx nce h.1.symm zc.symm yc.symm (symm nxc)
        h.2.symm ze.symm ye.symm (symm nxe) za.symm (symm nya) xa.symm zy zx (symm nxy)
        (by simp [hce,hac.symm,zc.ne.symm,yc.ne.symm,hcx,hae.symm,ze.ne.symm,ye.ne.symm,hex,
          za.ne.symm,hay,xa.ne.symm,zy.ne,zx.ne,hxy.symm])
    have fde : ¬ (M.Y.Adj (d i) (a j) ∧ M.Y.Adj (d i) (d j)) := fun h =>
      fork_row M _ _ _ _ _ _ lc hc he hd hz hy hx nce h.1.symm zc.symm yc.symm (symm nxc)
        h.2.symm ze.symm ye.symm (symm nxe) zd.symm (symm nyd) xd.symm zy zx (symm nxy)
        (by simp [hce,hdc.symm,zc.ne.symm,yc.ne.symm,hcx,hde.symm,ze.ne.symm,ye.ne.symm,hex,
          zd.ne.symm,hdy,xd.ne.symm,zy.ne,zx.ne,hxy.symm])
    rcases cc with h|h
    · exact match_row M (a i) (d i) (a j) (d j) z (x i) (x j) la ha hd hc he hz hx hy nad h (fun e => fad ⟨h,e⟩) za.symm
        xa.symm (symm nya) (fun e => fac ⟨h,e⟩) (ce.resolve_left (fun e => fad ⟨h,e⟩)) zd.symm xd.symm (symm nyd) nce zc.symm
        (symm nxc) yc.symm ze.symm (symm nxe) ye.symm zx zy nxy
        (by simp [had,hac,hae,za.ne.symm,xa.ne.symm,hay,hdc,hde,zd.ne.symm,xd.ne.symm,hdy,
          hce,zc.ne.symm,hcx,yc.ne.symm,ze.ne.symm,hex,ye.ne.symm,zx.ne,zy.ne,hxy])
    · exact match_row M (a i) (d i) (d j) (a j) z (x i) (x j) la ha hd he hc hz hx hy nad
        (ce.resolve_right (fun e => fde ⟨h,e⟩)) (fun e => fac ⟨e,h⟩) za.symm
        xa.symm (symm nya) (fun e => fde ⟨h,e⟩) h zd.symm xd.symm (symm nyd) (symm nce) ze.symm
        (symm nxe) ye.symm zc.symm (symm nxc) yc.symm zx zy nxy
        (by simp [had,hae,hac,za.ne.symm,xa.ne.symm,hay,hde,hdc,zd.ne.symm,xd.ne.symm,hdy,
          hce.symm,ze.ne.symm,hex,ye.ne.symm,zc.ne.symm,hcx,yc.ne.symm,zx.ne,zy.ne,hxy])
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_le_one_iff_subsingleton.mpr
  constructor
  intro p _
  obtain ⟨j,hj,_⟩ := p.property.2.1
  exact (no j hj).elim

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
private lemma full_potential (R : ProperChargedRestriction M) : R.piPot univ = R.H := by
  have hsum := handshake R.F
  have hed := handshake_in R.F univ
  simp only [deg_univ,hsum] at hed
  have hc : (univ : Finset R.FVert).card = R.fVerts.card := card_univ.trans (Fintype.card_coe _)
  unfold ProperChargedRestriction.piPot ProperChargedRestriction.cDemand ProperChargedRestriction.H
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hc,← Nat.cast_sum]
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

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V}
variable (M : LoadedMinFailure D)
set_option maxHeartbeats 500000 in

private lemma no_five_tree (R : ProperChargedRestriction M) (h : R.H ≤ 18)
    (y a b c d : R.FVert)
    (hy : R.IsCUnit y) (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hc : R.IsCUnit c) (hd : R.IsCUnit d)
    (ya : R.F.Adj y a) (ab : R.F.Adj a b) (bc : R.F.Adj b c) (cd : R.F.Adj c d)
    (yb : ¬ R.F.Adj y b) (yc : ¬ R.F.Adj y c) (yd : ¬ R.F.Adj y d)
    (ac : ¬ R.F.Adj a c) (ad : ¬ R.F.Adj a d) (bd : ¬ R.F.Adj b d)
    (hn : [y,a,b,c,d].Nodup) : False := by
  classical
  let S : Finset R.FVert := {y,a,b,c,d}
  simp at hn
  have he := handshake_in R.F S
  have sym {i j : R.FVert} (h : ¬ R.F.Adj i j) : ¬ R.F.Adj j i := fun e => h e.symm
  have e : inducedEdges R.F S + 1 = S.card := by
    have ny : y ∉ ({a,b,c,d} : Finset R.FVert) := by simp; tauto
    have na : a ∉ ({b,c,d} : Finset R.FVert) := by simp; tauto
    have nb : b ∉ ({c,d} : Finset R.FVert) := by simp; tauto
    have nc : c ∉ ({d} : Finset R.FVert) := by simp [cd.ne]
    simp only [S,degIn_sum,sum_insert ny,sum_insert na,sum_insert nb,sum_insert nc,sum_singleton,
      ya,ab,bc,cd,ya.symm,ab.symm,bc.symm,cd.symm,yb,yc,yd,ac,ad,bd,
      sym yb,sym yc,sym yd,sym ac,sym ad,sym bd,SimpleGraph.irrefl,↓reduceIte] at he
    unfold S
    rw [card_insert_of_notMem ny,card_insert_of_notMem na,card_insert_of_notMem nb,
      card_insert_of_notMem nc,card_singleton]
    omega
  have hcon : (R.F.induce (S : Set R.FVert)).Connected := by
    let G := R.F.induce (S : Set R.FVert)
    let Y : ↥S := ⟨y,by simp [S]⟩
    let A : ↥S := ⟨a,by simp [S]⟩
    let B : ↥S := ⟨b,by simp [S]⟩
    let C : ↥S := ⟨c,by simp [S]⟩
    let D' : ↥S := ⟨d,by simp [S]⟩
    have r (i : ↥S) : G.Reachable Y i := by
      have ra := (show G.Adj Y A from ya).reachable
      have rb := ra.trans (show G.Adj A B from ab).reachable
      have rc := rb.trans (show G.Adj B C from bc).reachable
      have rd := rc.trans (show G.Adj C D' from cd).reachable
      obtain ⟨i,hi⟩ := i
      simp [S] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact Reachable.refl _
      · exact ra
      · exact rb
      · exact rc
      · exact rd
    exact { preconnected := fun i j => (r i).symm.trans (r j), nonempty := ⟨Y⟩ }
  have hle := (residual_unit_leaf_potential M).2.1 R S univ ⟨y,by simp [S]⟩
    (subset_univ _) hcon e (by
      intro i hi
      simp [S] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> assumption)
  rw [full_potential] at hle
  have : S.card = 5 := by simp [S]; grind
  omega

private lemma interior_private {x a b c : M.Vert} (hx : M.IsUnitVert x)
    (ha : M.IsDoubleVert a ∧ M.Y.Adj x a) (hb : M.IsDoubleVert b ∧ M.Y.Adj x b)
    (hc : M.IsDoubleVert c ∧ M.Y.Adj x c) (ab : M.Y.Adj a b) (bc : M.Y.Adj b c)
    (ne : a ≠ c) (ac : ¬ M.Y.Adj a c) : M.IsPrivateTo b x ∧ M.load a ≤ 1 := by
  obtain ⟨l,R,_,_,hf,hq,_⟩ := unit_double_two_mark_deletion M x b a c hx hb.1 hb.2
    ne ac ha.2 hc.2 ab.symm bc
  refine ⟨?_,by omega⟩
  intro y hy
  refine ⟨fun h => ?_,by rintro rfl; exact hb.2.symm⟩
  by_contra hn
  let w : R.FVert := ⟨y,(hf _).mpr ⟨hn,h.ne',
    fun e => by have : M.demand a = 2 := ha.1; unfold LoadedMinFailure.IsUnitVert at hy; grind,
    fun e => by have : M.demand c = 2 := hc.1; unfold LoadedMinFailure.IsUnitVert at hy; grind⟩⟩
  have hp : 1 ≤ R.cDemand w := R.pos_demands w
  rw [deg_pair R hb.2 ne ha.2 hc.2 ab.symm bc hf hq] at hp
  simp [w,bit,h,show M.demand y = 1 from hy] at hp
  split at hp <;> omega

set_option maxHeartbeats 600000 in
private lemma end_private {x a b c d i j : M.Vert}
    (hx : M.IsIsolatedUnit x)
    (ha : M.IsDoubleVert a ∧ M.Y.Adj x a) (hb : M.IsDoubleVert b ∧ M.Y.Adj x b)
    (hc : M.IsDoubleVert c ∧ M.Y.Adj x c) (hd : M.IsDoubleVert d ∧ M.Y.Adj x d)
    (ab : M.Y.Adj a b) (bc : M.Y.Adj b c) (cd : M.Y.Adj c d)
    (ac : ¬ M.Y.Adj a c) (ad : ¬ M.Y.Adj a d) (bd : ¬ M.Y.Adj b d)
    (hn : [a,b,c,d].Nodup)
    (hi : i ∉ ({a,b,c,d} : Finset M.Vert) ∧ M.Y.Adj x i)
    (hj : j ∉ ({a,b,c,d} : Finset M.Vert) ∧ M.Y.Adj x j)
    (hij : i ≠ j ∧ ¬ M.Y.Adj i j) : M.IsPrivateTo a x := by
  classical
  simp at hn
  obtain ⟨pb,la⟩ := interior_private M hx.1 ha hb hc ab bc (by tauto) ac
  have pc := (interior_private M hx.1 hb hc hd bc cd (by tauto) bd).1
  intro y hy
  refine ⟨fun ay => ?_,by rintro rfl; exact ha.2.symm⟩
  by_contra yx
  have xy := hx.2 y hy
  have by' := mt (pb y hy).mp yx
  have cy := mt (pc y hy).mp yx
  obtain ⟨da,xa⟩ := ha
  obtain ⟨db,xb⟩ := hb
  obtain ⟨dc,xc⟩ := hc
  obtain ⟨dd,xd⟩ := hd
  unfold LoadedMinFailure.IsDoubleVert at da db dc dd
  have uy : M.demand y = 1 := hy
  have ux : M.demand x = 1 := hx.1
  by_cases dy : M.Y.Adj d y
  · exact cycle_row M a b c d x y la da db dc dd ux uy ab ac ad xa.symm ay bc bd xb.symm
      by' cd xc.symm cy xd.symm dy xy (by simp; grind)
  obtain ⟨R,_,hh,hf,hq⟩ := (residual_unit_leaf_potential M).2.2 x i j hx hij.1 hij.2 hi.2 hj.2
  have hr (v : R.FVert) : R.cDemand v = M.demand v.val - bit M.Y x v.val := by
    have he : R.fVerts = univ \ {x,i,j} := by ext; simp [hf]
    have hd' := deg_compl M.Y {x,i,j} v.val
    rw [← he,degIn_sum,sum_insert (by simp [hi.2.ne,hj.2.ne]),sum_pair hij.1] at hd'
    have hv : deg R.F v = degIn M.Y R.fVerts v.val := deg_ind _ _ _
    rw [adj_comm (u := v.val) (v := x),adj_comm (u := v.val) (v := i),
      adj_comm (u := v.val) (v := j)] at hd'
    unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand bit
    rw [hv,hq]
    omega
  obtain ⟨io,xi⟩ := hi
  obtain ⟨jo,xj⟩ := hj
  simp at io jo
  let A : R.FVert := ⟨a,(hf _).mpr ⟨xa.ne',by grind,by grind⟩⟩
  let B : R.FVert := ⟨b,(hf _).mpr ⟨xb.ne',by grind,by grind⟩⟩
  let C : R.FVert := ⟨c,(hf _).mpr ⟨xc.ne',by grind,by grind⟩⟩
  let D' : R.FVert := ⟨d,(hf _).mpr ⟨xd.ne',by grind,by grind⟩⟩
  let Y : R.FVert := ⟨y,(hf _).mpr ⟨yx,fun e => xy (e ▸ xi),fun e => xy (e ▸ xj)⟩⟩
  refine no_five_tree M R hh Y A B C D' ?_ ?_ ?_ ?_ ?_ ay.symm ab bc cd
    (fun h => by' h.symm) (fun h => cy h.symm) (fun h => dy h.symm) ac ad bd ?_
  · simp [ProperChargedRestriction.IsCUnit,hr,Y,uy,bit,xy]
  · simp [ProperChargedRestriction.IsCUnit,hr,A,da,bit,xa]
  · simp [ProperChargedRestriction.IsCUnit,hr,B,db,bit,xb]
  · simp [ProperChargedRestriction.IsCUnit,hr,C,dc,bit,xc]
  · simp [ProperChargedRestriction.IsCUnit,hr,D',dd,bit,xd]
  · simp [A,B,C,D',Y]; grind

end

/-- **Lemma: Full Unit-Privacy on All Four
    Vertices of an Induced Four-Double Path.** -/
theorem four_double_path_private {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x a b' c' d i j : M.Vert)
    (hx : M.IsIsolatedUnit x)
    (hDoubles : ∀ w ∈ ([a, b', c', d] : List M.Vert), M.IsDoubleVert w ∧ M.Y.Adj x w)
    (hPath : IsInducedPath M.Y [a, b', c', d])
    (hi : i ∉ ({a, b', c', d} : Finset M.Vert) ∧ M.Y.Adj x i)
    (hj : j ∉ ({a, b', c', d} : Finset M.Vert) ∧ M.Y.Adj x j)
    (hij : i ≠ j ∧ ¬ M.Y.Adj i j) :
    ∀ w ∈ ([a, b', c', d] : List M.Vert), M.IsPrivateTo w x := by
  have ha := hDoubles a (by simp)
  have hb := hDoubles b' (by simp)
  have hc := hDoubles c' (by simp)
  have hd := hDoubles d (by simp)
  have ab : M.Y.Adj a b' := (hPath.2 ⟨0,by simp⟩ ⟨1,by simp⟩).mpr (by simp)
  have bc : M.Y.Adj b' c' := (hPath.2 ⟨1,by simp⟩ ⟨2,by simp⟩).mpr (by simp)
  have cd : M.Y.Adj c' d := (hPath.2 ⟨2,by simp⟩ ⟨3,by simp⟩).mpr (by simp)
  have ac : ¬ M.Y.Adj a c' := fun e => by have := (hPath.2 ⟨0,by simp⟩ ⟨2,by simp⟩).mp e; simp at this
  have ad : ¬ M.Y.Adj a d := fun e => by have := (hPath.2 ⟨0,by simp⟩ ⟨3,by simp⟩).mp e; simp at this
  have bd : ¬ M.Y.Adj b' d := fun e => by have := (hPath.2 ⟨1,by simp⟩ ⟨3,by simp⟩).mp e; simp at this
  have hn := hPath.1
  simp at hn
  intro w hw
  simp at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact end_private M hx ha hb hc hd ab bc cd ac ad bd hPath.1 hi hj hij
  · exact (interior_private M hx.1 ha hb hc ab bc (by tauto) ac).1
  · exact (interior_private M hx.1 hb hc hd bc cd (by tauto) bd).1
  · exact end_private M hx hd hc hb ha cd.symm bc.symm ab.symm
      (fun e => bd e.symm) (fun e => ad e.symm) (fun e => ac e.symm)
      (by simp; grind) ⟨by have := hi.1; simp at this ⊢; grind,hi.2⟩
      ⟨by have := hj.1; simp at this ⊢; grind,hj.2⟩ hij

/-! ### Residual doubles with two independent common units -/

namespace Diamond
section
variable {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph A} {J : SimpleGraph B}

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

private theorem degIn_card (G : SimpleGraph A) (S : Finset A) (x : A) :
    degIn G S x = (S.filter (G.Adj x)).card := by
  classical
  unfold degIn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext
  simp

private theorem twice_edges_le (G : SimpleGraph A) (S : Finset A) :
    2 * (inducedEdges G S : ℤ) ≤ (S.card : ℤ) * (S.card - 1 : ℤ) := by
  classical
  have h : 2 * inducedEdges G S + S.card ≤ S.card * S.card := by
    rw [← handshake_in]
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

private noncomputable def pot (G : SimpleGraph A) (c : A → ℤ) (S : Finset A) :=
  4 * (S.card : ℤ) + ∑ i ∈ S, c i - (inducedEdges G S : ℤ)

private theorem diff_pot (G : SimpleGraph A) (c : A → ℤ)
    {Z S : Finset A} [DecidableEq A] (h : Z ⊆ S) :
    pot G c S - pot G c (S \ Z) =
      inducedEdges G Z + (∑ x ∈ Z, (c x + 10 - (degIn G S x : ℤ))) - 6 * (Z.card : ℤ) := by
  have he := edge_sub G S Z h
  have hc := Finset.card_sdiff_add_card_eq_card h
  have hs := Finset.sum_sdiff (f := c) h
  simp only [pot, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Nat.cast_sum]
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
    rw [← deg_univ]
    exact deg_mon R.F (subset_univ _) v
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
    rw [deg_ind, qeq]
    omega
  exact (congrArg (PaysDemands _ Z) he).mpr hz

-- A failed charged subset violates a budget in the original graph.
private theorem witness {T : Finset R.FVert} {p : R.FVert → ℕ}
    (hf : Failed R T p) (hp : ∀ i ∈ T, p i ≤ 9 ∧ p i ≤ q R T i) :
    ∃ Z ⊆ T, 12 + 6 * Z.card ≤ inducedEdges R.F Z + ∑ i ∈ Z, p i := by
  classical
  by_contra! bad
  let e : R.F.induce (T : Set R.FVert) ↪g R.F := Embedding.induce _
  let d : R.F ↪g D := (Embedding.induce (R.fVerts : Set M.Vert)).trans
    (Embedding.induce (M.verts : Set V))
  have hs : Fintype.card ↥T < M.verts.card := by
    rw [Fintype.card_coe]
    exact (card_le_univ T).trans_lt ((show Fintype.card R.FVert = R.fVerts.card from
      Fintype.card_coe _).trans_lt R.proper)
  obtain ⟨F,hF⟩ := realize (G := D) (H := R.F.induce (T : Set R.FVert))
    (e.trans d).toEmbedding (fun _ _ => Iff.rfl) (fun i => p i.val)
    (fun i => ((hp _ i.2).1).trans (by decide)) (by
      intro i
      change p i.val + deg (R.F.induce (T : Set R.FVert)) i ≤ deg D i.val.val.val
      rw [deg_ind]
      have := (hp _ i.2).2
      have := qeq R T i.val
      have hl : R.charge i.val + deg R.F i.val ≤ deg D i.val.val.val := R.charge_le_deg_loss _
      unfold ProperChargedRestriction.cDemand at *
      omega) (by
      intro U
      have hsub : U.map e.toEmbedding ⊆ T := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        exact j.property
      have hb : inducedEdges R.F (U.map e.toEmbedding) + ∑ i ∈ U.map e.toEmbedding, p i ≤
          6 * (U.map e.toEmbedding).card + excessCapK (U.map e.toEmbedding).card := by
        by_cases h : (U.map e.toEmbedding).card < 3
        · exact small_budget _ _ _ (fun i hi => (hp i (hsub hi)).1) h
        have := bad _ hsub
        unfold excessCapK
        omega
      rw [map_edges, sum_map, card_map] at hb
      exact hb) hf
  exact hs.not_ge (hF ▸ M.least_order F)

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
  obtain ⟨Z,hz,hbad⟩ := witness R hf (fun i hi => ⟨(hq i hi).trans (by decide),le_rfl⟩)
  have hd := delta R hz
  rw [← Nat.cast_sum] at hd
  have hz' : Z.card ≠ 0 := by
    intro h0
    rw [card_eq_zero.mp h0,sum_empty] at hbad
    have he := twice_edges_le R.F ∅
    simp at he hbad
    omega
  have := card_sdiff_add_card_eq_card hz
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

private theorem bound {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : R.piPot S ≤ 13)
    {v : R.FVert} (hv : v ∈ S) : q R S v ≤ 7 := by
  have := (lower R (S.erase v)).2.2.1 (by rw [card_erase_of_mem hv]; omega)
  rw [erase R S v hv] at this
  omega

private theorem start {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : R.piPot S ≤ 13) :
    Failed R S (q R S) := by
  exact initial R (by omega) (fun _ hi => (bound R hs hp hi).trans (by decide))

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
end Slice
private theorem size : (univ : Finset R.FVert).card = R.fVerts.card :=
  card_univ.trans (Fintype.card_coe _)

private structure Tight (U S : Finset R.FVert) (n : ℤ) : Prop where
  sub : U ⊆ S
  large : 4 ≤ S.card
  top : R.piPot S ≤ n
  strict : ∀ A : Finset R.FVert, U ⊆ A → 4 ≤ A.card → A.card < S.card → n < R.piPot A

private theorem minimal {U : Finset R.FVert} {n : ℤ}
    (h : 4 ≤ R.fVerts.card) (hh : R.H ≤ n) : ∃ S, Tight R U S n := by
  let P (A : Finset R.FVert) := U ⊆ A ∧ 4 ≤ A.card ∧ R.piPot A ≤ n
  have hp : P univ := ⟨subset_univ _,by rwa [size],by rwa [full_potential]⟩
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

private theorem heavy {S K : Finset R.FVert} (sub : K ⊆ S)
    (cl : R.F.IsClique (K : Set R.FVert)) {a : ℕ} (ha : ∀ i ∈ K, a ≤ q R S i) :
    R.piPot (S \ K) + K.card.choose 2 + (K.card : ℤ) * a ≤ R.piPot S + 6 * K.card := by
  have hs := sum_le_sum (s := K) (f := fun _ => a) ha
  rw [sum_const,smul_eq_mul] at hs
  have := delta R sub
  rw [clique_edges _ _ cl,← Nat.cast_sum] at this
  have hm : (K.card : ℤ) * a ≤ ↑(∑ i ∈ K, q R S i) := by exact_mod_cast hs
  omega

section Algebra
open Polynomial
universe u
variable {K : Type u} [CommRing K]
local notation "T" => Polynomial.X
local notation "cc" => Polynomial.C

private noncomputable def spokes {A : Type*} (N : Finset A) (f : A → K) : K[X] :=
  ∏ i ∈ N, (T - cc (f i))

private lemma spoke_deg [Nontrivial K] {A : Type*} (N : Finset A) (f : A → K) :
    (spokes N f).natDegree = N.card := by
  unfold spokes
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

-- A variable with cap a may be left free, giving divisibility by X^(a+1).
private lemma slice_zero [Algebra ℚ K] (a : ℕ) (P : K[X])
    (h : ∀ (L : Type u) [CommRing L] [Algebra ℚ L] (g : K[X] →+* L),
      g (T^(a+1)) = 0 → g P = 0) : T^(a+1) ∣ P := by
  let I := Ideal.span ({T^(a+1)} : Set K[X])
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  exact h _ (Ideal.Quotient.mk I) (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))

private noncomputable def quad (a b j k : K) : K[X] :=
  T^2 - cc j * T - cc (k + (a+b)*j + a*b)

-- Extract z^(n+1) from the diamond with z's n exterior factors.
private lemma extract_quad (a b t : K) (p : K[X]) (n : ℕ)
    (hn : 2 ≤ n) (hd : p.natDegree = n) (hm : p.Monic) :
    ((T - cc t)*(T + cc t + cc a)*(T + cc t + cc b)*p).coeff (n+1) =
    -(t^2 - p.coeff (n-1)*t - (p.coeff (n-2) + (a+b)*p.coeff (n-1) + a*b)) := by
  have e : (T - cc t)*(T + cc t + cc a)*(T + cc t + cc b)*p =
      T^3*p + cc (t+a+b)*(T^2*p) + cc (a*b-t^2)*(T*p) - cc (t*(t+a)*(t+b))*p := by
    simp only [_root_.map_add,_root_.map_mul,_root_.map_sub,_root_.map_pow]; ring
  have h1 : p.coeff n = 1 := hd ▸ (show p.coeff p.natDegree = 1 from hm)
  have h2 : p.coeff (n+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [e,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul,h1,h2,coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left (show 3 ≤ n+1 by omega),ite_eq_left (show 2 ≤ n+1 by omega),
    show n+1-3 = n-2 by omega,show n+1-2 = n-1 by omega]
  ring

private lemma top_only (a b j k Q : K) (p : K[X]) (n : ℕ)
    (hd : p.natDegree = n) (hm : p.Monic)
    (h : T^(n+2) ∣ quad a b j k * p * cc Q) :
    quad a b j k * p * cc Q = T^(n+2) * cc Q := by
  ext i
  by_cases hi : i < n+2
  · rw [X_pow_dvd_iff.mp h _ hi,Polynomial.coeff_mul_C,Polynomial.coeff_X_pow,ite_eq_right hi.ne,zero_mul]
  have h1 : p.coeff n = 1 := hd ▸ (show p.coeff p.natDegree = 1 from hm)
  unfold quad
  rw [Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,sub_mul,sub_mul,mul_assoc (cc j),
    Polynomial.coeff_sub,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
    coeff_X_pow_mul',Polynomial.coeff_X_pow,ite_eq_left (show 2 ≤ i by omega),
    coeff_eq_zero_of_natDegree_lt (p := p) (n := i) (by omega),
    show ((T : K[X])*p).coeff i = 0 by
      rw [← pow_one (T : K[X]),coeff_X_pow_mul',ite_eq_left (show 1 ≤ i by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)]
  split
  · next h => subst i; simp [h1]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma low_coeff (a b j k Q : K) (p : K[X]) (n : ℕ)
    (hn : 2 ≤ n) (hd : p.natDegree = n) (hm : p.Monic)
    (h : T^(n+2) ∣ quad a b j k * p * cc Q) :
    p.coeff (n-1)*Q = j*Q ∧
    (p.coeff (n-2) - j*p.coeff (n-1) - (k + (a+b)*j + a*b))*Q = 0 := by
  have h1 : p.coeff n = 1 := hd ▸ (show p.coeff p.natDegree = 1 from hm)
  have h2 : p.coeff (n+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e := X_pow_dvd_iff.mp h (n+1) (by omega)
  have d := X_pow_dvd_iff.mp h n (by omega)
  unfold quad at e d
  rw [Polynomial.coeff_mul_C,sub_mul,sub_mul,mul_assoc (cc j),Polynomial.coeff_sub,
    Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,coeff_X_pow_mul',
    Polynomial.coeff_X_mul,h1,h2,ite_eq_left (by omega),show n+1-2 = n-1 by omega] at e
  rw [Polynomial.coeff_mul_C,sub_mul,sub_mul,mul_assoc (cc j),Polynomial.coeff_sub,
    Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,coeff_X_pow_mul',
    ite_eq_left hn,h1,mul_one,show ((T : K[X])*p).coeff n = p.coeff (n-1) by
      rw [← pow_one (T : K[X]),coeff_X_pow_mul',ite_eq_left (by omega)]] at d
  exact ⟨sub_eq_zero.mp (by simpa [sub_mul] using e), d⟩

private lemma balance [Algebra ℚ K] (a b Q : K) (p r : K[X]) (n m : ℕ)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (dp : p.natDegree = n) (dr : r.natDegree = m)
    (mp : p.Monic) (mr : r.Monic)
    (h : T^(m+2) ∣ quad a b (p.coeff (n-1)) (p.coeff (n-2)) * r * cc Q)
    (h' : T^(n+2) ∣ quad a b (r.coeff (m-1)) (r.coeff (m-2)) * p * cc Q)
    (nz : p.coeff 0 * Q ≠ 0) : n ≤ m := by
  obtain ⟨e,d⟩ := low_coeff _ _ _ _ _ r m hm dr mr h
  have d' := (low_coeff _ _ _ _ _ p n hn dp mp h').2
  have k : p.coeff (n-2)*Q = r.coeff (m-2)*Q := by
    apply sub_eq_zero.mp
    have eq : (2 : K) * (p.coeff (n-2)*Q - r.coeff (m-2)*Q) = 0 := by
      let i := p.coeff (n-1)
      let j := r.coeff (m-1)
      let x := p.coeff (n-2)
      let y := r.coeff (m-2)
      calc
        _ = (x-j*i-(y+(a+b)*j+a*b))*Q - (y-i*j-(x+(a+b)*i+a*b))*Q +
            (a+b)*(j*Q-i*Q) := by unfold x y i j; ring
        _ = 0 := by unfold x y i j; rw [d,d',e]; ring
    have inv : algebraMap ℚ K (1/2) * (2 : K) = 1 := by
      have h := congrArg (algebraMap ℚ K) (show (1/2:ℚ)*2=1 by norm_num)
      rw [_root_.map_mul,map_ofNat,_root_.map_one] at h
      exact h
    rw [← one_mul (p.coeff (n-2)*Q - r.coeff (m-2)*Q),← inv,mul_assoc,eq,mul_zero]
  have eq : quad a b (p.coeff (n-1)) (p.coeff (n-2)) * cc Q =
      quad a b (r.coeff (m-1)) (r.coeff (m-2)) * cc Q := by
    unfold quad
    simp only [sub_mul,mul_right_comm (cc _) T,← _root_.map_mul,add_mul,mul_assoc,e,k]
  have h1 := top_only _ _ _ _ _ r m dr mr h
  have h2 := top_only _ _ _ _ _ p n dp mp h'
  have cross : (T^(m+2) * (p * cc Q)) = T^(n+2) * (r * cc Q) := by
    rw [mul_comm p,← mul_assoc,← h1,mul_comm r (cc Q),← mul_assoc,← h2,
      mul_right_comm _ r (cc Q),eq]
    ring
  by_contra! lt
  have he := congrArg (fun f : K[X] => f.coeff (m+2)) cross
  simp only [coeff_X_pow_mul',le_refl,↓reduceIte,tsub_self,
    Polynomial.coeff_mul_C] at he
  exact nz (by simpa [show ¬ n+2 ≤ m+2 by omega] using he)

private lemma cut_unit [Algebra ℚ K] {A : Type*} (N : Finset A)
    (f : A → K) (x y Q : K) (c : ℕ) (hc : N.card + 1 = c)
    (h : ∀ (L : Type u) [CommRing L] [Algebra ℚ L] (g : K →+* L) (z : L),
      z^(c+1) = 0 → (z - g x)*(z - g y)*(∏ i ∈ N, (z - g (f i))) * g Q = 0) :
    (x + y + ∑ i ∈ N, f i)*Q = 0 := by
  nontriviality K
  let p := (T-cc x)*(T-cc y)*spokes N f
  have hdiv : T^(c+1) ∣ p * cc Q := by
    apply slice_zero
    intro L _ _ g hg
    simpa only [p,spokes,_root_.map_mul,_root_.map_prod,_root_.map_sub,RingHom.comp_apply]
      using h L (g.comp cc) (g T) (by rw [← _root_.map_pow]; exact hg)
  have hv := X_pow_dvd_iff.mp hdiv c (by omega)
  rw [Polynomial.coeff_mul_C] at hv
  have deg : p.natDegree = c+1 := by
    unfold p
    rw [Monic.natDegree_mul ((monic_X_sub_C x).mul (monic_X_sub_C y)) (show (spokes N f).Monic from monic_prod_X_sub_C f N),
      Monic.natDegree_mul (monic_X_sub_C x) (monic_X_sub_C y),
      natDegree_X_sub_C,natDegree_X_sub_C,spoke_deg]
    omega
  have hp : p.nextCoeff = -(x+y+∑ i ∈ N, f i) := by
    unfold p spokes
    rw [Monic.nextCoeff_mul ((monic_X_sub_C x).mul (monic_X_sub_C y)) (monic_prod_X_sub_C f N),
      Monic.nextCoeff_mul (monic_X_sub_C x) (monic_X_sub_C y),
      Monic.nextCoeff_prod _ _ (fun _ _ => monic_X_sub_C _)]
    simp [nextCoeff_X_sub_C]; ring
  simp only [Polynomial.nextCoeff,deg,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at hp
  rw [hp,neg_mul,neg_eq_zero] at hv
  exact hv

private lemma cut_double [Algebra ℚ K] {A : Type*}
    (N : Finset A) (f : A → K) (a b t Q : K) (n : ℕ)
    (hn : 2 ≤ n) (hd : N.card = n)
    (h : ∀ (L : Type u) [CommRing L] [Algebra ℚ L] (g : K →+* L) (z : L),
      z^(n+2) = 0 → (z - g t)*(z + g t + g a)*(z + g t + g b)*
        (∏ i ∈ N, (z - g (f i))) * g Q = 0) :
    (t^2 - (spokes N f).coeff (n-1)*t -
      ((spokes N f).coeff (n-2) + (a+b)*(spokes N f).coeff (n-1) + a*b))*Q = 0 := by
  nontriviality K
  have hdiv : T^((n+1)+1) ∣ (T-cc t)*(T+cc t+cc a)*(T+cc t+cc b)*spokes N f * cc Q := by
    apply slice_zero
    intro L _ _ g hg
    simpa only [spokes,_root_.map_mul,_root_.map_prod,_root_.map_sub,_root_.map_add,RingHom.comp_apply]
      using h L (g.comp cc) (g T) (by rw [← _root_.map_pow]; exact hg)
  have hv := X_pow_dvd_iff.mp hdiv (n+1) (by omega)
  rw [Polynomial.coeff_mul_C,extract_quad _ _ _ _ _ hn ((spoke_deg _ _).trans hd)
    (monic_prod_X_sub_C _ _),neg_mul,neg_eq_zero] at hv
  exact hv

private lemma sweep [Algebra ℚ K] {A : Type*} (N P : Finset A) (f : A → K)
    (a b Q : K) (hn : 2 ≤ N.card)
    (h : ∀ (L : Type u) [CommRing L] [Algebra ℚ L] (g : K →+* L) (z t : L),
      z^(N.card+2) = 0 → t^(P.card+2) = 0 →
      (z-t)*(z+t+g a)*(z+t+g b)*(∏ i ∈ N, (z-g (f i))) *
        (∏ i ∈ P, (t-g (f i))) * g Q = 0) :
    T^(P.card+2) ∣ quad a b ((spokes N f).coeff (N.card-1))
      ((spokes N f).coeff (N.card-2)) * spokes P f * cc Q := by
  apply slice_zero (P.card+1)
  intro L _ _ g hg
  let e := g.comp cc
  have h' := cut_double N (e ∘ f) (e a) (e b) (g T)
    ((∏ i ∈ P, (g T-e (f i)))*e Q) N.card hn rfl (by
      intro J _ _ k z hz
      simpa only [RingHom.comp_apply,Function.comp_apply,_root_.map_mul,_root_.map_prod,
        _root_.map_sub,mul_assoc] using h J (k.comp e) z (k (g T)) hz (by
          rw [← _root_.map_pow,← _root_.map_pow, show g (T^(P.card+2)) = 0 from hg,_root_.map_zero]))
  have eq (i : ℕ) : (spokes N (e ∘ f)).coeff i = e ((spokes N f).coeff i) := by
    rw [← Polynomial.coeff_map]
    congr 1
    simp [spokes,Polynomial.map_prod]
  rw [eq,eq] at h'
  simpa only [quad,spokes,_root_.map_mul,_root_.map_sub,_root_.map_pow,_root_.map_prod,
    e,RingHom.comp_apply,mul_assoc,_root_.map_add] using h'

-- The two unit slices leave symmetric factors in z and t. Compare the
-- two top slices to bound the number of exterior neighbors on either side.
private lemma compare_sides [Algebra ℚ K] {A : Type*} (N P U W : Finset A) (f : A → K)
    (Q : K) (hn : 2 ≤ N.card) (hm : 2 ≤ P.card) (nz : (∏ i ∈ N, f i)*Q ≠ 0)
    (h : ∀ (L : Type u) [CommRing L] [Algebra ℚ L] (g : K →+* L) (z t x y : L),
      z^(N.card+2) = 0 → t^(P.card+2) = 0 → x^(U.card+1+1) = 0 → y^(W.card+1+1) = 0 →
      (x-z)*(x-t)*(∏ i ∈ U, (x-g (f i))) *
      ((y-z)*(y-t)*(∏ i ∈ W, (y-g (f i))) *
      ((z-t)*(∏ i ∈ N, (z-g (f i))) * (∏ i ∈ P, (t-g (f i))) * g Q)) = 0) :
    N.card ≤ P.card := by
  nontriviality K
  let a := ∑ i ∈ U, f i
  let b := ∑ i ∈ W, f i
  have hh (L : Type u) [CommRing L] [Algebra ℚ L] (g : K →+* L) (z t : L)
      (hz : z^(N.card+2) = 0) (ht : t^(P.card+2) = 0) :
      (z-t)*(z+t+g a)*(z+t+g b)*(∏ i ∈ N, (z-g (f i))) *
        (∏ i ∈ P, (t-g (f i))) * g Q = 0 := by
    let B := (z-t)*(∏ i ∈ N, (z-g (f i))) * (∏ i ∈ P, (t-g (f i))) * g Q
    have hx := cut_unit U (g ∘ f) z t ((z+t+g b)*B) _ rfl (by
      intro J _ _ k x hx
      have hy := cut_unit W (k ∘ g ∘ f) (k z) (k t)
        ((x-k z)*(x-k t)*(∏ i ∈ U, (x-k (g (f i))))*k B) _ rfl (by
        intro R _ _ l y hy
        have e := h R ((l.comp k).comp g) (l (k z)) (l (k t)) (l x) y
          (by rw [← _root_.map_pow,← _root_.map_pow,hz,_root_.map_zero,_root_.map_zero])
          (by rw [← _root_.map_pow,← _root_.map_pow,ht,_root_.map_zero,_root_.map_zero])
          (by rw [← _root_.map_pow,hx,_root_.map_zero]) hy
        simp only [Function.comp_apply,B,_root_.map_mul,_root_.map_prod,_root_.map_sub,
          RingHom.comp_apply] at e ⊢
        rw [mul_left_comm]; exact e)
      simp only [Function.comp_apply,b,_root_.map_mul,_root_.map_sum,_root_.map_add] at hy ⊢
      rw [mul_left_comm]; exact hy)
    simp only [Function.comp_apply,a,_root_.map_sum,B] at hx ⊢
    convert! hx using 1
    ring
  refine balance a b Q (spokes N f) (spokes P f) _ _ hn hm (spoke_deg _ _)
    (spoke_deg _ _) (monic_prod_X_sub_C _ _) (monic_prod_X_sub_C _ _)
    (sweep N P f a b Q hn hh) (sweep P N f a b Q hm ?_) ?_
  · intro L _ _ g t z ht hz
    have e := hh L g z t hz ht
    rw [← neg_eq_zero,← e]
    ring
  · change Polynomial.constantCoeff (spokes N f) * Q ≠ 0
    simp [spokes,Finset.prod_neg,mul_assoc]
    exact nz

end Algebra

section Values
variable {A L : Type*} [Fintype A] [CommRing L] (G : SimpleGraph A)

private def Value (S : Finset A) (f : A → L) (z : L) : Prop :=
  ∃ ω : EdgeOrientation (G.induce (S : Set A)), gval ω (fun i => f i.val) = z

omit [Fintype A] in
private theorem extend [DecidableEq A] (S : Finset A) (f : A → L) (z : L) (x : A)
    (hx : x ∉ S) (h : Value G S f z) :
    Value G (insert x S) f ((∏ j ∈ S.filter (G.Adj x), (f x - f j)) * z) := by
  classical
  obtain ⟨ω,rfl⟩ := h
  let i : ↥(insert x S) := ⟨x,mem_insert_self _ _⟩
  let e : G.induce (S : Set A) ↪g G.induce (↑(insert x S) : Set A) :=
    { toFun := fun j => ⟨j.val,mem_insert_of_mem j.property⟩
      inj' := by intro u v h; exact Subtype.ext (Subtype.mk.inj h)
      map_rel_iff' := Iff.rfl }
  obtain ⟨ω',hω⟩ := factor_one e i (fun j he => hx (by have hh : j.val = x := congrArg Subtype.val he; rw [← hh]; exact j.property))
    (by
      intro j hj
      exact ⟨⟨j.val,(mem_insert.mp j.property).resolve_left fun h => hj (Subtype.ext h)⟩,rfl⟩)
    ω (fun j => f j.val)
  refine ⟨ω',hω.trans (congrArg (· * gval ω (fun j => f j.val)) ?_)⟩
  refine prod_bij (fun j _ => j.val) (fun j hj => mem_filter.mpr ⟨j.property,(mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  intro j hj
  exact ⟨⟨j,(mem_filter.mp hj).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩

end Values

private noncomputable def side (E : Finset R.FVert) (i : R.FVert) :=
  E.filter (R.F.Adj i)

universe w
private lemma left_spoke {V : Type w} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
    (R : ProperChargedRestriction M) {E : Finset R.FVert} (z : R.FVert) (p : R.FVert → ℕ)
    (hs : ¬ Failed R E p) :
    ∃ (K : Type w) (_ : CommRing K) (_ : Algebra ℚ K) (f : R.FVert → K) (Q : K),
      Value R.F E f Q ∧ (∀ i ∈ E, f i ^ (10 - p i +
        (if R.F.Adj z i then 1 else 0) + 1) = 0) ∧ (∏ i ∈ side R E z, f i)*Q ≠ 0 := by
  classical
  let a (i : E) := 10 - p i.val + (if R.F.Adj z i.val then 1 else 0)
  let b (i : E) := 10 - p i.val
  let K := MvPolynomial ↥E ℚ ⧸ cappedIdeal a
  let _ : Algebra ℚ K := ((Ideal.Quotient.mk (cappedIdeal a)).comp MvPolynomial.C).toAlgebra
  let f (i : R.FVert) : K := if h : i ∈ E then Ideal.Quotient.mk (cappedIdeal a)
      (MvPolynomial.X (⟨i,h⟩ : ↥E)) else 0
  obtain ⟨ω⟩ := orientation_exists (R.F.induce (E : Set R.FVert))
  let N := univ.filter fun i : ↥E => R.F.Adj z i.val
  let g (i : ↥E) := Ideal.Quotient.mk (cappedIdeal a) (MvPolynomial.X i)
  have he (i : ↥E) : f i.val = g i := by simp [f,g,i.property]
  refine ⟨K,inferInstance,inferInstance,f,gval ω g,⟨ω,by simp_rw [he]⟩,?_,?_⟩
  · intro i hi
    let j : ↥E := ⟨i,hi⟩
    change f j.val ^ (a j + 1) = 0
    rw [he]
    unfold g
    rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨j,rfl⟩
  · have p : (∏ i ∈ N, g i) = ∏ i ∈ side R E z, f i := by
      refine prod_bij (fun j _ => j.val) (fun j hj => mem_filter.mpr ⟨j.property,(mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) ?_ (fun j _ => (he j).symm)
      intro j hj
      exact ⟨⟨j,(mem_filter.mp hj).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩
    rw [← p]
    exact residue_nonzero _ a b N (by simp [a,b,N]) (survive_of_not_fail hs) ω

private structure Patch (z t u v : R.FVert) : Prop where
  dz : R.cDemand z = 2
  dt : R.cDemand t = 2
  du : R.cDemand u = 1
  dv : R.cDemand v = 1
  zt : R.F.Adj z t
  zu : R.F.Adj z u
  zv : R.F.Adj z v
  tu : R.F.Adj t u
  tv : R.F.Adj t v
  ne : u ≠ v
  miss : ¬ R.F.Adj u v

variable {R} {z t u v : R.FVert}

private lemma Patch.swap (h : Patch R z t u v) : Patch R t z u v :=
  ⟨h.dt,h.dz,h.du,h.dv,h.zt.symm,h.tu,h.tv,h.zu,h.zv,h.ne,h.miss⟩

private lemma Patch.four (h : Patch R z t u v) :
    ({z,t,u,v} : Finset R.FVert).card = 4 := by
  simp [h.zt.ne,h.zu.ne,h.zv.ne,h.tu.ne,h.tv.ne,h.ne]

private lemma Patch.degrees (h : Patch R z t u v) {S : Finset R.FVert}
    (hs : ({z,t,u,v} : Finset R.FVert) ⊆ S) :
    let E := S \ {z,t,u,v}
    (side R E z).card + q R S z = 9 ∧ (side R E t).card + q R S t = 9 ∧
    (side R E u).card + q R S u = 9 ∧ (side R E v).card + q R S v = 9 := by
  have e (i) := degIn_sdiff R.F hs i
  have d (i) := qeq R S i
  have hh (i) : ((side R (S \ {z,t,u,v}) i).card : ℤ) + q R S i =
      R.cDemand i + 10 - (degIn R.F {z,t,u,v} i : ℤ) := by
    have a := e i
    rw [degIn_card R.F (S \ {z,t,u,v})] at a
    have := d i
    unfold side
    omega
  have g (i) : degIn R.F {z,t,u,v} i = bit R.F i z + (bit R.F i t + (bit R.F i u + bit R.F i v)) := by
    unfold bit
    rw [degIn_sum,sum_insert (by simp [h.zt.ne,h.zu.ne,h.zv.ne]),
      sum_insert (by simp [h.tu.ne,h.tv.ne]),sum_pair h.ne]
  have hz := hh z
  have ht := hh t
  have hu := hh u
  have hv := hh v
  simp [g,bit,h.zt,h.zu,h.zv,h.tu,h.tv,h.zt.symm,h.zu.symm,h.zv.symm,h.tu.symm,
    h.tv.symm,h.miss,show ¬R.F.Adj v u from fun e => h.miss e.symm,h.dz,h.dt,h.du,h.dv] at hz ht hu hv
  dsimp only
  omega

set_option maxHeartbeats 600000 in
private lemma Patch.compare (h : Patch R z t u v) {S : Finset R.FVert}
    (hs : ({z,t,u,v} : Finset R.FVert) ⊆ S)
    (hb : ∀ i ∈ S, q R S i ≤ 8)
    (hz : q R S z ≤ 7) (ht : q R S t ≤ 7)
    (surv : ¬ Failed R (S \ {z,t,u,v}) (q R (S.erase z))) :
    q R S t ≤ q R S z := by
  classical
  let E := S \ {z,t,u,v}
  have zs := hs (show z ∈ _ by simp)
  have ze : z ∉ E := by simp [E]
  have te : t ∉ E := by simp [E]
  have ue : u ∉ E := by simp [E]
  have ve : v ∉ E := by simp [E]
  obtain ⟨dz,dt,du,dv⟩ := h.degrees hs
  change (side R E z).card + _ = _ at dz
  change (side R E t).card + _ = _ at dt
  obtain ⟨K,inst,alg,f,Q,⟨ω,hQ⟩,hp,nz⟩ := left_spoke R z _ surv
  have he (i) (hi : i ∈ E) : f i ^ (10 - q R S i + 1) = 0 := by
    have eq := hp i hi
    rw [← sdiff_singleton_eq_erase,qdiff R (singleton_subset_iff.mpr zs),degIn_sum,
      sum_singleton,adj_comm (u := i) (v := z)] at eq
    have := hb i (mem_sdiff.mp hi).1
    convert! eq using 2
    split <;> omega
  suffices (side R E z).card ≤ (side R E t).card by omega
  apply compare_sides (side R E z) (side R E t) (side R E u) (side R E v) f Q
    (by omega) (by omega) nz
  intro L _ _ g Z D U W hZ hD hU hW
  let F := fun i => if i = z then Z else if i = t then D else if i = u then U else
    if i = v then W else g (f i)
  have fz : F z = Z := by simp [F]
  have ft : F t = D := by simp [F,h.zt.ne']
  have fu : F u = U := by simp [F,h.zu.ne',h.tu.ne']
  have fv : F v = W := by simp [F,h.zv.ne',h.tv.ne',h.ne.symm]
  have fe (i) (hi : i ∈ E) : F i = g (f i) := by
    have hh := (mem_sdiff.mp hi).2
    simp at hh
    simp [F,hh]
  have hv : Value R.F E F (g Q) := by
    refine ⟨ω,?_⟩
    rw [← hQ]
    simp only [gval,_root_.map_prod,_root_.map_sub,fe _ (show _ ∈ E from Subtype.property _)]
    congr 1
  have hx := extend R.F _ F _ u (by simp [ue,h.ne,h.zu.ne',h.tu.ne'])
    (extend R.F _ F _ v (by simp [ve,h.zv.ne',h.tv.ne'])
      (extend R.F _ F _ z (by simp [ze,h.zt.ne]) (extend R.F E F _ t te hv)))
  have eq : insert u (insert v (insert z (insert t E))) = S := by
    ext i
    have : i ∈ ({z,t,u,v} : Finset R.FVert) → i ∈ S := fun h => hs h
    simp [E] at this ⊢
    tauto
  have hf := initial R (S := S) (by have := card_le_card hs; rw [h.four] at this; omega)
    (fun i hi => (hb i hi).trans (by decide))
  have zero (r : L) (hr : Value R.F S F r) : r = 0 := by
    obtain ⟨o,rfl⟩ := hr
    exact (Ideal.mem_bot.mp (val_in_ideal _ _ hf ⊥ (fun i => F i.val) (by
      intro i
      rw [Ideal.mem_bot]
      obtain ⟨i,hi⟩ := i
      change F i ^ (10 - q R S i + 1) = 0
      by_cases hx : i ∈ ({z,t,u,v} : Finset R.FVert)
      · simp at hx
        rcases hx with rfl|rfl|rfl|rfl
        · rw [fz]; convert! hZ using 2; omega
        · rw [ft]; convert! hD using 2; omega
        · rw [fu]; convert! hU using 2; unfold E; omega
        · rw [fv]; convert! hW using 2; unfold E; omega
      have hi' : i ∈ E := mem_sdiff.mpr ⟨hi,hx⟩
      rw [fe i hi',← _root_.map_pow,he i hi',_root_.map_zero]) o))
  rw [eq] at hx
  have res := zero _ hx
  have fac (i) : (∏ j ∈ E.filter (R.F.Adj i), (F i-F j)) =
      ∏ j ∈ side R E i, (F i-g (f j)) :=
    prod_congr rfl fun j hj => by rw [fe j (mem_filter.mp hj).1]
  simp only [filter_insert,h.miss,h.zu.symm,h.tu.symm,h.zv.symm,h.tv.symm,h.zt,↓reduceIte,
    prod_insert (show z ∉ insert t (E.filter (R.F.Adj u)) by simp [ze,h.zt.ne]),
    prod_insert (show z ∉ insert t (E.filter (R.F.Adj v)) by simp [ze,h.zt.ne]),
    prod_insert (show t ∉ E.filter (R.F.Adj z) by simp [te]),
    prod_insert (show t ∉ E.filter (R.F.Adj u) by simp [te]),
    prod_insert (show t ∉ E.filter (R.F.Adj v) by simp [te]),fac] at res
  simpa only [fz,ft,fu,fv,mul_assoc] using res

variable {S : Finset R.FVert}
private theorem exterior_ok {A E : Finset R.FVert}
    (hs : E ⊆ A) (hq : ∀ i ∈ E, q R A i ≤ 9)
    (h : ∀ Z ⊆ E, R.piPot A ≤ R.piPot (A \ Z) + 11) :
    ¬ Failed R E (q R A) := by
  intro hf
  obtain ⟨Z,hz,hl⟩ := witness R hf (fun i hi => ⟨hq i hi,by
    have hd := deg_mon R.F hs i
    unfold q
    omega⟩)
  have he := delta R (hz.trans hs)
  rw [← Nat.cast_sum] at he
  have := h Z hz
  omega

private theorem shift {i j : R.FVert} (hj : j ∈ S) :
    q R (S.erase j) i = q R S i + bit R.F j i := by
  rw [← sdiff_singleton_eq_erase,qdiff R (singleton_subset_iff.mpr hj),degIn_sum,
    sum_singleton,bit_swap]
  rfl

private theorem Patch.order (h : Patch R z t u v)
    (hs : ({z,t,u,v} : Finset R.FVert) ⊆ S)
    (hq : ∀ i ∈ S, q R S i ≤ 8)
    (hz : q R S z ≤ 7) (ht : q R S t ≤ 7)
    (hp : R.piPot S ≤ 17 + q R S z) :
    q R S t ≤ q R S z := by
  apply h.compare hs hq hz ht
  have zs := hs (show z ∈ _ by simp)
  apply exterior_ok
  · intro i hi
    exact mem_erase.mpr ⟨by have := (mem_sdiff.mp hi).2; simp at this; tauto,(mem_sdiff.mp hi).1⟩
  · intro i hi
    rw [shift zs]
    have := hq i (mem_sdiff.mp hi).1
    have := bit_le R.F z i
    omega
  intro Z hZ
  have sub : ({t,u,v} : Finset R.FVert) ⊆ S.erase z \ Z := by
    intro i hi
    have hm : i ∈ ({z,t,u,v} : Finset R.FVert) := mem_insert_of_mem hi
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by
      simp at hi
      rcases hi with rfl|rfl|rfl
      · exact h.zt.ne'
      · exact h.zu.ne'
      · exact h.zv.ne',hs hm⟩,fun hi => (mem_sdiff.mp (hZ hi)).2 hm⟩
  have hc := card_le_card sub
  simp [h.tu.ne,h.tv.ne,h.ne] at hc
  have := (lower R _).2.2.1 hc
  rw [erase R _ _ zs]
  omega

private theorem Patch.free (h : Patch R z t u v)
    (m : Tight R {z,t,u,v} S 13) {B : Finset R.FVert} (hc : B.card ≤ 2)
    (hb : B ⊆ S \ {z,t,u,v}) :
    ¬ Failed R ((S \ {z,t,u,v}) \ B) (q R (S \ B)) := by
  have sub : B ⊆ S := hb.trans sdiff_subset
  apply exterior_ok (sdiff_subset_sdiff sdiff_subset (Subset.refl _))
  · intro i hi
    rw [qdiff R sub]
    have := bound R m.large m.top (mem_sdiff.mp (mem_sdiff.mp hi).1).1
    have hd : degIn R.F B i ≤ B.card := by rw [degIn_card]; exact card_filter_le _ _
    omega
  intro Z hz
  have hu : ({z,t,u,v} : Finset R.FVert) ⊆ (S \ B) \ Z := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m.sub hi,fun hi' => (mem_sdiff.mp (hb hi')).2 hi⟩,
      fun hi' => (mem_sdiff.mp (mem_sdiff.mp (hz hi')).1).2 hi⟩
  have h4 := card_le_card hu
  rw [h.four] at h4
  have ht := m.top
  have he := delta R sub
  rw [← Nat.cast_sum] at he
  by_cases hc' : B.card ≤ 1
  · have := (lower R _).2.2.1 (le_trans (by decide : 3 ≤ 4) h4)
    omega
  have := m.strict _ hu h4 (lt_of_le_of_lt (card_le_card sdiff_subset)
    (by rw [card_sdiff_of_subset sub]; have := m.large; omega))
  omega

-- Zero specialization on up to two independent exterior sites survives.
private lemma Patch.test (h : Patch R z t u v) (m : Tight R {z,t,u,v} S 13)
    {A : Type*} [Fintype A] {G : SimpleGraph A}
    (e : G ↪g R.F) (he : ∀ i, i ∈ S \ {z,t,u,v} ↔ i ∈ Set.range e)
    (B : Finset A) (hb : B.card ≤ 2) (hi : G.IsIndepSet (B : Set A)) :
    ∃ (ω : EdgeOrientation G) (α : A →₀ ℕ),
      (∀ i, α i ≤ 10 - q R S (e i)) ∧ (∀ i ∈ B, α i = 0) ∧
      (graphPolynomial G ω).coeff α ≠ 0 := by
  classical
  apply (capFails_iff_coeff_zero.2.2.2 G (fun i => 10 - q R S (e i)) B hi).mpr
  let E := S \ {z,t,u,v}
  let C := B.map e.toEmbedding
  have sub : C ⊆ E := by
    intro i h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact (he _).mpr ⟨j,rfl⟩
  have hc : C.card ≤ 2 := by simpa [C]
  let L := (B : Set A)ᶜ
  have mem (i : A) : e i ∈ C ↔ i ∈ B := mem_map' e.toEmbedding
  let f : G.induce L ≃g R.F.induce (↑(E \ C) : Set R.FVert) :=
    { toEquiv := Equiv.ofBijective
        (fun i => ⟨e i.val,mem_sdiff.mpr ⟨(he _).mpr ⟨i.val,rfl⟩,
          fun h => i.property ((mem i.val).mp h)⟩⟩) (by
            constructor
            · intro i j h; exact Subtype.ext (e.injective (Subtype.mk.inj h))
            · rintro ⟨i,hi⟩
              obtain ⟨j,rfl⟩ := (he _).mp (mem_sdiff.mp hi).1
              exact ⟨⟨j,fun h => (mem_sdiff.mp hi).2 ((mem j).mpr h)⟩,rfl⟩)
      map_rel_iff' := e.map_rel_iff }
  have hf := h.free m hc sub
  by_contra fail
  apply hf
  by_contra hn
  exact fail (by
    apply transport_survival (a := fun i : ↥(E \ C) => ((10 - q R (S \ C) i.val : ℕ) : ℤ))
      f.symm _ (survive_of_not_fail hn)
    intro i
    obtain ⟨x,rfl⟩ := f.surjective i
    rw [RelIso.symm_apply_apply]
    have hd : degIn R.F C (e x.val) = degIn G B x.val := by
      rw [degIn_sum,degIn_sum,sum_map]
      exact sum_congr rfl fun i _ => if_congr e.map_rel_iff rfl rfl
    change ((10 - q R (S \ C) (e x.val) : ℕ) : ℤ) = _
    rw [qdiff R (sub.trans sdiff_subset),hd]
    have := bound R m.large m.top (mem_sdiff.mp ((he _).mpr ⟨x.val,rfl⟩)).1
    have : degIn G B x.val ≤ B.card := by rw [degIn_card]; exact card_filter_le _ _
    omega)

private lemma short {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) (c : A → ℤ)
    (z t u v : A) (dz : c z = 2) (dt : c t = 2) (du : c u = 1) (dv : c v = 1)
    (zt : G.Adj z t) (zu : G.Adj z u) (zv : G.Adj z v) (tu : G.Adj t u) (tv : G.Adj t v)
    (ne : u ≠ v) (miss : ¬ G.Adj u v) :
    HasShortRow G {z,t,u,v} ⟨z,by simp⟩ 1 c := by
  let W : Finset A := {z,t,u,v}
  let l : Fin 4 → A := ![z,t,u,v]
  have hl : Function.Injective l := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [l,zt.ne,zu.ne,zv.ne,tu.ne,tv.ne,ne,
      zt.ne',zu.ne',zv.ne',tu.ne',tv.ne',ne.symm]
  let f : Fin 4 ≃ ↥W := Equiv.ofBijective
    (fun i => ⟨l i,by fin_cases i <;> simp [W,l]⟩) (by
      constructor
      · intro i j h; exact hl (Subtype.mk.inj h)
      · rintro ⟨x,hx⟩
        simp [W] at hx
        rcases hx with rfl|rfl|rfl|rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
        · exact ⟨3,rfl⟩)
  refine finite_short G c W f [(0,1),(0,2),(0,3),(1,2),(1,3)] ![1,2,1,1] 0
    (by decide) (by simp) ?_ (by decide +kernel) ?_ ?_
  · intro i j hij
    change G.Adj (l i) (l j) ↔ _
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [l,zt,zu,zv,tu,tv,miss]
  · change (1 : ℤ) = c z - 1
    rw [dz]; decide
  · intro i hi
    change c (l i) ≤ _
    fin_cases i <;> simp_all [l]

private lemma detect_one {A : Type*} [Fintype A] (a : A → ℕ) (Q : MvPolynomial A ℚ)
    (x : A) (α : A →₀ ℕ) (ha : ∀ i, α i ≤ a i) (hx : α x = 0) (hc : Q.coeff α ≠ 0)
    (k : ℕ) (h : X x ^ k * Q ∈ cappedIdeal a) : a x < k := by
  by_contra! hk
  have h' := (capFails_iff_coeff_zero.2.1 a _).mp h (Finsupp.single x k + α) (by
    intro i
    by_cases hi : i = x
    · subst i; simp [hx,hk]
    · simpa [Finsupp.single_apply,Ne.symm hi] using ha i)
  rw [X_pow_eq_monomial,coeff_monomial_mul,one_mul] at h'
  exact hc h'

set_option maxHeartbeats 700000 in
private lemma Patch.boundary (h : Patch R z t u v) (m : Tight R {z,t,u,v} S 13) :
    let N := side R (S \ {z,t,u,v}) z
    (∀ i ∈ N, q R S z ≤ q R S i) ∧ R.F.IsClique (N : Set R.FVert) := by
  classical
  let E := S \ {z,t,u,v}
  let G := R.F.induce (S : Set R.FVert)
  let a (i : ↥S) := 10 - q R S i.val
  let Z : ↥S := ⟨z,m.sub (by simp)⟩
  let T : ↥S := ⟨t,m.sub (by simp)⟩
  let U : ↥S := ⟨u,m.sub (by simp)⟩
  let W : ↥S := ⟨v,m.sub (by simp)⟩
  let B : Finset ↥S := {Z,T,U,W}
  let L := (B : Set ↥S)ᶜ
  let e : G.induce L ↪g R.F :=
    (Embedding.induce L).trans (Embedding.induce (S : Set R.FVert))
  have he (i) : i ∈ E ↔ i ∈ Set.range e := by
    have eq (j : ↥S) : j ∈ B ↔ j.val ∈ ({z,t,u,v} : Finset R.FVert) := by
      simp only [B,mem_insert,mem_singleton,Subtype.ext_iff,Z,T,U,W]
    constructor
    · intro hi
      exact ⟨⟨⟨i,(mem_sdiff.mp hi).1⟩,fun h => (mem_sdiff.mp hi).2 ((eq _).mp h)⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact mem_sdiff.mpr ⟨j.val.property,fun h => j.property ((eq j.val).mpr h)⟩
  let d (i : ↥S) := (deg G i : ℤ) - (a i : ℤ)
  have hd (i) : d i = R.cDemand i.val := by
    unfold d a G
    rw [deg_ind]
    have := qeq R S i.val
    have := bound R m.large m.top i.property
    omega
  have hr := short G d Z T U W ((hd Z).trans h.dz) ((hd T).trans h.dt)
    ((hd U).trans h.du) ((hd W).trans h.dv) h.zt h.zu h.zv h.tu h.tv
    (fun h' => h.ne (congrArg Subtype.val h')) h.miss
  have ht := short_patch_annihilation_and_shifts G a (start R m.large m.top)
    (by intro i; change 1 ≤ d i; rw [hd]; exact R.pos_demands _) B ⟨Z,by simp [B]⟩ hr
  have hz := bound R m.large m.top Z.property
  change q R S z ≤ 7 at hz
  let b := fun i : L => 10 - q R S (e i)
  have hs : 8 ≤ S.card := by
    have := (lower R S).2.2.2 m.large
    have := m.top
    omega
  constructor
  · intro i hi
    obtain ⟨hi',ha⟩ := mem_filter.mp hi
    obtain ⟨x,rfl⟩ := (he i).mp hi'
    obtain ⟨ω,α,hα,hx,hn⟩ := h.test m e he {x} (by simp) (by
      intro j hj k hk ne
      exact (ne ((mem_singleton.mp hj).trans (mem_singleton.mp hk).symm)).elim)
    have bound' := detect_one b _ x α hα (hx _ (mem_singleton_self _)) hn (a Z + 1)
      (ht.2.1 ω x ha)
    change 10 - q R S (e x) < 10 - q R S z + 1 at bound'
    omega
  intro i hi j hj ne
  obtain ⟨hi',ha⟩ := mem_filter.mp hi
  obtain ⟨hj',hb⟩ := mem_filter.mp hj
  have qi := off R m hs (mem_sdiff.mp hi').1 (mem_sdiff.mp hi').2
  have qj := off R m hs (mem_sdiff.mp hj').1 (mem_sdiff.mp hj').2
  obtain ⟨x,rfl⟩ := (he i).mp hi'
  obtain ⟨y,rfl⟩ := (he j).mp hj'
  have xy : x ≠ y := fun h => ne (congrArg e h)
  by_contra hxy
  have hind : (G.induce L).IsIndepSet (↑({x,y} : Finset L) : Set L) := by
    intro i hi j hj hn
    simp at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · contradiction
    · exact fun h => hxy (e.map_rel_iff.mpr h)
    · exact fun h => hxy (e.map_rel_iff.mpr h.symm)
    · contradiction
  obtain ⟨ω,α,hα,h0,hn⟩ := h.test m e he {x,y} (by simp [xy]) hind
  exact detect_pair b _ x y xy α hα (h0 x (by simp)) (h0 y (by simp)) hn (a Z)
    (by unfold b a; omega) (ht.2.2.1 ω x y xy ha hb)

private lemma clique_bound (K : Finset R.FVert) (h : R.F.IsClique (K : Set R.FVert)) :
    K.card ≤ 8 := by
  let e : R.F ↪g D := (Embedding.induce (R.fVerts : Set M.Vert)).trans
    (Embedding.induce (M.verts : Set V))
  rw [← card_map (f := e.toEmbedding)]
  apply not_isBiplanar_completeGraph_nine.2.2 D M.isBiplanar_D
  intro x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact e.map_rel_iff.mpr (h ha hb (fun h => hne (congrArg _ h)))

private lemma Patch.charges (h : Patch R z t u v) (m : Tight R {z,t,u,v} S 13) :
    2 ≤ q R S z ∧ q R S z ≤ 5 ∧ q R S t = q R S z := by
  have qb := fun i (hi : i ∈ S) => bound R m.large m.top hi
  have z7 := qb z (m.sub (by simp))
  have t7 := qb t (m.sub (by simp))
  have hp := m.top
  have low := h.order m.sub (fun i hi => (qb i hi).trans (by decide)) z7 t7 (by omega)
  have high := h.swap.order (S := S) (by rw [insert_comm]; exact m.sub)
    (fun i hi => (qb i hi).trans (by decide)) t7 z7 (by omega)
  let N := side R (S \ {z,t,u,v}) z
  have hc : N.card + q R S z = 9 := (h.degrees m.sub).1
  obtain ⟨le,cl⟩ := h.boundary m
  have h8 := clique_bound (R := R) (insert z N) (by
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · contradiction
    · exact (mem_filter.mp hj).2
    · exact (mem_filter.mp hi).2.symm
    · exact cl hi hj ne)
  rw [card_insert_of_notMem (by simp [N,side])] at h8
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < N.card by omega)
  have hs : 8 ≤ S.card := by
    have := (lower R S).2.2.2 m.large
    omega
  have ho := off R m hs (mem_sdiff.mp (mem_filter.mp hi).1).1 (mem_sdiff.mp (mem_filter.mp hi).1).2
  have := le i hi
  omega

private lemma Patch.touch (h : Patch R z t u v) (m : Tight R {z,t,u,v} S 13)
    {i : R.FVert} (hi : i ∈ S \ {z,t,u,v}) (ht : R.F.Adj t i) : R.F.Adj z i := by
  by_contra hz
  obtain ⟨h2,h5,eq⟩ := h.charges m
  obtain ⟨iS,io⟩ := mem_sdiff.mp hi
  have hz' : q R (S.erase i) z = q R S z := by
    rw [shift iS,bit_swap]; simp [bit,hz]
  have ht' : q R (S.erase i) t = q R S t + 1 := by
    rw [shift iS]; simp [bit,ht.symm]
  have e := h.order (S := S.erase i) (fun w hw => mem_erase.mpr
    ⟨fun e => io (e ▸ hw),m.sub hw⟩) (by
      intro j hj
      rw [shift iS]
      have := bit_le R.F i j
      have := bound R m.large m.top (mem_erase.mp hj).2
      omega) (by omega) (by omega) (by
        rw [erase R S i iS]
        have := m.top
        omega)
  omega

private lemma Patch.omitted (h : Patch R z t u v) {A : Finset R.FVert}
    (hu : u ∈ A) (hv : v ∈ A) : 10 ≤ R.piPot A := by
  by_cases hl : 3 ≤ A.card
  · exact (by decide : (10 : ℤ) ≤ 12).trans ((lower R A).2.2.1 hl)
  have eq := eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
    (by rw [card_pair h.ne]; omega)
  subst A
  have he := handshake_in R.F {u,v}
  simp only [degIn_sum,sum_pair h.ne,h.miss,show ¬ R.F.Adj v u from fun e => h.miss e.symm,
    SimpleGraph.irrefl,↓reduceIte] at he
  unfold ProperChargedRestriction.piPot
  rw [card_pair h.ne,sum_pair h.ne,h.du,h.dv]
  omega

private lemma Patch.impossible (h : Patch R z t u v) (hh : R.H ≤ 13) : False := by
  have h4 : 4 ≤ R.fVerts.card := by
    rw [← size R,← h.four]
    exact card_le_univ _
  obtain ⟨S,m⟩ := minimal R (U := {z,t,u,v}) h4 hh
  obtain ⟨h2,h5,eq⟩ := h.charges m
  obtain ⟨le,cl⟩ := h.boundary m
  let E := S \ {z,t,u,v}
  let N := side R E z
  let K := insert z (insert t N)
  have hs : K ⊆ S := insert_subset (m.sub (by simp)) (insert_subset (m.sub (by simp))
    (fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).1))
  have m' : Tight R {t,z,u,v} S 13 := by rw [insert_comm]; exact m
  have tn (i) (hi : i ∈ N) : R.F.Adj t i :=
    h.swap.touch m' (by rw [insert_comm]; exact (mem_filter.mp hi).1) (mem_filter.mp hi).2
  have hk : R.F.IsClique (K : Set R.FVert) := by
    intro i hi j hj ne
    rcases mem_insert.mp hi with rfl|hi
    · rcases mem_insert.mp hj with rfl|hj
      · contradiction
      rcases mem_insert.mp hj with rfl|hj
      · exact h.zt
      · exact (mem_filter.mp hj).2
    rcases mem_insert.mp hj with rfl|hj
    · rcases mem_insert.mp hi with rfl|hi
      · exact h.zt.symm
      · exact (mem_filter.mp hi).2.symm
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · contradiction
    · exact tn _ hj
    · exact (tn _ hi).symm
    · exact cl hi hj ne
  have hle := heavy R hs hk (a := q R S z) (by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    rcases mem_insert.mp hi with rfl|hi
    · exact eq.ge
    exact le i hi)
  have ho := h.omitted (A := S \ K)
    (mem_sdiff.mpr ⟨m.sub (by simp),by simp [K,N,E,side,h.zu.ne',h.tu.ne']⟩)
    (mem_sdiff.mpr ⟨m.sub (by simp),by simp [K,N,E,side,h.zv.ne',h.tv.ne']⟩)
  have h8 := clique_bound K hk
  have hn : N.card + q R S z = 9 := (h.degrees m.sub).1
  have hc : K.card = N.card + 2 := by
    unfold K
    rw [card_insert_of_notMem (by simp [N,E,side,h.zt.ne]),
      card_insert_of_notMem (by simp [N,E,side])]
  have hp := m.top
  have h6 : 6 ≤ K.card := by omega
  interval_cases K.card <;> norm_num [Nat.choose] at hle <;> omega

end Diamond

/-- **Lemma: No Two Adjacent Residual
    Doubles Share Two Nonadjacent Residual Units at Excess $\le 13$.** -/
theorem no_adjacent_doubles_sharing_independent_units {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M) (hH : R.H ≤ 13)
    (z t u v : R.FVert)
    (hz : R.IsCDouble z) (ht : R.IsCDouble t) (hzt : R.F.Adj z t)
    (hu : R.IsCUnit u) (hv : R.IsCUnit v) (huv : u ≠ v) (hNonAdj : ¬ R.F.Adj u v) :
    ¬ (R.F.Adj z u ∧ R.F.Adj z v ∧ R.F.Adj t u ∧ R.F.Adj t v) := by
  rintro ⟨zu,zv,tu,tv⟩
  exact Diamond.Patch.impossible (R := R) (z := z) (t := t) (u := u) (v := v)
    ⟨hz,ht,hu,hv,hzt,zu,zv,tu,tv,huv,hNonAdj⟩ hH

end EarthMoon
