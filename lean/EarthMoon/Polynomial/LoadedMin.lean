import EarthMoon.Polynomial.Base
import EarthMoon.Polynomial.CappedRing
import EarthMoon.Polynomial.Merging
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Least-Order Loaded Failure Properties, Unit Matchings, and Short-Clique Boundaries

Main declarations:
- `EarthMoon.loaded_minimum_properties`
- `EarthMoon.unit_sites_matching`
- `EarthMoon.short_clique_boundary`
- `EarthMoon.unit_edge_loads_le_one`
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

private theorem edges_univ (G : SimpleGraph V) : inducedEdges G univ = numEdges G := by
  have h := handshake_in G univ
  simp only [deg_univ, handshake] at h
  omega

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

private theorem deg_partition (G : SimpleGraph V) (S : Finset V) (v : V) :
    degIn G S v + Nat.card {w // w ∉ S ∧ G.Adj v w} = deg G v := by
  have e : Nat.card {w // w ∉ S ∧ G.Adj v w} = degIn G (univ \ S) v :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
  rw [e, ← deg_univ]
  simp only [degIn_sum]
  rw [add_comm, sum_sdiff (subset_univ S)]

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

private theorem proper_survival (Z : Finset M.Vert) (hz : Z.card < M.verts.card) :
    GraphCapSurvivesInt (M.Y.induce (Z : Set M.Vert)) (fun u => (M.cap u.1 : ℤ)) := by
  apply (restriction M (H := M.Y.induce (Z : Set M.Vert))
    (Function.Embedding.subtype _) (fun _ _ => Iff.rfl) (lt_of_eq_of_lt (Fintype.card_coe Z) hz) M.load
    _ (fun S _ => M.subset_budget S)).2
  intro v
  change M.load v.1 + deg (M.Y.induce (Z : Set M.Vert)) v ≤ deg D v.1.1
  rw [deg_ind]
  exact le_trans (Nat.add_le_add_left (Nat.le.intro (deg_partition M.Y Z v.1)) _)
    (M.load_le_deg_loss v.1)

private theorem demand_eq : M.demand = fun v => (deg M.Y v : ℤ) - M.cap v := by
  funext v
  have := M.load_le_ten v
  unfold LoadedMinFailure.demand LoadedMinFailure.cap
  omega

private theorem positive : (∀ v, 1 ≤ M.demand v) ∧ ∀ U, ¬ PaysDemands M.Y U M.demand := by
  rw [demand_eq]
  apply (reciprocal_reversal_and_cut_gluing M.Y).2.2.1 M.cap
  rw [size_eq]
  exact ⟨M.fails_loaded_caps, proper_survival M⟩

private theorem potential_total : M.potential univ = M.excess := by
  have eq : (∑ v, (deg M.Y v : ℤ)) = 2 * (numEdges M.Y : ℤ) := by
    exact_mod_cast handshake M.Y
  simp only [LoadedMinFailure.potential, LoadedMinFailure.demand, LoadedMinFailure.excess,
    sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, size_eq,
    edges_univ, eq]
  omega

-- Charging every edge leaving X preserves demands inside X.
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

private theorem complement_eq (Z : Finset M.Vert) :
    (inducedEdges M.Y Z : ℤ) + (∑ v ∈ Z, (M.load v : ℤ)) - 6 * (Z.card : ℤ) =
      M.excess - M.potential (univ \ Z) := by
  rw [← potential_total]
  exact telescope M univ Z (subset_univ _) M.load (fun v _ => by rw [deg_univ])

omit [Fintype V] in
private theorem survive_set {S T : Set V} [fs : Fintype S] [ft : Fintype T] (a : V → ℤ)
    (he : S = T) (h : GraphCapSurvivesInt (G.induce S) (fun x => a x.1)) :
    GraphCapSurvivesInt (G.induce T) (fun x => a x.1) := by
  subst T
  cases Subsingleton.elim fs ft
  exact h

private theorem glue (G : SimpleGraph V) (X R : Finset V) (a : V → ℤ)
    (he : (R : Set V) = (X : Set V)ᶜ)
    (h : GraphCapSurvivesInt (G.induce (R : Set V)) (fun v => a v.1))
    (h' : GraphCapSurvivesInt (G.induce (X : Set V))
      (fun v => a v.1 - (Nat.card { w : V // w ∉ X ∧ G.Adj v.1 w } : ℤ))) :
    GraphCapSurvivesInt G a := by
  apply (reciprocal_reversal_and_cut_gluing G).2.1 a X _ (Or.inl h')
  exact survive_set (G := G) a he h

private theorem strict_floor (X : Finset M.Vert) (hne : X.Nonempty)
    (hx : X.card < M.verts.card) : (excessCapK X.card : ℤ) < M.potential X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_contra! h
    let q := fun v : M.Vert => M.load v + Nat.card { w : M.Vert // w ∉ X ∧ M.Y.Adj v w }
    have eq (v : M.Vert) : q v + degIn M.Y X v = M.load v + deg M.Y v := by
      dsimp [q]
      have := deg_partition M.Y X v
      omega
    -- The induction bound on X \ Z gives the budget for Z after charging the cut.
    have budget (Z : Finset M.Vert) (hz : Z ⊆ X) :
        inducedEdges M.Y Z + ∑ v ∈ Z, q v ≤ 6 * Z.card + excessCapK Z.card := by
      rcases Z.eq_empty_or_nonempty with rfl | hn
      · have := edge_le M.Y ∅
        simpa [excessCapK] using this
      have ht := telescope M X Z hz q (fun v _ => eq v)
      have he : (excessCapK (X \ Z).card : ℤ) ≤ M.potential (X \ Z) := by
        rcases (X \ Z).eq_empty_or_nonempty with he | he
        · rw [he]
          have := edge_le M.Y ∅
          simp [LoadedMinFailure.potential, excessCapK] at this ⊢
          omega
        have hlt : (X \ Z).card < X.card := by
          rw [card_sdiff_of_subset hz]
          have := card_pos.mpr hn
          have := card_le_card hz
          omega
        exact (ih _ ⟨sdiff_subset, fun hs => hlt.not_ge (card_le_card hs)⟩ he (hlt.trans hx)).le
      rw [card_sdiff_of_subset hz] at he
      have := card_le_card hz
      rw [← Nat.cast_sum] at ht
      unfold excessCapK at h he ⊢
      omega
    have hr := restriction M (H := M.Y.induce (X : Set M.Vert))
      (Function.Embedding.subtype _) (fun _ _ => Iff.rfl)
      (lt_of_eq_of_lt (Fintype.card_coe X) hx) q (by
        intro v
        change q v.1 + deg (M.Y.induce (X : Set M.Vert)) v ≤ deg D v.1.1
        rw [deg_ind, eq]
        exact M.load_le_deg_loss v.1) (by
        intro Z hz
        apply budget Z
        intro v hv
        obtain ⟨x,rfl⟩ := hz v hv
        exact x.2)
    have hlt : (univ \ X).card < M.verts.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, size_eq]
      have := card_pos.mpr hne
      omega
    have hs := glue M.Y X (univ \ X) (fun v => (M.cap v : ℤ)) (by ext; simp)
      (proper_survival M _ hlt) (by
        have ea : (fun u : ↥(X : Set M.Vert) => (M.cap u.1 : ℤ) -
            (Nat.card {w : M.Vert // w ∉ X ∧ M.Y.Adj u.1 w} : ℤ)) =
            fun u => ((10 - q u.1 : ℕ) : ℤ) := by
          funext u
          have hl : q u.1 ≤ 10 := hr.1 u
          unfold LoadedMinFailure.cap
          dsimp [q] at hl ⊢
          omega
        rw [ea]
        exact hr.2)
    obtain ⟨ω⟩ := orientation_exists M.Y
    obtain ⟨α, ha, hc⟩ := hs.2 ω
    exact hc (M.fails_loaded_caps ω α (fun v => Int.ofNat_le.mp (ha v)))

private theorem nonempty_vert : Nonempty M.Vert := by
  by_contra! he
  obtain ⟨ω⟩ := orientation_exists M.Y
  have hc := M.fails_loaded_caps ω 0 (fun v => Nat.zero_le _)
  have : IsEmpty M.Y.edgeSet := by
    constructor
    intro e
    exact isEmptyElim (ω.chooseDart e).fst
  simp [graphPolynomial] at hc

private theorem excess_upper : M.excess ≤ (excessCapK M.verts.card : ℤ) := by
  have hb := M.subset_budget univ
  change inducedEdges M.Y univ + (∑ v : M.Vert, M.load v) ≤ _ at hb
  rw [edges_univ, card_univ, size_eq] at hb
  unfold LoadedMinFailure.excess
  rw [← Nat.cast_sum]
  omega

private theorem order_lower : 9 ≤ M.verts.card := by
  have hn := Fintype.card_pos_iff.mpr (nonempty_vert M)
  have hsum := sum_le_sum (s := univ) (fun v _ => (positive M).1 v)
  rw [sum_const, nsmul_eq_mul, mul_one] at hsum
  have hu := excess_upper M
  rw [← potential_total, LoadedMinFailure.potential] at hu
  have he := edge_le M.Y univ
  rw [card_univ, size_eq] at he hu hsum
  rw [size_eq] at hn
  by_contra! h
  generalize M.verts.card = n at *
  interval_cases n <;> norm_num only [excessCapK, Nat.choose, Nat.reduceMul, Nat.reduceAdd] at he hu <;> omega

private theorem load_bound (v : M.Vert) : (M.load v : ℤ) ≤ M.excess - 6 := by
  have hn := order_lower M
  have hc : (univ \ {v}).card = M.verts.card - 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, size_eq, card_singleton]
  have hl := strict_floor M _ (card_pos.mp (by omega : 0 < (univ \ {v}).card)) (by omega)
  have ht := complement_eq M {v}
  rw [sum_singleton, card_singleton] at ht
  unfold excessCapK at hl
  omega

private theorem bip_ind (D : SimpleGraph V) (h : IsBiplanar D)
    (S : Set V) [Fintype S] : IsBiplanar (D.induce S) :=
  isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.1 D S h

private theorem exists_min (hBip : IsBiplanar D) (hFail : GraphCapFails D (fun _ => 10)) :
    Nonempty (LoadedMinFailure D) := by
  have hex : ∃ n, ∃ F : AdmissibleLoadedFailure D, F.verts.card = n := by
    refine ⟨Fintype.card V, ?_⟩
    -- Copy D into its full vertex set.
    let S : Finset V := univ
    have hS : IsBiplanar (D.induce (S : Set V)) := bip_ind D hBip _
    let f : D.induce (S : Set V) ≃g D :=
      { toEquiv := Equiv.ofBijective Subtype.val
          ⟨Subtype.val_injective, fun x => ⟨⟨x,mem_univ x⟩,rfl⟩⟩
        map_rel_iff' := by intros; rfl }
    exact ⟨⟨S, fun _ => 0, fun _ => by decide, fun v => by
        rw [zero_add]; exact le_of_eq (Nat.card_congr (f.mapNeighborSet v)),
      fun Z => by simpa using biplanar_edge_bound.2.2.2.2.1 _ hS Z,
      fail_iso f hFail (fun _ => rfl)⟩, card_univ⟩
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  exact ⟨⟨F, hBip, hFail, fun F' => hF ▸ Nat.find_min' hex ⟨F',rfl⟩⟩⟩

private theorem upper : M.excess ≤ 11 := by
  have h := excess_upper M
  unfold excessCapK at h
  omega

private theorem five (v : M.Vert) : M.load v ≤ 5 := by
  have := load_bound M v
  have := upper M
  omega

end

/-- **Theorem: Existence and Structural Properties of a
    Least-Order Loaded Failure.** -/
theorem loaded_minimum_properties {V : Type*} [Fintype V] (D : SimpleGraph V)
    (hBip : IsBiplanar D) (hFail : GraphCapFails D (fun _ => 10)) :
    Nonempty (LoadedMinFailure D) ∧
    ∀ M : LoadedMinFailure D,
      9 ≤ M.verts.card ∧
      6 ≤ M.excess ∧ M.excess ≤ 11 ∧
      (∀ v : M.Vert, 1 ≤ M.demand v ∧ (M.load v : ℤ) ≤ M.excess - 6 ∧ M.load v ≤ 5) ∧
      (∀ Z : Finset M.Vert, Z.card < M.verts.card →
        GraphCapSurvivesInt (M.Y.induce (Z : Set M.Vert)) (fun u => (M.cap u.1 : ℤ))) ∧
      (∀ U : Finset M.Vert, ¬ PaysDemands M.Y U M.demand) ∧
      (∀ X : Finset M.Vert, X.Nonempty → X.card < M.verts.card →
        (excessCapK X.card : ℤ) < M.potential X) ∧
      (∀ Z : Finset M.Vert,
        (inducedEdges M.Y Z : ℤ) + (∑ v ∈ Z, (M.load v : ℤ)) - 6 * (Z.card : ℤ) =
          M.excess - M.potential (by classical exact Finset.univ \ Z)) := by
  refine ⟨exists_min hBip hFail, fun M => ⟨order_lower M, ?_, upper M, fun v =>
    ⟨(positive M).1 v, load_bound M v, five M v⟩, proper_survival M, (positive M).2,
    strict_floor M, complement_eq M⟩⟩
  obtain ⟨v⟩ := nonempty_vert M
  have := load_bound M v
  omega

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- After deleting B, charge its incident edges to the surviving vertices.
-- For large Z, the complement of Z ∪ B contains U, giving the potential bound.
private theorem charged_budget (U B Z : Finset M.Vert) (hu : 2 ≤ U.card)
    (hb : B.card ≤ 2)
    (hs : 3 ≤ U.card ∨ B.card ≤ 1 ∨ M.excess - 8 ≤ ∑ v ∈ B, (M.load v : ℤ))
    (hd : Disjoint Z B) (hx : Disjoint U (Z ∪ B)) :
    inducedEdges M.Y Z + ∑ v ∈ Z, (M.load v + degIn M.Y B v) ≤
      6 * Z.card + excessCapK Z.card := by
  have hupp := upper M
  by_cases hz : Z.card ≤ 2
  · have he := edge_le M.Y Z
    have hq : ∑ v ∈ Z, (M.load v + degIn M.Y B v) ≤ Z.card * 7 := by
      rw [← show (Z.card • (7 : ℕ)) = Z.card * 7 by simp, ← sum_const]
      apply sum_le_sum
      intro v _
      have hl := five M v
      have hd' : degIn M.Y B v ≤ B.card := by
        rw [degIn_sum, ← card_filter]
        exact card_filter_le _ _
      omega
    generalize Z.card = n at *
    interval_cases n <;> norm_num only [Nat.choose, excessCapK] at he ⊢ <;> omega
  have hcard : (univ \ (Z ∪ B)).card = M.verts.card - (Z.card + B.card) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, size_eq, card_union_of_disjoint hd]
  have hsub : U ⊆ univ \ (Z ∪ B) :=
    fun x h => mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp hx h⟩
  have hl := card_le_card hsub
  have hp := strict_floor M _ (card_pos.mp (by omega : 0 < (univ \ (Z ∪ B)).card)) (by omega)
  have ht := complement_eq M (Z ∪ B)
  rw [edge_add _ _ _ hd, sum_union hd, card_union_of_disjoint hd,
    ← Nat.cast_sum, ← Nat.cast_sum] at ht
  rw [sum_add_distrib]
  simp only [← Nat.cast_sum] at hs
  unfold excessCapK at hp ⊢
  omega

private theorem deg_out (G : SimpleGraph V) (B : Finset V)
    [Fintype ↥((B : Set V)ᶜ)] (v : ↥((B : Set V)ᶜ)) :
    degIn G B v.1 + deg (G.induce ((B : Set V)ᶜ)) v = deg G v.1 := by
  rw [← deg_partition G B v.1]
  apply congrArg (degIn G B v.1 + ·)
  symm
  apply Nat.card_congr
  exact ⟨fun w => ⟨⟨w.1,w.2.1⟩,w.2.2⟩, fun w => ⟨w.1.1,w.1.2,w.2⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem specialize (G : SimpleGraph V) (a : V → ℕ) (B : Finset V)
    (ft : Fintype ↥((B : Set V)ᶜ)) (hi : G.IsIndepSet (B : Set V))
    (h : @GraphCapSurvivesInt _ ft (G.induce ((B : Set V)ᶜ))
      (fun v => (a v.1 : ℤ) - degIn G B v.1)) :
    ∃ ω : EdgeOrientation G, ∃ α : V →₀ ℕ, (∀ v, α v ≤ a v) ∧ (∀ v ∈ B, α v = 0) ∧
      (graphPolynomial _ ω).coeff α ≠ 0 := by
  apply (capFails_iff_coeff_zero.2.2.2 G a B hi).mpr
  convert! h using 1

private theorem zero_row (U : Finset M.Vert) (hu : 2 ≤ U.card)
    (B : Finset ↥((U : Set M.Vert)ᶜ)) (hb : B.card ≤ 2)
    (hi : (M.Y.induce ((U : Set M.Vert)ᶜ)).IsIndepSet (B : Set _))
    (hs : 3 ≤ U.card ∨ B.card ≤ 1 ∨ M.excess - 8 ≤ ∑ v ∈ B, (M.load v.1 : ℤ)) :
    ∃ ω : EdgeOrientation (M.Y.induce ((U : Set M.Vert)ᶜ)),
    ∃ α : ↥((U : Set M.Vert)ᶜ) →₀ ℕ, (∀ v, α v ≤ M.cap v.1) ∧ (∀ v ∈ B, α v = 0) ∧
      (graphPolynomial _ ω).coeff α ≠ 0 := by
  let R := (U : Set M.Vert)ᶜ
  let G := M.Y.induce R
  let T := B.image (Subtype.val : R → M.Vert)
  let H := G.induce ((B : Set R)ᶜ)
  let f : ↥((B : Set R)ᶜ) ↪ M.Vert :=
    (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  have ht : T.card = B.card := card_image_of_injective _ Subtype.val_injective
  have hq (v : R) : degIn M.Y T v.1 = degIn G B v := by
    unfold T
    rw [degIn_sum, degIn_sum, sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro w _
    exact if_congr Iff.rfl rfl rfl
  have hU (v : M.Vert) (hv : v ∈ T) : v ∉ U := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact w.2
  have hs' : 3 ≤ U.card ∨ T.card ≤ 1 ∨ M.excess - 8 ≤ ∑ v ∈ T, (M.load v : ℤ) := by
    rw [ht]
    unfold T
    rw [sum_image Subtype.val_injective.injOn]
    exact hs
  have hsmall : Fintype.card ↥((B : Set R)ᶜ) < M.verts.card := by
    have hlt := Fintype.card_le_of_injective (fun x : ↥((B : Set R)ᶜ) =>
      (⟨x.1.1, mem_sdiff.mpr ⟨mem_univ _, x.1.2⟩⟩ : ↥(univ \ U))) (by
        intro x y h
        exact Subtype.ext (Subtype.ext (congrArg (fun u : ↥(univ \ U) => u.val) h)))
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ U), card_univ, size_eq] at hlt
    have := order_lower M
    omega
  let q := fun v => M.load v + degIn M.Y T v
  have hr := restriction M (H := H) f (fun _ _ => Iff.rfl) hsmall q (by
    intro v
    change M.load v.1.1 + degIn M.Y T v.1.1 + deg H v ≤ deg D v.1.1.1
    rw [hq, add_assoc, deg_out G B v]
    have hdeg : deg G v.1 ≤ deg M.Y v.1.1 :=
      Nat.le.intro (show deg G v.1 + degIn M.Y U v.1.1 = _ by rw [add_comm]; exact deg_out M.Y U v.1)
    exact (Nat.add_le_add_left hdeg _).trans (M.load_le_deg_loss v.1.1)) (by
    intro Z hz
    apply charged_budget M U T Z hu (ht ▸ hb) hs'
    · apply Finset.disjoint_left.mpr
      intro v hv hvt
      obtain ⟨w, rfl⟩ := hz v hv
      obtain ⟨x,hx,he⟩ := mem_image.mp hvt
      exact w.2 ((show x = w.1 from Subtype.ext he) ▸ hx)
    · apply Finset.disjoint_left.mpr
      intro v hv hvt
      rcases mem_union.mp hvt with hz' | ht'
      · obtain ⟨w, rfl⟩ := hz v hz'
        exact w.1.2 hv
      · exact hU v ht' hv)
  apply specialize G (fun v => M.cap v.1) B inferInstance hi
  have eq : (fun v : ↥((B : Set R)ᶜ) => (M.cap v.1.1 : ℤ) - degIn G B v.1) =
      fun v => ((10 - q (f v) : ℕ) : ℤ) := by
    funext v
    have hl : M.load v.1.1 + degIn M.Y T v.1.1 ≤ 10 := hr.1 v
    change (M.cap v.1.1 : ℤ) - degIn G B v.1 =
      ((10 - (M.load v.1.1 + degIn M.Y T v.1.1) : ℕ) : ℤ)
    rw [hq] at hl ⊢
    unfold LoadedMinFailure.cap
    omega
  rw [eq]
  exact hr.2

private theorem detect_one (a : V → ℕ) (Q : MvPolynomial V ℚ) (x : V)
    (α : V →₀ ℕ) (ha : ∀ v, α v ≤ a v) (hx : α x = 0) (hc : Q.coeff α ≠ 0)
    (k : ℕ) (h : X x ^ k * Q ∈ cappedIdeal a) : a x < k := by
  by_contra! hk
  have hf := (capFails_iff_coeff_zero.2.1 a _).mp h (Finsupp.single x k + α) (by
    intro v
    by_cases hv : v = x
    · subst v; simp [hx, hk]
    · simpa [Finsupp.single_apply, hv, Ne.symm hv] using ha v)
  rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul] at hf
  exact hc hf

-- At the chosen exponent only the summand indexed by m contributes.
-- A larger index exceeds the x exponent and a smaller one exceeds the y exponent.
private theorem detect_pair (a : V → ℕ) (Q : MvPolynomial V ℚ) (x y : V) (hne : x ≠ y)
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
  rw [sum_mul, coeff_sum, sum_eq_single_of_mem m (mem_range.mpr (by omega))] at hf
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

private theorem boundary (U : Finset M.Vert) (i : ↥U) (hu : 2 ≤ U.card)
    (hshort : HasShortRow M.Y U i 1 M.demand) :
    (∀ x : M.Vert, x ∉ U → M.Y.Adj i.1 x → M.load i.1 ≤ M.load x) ∧
    (3 ≤ U.card → M.Y.IsClique { x : M.Vert | x ∉ U ∧ M.Y.Adj i.1 x }) ∧
    (U.card = 2 → ∀ x y : M.Vert, x ∉ U → y ∉ U → x ≠ y →
      M.Y.Adj i.1 x → M.Y.Adj i.1 y → ¬ M.Y.Adj x y →
      (M.load x : ℤ) + (M.load y : ℤ) ≤ M.excess - 9) := by
  have hp := (positive M).1
  rw [demand_eq] at hp hshort
  have hann := short_patch_annihilation_and_shifts M.Y M.cap M.fails_loaded_caps hp U i hshort
  let R := (U : Set M.Vert)ᶜ
  let a := fun v : R => M.cap v.1
  have pair (x y : R) (hne : x ≠ y) (hx : M.Y.Adj i.1 x.1) (hy : M.Y.Adj i.1 y.1)
      (hn : ¬M.Y.Adj x.1 y.1)
      (hc : 3 ≤ U.card ∨ M.excess - 8 ≤ (M.load x.1 : ℤ) + M.load y.1) : False := by
    have hi : (M.Y.induce R).IsIndepSet (↑({x,y} : Finset R) : Set R) := by
      rw [isIndepSet_iff]
      intro v hv w hw hvw
      simp only [mem_coe, mem_insert, mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact (hvw rfl).elim
      · exact hn
      · exact fun h => hn (Adj.symm h)
      · exact (hvw rfl).elim
    obtain ⟨ω,α,ha,hz,hcoeff⟩ := zero_row M U hu {x,y} (by simp [hne]) hi (by
      rw [sum_insert (by simpa using hne), sum_singleton]
      exact hc.imp_right Or.inr)
    have hk : M.cap i.1 ≤ a x + a y := by
      have := five M x.1
      have := five M y.1
      unfold a LoadedMinFailure.cap
      omega
    exact detect_pair a _ x y hne α ha (hz x (by simp)) (hz y (by simp)) hcoeff _ hk
      (hann.2.2.1 ω x y hne hx hy)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx had
    let u : R := ⟨x,hx⟩
    obtain ⟨ω,α,ha,hz,hcoeff⟩ := zero_row M U hu {u} (by simp) (by
      rw [isIndepSet_iff]; simp) (Or.inr (Or.inl (by simp)))
    have hh : M.cap x < M.cap i.1 + 1 :=
      detect_one a _ u α ha (hz u (by simp)) hcoeff _ (hann.2.1 ω u had)
    have := five M i.1
    unfold LoadedMinFailure.cap at hh
    omega
  · intro h3 x hx y hy hne
    by_contra hn
    exact pair ⟨x,hx.1⟩ ⟨y,hy.1⟩ (fun h => hne (congrArg Subtype.val h))
      hx.2 hy.2 hn (Or.inl h3)
  · intro _ x y hx hy hne hadx hady hn
    by_contra! h
    exact pair ⟨x,hx⟩ ⟨y,hy⟩ (fun he => hne (congrArg Subtype.val he))
      hadx hady hn (Or.inr (by change M.excess - 8 ≤ (M.load x : ℤ) + M.load y; omega))


private noncomputable def factors (G : SimpleGraph V) (ω : EdgeOrientation G)
    (S : Finset G.edgeSet) : MvPolynomial V ℚ :=
  ∏ e ∈ S, (X (ω.chooseDart e).fst - X (ω.chooseDart e).snd)

omit [Fintype V] in
private theorem add_factor {G : SimpleGraph V} (ω : EdgeOrientation G)
    {S : Finset G.edgeSet} {x y : V} {e : G.edgeSet} (he : e.1 = s(x,y))
    (hne : x ≠ y) (hs : e ∉ S) {α : V →₀ ℕ} (hx : α x = 0)
    (hc : (factors G ω S).coeff α ≠ 0) :
    (factors G ω (insert e S)).coeff (Finsupp.single y 1 + α) ≠ 0 := by
  have hp : factors G ω (insert e S) =
      (X (ω.chooseDart e).fst - X (ω.chooseDart e).snd) * factors G ω S := prod_insert hs
  have hz : (X x * factors G ω S).coeff (Finsupp.single y 1 + α) = 0 := by
    rw [coeff_X_mul']
    simp [Finsupp.mem_support_iff, hx, hne.symm]
  rw [hp, sub_mul, AddMonoidAlgebra.coeff_sub_apply]
  have he' : s((ω.chooseDart e).fst, (ω.chooseDart e).snd) = s(x,y) :=
    (ω.edge_eq e).trans he
  rcases Sym2.eq_iff.mp he' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rw [h₁,h₂,hz,coeff_X_mul] <;> simp [hc]

private theorem pair_row (G : SimpleGraph V) (x y : V) (h : G.Adj x y)
    (all : ∀ v, v = x ∨ v = y) (ω : EdgeOrientation G) :
    (graphPolynomial G ω).coeff (Finsupp.single y 1) ≠ 0 := by
  let e : G.edgeSet := ⟨s(x,y),h⟩
  have eq : (univ : Finset G.edgeSet) = insert e ∅ := by
    ext z
    simp only [mem_univ, mem_insert, notMem_empty, or_false, true_iff]
    apply Subtype.ext
    obtain ⟨z,hz⟩ := z
    change z = s(x,y)
    induction z using Sym2.ind with
    | _ u v =>
      change G.Adj u v at hz
      rcases all u with rfl | rfl <;> rcases all v with rfl | rfl
      · exact (hz.ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hz.ne rfl).elim
  change (factors G ω univ).coeff _ ≠ 0
  rw [eq, ← add_zero (Finsupp.single y 1)]
  exact add_factor ω (e := e) rfl h.ne (notMem_empty _) rfl (by simp [factors])

private theorem triple_row (G : SimpleGraph V) (x y z : V)
    (h : G.Adj x y) (g : G.Adj x z) (hne : y ≠ z)
    (all : ∀ v, v = x ∨ v = y ∨ v = z) (ω : EdgeOrientation G) :
    ∃ α : V →₀ ℕ, (graphPolynomial G ω).coeff α ≠ 0 ∧ α x = 0 ∧
      1 ≤ α y ∧ 1 ≤ α z ∧ (G.Adj y z → 2 ≤ α z) := by
  let e : G.edgeSet := ⟨s(x,y),h⟩
  let f : G.edgeSet := ⟨s(x,z),g⟩
  let S := univ.filter (fun w : G.edgeSet => w.1 = s(y,z))
  have eq : (univ : Finset G.edgeSet) = insert e (insert f S) := by
    ext w
    simp only [mem_univ, mem_insert, S, mem_filter, true_and, true_iff, Subtype.ext_iff]
    obtain ⟨w,hw⟩ := w
    change w = s(x,y) ∨ w = s(x,z) ∨ w = s(y,z)
    induction w using Sym2.ind with
    | _ u v =>
      change G.Adj u v at hw
      have hu := all u
      have hv := all v
      have uv := hw.ne
      simp only [Sym2.eq_iff]
      grind
  have ef : e ∉ insert f S := by
    simp only [mem_insert, S, mem_filter, Subtype.ext_iff, e, f, Sym2.eq_iff]
    have := h.ne
    have := g.ne
    grind
  have fs : f ∉ S := by
    simp only [S, mem_filter, f, Sym2.eq_iff]
    have := h.ne
    have := g.ne
    grind
  have hr : ∃ β : V →₀ ℕ, (factors G ω S).coeff β ≠ 0 ∧ β x = 0 ∧
      (G.Adj y z → 1 ≤ β z) := by
    by_cases hyz : G.Adj y z
    · let t : G.edgeSet := ⟨s(y,z),hyz⟩
      have ht : S = insert t ∅ := by
        ext w
        simp [S, Subtype.ext_iff, t]
      rw [ht]
      exact ⟨_, add_factor ω (e := t) rfl hne (notMem_empty _) (α := 0) rfl
        (by simp [factors]), by simp [g.ne.symm], by simp⟩
    · have ht : S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        have he := (mem_filter.mp hw).2
        exact hyz (show s(y,z) ∈ G.edgeSet from he ▸ w.2)
      exact ⟨0, by simp [ht, factors], rfl, fun h' => (hyz h').elim⟩
  obtain ⟨β, hb, hx, hz⟩ := hr
  change ∃ α, (factors G ω univ).coeff α ≠ 0 ∧ _
  rw [eq]
  refine ⟨_, add_factor ω (e := e) rfl h.ne ef ?_ (add_factor ω (e := f) rfl g.ne fs hx hb),
    ?_, ?_, ?_, ?_⟩ <;> simp [hx, h.ne.symm, g.ne.symm, hne, hne.symm]
  intro hyz
  have := hz hyz
  omega

private theorem short_edge {u v : M.Vert} (hu : M.IsUnitVert u) (hv : M.IsUnitVert v)
    (h : M.Y.Adj u v) :
    HasShortRow M.Y {u,v} ⟨u, by simp⟩ 1 M.demand := by
  intro ω
  let P : Finset M.Vert := {u,v}
  let x : ↥P := ⟨u, by simp [P]⟩
  let y : ↥P := ⟨v, by simp [P]⟩
  have all (w : ↥P) : w = x ∨ w = y := by
    have h := mem_insert.mp w.2
    exact h.imp Subtype.ext (fun he => Subtype.ext (mem_singleton.mp he))
  have ne : y ≠ x := fun e => h.ne.symm (congrArg Subtype.val e)
  refine ⟨_, pair_row _ x y h all ω, ?_, ?_⟩
  · change ((Finsupp.single y 1 x : ℕ) : ℤ) = M.demand u - 1
    rw [show M.demand u = 1 from hu]
    simp [ne]
  · intro w hw
    obtain rfl := (all w).resolve_left hw
    change M.demand v ≤ ((Finsupp.single _ 1 _ : ℕ) : ℤ)
    rw [show M.demand v = 1 from hv]
    simp

private theorem short_triple {u v w : M.Vert} (hu : M.IsUnitVert u) (hv : M.IsUnitVert v)
    (h : M.Y.Adj u v) (g : M.Y.Adj u w) (hn : v ≠ w)
    (hw : M.IsUnitVert w ∨ (M.IsDoubleVert w ∧ M.Y.Adj v w)) :
    HasShortRow M.Y {u,v,w} ⟨u, by simp⟩ 1 M.demand := by
  intro ω
  let P : Finset M.Vert := {u,v,w}
  let x : ↥P := ⟨u, by simp [P]⟩
  let y : ↥P := ⟨v, by simp [P]⟩
  let z : ↥P := ⟨w, by simp [P]⟩
  have all (t : ↥P) : t = x ∨ t = y ∨ t = z := by
    have ht := t.2
    simp only [P, mem_insert, mem_singleton] at ht
    exact ht.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)
  obtain ⟨α,ha,hx,hy,hz,ht⟩ := triple_row (M.Y.induce (P : Set M.Vert)) x y z h g
    (fun e => hn (congrArg Subtype.val e)) all ω
  refine ⟨α,ha, ?_, ?_⟩
  · change (α x : ℤ) = M.demand u - 1
    rw [hx, show M.demand u = 1 from hu]
    decide
  · intro t ht'
    rcases (all t).resolve_left ht' with rfl | rfl
    · change M.demand v ≤ (α y : ℤ)
      rw [show M.demand v = 1 from hv]
      omega
    · change M.demand w ≤ (α z : ℤ)
      rcases hw with hw | ⟨hw,had⟩
      · rw [show M.demand w = 1 from hw]
        omega
      · have := ht had
        rw [show M.demand w = 2 from hw]
        omega

private theorem clique_bound (C : Finset M.Vert) (hc : M.Y.IsClique (C : Set M.Vert)) :
    C.card ≤ 8 :=
  not_isBiplanar_completeGraph_nine.2.2 M.Y (bip_ind D M.isBiplanar_D _) C hc

private theorem clique_edges (G : SimpleGraph V) (C : Finset V) (hc : G.IsClique (C : Set V)) :
    inducedEdges G C = C.card.choose 2 := by
  have he : G.induce (C : Set V) = ⊤ := by
    ext x y
    exact ⟨fun h => h.ne, fun h => hc x.2 y.2 (fun e => h (Subtype.ext e))⟩
  unfold inducedEdges
  rw [he, Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  have eq : Fintype.card (↑C : Set V) = C.card := Fintype.card_coe C
  rw [eq]

private theorem unit_deg {u : M.Vert} (hu : M.IsUnitVert u) :
    (M.Y.neighborFinset u).card + M.load u = 11 := by
  change (deg M.Y u : ℤ) + M.load u - 10 = 1 at hu
  rw [card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  unfold deg at hu
  omega

private theorem edge_mono {u v : M.Vert} (hu : M.IsUnitVert u) (hv : M.IsUnitVert v)
    (h : M.Y.Adj u v) {x : M.Vert} (hx : x ≠ v) (had : M.Y.Adj u x) :
    M.load u ≤ M.load x :=
  (boundary M {u,v} _ (by rw [card_pair h.ne]) (short_edge M hu hv h)).1 x
    (by simp [hx,had.ne.symm]) had

-- A clique carrying these loads leaves room for at most one further vertex.
private theorem heavy_clique (C : Finset M.Vert) (hc : M.Y.IsClique (C : Set M.Vert))
    (h6 : 6 ≤ C.card) (hl : ∀ x ∈ C, 11 ≤ M.load x + C.card) :
    M.verts.card = 9 ∧ C.card = 8 := by
  have h8 := clique_bound M C hc
  have hn := order_lower M
  have hcard : (univ \ C).card = M.verts.card - C.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, size_eq]
  have hf := strict_floor M _ (card_pos.mp (by omega : 0 < (univ \ C).card)) (by omega)
  have ht := complement_eq M C
  rw [clique_edges M.Y C hc, ← Nat.cast_sum] at ht
  have hsum : C.card * (11 - C.card) ≤ ∑ v ∈ C, M.load v := by
    have he : ∑ _ ∈ C, (11 - C.card) = C.card * (11 - C.card) := by simp
    rw [← he]
    exact sum_le_sum fun v hv => Nat.sub_le_iff_le_add.mpr (hl v hv)
  have := upper M
  unfold excessCapK at hf
  generalize C.card = n at *
  interval_cases n <;> norm_num only [Nat.choose] at ht <;> omega

private theorem heavy_end {u v : M.Vert} (hu : M.IsUnitVert u) (hv : M.IsUnitVert v)
    (h : M.Y.Adj u v) (hl : 2 ≤ M.load u) :
    M.verts.card = 9 ∧ M.Y.IsUniversal u ∧
      M.Y.IsClique (↑(insert u ((M.Y.neighborFinset u).erase v)) : Set M.Vert) := by
  let N := M.Y.neighborFinset u
  let C := insert u (N.erase v)
  have hmem (x : M.Vert) : x ∈ N.erase v ↔ x ≠ v ∧ M.Y.Adj u x := by
    simp [N]
  have hmono (x : M.Vert) (hx : x ∈ N.erase v) : M.load u ≤ M.load x :=
    edge_mono M hu hv h ((hmem x).mp hx).1 ((hmem x).mp hx).2
  have hc : M.Y.IsClique (C : Set M.Vert) := by
    rw [show C = insert u (N.erase v) from rfl, coe_insert, isClique_insert]
    refine ⟨?_, fun x hx _ => ((hmem x).mp hx).2⟩
    intro x hx y hy hne
    have hpx := hmono x hx
    have hpy := hmono y hy
    obtain ⟨xv,hx'⟩ := (hmem x).mp hx
    obtain ⟨yv,hy'⟩ := (hmem y).mp hy
    by_contra hn
    have hh := (boundary M {u,v} _ (by rw [card_pair h.ne]) (short_edge M hu hv h)).2.2
      (card_pair h.ne) x y (by simp [xv,hx'.ne.symm]) (by simp [yv,hy'.ne.symm])
      hne hx' hy' hn
    have := upper M
    omega
  have hcard : C.card = N.card := by
    rw [show C = insert u (N.erase v) from rfl, card_insert_of_notMem (by simp [hmem])]
    exact card_erase_add_one ((mem_neighborFinset _ _ _).mpr h)
  have hd : N.card + M.load u = 11 := unit_deg M hu
  have := five M u
  obtain ⟨hn,he⟩ := heavy_clique M C hc (by omega) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · omega
    · have := hmono x hx'
      omega)
  refine ⟨hn, (M.Y.degree_eq_card_sub_one u).mp ?_, hc⟩
  rw [size_eq, ← card_neighborFinset_eq_degree]
  change N.card = _
  omega

-- A heavy endpoint would be universal on nine vertices. Its mate would then
-- also be heavy, completing the eight-vertex clique to a forbidden K₉.
private theorem light_end {u v : M.Vert} (hu : M.IsUnitVert u) (hv : M.IsUnitVert v)
    (h : M.Y.Adj u v) : M.load u ≤ 1 := by
  by_contra! hl
  obtain ⟨hn,hun,hc⟩ := heavy_end M hu hv h hl
  have hdeg := unit_deg M hv
  have hvlt := M.Y.degree_lt_card_verts v
  rw [← card_neighborFinset_eq_degree, size_eq] at hvlt
  have hvun := (heavy_end M hv hu h.symm (by omega)).2.1
  have ht : M.Y.IsClique (↑(univ : Finset M.Vert) : Set M.Vert) := by
    intro x _ y _ hne
    by_cases hx : x = v
    · subst x; exact hvun hne
    by_cases hy : y = v
    · subst y; exact (hvun hne.symm).symm
    have hmem (z : M.Vert) (hz : z ≠ v) :
        z ∈ insert u ((M.Y.neighborFinset u).erase v) := by
      by_cases hzu : z = u
      · exact mem_insert.mpr (Or.inl hzu)
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hz, (mem_neighborFinset _ _ _).mpr
        (hun (Ne.symm hzu))⟩))
    exact hc (hmem x hx) (hmem y hy) hne
  have he := clique_bound M univ ht
  rw [card_univ, size_eq] at he
  omega

private theorem no_triple {u v w : M.Vert} (hu : M.IsUnitVert u) (hv : M.IsUnitVert v)
    (h : M.Y.Adj u v) (g : M.Y.Adj u w) (hn : v ≠ w)
    (hw : M.IsUnitVert w ∨ (M.IsDoubleVert w ∧ M.Y.Adj v w)) : False := by
  have ht : ({u,v,w} : Finset M.Vert).card = 3 := by
    rw [card_insert_of_notMem (by simp [h.ne,g.ne]), card_pair hn]
  have hb := (boundary M {u,v,w} _ (by omega) (short_triple M hu hv h g hn hw)).2.1 (by omega)
  let N := M.Y.neighborFinset u
  let S := (N.erase v).erase w
  have hs : (S : Set M.Vert) = {x | x ∉ ({u,v,w} : Finset M.Vert) ∧ M.Y.Adj u x} := by
    ext x
    simp only [S, N, mem_coe, mem_erase, mem_neighborFinset, Set.mem_ofPred_eq, mem_insert,
      mem_singleton]
    exact ⟨fun ⟨xw,xv,hx⟩ => ⟨by have := hx.ne; grind, hx⟩, fun ⟨hx,ha⟩ =>
      ⟨fun he => hx (.inr (.inr he)), fun he => hx (.inr (.inl he)),ha⟩⟩
  have hc : M.Y.IsClique (↑(insert u S) : Set M.Vert) := by
    rw [coe_insert, hs, isClique_insert]
    exact ⟨hb, fun x hx _ => hx.2⟩
  have h8 := clique_bound M _ hc
  have hv' : v ∈ N := (mem_neighborFinset _ _ _).mpr h
  have hw' : w ∈ N.erase v := mem_erase.mpr ⟨hn.symm, (mem_neighborFinset _ _ _).mpr g⟩
  rw [card_insert_of_notMem (by simp [S,N])] at h8
  unfold S at h8
  rw [card_erase_of_mem hw', card_erase_of_mem hv'] at h8
  have hd : N.card + M.load u = 11 := unit_deg M hu
  have := light_end M hu hv h
  omega

private theorem unit_unique {u v w : M.Vert} (hu : M.IsUnitVert u) (hv : M.IsUnitVert v)
    (hw : M.IsUnitVert w) (h : M.Y.Adj u v) (g : M.Y.Adj u w) : v = w := by
  by_contra hn
  exact no_triple M hu hv h g hn (Or.inl hw)

private theorem unit_neighbor_bound (u : M.Vert) (hu : M.IsUnitVert u) :
    Nat.card {v : M.Vert // M.IsUnitVert v ∧ M.Y.Adj u v} ≤ 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
  exact ⟨fun x y => Subtype.ext (unit_unique M hu x.2.1 y.2.1 x.2.2 y.2.2)⟩

private theorem nonunit_count (u : M.Vert) :
    Nat.card {w : M.Vert // M.IsUnitVert w ∧ M.Y.Adj u w} +
    Nat.card {w : M.Vert // ¬ M.IsUnitVert w ∧ M.Y.Adj u w} =
      (M.Y.neighborFinset u).card := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  have he (p : M.Vert → Prop) [DecidablePred p] :
      (univ.filter (fun w => p w ∧ M.Y.Adj u w)) = (M.Y.neighborFinset u).filter p := by
    ext w
    simp [and_comm]
  rw [he M.IsUnitVert, he (fun w => ¬ M.IsUnitVert w), card_filter_add_card_filter_not]

end

/-- **Theorem: Unit Sites Form a Matching and Isolates.** -/
theorem unit_sites_matching {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    (∀ u : M.Vert, M.IsUnitVert u →
      Nat.card { v : M.Vert // M.IsUnitVert v ∧ M.Y.Adj u v } ≤ 1) ∧
    (∀ u v : M.Vert, M.IsUnitVert u → M.IsUnitVert v → M.Y.Adj u v →
      1 ≤ M.load u → 1 ≤ M.load v →
      (M.load u = 1 ∧ M.load v = 1) ∨
      (M.load u = 3 ∧ M.load v = 3 ∧
        ∀ w : M.Vert, w ≠ u → w ≠ v → ¬ (M.Y.Adj u w ∧ M.Y.Adj v w))) := by
  refine ⟨unit_neighbor_bound M, ?_⟩
  intro u v hu hv h lu lv
  exact Or.inl ⟨le_antisymm (light_end M hu hv h) lu, le_antisymm (light_end M hv hu h.symm) lv⟩

/-- **Theorem: Short-Set Clique Boundary and Exclusion
    of Common Doubles at Unit Edges.** -/
theorem short_clique_boundary {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    (∀ (U : Finset M.Vert) (i : { u : M.Vert // u ∈ U }),
      2 ≤ U.card → HasShortRow M.Y U i 1 M.demand →
      (∀ x : M.Vert, x ∉ U → M.Y.Adj i.1 x → M.load i.1 ≤ M.load x) ∧
      (3 ≤ U.card → M.Y.IsClique { x : M.Vert | x ∉ U ∧ M.Y.Adj i.1 x }) ∧
      (U.card = 2 → ∀ x y : M.Vert, x ∉ U → y ∉ U → x ≠ y →
        M.Y.Adj i.1 x → M.Y.Adj i.1 y → ¬ M.Y.Adj x y →
        (M.load x : ℤ) + (M.load y : ℤ) ≤ M.excess - 9)) ∧
    (∀ u v : M.Vert, M.IsUnitVert u → M.IsUnitVert v → M.Y.Adj u v →
      (∀ w : M.Vert, M.IsDoubleVert w → ¬ (M.Y.Adj u w ∧ M.Y.Adj v w)) ∧
      (M.load u = 1 → ∀ x : M.Vert, x ≠ v → M.Y.Adj u x → 1 ≤ M.load x)) := by
  refine ⟨boundary M, ?_⟩
  intro u v hu hv h
  constructor
  · rintro w hw ⟨g,k⟩
    exact no_triple M hu hv h g k.ne (Or.inr ⟨hw,k⟩)
  · intro hl x hx had
    exact hl ▸ edge_mono M hu hv h hx had

/-- **Theorem: Endpoint Load Bound on Every Unit Edge.** -/
theorem unit_edge_loads_le_one {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    (∀ u v : M.Vert, M.IsUnitVert u → M.IsUnitVert v → M.Y.Adj u v →
      M.load u ≤ 1 ∧ M.load v ≤ 1 ∧
      ∀ z : M.Vert, M.Y.Adj u z → M.Y.Adj v z → M.IsCenterVert z) ∧
    (∀ u : M.Vert, M.IsMatedUnit u →
      9 ≤ Nat.card { w : M.Vert // ¬ M.IsUnitVert w ∧ M.Y.Adj u w }) ∧
    (∀ u : M.Vert, M.IsIsolatedUnit u →
      6 ≤ Nat.card { w : M.Vert // ¬ M.IsUnitVert w ∧ M.Y.Adj u w }) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv h
    refine ⟨light_end M hu hv h, light_end M hv hu h.symm, ?_⟩
    intro z hz hz'
    have hp := (positive M).1 z
    change 3 ≤ M.demand z
    by_contra! hn
    have ht : M.demand z = 1 ∨ M.demand z = 2 := by omega
    exact no_triple M hu hv h hz hz'.ne (ht.imp_right (fun he => ⟨he,hz'⟩))
  · rintro u ⟨hu,v,hv,h⟩
    have hl := light_end M hu hv h
    have hd := unit_deg M hu
    have hc := nonunit_count M u
    have hm := unit_neighbor_bound M u hu
    omega
  · rintro u ⟨hu,hi⟩
    have hl := five M u
    have hd := unit_deg M hu
    have hc := nonunit_count M u
    have he : IsEmpty {w : M.Vert // M.IsUnitVert w ∧ M.Y.Adj u w} :=
      ⟨fun w => hi w.1 w.2.1 w.2.2⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero] at hc
    omega

end EarthMoon

