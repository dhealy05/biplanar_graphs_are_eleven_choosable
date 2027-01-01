import EarthMoon.Polynomial.Base
import EarthMoon.Polynomial.CappedRing
import EarthMoon.Polynomial.Merging
import EarthMoon.Polynomial.LoadedMin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Master Reduction Lemmas M1–M4

Main declarations:
- `EarthMoon.master_charged_restriction_floor`
- `EarthMoon.master_short_token_and_clique_release`
- `EarthMoon.master_nonedge_merger_suppression`
- `EarthMoon.master_symmetric_contact_polynomial`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

section
variable {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph A} {J : SimpleGraph B}

private noncomputable def orient (G : SimpleGraph A) : EdgeOrientation G := by
  have h : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y), he⟩, rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

/-! ### Orientation, coefficient bounds, and changes of vertex type -/
private theorem orientation_zero (ω ω' : EdgeOrientation G) (t : A →₀ ℕ)
    (hz : (graphPolynomial G ω).coeff t = 0) : (graphPolynomial G ω').coeff t = 0 := by
  classical
  let f (w : EdgeOrientation G) (e : G.edgeSet) : MvPolynomial A ℚ :=
    MvPolynomial.X (w.chooseDart e).fst - MvPolynomial.X (w.chooseDart e).snd
  have h (s : Finset G.edgeSet) : s.prod (f ω') = s.prod (f ω) ∨
      s.prod (f ω') = -s.prod (f ω) := by
    induction s using Finset.induction_on with
    | empty => exact Or.inl rfl
    | @insert e s he ih =>
      have heq : (ω'.chooseDart e).edge = (ω.chooseDart e).edge :=
        (ω'.edge_eq e).trans (ω.edge_eq e).symm
      have hf : f ω' e = f ω e ∨ f ω' e = -f ω e := by
        rcases Sym2.eq_iff.mp heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · left; simp [f,h1,h2]
        · right; simp [f,h1,h2]
      simp only [Finset.prod_insert he]
      rcases ih with h | h <;> rcases hf with h' | h' <;> simp [h,h']
  change (Finset.univ.prod (f ω)).coeff t = 0 at hz
  change (Finset.univ.prod (f ω')).coeff t = 0
  rcases h Finset.univ with h | h <;> simp [h,hz]

omit [Fintype A] in
private theorem box_ideal (a : A → ℕ) (p : MvPolynomial A ℚ) :
    p ∈ cappedIdeal a ↔ CapFails a p := by
  let S := Set.range fun i => Finsupp.single i (a i + 1)
  have he : cappedIdeal a = Ideal.span ((fun t => MvPolynomial.monomial t (1 : ℚ)) '' S) := by
    simp only [cappedIdeal,S,← Set.range_comp',MvPolynomial.X_pow_eq_monomial]
  rw [he, MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h t ht
    by_contra hn
    obtain ⟨u,⟨i,rfl⟩,hu⟩ := h t (MvPolynomial.mem_support_iff.mpr hn)
    have hi := hu i
    rw [Finsupp.single_eq_same] at hi
    have := ht i
    omega
  · intro h t ht
    have hn : ¬ ∀ i, t i ≤ a i := fun ha => (MvPolynomial.mem_support_iff.mp ht) (h t ha)
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    refine ⟨_,⟨i,rfl⟩,fun j => ?_⟩
    by_cases hj : j = i
    · subst j; rwa [Finsupp.single_eq_same]
    simp [Finsupp.single_eq_of_ne hj]

private theorem survives_of_not_fails {a : A → ℕ} (h : ¬ GraphCapFails G a) :
    GraphCapSurvivesInt G (fun i => a i) := by
  refine ⟨fun i => Int.natCast_nonneg _, fun ω => ?_⟩
  unfold GraphCapFails CapFails at h
  push Not at h
  obtain ⟨ω', t, ht, hn⟩ := h
  exact ⟨t, fun i => Int.ofNat_le.mpr (ht i), fun hz => hn (orientation_zero ω ω' t hz)⟩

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

private theorem no_edges_survive (h : ∀ x y, ¬ G.Adj x y) {a : A → ℤ}
    (ha : ∀ x, 0 ≤ a x) : GraphCapSurvivesInt G a := by
  classical
  have : IsEmpty G.edgeSet := ⟨by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j => exact h i j he⟩
  exact ⟨ha, fun ω => ⟨0, by simpa, by simp [graphPolynomial]⟩⟩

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
  have hφ := Ideal.mem_comap.mp (hm ((box_ideal _ _).mpr (hf ω)))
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
    have hf := (box_ideal a _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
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

open Polynomial in
private theorem add_one_survival (G : SimpleGraph A) (a : A → ℕ)
    (x : A) (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ x)
    (hd : deg G x ≤ a x)
    (hs : GraphCapSurvivesInt (G.induce W) (fun i => a i.val)) :
    GraphCapSurvivesInt G (fun i => a i) := by
  classical
  apply survives_of_not_fails
  intro hf
  let I := cappedIdeal (fun i : W => a i.val)
  let z := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
  let N := Finset.univ.filter (fun i : W => G.Adj x i.val)
  let ω := orient (G.induce W)
  have hn : gval ω z ≠ 0 := by
    have h := residue_nonzero (G.induce W) (fun i => a i.val) (fun i => a i.val)
      ∅ (by simp) hs ω
    simpa only [Finset.prod_empty,one_mul] using h
  have : Nontrivial (MvPolynomial W ℚ ⧸ I) := ⟨_,_,hn⟩
  have hc : N.card ≤ a x := by
    apply le_trans _ hd
    rw [deg_card]
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      Subtype.val_injective.injOn
  have he := X_pow_dvd_iff.mp (vertex_slice G a x W hw hf ω) N.card (by omega)
  rw [coeff_mul_C, ← natDegree_finsetProd_X_sub_C_eq_card N z,
    (monic_prod_X_sub_C z N).coeff_natDegree, one_mul] at he
  exact hn he

private theorem glue_one {a : A → ℕ} {b : B → ℕ} (x : A)
    (e : J ≃g G.induce ((↑({x} : Finset A) : Set A)ᶜ))
    (he : ∀ w, b w = a (e w).1)
    (hs : GraphCapSurvivesInt J (fun w => b w))
    (hd : deg G x ≤ a x) : GraphCapSurvivesInt G (fun w => a w) := by
  apply add_one_survival G a x ((↑({x} : Finset A) : Set A)ᶜ) (by simp) hd
  exact transport_survival (a := fun w => b w) e (fun w => congrArg Nat.cast (he w)) hs

private theorem extend_survival {a : A → ℕ} {S : Finset A}
    (hs : GraphCapSurvivesInt (G.induce (S : Set A)) (fun w => a w.1))
    (x : A) (hx : x ∉ S) (hd : degIn G S x ≤ a x) [DecidableEq A] :
    GraphCapSurvivesInt (G.induce (↑(insert x S) : Set A)) (fun w => a w.1) := by
  let T := insert x S
  let i : T := ⟨x, Finset.mem_insert_self _ _⟩
  let K := G.induce (T : Set A)
  let R : Set T := (({i} : Finset T) : Set T)ᶜ
  have mem (u : T) : u ∈ R ↔ u.1 ∈ S := by
    change u ∉ ({i} : Finset T) ↔ _
    rw [Finset.mem_singleton, ← Subtype.val_inj]
    change u.val ≠ x ↔ _
    have hu := Finset.mem_insert.mp u.property
    grind
  let e : K.induce R ≃g G.induce (S : Set A) :=
    { toFun := fun u => ⟨u.1.1, (mem _).mp u.2⟩
      invFun := fun u => ⟨⟨u.1, Finset.mem_insert_of_mem u.2⟩, (mem _).mpr u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  apply glue_one (G := K) (a := fun w => a w.1) (b := fun w => a w.1) i e.symm
    (fun _ => rfl) hs
  rw [show deg K i = degIn G S x from ?_]
  · exact hd
  rw [show deg K i = degIn G T x from deg_induced G T i, degIn_card, degIn_card]
  simp [T, Finset.filter_insert]

/-- In a smallest failing set containing the exterior, every retained vertex of the
cascade must exceed its cap internally. This excludes the root and then each of its neighbors. -/
private theorem cascade (G : SimpleGraph A) (a : A → ℕ) (U : Finset A)
    (hf : GraphCapFails G a) (hc : (G.induce (U : Set A)).Connected)
    (hd : ∀ u ∈ U, (deg G u : ℤ) - a u ≤ 1)
    (hr : ∃ r ∈ U, (deg G r : ℤ) - a r ≤ 0) :
    GraphCapFails (G.induce (U : Set A)ᶜ) (fun w => a w.1) := by
  classical
  by_contra h
  let P (S : Finset A) := Uᶜ ⊆ S ∧
    ¬ GraphCapSurvivesInt (G.induce (S : Set A)) (fun w => a w.1)
  have init : P Finset.univ := by
    let e : G.induce (↑(Finset.univ : Finset A) : Set A) ≃g G :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, Finset.mem_univ _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨Finset.subset_univ _, fun hs => incompatible hf
      (transport_survival (a := fun w => a w.1) e (fun _ => rfl) hs)⟩
  obtain ⟨S, hs, hmin⟩ := (Finset.univ.filter P).exists_min_image Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, init⟩⟩
  obtain ⟨hsub, hfail⟩ := (Finset.mem_filter.mp hs).2
  have large (x : A) (hx : x ∈ U) (hxs : x ∈ S) : a x < degIn G (S.erase x) x := by
    by_contra! hle
    have he : Uᶜ ⊆ S.erase x := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun hzx => (Finset.mem_compl.mp hz) (hzx ▸ hx), hsub hz⟩
    have hm := hmin (S.erase x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, by
      intro ht
      have h' := extend_survival ht x (Finset.notMem_erase _ _) hle
      rw [Finset.insert_erase hxs] at h'
      exact hfail h'⟩)
    exact (Finset.card_erase_lt_of_mem hxs).not_ge hm
  obtain ⟨r, hr, hdr⟩ := hr
  have hn : r ∉ S := by
    intro hmem
    have hh := large r hr hmem
    rw [degIn_card] at hh
    rw [deg_card] at hdr
    exact (hh.trans_le (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_univ _)))).not_ge (by omega)
  have allU (x : U) : x.val ∉ S := by
    have path := (reachable_iff_reflTransGen _ _).mp (hc ⟨r,hr⟩ x)
    induction path with
    | refl => exact hn
    | @tail y z _ hyz ih =>
      intro hz
      have hh := large z z.2 hz
      have hh' := hd z z.2
      rw [degIn_card] at hh
      rw [deg_card] at hh'
      have lt : ((S.erase z.val).filter (G.Adj z.val)).card <
          (Finset.univ.filter (G.Adj z.val)).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset_filter _ (Finset.subset_univ _), fun hle => ih ?_⟩
        exact Finset.mem_of_mem_erase (Finset.mem_filter.mp
          (hle (Finset.mem_filter.mpr ⟨Finset.mem_univ y.val, hyz.symm⟩))).1
      omega
  have heq : S = Uᶜ := Finset.Subset.antisymm
    (fun i hi => Finset.mem_compl.mpr (fun hu => allU ⟨i,hu⟩ hi)) hsub
  subst S
  let e : G.induce (U : Set A)ᶜ ≃g G.induce (↑Uᶜ : Set A) :=
    { toFun := fun i => ⟨i.1, Finset.mem_compl.mpr i.2⟩
      invFun := fun i => ⟨i.1, Finset.mem_compl.mp i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact hfail (transport_survival (a := fun w => a w.1) e (fun _ => rfl)
    (survives_of_not_fails h))

/-! ### Potential identities and the minimum-order argument -/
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

section
open MvPolynomial

/-- Reflect each nonzero row in the exponent vector d. -/
private def Reflects (P Q : MvPolynomial A ℚ) (d : A →₀ ℕ) (ε : ℚ) : Prop :=
  ∀ m, P.coeff m ≠ 0 → ∃ n, m + n = d ∧ Q.coeff n = ε * P.coeff m

omit [Fintype A] in
private theorem reflect_mul_X {P : MvPolynomial A ℚ} {d : A →₀ ℕ} {ε : ℚ}
    (h : Reflects P P d ε) (x y : A) :
    Reflects (X x * P) (X y * P) (Finsupp.single x 1 + Finsupp.single y 1 + d) ε := by
  classical
  intro m hm
  rw [coeff_X_mul'] at hm
  split at hm
  next hx =>
    obtain ⟨n,hn,hc⟩ := h _ hm
    have hle : Finsupp.single x 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx))
    have he := tsub_add_cancel_of_le hle
    refine ⟨Finsupp.single y 1 + n, ?_, ?_⟩
    · rw [← hn]
      calc
        _ = ((m - Finsupp.single x 1) + Finsupp.single x 1) +
            (Finsupp.single y 1 + n) := by rw [he]
        _ = _ := by ac_rfl
    rw [coeff_X_mul,coeff_X_mul',ite_eq_left hx,hc]
  exact (hm rfl).elim

omit [Fintype A] in
private theorem reflect_eq {P Q : MvPolynomial A ℚ} {d m n : A →₀ ℕ} {ε : ℚ}
    (h : Reflects P Q d ε) (h' : Reflects Q P d ε) (he : m + n = d) (hε : ε ≠ 0) :
    Q.coeff n = ε * P.coeff m := by
  by_cases hm : P.coeff m = 0
  · rw [hm, mul_zero]
    by_contra hn
    obtain ⟨u,hu,hc⟩ := h' n hn
    have heu : u = m := add_left_cancel (hu.trans ((add_comm n m).trans he).symm)
    exact (mul_ne_zero hε hn) (hc.symm.trans (heu ▸ hm))
  obtain ⟨u,hu,hc⟩ := h m hm
  exact (show u = n from add_left_cancel (hu.trans he.symm)) ▸ hc

omit [Fintype A] in
private theorem reflect_edge {P : MvPolynomial A ℚ} {d : A →₀ ℕ} {ε : ℚ}
    (h : Reflects P P d ε) (hε : ε ≠ 0) (x y : A) :
    Reflects ((X x - X y) * P) ((X x - X y) * P)
      (Finsupp.single x 1 + Finsupp.single y 1 + d) (-ε) := by
  rw [sub_mul]
  have hf := reflect_mul_X h x y
  have hg := reflect_mul_X h y x
  rw [add_comm (Finsupp.single y 1) (Finsupp.single x 1)] at hg
  intro m hm
  have hn : ∃ n, m + n = Finsupp.single x 1 + Finsupp.single y 1 + d := by
    by_cases hx : (X x * P).coeff m = 0
    · have hy : (X y * P).coeff m ≠ 0 := fun hy => hm (by simp [hx,hy])
      obtain ⟨n,he,_⟩ := hg _ hy
      exact ⟨n,he⟩
    obtain ⟨n,he,_⟩ := hf _ hx
    exact ⟨n,he⟩
  obtain ⟨n,he⟩ := hn
  refine ⟨n,he,?_⟩
  simp [reflect_eq hf hg he hε, reflect_eq hg hf he hε]
  ring

private noncomputable def incidentVector (ω : EdgeOrientation G) (e : G.edgeSet) : A →₀ ℕ :=
  Finsupp.single (ω.chooseDart e).fst 1 + Finsupp.single (ω.chooseDart e).snd 1

private theorem total_incident (ω : EdgeOrientation G) (x : A) :
    (∑ e : G.edgeSet, incidentVector ω e) x = deg G x := by
  classical
  have hp (e : G.edgeSet) : incidentVector ω e x = if x ∈ e.val then 1 else 0 := by
    have h : x ∈ e.val ↔ x = (ω.chooseDart e).fst ∨ x = (ω.chooseDart e).snd := by
      rw [← ω.edge_eq e]
      exact Sym2.mem_iff
    have hn := (ω.chooseDart e).fst_ne_snd
    simp only [incidentVector, add_apply, Finsupp.single_apply, h]
    split_ifs <;> grind
  rw [sum_apply]
  simp_rw [hp]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, deg]
  apply Nat.card_congr
  refine Equiv.trans ?_ (G.incidenceSetEquivNeighborSet x)
  exact ⟨fun e => ⟨e.1.1,e.1.2,e.2⟩, fun e => ⟨⟨e.1,e.2.1⟩,e.2.2⟩,
    fun _ => rfl,fun _ => rfl⟩

private theorem reflect_graph (ω : EdgeOrientation G) :
    ∃ ε : ℚ, ε ≠ 0 ∧ Reflects (graphPolynomial G ω) (graphPolynomial G ω)
      (∑ e : G.edgeSet, incidentVector ω e) ε := by
  classical
  let f (e : G.edgeSet) : MvPolynomial A ℚ := X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  suffices ∀ s : Finset G.edgeSet, ∃ ε : ℚ, ε ≠ 0 ∧
      Reflects (s.prod f) (s.prod f) (s.sum (incidentVector ω)) ε from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    refine ⟨1,one_ne_zero,fun m hm => ?_⟩
    have he : m = 0 := by simpa [coeff_one] using hm
    subst m
    exact ⟨0,zero_add _, by simp⟩
  | @insert e s he ih =>
    obtain ⟨ε,hε,h⟩ := ih
    simp only [Finset.prod_insert he, Finset.sum_insert he]
    exact ⟨-ε,neg_ne_zero.mpr hε, reflect_edge h hε _ _⟩

end

private theorem fail_of_nonpay (G : SimpleGraph A) (q : A → ℕ) (hne : Nonempty A)
    (hq : ∀ i, q i ≤ 10)
    (hn : ∀ U, ¬ PaysDemands G U (fun i => (deg G i : ℤ) + q i - 10)) :
    GraphCapFails G (fun i => 10 - q i) := by
  classical
  by_contra hf
  have hs := survives_of_not_fails hf
  let U := (Finset.univ : Finset A)
  let e : G ≃g G.induce (U : Set A) :=
    { toFun := fun i => ⟨i, Finset.mem_univ _⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine hn U ⟨⟨hne.some,Finset.mem_univ _⟩,fun ω => ?_⟩
  obtain ⟨ω',hp⟩ := rename_orientation e ω
  obtain ⟨m,hm,hcoeff⟩ := hs.2 ω'
  obtain ⟨ε,hε,hrev⟩ := reflect_graph ω'
  obtain ⟨n,he,hc⟩ := hrev m hcoeff
  refine ⟨n.mapDomain e,?_,?_⟩
  · rw [← hp,MvPolynomial.coeff_rename_mapDomain e e.injective,hc]
    exact mul_ne_zero hε hcoeff
  intro w
  obtain ⟨i,rfl⟩ := e.surjective w
  rw [Finsupp.mapDomain_apply_of_injective e.injective]
  change (deg G i : ℤ) + q i - 10 ≤ (n i : ℤ)
  have ht : m i + n i = deg G i := by
    rw [← total_incident ω' i,← he,add_apply]
  have ha : m i ≤ 10 - q i := Int.ofNat_le.mp (hm i)
  have := hq i
  omega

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

private theorem parabolic (G : SimpleGraph A) (c : A → ℤ) (hc : ∀ i, 1 ≤ c i)
    (S : Finset A) :
    2 * pot G c S ≥ (S.card : ℤ) * (11 - (S.card : ℤ)) := by
  have hsum : (S.card : ℤ) ≤ ∑ i ∈ S, c i := by
    simpa using (Finset.sum_le_sum (s := S) (f := fun _ => (1 : ℤ)) (g := c)
      (fun i _ => hc i))
  unfold pot
  linarith [twice_edges_le G S]

/-- A smallest set below the floor would inherit the same demands after charging
each lost edge. The potential difference bounds all budgets of that smaller failure. -/
private theorem proper_floor {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (e : G ↪g D) (q : A → ℕ) (c : A → ℤ)
    (hcard : Fintype.card A < M.verts.card)
    (hl : ∀ i, q i + deg G i ≤ deg D (e i))
    (hc : ∀ i, c i = (deg G i : ℤ) + q i - 10) (hp : ∀ i, 1 ≤ c i)
    (hn : ∀ Z, ¬ PaysDemands G Z c) (U : Finset A) (hu : 3 ≤ U.card) :
    12 ≤ pot G c U := by
  classical
  by_contra! hbad
  let P (S : Finset A) := 3 ≤ S.card ∧ pot G c S < 12
  obtain ⟨S, hs, hmin⟩ := (Finset.univ.filter P).exists_min_image Finset.card
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hbad⟩⟩
  obtain ⟨hsize, hsmall⟩ := (Finset.mem_filter.mp hs).2
  let qS (x : A) := q x + deg G x - degIn G S x
  have hdeg (x : A) : degIn G S x ≤ deg G x := by
    rw [degIn_card, deg_card]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have heq (x : A) : c x + 10 - degIn G S x = (qS x : ℤ) := by
    unfold qS
    have := hdeg x
    rw [hc x]
    omega
  have budget (Z : Finset A) (hz : Z ⊆ S) :
      inducedEdges G Z + (∑ x ∈ Z, qS x) ≤ 6 * Z.card + excessCapK Z.card := by
    have hd := diff_pot G c hz
    simp only [heq, ← Nat.cast_sum] at hd
    have hcard' := Finset.card_sdiff_add_card_eq_card hz
    have hpar := parabolic G c hp (S \ Z)
    unfold excessCapK
    by_cases hem : Z.card = 0
    · rw [Finset.card_eq_zero.mp hem, Finset.sum_empty]
      have hz0 := twice_edges_le G ∅
      simp at hz0
      simp; omega
    by_cases h3 : 3 ≤ (S \ Z).card
    · have hbig : 12 ≤ pot G c (S \ Z) := by
        by_contra! hlt
        have := hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, hlt⟩)
        omega
      omega
    have : (S \ Z).card = 0 ∨ (S \ Z).card = 1 ∨ (S \ Z).card = 2 := by omega
    rcases this with h | h | h <;> rw [h] at hpar <;> norm_num at hpar <;> omega
  let g : G.induce (S : Set A) ↪g G := Embedding.induce _
  let q' (x : S) := qS x.1
  have ht (x : S) : q' x ≤ 10 := by
    have h := budget {x.val} (Finset.singleton_subset_iff.mpr x.property)
    simp only [Finset.sum_singleton, Finset.card_singleton, excessCapK] at h
    unfold q'
    omega
  have hs' : Fintype.card S < M.verts.card := by
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt (Finset.card_le_univ _) hcard
  apply minimal_budget M (g.trans e) q' hs' ht
  · intro i
    change qS i.val + deg (G.induce (S : Set A)) i ≤ deg D (e i.val)
    rw [deg_induced]
    exact (Nat.sub_add_cancel (by have := hdeg i; omega)).le.trans (hl i)
  · intro Z
    have h := budget (Z.map g.toEmbedding) (by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact j.2)
    rw [map_edges, Finset.sum_map, Finset.card_map] at h
    exact h
  · apply fail_of_nonpay _ q' (by
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      exact ⟨⟨x,hx⟩⟩) ht
    intro Z hZ
    refine hn _ (map_pay g (S := Z) ?_)
    have hfun : (fun i => c (g i)) =
        (fun i : S => (deg (G.induce (S : Set A)) i : ℤ) + q' i - 10) := by
      funext i
      change c i.val = _
      rw [deg_induced]
      unfold q'
      have := heq i
      omega
    rwa [hfun]

private theorem one_edges (G : SimpleGraph A) (x : A) : inducedEdges G {x} = 0 := by
  have he := twice_edges_le G {x}
  norm_num at he
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}

private theorem res_floor (R : ProperChargedRestriction M) (S : Finset R.FVert)
    (h : 3 ≤ S.card) : 12 ≤ R.piPot S := by
  let e : R.F ↪g D := (Embedding.induce (R.fVerts : Set M.Vert)).trans
    (Embedding.induce (M.verts : Set V))
  exact proper_floor M e R.charge R.cDemand ((Fintype.card_coe _).trans_lt R.proper)
    R.charge_le_deg_loss (fun _ => rfl) R.pos_demands R.nonpaying S h

private theorem res_univ (R : ProperChargedRestriction M) :
    R.piPot Finset.univ = R.H := by
  have h := pot_univ R.F R.charge
  rw [show Fintype.card R.FVert = R.fVerts.card from Fintype.card_coe _] at h
  exact h

private theorem res_diff (R : ProperChargedRestriction M) (S : Finset R.FVert) :
    R.H - R.piPot (Finset.univ \ S) =
      inducedEdges R.F S + (∑ i ∈ S, (R.charge i : ℤ)) - 6 * (S.card : ℤ) := by
  rw [← res_univ]
  have h := diff_pot R.F R.cDemand (Finset.subset_univ S)
  have he (i) : R.cDemand i + 10 - (degIn R.F Finset.univ i : ℤ) = R.charge i := by
    rw [degIn_univ, ProperChargedRestriction.cDemand]
    omega
  simp only [he] at h
  exact h

private theorem charge_identity (R : ProperChargedRestriction M) (hn : 4 ≤ R.fVerts.card)
    (i : R.FVert) :
    (R.charge i : ℤ) = R.H + 6 - R.piPot (Finset.univ.erase i) ∧
    (R.charge i : ℤ) ≤ R.H - 6 := by
  have hs : 3 ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      show Fintype.card R.FVert = R.fVerts.card from Fintype.card_coe _]
    omega
  have he := res_diff R {i}
  rw [Finset.sdiff_singleton_eq_erase, one_edges, Finset.sum_singleton,
    Finset.card_singleton] at he
  have := res_floor R _ hs
  omega

/-- Nonpayment implies failure precisely when the restriction has a vertex.
The potential estimates also hold for the empty restriction. -/
private theorem restriction_conclusions (R : ProperChargedRestriction M) :
    (GraphCapFails R.F (fun v => 10 - R.charge v) ↔ R.fVerts.Nonempty) ∧
    (∀ A : Finset R.FVert,
      (A.card = 1 → 5 ≤ R.piPot A) ∧
      (A.card = 2 → 9 ≤ R.piPot A) ∧
      (3 ≤ A.card → 12 ≤ R.piPot A) ∧
      (2 * R.piPot A ≥ (A.card : ℤ) * (11 - (A.card : ℤ)))) ∧
    (4 ≤ R.fVerts.card → ∀ i : R.FVert,
      (R.charge i : ℤ) = R.H + 6 - R.piPot (Finset.univ.erase i) ∧
      (R.charge i : ℤ) ≤ R.H - 6) := by
  have hpar (S : Finset R.FVert) :
      2 * R.piPot S ≥ (S.card : ℤ) * (11 - (S.card : ℤ)) :=
    parabolic R.F R.cDemand R.pos_demands S
  refine ⟨⟨?_, ?_⟩, fun A => ⟨?_, ?_, res_floor R A, hpar A⟩, charge_identity R⟩
  · intro hf
    by_contra hn
    exact incompatible hf (no_edges_survive
      (fun i _ => (hn ⟨i.val,i.property⟩).elim) (fun _ => Int.natCast_nonneg _))
  · rintro ⟨v,hv⟩
    exact fail_of_nonpay R.F R.charge ⟨⟨v,hv⟩⟩ R.charge_le_ten R.nonpaying
  all_goals
    intro ha
    have := hpar A
    rw [ha] at this
    norm_num at this
    omega

end

/-- The empty restriction meets all the fields of `ProperChargedRestriction`.
Its graph polynomial is the empty product, so the cap-failure clause of M1
requires a nonemptiness premise. This witness is self-contained. -/
private theorem empty_restriction_witness {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    ∃ R : ProperChargedRestriction M, R.fVerts = ∅ ∧
      ¬ GraphCapFails R.F (fun i => 10 - R.charge i) := by
  have hpos : 0 < M.verts.card := by
    by_contra! h
    have hn (i : M.Vert) : False :=
      (Finset.card_pos.mpr ⟨i.val,i.property⟩).not_ge h
    exact incompatible M.fails_loaded_caps
      (no_edges_survive (fun i _ => (hn i).elim) (fun _ => Int.natCast_nonneg _))
  let R : ProperChargedRestriction M := {
    fVerts := ∅
    proper := hpos
    charge := fun _ => 0
    charge_le_ten := fun _ => by decide
    charge_le_deg_loss := fun i => (Finset.notMem_empty i.val i.property).elim
    pos_demands := fun i => (Finset.notMem_empty i.val i.property).elim
    nonpaying := fun _ hp => by
      obtain ⟨i,_⟩ := hp.1
      exact Finset.notMem_empty i.val i.property }
  refine ⟨R,rfl,fun hf => incompatible hf ?_⟩
  exact no_edges_survive (fun i _ => (Finset.notMem_empty i.val i.property).elim)
    (fun _ => Int.natCast_nonneg _)

/-- Given the existence part of the loaded minimum theorem, the unconditional
failure clause alone is equivalent to cap-ten survival for the ambient graph. -/
private theorem restriction_failure_iff_survival {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hmin : IsBiplanar G → GraphCapFails G (fun _ => 10) → Nonempty (LoadedMinFailure G)) :
    (∀ (N : LoadedMinFailure G) (S : ProperChargedRestriction N),
      GraphCapFails S.F (fun i => 10 - S.charge i)) ↔
    (∀ ω : EdgeOrientation G, IsBiplanar G →
      ∃ α : V →₀ ℕ, (∀ i, α i ≤ 10) ∧ (graphPolynomial G ω).coeff α ≠ 0) := by
  constructor
  · intro hall ω hb
    by_contra! h
    have hfail : GraphCapFails G (fun _ => 10) :=
      fun η t ht => orientation_zero ω η t (h t ht)
    obtain ⟨N⟩ := hmin hb hfail
    obtain ⟨S, _, hn⟩ := empty_restriction_witness N
    exact hn (hall N S)
  · intro h N
    obtain ⟨t, ht, hn⟩ := h (orient G) N.isBiplanar_D
    exact (hn (N.capTenFail_D _ t ht)).elim

/-- **Lemma: Master Lemma M1 — Charged Restrictions, Cascade Release,
    and the $(5, 9, 12)$ Potential Floor.** -/
theorem master_charged_restriction_floor {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    -- (1) Full-degree cascade release for a connected <=1-demand vertex set with a <=0-demand root:
    (∀ (F : Finset M.Vert) (a : { v : M.Vert // v ∈ F } → ℕ)
       (U₀ : Finset { v : M.Vert // v ∈ F }),
      GraphCapFails (M.Y.induce (F : Set M.Vert)) a →
      U₀.Nonempty →
      ((M.Y.induce (F : Set M.Vert)).induce (U₀ : Set _)).Connected →
      (∀ u ∈ U₀, (deg (M.Y.induce (F : Set M.Vert)) u : ℤ) - (a u : ℤ) ≤ 1) →
      (∃ u₀ ∈ U₀, (deg (M.Y.induce (F : Set M.Vert)) u₀ : ℤ) - (a u₀ : ℤ) ≤ 0) →
      GraphCapFails
        ((M.Y.induce (F : Set M.Vert)).induce ((U₀ : Set _)ᶜ))
        (fun w => a w.1)) ∧
    -- (2) (5, 9, 12) potential floor, parabolic clique bound, and charge ceiling on R:
    (∀ (R : ProperChargedRestriction M),
      (R.fVerts.Nonempty → GraphCapFails R.F (fun v => 10 - R.charge v)) ∧
      (∀ A : Finset R.FVert,
        (A.card = 1 → 5 ≤ R.piPot A) ∧
        (A.card = 2 → 9 ≤ R.piPot A) ∧
        (3 ≤ A.card → 12 ≤ R.piPot A) ∧
        (2 * R.piPot A ≥ (A.card : ℤ) * (11 - (A.card : ℤ)))) ∧
      (4 ≤ R.fVerts.card → ∀ i : R.FVert,
        (R.charge i : ℤ) = R.H + 6 - R.piPot (by classical exact Finset.univ.erase i) ∧
        (R.charge i : ℤ) ≤ R.H - 6)) := by
  classical
  constructor
  · intro F a U hf _ hconn hd hr
    have h := cascade (M.Y.induce (F : Set M.Vert)) a U hf hconn hd hr
    convert! h using 1
  intro R
  obtain ⟨hf, hrest⟩ := restriction_conclusions R
  exact ⟨fun hne => hf.mpr hne, hrest⟩

/-! ### Clique omissions and charged restrictions -/

section
variable {A : Type*} [Fintype A]

private noncomputable def asMulti (G : SimpleGraph A) : MultiGraph A where
  mult x y := if G.Adj x y then 1 else 0
  symm x y := by rw [adj_comm]
  loopless x := by simp

private theorem oriented_product (G : SimpleGraph A) (r : A → A → Prop)
    (hr : ∀ i j, i ≠ j → (r i j ↔ ¬ r j i)) :
    ∃ ω : EdgeOrientation G, graphPolynomial G ω =
      ∏ p : {q : A × A // q.1 ≠ q.2 ∧ r q.1 q.2},
        (MvPolynomial.X p.1.1 - MvPolynomial.X p.1.2) ^ (asMulti G).mult p.1.1 p.1.2 := by
  classical
  have pick (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val ∧ r d.fst d.snd := by
    let d := (orient G).chooseDart e
    have hd : d.edge = e.val := (orient G).edge_eq e
    by_cases he : r d.fst d.snd
    · exact ⟨d, hd, he⟩
    exact ⟨d.symm, d.edge_symm.trans hd, (hr _ _ d.fst_ne_snd.symm).mpr he⟩
  let ω : EdgeOrientation G := ⟨fun e => (pick e).choose, fun e => (pick e).choose_spec.1⟩
  let P := {q : A × A // q.1 ≠ q.2 ∧ r q.1 q.2}
  let f (e : G.edgeSet) : P :=
    ⟨(ω.chooseDart e).toProd, (ω.chooseDart e).fst_ne_snd, (pick e).choose_spec.2⟩
  have hf (e : G.edgeSet) : s((f e).1.1, (f e).1.2) = e.1 := ω.edge_eq e
  have hmem (e : G.edgeSet) : G.Adj (f e).1.1 (f e).1.2 := (ω.chooseDart e).adj
  refine ⟨ω, ?_⟩
  unfold graphPolynomial
  let T := Finset.univ.filter (fun p : P => G.Adj p.1.1 p.1.2)
  rw [← Finset.prod_subset (Finset.subset_univ T) (by
    intro p _ hp
    have h : ¬ G.Adj p.1.1 p.1.2 := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [asMulti, h])]
  apply Finset.prod_bij (fun e _ => f e)
  · exact fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem e⟩
  · intro e _ e' _ h
    apply Subtype.ext
    rw [← hf, ← hf, h]
  · intro p hp
    let e : G.edgeSet := ⟨s(p.1.1,p.1.2), (Finset.mem_filter.mp hp).2⟩
    refine ⟨e, Finset.mem_univ _, ?_⟩
    have he : s((f e).1.1, (f e).1.2) = s(p.1.1,p.1.2) := hf e
    rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · have h := (f e).2.2
      rw [h1,h2] at h
      exact ((hr _ _ p.2.1).mp p.2.2 h).elim
  · intro e _
    simp only [asMulti, hmem e, ↓reduceIte, pow_one]
    rfl

private theorem multi_of_fails {G : SimpleGraph A} {a : A → ℕ} (hf : GraphCapFails G a) :
    multiGraphCapFails (asMulti G) (fun i => a i) := by
  intro r hr
  obtain ⟨ω, hw⟩ := oriented_product G r hr
  rw [← hw]
  exact Or.inr fun t ht => hf ω t fun i => Int.ofNat_le.mp (ht i)

private theorem fails_of_multi {G : SimpleGraph A} {a : A → ℤ}
    (hf : multiGraphCapFails (asMulti G) a) : GraphCapFailsInt G a := by
  let f := Fintype.equivFin A
  let r (x y : A) := f x < f y
  have hr (x y : A) (h : x ≠ y) : r x y ↔ ¬ r y x := by
    unfold r
    rw [not_lt]
    exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' (f.injective.ne h)⟩
  obtain ⟨ω, hw⟩ := oriented_product G r hr
  have h := hf r hr
  rw [← hw] at h
  intro ω'
  rcases h with hn | hh
  · exact Or.inl hn
  · exact Or.inr fun t ht => orientation_zero ω ω' t (hh t ht)

private theorem clique_delete (G : SimpleGraph A) (a : A → ℕ) (v : A) (S : Finset A)
    (hf : GraphCapFails G a) (hv : v ∉ S) (hc : G.IsClique (S : Set A))
    (hs : ∀ i ∈ S, G.Adj v i ∧ a i < a v) :
    GraphCapFailsInt (G.induce {w | w ≠ v})
      (fun w => (a w.1 : ℤ) - if G.Adj v w.1 ∧ w.1 ∉ S then 1 else 0) := by
  classical
  have h := clique_merge_and_cyclic_omissions.2.1 (asMulti G) a v S
    (multi_of_fails hf) hv (by
      intro i hi j hj hij
      simp [asMulti, hc hi hj hij]) (Or.inr (by
        intro i hi
        exact ⟨(hs i hi).2, by simp [asMulti, (hs i hi).1]⟩))
  apply fails_of_multi
  have hq : (fun w : {w : A // w ≠ v} => (a w.1 : ℤ) -
      if G.Adj v w.1 ∧ w.1 ∉ S then 1 else 0) =
      (fun w => (a w.1 : ℤ) - if w.1 ∈ S then (((asMulti G).mult v w.1 - 1 : ℕ) : ℤ)
        else ((asMulti G).mult v w.1 : ℤ)) := by
    funext w
    by_cases hw : w.1 ∈ S <;> by_cases ha : G.Adj v w.1 <;> simp [hw, ha, asMulti]
  exact (congrArg (multiGraphCapFails (asMulti (G.induce {w | w ≠ v}))) hq).mpr h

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

private theorem release [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ)
    (S : Finset A) (x : A) (hx : x ∈ S)
    (hf : GraphCapFails (G.induce (S : Set A)) (fun w => a w.1))
    (hd : degIn G S x ≤ a x) :
    GraphCapFails (G.induce (↑(S.erase x) : Set A)) (fun w => a w.1) := by
  by_contra hn
  have ht : degIn G (S.erase x) x ≤ a x := by
    rw [degIn_card] at hd ⊢
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans hd
  have h := extend_survival (G := G) (S := S.erase x) (a := a)
    (survives_of_not_fails hn) x (Finset.notMem_erase _ _) ht
  rw [Finset.insert_erase hx] at h
  exact incompatible hf h

/-- Merge the nonedge, suppress spokes to the clique K, and delete the merged vertex.
The doubled-spoke rule allows the additional omissions in L. -/
private theorem merge_delete [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ)
    (r s : A) (K L : Finset A) (hf : GraphCapFails G a) (hne : r ≠ s) (hna : ¬ G.Adj r s)
    (hk : G.IsClique (K : Set A)) (hl : G.IsClique (L : Set A))
    (hks : ∀ i ∈ K, G.Adj r i ∧ G.Adj s i)
    (hls : ∀ i ∈ L, i ∉ K ∧ G.Adj r i ∧ G.Adj s i)
    (hm : max (max (a r) (a s)) (K.sup a) ≤ a r + a s)
    (hml : ∀ i ∈ L, a i ≤ a r + a s - max (max (a r) (a s)) (K.sup a))
    (b : A → ℕ) (hb : ∀ i, i ≠ r → i ≠ s →
      (b i : ℤ) = (a i : ℤ) - (if G.Adj r i then 1 else 0) -
        (if G.Adj s i then 1 else 0) + (if i ∈ K then 1 else 0) + (if i ∈ L then 1 else 0)) :
    GraphCapFails (G.induce (↑(Finset.univ \ {r,s}) : Set A)) (fun w => b w.1) := by
  classical
  have hr : r ∉ K := fun h => (hks _ h).1.ne rfl
  have hs : s ∉ K := fun h => (hks _ h).2.ne rfl
  have h := clique_merge_and_cyclic_omissions.1 (asMulti G) a r s K
    (multi_of_fails hf) hne (by simp [asMulti, hna]) hr hs
      (by intro i hi; simp [asMulti, (hks i hi).1, (hks i hi).2]) hm
  dsimp only at h
  let B := {i : A // i ≠ r}
  let z : B := ⟨s,hne.symm⟩
  let m := a r + a s - max (max (a r) (a s)) (K.sup a)
  let a' (i : B) := if i.val = s then m else a i.val
  let L' := Finset.univ.filter fun i : B => i.val ∈ L
  have hL (i : B) : i ∈ L' ↔ i.val ∈ L := by simp [L']
  generalize hg : (MultiGraph.mk _ _ _ : MultiGraph B) = G' at h
  have hrest (i j : B) (hi : i.1 ≠ s) (hj : j.1 ≠ s) :
      G'.mult i j = (asMulti G).mult i.1 j.1 := by
    rw [← hg]
    by_cases hij : i = j
    · subst j
      simp [asMulti]
    have hne' : i.1 ≠ j.1 := fun he => hij (Subtype.ext he)
    by_cases hh : i.1 ∈ K ∧ j.1 ∈ K
    · simp [hij, hi, hj, hh, asMulti, hk hh.1 hh.2 hne']
    simp [hij, hi, hj, hh]
  have hspoke (i : B) (hi : i.1 ≠ s) : G'.mult z i =
      ((asMulti G).mult r i.1 + (asMulti G).mult s i.1 - if i.1 ∈ K then 1 else 0) := by
    have hzi : z ≠ i := fun he => hi (congrArg Subtype.val he.symm)
    rw [← hg]
    by_cases hn : i.val ∈ K <;> simp [hzi, show z.val = s from rfl, hn]
  have hf' : multiGraphCapFails G' (fun i => (a' i : ℤ)) := by
    simpa only [a', Nat.cast_ite, m] using h
  have hom := clique_merge_and_cyclic_omissions.2.1 G' a' z L' hf' (by
    intro hz
    exact (hls _ ((hL z).mp hz)).2.2.ne rfl) (by
      intro i hi j hj hij
      have hii := (hL i).mp hi
      have hjj := (hL j).mp hj
      rw [hrest i j (hls _ hii).2.2.ne' (hls _ hjj).2.2.ne']
      simp [asMulti, hl hii hjj (fun he => hij (Subtype.ext he))]) (Or.inl (by
        intro i hi
        have hii := (hL i).mp hi
        obtain ⟨hn,hr',hs'⟩ := hls _ hii
        rw [hspoke i hs'.ne']
        simp [asMulti, hn, hr', hs', a', hs'.ne', show z.val = s from rfl]
        exact hml _ hii))
  let C := {i : B // i ≠ z}
  have hneS (i : C) : i.val.val ≠ s := fun he => i.2 (Subtype.ext he)
  let J := G.comap (fun i : C => i.val.val)
  have hh : multiGraphCapFails (asMulti J) (fun i : C =>
      (a' i.1 : ℤ) - if i.1 ∈ L' then ((G'.mult z i.1 - 1 : ℕ) : ℤ)
        else (G'.mult z i.1 : ℤ)) := by
    have he : asMulti J = (⟨fun u w : C => G'.mult u.1 w.1,
        fun _ _ => G'.symm _ _, fun _ => G'.loopless _⟩ : MultiGraph C) := by
      unfold asMulti
      congr 1
      funext i j
      exact (hrest _ _ (hneS i) (hneS j)).symm
    rw [he]
    exact hom
  let S := Finset.univ \ {r,s}
  have hS (i : A) : i ∈ S ↔ i ≠ r ∧ i ≠ s := by simp [S]
  let e : J ≃g G.induce (S : Set A) :=
    { toFun := fun i => ⟨i.val.val, (hS _).mpr ⟨i.val.2, hneS i⟩⟩
      invFun := fun i => ⟨⟨i.val, ((hS _).mp i.2).1⟩, fun he =>
        ((hS _).mp i.2).2 (congrArg Subtype.val he)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine transfer_failure e ?_ (fails_of_multi hh)
  intro i
  have hi := hneS i
  change _ = (b i.val.val : ℤ)
  rw [hb _ i.val.2 hi, hspoke _ hi]
  have hk' := hks i.val.val
  have hl' := hls i.val.val
  simp only [hL, a', hi, ↓reduceIte, asMulti]
  split_ifs <;> first | omega | grind

variable {V : Type*} [Fintype V] {D : SimpleGraph V}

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

/-- S remains after deleting the marks, and T remains after the cascade. The bounds
on S ensure that every proper subset of T has an admissible inherited load. -/
private theorem charged_part (M : LoadedMinFailure D) (S T : Finset M.Vert)
    (q : M.Vert → ℕ) (hs : S.card < M.verts.card) (ht : T ⊆ S)
    (hb : (T.card + 2 ≤ S.card ∧ M.potential S ≤ 23) ∨
          (T.card + 1 ≤ S.card ∧ M.potential S ≤ 17))
    (hq : ∀ i ∈ T, q i ≤ 9 ∧ q i + degIn M.Y S i ≤ M.load i + deg M.Y i)
    (hf : GraphCapFails (M.Y.induce (T : Set M.Vert)) (fun i => 10 - q i.val)) :
    ∃ R : ProperChargedRestriction M, R.fVerts = T ∧ (∀ i, R.charge i = q i.val) ∧
      R.H = inducedEdges M.Y T + (∑ i ∈ T, (q i : ℤ)) - 6 * (T.card : ℤ) := by
  classical
  let G := M.Y.induce (T : Set M.Vert)
  let a (i : T) := 10 - q i.val
  let e : G ↪g M.Y := Embedding.induce _
  let d : M.Y ↪g D := Embedding.induce _
  have hcard : T.card < M.verts.card := (Finset.card_le_card ht).trans_lt hs
  have hl (i : T) : q i.val + deg G i ≤ deg D i.val.val := by
    have hle : deg G i ≤ degIn M.Y S i := by
      rw [show deg G i = degIn M.Y T i.val from deg_induced _ _ _, degIn_card, degIn_card]
      exact Finset.card_le_card (Finset.filter_subset_filter _ ht)
    have := (hq _ i.property).2
    have hd : M.load i.val + deg M.Y i.val ≤ deg D i.val.val := M.load_le_deg_loss i.val
    omega
  have budget (Z : Finset M.Vert) (hz : Z ⊆ T) (hz' : Z.card < T.card) :
      inducedEdges M.Y Z + (∑ i ∈ Z, q i) ≤ 6 * Z.card + excessCapK Z.card := by
    by_cases hsmall : Z.card < 3
    · exact small_budget _ _ _ (fun i hi => (hq i (hz hi)).1) hsmall
    have he := diff_pot M.Y M.demand (hz.trans ht)
    have hle : (∑ i ∈ Z, (q i : ℤ)) ≤
        ∑ i ∈ Z, (M.demand i + 10 - (degIn M.Y S i : ℤ)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      unfold LoadedMinFailure.demand
      have := (hq _ (hz hi)).2
      omega
    have hc := Finset.card_sdiff_add_card_eq_card (hz.trans ht)
    have hpos : 0 < (S \ Z).card := by omega
    have hp := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
    have hfl := hp.2.2.2.2.2.2.1 _ (Finset.card_pos.mp hpos) (by omega)
    change M.potential S - M.potential (S \ Z) = _ at he
    rw [← Nat.cast_sum] at hle
    unfold excessCapK at *
    omega
  have surv (Z : Finset T) (hz : Z.card < Fintype.card T) :
      GraphCapSurvivesInt (G.induce (Z : Set T)) (fun i => a i.val) := by
    let g : G.induce (Z : Set T) ↪g G := Embedding.induce _
    rw [Fintype.card_coe] at hz
    apply survives_of_not_fails
    apply minimal_budget M (g.trans (e.trans d)) (fun i => q i.val.val)
    · exact (Fintype.card_coe Z).trans_lt (hz.trans hcard)
    · intro i
      exact ((hq _ i.val.property).1).trans (by decide)
    · intro i
      have hle : deg (G.induce (Z : Set T)) i ≤ deg G i.val := by
        rw [deg_induced, degIn_card, deg_card]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      exact (Nat.add_le_add_left hle _).trans (hl _)
    · intro W
      have hw := budget ((W.map g.toEmbedding).map e.toEmbedding) (by
        intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        exact j.2) (by
          rw [Finset.card_map, Finset.card_map]
          exact (Finset.card_le_univ W).trans_lt ((Fintype.card_coe Z).trans_lt hz))
      rw [map_edges, map_edges, Finset.sum_map, Finset.sum_map, Finset.card_map,
        Finset.card_map] at hw
      exact hw
  obtain ⟨hp, hn⟩ := (reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hf, surv⟩
  have he : (fun i : T => (deg G i : ℤ) - a i) =
      fun i : T => (deg G i : ℤ) + q i.val - 10 := by
    funext i
    unfold a
    have := (hq _ i.2).1
    omega
  change ∀ U : Finset T, ¬ PaysDemands G U (fun i : T => (deg G i : ℤ) - a i) at hn
  rw [he] at hn
  let R : ProperChargedRestriction M := {
    fVerts := T
    proper := hcard
    charge := fun i => q i.val
    charge_le_ten := fun i => ((hq _ i.2).1).trans (by decide)
    charge_le_deg_loss := hl
    pos_demands := fun i => by
      have h := congrFun he i
      exact (hp i).trans_eq h
    nonpaying := hn }
  refine ⟨R, rfl, fun _ => rfl, ?_⟩
  rw [Finset.sum_subtype T (p := fun i => i ∈ T) (fun _ => Iff.rfl)]
  rfl

private theorem floor_full {M : LoadedMinFailure D} (R : ProperChargedRestriction M)
    (h : 3 ≤ R.fVerts.card) : 12 ≤ R.H := by
  rw [← res_univ]
  apply res_floor
  rw [Finset.card_univ, show Fintype.card R.FVert = R.fVerts.card from Fintype.card_coe _]
  exact h

private theorem marked_part (M : LoadedMinFailure D) (S T U E : Finset M.Vert)
    (q : M.Vert → ℕ) (hs : S.card < M.verts.card) (ht : T ⊆ S) (hu : S \ T = U)
    (ht3 : 3 ≤ T.card) (he : E ⊆ T)
    (hb : (T.card + 2 ≤ S.card ∧ M.potential S ≤ 23) ∨
          (T.card + 1 ≤ S.card ∧ M.potential S ≤ 17))
    (hq : ∀ i ∈ T, q i ≤ 9 ∧
      q i + degIn M.Y S i + (if i ∈ E then 1 else 0) = M.load i + deg M.Y i)
    (hf : GraphCapFails (M.Y.induce (T : Set M.Vert)) (fun i => 10 - q i.val)) :
    ∃ R : ProperChargedRestriction M, R.fVerts = T ∧ (∀ i, R.charge i = q i.val) ∧
      12 ≤ R.H ∧ R.H = M.potential S - M.potential U - (E.card : ℤ) ∧
      ∀ i : R.FVert, R.cDemand i = M.demand i.val - degIn M.Y U i.val -
        (if i.val ∈ E then 1 else 0) := by
  classical
  obtain ⟨R,hr,hch,hH⟩ := charged_part M S T q hs ht hb (by
    intro i hi
    have hh := hq i hi
    exact ⟨hh.1, by omega⟩) hf
  subst T
  refine ⟨R, rfl, hch, floor_full R ht3, ?_, ?_⟩
  · have hd := diff_pot M.Y M.demand ht
    rw [hu] at hd
    change M.potential S - M.potential U = _ at hd
    have hsum : ∑ i ∈ R.fVerts, (M.demand i + 10 - (degIn M.Y S i : ℤ)) =
        (∑ i ∈ R.fVerts, (q i : ℤ)) + (E.card : ℤ) := by
      have hi : ∑ i ∈ R.fVerts, (if i ∈ E then (1 : ℤ) else 0) = (E.card : ℤ) := by
        rw [← Finset.sum_filter, show R.fVerts.filter (· ∈ E) = E by
          ext; simp; grind]
        simp
      rw [← hi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := (hq i hi).2
      unfold LoadedMinFailure.demand
      split_ifs at * <;> omega
    rw [hsum] at hd
    omega
  · intro i
    have hd := degIn_sdiff M.Y ht i.val
    rw [hu] at hd
    have := (hq i.val i.2).2
    change (deg (M.Y.induce (R.fVerts : Set M.Vert)) i : ℤ) + R.charge i - 10 = _
    rw [deg_induced, hch]
    unfold LoadedMinFailure.demand
    split_ifs at * <;> omega

private theorem pair_deg [DecidableEq A] (G : SimpleGraph A) {x y : A} (h : x ≠ y) (i : A) :
    degIn G {x,y} i = (if G.Adj x i then 1 else 0) + (if G.Adj y i then 1 else 0) := by
  rw [degIn_card]
  by_cases hx : G.Adj x i <;> by_cases hy : G.Adj y i <;>
    simp [Finset.filter_insert, Finset.filter_singleton, G.adj_comm i x, G.adj_comm i y, hx, hy, h]

private theorem pair_edges [DecidableEq A] (G : SimpleGraph A) {x y : A} (h : x ≠ y) :
    inducedEdges G {x,y} = if G.Adj x y then 1 else 0 := by
  have he := sum_degIn G {x,y}
  rw [Finset.sum_insert (by simpa using h), Finset.sum_singleton, pair_deg G h,
    pair_deg G h] at he
  by_cases ha : G.Adj x y <;> simp [ha, G.adj_comm y x] at he ⊢ <;> omega

private theorem one_deg (G : SimpleGraph A) (x i : A) :
    degIn G {x} i = if G.Adj x i then 1 else 0 := by
  rw [degIn_card]
  by_cases h : G.Adj x i <;> simp [Finset.filter_singleton, G.adj_comm i x, h]

private theorem marked_pot (M : LoadedMinFailure D) (B : Finset M.Vert) :
    M.potential (Finset.univ \ B) =
      M.excess + 6 * (B.card : ℤ) - inducedEdges M.Y B - ∑ i ∈ B, (M.load i : ℤ) := by
  have h := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have he := h.2.2.2.2.2.2.2 B
  omega

private theorem transfer_one [DecidableEq A] (G : SimpleGraph A) (y : A) (a : A → ℤ)
    (b : A → ℕ) (he : ∀ i, a i = (b i : ℤ))
    (hf : GraphCapFailsInt (G.induce {i | i ≠ y}) (fun i => a i.val)) :
    GraphCapFails (G.induce (↑(Finset.univ \ {y}) : Set A)) (fun i => b i.val) := by
  let S := Finset.univ \ {y}
  have hs (i) : i ∈ S ↔ i ≠ y := by simp [S]
  let e : G.induce {i | i ≠ y} ≃g G.induce (S : Set A) :=
    { toFun := fun i => ⟨i.val, (hs _).mpr i.2⟩
      invFun := fun i => ⟨i.val, (hs _).mp i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact transfer_failure e (fun i => he i.val) hf

set_option maxHeartbeats 500000 in
private theorem lower_part (M : LoadedMinFailure D) (x y : M.Vert) (hx : M.IsUnitVert x)
    (hxy : M.Y.Adj x y) (hl : M.load y < M.load x)
    (E : Finset M.Vert) (he : ∀ i ∈ E, i ≠ x ∧ M.Y.Adj y i ∧ M.load y < M.load i)
    (hk : M.Y.IsClique (↑(insert x E) : Set M.Vert)) :
    ∃ R : ProperChargedRestriction M, 12 ≤ R.H ∧
      R.H = M.excess + 1 - M.load y - (E.card : ℤ) ∧
      (∀ u, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y) ∧
      ∀ i : R.FVert, R.charge i = M.load i.val +
        (if M.Y.Adj y i.val ∧ i.val ∉ E then 1 else 0) := by
  classical
  have hp := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have hq (i : M.Vert) : M.load i ≤ 5 := (hp.2.2.2.1 i).2.2
  let S := Finset.univ \ {y}
  let T := S.erase x
  have hs (i : M.Vert) : i ∈ S ↔ i ≠ y := by simp [S]
  have ht (i : M.Vert) : i ∈ T ↔ i ≠ x ∧ i ≠ y := by simp [T, hs]
  let K := insert x E
  have hK (i) (hi : i ∈ K) : M.Y.Adj y i ∧ M.load y < M.load i := by
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact ⟨hxy.symm, hl⟩
    exact (he _ h).2
  have hf := clique_delete M.Y M.cap y K M.fails_loaded_caps
    (fun hy => (hK _ hy).1.ne rfl) hk (fun i hi => ⟨(hK _ hi).1, by
      unfold LoadedMinFailure.cap
      have := (hK _ hi).2
      have := hq i
      omega⟩)
  let q (i : M.Vert) := M.load i + if M.Y.Adj y i ∧ i ∉ K then 1 else 0
  have hf' : GraphCapFails (M.Y.induce (S : Set M.Vert)) (fun i => 10 - q i.val) := by
    apply transfer_one M.Y y (fun i => (M.cap i : ℤ) -
      if M.Y.Adj y i ∧ i ∉ K then 1 else 0) (fun i => 10 - q i)
    · intro i
      have := hq i
      unfold LoadedMinFailure.cap q
      split_ifs <;> omega
    · convert! hf using 1
      funext w
      split <;> simp_all
  have hd (i : M.Vert) : degIn M.Y S i + (if M.Y.Adj y i then 1 else 0) = deg M.Y i := by
    have h := degIn_sdiff M.Y (Finset.subset_univ {y}) i
    rwa [degIn_univ, one_deg] at h
  have hxs := (hs x).mpr hxy.ne
  have hf'' := release M.Y (fun i => 10 - q i) S x hxs hf' (by
    have h := hd x
    simp only [hxy.symm, ↓reduceIte] at h
    change (deg M.Y x : ℤ) + M.load x - 10 = 1 at hx
    simp [q, K]
    omega)
  have hc : S.card + 1 = M.verts.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ {y})
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_coe] at h
    exact h
  have ht' : T.card + 1 = S.card := Finset.card_erase_add_one hxs
  have hpot : M.potential S = M.excess + 6 - M.load y := by
    simpa [S, one_edges] using marked_pot M {y}
  have hpotx : M.potential {x} = 5 := by
    unfold LoadedMinFailure.potential
    simp [one_edges, show M.demand x = 1 from hx]
  obtain ⟨R,hr,hch,hlo,hH,_⟩ := marked_part M S T {x} E q (by omega)
    (Finset.erase_subset _ _) (by ext i; simp [T]; aesop)
    (by have := hp.1; omega) (fun i hi => (ht i).mpr ⟨(he _ hi).1,(he _ hi).2.1.ne'⟩)
    (Or.inr ⟨by omega, by have := hp.2.2.1; omega⟩) (by
      intro i hi
      have h := hd i
      have hx' := ((ht _).mp hi).1
      have hl' := he i
      have := hq i
      simp only [q, K, Finset.mem_insert, hx', false_or]
      by_cases hiE : i ∈ E
      · simp [hiE,(hl' hiE).2.1] at h ⊢; omega
      simp only [hiE, not_false_eq_true, and_true, ↓reduceIte]
      split_ifs at h ⊢ <;> omega) hf''
  refine ⟨R,hlo,by omega,fun u => by rw [hr, ht],fun i => ?_⟩
  have hne := ((ht _).mp (hr ▸ i.property : i.val ∈ T)).1
  rw [hch]
  simp [q,K,hne]

variable {M : LoadedMinFailure D}

/-! ### Charged unit edges -/
private theorem res_pair_floor (R : ProperChargedRestriction M) (S : Finset R.FVert)
    (h : 2 ≤ S.card) : 9 ≤ R.piPot S := by
  by_cases h3 : 3 ≤ S.card
  · exact le_trans (by decide) (res_floor R S h3)
  have hp : 2 * R.piPot S ≥ (S.card : ℤ) * (11 - (S.card : ℤ)) :=
    parabolic R.F R.cDemand R.pos_demands S
  rw [show S.card = 2 by omega] at hp
  norm_num at hp
  omega

private theorem res_bound (R : ProperChargedRestriction M) (S : Finset R.FVert)
    (hs : R.piPot S ≤ 20) (j k : R.FVert) (hj : j ∈ S) (hk : k ∈ S)
    (hj' : R.IsCUnit j) (hk' : R.IsCUnit k) (hjk : R.F.Adj j k)
    (q : R.FVert → ℕ) (hq : ∀ i, q i ≤ 9)
    (hd : ∀ i, q i + degIn R.F S i ≤ R.charge i + deg R.F i)
    (hdj : q j + degIn R.F S j < R.charge j + deg R.F j)
    (hf : GraphCapFails (R.F.induce (S : Set R.FVert)) (fun w => 10 - q w.1)) :
    False := by
  classical
  have hjd : (deg R.F j : ℤ) + R.charge j - 10 = 1 := hj'
  have hkd : (deg R.F k : ℤ) + R.charge k - 10 = 1 := hk'
  have hkS := Finset.mem_erase.mpr ⟨hjk.ne',hk⟩
  let T := (S.erase j).erase k
  have hf' := release R.F (fun i => 10 - q i) S j hj hf (by omega)
  have hf'' := release R.F (fun i => 10 - q i) (S.erase j) k hkS hf' (by
    have he := degIn_sdiff R.F (Finset.singleton_subset_iff.mpr hj) k
    rw [Finset.sdiff_singleton_eq_erase, one_deg] at he
    simp [hjk] at he
    have := hd k
    omega)
  let g : R.F.induce (T : Set R.FVert) ↪g R.F := Embedding.induce _
  let e : R.F ↪g D := (Embedding.induce (R.fVerts : Set M.Vert)).trans
    (Embedding.induce (M.verts : Set V))
  have ht : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  apply minimal_budget M (g.trans e) (fun i => q i.1) _ _ _ _ hf''
  · exact (Fintype.card_coe T).trans_lt ((Finset.card_le_univ _).trans_lt
      ((Fintype.card_coe _).trans_lt R.proper))
  · exact fun i => (hq _).trans (by decide)
  · intro i
    have hle : deg (R.F.induce (T : Set R.FVert)) i ≤ degIn R.F S i.val := by
      rw [deg_induced, degIn_card, degIn_card]
      exact Finset.card_le_card (Finset.filter_subset_filter _ ht)
    exact (Nat.add_le_add_left hle _).trans ((hd _).trans (R.charge_le_deg_loss _))
  · intro W
    let Z := W.map g.toEmbedding
    have hz : Z ⊆ T := by
      intro i hi
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
      exact u.2
    suffices inducedEdges R.F Z + (∑ i ∈ Z, q i) ≤ 6 * Z.card + excessCapK Z.card by
      unfold Z at this
      rw [map_edges, Finset.sum_map, Finset.card_map] at this
      exact this
    by_cases hz3 : Z.card < 3
    · exact small_budget _ _ _ (fun i _ => hq i) hz3
    have hc := Finset.card_sdiff_add_card_eq_card (hz.trans ht)
    have hct : T.card + 1 = (S.erase j).card := Finset.card_erase_add_one hkS
    have hcs := Finset.card_erase_add_one hj
    have hcz := Finset.card_le_card hz
    have hfl := res_pair_floor R (S \ Z) (by omega)
    have he := diff_pot R.F R.cDemand (hz.trans ht)
    change R.piPot S - R.piPot (S \ Z) = _ at he
    have hle : (∑ i ∈ Z, (q i : ℤ)) ≤
        ∑ i ∈ Z, (R.cDemand i + 10 - (degIn R.F S i : ℤ)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold ProperChargedRestriction.cDemand
      have := hd i
      omega
    rw [← Nat.cast_sum] at hle
    unfold excessCapK
    omega

private theorem res_single (R : ProperChargedRestriction M) (hh : R.H ≤ 14)
    (hQ : ∀ i, R.charge i ≤ 7) (j k : R.FVert)
    (hj : R.IsCUnit j) (hk : R.IsCUnit k) (hjk : R.F.Adj j k)
    (x : R.FVert) (hx : R.F.Adj j x) (hxk : x ≠ k) :
    R.charge j ≤ R.charge x := by
  classical
  by_contra! hlt
  let S := Finset.univ \ {x}
  let q (i : R.FVert) := R.charge i + if R.F.Adj x i ∧ i ∉ ({j} : Finset R.FVert) then 1 else 0
  have hd (i) : degIn R.F S i + (if R.F.Adj x i then 1 else 0) = deg R.F i := by
    have he := degIn_sdiff R.F (Finset.subset_univ {x}) i
    rwa [one_deg, degIn_univ] at he
  have hs : R.piPot S ≤ 20 := by
    have h := res_diff R {x}
    rw [one_edges,Finset.sum_singleton,Finset.card_singleton] at h
    unfold S
    omega
  have hf := fail_of_nonpay R.F R.charge ⟨j⟩ R.charge_le_ten R.nonpaying
  have he := clique_delete R.F (fun i => 10 - R.charge i) x {j} hf (by simp [hx.ne'])
    (by simp) (by
      intro i hi
      have h : i = j := Finset.mem_singleton.mp hi
      subst i
      exact ⟨hx.symm, by have := hQ j; omega⟩)
  refine res_bound R S hs j k (by simp [S,hx.ne]) (by simp [S,hxk.symm]) hj hk hjk q
    (by intro i; unfold q; have := hQ i; split <;> omega) ?_ ?_ ?_
  · intro i
    have h := hd i
    unfold q
    by_cases ha : R.F.Adj x i <;> simp [ha] at h ⊢ <;> first | omega | (split_ifs <;> omega)
  · have h := hd j
    simp [q, hx.symm] at h ⊢
    omega
  · apply transfer_one R.F x (fun i => ((10 - R.charge i : ℕ) : ℤ) -
      if R.F.Adj x i ∧ i ∉ ({j} : Finset R.FVert) then 1 else 0) (fun i => 10 - q i)
    · intro i
      have := hQ i
      unfold q
      split_ifs <;> omega
    · convert! he using 1
      funext i
      split <;> simp_all

set_option maxHeartbeats 500000 in
private theorem res_double (R : ProperChargedRestriction M) (hh : R.H ≤ 14)
    (hQ : ∀ i, R.charge i ≤ 7) (j k : R.FVert)
    (hj : R.IsCUnit j) (hk : R.IsCUnit k) (hjk : R.F.Adj j k)
    (x y : R.FVert) (hx : R.F.Adj j x) (hy : R.F.Adj j y)
    (hxk : x ≠ k) (hyk : y ≠ k) (hne : x ≠ y) (hna : ¬ R.F.Adj x y)
    (hc : R.H + 12 - R.charge x - R.charge y ≤ 20) :
    11 + R.charge j ≤ R.charge x + R.charge y := by
  classical
  by_contra! hlt
  let S := Finset.univ \ {x,y}
  let q (i : R.FVert) := R.charge i + degIn R.F {x,y} i - if i ∈ ({j} : Finset R.FVert) then 1 else 0
  have hd (i) : degIn R.F S i + degIn R.F {x,y} i = deg R.F i := by
    have he := degIn_sdiff R.F (Finset.subset_univ {x,y}) i
    rwa [degIn_univ] at he
  have hs : R.piPot S ≤ 20 := by
    have h := res_diff R {x,y}
    simp only [pair_edges R.F hne, hna, ↓reduceIte, Finset.sum_insert (show x ∉ ({y} : Finset R.FVert) by simp [hne]),
      Finset.sum_singleton, Finset.card_pair hne] at h
    unfold S
    omega
  let a (i : R.FVert) := 10 - R.charge i
  have hf := fail_of_nonpay R.F R.charge ⟨j⟩ R.charge_le_ten R.nonpaying
  have hjx := res_single R hh hQ j k hj hk hjk x hx hxk
  have hjy := res_single R hh hQ j k hj hk hjk y hy hyk
  refine res_bound R S hs j k (by simp [S,hx.ne,hy.ne]) (by simp [S,hxk.symm,hyk.symm])
    hj hk hjk q ?_ ?_ ?_ ?_
  · intro i
    have := hQ i
    unfold q
    rw [pair_deg R.F hne]
    split_ifs <;> omega
  · intro i
    have := hd i
    unfold q
    omega
  · have h := hd j
    unfold q
    rw [pair_deg R.F hne] at h ⊢
    simp [hx.symm, hy.symm] at h ⊢
    omega
  · refine merge_delete R.F a x y {j} ∅ hf hne hna (by simp) (by simp)
      (by simpa using And.intro hx.symm hy.symm) (by simp) ?_ (by simp)
      (fun i => 10 - q i) ?_
    · rw [Finset.sup_singleton]
      unfold a
      have := hQ x
      have := hQ y
      omega
    intro i _ _
    unfold q a
    rw [pair_deg R.F hne]
    have := hQ i
    by_cases hi : i = j
    · subst i
      simp [hx.symm,hy.symm]
      omega
    simp only [Finset.mem_singleton, hi, Finset.notMem_empty, ↓reduceIte]
    split_ifs <;> omega

private theorem clique_card (R : ProperChargedRestriction M) (S : Finset R.FVert)
    (hc : R.F.IsClique (S : Set R.FVert)) : S.card ≤ 8 := by
  let e : R.F ↪g D := (Embedding.induce (R.fVerts : Set M.Vert)).trans
    (Embedding.induce (M.verts : Set V))
  rw [← Finset.card_map (f := e.toEmbedding)]
  apply not_isBiplanar_completeGraph_nine.2.2 D M.isBiplanar_D
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  exact e.map_rel_iff.mpr (hc hi hj (fun he => hxy (he ▸ rfl)))

private theorem internal_bound (G : SimpleGraph A) (S : Finset A) (i : A) (hi : i ∈ S) :
    degIn G S i + 1 ≤ S.card ∧
      (S.card ≤ degIn G S i + 1 → ∀ j ∈ S, i ≠ j → G.Adj i j) := by
  classical
  rw [degIn_card]
  have hs : S.filter (G.Adj i) ⊆ S.erase i :=
    fun j h => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2.ne',(Finset.mem_filter.mp h).1⟩
  have hc := Finset.card_erase_add_one hi
  have hle := Finset.card_le_card hs
  refine ⟨by omega,fun h j hj hij => ?_⟩
  have he := Finset.eq_of_subset_of_card_le hs (by omega)
  exact (Finset.mem_filter.mp (he.symm ▸ (Finset.mem_erase.mpr ⟨hij.symm,hj⟩ :
    j ∈ S.erase i) : j ∈ S.filter (G.Adj i))).2

private noncomputable def block (R : ProperChargedRestriction M) (j k : R.FVert) :=
  insert j ((Finset.univ.filter (R.F.Adj j)).erase k)

private theorem block_mem (R : ProperChargedRestriction M) (j k i : R.FVert) :
    i ∈ block R j k ↔ i = j ∨ i ≠ k ∧ R.F.Adj j i := by simp [block]

private theorem block_card (R : ProperChargedRestriction M) {j k : R.FVert}
    (hjk : R.F.Adj j k) : (block R j k).card = deg R.F j := by
  rw [deg_card, block, Finset.card_insert_of_notMem (by simp)]
  exact Finset.card_erase_add_one (by simp [hjk])

private theorem noncontact_card (R : ProperChargedRestriction M) {j k : R.FVert}
    (hjk : R.F.Adj j k) :
    (Finset.univ \ block R j k).card =
      Nat.card {w : R.FVert // w ≠ j ∧ ¬ R.F.Adj j w} + 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : Finset.univ \ block R j k =
      insert k (Finset.univ.filter fun w => w ≠ j ∧ ¬ R.F.Adj j w) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, block_mem,
      Finset.mem_insert, Finset.mem_filter]
    have := hjk.ne
    grind
  rw [he, Finset.card_insert_of_notMem (by simp [hjk])]

/-- Count internal degrees plus twice the charges in the closed neighborhood of j
with k removed. Any missing edge forces charge seven at both ends, giving strict slack. -/
private theorem block_bound (R : ProperChargedRestriction M)
    (j k : R.FVert) (hj : R.IsCUnit j) (hk : R.IsCUnit k) (hjk : R.F.Adj j k)
    (hb : (R.H = 12 ∧ (∀ i, R.charge i ≤ 6) ∧ 2 ≤ R.charge j) ∨
      (R.H ≤ 14 ∧ (∀ i, R.charge i ≤ 7) ∧ 3 ≤ R.charge j)) :
    let B := block R j k
    B.card ≤ 8 ∧ 4 ≤ R.H - R.piPot (Finset.univ \ B) ∧
      (R.H - R.piPot (Finset.univ \ B) ≤ 4 → B.card = 8 ∧ R.F.IsClique (B : Set R.FVert)) := by
  classical
  let B := block R j k
  have hq (i) : R.charge i ≤ 7 := by
    rcases hb with h | h
    · exact (h.2.1 i).trans (by decide)
    · exact h.2.1 i
  have hh : R.H ≤ 14 := by rcases hb with h | h <;> omega
  have hdeg : (deg R.F j : ℤ) + R.charge j - 10 = 1 := hj
  have hc : B.card = deg R.F j := block_card R hjk
  have hlow (i) (hi : i ∈ B) : R.charge j ≤ R.charge i := by
    rcases (block_mem R j k i).mp hi with rfl | ⟨hne,ha⟩
    · exact le_rfl
    exact res_single R hh hq _ _ hj hk hjk _ ha hne
  have high (i) (hi : i ∈ B) (w) (hw : w ∈ B) (hne : i ≠ w)
      (hn : ¬ R.F.Adj i w) : R.charge j = 3 ∧ R.charge i = 7 := by
    have h1 := hlow i hi
    have h2 := hlow w hw
    rcases (block_mem R j k i).mp hi with rfl | ⟨hik,hji⟩
    · rcases (block_mem R _ _ _).mp hw with he | he
      · exact (hne he.symm).elim
      exact (hn he.2).elim
    rcases (block_mem R _ _ _).mp hw with rfl | ⟨hwk,hjw⟩
    · exact (hn hji.symm).elim
    have hm := res_double R hh hq _ _ hj hk hjk _ _ hji hjw hik hwk hne hn (by
      rcases hb with h | h <;> omega)
    rcases hb with h | h
    · have := h.2.1 i
      have := h.2.1 w
      omega
    have := hq i
    have := hq w
    omega
  have h8 : B.card ≤ 8 := by
    by_contra! h
    exact h.not_ge (clique_card R B (by
      intro i hi w hw hiw
      by_contra hn
      have := high i hi w hw hiw hn
      omega))
  have h4 : 4 ≤ B.card := by have := hq j; omega
  let d (i : R.FVert) : ℤ := degIn R.F B i + 2 * (R.charge i : ℤ)
  have hd (i) (hi : i ∈ B) :
      21 - (B.card : ℤ) ≤ d i ∧
        (21 - (B.card : ℤ) = d i → ∀ w ∈ B, i ≠ w → R.F.Adj i w) := by
    unfold d
    by_cases ha : ∀ w ∈ B, i ≠ w → R.F.Adj i w
    · have he : (B.filter (R.F.Adj i)) = B.erase i := by
        ext w
        exact ⟨fun h => Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp h).2.ne',(Finset.mem_filter.mp h).1⟩,
          fun h => Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h).2,
            ha _ (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1.symm⟩⟩
      refine ⟨?_,fun _ => ha⟩
      have := hlow i hi
      rw [degIn_card, he]
      have := Finset.card_erase_add_one hi
      omega
    push Not at ha
    obtain ⟨w,hw,hiw,hn⟩ := ha
    have := high i hi w hw hiw hn
    exact ⟨by omega, fun h => by omega⟩
  have hsum : ∑ i ∈ B, d i = 2 * (inducedEdges R.F B : ℤ) + 2 * ∑ i ∈ B, (R.charge i : ℤ) := by
    unfold d
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, sum_degIn, Nat.cast_mul, Nat.cast_ofNat,
      Finset.mul_sum]
  have hle := Finset.sum_le_sum (s := B) (f := fun _ => 21 - (B.card : ℤ)) (g := d)
    (fun i hi => (hd i hi).1)
  have hconst : ∑ _i ∈ B, (21 - (B.card : ℤ)) = B.card * (21 - (B.card : ℤ)) := by simp [mul_sub]
  have he := res_diff R B
  have hm : (B.card : ℤ) * (21 - (B.card : ℤ)) ≥ 8 + 12 * B.card := by
    nlinarith
  refine ⟨h8, by change 4 ≤ R.H - R.piPot (Finset.univ \ B); omega, ?_⟩
  intro h
  change R.H - R.piPot (Finset.univ \ B) ≤ 4 at h
  have heq : ∑ _i ∈ B, (21 - (B.card : ℤ)) = ∑ i ∈ B, d i := by omega
  have hd8 : B.card = 8 := by
    have he' : (B.card : ℤ) * (21 - (B.card : ℤ)) = 8 + 12 * B.card := by omega
    nlinarith
  refine ⟨hd8, ?_⟩
  intro i hi w hw hiw
  have hde : 21 - (B.card : ℤ) = d i :=
    (Finset.sum_eq_sum_iff_of_le (s := B) (f := fun _ => 21 - (B.card : ℤ))
      (g := d) (fun i hi => (hd i hi).1)).mp heq i hi
  exact (hd _ hi).2 hde _ hw hiw

private theorem few_noncontacts (R : ProperChargedRestriction M)
    (hh : R.H ≤ 14) (hq : ∀ i, R.charge i ≤ 7)
    (j k : R.FVert) (hj : R.IsCUnit j) (hk : R.IsCUnit k) (hjk : R.F.Adj j k)
    (h3 : 3 ≤ R.charge j) :
    Nat.card {w : R.FVert // w ≠ j ∧ ¬ R.F.Adj j w} ≤ 1 := by
  by_contra! h
  have hb := (block_bound R j k hj hk hjk (Or.inr ⟨hh,hq,h3⟩)).2.1
  have hf := res_floor R (Finset.univ \ block R j k) (by
    rw [noncontact_card R hjk]
    omega)
  omega

private theorem common_noncontact (R : ProperChargedRestriction M)
    (hh : R.H ≤ 14) (hq : ∀ i, R.charge i ≤ 7)
    (j k : R.FVert) (hj : R.IsCUnit j) (hk : R.IsCUnit k) (hjk : R.F.Adj j k)
    (w : R.FVert) (hwj : w ≠ j) (hwk : w ≠ k)
    (hjw : ¬ R.F.Adj j w) (hkw : ¬ R.F.Adj k w) :
    min (R.charge j) (R.charge k) ≤ 2 := by
  classical
  by_contra! h
  have h1 : 3 ≤ R.charge j := by omega
  have h2 : 3 ≤ R.charge k := by omega
  have hnj := few_noncontacts R hh hq j k hj hk hjk h1
  have hnk := few_noncontacts R hh hq k j hk hj hjk.symm h2
  let B := block R j k
  have hmem (i : R.FVert) : i ∈ B ↔ i = j ∨ i ≠ k ∧ R.F.Adj j i := block_mem _ _ _ _
  have hke : k ∉ B := by simp [hmem, hjk.ne']
  have hwe : w ∉ B := by simp [hmem,hwj,hjw]
  have hc : Finset.univ \ B = {k,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hke, hwe]
    rw [Finset.card_pair hwk.symm, noncontact_card R hjk]
    omega
  have hp : 10 ≤ R.piPot (Finset.univ \ B) := by
    rw [hc, ProperChargedRestriction.piPot, pair_edges R.F hwk.symm]
    have hw : 1 ≤ R.cDemand w := R.pos_demands w
    simp [hwk.symm,hkw,show R.cDemand k = 1 from hk]
    omega
  obtain ⟨h8,hcl⟩ := (block_bound R j k hj hk hjk (Or.inr ⟨hh,hq,h1⟩)).2.2
    (by change R.H - R.piPot (Finset.univ \ B) ≤ 4; omega)
  have hadj (i) (hi : i ∈ B) : R.F.Adj k i := by
    by_contra hn
    have hne : i ≠ k := fun he => hke (he ▸ hi)
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hnk
    have he : i = w := Finset.card_le_one.mp hnk _ (by simp [hne,hn]) _ (by simp [hwk,hkw])
    exact hwe (he ▸ hi)
  have hle := clique_card R (insert k B) (by
    intro i hi u hu hne
    rcases Finset.mem_insert.mp hi with rfl | hi <;>
      rcases Finset.mem_insert.mp hu with rfl | hu
    · exact (hne rfl).elim
    · exact hadj _ hu
    · exact (hadj _ hi).symm
    · exact hcl hi hu hne)
  rw [Finset.card_insert_of_notMem hke] at hle
  change B.card = 8 at h8
  omega

private theorem tight_eight (R : ProperChargedRestriction M)
    (hh : R.H = 12) (h8 : R.fVerts.card = 8) :
    R.F.IsClique (Set.univ : Set R.FVert) ∧
      ∀ i, R.IsCUnit i ∧ R.charge i = 4 := by
  classical
  let S := (Finset.univ : Finset R.FVert)
  have hc : S.card = 8 := (Finset.card_univ.trans (Fintype.card_coe _)).trans h8
  have he := twice_edges_le R.F S
  rw [hc] at he
  norm_num at he
  have hp : 4 * (S.card : ℤ) + (∑ i ∈ S, R.cDemand i) - inducedEdges R.F S = 12 :=
    (res_univ R).trans hh
  have hlo (i : R.FVert) (_ : i ∈ S) : (1 : ℤ) ≤ R.cDemand i := R.pos_demands i
  have hsum := Finset.sum_le_sum hlo
  rw [Finset.sum_const, nsmul_eq_mul, hc] at hsum
  rw [hc] at hp
  have hunit (i : R.FVert) : R.cDemand i = 1 := by
    symm
    apply (Finset.sum_eq_sum_iff_of_le hlo).mp _ i (Finset.mem_univ _)
    rw [Finset.sum_const,nsmul_eq_mul,hc]
    omega
  have hd (i : R.FVert) (_ : i ∈ S) : degIn R.F S i ≤ 7 := by
    have := (internal_bound R.F S i (Finset.mem_univ _)).1
    omega
  have hfull (i) : degIn R.F S i = 7 := by
    apply (Finset.sum_eq_sum_iff_of_le hd).mp _ i (Finset.mem_univ _)
    rw [sum_degIn, Finset.sum_const, smul_eq_mul, hc]
    omega
  constructor
  · intro i _ j _ hij
    exact (internal_bound R.F S i (Finset.mem_univ _)).2 (by rw [hfull,hc]) j
      (Finset.mem_univ _) hij
  intro i
  refine ⟨hunit i, ?_⟩
  have h : deg R.F i = 7 := (degIn_univ _ _).symm.trans (hfull i)
  have h' := hunit i
  unfold ProperChargedRestriction.cDemand at h'
  omega

private theorem another_unit (R : ProperChargedRestriction M) (hh : R.H = 12)
    (h9 : R.fVerts.card = 9) (j x y : R.FVert) :
    ∃ i, i ≠ j ∧ i ≠ x ∧ i ≠ y ∧ R.IsCUnit i := by
  classical
  by_contra! h
  let S := (Finset.univ : Finset R.FVert)
  let T : Finset R.FVert := {j,x,y}
  have hc : S.card = 9 := (Finset.card_univ.trans (Fintype.card_coe _)).trans h9
  have ht : T.card ≤ 3 := by
    unfold T
    have h1 := Finset.card_insert_le j {x,y}
    have h2 := Finset.card_insert_le x {y}
    rw [Finset.card_singleton] at h2
    omega
  have he := twice_edges_le R.F S
  rw [hc] at he
  norm_num at he
  have hp : 4 * (S.card : ℤ) + (∑ i ∈ S, R.cDemand i) - inducedEdges R.F S = 12 :=
    (res_univ R).trans hh
  rw [hc] at hp
  have hle : ∑ i ∈ S, (2 - if i ∈ T then (1 : ℤ) else 0) ≤ ∑ i ∈ S, R.cDemand i := by
    apply Finset.sum_le_sum
    intro i _
    have hi : 1 ≤ R.cDemand i := R.pos_demands i
    split
    · omega
    next hn =>
      simp [T] at hn
      have hn' : R.cDemand i ≠ 1 := h i hn.1 hn.2.1 hn.2.2
      omega
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter,
    show S.filter (· ∈ T) = T by ext; simp [S],
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hc] at hle
  omega

private theorem tight_edge (R : ProperChargedRestriction M)
    (hn : 4 ≤ R.fVerts.card) (hh : R.H = 12)
    (j k : R.FVert) (hj : R.IsCUnit j) (hk : R.IsCUnit k) (hjk : R.F.Adj j k)
    (h2 : 2 ≤ R.charge j) : R.fVerts.card = 8 := by
  classical
  have hc : (Finset.univ : Finset R.FVert).card = R.fVerts.card :=
    Finset.card_univ.trans (Fintype.card_coe _)
  have hq (i) : R.charge i ≤ 6 := by
    have := (charge_identity R hn i).2
    omega
  have h8 : 8 ≤ R.fVerts.card := by
    have hp : 2 * R.piPot Finset.univ ≥
        ((Finset.univ : Finset R.FVert).card : ℤ) * (11 - (Finset.univ : Finset R.FVert).card) :=
      parabolic R.F R.cDemand R.pos_demands Finset.univ
    rw [res_univ, hh, hc] at hp
    by_contra! hlt
    nlinarith
  by_contra hne
  obtain ⟨hmax,he,_⟩ := block_bound R j k hj hk hjk (Or.inl ⟨hh,hq,h2⟩)
  have hsmall : (Finset.univ \ block R j k).card < 2 := by
    by_contra! hge
    have := res_pair_floor R _ hge
    omega
  have hc' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (block R j k))
  have h9 : R.fVerts.card = 9 := by omega
  have hdeg : deg R.F j = 8 := by rw [← block_card R hjk]; omega
  have hu (x : R.FVert) (hx : x ≠ j) : R.F.Adj j x :=
    (internal_bound R.F Finset.univ j (Finset.mem_univ _)).2
      (by rw [degIn_univ,hdeg,hc,h9]) x (Finset.mem_univ _) hx.symm
  have hcl : R.F.IsClique (↑(Finset.univ : Finset R.FVert) : Set R.FVert) := by
    intro x _ y _ hxy
    by_cases hx : x = j
    · subst x
      exact hu y hxy.symm
    by_cases hy : y = j
    · subst y
      exact (hu x hxy).symm
    obtain ⟨i,hij,hix,hiy,hi⟩ := another_unit R hh h9 j x y
    have hQ (v) := (hq v).trans (show 6 ≤ 7 by decide)
    have hh' : R.H ≤ 14 := by omega
    have h1 := res_single R hh' hQ j i hj hi (hu i hij) x (hu x hx) hix.symm
    have h2' := res_single R hh' hQ j i hj hi (hu i hij) y (hu y hy) hiy.symm
    by_contra hn'
    have h3 := res_double R hh' hQ j i hj hi (hu i hij) x y (hu x hx) (hu y hy)
      hix.symm hiy.symm hxy hn' (by omega)
    have := hq x
    have := hq y
    omega
  have := clique_card R _ hcl
  omega

end

/-- **Lemma: Master Lemma M2 — Shortfall Token
    Tests, Clique-Exempted Deletions, and Excess-12/14 Charge Corollaries.** -/
theorem master_short_token_and_clique_release {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    -- (1) Clique-exempted single-vertex deletion preserves cap failure:
    (∀ (F : Finset M.Vert) (a : { v : M.Vert // v ∈ F } → ℕ)
       (v : { v : M.Vert // v ∈ F }) (S : Finset { v : M.Vert // v ∈ F }),
      GraphCapFails (M.Y.induce (F : Set M.Vert)) a →
      v ∉ S →
      (M.Y.induce (F : Set M.Vert)).IsClique (S : Set _) →
      (∀ i ∈ S, (M.Y.induce (F : Set M.Vert)).Adj v i ∧ a i < a v) →
      GraphCapFailsInt
        ((M.Y.induce (F : Set M.Vert)).induce ({ w | w ≠ v }))
        (fun w => (a w.1 : ℤ) -
          if (M.Y.induce (F : Set M.Vert)).Adj v w.1 ∧ w.1 ∉ S then 1 else 0)) ∧
    -- (2) Lower-neighbor deletion (M2.C1) at an isolated unit x with p_y < p_x:
    (∀ (x y : M.Vert), M.IsIsolatedUnit x → M.Y.Adj x y → M.load y < M.load x →
      M.excess = 11 ∧ M.load y = 0 ∧
      (∀ w : M.Vert, M.Y.Adj x w → 0 < M.load w → ¬ M.Y.Adj y w) ∧
      ∃ R : ProperChargedRestriction M,
        R.H = 12 ∧ (∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y) ∧
        ∀ v : R.FVert, R.charge v = M.load v.1 + (if M.Y.Adj y v.1 then 1 else 0)) ∧
    -- (3) Excess-12 unit-edge and tight-triangle corollaries (M2.C2, M2.C3):
    (∀ (R : ProperChargedRestriction M), 4 ≤ R.fVerts.card → R.H = 12 →
      (¬ (R.fVerts.card = 8 ∧ R.F.IsClique (Set.univ : Set R.FVert) ∧ ∀ v : R.FVert, R.IsCUnit v) →
        ∀ u v : R.FVert, R.IsCUnit u → R.IsCUnit v → R.F.Adj u v →
          R.charge u ≤ 1 ∧ R.charge v ≤ 1) ∧
      (∀ u₁ u₂ u₃ : R.FVert,
        R.IsCUnit u₁ → R.IsCUnit u₂ → R.IsCUnit u₃ →
        R.F.Adj u₁ u₂ → R.F.Adj u₂ u₃ → R.F.Adj u₁ u₃ → 2 ≤ R.charge u₁ →
        R.fVerts.card = 8 ∧ ∀ v : R.FVert, R.IsCUnit v ∧ R.charge v = 4)) ∧
    -- (4) Charged unit-edge estimate at H <= 14 (M2.C4):
    (∀ (R : ProperChargedRestriction M), R.H ≤ 14 → (∀ v : R.FVert, R.charge v ≤ 7) →
      ∀ j k : R.FVert, R.IsCUnit j → R.IsCUnit k → R.F.Adj j k →
        (2 ≤ Nat.card { w : R.FVert // w ≠ j ∧ ¬ R.F.Adj j w } → R.charge j ≤ 2) ∧
        ((∃ w : R.FVert, w ≠ j ∧ w ≠ k ∧ ¬ R.F.Adj j w ∧ ¬ R.F.Adj k w) →
          min (R.charge j) (R.charge k) ≤ 2)) := by
  constructor
  · intro F a v S hf hv hc hs
    have h := clique_delete (M.Y.induce (F : Set M.Vert)) a v S hf hv hc hs
    convert! h using 1
    funext w
    split <;> simp_all
  constructor
  · intro x y hx hxy hl
    have hp := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
    have hh := hp.2.2.1
    obtain ⟨R,hlo,hH,hR,hq⟩ := lower_part M x y hx.1 hxy hl ∅ (by simp)
      (by simp)
    rw [Finset.card_empty] at hH
    have hy : M.load y = 0 := by omega
    refine ⟨by omega, hy, ?_, R, by omega, hR, ?_⟩
    · intro w hxw hw hyw
      obtain ⟨R',hlo',hH',_⟩ := lower_part M x y hx.1 hxy hl {w}
        (by simpa using And.intro hxw.ne' (And.intro hyw (show M.load y < M.load w by omega)))
        (by
          intro i hi j hj hij
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
            first | exact (hij rfl).elim | exact hxw | exact hxw.symm)
      rw [Finset.card_singleton] at hH'
      omega
    · intro i
      simp [hq]
  constructor
  · intro R hn hh
    constructor
    · intro hne u v hu hv huv
      have h8 : R.fVerts.card ≠ 8 := by
        intro h
        obtain ⟨hc,hq⟩ := tight_eight R hh h
        exact hne ⟨h,hc,fun i => (hq i).1⟩
      constructor
      · by_contra! h
        exact h8 (tight_edge R hn hh u v hu hv huv h)
      · by_contra! h
        exact h8 (tight_edge R hn hh v u hv hu huv.symm h)
    · intro i j _ hi hj _ hij _ _ h2
      have h8 := tight_edge R hn hh i j hi hj hij h2
      exact ⟨h8,(tight_eight R hh h8).2⟩
  · intro R hh hq j k hj hk hjk
    constructor
    · intro h
      by_contra! h3
      have := few_noncontacts R hh hq j k hj hk hjk h3
      omega
    · rintro ⟨w,hwj,hwk,hjw,hkw⟩
      exact common_noncontact R hh hq j k hj hk hjk w hwj hwk hjw hkw

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V}

/-! ### Common-pair merger at a unit and double -/
set_option maxHeartbeats 800000 in
private theorem merge_part (M : LoadedMinFailure D) (x v r s : M.Vert)
    (E L : Finset M.Vert)
    (hx : M.IsUnitVert x) (hv : M.IsDoubleVert v) (hxv : M.Y.Adj x v)
    (hrs : r ≠ s) (hna : ¬ M.Y.Adj r s)
    (hxr : M.Y.Adj x r) (hxs : M.Y.Adj x s)
    (hvr : M.Y.Adj v r) (hvs : M.Y.Adj v s)
    (hk : M.Y.IsClique (↑(insert x (insert v E)) : Set M.Vert))
    (hl : M.Y.IsClique (L : Set M.Vert))
    (he : ∀ i ∈ E, i ≠ x ∧ i ≠ v ∧ M.Y.Adj r i ∧ M.Y.Adj s i)
    (hd : ∀ i ∈ L, i ≠ x ∧ i ≠ v ∧ M.Y.Adj r i ∧ M.Y.Adj s i ∧ i ∉ E ∧
      M.load r = 0 ∧ M.load s = 0) :
    ∃ R : ProperChargedRestriction M,
      12 ≤ R.H ∧ R.H = M.excess + 2 - ((M.load r : ℤ) + M.load s) - ((E ∪ L).card : ℤ) ∧
      (∀ i, i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ v ∧ i ≠ r ∧ i ≠ s) ∧
      (∀ i : R.FVert, R.charge i = M.load i.val + degIn M.Y {r,s} i.val -
        (if i.val ∈ E ∪ L then 1 else 0)) ∧
      ∀ i : R.FVert, R.cDemand i = M.demand i.val - degIn M.Y {x,v} i.val -
        (if i.val ∈ E ∪ L then 1 else 0) := by
  classical
  have hp := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have hq (i : M.Vert) : M.load i ≤ 5 := (hp.2.2.2.1 i).2.2
  let S := Finset.univ \ {r,s}
  let T := (S.erase x).erase v
  let K := insert x (insert v E)
  have hs (i : M.Vert) : i ∈ S ↔ i ≠ r ∧ i ≠ s := by simp [S]
  have ht (i : M.Vert) : i ∈ T ↔ i ≠ x ∧ i ≠ v ∧ i ≠ r ∧ i ≠ s := by
    simp [T,hs,and_left_comm]
  have hK (i) (hi : i ∈ K) : M.Y.Adj r i ∧ M.Y.Adj s i := by
    simp only [K, Finset.mem_insert] at hi
    rcases hi with rfl | rfl | h
    · exact ⟨hxr.symm,hxs.symm⟩
    · exact ⟨hvr.symm,hvs.symm⟩
    exact (he _ h).2.2
  have hL (i) (hi : i ∈ L) : i ∉ K ∧ M.Y.Adj r i ∧ M.Y.Adj s i := by
    obtain ⟨hi1,hi2,hr,hs',hie,_⟩ := hd _ hi
    exact ⟨by simp [K,hi1,hi2,hie],hr,hs'⟩
  have hsup : max (max (M.cap r) (M.cap s)) (K.sup M.cap) ≤ 10 := by
    simp only [max_le_iff, Finset.sup_le_iff]
    unfold LoadedMinFailure.cap
    exact ⟨⟨Nat.sub_le _ _, Nat.sub_le _ _⟩,fun _ _ => Nat.sub_le _ _⟩
  let q (i : M.Vert) := M.load i + degIn M.Y {r,s} i - if i ∈ K ∪ L then 1 else 0
  have hf : GraphCapFails (M.Y.induce (S : Set M.Vert)) (fun i => 10 - q i.val) := by
    refine merge_delete M.Y M.cap r s K L M.fails_loaded_caps hrs hna hk hl hK hL
      ?_ ?_ (fun i => 10 - q i) ?_
    · apply hsup.trans
      unfold LoadedMinFailure.cap
      have := hq r
      have := hq s
      omega
    · intro i hi
      obtain ⟨_,_,_,_,_,h1,h2⟩ := hd _ hi
      have ha : M.cap r = 10 := by simp [LoadedMinFailure.cap,h1]
      have hb : M.cap s = 10 := by simp [LoadedMinFailure.cap,h2]
      have hc : M.cap i ≤ 10 := Nat.sub_le _ _
      omega
    · intro i _ _
      have hi := hq i
      unfold LoadedMinFailure.cap q
      rw [pair_deg M.Y hrs]
      by_cases hiL : i ∈ L
      · obtain ⟨hn,hr,hs'⟩ := hL _ hiL
        simp [hn,hiL,hr,hs']
        omega
      by_cases hiK : i ∈ K
      · obtain ⟨hr,hs'⟩ := hK _ hiK
        simp [hiK,hiL,hr,hs']
        omega
      simp only [Finset.mem_union, hiK, hiL, or_self, ↓reduceIte]
      split_ifs <;> omega
  have hxS := (hs x).mpr ⟨hxr.ne,hxs.ne⟩
  have hvS := (hs v).mpr ⟨hvr.ne,hvs.ne⟩
  have hvS' := Finset.mem_erase.mpr ⟨hxv.ne',hvS⟩
  have hdeg (i) : degIn M.Y S i + degIn M.Y {r,s} i = deg M.Y i := by
    rw [← degIn_univ M.Y i]
    exact degIn_sdiff M.Y (Finset.subset_univ _) i
  have hfx := release M.Y (fun i => 10 - q i) S x hxS hf (by
    have h := hdeg x
    change (deg M.Y x : ℤ) + M.load x - 10 = 1 at hx
    simp only [q, K, Finset.mem_union, Finset.mem_insert, true_or, ↓reduceIte]
    rw [pair_deg M.Y hrs] at h ⊢
    simp [hxr.symm,hxs.symm] at h ⊢
    omega)
  have hfv := release M.Y (fun i => 10 - q i) (S.erase x) v hvS' hfx (by
    have h := hdeg v
    have hh := degIn_sdiff M.Y (Finset.singleton_subset_iff.mpr hxS) v
    rw [Finset.sdiff_singleton_eq_erase, one_deg] at hh
    change (deg M.Y v : ℤ) + M.load v - 10 = 2 at hv
    simp [hxv] at hh
    simp only [q, K, Finset.mem_union, Finset.mem_insert, true_or, or_true, ↓reduceIte]
    rw [pair_deg M.Y hrs] at h ⊢
    simp [hvr.symm,hvs.symm] at h ⊢
    omega)
  have hpair : ({r,s} : Finset M.Vert).card = 2 := by simp [hrs]
  have hc : S.card + 2 = M.verts.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ {r,s})
    rw [hpair, Finset.card_univ, Fintype.card_coe] at h
    exact h
  have hct : T.card + 2 = S.card := by
    have h1 : T.card + 1 = (S.erase x).card := Finset.card_erase_add_one hvS'
    have h2 := Finset.card_erase_add_one hxS
    omega
  have hpot : M.potential S = M.excess + 12 - ((M.load r : ℤ) + M.load s) := by
    simpa [S, pair_edges M.Y hrs, hrs, hna] using marked_pot M {r,s}
  have hpot' : M.potential {x,v} = 10 := by
    unfold LoadedMinFailure.potential
    norm_num [hxv.ne, pair_edges M.Y hxv.ne, hxv, show M.demand x = 1 from hx,
      show M.demand v = 2 from hv]
  have hem (i) (hi : i ∈ E ∪ L) : i ∈ T ∧ M.Y.Adj r i ∧ M.Y.Adj s i := by
    rcases Finset.mem_union.mp hi with hh | hh
    · obtain ⟨h1,h2,h3,h4⟩ := he _ hh
      exact ⟨(ht i).mpr ⟨h1,h2,h3.ne',h4.ne'⟩,h3,h4⟩
    obtain ⟨h1,h2,h3,h4,_⟩ := hd _ hh
    exact ⟨(ht i).mpr ⟨h1,h2,h3.ne',h4.ne'⟩,h3,h4⟩
  have qe (i) (hi : i ∈ T) : q i =
      M.load i + degIn M.Y {r,s} i - (if i ∈ E ∪ L then 1 else 0) := by
    obtain ⟨h1,h2,_⟩ := (ht _).mp hi
    simp [q,K,h1,h2]
  obtain ⟨R,hr,hch,hlo,hH,hc'⟩ := marked_part M S T {x,v} (E ∪ L) q (by omega)
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (by
      ext i
      simp only [T, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      grind only) (by have := hp.1; omega) (fun i hi => (hem i hi).1)
    (Or.inl ⟨by omega,by have := hp.2.2.1; omega⟩) (by
      intro i hi
      rw [qe _ hi]
      have h := hdeg i
      have := hq i
      rw [pair_deg M.Y hrs] at h ⊢
      by_cases hi' : i ∈ E ∪ L
      · have ha := (hem i hi').2
        simp [ha.1,ha.2,hi'] at h ⊢
        omega
      simp only [hi', ↓reduceIte]
      split_ifs at h ⊢ <;> omega) hfv
  exact ⟨R,hlo,by omega,fun u => by rw [hr, ht],
    fun i => (hch i).trans (qe _ (hr ▸ i.property)), hc'⟩

end

/-- **Lemma: Master Lemma M3 — Single and Two-Stage Nonedge Mergers
    with Common-Clique Suppression.** -/
theorem master_nonedge_merger_suppression {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    -- Common-pair merger at a (1, 2)-demand edge xv with optional fourth clique vertex E₀:
    ∀ (x v r s : M.Vert) (E₀ : Finset M.Vert),
      M.IsUnitVert x → M.IsDoubleVert v → M.Y.Adj x v →
      r ≠ s → ¬ M.Y.Adj r s →
      M.Y.Adj x r → M.Y.Adj x s → M.Y.Adj v r → M.Y.Adj v s →
      E₀.card ≤ 1 →
      (∀ e ∈ E₀, e ≠ x ∧ e ≠ v ∧ M.Y.Adj r e ∧ M.Y.Adj s e ∧ M.Y.Adj x e ∧ M.Y.Adj v e) →
      M.IsIsolatedUnit x ∧
      (M.load r : ℤ) + (M.load s : ℤ) ≤ M.excess - 10 - (E₀.card : ℤ) ∧
      (∀ w : M.Vert, w ≠ r → w ≠ s → M.IsDoubleVert w → ¬ (M.Y.Adj x w ∧ M.Y.Adj v w)) ∧
      ∃ R : ProperChargedRestriction M,
        12 ≤ R.H ∧ R.H ≤ 13 - (E₀.card : ℤ) ∧
        R.H = M.excess + 2 - ((M.load r : ℤ) + (M.load s : ℤ)) - (E₀.card : ℤ) ∧
        (∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ v ∧ u ≠ r ∧ u ≠ s) ∧
        (∀ u : R.FVert,
          R.charge u =
            M.load u.1 + (if M.Y.Adj r u.1 then 1 else 0) + (if M.Y.Adj s u.1 then 1 else 0) -
              (if u.1 ∈ E₀ then 1 else 0)) ∧
        (M.load r = 0 → M.load s = 0 → E₀ = ∅ →
          ∀ u : R.FVert, R.IsCUnit u → ¬ (M.Y.Adj r u.1 ∧ M.Y.Adj s u.1)) := by
  classical
  intro x v r s E hx hv hxv hrs hna hxr hxs hvr hvs hcard he
  have hp := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have hcl : M.Y.IsClique (↑(insert x (insert v E)) : Set M.Vert) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_insert] at hi hj
    rcases hi with rfl | rfl | hi <;> rcases hj with rfl | rfl | hj
    · exact (hij rfl).elim
    · exact hxv
    · exact (he _ hj).2.2.2.2.1
    · exact hxv.symm
    · exact (hij rfl).elim
    · exact (he _ hj).2.2.2.2.2
    · exact (he _ hi).2.2.2.2.1.symm
    · exact (he _ hi).2.2.2.2.2.symm
    · exact (hij (Finset.card_le_one.mp hcard _ hi _ hj)).elim
  obtain ⟨R,hlo,hH,hR,hq,hc⟩ := merge_part M x v r s E ∅ hx hv hxv hrs hna
    hxr hxs hvr hvs hcl (by simp) (by
      intro i hi
      obtain ⟨h1,h2,h3,h4,_⟩ := he _ hi
      exact ⟨h1,h2,h3,h4⟩) (by simp)
  simp only [Finset.union_empty] at hH hq hc
  have h11 := hp.2.2.1
  have pos (i : R.FVert) : 1 ≤ R.cDemand i := R.pos_demands i
  refine ⟨⟨hx, ?_⟩, by omega, ?_, R, hlo, by omega, hH, hR, ?_, ?_⟩
  · intro i hi hxi
    have hvi := (short_clique_boundary M).2 _ _ hx hi hxi |>.1 v hv
    have hir : i ≠ r := fun h => hvi ⟨hxv,h ▸ hvr.symm⟩
    have his : i ≠ s := fun h => hvi ⟨hxv,h ▸ hvs.symm⟩
    have hiv : i ≠ v := by
      intro h
      subst i
      exact (by decide : (1 : ℤ) ≠ 2) ((show M.demand v = 1 from hi).symm.trans hv)
    let w : R.FVert := ⟨i,(hR i).mpr ⟨hxi.ne',hiv,hir,his⟩⟩
    have h := pos w
    rw [hc, pair_deg M.Y hxv.ne] at h
    simp only [w, show M.demand i = 1 from hi, hxi, ↓reduceIte] at h
    split_ifs at h <;> omega
  · rintro i hir his hi ⟨hxi,hvi⟩
    let w : R.FVert := ⟨i,(hR i).mpr ⟨hxi.ne',hvi.ne',hir,his⟩⟩
    have h := pos w
    rw [hc, pair_deg M.Y hxv.ne] at h
    simp only [w, show M.demand i = 2 from hi, hxi, hvi, ↓reduceIte] at h
    split_ifs at h <;> omega
  · intro i
    rw [hq, pair_deg M.Y hrs, add_assoc]
  · rintro hr hs hE i hi ⟨hri,hsi⟩
    obtain ⟨hix,hiv,hir,his⟩ := (hR _).mp i.property
    have hcl' : M.Y.IsClique (↑(insert x (insert v (∅ : Finset M.Vert))) : Set M.Vert) :=
      hE ▸ hcl
    obtain ⟨R',_,_,hR',_,hc'⟩ := merge_part M x v r s ∅ {i.val} hx hv hxv hrs hna
      hxr hxs hvr hvs hcl' (by simp) (by simp) (by
        intro j hj
        have hji : j = i.val := Finset.mem_singleton.mp hj
        subst j
        exact ⟨hix,hiv,hri,hsi,by simp,hr,hs⟩)
    let j : R'.FVert := ⟨i.val,(hR' _).mpr ⟨hix,hiv,hir,his⟩⟩
    have hj : 1 ≤ R'.cDemand j := R'.pos_demands j
    have hu : R.cDemand i = 1 := hi
    rw [hc] at hu
    rw [hc'] at hj
    simp only [hE, Finset.notMem_empty, ↓reduceIte] at hu
    simp only [j, Finset.empty_union, Finset.mem_singleton, ↓reduceIte] at hj
    omega

/-! ### Diagonal evaluation of contact polynomials -/
section
open Polynomial
variable {R : Type*} [CommRing R]

private theorem poly_tail (P : R[X]) (m : ℕ) (h : P.natDegree = m) (hp : P.Monic)
    (i : ℕ) (hi : m < i) :
    (X * P - X ^ (m+1)).coeff i = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [coeff_sub, coeff_X_mul, coeff_X_pow]
    by_cases he : i = m
    · subst i
      rw [ite_eq_left rfl, ← h, hp.coeff_natDegree, sub_self]
    · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_self]

/- Remove the two boundary powers from the failed bivariate polynomial. The
remainder lies inside the cap box and vanishes. Evaluating on the diagonal then
relates the two boundary terms, even over a coefficient ring with zero divisors. -/
set_option maxHeartbeats 450000 in
private theorem contact_diagonal (P Q : R[X]) (r : R) (m n : ℕ)
    (hp : P.Monic) (hq : Q.Monic) (hm : P.natDegree = m) (hn : Q.natDegree = n)
    (hf : (C (X : R[X]) - X) * C P * Q.map C * C (C r) ∈
      Ideal.span ({C (X ^ (m + 1)), X ^ (n + 1)} : Set R[X][X])) :
    X ^ (m + 1) * Q * C r = X ^ (n + 1) * P * C r := by
  let I := Ideal.span ({C (X ^ (m + 1)), X ^ (n + 1)} : Set R[X][X])
  let P' := X * P - X ^ (m+1)
  let Q' := X * Q - X ^ (n+1)
  let T := C P' * Q.map C * C (C r) - C P * Q'.map C * C (C r)
  have ht : T ∈ I := by
    have h1 : C (X ^ (m+1)) ∈ I := Ideal.subset_span (by simp)
    have h2 : X ^ (n+1) ∈ I := Ideal.subset_span (by simp)
    have h3 : (C (X : R[X]) - X) * C P * Q.map C * C (C r) -
        Q.map C * C (C r) * C (X ^ (m+1)) + C P * C (C r) * X ^ (n+1) ∈ I :=
      I.add_mem (I.sub_mem hf (I.mul_mem_left _ h1)) (I.mul_mem_left _ h2)
    suffices T = (C (X : R[X]) - X) * C P * Q.map C * C (C r) -
        Q.map C * C (C r) * C (X ^ (m+1)) + C P * C (C r) * X ^ (n+1) by rwa [this]
    unfold T P' Q'
    rw [_root_.map_sub, _root_.map_mul, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X]
    ring
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp ht
  have hzero : T = 0 := by
    ext i j
    by_cases h : i ≤ n ∧ j ≤ m
    · rw [← hab, coeff_add, coeff_mul_C, coeff_mul_X_pow', ite_eq_right (by omega),
        add_zero, coeff_mul_X_pow', ite_eq_right (by omega)]
      simp
    · simp only [T, coeff_sub, coeff_mul_C, coeff_C_mul, coeff_map, coeff_zero]
      by_cases hi : n < i
      · rw [show Q'.coeff i = 0 from poly_tail Q _ hn hq _ hi,
          coeff_eq_zero_of_natDegree_lt (p := Q) (by omega)]
        simp
      · have hj : m < j := by omega
        rw [show P'.coeff j = 0 from poly_tail P _ hm hp _ hj,
          coeff_eq_zero_of_natDegree_lt (p := P) (by omega)]
        simp
  have he := congrArg (eval (X : R[X])) hzero
  simp only [T, eval_sub, eval_mul, eval_C, eval_map, eval₂_C_X, eval_zero] at he
  unfold P' Q' at he
  apply sub_eq_zero.mp
  calc
    _ = -((X * P - X ^ (m+1)) * Q * C r - P * (X * Q - X ^ (n+1)) * C r) := by ring
    _ = 0 := by rw [he,neg_zero]

variable {A B : Type*} [Fintype A] [Fintype B]

private noncomputable def contacts (G : SimpleGraph A) (W : Set A) [Fintype W] (x : A) :=
  Finset.univ.filter fun w : W => G.Adj x w.val

private theorem contact_card (G : SimpleGraph A) (W : Set A) [Fintype W] {x y : A}
    (hxy : G.Adj x y) (hw : ∀ i, i ∈ W ↔ i ≠ x ∧ i ≠ y) :
    deg G x = (contacts G W x).card + 1 := by
  classical
  rw [deg_card, ← Finset.card_erase_add_one (a := y) (by simp [hxy])]
  congr 1
  symm
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_erase.mpr ⟨((hw _).mp i.2).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  intro i hi
  obtain ⟨hiy,hi⟩ := Finset.mem_erase.mp hi
  have ha := (Finset.mem_filter.mp hi).2
  exact ⟨⟨i,(hw _).mpr ⟨ha.ne',hiy⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩

private theorem factor_two (G : SimpleGraph A) (W : Set A) [Fintype W] {x y : A}
    (hxy : G.Adj x y) (hw : ∀ i, i ∈ W ↔ i ≠ x ∧ i ≠ y)
    (ω : EdgeOrientation (G.induce W)) (f : A → R) :
    ∃ ω' : EdgeOrientation G, gval ω' f =
      (f x - f y) * (∏ i ∈ contacts G W x, (f x - f i.val)) *
      (∏ i ∈ contacts G W y, (f y - f i.val)) * gval ω (fun i => f i.val) := by
  classical
  let S : Set A := {i | i ≠ x}
  let u : S := ⟨y,hxy.ne'⟩
  let e : G.induce S ↪g G := Embedding.induce _
  let g : G.induce W ↪g G.induce S :=
    { toFun := fun i => ⟨i.val,((hw _).mp i.2).1⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (Subtype.val : S → A) h)
      map_rel_iff' := Iff.rfl }
  have hg (i) : g i ≠ u := fun h => ((hw _).mp i.2).2 (congrArg Subtype.val h)
  have hgs (i : S) (hi : i ≠ u) : ∃ w, g w = i :=
    ⟨⟨i.val, (hw _).mpr ⟨i.2, fun h => hi (Subtype.ext h)⟩⟩,rfl⟩
  obtain ⟨ω₁,h₁⟩ := factor_one g u hg hgs ω (f ∘ e)
  obtain ⟨ω₂,h₂⟩ := factor_one e x (fun i => i.2)
    (fun i hi => ⟨⟨i,hi⟩,rfl⟩) ω₁ f
  refine ⟨ω₂, ?_⟩
  let N := Finset.univ.filter fun i => G.Adj x (e i)
  have hu : u ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy⟩
  have he : ∏ i ∈ contacts G W x, (f x - f i.val) =
      ∏ i ∈ N.erase u, (f x - f (e i)) := by
    apply Finset.prod_bij (fun i _ => g i)
    · intro i hi
      exact Finset.mem_erase.mpr ⟨hg _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩⟩
    · exact fun _ _ _ _ h => g.injective h
    · intro i hi
      obtain ⟨hiu,hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨w,rfl⟩ := hgs _ hiu
      exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,rfl⟩
    exact fun _ _ => rfl
  rw [h₂,h₁,← Finset.mul_prod_erase N _ hu, ← he]
  change _ * ((∏ i ∈ contacts G W y, (f y - f i.val)) * gval ω (fun i => f i.val)) = _
  rw [← mul_assoc]
  rfl

private noncomputable def rootsPoly {ι : Type*} (f : ι → R) (S : Finset ι) : R[X] :=
  ∏ i ∈ S, (X - C (f i))

private theorem diagonal_graph [Algebra ℚ R] [Nontrivial R]
    (G : SimpleGraph A) (W : Set A) [Fintype W] {x y : A}
    (hxy : G.Adj x y) (hw : ∀ i, i ∈ W ↔ i ≠ x ∧ i ≠ y)
    (a : A → ℕ) (hf : GraphCapFails G a)
    (hx : deg G x ≤ a x + 1) (hy : deg G y ≤ a y + 1)
    (ω : EdgeOrientation (G.induce W)) (z : W → R)
    (hz : ∀ i, z i ^ (a i.val + 1) = 0) :
    X ^ (deg G x) * rootsPoly z (contacts G W y) * C (gval ω z) =
      X ^ (deg G y) * rootsPoly z (contacts G W x) * C (gval ω z) := by
  classical
  let f (i : A) : R[X][X] :=
    if h : i ∈ W then C (C (z ⟨i,h⟩)) else if i = x then C X else X
  have fx : f x = C X := by simp [f,hw]
  have fy : f y = X := by simp [f,hw,hxy.ne']
  have fw (i : W) : f i.val = C (C (z i)) := by simp [f,i.property]
  let I := Ideal.span ({C (X ^ deg G x), X ^ deg G y} : Set R[X][X])
  have hcap (i : A) : f i ^ (a i + 1) ∈ I := by
    by_cases hi : i = x
    · subst i
      rw [fx, ← _root_.map_pow, ← Nat.add_sub_of_le hx, pow_add, _root_.map_mul]
      exact I.mul_mem_right _ (Ideal.subset_span (by simp))
    by_cases hi' : i = y
    · subst i
      rw [fy, ← Nat.add_sub_of_le hy, pow_add]
      exact I.mul_mem_right _ (Ideal.subset_span (by simp))
    let w : W := ⟨i,(hw i).mpr ⟨hi,hi'⟩⟩
    change f w.val ^ (a w.val + 1) ∈ I
    rw [fw,← _root_.map_pow,← _root_.map_pow,hz,map_zero,map_zero]
    exact I.zero_mem
  obtain ⟨ω',hω⟩ := factor_two G W hxy hw ω f
  have hmem := val_in_ideal G a hf I f hcap ω'
  have hv : gval ω (fun i => f i.val) = C (C (gval ω z)) := by
    simp only [gval,fw,_root_.map_prod,_root_.map_sub]
  rw [hω, fx, fy, hv] at hmem
  have hx' := contact_card G W hxy hw
  have hy' := contact_card G W hxy.symm (fun i => (hw i).trans and_comm)
  unfold I at hmem
  rw [hx',hy'] at hmem ⊢
  apply contact_diagonal _ _ _ _ _ (monic_prod_X_sub_C z _) (monic_prod_X_sub_C z _)
    (natDegree_finsetProd_X_sub_C_eq_card _ _) (natDegree_finsetProd_X_sub_C_eq_card _ _)
  simpa only [rootsPoly, fw, _root_.map_prod, _root_.map_sub, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hmem

/-- Cancel the common monic factors before comparing the lowest powers. -/
private theorem compare_products {ι : Type*} [DecidableEq ι] (z : ι → R)
    (r : R) (S T K : Finset ι) (hs : K ⊆ S) (ht : K ⊆ T)
    (he : X ^ (S.card+1) * rootsPoly z T * C r =
      X ^ (T.card+1) * rootsPoly z S * C r)
    (hn : (∏ i ∈ S \ K, z i) * r ≠ 0) :
    S.card ≤ T.card ∧ (S.card = T.card → (∏ i ∈ T \ K, z i) * r ≠ 0) := by
  have fac (U : Finset ι) (h : K ⊆ U) :
      rootsPoly z U = rootsPoly z (U \ K) * rootsPoly z K :=
    (Finset.prod_sdiff h).symm
  rw [fac S hs,fac T ht] at he
  have hcancel : X ^ (S.card+1) * rootsPoly z (T \ K) * C r =
      X ^ (T.card+1) * rootsPoly z (S \ K) * C r := by
    apply (monic_prod_X_sub_C z K).isRegular.1
    change rootsPoly z K * _ = rootsPoly z K * _
    calc
      _ = X ^ (S.card+1) * (rootsPoly z (T \ K) * rootsPoly z K) * C r := by ring
      _ = _ := he
      _ = _ := by ring
  have ev (U : Finset ι) : eval 0 (rootsPoly z U * C r) =
      (-1 : R) ^ U.card * ((∏ i ∈ U, z i) * r) := by
    simp [rootsPoly, eval_prod]
    simp_rw [← neg_one_mul (z _)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
  have hv : eval 0 (rootsPoly z (S \ K) * C r) ≠ 0 := by
    rw [ev]
    exact fun h => hn ((isUnit_one.neg.pow _).mul_right_eq_zero.mp h)
  rw [mul_assoc, mul_assoc (X ^ (T.card+1))] at hcancel
  constructor
  · by_contra! hlt
    have h : S.card + 1 = T.card + 1 + (S.card - T.card) := by omega
    rw [h, pow_add, mul_assoc] at hcancel
    have he' := (monic_X_pow (R := R) (T.card+1)).isRegular.1 hcancel
    apply hv
    rw [← he',eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul]
  intro h
  rw [h] at hcancel
  have he' := (monic_X_pow (R := R) (T.card+1)).isRegular.1 hcancel
  intro hz
  apply hv
  rw [← he',ev,hz,mul_zero]

/-- Restore the other clique vertices in descending enumeration order. Each
restored vertex still lacks the two endpoints and every earlier clique vertex. -/
private theorem grow_survival [DecidableEq A] (G : SimpleGraph A) (b : A → ℕ)
    (U : Finset A) (x y : A) (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (hcl : G.IsClique (U : Set A))
    (enum : Fin (U.card - 2) ≃ {u : A // u ∈ (U.erase x).erase y})
    (hd : ∀ i, deg G (enum i).val ≤ b (enum i).val + i.val + 2)
    (hs : GraphCapSurvivesInt (G.induce (U : Set A)ᶜ) (fun w => b w.val))
    (T : Finset A) (ht : Uᶜ ⊆ T) (hx' : x ∉ T) (hy' : y ∉ T) :
    GraphCapSurvivesInt (G.induce (T : Set A)) (fun w => b w.val) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T = Uᶜ
    · subst T
      let e : G.induce (U : Set A)ᶜ ≃g G.induce (↑Uᶜ : Set A) :=
        { toFun := fun i => ⟨i.1, Finset.mem_compl.mpr i.2⟩
          invFun := fun i => ⟨i.1, Finset.mem_compl.mp i.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact transport_survival (a := fun w => b w.1) e (fun _ => rfl) hs
    let F := Finset.univ.filter (fun i => (enum i).val ∈ T)
    have hF : F.Nonempty := by
      have hnt : ¬ T ⊆ Uᶜ := fun h => he (Finset.Subset.antisymm h ht)
      obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp hnt
      have hmem : i ∈ (U.erase x).erase y := by
        simp only [Finset.mem_erase]
        exact ⟨fun h => hy' (h ▸ hi),fun h => hx' (h ▸ hi), by simpa using hni⟩
      obtain ⟨j,hj⟩ := enum.surjective ⟨i,hmem⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj]; exact hi⟩⟩
    obtain ⟨r,hr,hmin⟩ := F.exists_min_image Fin.val hF
    let v := (enum r).val
    have hv : v ∈ T := (Finset.mem_filter.mp hr).2
    have hvU : v ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (enum r).2)
    have hsub : Uᶜ ⊆ T.erase v := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_compl.mp hi) (h ▸ hvU),ht hi⟩
    have ht' := ih (T.erase v) (Finset.erase_ssubset hv) hsub
      (fun h => hx' (Finset.mem_of_mem_erase h)) (fun h => hy' (Finset.mem_of_mem_erase h))
    have hdeg : degIn G (T.erase v) v ≤ b v := by
      let N := (Finset.univ \ (T.erase v)).filter (G.Adj v)
      have hmem (i : A) (hi : i ∈ U) (hi' : i ∉ T) : i ∈ N := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => hi' (Finset.mem_of_mem_erase h)⟩, hcl hvU hi (fun h => hi' (h ▸ hv))⟩
      have hxn := hmem x hx hx'
      have hyn := Finset.mem_erase.mpr ⟨hne.symm, hmem y hy hy'⟩
      let f (i : Fin r.val) := (enum (i.castLE r.isLt.le)).val
      have hf (i : Fin r.val) : f i ∈ (N.erase x).erase y := by
        let j := i.castLE r.isLt.le
        have he := (enum j).2
        obtain ⟨h1,h2,h3⟩ := (show f i ≠ y ∧ f i ≠ x ∧ f i ∈ U from by
          simp only [Finset.mem_erase] at he; exact he)
        refine Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, hmem _ h3 ?_⟩⟩
        intro hm
        exact i.isLt.not_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩))
      have hle := Fintype.card_le_of_injective
        (fun i => (⟨f i,hf i⟩ : ↥((N.erase x).erase y))) (by
          intro i j hij
          have h : f i = f j := congrArg (Subtype.val : ↥((N.erase x).erase y) → A) hij
          have h' := enum.injective (Subtype.ext h : enum (i.castLE r.isLt.le) =
            enum (j.castLE r.isLt.le))
          exact Fin.ext (congrArg (@Fin.val (U.card - 2)) h'))
      rw [Fintype.card_fin, Fintype.card_coe] at hle
      have h1 := Finset.card_erase_add_one hxn
      have h2 := Finset.card_erase_add_one hyn
      have he := degIn_sdiff G (Finset.subset_univ (T.erase v)) v
      rw [degIn_univ, degIn_card] at he
      change N.card + degIn G (T.erase v) v = deg G v at he
      have hh : deg G v ≤ b v + r.val + 2 := hd r
      omega
    have h := extend_survival (G := G) (a := b) (S := T.erase v) ht' v
      (Finset.notMem_erase _ _) hdeg
    rwa [Finset.insert_erase hv] at h

set_option maxHeartbeats 600000 in
private theorem one_direction [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ)
    (U : Finset A) (x y : A)
    (hf : GraphCapFails G a) (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (hcl : G.IsClique (U : Set A))
    (hdx : deg G x ≤ a x + 1) (hdy : deg G y ≤ a y + 1)
    (enum : Fin (U.card - 2) ≃ {u : A // u ∈ (U.erase x).erase y})
    (hd : ∀ i, deg G (enum i).val ≤ a (enum i).val + i.val + 2)
    (hs : GraphCapSurvivesInt (G.induce (U : Set A)ᶜ)
      (fun w => (a w.val : ℤ) - if G.Adj x w.val then 1 else 0)) :
    deg G x ≤ deg G y ∧ (deg G x = deg G y →
      ∀ i, i ∉ U → G.Adj y i → 0 < a i) := by
  classical
  let T := Finset.univ \ {x,y}
  let W : Set A := T
  have hw (i) : i ∈ W ↔ i ≠ x ∧ i ≠ y := by simp [W,T]
  let b (i : A) := a i - if i ∉ U ∧ G.Adj x i then 1 else 0
  have hb (w : ↥((U : Set A)ᶜ)) :
      (b w.val : ℤ) = (a w.val : ℤ) - if G.Adj x w.val then 1 else 0 := by
    have hp := hs.1 w
    have hn : w.val ∉ U := w.2
    simp only [b, hn, not_false_eq_true, true_and]
    dsimp only at hp
    split_ifs at hp ⊢ <;> omega
  have hb' : GraphCapSurvivesInt (G.induce (U : Set A)ᶜ) (fun w => b w.val) := by
    rw [funext hb]
    exact hs
  have hg : GraphCapSurvivesInt (G.induce W) (fun i => b i.val) := by
    apply grow_survival G b U x y hx hy hne hcl enum _ hb' T
    · intro i hi
      have hi' := Finset.mem_compl.mp hi
      exact (hw i).mpr ⟨fun h => hi' (h ▸ hx),fun h => hi' (h ▸ hy)⟩
    · simp [T]
    · simp [T]
    · intro i
      have hi := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (enum i).property)
      simpa [b,hi] using hd i
  let K := Finset.univ.filter (fun i : W => i.val ∈ U)
  let S := contacts G W x
  let S' := contacts G W y
  have hsK : K ⊆ S := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hcl hx (Finset.mem_filter.mp hi).2 ((hw _).mp i.2).1.symm⟩
  have hsK' : K ⊆ S' := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hcl hy (Finset.mem_filter.mp hi).2 ((hw _).mp i.2).2.symm⟩
  let I := cappedIdeal (fun i : W => a i.val)
  let z (i : W) := Ideal.Quotient.mk I (MvPolynomial.X i)
  let ω := orient (G.induce W)
  have hz (i : W) : z i ^ (a i.val+1) = 0 := by
    unfold z
    rw [← _root_.map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i,rfl⟩
  have hprod : (∏ i ∈ S \ K, z i) * gval ω z ≠ 0 := by
    apply residue_nonzero (G.induce W) (fun i => a i.val) (fun i => b i.val)
      (S \ K) _ hg ω
    intro i
    by_cases hi : i.val ∈ U
    · simp [b,K,hi]
    have h := hb ⟨i.val,hi⟩
    change (b i.val : ℤ) = (a i.val : ℤ) - _ at h
    simp only [S, contacts, K, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      hi,not_false_eq_true,and_true]
    split_ifs at h ⊢ <;> omega
  have : Nontrivial (MvPolynomial W ℚ ⧸ I) := ⟨_,_,hprod⟩
  have hxy := hcl hx hy hne
  let : Algebra ℚ (MvPolynomial W ℚ ⧸ I) :=
    ((Ideal.Quotient.mk I).comp MvPolynomial.C).toAlgebra
  have hdiag := diagonal_graph G W hxy hw a hf hdx hdy ω z hz
  have hcx : deg G x = S.card + 1 := contact_card G W hxy hw
  have hcy : deg G y = S'.card + 1 := contact_card G W hxy.symm (fun i => (hw i).trans and_comm)
  rw [hcx,hcy] at hdiag
  obtain ⟨hle,hpos⟩ := compare_products z _ S S' K hsK hsK' hdiag hprod
  refine ⟨by omega, ?_⟩
  intro he i hi hai
  let j : W := ⟨i,(hw i).mpr ⟨fun h => hi (h ▸ hx),fun h => hi (h ▸ hy)⟩⟩
  have hj : j ∈ S' \ K := by
    simp [S',contacts,j,K,hai,hi]
  by_contra! hzero
  have hzj := hz j
  have he0 : a j.val = 0 := Nat.eq_zero_of_le_zero hzero
  rw [he0,zero_add,pow_one] at hzj
  exact hpos (by omega) (by rw [Finset.prod_eq_zero hj hzj,zero_mul])

private theorem zero_one (G : SimpleGraph A) (a : A → ℤ) (z : A)
    (hn : ∀ i, 0 ≤ a i)
    (hs : GraphCapSurvivesInt (G.induce ((↑({z} : Finset A) : Set A)ᶜ))
      (fun w => a w.val - (if G.Adj z w.val then 1 else 0))) :
    GraphCapSurvivesInt G a := by
  classical
  let b (i) := (a i).toNat
  have he (i) : (b i : ℤ) = a i := Int.toNat_of_nonneg (hn i)
  rw [← funext he]
  apply survives_of_not_fails
  intro hf
  let W := ((↑({z} : Finset A) : Set A)ᶜ)
  let N := Finset.univ.filter (fun i : W => G.Adj z i.val)
  let c (i : W) := (a i.val - if G.Adj z i.val then 1 else 0).toNat
  have hc (i : W) : (c i : ℤ) = a i.val - if G.Adj z i.val then 1 else 0 :=
    Int.toNat_of_nonneg (hs.1 i)
  have hsurv : GraphCapSurvivesInt (G.induce W) (fun i => c i) := by
    rw [funext hc]
    exact hs
  let I := cappedIdeal (fun i : W => b i.val)
  let f := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
  let ω := orient (G.induce W)
  have hprod : (∏ i ∈ N, f i) * gval ω f ≠ 0 := by
    apply residue_nonzero (G.induce W) (fun i => b i.val) c N _ hsurv ω
    intro i
    have h := hc i
    have h' := he i.val
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs at h ⊢ <;> omega
  obtain ⟨p,hp⟩ := vertex_slice G b z W (by simp [W]) hf ω
  have hev := congrArg (eval 0) hp
  simp only [eval_mul,eval_prod,eval_sub,eval_X,eval_C,eval_pow,zero_pow (Nat.succ_ne_zero _),
    zero_mul,zero_sub] at hev
  change (∏ i ∈ N, -f i) * gval ω f = 0 at hev
  simp_rw [← neg_one_mul (f _)] at hev
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc] at hev
  exact hprod ((isUnit_one.neg.pow _).mul_right_eq_zero.mp hev)

private theorem zero_outside [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ)
    (U : Finset A) (x z : A) (hz : z ∉ U) (hn : ¬ G.Adj x z)
    (hs : GraphCapSurvivesInt (G.induce (U : Set A)ᶜ)
      (fun w => (a w.val : ℤ) - if G.Adj x w.val then 1 else 0))
    (hs' : GraphCapSurvivesInt (G.induce {i | i ∉ U ∧ i ≠ z})
      (fun w => (a w.val : ℤ) - (if G.Adj x w.val then 1 else 0) -
        (if G.Adj z w.val then 1 else 0))) :
    GraphCapSurvivesInt (G.induce (U : Set A)ᶜ)
      (fun w => ((if w.val = z then 0 else a w.val : ℕ) : ℤ) -
        (if G.Adj x w.val then 1 else 0)) := by
  classical
  let E := (U : Set A)ᶜ
  let u : E := ⟨z,hz⟩
  let B := ((↑({u} : Finset E) : Set E)ᶜ)
  let T : Set A := {i | i ∉ U ∧ i ≠ z}
  let e : G.induce T ≃g (G.induce E).induce B :=
    { toFun := fun i => ⟨⟨i.val,i.2.1⟩,fun h =>
        i.2.2 (congrArg (Subtype.val : E → A) (Finset.mem_singleton.mp h))⟩
      invFun := fun i => ⟨i.val.val, i.val.2, fun h => i.2
        (Finset.mem_singleton.mpr (Subtype.ext h))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  apply zero_one _ _ u
  · intro i
    by_cases hi : i.val = z
    · simp [hi,hn]
    simpa [hi] using hs.1 i
  · have h := transport_survival (a := fun w => (a w.val : ℤ) -
        (if G.Adj x w.val then 1 else 0) - (if G.Adj z w.val then 1 else 0))
        (b := fun w => ((if w.val.val = z then 0 else a w.val.val : ℕ) : ℤ) -
          (if G.Adj x w.val.val then 1 else 0) - (if G.Adj z w.val.val then 1 else 0))
        e (by
          intro i
          have hi : i.val ≠ z := i.2.2
          simp only [show (e i).val.val = i.val from rfl, hi, ↓reduceIte]) hs'
    convert! h using 1

/- Equality of degrees and specialization at a nonneighbor give both inclusions. -/
set_option maxHeartbeats 500000 in
private theorem contact_result [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ)
    (U : Finset A) (x y : A)
    (hf : GraphCapFails G a) (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (hcl : G.IsClique (U : Set A))
    (hdx : deg G x ≤ a x + 1) (hdy : deg G y ≤ a y + 1)
    (enum : Fin (U.card - 2) ≃ {u : A // u ∈ (U.erase x).erase y})
    (hd : ∀ i, deg G (enum i).val ≤ a (enum i).val + i.val + 2)
    (hs : GraphCapSurvivesInt (G.induce (U : Set A)ᶜ)
      (fun w => (a w.val : ℤ) - if G.Adj x w.val then 1 else 0))
    (ht : GraphCapSurvivesInt (G.induce (U : Set A)ᶜ)
      (fun w => (a w.val : ℤ) - if G.Adj y w.val then 1 else 0))
    (hz : ∀ z, z ∉ U → ¬ G.Adj x z →
      GraphCapSurvivesInt (G.induce {i | i ∉ U ∧ i ≠ z})
        (fun w => (a w.val : ℤ) - (if G.Adj x w.val then 1 else 0) -
          (if G.Adj z w.val then 1 else 0))) :
    ∀ z, z ∉ U → (G.Adj x z ↔ G.Adj y z) := by
  classical
  have hxy : G.Adj x y := hcl hx hy hne
  let e : ↥((U.erase x).erase y) ≃ ↥((U.erase y).erase x) :=
    Equiv.subtypeEquivRight (fun i => by rw [Finset.erase_right_comm])
  have he : deg G x = deg G y := le_antisymm
    (one_direction G a U x y hf hx hy hne hcl hdx hdy enum hd hs).1
    (one_direction G a U y x hf hy hx hne.symm hcl hdy hdx (enum.trans e) hd ht).1
  have hsub (z : A) (hn : z ∉ U) (hyz : G.Adj y z) : G.Adj x z := by
    by_contra hn'
    let b (i : A) := if i = z then 0 else a i
    have hbu (i) (hi : i ∈ U) : b i = a i :=
      ite_eq_right (fun h : i = z => hn (h ▸ hi))
    have hfail : GraphCapFails G b := by
      intro ω t h
      apply hf ω t
      intro i
      exact (h i).trans (by unfold b; split <;> omega)
    have hh := one_direction G b U x y hfail hx hy hne hcl (by rwa [hbu x hx])
      (by rwa [hbu y hy]) enum (by
        intro i
        rw [hbu _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (enum i).2))]
        exact hd i) (zero_outside G a U x z hn hn' hs (hz z hn hn'))
    have := hh.2 he z hn hyz
    simp [b] at this
  let S := (Finset.univ.filter (G.Adj x)).erase y
  let T := (Finset.univ.filter (G.Adj y)).erase x
  have hts : T ⊆ S := by
    intro i hi
    obtain ⟨hix,hi⟩ := Finset.mem_erase.mp hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_erase.mpr ⟨h.ne',Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      if hu : i ∈ U then hcl hx hu hix.symm else hsub _ hu h⟩⟩
  have heq : T = S := by
    apply Finset.eq_of_subset_of_card_le hts
    have h1 : S.card + 1 = deg G x := by
      rw [deg_card]
      exact Finset.card_erase_add_one (by simp [hxy])
    have h2 : T.card + 1 = deg G y := by
      rw [deg_card]
      exact Finset.card_erase_add_one (by simp [hxy.symm])
    omega
  intro z hn
  have hzx : z ≠ x := fun h => hn (h ▸ hx)
  have hzy : z ≠ y := fun h => hn (h ▸ hy)
  have hm : z ∈ S ↔ z ∈ T := by rw [heq]
  simpa [S,T,hzx,hzy] using hm

end

/-- **Lemma: Master Lemma M4 — Symmetric Diagonal Propagation and
    Euler-Derivation Contact Equality.** -/
theorem master_symmetric_contact_polynomial {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    -- Vandermonde / Euler-derivation exterior neighborhood equality on a (k + 1)-clique U:
    ∀ (F : Finset M.Vert) (Q : { v : M.Vert // v ∈ F } → ℕ)
      (U : Finset { v : M.Vert // v ∈ F }) (x y : { v : M.Vert // v ∈ F }),
      (∀ v, Q v ≤ 10) →
      GraphCapFails (M.Y.induce (F : Set M.Vert)) (fun v => 10 - Q v) →
      x ∈ U → y ∈ U → x ≠ y →
      (M.Y.induce (F : Set M.Vert)).IsClique (U : Set _) →
      (deg (M.Y.induce (F : Set M.Vert)) x : ℤ) + (Q x : ℤ) - 10 ≤ 1 →
      (deg (M.Y.induce (F : Set M.Vert)) y : ℤ) + (Q y : ℤ) - 10 ≤ 1 →
      (∃ enum : Fin (U.card - 2) ≃ { u : { v : M.Vert // v ∈ F } // u ∈ (U.erase x).erase y },
        ∀ r : Fin (U.card - 2),
          (deg (M.Y.induce (F : Set M.Vert)) (enum r).1 : ℤ) + (Q (enum r).1 : ℤ) - 10 ≤
            (r.1 : ℤ) + 2) →
      let E : Set { v : M.Vert // v ∈ F } := (U : Set _)ᶜ
      GraphCapSurvivesInt ((M.Y.induce (F : Set M.Vert)).induce E)
        (fun w => (10 - Q w.1 : ℤ) - (if (M.Y.induce (F : Set M.Vert)).Adj x w.1 then 1 else 0)) →
      GraphCapSurvivesInt ((M.Y.induce (F : Set M.Vert)).induce E)
        (fun w => (10 - Q w.1 : ℤ) - (if (M.Y.induce (F : Set M.Vert)).Adj y w.1 then 1 else 0)) →
      (∀ z : { v : M.Vert // v ∈ F }, z ∉ U → ¬ (M.Y.induce (F : Set M.Vert)).Adj x z →
        GraphCapSurvivesInt
          ((M.Y.induce (F : Set M.Vert)).induce { w | w ∉ U ∧ w ≠ z })
          (fun w => (10 - Q w.1 : ℤ) -
            (if (M.Y.induce (F : Set M.Vert)).Adj x w.1 then 1 else 0) -
            (if (M.Y.induce (F : Set M.Vert)).Adj z w.1 then 1 else 0))) →
      ∀ z : { v : M.Vert // v ∈ F }, z ∉ U →
        ((M.Y.induce (F : Set M.Vert)).Adj x z ↔ (M.Y.induce (F : Set M.Vert)).Adj y z) := by
  intro F Q U x y hq hf hx hy hne hcl hdx hdy hen
  obtain ⟨enum,hd⟩ := hen
  intro E hs ht hz
  let G := M.Y.induce (F : Set M.Vert)
  let a (i : F) := 10 - Q i
  have ha (i : F) : (a i : ℤ) = 10 - (Q i : ℤ) := by
    unfold a
    have := hq i
    omega
  refine contact_result G a U x y hf hx hy hne hcl ?_ ?_ enum ?_ ?_ ?_ ?_
  · change (deg G x : ℤ) + Q x - 10 ≤ 1 at hdx
    have := ha x
    omega
  · change (deg G y : ℤ) + Q y - 10 ≤ 1 at hdy
    have := ha y
    omega
  · intro i
    have h : (deg G (enum i).val : ℤ) + Q (enum i).val - 10 ≤ (i.val : ℤ) + 2 := hd i
    have := ha (enum i).val
    omega
  · convert! hs using 1
    funext w
    rw [ha]
    split <;> simp_all [G]
  · convert! ht using 1
    funext w
    rw [ha]
    split <;> simp_all [G]
  · intro z hn hna
    convert! hz z hn hna using 1
    funext w
    rw [ha]
    split_ifs <;> simp_all [G]


end EarthMoon
