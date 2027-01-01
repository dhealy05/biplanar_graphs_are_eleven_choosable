import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Maps
import EarthMoon.Regions.Base
import EarthMoon.Local.ExcessTwelveThirteen

/-!
# Preliminary Two-Center Owner Assignments and Remaining Deficit Inequalities

Main declarations:
- `EarthMoon.preliminary_owner_assignments`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

/-- The four pairwise-disjoint preliminary assignment families for positive-deficit units
    `x ∈ L \ (E₀ ∪ J)` with `|N_Y(x) ∩ T| ≤ 2` (`EarthMoon.preliminary_owner_assignments`, part 2). -/
structure PreliminaryClassification {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) where
  /-- Units assigned to an unloaded `4`-double path (`32 × 1/16 = 2`). -/
  fourPathOwners : Finset M.Vert
  /-- Units assigned to a `t ∈ {8, 9}` identical-exterior double triangle `H_x`. -/
  identTriOwners : Finset M.Vert
  /-- Preliminary unit-cost triple reservations `(owner x, center z)` with `p_x ≥ 3`. -/
  prelimReservations : Finset (M.Vert × M.Vert)
  /-- Preliminary six-contact groups `(owner x, center z)` with `p_x = 0` and a double triangle. -/
  sixContactGroups : Finset (M.Vert × M.Vert)
  /-- Every positive-deficit unit in `L \ (E₀ ∪ J)` with `≤ 2` active neighbors is covered: -/
  exhausts_le_two_centers :
    ∀ x ∈ M.units, x ∉ C.setE0 → x ∉ C.setJ → 0 < C.deficit x →
      (M.centers.filter (M.Y.Adj x)).card ≤ 2 →
      x ∈ fourPathOwners ∨ x ∈ identTriOwners ∨
      C.deficit x ≤ (prelimReservations.filter (fun p => p.1 = x)).card ∨
      C.deficit x ≤ (sixContactGroups.filter (fun p => p.1 = x)).card
  /-- Structural witness for every preliminary `6`-contact group `(x, z)`: `b_z ≥ 4`, `p_x = 0`,
      `x` isolated, `|N_Y(x) ∩ T| = 2`, and `z` is complete to two anticomplete `3`-double runs at
      `x` at least one of which is a triangle `A ⊆ N_Y(x) ∩ N_Y(z) ∩ W`. -/
  sixContact_has_triangle :
    ∀ p ∈ sixContactGroups,
      M.IsIsolatedUnit p.1 ∧ M.load p.1 = 0 ∧
      (M.centers.filter (M.Y.Adj p.1)).card = 2 ∧
      M.IsCenterVert p.2 ∧ 4 ≤ M.demand p.2 ∧ M.Y.Adj p.1 p.2 ∧
      ∃ R₁ R₂ : Finset M.Vert,
        R₁.card = 3 ∧ R₂.card = 3 ∧
        IsAnticomplete M.Y (R₁ : Set M.Vert) (R₂ : Set M.Vert) ∧
        (∀ w ∈ R₁ ∪ R₂, M.IsDoubleVert w ∧ M.Y.Adj p.1 w ∧ M.Y.Adj p.2 w) ∧
        M.Y.IsClique (R₁ : Set M.Vert)
  /-- Per-center reservation and six-contact capacity bounds `k_z + q_z ≤ (b_z - 2)_+`. -/
  center_prelim_bound :
    ∀ z ∈ M.centers,
      let kz := (prelimReservations.filter (fun p => p.2 = z)).card
      let qz := (sixContactGroups.filter (fun p => p.2 = z)).card
      (M.demand z = 3 → kz = 0 ∧ qz = 0) ∧
      (M.demand z = 4 → kz ≤ 1 ∧ kz * qz = 0) ∧
      (0 < M.load z → kz = 0) ∧
      ((kz + qz : ℕ) : ℤ) ≤ M.demand z - 2

-- A single unit root suffices for the matching argument. We use the
-- one-variable slice from ExcessTwelveThirteen and the charged-subset
-- estimates from LoadedMin, avoiding a general short-patch assumption.
namespace UnitRoot
open Finset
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

private lemma one_root [Nontrivial R] (x : R) (P : R[X]) (n : ℕ) (z : R)
    (hm : P.Monic) (hn : P.natDegree = n)
    (h : X ^ (n+1) ∣ (X - C x) * (P * C z)) : x ^ (n+1) * z = 0 := by
  have hd : X ^ (n+1+1) ∣ (X - C x) * (X * (P * C z)) := by
    rw [pow_succ',mul_left_comm (X - C x) X]
    exact mul_dvd_mul_left _ h
  have hh := recur _ _ _ hd
  rw [coeff_X_mul_zero,coeff_X_mul,coeff_mul_C,← hn,hm.coeff_natDegree,one_mul] at hh
  rw [hn] at hh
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
private lemma annihilate_one (G : SimpleGraph A) (a : A → ℕ) (u : A)
    (hu : (deg G u : ℤ) - a u = 1) (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ u)
    (hf : GraphCapFails G a) (ω : EdgeOrientation (G.induce W))
    (r : W) (hr : G.Adj u r.val) :
    (MvPolynomial.X r) ^ (a u + 1) * graphPolynomial (G.induce W) ω ∈
      cappedIdeal (fun i : W => a i.val) := by
  classical
  let I := cappedIdeal (fun i : W => a i.val)
  let R := MvPolynomial W ℚ ⧸ I
  let z : W → R := fun i : W => Ideal.Quotient.mk I (MvPolynomial.X i)
  let N := univ.filter (fun i : W => G.Adj u i.val)
  have hc : N.card = deg G u := by
    rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact ⟨fun i => ⟨i.val.val,(mem_filter.mp i.2).2⟩,
      fun j => ⟨⟨j.val,(hw _).mpr (show G.Adj u j.val from j.property).ne.symm⟩,
        mem_filter.mpr ⟨mem_univ _,j.property⟩⟩,fun _ => rfl,fun _ => rfl⟩

  have rn : r ∈ N := mem_filter.mpr ⟨mem_univ _,hr⟩
  let P := ∏ i ∈ N.erase r, (X - C (z i))
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [graphPolynomial,_root_.map_mul,_root_.map_prod,_root_.map_sub,_root_.map_pow]
  change z r ^ (a u + 1) * gval ω z = 0
  rcases subsingleton_or_nontrivial R with ht|ht
  · exact Subsingleton.elim _ _
  have hm : P.Monic := monic_prod_X_sub_C _ _
  have hn : P.natDegree = a u := by
    unfold P
    rw [natDegree_finsetProd_X_sub_C_eq_card,card_erase_of_mem rn,hc]
    omega
  have h := vertex_slice G a u W hw hf ω
  change X ^ (a u + 1) ∣ (∏ i ∈ N, (X - C (z i))) * C (gval ω z) at h
  rw [← mul_prod_erase _ _ rn,mul_assoc] at h
  exact one_root _ P _ _ hm hn h

end Slice

open Finset MvPolynomial

section
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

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


private theorem demand_eq : M.demand = fun v => (deg M.Y v : ℤ) - M.cap v := by
  funext v
  have := M.load_le_ten v
  unfold LoadedMinFailure.demand LoadedMinFailure.cap
  omega


private theorem bip_ind (D : SimpleGraph V) (h : IsBiplanar D)
    (S : Set V) [Fintype S] : IsBiplanar (D.induce S) :=
  isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.1 D S h



private theorem upper : M.excess ≤ 11 :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1

private theorem five (v : M.Vert) : M.load v ≤ 5 :=
  (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).2.2

private theorem order_lower : 9 ≤ M.verts.card :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1

private theorem strict_floor (X : Finset M.Vert) (hne : X.Nonempty)
    (hx : X.card < M.verts.card) : (excessCapK X.card : ℤ) < M.potential X :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1 X hne hx

private theorem complement_eq (Z : Finset M.Vert) :
    (inducedEdges M.Y Z : ℤ) + (∑ v ∈ Z, (M.load v : ℤ)) - 6 * (Z.card : ℤ) =
      M.excess - M.potential (univ \ Z) :=

  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2 Z

-- After deleting B, charge its incident edges to the surviving vertices.
-- For large Z, the complement of Z ∪ B contains U, giving the potential bound.
private theorem charged_budget_core (U B Z : Finset M.Vert) (hu : 2 ≤ U.card ∨ 1 ≤ U.card ∧ 7 ≤ ∑ v ∈ B, (M.load v : ℤ))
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
  simp only [← Nat.cast_sum] at hs hu
  unfold excessCapK at hp ⊢
  omega

private theorem charged_budget (U B Z : Finset M.Vert) (hu : 2 ≤ U.card)
    (hb : B.card ≤ 2)
    (hs : 3 ≤ U.card ∨ B.card ≤ 1 ∨ M.excess - 8 ≤ ∑ v ∈ B, (M.load v : ℤ))
    (hd : Disjoint Z B) (hx : Disjoint U (Z ∪ B)) :
    inducedEdges M.Y Z + ∑ v ∈ Z, (M.load v + degIn M.Y B v) ≤
      6 * Z.card + excessCapK Z.card := by
  exact charged_budget_core M U B Z (.inl hu) hb hs hd hx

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



-- When the root is removed, each other unit in U has residual demand
-- at most zero. Release them after specializing the independent marks.
private theorem root_row (u : M.Vert) (U : Finset M.Vert) (hu : 2 ≤ U.card)
    (_hm : u ∈ U) (hl : ∀ v ∈ U, v ≠ u → M.IsUnitVert v ∧ M.Y.Adj u v)
    (B : Finset ↥((↑({u} : Finset M.Vert) : Set M.Vert)ᶜ)) (hb : B.card ≤ 2)
    (hi : (M.Y.induce (↑({u} : Finset M.Vert) : Set M.Vert)ᶜ).IsIndepSet (B : Set _))
    (hd : ∀ v ∈ B, v.val ∉ U)
    (hs : 3 ≤ U.card ∨ B.card ≤ 1 ∨ M.excess - 8 ≤ ∑ v ∈ B, (M.load v.1 : ℤ)) :
    ∃ ω : EdgeOrientation (M.Y.induce (↑({u} : Finset M.Vert) : Set M.Vert)ᶜ),
    ∃ α : ↥((↑({u} : Finset M.Vert) : Set M.Vert)ᶜ) →₀ ℕ, (∀ v, α v ≤ M.cap v.1) ∧ (∀ v ∈ B, α v = 0) ∧
      (graphPolynomial _ ω).coeff α ≠ 0 := by
  let R := (↑({u} : Finset M.Vert) : Set M.Vert)ᶜ
  let G := M.Y.induce R
  let T := B.image (Subtype.val : R → M.Vert)
  let S := (B : Set R)ᶜ
  let H := G.induce S
  let A := univ.filter (fun v : S => v.1.1 ∈ U)
  let K := (A : Set S)ᶜ
  let f : K ↪ M.Vert :=
    ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _)).trans
      (Function.Embedding.subtype _)
  have ht : T.card = B.card := card_image_of_injective _ Subtype.val_injective
  have hq (v : R) : degIn M.Y T v.1 = degIn G B v := by
    unfold T
    rw [degIn_sum, degIn_sum, sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro w _
    exact if_congr Iff.rfl rfl rfl
  have hU (v : M.Vert) (hv : v ∈ T) : v ∉ U := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact hd w hw
  have hs' : 3 ≤ U.card ∨ T.card ≤ 1 ∨ M.excess - 8 ≤ ∑ v ∈ T, (M.load v : ℤ) := by
    rw [ht]
    unfold T
    rw [sum_image Subtype.val_injective.injOn]
    exact hs
  have hsmall : Fintype.card K < M.verts.card := by
    have hlt := Fintype.card_lt_of_injective_not_surjective f f.injective (by
      intro hsur
      obtain ⟨w,hw⟩ := hsur u
      exact w.1.1.2 (mem_singleton.mpr hw))
    rwa [size_eq] at hlt
  let q := fun v => M.load v + degIn M.Y T v
  have hr := restriction M (H := H.induce K) f (fun _ _ => Iff.rfl) hsmall q (by
    intro v
    change M.load v.1.1.1 + degIn M.Y T v.1.1.1 + deg (H.induce K) v ≤ deg D v.1.1.1.1
    have h1 := deg_out H A v
    have h2 := deg_out G B v.1
    have h3 : deg G v.1.1 ≤ deg M.Y v.1.1.1 :=
      Nat.card_le_card_of_injective (fun z => ⟨z.1.1,z.2⟩) (fun i j e =>
        Subtype.ext (Subtype.ext (congrArg (fun t : M.Y.neighborSet v.1.1.1 => t.val) e)))
    rw [hq]
    have h4 : M.load v.1.1.1 + deg M.Y v.1.1.1 ≤ deg D v.1.1.1.1 := M.load_le_deg_loss _
    change _ + deg (H.induce K) v = deg H v.1 at h1
    change _ + deg H v.1 = deg G v.1.1 at h2
    omega) (by
    intro Z hz
    apply charged_budget M U T Z hu (ht ▸ hb) hs'
    · apply Finset.disjoint_left.mpr
      intro v hv hvt
      obtain ⟨w, rfl⟩ := hz v hv
      obtain ⟨x,hx,he⟩ := mem_image.mp hvt
      exact w.1.2 ((show x = w.1.1 from Subtype.ext he) ▸ hx)
    · apply Finset.disjoint_left.mpr
      intro v hv hvt
      rcases mem_union.mp hvt with hz' | ht'
      · obtain ⟨w, rfl⟩ := hz v hz'
        exact w.2 (mem_filter.mpr ⟨mem_univ _,hv⟩)
      · exact hU v ht' hv)
  apply specialize G (fun v => M.cap v.1) B inferInstance hi
  let a := fun v : S => (M.cap v.1.1 : ℤ) - degIn G B v.1
  apply (reciprocal_reversal_and_cut_gluing H).2.1 a A
  · have eq : (fun v : K => a v.1) =
        fun v => ((10 - q (f v) : ℕ) : ℤ) := by
      funext v
      have h : M.load v.1.1.1 + degIn M.Y T v.1.1.1 ≤ 10 := hr.1 v
      change (M.cap v.1.1.1 : ℤ) - degIn G B v.1.1 =
        ((10 - (M.load v.1.1.1 + degIn M.Y T v.1.1.1) : ℕ) : ℤ)
      rw [hq] at h ⊢
      unfold LoadedMinFailure.cap
      omega
    rw [eq]
    convert! hr.2 using 1
  right
  have hne : A.Nonempty := by
    obtain ⟨w,hw,hn⟩ := exists_mem_ne (s := U) (by omega : 1 < U.card) u
    let z : R := ⟨w,fun h => hn (mem_singleton.mp h)⟩
    have hz : z ∈ S := fun h => hd z h hw
    exact ⟨⟨z,hz⟩, mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  refine ⟨hne, fun ω => ?_⟩
  have hh : graphPolynomial _ ω ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro e _
    exact sub_ne_zero.mpr (fun h => (ω.chooseDart e).fst_ne_snd (X_injective h))
  obtain ⟨α,hα⟩ := MvPolynomial.ne_zero_iff.mp hh
  refine ⟨α,hα,fun v => ?_⟩
  let i : S := v.val
  obtain ⟨hv,had⟩ := hl i.1.1 (mem_filter.mp v.2).2 (fun e => i.1.2 (mem_singleton.mpr e))
  change (deg H i : ℤ) - ((M.cap i.1.1 : ℤ) - degIn G B i.1) ≤ _
  have e1 : degIn G B i.1 + deg H i = deg G i.1 := deg_out G B i
  have e2 : 1 + deg G i.1 = deg M.Y i.1.1 := by
    have h := deg_out M.Y {u} i.1
    simp only [degIn_sum, sum_singleton, had.symm, ↓reduceIte] at h
    exact h
  unfold LoadedMinFailure.IsUnitVert at hv
  rw [demand_eq] at hv
  change (deg M.Y i.1.1 : ℤ) - M.cap i.1.1 = 1 at hv
  clear hr
  omega

private theorem boundary (U : Finset M.Vert) (i : M.Vert) (hu : 2 ≤ U.card)
    (hm : i ∈ U) (hi : M.IsUnitVert i)
    (hl : ∀ v ∈ U, v ≠ i → M.IsUnitVert v ∧ M.Y.Adj i v) :
    (∀ x : M.Vert, x ∉ U → M.Y.Adj i x → M.load i ≤ M.load x) ∧
    (3 ≤ U.card → M.Y.IsClique { x : M.Vert | x ∉ U ∧ M.Y.Adj i x }) ∧
    (U.card = 2 → ∀ x y : M.Vert, x ∉ U → y ∉ U → x ≠ y →
      M.Y.Adj i x → M.Y.Adj i y → ¬ M.Y.Adj x y →
      (M.load x : ℤ) + (M.load y : ℤ) ≤ M.excess - 9) := by

  have hp : (deg M.Y i : ℤ) - M.cap i = 1 := by
    unfold LoadedMinFailure.IsUnitVert at hi
    rwa [demand_eq] at hi
  let R := (↑({i} : Finset M.Vert) : Set M.Vert)ᶜ
  have hw (t : M.Vert) : t ∈ R ↔ t ≠ i := by simp [R]
  let a := fun v : R => M.cap v.1
  have pair (x y : R) (ex : x.1 ∉ U) (ey : y.1 ∉ U) (hne : x ≠ y) (hx : M.Y.Adj i x.1) (hy : M.Y.Adj i y.1)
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
    obtain ⟨ω,α,ha,hz,hcoeff⟩ := root_row M i U hu hm hl {x,y} (by simp [hne]) hi (by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption) (by
      rw [sum_insert (by simpa using hne), sum_singleton]
      exact hc.imp_right Or.inr)
    have hk : M.cap i ≤ a x + a y := by
      have := five M x.1
      have := five M y.1
      unfold a LoadedMinFailure.cap
      omega
    exact detect_pair a _ x y hne α ha (hz x (by simp)) (hz y (by simp)) hcoeff _ hk
      (annihilate M.Y M.cap i hp R hw M.fails_loaded_caps ω x y hne hx hy)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx had
    let u : R := ⟨x,(hw x).mpr (fun e => hx (e.symm ▸ hm))⟩
    obtain ⟨ω,α,ha,hz,hcoeff⟩ := root_row M i U hu hm hl {u} (by simp) (by
      rw [isIndepSet_iff]; simp) (by simpa [u] using hx) (Or.inr (Or.inl (by simp)))
    have hh : M.cap x < M.cap i + 1 :=
      detect_one a _ u α ha (hz u (by simp)) hcoeff _ (annihilate_one M.Y M.cap i hp R hw M.fails_loaded_caps ω u had)
    have := five M i
    unfold LoadedMinFailure.cap at hh
    omega
  · intro h3 x hx y hy hne
    by_contra hn
    exact pair ⟨x,(hw x).mpr hx.2.ne.symm⟩ ⟨y,(hw y).mpr hy.2.ne.symm⟩ hx.1 hy.1 (fun h => hne (congrArg Subtype.val h))
      hx.2 hy.2 hn (Or.inl h3)
  · intro _ x y hx hy hne hadx hady hn
    by_contra! h
    exact pair ⟨x,(hw x).mpr (fun e => hx (e.symm ▸ hm))⟩ ⟨y,(hw y).mpr hady.ne.symm⟩ hx hy (fun he => hne (congrArg Subtype.val he))
      hadx hady hn (Or.inr (by change M.excess - 8 ≤ (M.load x : ℤ) + M.load y; omega))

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
  (boundary M {u,v} u (by rw [card_pair h.ne]) (by simp) hu (by
      intro z hz hn
      have : z = v := by simpa [hn] using hz
      subst z
      exact ⟨hv,h⟩)).1 x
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
    have hh := (boundary M {u,v} u (by rw [card_pair h.ne]) (by simp) hu (by
      intro z hz hn
      have : z = v := by simpa [hn] using hz
      subst z
      exact ⟨hv,h⟩)).2.2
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

    (hw : M.IsUnitVert w) : False := by
  have ht : ({u,v,w} : Finset M.Vert).card = 3 := by
    rw [card_insert_of_notMem (by simp [h.ne,g.ne]), card_pair hn]

  have hb := (boundary M {u,v,w} u (by omega) (by simp) hu (by
    intro z hz hz'
    have : z = v ∨ z = w := by simpa [hz'] using hz
    rcases this with rfl | rfl
    · exact ⟨hv,h⟩
    · exact ⟨hw,g⟩)).2.1 (by omega)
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



end
end UnitRoot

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
  by_contra hn
  exact UnitRoot.no_triple M hx hy hxy hxz hn hz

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
    ¬ M.IsUnitVert d.fst ∧ ¬ M.IsUnitVert d.snd ∧ ¬ C.bare ℓ d.symm := by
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
    by unfold LoadedMinFailure.IsUnitVert; omega, fun hr => ?_⟩
  have hadj := C.bare_adj ℓ hr
  exact C.opposite_ne ℓ d (w _ hr.1 hadj.2.symm hadj.1.symm).symm


-- An isolated added spoke between the two ends at a J-unit requests the
-- second place. At a J-unit an added spoke to a double also has both places.
private noncomputable def spoke (d : (C.tri ℓ).graph.Dart) : ℕ :=
  if C.original ℓ d then 0 else
  if M.IsUnitVert d.fst ∧ ¬ C.request ℓ d.symm then
    if C.supplement ℓ d.fst ∧ ((¬ M.IsUnitVert d.snd ∧ M.IsDoubleVert d.snd) ∨ C.request ℓ d) then 2 else 1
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
      fun hs => (C.bare_ends ℓ h hs).2.2 hr
    have ht : ¬ C.supplement ℓ (C.facePerm ℓ d.symm).snd := by
      intro ht
      exact (C.bare_ends ℓ hr ht).2.2 (by rwa [Dart.symm_symm])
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
      (hr : ¬ C.request ℓ d.symm) (hh : (¬ M.IsUnitVert d.snd ∧ M.IsDoubleVert d.snd) ∨ C.request ℓ d) :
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
      exact two _ ((C.prev_src ℓ d).trans hd) ha (fun h => hp (C.req_unit ℓ h)) (.inl ⟨hp,he⟩)
    · have he := (C.req_ends ℓ hr).1
      rw [prev_tgt] at he
      exact two _ ((C.next_src ℓ d).trans hd) ha (fun h => hq (C.req_unit ℓ h)) (.inl ⟨hq,he⟩)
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

private noncomputable def freeAt (z : M.Vert) : ℕ :=
  ∑ d ∈ C.dartsAt ℓ z, (C.free ℓ d + C.free ℓ (C.facePerm ℓ d))

private noncomputable def spare (z : M.Vert) : ℕ := C.freeAt 0 z + C.freeAt 1 z

private lemma layer_spare :
    (∑ z ∈ M.centers, C.freeAt ℓ z) +
      4 * ∑ x ∈ M.units, (C.fLayer ℓ x + C.supplements ℓ x) ≤ 8 * C.sigmaLayer ℓ := by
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
  have hz : ∑ z ∈ M.centers, C.freeAt ℓ z ≤ (∑ d, C.free ℓ d) + (∑ d, C.free ℓ d) := by
    refine le_trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) ?_
    unfold freeAt dartsAt
    rw [sum_fiberwise, sum_add_distrib, Equiv.sum_comp]
  let g := fun d => C.spoke ℓ d + C.rim ℓ d
  have he : ∑ d, (C.free ℓ d + (g d + g ((dartSymmEquiv (C.tri ℓ).graph) d))) =
      ∑ d, 2 * C.missing ℓ d :=
    sum_congr rfl fun d _ => Nat.sub_add_cancel (C.pair_bound ℓ d)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp, ← mul_sum, missing_count] at he
  have hg : ∑ d, C.cost ℓ d = ∑ d, g d := by
    unfold cost g
    rw [sum_add_distrib, Equiv.sum_comp, sum_add_distrib]
  omega

private lemma spare_budget :
    (∑ z ∈ M.centers, (C.spare z : ℤ)) +
    4 * (2 * (C.setE0.card : ℤ) + (C.setJ.card : ℤ)) ≤ 4 * C.insertionBudget := by
  have hb : 2 * C.setE0.card + C.setJ.card ≤
      ∑ x ∈ M.units, (C.supplements 0 x + C.supplements 1 x) := by
    have hj : C.setJ = M.units.filter (fun x => x ∈ C.setJ) := by
      ext x
      simp only [mem_filter, iff_and_self]
      exact fun h => (mem_filter.mp h).1
    rw [hj, setE0, card_filter, card_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ C.setJ
    · have hf := (mem_filter.mp hx).2.2.2.1
      unfold f at hf
      simp only [supplements, supplement, hx, true_and, ↓reduceIte]
      split_ifs <;> omega
    · simp only [supplements, supplement, hx, false_and, ↓reduceIte]
      split_ifs <;> omega
  have h₀ := C.layer_spare 0
  have h₁ := C.layer_spare 1
  rw [insertionBudget, ← Nat.cast_sum, sigma, ← Nat.cast_sum]
  simp only [spare, f, sum_add_distrib] at hb h₀ h₁ ⊢
  omega

private lemma insertion_bound :
    2 * (C.setE0.card : ℤ) + (C.setJ.card : ℤ) ≤ C.insertionBudget := by
  have := C.spare_budget
  have : 0 ≤ ∑ z ∈ M.centers, (C.spare z : ℤ) := sum_nonneg fun _ _ => by omega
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



private lemma no_spare {z : M.Vert} (h : C.spare z = 0)
    (d : (C.tri ℓ).graph.Dart) (hd : d.fst = z) :
    C.free ℓ d = 0 ∧ C.free ℓ (C.facePerm ℓ d) = 0 := by
  have hh : C.freeAt ℓ z = 0 := by
    unfold spare at h
    rcases (show ℓ = 0 ∨ ℓ = 1 by omega) with rfl|rfl <;> omega
  have hle := single_le_sum (f := fun t => C.free ℓ t + C.free ℓ (C.facePerm ℓ t))
    (fun _ _ => Nat.zero_le _) ((C.at_iff ℓ z d).mpr hd)
  unfold freeAt at hh
  omega

private noncomputable def unitSpokes (z : M.Vert) :=
  (C.dartsAt ℓ z).filter (fun d => C.original ℓ d ∧ M.IsUnitVert d.snd)

private structure FullFans (z : M.Vert) : Prop where
  full : ∀ d ∈ C.unitSpokes ℓ z,
    d.snd ∉ C.setJ ∧ C.IsWhollyOriginalDart ℓ d ∧ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d)
  left : ∀ d ∈ C.unitSpokes ℓ z, M.IsDoubleVert (C.prevSpoke ℓ d).snd ∧
    M.IsPrivateTo (C.prevSpoke ℓ d).snd d.snd
  right : ∀ d ∈ C.unitSpokes ℓ z, M.IsDoubleVert (C.nextSpoke ℓ d).snd ∧
    M.IsPrivateTo (C.nextSpoke ℓ d).snd d.snd
  separate : ∀ d ∈ C.unitSpokes ℓ z, ∀ e ∈ C.unitSpokes ℓ z, d ≠ e →
    ¬ M.Y.Adj (C.prevSpoke ℓ d).snd (C.nextSpoke ℓ e).snd

private lemma unit_mem (z : M.Vert) (d : (C.tri ℓ).graph.Dart) :
    d ∈ C.unitSpokes ℓ z ↔ d.fst = z ∧ C.original ℓ d ∧ M.IsUnitVert d.snd := by
  rw [unitSpokes, mem_filter, at_iff]

private lemma nonunit {w : M.Vert} (h : M.IsDoubleVert w) : ¬ M.IsUnitVert w := by
  unfold LoadedMinFailure.IsDoubleVert at h
  unfold LoadedMinFailure.IsUnitVert
  omega

-- Every added spoke at the center is free of bare-rim charges if all
-- original unit spokes at the center have both incident faces intact.
private lemma no_rims {z : M.Vert} (H : C.FullFans ℓ z)
    (d : (C.tri ℓ).graph.Dart) (hd : d.fst = z) :
    ¬ C.bare ℓ d ∧ ¬ C.bare ℓ d.symm := by
  constructor
  · intro h
    let e := C.prevSpoke ℓ d
    have he : e ∈ C.unitSpokes ℓ z := by
      rw [unit_mem, show e = C.prevSpoke ℓ d from rfl, prev_src, prev_tgt]
      exact ⟨hd,(C.orig_symm ℓ _).mpr h.2.2.2,h.1⟩
    have hg := (H.full e he).2.2
    unfold e at hg
    rw [next_prev] at hg
    exact h.2.1 hg.1
  · intro h
    have he : C.nextSpoke ℓ d ∈ C.unitSpokes ℓ z := by
      rw [unit_mem, next_src]
      exact ⟨hd,h.2.2.1,h.1⟩
    have hg := ((C.good_iff ℓ _).mp (H.full _ he).2.1).2.2
    rw [prev_next] at hg
    exact h.2.1 ((C.orig_symm ℓ _).mpr hg)

private lemma before_fan {z : M.Vert} (H : C.FullFans ℓ z)
    (hz : M.IsCenterVert z) (h : C.spare z = 0)
    (d : (C.tri ℓ).graph.Dart) (hd : d ∈ C.unitSpokes ℓ z) :
    C.original ℓ (C.prevSpoke ℓ (C.prevSpoke ℓ d)) := by
  let t := C.prevSpoke ℓ (C.prevSpoke ℓ d)
  have ht : t.fst = z := by simp only [t,prev_src, ((C.unit_mem ℓ z d).mp hd).1]
  by_contra hn
  change ¬ C.original ℓ t at hn
  have hr : ¬ C.request ℓ t.symm := by
    intro hr
    have ha := C.layer_le ℓ hr.2.2.1
    rw [prev_src,prev_tgt] at ha
    change M.Y.Adj t.snd (C.nextSpoke ℓ t).snd at ha
    have he : C.nextSpoke ℓ t = C.prevSpoke ℓ d := C.next_prev ℓ _
    rw [he] at ha
    have eq := ((H.left d hd).2 t.snd (C.req_unit ℓ hr)).mp ha.symm
    exact (H.full d hd).1 (eq ▸ (show t.snd ∈ C.setJ from hr.1.1))
  have hu : ¬ M.IsUnitVert t.fst := by
    rw [ht]
    unfold LoadedMinFailure.IsCenterVert at hz
    unfold LoadedMinFailure.IsUnitVert
    omega
  have hw : ¬ M.IsDoubleVert t.symm.snd := by
    change ¬ M.IsDoubleVert t.fst
    rw [ht]
    unfold LoadedMinFailure.IsCenterVert at hz
    unfold LoadedMinFailure.IsDoubleVert
    omega
  have hc := (C.no_spare ℓ h t ht).1
  obtain ⟨h₁,h₂⟩ := C.no_rims ℓ H t ht
  simp only [free, missing, spoke, rim, hn, h₁, h₂, orig_symm, hu, hw, hr, false_and,
    and_false, or_self, ↓reduceIte] at hc
  split at hc <;> omega


private lemma fans_apart {z : M.Vert} (H : C.FullFans ℓ z)
    (h : C.spare z = 0) (hm : 2 ≤ (C.unitSpokes ℓ z).card)
    (d : (C.tri ℓ).graph.Dart) (hd : d ∈ C.unitSpokes ℓ z)
    (e : (C.tri ℓ).graph.Dart) (he : e ∈ C.unitSpokes ℓ z) :
    C.prevSpoke ℓ (C.prevSpoke ℓ d) ≠ C.nextSpoke ℓ e := by
  intro eq
  have hd' := (C.unit_mem ℓ _ _).mp hd
  have he' := (C.unit_mem ℓ _ _).mp he
  by_cases hde : d = e
  · subst e
    have orbit (n : ℕ) : ((C.tri ℓ).map.rot ^ n) d = d ∨
        ((C.tri ℓ).map.rot ^ n) d = C.nextSpoke ℓ d ∨
        ((C.tri ℓ).map.rot ^ n) d = C.prevSpoke ℓ d := by
      induction n with
      | zero => exact .inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with e|e|e <;> rw [e]
        · exact .inr (.inl rfl)
        · right; right
          change C.nextSpoke ℓ (C.nextSpoke ℓ d) = _
          rw [← eq, next_prev]
        · exact .inl (C.next_prev ℓ d)
    obtain ⟨w,hw,hne⟩ := exists_mem_ne hm d
    have hw' := (C.unit_mem ℓ _ _).mp hw
    obtain ⟨n,hn⟩ := ((C.tri ℓ).map.rot_single_cycle d w
      (hd'.1.trans hw'.1.symm)).exists_nat_pow_eq
    rcases orbit n with ht|ht|ht <;> rw [hn] at ht
    · exact hne ht
    · exact nonunit (H.right d hd).1 (ht ▸ hw'.2.2)
    · exact nonunit (H.left d hd).1 (ht ▸ hw'.2.2)
  let a := C.prevSpoke ℓ d
  let r := C.facePerm ℓ a
  have hr : r.fst = (C.prevSpoke ℓ d).snd := C.face_src ℓ a
  have hs : r.snd = (C.nextSpoke ℓ e).snd :=
    (C.prev_tgt ℓ a).symm.trans (congrArg (fun t : (C.tri ℓ).graph.Dart => t.snd) eq)
  have hn : ¬ C.original ℓ r := by
    intro ho
    have ha := C.layer_le ℓ ho
    rw [hr, hs] at ha
    exact H.separate d hd e he hde ha
  have hu : ¬ M.IsUnitVert r.fst := hr.symm ▸ nonunit (H.left d hd).1
  have hv : ¬ M.IsUnitVert r.snd := by
    rw [hs]; exact nonunit (H.right e he).1
  have noUnit (x : M.Vert) (hx : M.IsUnitVert x) (hu : M.Y.Adj x r.fst)
      (hv : M.Y.Adj x r.snd) : False := by
    rw [hr] at hu
    rw [hs] at hv
    have h₁ := ((H.left d hd).2 x hx).mp hu.symm
    have h₂ := ((H.right e he).2 x hx).mp hv.symm
    exact hde (Dart.ext d e (Prod.ext (hd'.1.trans he'.1.symm) (h₁.symm.trans h₂)))
  have h₁ : ¬ C.bare ℓ r := fun hb =>
    noUnit _ hb.1 (C.bare_adj ℓ hb).1 (C.bare_adj ℓ hb).2
  have h₂ : ¬ C.bare ℓ r.symm := fun hb =>
    noUnit _ hb.1 (C.bare_adj ℓ hb).2 (C.bare_adj ℓ hb).1
  have hc : C.free ℓ r = 0 := (C.no_spare ℓ h a ((C.prev_src ℓ d).trans hd'.1)).2
  simp [free, missing, spoke, rim, hn, h₁, h₂, orig_symm, hu, hv] at hc


private lemma fan_card {z : M.Vert} (H : C.FullFans ℓ z)
    (hz : M.IsCenterVert z) (h : C.spare z = 0) :
    let n := (C.unitSpokes ℓ z).card
    3 * n ≤ deg (C.layerGraph ℓ) z ∧ (2 ≤ n → 4 * n ≤ deg (C.layerGraph ℓ) z) := by
  classical
  let S := C.unitSpokes ℓ z
  let L := C.prevSpoke ℓ
  let R := C.nextSpoke ℓ
  let T := L ∘ L
  have il : Function.Injective L := Function.LeftInverse.injective (C.next_prev ℓ)
  have ir : Function.Injective R := Function.LeftInverse.injective (C.prev_next ℓ)
  have ha (d) (hd : d ∈ S) := (C.unit_mem ℓ z d).mp hd
  have hl (d) (hd : d ∈ S) : L d ∉ S :=
    fun hm => nonunit (H.left d hd).1 (ha _ hm).2.2
  have hr (d) (hd : d ∈ S) : R d ∉ S :=
    fun hm => nonunit (H.right d hd).1 (ha _ hm).2.2
  have hlr (d) (hd : d ∈ S) (e) (he : e ∈ S) : L d ≠ R e := by
    intro heq
    have hs : (L d).snd = (R e).snd := congrArg (fun a : (C.tri ℓ).graph.Dart => a.snd) heq
    have hde : d = e := by
      apply Dart.ext
      apply Prod.ext ((ha d hd).1.trans (ha e he).1.symm)
      have had : M.Y.Adj (L d).snd d.snd := ((H.left d hd).2 _ (ha d hd).2.2).mpr rfl
      rw [hs] at had
      exact ((H.right e he).2 _ (ha d hd).2.2).mp had
    subst e
    unfold L R at hs
    rw [prev_tgt] at hs
    exact C.opposite_ne ℓ d hs
  have d1 : Disjoint S (S.image L) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    exact hl d hd ha
  have d2 : Disjoint (S ∪ S.image L) (S.image R) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    rcases mem_union.mp ha with he|he
    · exact hr d hd he
    obtain ⟨e,he,heq⟩ := mem_image.mp he
    exact hlr e he d hd heq
  let B := S ∪ S.image L ∪ S.image R
  have bc : B.card = 3 * S.card := by
    unfold B
    rw [card_union_of_disjoint d2,card_union_of_disjoint d1,
      card_image_of_injective _ il,card_image_of_injective _ ir]
    omega
  let O := (C.dartsAt ℓ z).filter (C.original ℓ)
  have oc : O.card = deg (C.layerGraph ℓ) z := by
    unfold O
    rw [card_filter]; exact C.orig_count ℓ z
  have bo : B ⊆ O := by
    intro a ha'
    unfold O
    rw [mem_filter,at_iff]
    rcases mem_union.mp ha' with h'|h'
    · rcases mem_union.mp h' with he|he
      · exact ⟨(ha a he).1,(ha a he).2.1⟩
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      exact ⟨(C.prev_src ℓ d).trans (ha d hd).1,
        ((C.good_iff ℓ d).mp (H.full d hd).2.1).2.2⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h'
    exact ⟨(C.next_src ℓ d).trans (ha d hd).1,(H.full d hd).2.2.1⟩
  refine ⟨bc.symm.le.trans ((card_le_card bo).trans oc.le), fun hm => ?_⟩
  have d3 : Disjoint B (S.image T) := by
    rw [Finset.disjoint_left]
    intro a ha' hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    rcases mem_union.mp ha' with h'|h'
    · rcases mem_union.mp h' with ht|ht
      · exact hlr d hd _ ht (C.next_prev ℓ (L d)).symm
      obtain ⟨e,he,heq⟩ := mem_image.mp ht
      exact hl d hd ((show e = L d from il heq) ▸ he)
    obtain ⟨e,he,heq⟩ := mem_image.mp h'
    exact C.fans_apart ℓ H h hm d hd e he heq.symm
  have to' : S.image T ⊆ O := by
    intro a ha'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha'
    exact mem_filter.mpr ⟨(C.at_iff ℓ _ _).mpr (by simp only [T,L,Function.comp_apply,
      prev_src,(ha d hd).1]), C.before_fan ℓ H hz h d hd⟩
  have hc := card_le_card (union_subset bo to')
  rw [card_union_of_disjoint d3, bc, card_image_of_injective _ (il.comp il), oc] at hc
  change 4 * S.card ≤ _
  omega


private lemma five_fans {z : M.Vert} (hz : M.demand z = 7)
    (hf : ∀ i, C.FullFans i z)
    (hn : 5 ≤ (C.unitSpokes 0 z).card + (C.unitSpokes 1 z).card) :
    0 < C.spare z := by
  classical
  by_contra! h
  have hc : M.IsCenterVert z := show 3 ≤ M.demand z by omega
  have ha := C.fan_card 0 (hf 0) hc (by omega)
  have hb := C.fan_card 1 (hf 1) hc (by omega)
  have hd : deg (C.layerGraph 0) z + deg (C.layerGraph 1) z = deg M.Y z := by
    simp only [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree]
    have he : M.Y.neighborFinset z =
        (C.layerGraph 0).neighborFinset z ∪ (C.layerGraph 1).neighborFinset z := by
      ext w
      simp only [mem_neighborFinset, mem_union, ← C.layers_sup, sup_adj]
    rw [he,card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro w hw hw'
    rw [mem_neighborFinset] at hw hw'
    exact SimpleGraph.disjoint_left.mp C.layers_disjoint z w hw hw'
  unfold LoadedMinFailure.demand at hz
  omega

private noncomputable def activeOwners : Finset M.Vert :=
  M.units.filter fun x => x ∉ C.setE0 ∧ 3 ≤ (M.centers.filter (M.Y.Adj x)).card

private noncomputable def deferredPool (M : LoadedMinFailure D) : Finset M.Vert :=
  M.doubles.filter fun w => 8 ≤ (M.centers.filter (M.Y.Adj w)).card

private noncomputable def privatePool (M : LoadedMinFailure D) (x : M.Vert) : Finset M.Vert :=
  (deferredPool M).filter fun w => M.IsPrivateTo w x

private noncomputable def atCenter (F : Finset (M.Vert × M.Vert)) (z : M.Vert) :=
  F.filter fun p => p.2 = z

private noncomputable def atOwner (F : Finset (M.Vert × M.Vert)) (x : M.Vert) :=
  F.filter fun p => p.1 = x

private noncomputable def privNbrs (M : LoadedMinFailure D) (x z : M.Vert) :=
  M.doubles.filter fun w => M.Y.Adj z w ∧ M.IsPrivateTo w x

private noncomputable def selected (F : Finset (M.Vert × M.Vert)) (z : M.Vert) :=
  (atCenter F z).image Prod.fst

-- Count in eighths. A pair costs 2/16 and a triple 3/12.
private structure Bookings (C : TwoLayerCompletion M) where
  pairs : M.Vert → M.Vert → ℕ
  triples : M.Vert → M.Vert → ℕ
  reserves : Finset (M.Vert × M.Vert)
  groups : Finset (M.Vert × M.Vert)
  contacts : M.Vert × M.Vert → Finset M.Vert
  cover : ∀ x ∈ M.units, x ∉ C.setE0 → x ∉ C.setJ → 0 < C.deficit x →
    (M.centers.filter (M.Y.Adj x)).card ≤ 2 →
      (3 ≤ (privatePool M x).card ∧
        (16 ≤ ∑ z ∈ M.centers, pairs x z ∨ 8 ≤ ∑ z ∈ M.centers, triples x z)) ∨
      C.deficit x ≤ (atOwner reserves x).card ∨ C.deficit x ≤ (atOwner groups x).card
  reserve_center : ∀ p ∈ reserves, p.2 ∈ M.centers ∧ 4 ≤ M.demand p.2 ∧ M.load p.2 = 0
  group_spec : ∀ p ∈ groups,
    M.IsIsolatedUnit p.1 ∧ M.load p.1 = 0 ∧
    (M.centers.filter (M.Y.Adj p.1)).card = 2 ∧
    M.IsCenterVert p.2 ∧ 4 ≤ M.demand p.2 ∧ M.Y.Adj p.1 p.2 ∧
    ∃ R₁ R₂ : Finset M.Vert, contacts p = R₁ ∪ R₂ ∧ Disjoint R₁ R₂ ∧
      R₁.card = 3 ∧ R₂.card = 3 ∧
      IsAnticomplete M.Y (R₁ : Set M.Vert) (R₂ : Set M.Vert) ∧
      (∀ w ∈ R₁ ∪ R₂, M.IsDoubleVert w ∧ M.Y.Adj p.1 w ∧ M.Y.Adj p.2 w) ∧
      M.Y.IsClique (R₁ : Set M.Vert)
  group_other : ∀ p ∈ groups, ∃ y ∈ M.centers, M.Y.Adj p.2 y
  group_unique : ∀ p ∈ groups, ∀ y ∈ M.units, y ≠ p.1 →
    ((contacts p).filter (M.Y.Adj y)).card ≤ 1
  group_exclusive : ∀ p ∈ groups, pairs p.1 p.2 = 0 ∧ triples p.1 p.2 = 0
  reserve_owner : ∀ p ∈ reserves, M.IsUnitVert p.1 ∧ M.Y.Adj p.2 p.1 ∧ 3 ≤ M.load p.1
  reserve_faces : ∀ z ∈ M.centers, ∀ ℓ, ∀ d ∈ C.unitSpokes ℓ z, (d.snd,z) ∈ reserves →
    d.snd ∉ C.setJ ∧ C.IsWhollyOriginalDart ℓ d ∧ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d) ∧
    M.IsDoubleVert (C.prevSpoke ℓ d).snd ∧ M.IsPrivateTo (C.prevSpoke ℓ d).snd d.snd ∧
    M.IsDoubleVert (C.nextSpoke ℓ d).snd ∧ M.IsPrivateTo (C.nextSpoke ℓ d).snd d.snd
  reserve_separate : ∀ z ∈ M.centers, ∀ ℓ, ∀ d ∈ C.unitSpokes ℓ z, ∀ e ∈ C.unitSpokes ℓ z,
    (d.snd,z) ∈ reserves → (e.snd,z) ∈ reserves → d ≠ e →
    ¬ M.Y.Adj (C.prevSpoke ℓ d).snd (C.nextSpoke ℓ e).snd
  private_count : ∀ x ∈ M.units, ∀ z ∈ M.centers,
    2 * pairs x z + 3 * triples x z + (if (x,z) ∈ reserves then 2 else 0) ≤
      (privNbrs M x z).card
  limits : ∀ z ∈ M.centers,
    let k := (atCenter reserves z).card
    let q := (atCenter groups z).card
    (M.demand z = 4 → k ≤ 1 ∧ k * q = 0) ∧
    (M.demand z = 5 → k ≤ 2) ∧ (M.demand z = 6 → k ≤ 3)

-- Taking just three groups gives the union bound needed even at large centers.
private lemma six_union {α β : Type*} [DecidableEq β] (S : Finset α) (F : α → Finset β)
    (h : ∀ x ∈ S, (F x).card = 6)
    (h' : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (F x ∩ F y).card ≤ 1) :
    (1 ≤ S.card → 6 ≤ (S.biUnion F).card) ∧
    (2 ≤ S.card → 11 ≤ (S.biUnion F).card) ∧
    (3 ≤ S.card → 15 ≤ (S.biUnion F).card) := by
  have sub (x) (hx : x ∈ S) : F x ⊆ S.biUnion F :=
    fun _ hw => mem_biUnion.mpr ⟨x,hx,hw⟩
  have pair (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) :
      11 ≤ (F x ∪ F y).card := by
    have := card_union_add_card_inter (F x) (F y)
    have := h' x hx y hy hne
    have := h x hx
    have := h y hy
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    obtain ⟨x,hx⟩ := card_pos.mp hs
    exact (h x hx).symm.le.trans (card_le_card (sub x hx))
  · intro hs
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
    exact (pair x hx y hy hxy).trans (card_le_card (union_subset (sub x hx) (sub y hy)))
  · intro hs
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hs
    refine le_trans ?_ (card_le_card (union_subset (union_subset (sub x hx) (sub y hy)) (sub z hz)))
    have hi := card_union_add_card_inter (F x ∪ F y) (F z)
    rw [union_inter_distrib_right] at hi
    have := card_union_le (F x ∩ F z) (F y ∩ F z)
    have := h' x hx z hz hxz
    have := h' y hy z hz hyz
    have := pair x hx y hy hxy
    have := h z hz
    omega

private lemma cost_arithmetic (m : ℤ) (k q n p t g : ℕ) (hm : 3 ≤ m)
    (h3 : m = 3 → k = 0 ∧ q = 0) (h4 : m = 4 → k ≤ 1 ∧ k * q = 0)
    (h5 : m = 5 → k ≤ 2) (h6 : m = 6 → k ≤ 3) (h7 : m = 7 → k = 5 → 0 < p → 0 < g)
    (hn : (1 ≤ q → 6 ≤ n) ∧ (2 ≤ q → 11 ≤ n) ∧ (3 ≤ q → 15 ≤ n))
    (hd : ((3*k + q + n + (if 0 < q then 1 else 0) + 2*p + 3*t : ℕ) : ℤ) ≤ m + 10) :
    (k : ℤ) + q ≤ m - 2 ∧
    (k : ℤ) + q + max 2 (m - 2) ≤ 2 * (m - 2) ∧
    8 * ((k : ℤ) + q) + (p + 2 * t) ≤ 8 * (m - 2) + g := by
  simp only [Nat.mul_eq_zero] at h4
  by_cases hq : q = 0
  · simp only [hq, lt_self_iff_false, ↓reduceIte] at hd
    rcases lt_or_ge m 8 with h|h
    · interval_cases m <;> omega
    · omega
  · rw [ite_eq_left (by omega : 0 < q)] at hd
    rcases lt_or_ge q 3 with h|h
    · interval_cases q <;> omega
    · omega


namespace Bookings

variable {C : TwoLayerCompletion M} (A : Bookings C)

private lemma group_center (p) (hp : p ∈ A.groups) :
    p.2 ∈ M.centers ∧ 4 ≤ M.demand p.2 := by
  obtain ⟨_, _, _, ht, hh, _⟩ := A.group_spec p hp
  exact ⟨mem_filter.mpr ⟨mem_univ _,ht⟩, hh⟩

private lemma no_low (z : M.Vert) (h : M.demand z = 3) :
    (atCenter A.reserves z).card = 0 ∧ (atCenter A.groups z).card = 0 := by
  constructor
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp₀,ep⟩ := mem_filter.mp hp
    subst z
    have := (A.reserve_center p hp₀).2.1
    omega
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp₀,ep⟩ := mem_filter.mp hp
    subst z
    have := (A.group_center p hp₀).2
    omega

private noncomputable def count (z : M.Vert) : ℤ :=
  ((atCenter A.reserves z).card : ℤ) + (atCenter A.groups z).card

private noncomputable def weight (x z : M.Vert) : ℤ :=
  (A.pairs x z : ℤ) + 2 * (A.triples x z : ℤ)


private lemma mem_selected (F : Finset (M.Vert × M.Vert)) (x z : M.Vert) :
    x ∈ selected F z ↔ (x,z) ∈ F := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    change b = z at he
    subst b; exact hp'
  · intro h; exact mem_image.mpr ⟨(x,z),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

private lemma card_selected (F : Finset (M.Vert × M.Vert)) (z : M.Vert) :
    (selected F z).card = (atCenter F z).card := by
  apply card_image_of_injOn
  intro p hp q hq he
  exact Prod.ext he (((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm)

private lemma contact_adj {p : M.Vert × M.Vert} (hp : p ∈ A.groups)
    {w : M.Vert} (hw : w ∈ A.contacts p) :
    M.IsDoubleVert w ∧ M.Y.Adj p.1 w ∧ M.Y.Adj p.2 w := by
  obtain ⟨_,_,_,_,_,_,_,_,he,_,_,_,_,ha,_⟩ := A.group_spec p hp
  exact ha w (he ▸ hw)

private lemma overlap (p) (hp : p ∈ A.groups) (q) (hq : q ∈ A.groups)
    (he : p.2 = q.2) (hne : p ≠ q) : (A.contacts p ∩ A.contacts q).card ≤ 1 := by
  have hy : q.1 ∈ M.units := mem_filter.mpr ⟨mem_univ _,(A.group_spec q hq).1.1⟩
  refine le_trans (card_le_card ?_) (A.group_unique p hp q.1 hy
    (fun h => hne (Prod.ext h.symm he)))
  intro w hw
  obtain ⟨a,b⟩ := mem_inter.mp hw
  exact mem_filter.mpr ⟨a,(A.contact_adj hq b).2.1⟩

private noncomputable def unionSix (z : M.Vert) :=
  (atCenter A.groups z).biUnion A.contacts

private lemma disjoint_owners (x z : M.Vert) (hx : (x,z) ∈ A.groups) :
    (x,z) ∉ A.reserves := by
  intro hr
  have h₀ : M.load x = 0 := (A.group_spec _ hx).2.1
  have h₁ : 3 ≤ M.load x := (A.reserve_owner _ hr).2.2
  omega

private lemma private_cost (x z : M.Vert) (hx : x ∈ M.units) (hz : z ∈ M.centers) :
    2 * A.pairs x z + 3 * A.triples x z + (if (x,z) ∈ A.reserves then 2 else 0) ≤
      (privNbrs M x z \ A.unionSix z).card := by
  by_cases hg : (x,z) ∈ A.groups
  · obtain ⟨hp,ht⟩ := A.group_exclusive _ hg
    change A.pairs x z = 0 at hp
    change A.triples x z = 0 at ht
    simp [A.disjoint_owners _ _ hg, hp, ht]
  have hd : Disjoint (privNbrs M x z) (A.unionSix z) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨p,hp,hp'⟩ := mem_biUnion.mp hw'
    obtain ⟨hp₀,he⟩ := mem_filter.mp hp
    have ha := (A.contact_adj hp₀ hp').2.1
    have he' := ((mem_filter.mp hw).2.2 p.1 (A.group_spec p hp₀).1.1).mp ha.symm
    exact hg ((show p = (x,z) from Prod.ext he' he) ▸ hp₀)
  rw [sdiff_eq_self_of_disjoint hd]
  exact A.private_count x hx z hz

private lemma unit_count (z : M.Vert) :
    (atCenter A.reserves z).card + (atCenter A.groups z).card ≤
      (M.units.filter (M.Y.Adj z)).card := by
  have hd : Disjoint (selected A.reserves z) (selected A.groups z) := by
    apply Finset.disjoint_left.mpr
    intro x hr hg
    exact A.disjoint_owners x z ((mem_selected _ _ _).mp hg) ((mem_selected _ _ _).mp hr)
  rw [← card_selected, ← card_selected, ← card_union_of_disjoint hd]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with hr|hg
  · have ha := A.reserve_owner _ ((mem_selected _ _ _).mp hr)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha.1⟩,ha.2.1⟩
  · obtain ⟨hu,_,_,_,_,ha,_⟩ := A.group_spec _ ((mem_selected _ _ _).mp hg)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu.1⟩,ha.symm⟩

private lemma double_count (z : M.Vert) (hz : z ∈ M.centers) :
    (A.unionSix z).card + 2 * (∑ x ∈ M.units, A.pairs x z) +
      3 * (∑ x ∈ M.units, A.triples x z) + 2 * (atCenter A.reserves z).card ≤
        (M.doubles.filter (M.Y.Adj z)).card := by
  let F := fun x => privNbrs M x z \ A.unionSix z
  have dis : (M.units : Set M.Vert).PairwiseDisjoint F := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have hp := (mem_filter.mp (mem_sdiff.mp hw).1).2.2
    have hp' := (mem_filter.mp (mem_sdiff.mp hw').1).2.2
    have hu : M.IsUnitVert x := (mem_filter.mp hx).2
    exact hne ((hp' _ hu).mp ((hp _ hu).mpr rfl))
  have hd : Disjoint (A.unionSix z) (M.units.biUnion F) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hw'
    exact (mem_sdiff.mp hx).2 hw
  have sub : A.unionSix z ∪ M.units.biUnion F ⊆ M.doubles.filter (M.Y.Adj z) := by
    intro w hw
    rcases mem_union.mp hw with h|h
    · obtain ⟨p,hp,hp'⟩ := mem_biUnion.mp h
      obtain ⟨hp₀,he⟩ := mem_filter.mp hp
      obtain ⟨hw',_,ha⟩ := A.contact_adj hp₀ hp'
      rw [he] at ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw'⟩,ha⟩
    · obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
      have h' := mem_filter.mp (mem_sdiff.mp hx).1
      exact mem_filter.mpr ⟨h'.1,h'.2.1⟩
  have hh := card_le_card sub
  rw [card_union_of_disjoint hd, card_biUnion dis] at hh
  have hi : (M.units.filter (fun x => (x,z) ∈ A.reserves)) = selected A.reserves z := by
    ext x
    rw [mem_filter, mem_selected]
    exact and_iff_right_of_imp fun h => mem_filter.mpr ⟨mem_univ _,(A.reserve_owner _ h).1⟩
  have ha := sum_le_sum fun x hx => A.private_cost x z hx hz
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, hi,
    sum_const, card_selected, smul_eq_mul] at ha
  unfold F at hh
  omega


private lemma degree_classes (M : LoadedMinFailure D) (z : M.Vert) :
    (M.units.filter (M.Y.Adj z)).card + (M.doubles.filter (M.Y.Adj z)).card +
      (M.centers.filter (M.Y.Adj z)).card ≤ deg M.Y z := by
  classical
  let U := M.units.filter (M.Y.Adj z)
  let W := M.doubles.filter (M.Y.Adj z)
  let T := M.centers.filter (M.Y.Adj z)
  have hd : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro x hx hw
    exact nonunit (M := M) (w := x) (mem_filter.mp (mem_filter.mp hw).1).2
      (mem_filter.mp (mem_filter.mp hx).1).2
  have ht : Disjoint (U ∪ W) T := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    have h₀ : 3 ≤ M.demand x := (mem_filter.mp (mem_filter.mp h).1).2
    rcases mem_union.mp hx with hx|hx
    · have : M.demand x = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
      omega
    · have : M.demand x = 2 := (mem_filter.mp (mem_filter.mp hx).1).2
      omega
  have sub : U ∪ W ∪ T ⊆ M.Y.neighborFinset z := by
    intro x hx
    rw [mem_neighborFinset]
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).2
    · exact (mem_filter.mp h).2
  have h := card_le_card sub
  rw [card_union_of_disjoint ht,card_union_of_disjoint hd,card_neighborFinset_eq_degree,
    ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at h
  exact h

private lemma degree (z : M.Vert) (hz : z ∈ M.centers) :
    let k := (atCenter A.reserves z).card
    let q := (atCenter A.groups z).card
    let n := ((atCenter A.groups z).biUnion A.contacts).card
    3*k + q + n + (if 0 < q then 1 else 0) +
      2 * (∑ x ∈ M.units, A.pairs x z) + 3 * (∑ x ∈ M.units, A.triples x z) ≤ deg M.Y z := by
  have h₁ := A.unit_count z
  have h₂ := A.double_count z hz
  unfold unionSix at h₂
  have h₃ := degree_classes M z
  dsimp only
  split
  · next h =>
    obtain ⟨p,hp⟩ := card_pos.mp h
    obtain ⟨hp₀,he⟩ := mem_filter.mp hp
    obtain ⟨y,hy,ha⟩ := A.group_other p hp₀
    rw [he] at ha
    have : 0 < (M.centers.filter (M.Y.Adj z)).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,ha⟩⟩
    omega
  · omega

private lemma spoke_count (C : TwoLayerCompletion M) (z : M.Vert) :
    (M.units.filter (M.Y.Adj z)).card ≤
      (C.unitSpokes 0 z).card + (C.unitSpokes 1 z).card := by
  classical
  let U (i : Fin 2) := (C.unitSpokes i z).image (fun d => d.snd)
  have sub : M.units.filter (M.Y.Adj z) ⊆ U 0 ∪ U 1 := by
    intro x hx
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    have hu : M.IsUnitVert x := (mem_filter.mp hx).2
    have mem (i) (hi : (C.layerGraph i).Adj z x) : x ∈ U i := by
      let d : (C.tri i).graph.Dart := ⟨(z,x), C.layer_le_tri i hi⟩
      exact mem_image.mpr ⟨d,(C.unit_mem i z d).mpr ⟨rfl,hi,hu⟩,rfl⟩
    rw [← C.layers_sup, sup_adj] at ha
    exact mem_union.mpr (ha.imp (mem 0) (mem 1))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

private lemma crowded (z : M.Vert) (hz : z ∈ M.centers) (hm : M.demand z = 7)
    (hk : (atCenter A.reserves z).card = 5) (hp : 0 < ∑ x ∈ M.units, A.pairs x z) :
    (∀ i, C.FullFans i z) ∧ 5 ≤ (C.unitSpokes 0 z).card + (C.unitSpokes 1 z).card := by
  have h₁ := A.unit_count z
  have h₂ := A.double_count z hz
  have h₃ := degree_classes M z
  unfold LoadedMinFailure.demand at hm
  have hu : (M.units.filter (M.Y.Adj z)).card = 5 := by omega
  have he : selected A.reserves z = M.units.filter (M.Y.Adj z) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      have ha := A.reserve_owner _ ((mem_selected _ _ _).mp hx)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha.1⟩,ha.2.1⟩
    · rw [card_selected,hu,hk]
  refine ⟨fun i => ?_, hu ▸ spoke_count C z⟩
  have hr (d) (hd : d ∈ C.unitSpokes i z) : (d.snd,z) ∈ A.reserves := by
    obtain ⟨ha,ho,hx⟩ := (C.unit_mem i z d).mp hd
    rw [← mem_selected, he]
    have had := C.layer_le i ho
    rw [ha] at had
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,had⟩
  have hf (d) (hd : d ∈ C.unitSpokes i z) := A.reserve_faces z hz i d hd (hr d hd)
  constructor
  · intro d hd
    obtain ⟨a,b,c,_⟩ := hf d hd
    exact ⟨a,b,c⟩
  · intro d hd
    obtain ⟨_,_,_,a,b,_⟩ := hf d hd
    exact ⟨a,b⟩
  · intro d hd
    exact (hf d hd).2.2.2.2.2
  · intro d hd e he
    exact A.reserve_separate z hz i d hd e he (hr d hd) (hr e he)

private lemma center_cost (z : M.Vert) (hz : z ∈ M.centers) :
    A.count z ≤ M.demand z - 2 ∧
    A.count z + max 2 (M.demand z - 2) ≤ 2 * (M.demand z - 2) ∧
    8 * A.count z + (∑ x ∈ M.units, A.weight x z) ≤ 8 * (M.demand z - 2) + C.spare z := by
  have hc (p) (hp : p ∈ atCenter A.groups z) : (A.contacts p).card = 6 := by
    obtain ⟨_,_,_,_,_,_,a,b,he,hd,ha,hb,_⟩ := A.group_spec p (mem_filter.mp hp).1
    rw [he, card_union_of_disjoint hd, ha, hb]
  have hn := six_union (atCenter A.groups z) A.contacts hc (by
    intro p hp q hq hne
    obtain ⟨hp₀,ep⟩ := mem_filter.mp hp
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    exact A.overlap p hp₀ q hq (ep.trans eq.symm) hne)
  obtain ⟨h4,h5,h6⟩ := A.limits z hz
  have h7 := A.crowded z hz
  simp only [weight, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, count]
  apply cost_arithmetic _ _ _ _ _ _ _ (mem_filter.mp hz).2 (A.no_low z) h4 h5 h6
    (fun h k hp => C.five_fans h (h7 h k hp).1 (h7 h k hp).2) hn
  have hd := A.degree z hz
  unfold LoadedMinFailure.demand
  omega

private lemma classification (A : Bookings C) :
    ∃ P : PreliminaryClassification C, P.prelimReservations = A.reserves ∧
      P.sixContactGroups = A.groups := by
  refine ⟨{ fourPathOwners := M.units.filter fun x => 16 ≤ ∑ z ∈ M.centers, A.pairs x z
            identTriOwners := M.units.filter fun x => 8 ≤ ∑ z ∈ M.centers, A.triples x z
            prelimReservations := A.reserves
            sixContactGroups := A.groups
            exhausts_le_two_centers := ?_
            sixContact_has_triangle := ?_
            center_prelim_bound := ?_ }, rfl, rfl⟩
  · intro x hx he hj hd ht
    rcases A.cover x hx he hj hd ht with ⟨_,hp|ht⟩|hr
    · exact .inl (mem_filter.mpr ⟨hx,hp⟩)
    · exact .inr (.inl (mem_filter.mpr ⟨hx,ht⟩))
    · exact .inr (.inr hr)
  · intro p hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,a,b,_,_,ha,hb,hr⟩ := A.group_spec p hp
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,a,b,ha,hb,hr⟩
  · intro z hz
    refine ⟨A.no_low z,(A.limits z hz).1,?_,?_⟩
    · intro h
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp₀,ep⟩ := mem_filter.mp hp
      subst z
      exact h.ne' (A.reserve_center p hp₀).2.2
    · rw [Nat.cast_add]
      exact (A.center_cost z hz).1

private lemma fiber_count (F : Finset (M.Vert × M.Vert))
    (hc : ∀ p ∈ F, p.2 ∈ M.centers) :
    ∑ x ∈ M.units, ((atOwner F x).card : ℤ) ≤
      ∑ z ∈ M.centers, ((atCenter F z).card : ℤ) := by
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  unfold atOwner atCenter
  rw [sum_card_fiberwise_eq_card_filter F M.units Prod.fst,
    sum_card_fiberwise_eq_card_filter F M.centers Prod.snd,
    filter_eq_self.mpr hc]
  exact_mod_cast card_filter_le _ _

private noncomputable def booked (x : M.Vert) : ℤ :=
  ((atOwner A.reserves x).card : ℤ) + (atOwner A.groups x).card

private lemma total_booked :
    ∑ x ∈ M.units, A.booked x ≤ ∑ z ∈ M.centers, A.count z := by
  simp only [booked, count, sum_add_distrib]
  exact add_le_add (fiber_count _ (fun p hp => (A.reserve_center p hp).1))
    (fiber_count _ (fun p hp => (A.group_center p hp).1))

end Bookings

private lemma total_private (M : LoadedMinFailure D) :
    ∑ x ∈ M.units, ((privatePool M x).card : ℤ) ≤ (deferredPool M).card := by
  have h : (M.units : Set M.Vert).PairwiseDisjoint (privatePool M) := by
    intro x hx y hy hne
    refine disjoint_left.mpr ?_
    intro w hw hw'
    have hu : M.IsUnitVert x := (mem_filter.mp hx).2
    have ha := (mem_filter.mp hw).2 x hu
    have hb := (mem_filter.mp hw').2 x hu
    exact hne (hb.mp (ha.mpr rfl))
  rw [← Nat.cast_sum, ← card_biUnion h]
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro w hw
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hw
  exact (mem_filter.mp hx).1


namespace Bookings

variable {C : TwoLayerCompletion M} (A : Bookings C)

private lemma unit_cost (x : M.Vert) (hx : x ∈ M.units) :
    let e : ℤ := (if x ∈ C.setE0 then 2 else 0) + (if x ∈ C.setJ then 1 else 0)
    let r : ℤ := if x ∈ C.activeOwners then C.deficit x else 0
    let r' : ℤ := if x ∈ C.activeOwners \ C.setJ then C.deficit x else 0
    8 * (C.deficit x : ℤ) ≤ 8 * (e + r + A.booked x) + (∑ z ∈ M.centers, A.weight x z) ∧
    3 * (C.deficit x : ℤ) ≤ 3 * (e + r' + A.booked x) + 2 * (privatePool M x).card := by
  have hb : 0 ≤ A.booked x := by unfold booked; omega
  have hw : 0 ≤ ∑ z ∈ M.centers, A.weight x z :=
    sum_nonneg fun z _ => by unfold weight; omega
  have hd : C.deficit x ≤ 2 := Nat.sub_le _ _
  dsimp only
  by_cases he : x ∈ C.setE0
  · split_ifs <;> omega
  by_cases hj : x ∈ C.setJ
  · have hf := (mem_filter.mp hj).2.2.2.1
    have : C.deficit x = 1 := by simp [deficit, hf]
    split_ifs <;> omega
  simp only [mem_sdiff, he, hj, not_false_eq_true, and_true, ↓reduceIte]
  by_cases hr : x ∈ C.activeOwners
  · rw [ite_eq_left hr]
    omega
  rw [ite_eq_right hr]
  by_cases hp : 0 < C.deficit x
  · have ht : (M.centers.filter (M.Y.Adj x)).card ≤ 2 := by
      by_contra! hn
      exact hr (mem_filter.mpr ⟨hx,he,hn⟩)
    rcases A.cover x hx he hj hp ht with ⟨hq,h⟩ | h | h
    · simp only [weight, sum_add_distrib, ← mul_sum, ← Nat.cast_sum]
      rcases h with h|h <;> omega
    · unfold booked; omega
    · unfold booked; omega
  · omega

private lemma deficit_bounds (A : Bookings C) :
    (C.centerBudget + 24 - 2 * M.excess + (C.slack : ℤ) ≤
      ∑ x ∈ C.activeOwners, (C.deficit x : ℤ)) ∧
    ((∑ z ∈ M.centers, max (2 : ℚ) ((M.demand z : ℚ) - 2)) +
      (24 - 2 * M.excess + (C.slack : ℤ) : ℚ) ≤
      (∑ x ∈ C.activeOwners \ C.setJ, (C.deficit x : ℚ)) +
        (2 : ℚ) / 3 * ((deferredPool M).card : ℚ)) := by
  have hp := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1
  have hd := C.deficit_sum (C.units_count (fun x => (hp x).1))
  have he : ∑ x ∈ M.units, (if x ∈ C.setE0 then (2 : ℤ) else 0) = 2 * (C.setE0.card : ℤ) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show C.setE0 ⊆ M.units from filter_subset _ _),
      sum_const, nsmul_eq_mul, mul_comm]
  have hj : ∑ x ∈ M.units, (if x ∈ C.setJ then (1 : ℤ) else 0) = (C.setJ.card : ℤ) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show C.setJ ⊆ M.units from filter_subset _ _),
      sum_const, nsmul_eq_mul, mul_one]
  have hr (S : Finset M.Vert) (hs : S ⊆ M.units) :
      ∑ x ∈ M.units, (if x ∈ S then (C.deficit x : ℤ) else 0) = ∑ x ∈ S, (C.deficit x : ℤ) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
  have ht : C.activeOwners ⊆ M.units := filter_subset _ _
  have h1 := sum_le_sum fun x hx => (A.unit_cost x hx).1
  have h2 := sum_le_sum fun x hx => (A.unit_cost x hx).2
  simp only [← mul_sum, sum_add_distrib, he, hj, hr _ ht, hr _ (sdiff_subset.trans ht)] at h1 h2
  have h3 := sum_le_sum fun z hz => (A.center_cost z hz).2.2
  have h4 := sum_le_sum fun z hz => (A.center_cost z hz).2.1
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_comm (s := M.centers)
    (t := M.units)] at h3
  rw [sum_add_distrib, ← mul_sum] at h4
  unfold centerBudget at hd ⊢
  have hb := A.total_booked
  have hg := C.spare_budget
  have ha := C.insertion_bound
  refine ⟨by omega, ?_⟩
  have hq := total_private M
  have hi :
      3 * ((∑ z ∈ M.centers, max (2 : ℤ) (M.demand z - 2)) +
        (24 - 2 * M.excess + (C.slack : ℤ))) ≤
      3 * (∑ x ∈ C.activeOwners \ C.setJ, (C.deficit x : ℤ)) +
        2 * ((deferredPool M).card : ℤ) := by omega
  have h : (3 : ℚ) * ((∑ z ∈ M.centers, max (2 : ℚ) ((M.demand z : ℚ) - 2)) +
      (24 - 2 * M.excess + (C.slack : ℤ) : ℚ)) ≤
      3 * (∑ x ∈ C.activeOwners \ C.setJ, (C.deficit x : ℚ)) +
        2 * ((deferredPool M).card : ℚ) := by exact_mod_cast hi
  linarith only [h]

end Bookings


-- Use private contacts once, preferring a path if two disjoint pairs
-- have enough common centers. The alternative needs eight triples.
private def Enough (M : LoadedMinFailure D) (x : M.Vert) (n k : ℕ) : Prop :=
  k ≤ ∑ z ∈ M.centers, (privNbrs M x z).card / n

-- A pair of private doubles contributes one pair at every common center.
-- The two pairs can use the same centers, since all four doubles are distinct.
def PathData (M : LoadedMinFailure D) (x : M.Vert) : Prop :=
  ∃ a b c d, IsInducedPath M.Y [a,b,c,d] ∧
    (∀ w ∈ [a,b,c,d], M.IsDoubleVert w ∧ M.IsPrivateTo w x) ∧
    8 ≤ (M.centers.filter (fun z => M.Y.Adj a z ∧ M.Y.Adj b z)).card ∧
    8 ≤ (M.centers.filter (fun z => M.Y.Adj c z ∧ M.Y.Adj d z)).card

def TriangleData (M : LoadedMinFailure D) (x : M.Vert) : Prop :=
  ∃ H T : Finset M.Vert, H.card = 3 ∧ T ⊆ M.centers ∧ 8 ≤ T.card ∧
    M.Y.IsClique (H : Set M.Vert) ∧
    (∀ w ∈ H, ∀ v, M.Y.Adj w v → v ≠ x → v ∉ H → v ∈ T) ∧
    (∀ w ∈ H, M.IsDoubleVert w ∧ M.IsPrivateTo w x ∧ ∀ z ∈ T, M.Y.Adj w z)

private def Deferred (M : LoadedMinFailure D) (x : M.Vert) : Prop :=
  3 ≤ (privatePool M x).card ∧ (Enough M x 2 16 ∨ Enough M x 3 8) ∧
    (PathData M x ∨ TriangleData M x)

private def Eligible (x : M.Vert) : Prop :=
  x ∈ M.units ∧ x ∉ C.setE0 ∧ x ∉ C.setJ ∧ 0 < C.deficit x ∧
    (M.centers.filter (M.Y.Adj x)).card ≤ 2

private noncomputable def outside (M : LoadedMinFailure D) (x z a b : M.Vert) :=
  univ.filter (fun w => w ∉ ({z,a,b} : Finset M.Vert) ∧ M.Y.Adj x w ∧ M.load w = 0)

private structure EdgeData (M : LoadedMinFailure D) (x z a b : M.Vert) : Prop where
  left : a ∈ privNbrs M x z
  right : b ∈ privNbrs M x z
  adj : M.Y.Adj a b
  zero : M.load a = 0
  zero' : M.load b = 0
  marks : 3 ≤ (outside M x z a b).card

private def Reservation (x z : M.Vert) : Prop :=
  C.Eligible x ∧ ¬ Deferred M x ∧ M.IsIsolatedUnit x ∧ 3 ≤ M.load x ∧
  z ∈ M.centers ∧ 4 ≤ M.demand z ∧ M.load z = 0 ∧ M.Y.Adj z x ∧
  ∃ a b, EdgeData M x z a b ∧ ∀ i, ∀ d ∈ C.unitSpokes i z, d.snd = x →
    C.IsWhollyOriginalDart i d ∧ C.IsWhollyOriginalDart i (C.nextSpoke i d) ∧
    (C.prevSpoke i d).snd ∈ ({a,b} : Finset M.Vert) ∧
    (C.nextSpoke i d).snd ∈ ({a,b} : Finset M.Vert)

private lemma EdgeData.mem {x z a b w : M.Vert} (h : EdgeData M x z a b)
    (hw : w ∈ ({a,b} : Finset M.Vert)) : M.IsDoubleVert w ∧ M.IsPrivateTo w x := by
  have hm : w ∈ privNbrs M x z := by
    rcases mem_insert.mp hw with rfl|hh
    · exact h.left
    · exact (mem_singleton.mp hh).symm ▸ h.right
  obtain ⟨h₁,_,h₂⟩ := mem_filter.mp hm
  exact ⟨(mem_filter.mp h₁).2,h₂⟩

private def Six (x z : M.Vert) (S : Finset M.Vert) : Prop :=
  (C.Eligible x ∧ ∀ w ∈ S, ∀ v, M.IsDoubleVert v → M.Y.Adj x v → M.Y.Adj w v → v ∈ S) ∧ ¬ Deferred M x ∧
  (∃ y ∈ M.centers, M.Y.Adj z y) ∧
  (∀ y ∈ M.units, y ≠ x → (S.filter (M.Y.Adj y)).card ≤ 1) ∧
  M.IsIsolatedUnit x ∧ M.load x = 0 ∧ (M.centers.filter (M.Y.Adj x)).card = 2 ∧
  M.IsCenterVert z ∧ 4 ≤ M.demand z ∧ M.Y.Adj x z ∧
  ∃ R₁ R₂ : Finset M.Vert, S = R₁ ∪ R₂ ∧ Disjoint R₁ R₂ ∧
    R₁.card = 3 ∧ R₂.card = 3 ∧
    IsAnticomplete M.Y (R₁ : Set M.Vert) (R₂ : Set M.Vert) ∧
    (∀ w ∈ R₁ ∪ R₂, M.IsDoubleVert w ∧ M.Y.Adj x w ∧ M.Y.Adj z w) ∧
    M.Y.IsClique (R₁ : Set M.Vert)

private noncomputable def reservations :=
  (univ : Finset (M.Vert × M.Vert)).filter fun p => C.Reservation p.1 p.2

private noncomputable def sixes :=
  (univ : Finset (M.Vert × M.Vert)).filter fun p => ∃ S, C.Six p.1 p.2 S

private lemma mem_res {p : M.Vert × M.Vert} :
    p ∈ C.reservations ↔ C.Reservation p.1 p.2 := by simp [reservations]

private lemma mem_six {p : M.Vert × M.Vert} :
    p ∈ C.sixes ↔ ∃ S, C.Six p.1 p.2 S := by simp [sixes]

private lemma owner_card (P : M.Vert → M.Vert → Prop) (x : M.Vert)
    (F : Finset (M.Vert × M.Vert)) (he : ∀ p, p ∈ F ↔ P p.1 p.2) :
    (atOwner F x).card = (univ.filter (P x)).card := by
  apply card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨h,eq⟩ := mem_filter.mp hp
    rw [← eq]
    exact mem_filter.mpr ⟨mem_univ _,(he _).mp h⟩
  · intro p hp q hq ep
    exact Prod.ext (((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm) ep
  · intro z hz
    exact ⟨(x,z),mem_filter.mpr ⟨(he _).mpr (mem_filter.mp hz).2,rfl⟩,rfl⟩

private def OwnerCases : Prop :=
  ∀ x, C.Eligible x → ¬ Deferred M x →
    C.deficit x ≤ (univ.filter (C.Reservation x)).card ∨
    C.deficit x ≤ (univ.filter fun z => ∃ S, C.Six x z S).card

private def FanSeparation : Prop :=
  ∀ z ∈ M.centers, ∀ i, ∀ d ∈ C.unitSpokes i z, ∀ e ∈ C.unitSpokes i z,
    C.Reservation d.snd z → C.Reservation e.snd z → d ≠ e →
    ¬ M.Y.Adj (C.prevSpoke i d).snd (C.nextSpoke i e).snd

private def ReservationLimits : Prop :=
  ∀ z ∈ M.centers,
    let k := (atCenter C.reservations z).card
    let q := (atCenter C.sixes z).card
    (M.demand z = 4 → k ≤ 1 ∧ k * q = 0) ∧
    (M.demand z = 5 → k ≤ 2) ∧ (M.demand z = 6 → k ≤ 3)

private lemma make_bookings (hc : C.OwnerCases) (hs : C.FanSeparation)
    (hl : C.ReservationLimits) :
    ∃ A : Bookings C, A.reserves = C.reservations ∧ A.groups = C.sixes := by
  classical
  let P := fun x z => if Deferred M x ∧ Enough M x 2 16 then (privNbrs M x z).card / 2 else 0
  let T := fun x z => if Deferred M x ∧ ¬ Enough M x 2 16 then (privNbrs M x z).card / 3 else 0
  let S := fun p => if h : p ∈ C.sixes then ((C.mem_six).mp h).choose else ∅
  have hS (p) (hp : p ∈ C.sixes) : C.Six p.1 p.2 (S p) := by
    simp only [S, hp, ↓reduceDIte]
    exact ((C.mem_six).mp hp).choose_spec
  refine ⟨⟨P,T,C.reservations,C.sixes,S,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hl⟩,rfl,rfl⟩
  · intro x hx he hj hd ht
    by_cases h : Deferred M x
    · left
      refine ⟨h.1,?_⟩
      by_cases hp : Enough M x 2 16
      · left; simpa [P,h,hp] using (show 16 ≤ ∑ z ∈ M.centers, (privNbrs M x z).card / 2 from hp)
      · right; simpa [T,h,hp] using (show 8 ≤ ∑ z ∈ M.centers, (privNbrs M x z).card / 3 from h.2.1.resolve_left hp)
    · right
      rw [owner_card C.Reservation x _ (fun _ => C.mem_res),
        owner_card (fun x z => ∃ W, C.Six x z W) x _ (fun _ => C.mem_six)]
      convert! hc x ⟨hx,he,hj,hd,ht⟩ h using 4
  · intro p hp
    obtain ⟨_,_,_,_,a,b,c,_⟩ := C.mem_res.mp hp
    exact ⟨a,b,c⟩
  · intro p hp
    exact (hS p hp).2.2.2.2
  · intro p hp
    exact (hS p hp).2.2.1
  · intro p hp
    exact (hS p hp).2.2.2.1
  · intro p hp
    simp [P,T,(hS p hp).2.1]
  · intro p hp
    obtain ⟨_,_,a,b,_,_,_,c,_⟩ := C.mem_res.mp hp
    exact ⟨a.1,c,b⟩
  · intro z _ i d hd hr
    obtain ⟨a,_,_,_,_,_,_,_,_,_,edge,h⟩ := C.mem_res.mp hr
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h i d hd rfl
    exact ⟨a.2.2.1,h₁,h₂,(edge.mem h₃).1,(edge.mem h₃).2,edge.mem h₄⟩
  · intro z hz i d hd e he h1 h2
    exact hs z hz i d hd e he (C.mem_res.mp h1) (C.mem_res.mp h2)
  · intro x _ z _
    by_cases hr : (x,z) ∈ C.reservations
    · obtain ⟨_,hn,_,_,_,_,_,_,a,b,edge,_⟩ := C.mem_res.mp hr
      change ¬ Deferred M x at hn
      simp only [P,T,hn,hr,false_and,↓reduceIte,mul_zero,zero_add]
      exact one_lt_card.mpr ⟨a,edge.left,b,edge.right,edge.adj.ne⟩
    · simp only [P,T,hr,↓reduceIte]
      split_ifs <;> first | omega | grind


namespace Deletion

open UnitRoot
variable (M : LoadedMinFailure D)
private abbrev subG (S : Finset M.Vert) := M.Y.induce (S : Set M.Vert)

private def failsOn (S : Finset M.Vert) (q : M.Vert → ℕ) :=
  GraphCapFails (subG M S) (fun v => 10 - q v.1)

private noncomputable def boost (q : M.Vert → ℕ) (r v : M.Vert) : ℕ :=
  q v + (if M.Y.Adj v r then 1 else 0)

private lemma start : failsOn M univ M.load := by
  let e : subG M univ ≃g M.Y :=
    { Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun v => ⟨⟨v,mem_univ _⟩,rfl⟩⟩ with
      map_rel_iff' := Iff.rfl }
  exact fail_iso e M.fails_loaded_caps (fun _ => rfl)

-- A charge strictly below that of a unit allows deletion of the two
-- vertices, with only the marked vertex contributing to the new charges.
private lemma lower {S : Finset M.Vert} {q : M.Vert → ℕ} (hf : failsOn M S q)
    (hc : ∀ v, q v ≤ 9) {x r : M.Vert} (hx : x ∈ S) (hr : r ∈ S)
    (hu : degIn M.Y S x + q x = 11)
    (ha : M.Y.Adj x r) (hl : q r < q x) :
    failsOn M ((S.erase x).erase r) (boost M q r) := by
  classical
  let u : ↥S := ⟨x,hx⟩
  let W := {i : ↥S | i ≠ u}
  let j : W := ⟨⟨r,hr⟩,fun h => ha.ne' (congrArg Subtype.val h)⟩
  let G := subG M S
  let H := G.induce W
  let B : Finset W := {j}
  let K := (B : Set W)ᶜ
  let a := fun v : ↥S => 10 - q v.val
  have hd : (deg G u : ℤ) - a u = 1 := by
    change (deg (M.Y.induce (S : Set M.Vert)) u : ℤ) - (↑(10 - q x : ℕ)) = 1
    rw [deg_ind]
    change (degIn M.Y S x : ℤ) - (↑(10 - q x : ℕ)) = 1
    have := hc x
    omega
  let T := (S.erase x).erase r
  let f : K → M.Vert := fun v => v.val.val.val
  have ht (v : K) : f v ∈ T := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,v.val.val.property⟩⟩
    · exact fun h => v.property (mem_singleton.mpr (Subtype.ext (Subtype.ext h)))
    · exact fun h => v.val.property (Subtype.ext h)
  let e : H.induce K ≃g subG M T :=
    { Equiv.ofBijective (fun v => (⟨f v,ht v⟩ : ↥T)) ⟨
        fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun t : ↥T => t.val) h))),
        fun v => by
          obtain ⟨hr',hv⟩ := mem_erase.mp v.property
          obtain ⟨hx',hv⟩ := mem_erase.mp hv
          let w : W := ⟨⟨v.val,hv⟩,fun h => hx' (congrArg Subtype.val h)⟩
          exact ⟨⟨w,fun h => hr' (congrArg (fun w : W => w.val.val) (mem_singleton.mp h))⟩,rfl⟩⟩ with
      map_rel_iff' := Iff.rfl }
  by_contra hn
  have hsurv : GraphCapSurvivesInt (H.induce K)
      (fun v => (a v.val.val : ℤ) - degIn H B v.val) := by
    have he : (fun v : K => (a v.val.val : ℤ) - degIn H B v.val) =
        fun v => ((10 - boost M q r (f v) : ℕ) : ℤ) := by
      funext v
      rw [degIn_sum,show B = {j} from rfl,sum_singleton]
      change (↑(10 - q (f v) : ℕ) : ℤ) - ↑(if M.Y.Adj (f v) r then 1 else 0 : ℕ) = _
      have := hc (f v)
      unfold boost
      split <;> omega
    rw [he]
    apply survive_of_not_fail
    intro hh
    apply hn
    apply fail_iso e.symm hh
    intro v
    exact congrArg (fun t : ↥T => 10 - boost M q r t.val) (e.apply_symm_apply v)
  obtain ⟨ω,α,hα,h0,hne⟩ := specialize H (fun v => a v.val) B inferInstance
    (by simp [B,SimpleGraph.IsIndepSet,Set.Pairwise]) hsurv
  have hh := annihilate_one G a u hd W (fun _ => Iff.rfl) hf ω j ha
  have ht' := detect_one _ _ j α hα (h0 j (mem_singleton_self _)) hne _ hh
  change 10 - q r < 10 - q x + 1 at ht'
  have := hc x
  omega


private lemma marked_core (S B U : Finset M.Vert)
    (hlo : 1 ≤ B.card) (hhi : B.card ≤ 2)
    (hU : 1 ≤ U.card ∧ U.card ≤ 2)
    (hsum : B.card ≤ 1 ∨ 2 ≤ U.card ∨ 3 ≤ ∑ v ∈ B, (M.load v : ℤ))
    (c : ℤ) (hp : 6 * B.card - (∑ v ∈ B, (M.load v : ℤ)) - M.potential U ≤ c)
    (hSB : Disjoint S B) (hSU : Disjoint (S ∪ B) U) (hall : S ∪ B ∪ U = univ)
    (hf : failsOn M S (fun v => M.load v + degIn M.Y B v)) :
    ∃ R : ProperChargedRestriction M, R.fVerts = S ∧ 12 ≤ R.H ∧ R.H ≤ 11 + c ∧
      (∀ v : R.FVert, R.charge v = M.load v.val + degIn M.Y B v.val) ∧
      ∀ v : R.FVert, R.cDemand v = M.demand v.val - degIn M.Y U v.val := by
  classical
  let q := fun v => M.load v + degIn M.Y B v
  let G := subG M S
  have hsize : S.card + B.card + U.card = M.verts.card := by
    have h := congrArg Finset.card hall
    rw [card_union_of_disjoint hSU,card_union_of_disjoint hSB,card_univ,size_eq] at h
    omega
  have hq (v) : q v ≤ 10 := by
    have := five M v
    have hh : degIn M.Y B v ≤ B.card := by
      rw [degIn_sum,← card_filter]
      exact card_filter_le _ _
    unfold q
    omega
  have hd (v : ↥S) :
      deg G v + degIn M.Y B v.val + degIn M.Y U v.val = deg M.Y v.val := by
    change deg (M.Y.induce (S : Set M.Vert)) v + _ + _ = _
    rw [deg_ind,← deg_univ,← hall]
    simp only [degIn_sum,sum_union hSU,sum_union hSB]
  have hl (v : ↥S) : q v.val + deg G v ≤ deg D v.val.val := by
    have hh : M.load v.val + deg M.Y v.val ≤ deg D v.val.val := M.load_le_deg_loss _
    have := hd v
    unfold q
    omega
  have hs (Z : Finset ↥S) (hz : Z.card < Fintype.card ↥S) :
      GraphCapSurvivesInt (G.induce (Z : Set ↥S)) (fun v => ((10 - q v.val.val : ℕ) : ℤ)) := by
    let f : ↥Z ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    rw [Fintype.card_coe] at hz
    apply (restriction M (H := G.induce (Z : Set ↥S)) f (fun _ _ => Iff.rfl)
      (by change Fintype.card ↥Z < _; rw [Fintype.card_coe]; omega) q ?_ ?_).2
    · intro v
      have hm : deg (G.induce (Z : Set ↥S)) v ≤ deg G v.val :=
        Nat.card_le_card_of_injective (fun z => ⟨z.1.1,z.2⟩) (fun i j e =>
          Subtype.ext (Subtype.ext (congrArg (fun t : G.neighborSet v.val => t.val) e)))
      exact le_trans (Nat.add_le_add_left hm _) (hl v.val)
    · intro A ha
      have hsub : A ⊆ S := by
        intro v hv
        obtain ⟨w,rfl⟩ := ha v hv
        exact w.val.property
      have hcard : A.card ≤ Z.card := by
        have h : A ⊆ Z.image Subtype.val := by
          intro v hv
          obtain ⟨w,rfl⟩ := ha v hv
          exact mem_image.mpr ⟨w.val,w.property,rfl⟩
        exact (card_le_card h).trans card_image_le
      have hh := disjoint_of_subset_left hsub hSB
      have hc : U.card + 1 ≤ (univ \ (A ∪ B)).card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,size_eq,card_union_of_disjoint hh]
        omega
      have := upper M
      exact charged_budget M (univ \ (A ∪ B)) B A (by omega) hhi
        (by omega)
        hh sdiff_disjoint
  have h := (reciprocal_reversal_and_cut_gluing G).2.2.1 (fun v => 10 - q v.val) ⟨hf,hs⟩
  have he : (fun v : (S : Set M.Vert) => (deg G v : ℤ) - ↑(10 - q v.val : ℕ)) =
      fun v => (deg G v : ℤ) + q v.val - 10 := by
    funext v
    have := hq v.val
    omega
  rw [he] at h
  let R : ProperChargedRestriction M :=
    ⟨S,by omega,fun v => q v.val,fun v => hq v.val,hl,fun v => by simpa only [congrFun he v] using h.1 v,h.2⟩
  refine ⟨R,rfl,?_,?_,fun _ => rfl,?_⟩
  · by_contra! hlow
    let f : ↥S ↪ M.Vert := Function.Embedding.subtype _
    have hb (Z : Finset ↥S) :
        inducedEdges G Z + ∑ v ∈ Z, q v.val ≤ 6 * Z.card + excessCapK Z.card := by
      let A := Z.image f
      have hsub : A ⊆ S := by
        intro v hv
        obtain ⟨w,_,rfl⟩ := mem_image.mp hv
        exact w.property
      suffices h : inducedEdges M.Y A + ∑ v ∈ A, q v ≤ 6 * A.card + excessCapK A.card by
        unfold A at h
        rw [edges_image (H := M.Y) (G := G) f (fun _ _ => Iff.rfl),
          sum_image f.injective.injOn,card_image_of_injective _ f.injective] at h
        exact h
      by_cases heq : A = S
      · rw [heq]
        change (inducedEdges M.Y S : ℤ) + (∑ v : ↥S, (q v.val : ℤ)) - 6 * (S.card : ℤ) < 12 at hlow
        rw [← attach_eq_univ, Finset.sum_attach S (fun v => (q v : ℤ)),← Nat.cast_sum] at hlow
        have := order_lower M
        unfold excessCapK
        omega
      have hlt := card_lt_card (show A ⊂ S from ⟨hsub,fun h => heq (Subset.antisymm hsub h)⟩)
      have hh := disjoint_of_subset_left hsub hSB
      have hc : U.card + 1 ≤ (univ \ (A ∪ B)).card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,size_eq,card_union_of_disjoint hh]
        omega
      have := upper M
      exact charged_budget M (univ \ (A ∪ B)) B A (by omega) hhi
        (by omega)
        hh sdiff_disjoint
    obtain ⟨P,hP⟩ := realize (G := D) (H := G) (f.trans (Function.Embedding.subtype _))
      (fun _ _ => Iff.rfl) (fun v => q v.val) (fun v => hq _) hl hb hf
    have hmin := M.least_order P
    rw [hP] at hmin
    change M.verts.card ≤ Fintype.card ↥S at hmin
    rw [Fintype.card_coe] at hmin
    omega
  · have hu : univ \ (S ∪ B) = U := by
      rw [← hall,union_sdiff_cancel_left hSU]
    have ht := complement_eq M (S ∪ B)
    rw [hu,edge_add M.Y S B hSB,sum_union hSB,card_union_of_disjoint hSB] at ht
    change (inducedEdges M.Y S : ℤ) + (∑ v : ↥S, (q v.val : ℤ)) - 6 * (S.card : ℤ) ≤ 11 + c
    rw [← attach_eq_univ, Finset.sum_attach S (fun v => (q v : ℤ))]
    simp only [q,Nat.cast_add,sum_add_distrib,← Nat.cast_sum] at ht ⊢
    have := upper M
    rw [← Nat.cast_sum] at hp
    omega
  · intro v
    change (deg G v : ℤ) + q v.val - 10 = (deg M.Y v.val : ℤ) + M.load v.val - 10 - _
    have hh := hd v
    unfold q
    omega



private lemma marked_restriction (S B U : Finset M.Vert)
    (hlo : 1 ≤ B.card) (hhi : B.card ≤ 2)
    (hU : U.card = B.card) (hp : M.potential U = 5 * B.card)
    (hSB : Disjoint S B) (hSU : Disjoint (S ∪ B) U) (hall : S ∪ B ∪ U = univ)
    (hf : failsOn M S (fun v => M.load v + degIn M.Y B v)) :
    ∃ R : ProperChargedRestriction M, R.fVerts = S ∧ 12 ≤ R.H ∧ R.H ≤ 11 + B.card ∧
      (∀ v : R.FVert, R.charge v = M.load v.val + degIn M.Y B v.val) ∧
      ∀ v : R.FVert, R.cDemand v = M.demand v.val - degIn M.Y U v.val := by
  apply marked_core M S B U hlo hhi (by omega) (by omega) B.card _ hSB hSU hall hf
  have : 0 ≤ ∑ v ∈ B, (M.load v : ℤ) := sum_nonneg fun _ _ => by omega
  omega

private lemma pair {x y r s : M.Vert} (hx : M.IsIsolatedUnit x) (hy : M.IsIsolatedUnit y)
    (hxy : x ≠ y) (hrs : r ≠ s) (hxr : M.Y.Adj x r) (hys : M.Y.Adj y s)
    (hlx : 3 ≤ M.load x) (hly : 3 ≤ M.load y) (hr : M.load r = 0) (hs : M.load s = 0) :
    ∃ R : ProperChargedRestriction M, R.fVerts.card + 4 = M.verts.card ∧ R.H ≤ 13 ∧
      (∀ v, v ∈ R.fVerts ↔ v ≠ x ∧ v ≠ y ∧ v ≠ r ∧ v ≠ s) ∧
      ∀ v : R.FVert, R.cDemand v = M.demand v.val - degIn M.Y {x,y} v.val := by
  classical
  have h₁ : x ≠ s := by rintro rfl; omega
  have h₂ : y ≠ r := by rintro rfl; omega
  have h₃ : x ≠ r := hxr.ne
  have h₄ : y ≠ s := hys.ne
  have hna := hx.2 _ hy.1
  have hnb := hy.2 _ hx.1
  have hdx := hx.1
  have hdy := hy.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hdx hdy
  have hf := lower M (start M) (fun v => (five M v).trans (by decide))
    (mem_univ _) (mem_univ _) (by rw [deg_univ]; omega) hxr (by omega)
  let T := ((univ : Finset M.Vert).erase x).erase r
  have hdeg : degIn M.Y T y + boost M M.load r y = 11 := by
    have he : degIn M.Y T y + (if M.Y.Adj y r then 1 else 0 : ℕ) = deg M.Y y := by
      rw [← deg_univ,degIn_sum,degIn_sum]
      dsimp [T]
      rw [sum_erase_add _ _ (by simp [h₃.symm])]
      have h := sum_erase_add (univ : Finset M.Vert)
        (fun w => if M.Y.Adj y w then 1 else 0 : M.Vert → ℕ) (mem_univ x)
      simpa [hnb] using h
    unfold boost
    omega
  have hg := lower M hf (fun v => by have := five M v; unfold boost; split <;> omega)
    (show y ∈ T by simp [T,h₂,hxy.symm]) (show s ∈ T by simp [T,hrs.symm,h₁.symm])
    hdeg hys (by unfold boost; split_ifs <;> omega)
  let S := (T.erase y).erase s
  have he : boost M (boost M M.load r) s = fun v => M.load v + degIn M.Y {r,s} v := by
    funext v
    simp only [boost,degIn_sum,sum_pair hrs,add_assoc]
  rw [he] at hg
  have hp : M.potential {x,y} = 10 := by
    have h := handshake_in M.Y {x,y}
    simp only [sum_pair hxy,degIn_sum] at h
    simp [hna,hnb] at h
    have e1 : M.demand x = 1 := hx.1
    have e2 : M.demand y = 1 := hy.1
    simp [LoadedMinFailure.potential,hxy,e1,e2]
    omega
  have hSB : Disjoint S {r,s} := by simp [S,T,disjoint_insert_right]
  have hSU : Disjoint (S ∪ {r,s}) {x,y} := by
    simp [S,T,disjoint_insert_right,h₁,h₂,h₃,h₄]
  have hall : S ∪ {r,s} ∪ {x,y} = univ := by
    ext v
    simp [S,T]
    tauto
  have hB : ({r,s} : Finset M.Vert).card = 2 := by simp [hrs]
  have hU : ({x,y} : Finset M.Vert).card = 2 := by simp [hxy]
  obtain ⟨R,e,_,hH,_,hd⟩ := marked_restriction M S {r,s} {x,y} (by omega) hB.le
    (hU.trans hB.symm) (by rw [hp,hB]; norm_num) hSB hSU hall hg
  rw [hB] at hH
  refine ⟨R,?_,by omega,?_,hd⟩
  · rw [e]
    have h := congrArg Finset.card hall
    rw [card_union_of_disjoint hSU,card_union_of_disjoint hSB,hB,hU,card_univ,size_eq] at h
    omega
  · intro v
    rw [e]
    simp [S,T]
    tauto


private lemma no_four (R : ProperChargedRestriction M) (hc : 9 ≤ R.fVerts.card)
    (hH : R.H ≤ 13) (a b c d : R.FVert)
    (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hcc : R.IsCUnit c) (hd : R.IsCUnit d)
    (hab : R.F.Adj a b) (hbc : R.F.Adj b c) (hcd : R.F.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : False := by
  classical
  let G := R.F.induce (R.cUnits : Set R.FVert)
  let f : ∀ v, R.IsCUnit v → ↥R.cUnits :=
    fun v hv => ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  let K := G.connectedComponentMk (f a ha)
  let W := {u : ↥R.cUnits // G.connectedComponentMk u = K}
  have e1 : G.connectedComponentMk (f b hb) = K :=
    ConnectedComponent.sound (show G.Adj (f b hb) (f a ha) from hab.symm).reachable
  have e2 : G.connectedComponentMk (f c hcc) = K :=
    (ConnectedComponent.sound (show G.Adj (f c hcc) (f b hb) from hbc.symm).reachable).trans e1
  have e3 : G.connectedComponentMk (f d hd) = K :=
    (ConnectedComponent.sound (show G.Adj (f d hd) (f c hcc) from hcd.symm).reachable).trans e2
  let g : W → R.FVert := fun v => v.val.val
  have hs : ({a,b,c,d} : Finset R.FVert) ⊆ univ.image g := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨⟨f _ ha,rfl⟩,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨⟨f _ hb,e1⟩,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨⟨f _ hcc,e2⟩,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨⟨f _ hd,e3⟩,mem_univ _,rfl⟩
  have hh : Nat.card W ≤ 3 := (excess_thirteen_unit_component_le_three M R hc hH).1 K
  have hle := (card_le_card hs).trans card_image_le
  rw [Nat.card_eq_fintype_card] at hh
  simp [hab.ne,hbc.ne,hcd.ne,hac,had,hbd] at hle
  omega



private lemma single {x r : M.Vert} (hx : M.IsUnitVert x) (hxr : M.Y.Adj x r)
    (hl : M.load r < M.load x) :
    ∃ R : ProperChargedRestriction M, R.fVerts.card + 2 = M.verts.card ∧ R.H = 12 ∧
      (∀ v, v ∈ R.fVerts ↔ v ≠ x ∧ v ≠ r) ∧
      (∀ v : R.FVert, R.charge v = M.load v.val + if M.Y.Adj v.val r then 1 else 0) ∧
      ∀ v : R.FVert, R.cDemand v = M.demand v.val - if M.Y.Adj v.val x then 1 else 0 := by
  classical
  have hu : M.demand x = 1 := hx
  have hd : degIn M.Y univ x + M.load x = 11 := by
    rw [deg_univ]
    unfold LoadedMinFailure.demand at hu
    omega
  have hf := lower M (start M) (fun v => (five M v).trans (by decide))
    (mem_univ _) (mem_univ _) hd hxr hl
  let S := ((univ : Finset M.Vert).erase x).erase r
  have hSB : Disjoint S {r} := by simp [S]
  have hSU : Disjoint (S ∪ {r}) {x} := by simp [S,hxr.ne]
  have hall : S ∪ {r} ∪ {x} = univ := by ext; simp [S]
  have hp : M.potential {x} = 5 * (({r} : Finset M.Vert).card : ℤ) := by
    have h := handshake_in M.Y {x}
    simp only [sum_singleton,degIn_sum] at h
    simp at h
    simp [LoadedMinFailure.potential,hu,h]
  have he : boost M M.load r = fun v => M.load v + degIn M.Y {r} v := by
    funext v; simp only [boost,degIn_sum,sum_singleton]
  rw [he] at hf
  obtain ⟨R,e,h₁,h₂,hq,hc⟩ := marked_restriction M S {r} {x} (by simp) (by simp)
    (by simp) hp hSB hSU hall hf
  refine ⟨R,?_,by simp at h₂; omega,?_,?_,?_⟩
  · rw [e]
    have h := congrArg Finset.card hall
    rw [card_union_of_disjoint hSU,card_union_of_disjoint hSB,card_singleton,
      card_singleton,card_univ,size_eq] at h
    omega
  · intro v
    rw [e]
    simp [S,and_comm]
  · intro v
    rw [hq,degIn_sum,sum_singleton]
  · intro v
    rw [hc,degIn_sum,sum_singleton]
    split <;> simp



-- After marking v at x, a remaining unit edge u-k cannot have a
-- lower-charge neighbor w outside the edge. A second deletion would
-- remove both x and u from k's demand.
private lemma shared {x u v k w : M.Vert} (hx : M.IsUnitVert x)
    (hu : M.IsDoubleVert u) (hk : M.IsDoubleVert k)
    (hxu : M.Y.Adj x u) (hxv : M.Y.Adj x v) (hxk : M.Y.Adj x k)
    (huv : M.Y.Adj u v) (huk : M.Y.Adj u k) (hvk : M.Y.Adj v k)
    (hl : M.load v < M.load x) (hwx : w ≠ x) (hwv : w ≠ v)
    (huw : M.Y.Adj u w) (hw : M.load w = 0) : M.Y.Adj w v := by
  classical
  by_contra hmiss
  have hwk : w ≠ k := fun e => hmiss (e.symm ▸ hvk.symm)
  have hx' : M.demand x = 1 := hx
  have hu' : M.demand u = 2 := hu
  have hk' : M.demand k = 2 := hk
  have hdx : degIn M.Y univ x + M.load x = 11 := by
    rw [deg_univ]
    unfold LoadedMinFailure.demand at hx'
    omega
  have hf := lower M (start M) (fun i => (five M i).trans (by decide))
    (mem_univ _) (mem_univ _) hdx hxv hl
  let T := ((univ : Finset M.Vert).erase x).erase v
  have hdeg : degIn M.Y T u + boost M M.load v u = 11 := by
    have he : degIn M.Y T u + 1 + 1 = deg M.Y u := by
      rw [← deg_univ,degIn_sum,degIn_sum]
      have h₁ := sum_erase_add (univ : Finset M.Vert)
        (fun j => if M.Y.Adj u j then 1 else 0 : M.Vert → ℕ) (mem_univ x)
      have h₂ := sum_erase_add ((univ : Finset M.Vert).erase x)
        (fun j => if M.Y.Adj u j then 1 else 0 : M.Vert → ℕ) (show v ∈ univ.erase x by simp [hxv.ne'])
      simp only [huv,hxu.symm,↓reduceIte] at h₁ h₂
      exact (congrArg (· + 1) h₂).trans h₁
    unfold LoadedMinFailure.demand at hu'
    simp only [boost,huv,↓reduceIte]
    omega
  have hg := lower M hf (fun i => by have := five M i; unfold boost; split <;> omega)
    (show u ∈ T by simp [T,huv.ne,hxu.ne']) (show w ∈ T by simp [T,hwv,hwx])
    hdeg huw (by simp [boost,huv,hmiss,hw])
  let S := (T.erase u).erase w
  have he : boost M (boost M M.load v) w = fun i => M.load i + degIn M.Y {v,w} i := by
    funext i
    simp only [boost,degIn_sum,sum_pair hwv.symm,add_assoc]
  rw [he] at hg
  have hp : M.potential {x,u} = 10 := by
    have h := handshake_in M.Y {x,u}
    simp only [sum_pair hxu.ne,degIn_sum] at h
    simp [hxu,hxu.symm] at h
    simp [LoadedMinFailure.potential,hxu.ne,hx',hu']
    omega
  have hSB : Disjoint S {v,w} := by simp [S,T,disjoint_insert_right]
  have hSU : Disjoint (S ∪ {v,w}) {x,u} := by
    simp [S,T,disjoint_insert_right,hxv.ne,hwx.symm,huv.ne,huw.ne]
  have hall : S ∪ {v,w} ∪ {x,u} = univ := by ext; simp [S,T]; tauto
  have hB : ({v,w} : Finset M.Vert).card = 2 := by simp [hwv.symm]
  obtain ⟨R,e,_,_,_,hd⟩ := marked_restriction M S {v,w} {x,u} (by omega) hB.le
    (by simp [hB,hxu.ne]) (by rw [hp,hB]; norm_num) hSB hSU hall hg
  let t : R.FVert := ⟨k,by rw [e]; simp [S,T,hxk.ne',huk.ne',hvk.ne',hwk.symm]⟩
  have hpos : 1 ≤ R.cDemand t := R.pos_demands t
  rw [hd,degIn_sum,sum_pair hxu.ne] at hpos
  simp [t,hk',hxk.symm,huk.symm] at hpos


end Deletion


private lemma EdgeData.flip {x z a b : M.Vert} (h : EdgeData M x z a b) :
    EdgeData M x z b a := by
  refine ⟨h.right,h.left,h.adj.symm,h.zero',h.zero,?_⟩
  simpa only [outside,show ({z,b,a} : Finset M.Vert) = {z,a,b} by
    ext w; simp; tauto] using h.marks

private lemma EdgeData.orient {x z a b w : M.Vert} (h : EdgeData M x z a b)
    (hw : w ∈ ({a,b} : Finset M.Vert)) : ∃ v, EdgeData M x z w v := by
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact ⟨_,h⟩
  · exact ⟨_,h.flip⟩

private lemma edge_pair {x y z a b c d : M.Vert}
    (hx : M.IsIsolatedUnit x) (hy : M.IsIsolatedUnit y)
    (hxy : x ≠ y) (hlx : 3 ≤ M.load x) (hly : 3 ≤ M.load y)
    (E : EdgeData M x z a b) (F : EdgeData M y z c d) :
    ∃ R : ProperChargedRestriction M, 9 ≤ R.fVerts.card ∧ R.H ≤ 13 ∧
      (∀ v ∈ ({a,b} : Finset M.Vert), ∃ w : R.FVert, w.val = v ∧ R.IsCUnit w) ∧
      (∀ v ∈ ({c,d} : Finset M.Vert), ∃ w : R.FVert, w.val = v ∧ R.IsCUnit w) ∧
      (∀ v u, v ∈ ({a,b} : Finset M.Vert) → u ∈ ({c,d} : Finset M.Vert) → v ≠ u) ∧
      (M.Y.Adj z x → M.Y.Adj z y → M.demand z = 4 →
        ∃ w : R.FVert, w.val = z ∧ R.IsCDouble w) := by
  classical
  obtain ⟨r,hr⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) E.marks)
  obtain ⟨s,hs,hsr⟩ := exists_mem_ne (lt_of_lt_of_le (by decide : 1 < 3) F.marks) r
  obtain ⟨_,hrn,hxr,hr0⟩ := mem_filter.mp hr
  obtain ⟨_,hsn,hys,hs0⟩ := mem_filter.mp hs
  obtain ⟨R,hsize,hH,hv,hd⟩ := Deletion.pair M hx hy hxy hsr.symm hxr hys hlx hly hr0 hs0
  have hcard : 9 ≤ R.fVerts.card := by
    have h := (E.mem (mem_insert_self a _)).1
    change (deg M.Y a : ℤ) + M.load a - 10 = 2 at h
    rw [E.zero] at h
    have hh : deg M.Y a < M.verts.card := by
      rw [← UnitRoot.size_eq,deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
      exact M.Y.degree_lt_card_verts a
    omega
  have lift (v : M.Vert) (hw : M.IsDoubleVert v) (hnr : v ≠ r) (hns : v ≠ s)
      (hp : M.IsPrivateTo v x ∨ M.IsPrivateTo v y) :
      ∃ w : R.FVert, w.val = v ∧ R.IsCUnit w := by
    have hvx : v ≠ x := by rintro rfl; exact nonunit hw hx.1
    have hvy : v ≠ y := by rintro rfl; exact nonunit hw hy.1
    let w : R.FVert := ⟨v,(hv v).mpr ⟨hvx,hvy,hnr,hns⟩⟩
    refine ⟨w,rfl,?_⟩
    unfold ProperChargedRestriction.IsCUnit
    rw [hd,UnitRoot.degIn_sum,sum_pair hxy]
    have e : M.demand v = 2 := hw
    rcases hp with hp|hp <;> simp [w,e,hp x hx.1,hp y hy.1,hxy,hxy.symm]
  have l (v : M.Vert) (h : v ∈ ({a,b} : Finset M.Vert)) :
      ∃ w : R.FVert, w.val = v ∧ R.IsCUnit w := by
    obtain ⟨hw,hp⟩ := E.mem h
    exact lift _ hw (fun e => hrn (mem_insert_of_mem (e ▸ h)))
      (fun e => hxy.symm ((hp y hy.1).mp (e.symm ▸ hys.symm))) (.inl hp)
  have t (v : M.Vert) (h : v ∈ ({c,d} : Finset M.Vert)) :
      ∃ w : R.FVert, w.val = v ∧ R.IsCUnit w := by
    obtain ⟨hw,hp⟩ := F.mem h
    exact lift _ hw (fun e => hxy ((hp x hx.1).mp (e.symm ▸ hxr.symm)))
      (fun e => hsn (mem_insert_of_mem (e ▸ h))) (.inr hp)
  have ne (v u : M.Vert) (h : v ∈ ({a,b} : Finset M.Vert)) (g : u ∈ ({c,d} : Finset M.Vert)) :
      v ≠ u := by
    rintro rfl
    exact hxy (((F.mem g).2 x hx.1).mp (((E.mem h).2 x hx.1).mpr rfl))
  refine ⟨R,hcard,hH,l,t,ne,?_⟩
  intro zx zy dz
  let w : R.FVert := ⟨z,(hv z).mpr ⟨zx.ne,zy.ne,fun e => hrn (by simp [e]),
    fun e => hsn (by simp [e])⟩⟩
  refine ⟨w,rfl,?_⟩
  unfold ProperChargedRestriction.IsCDouble
  rw [hd,UnitRoot.degIn_sum,sum_pair hxy]
  simp [w,dz,zx,zy]

private lemma edge_separation {x y z a b c d : M.Vert}
    (hx : M.IsIsolatedUnit x) (hy : M.IsIsolatedUnit y)
    (hxy : x ≠ y) (hlx : 3 ≤ M.load x) (hly : 3 ≤ M.load y)
    (E : EdgeData M x z a b) (F : EdgeData M y z c d) : ¬ M.Y.Adj a c := by
  classical
  intro hac
  obtain ⟨R,hcard,hH,l,t,ne,_⟩ := edge_pair hx hy hxy hlx hly E F
  obtain ⟨A,ea,hA⟩ := l a (by simp)
  obtain ⟨B,eb,hB⟩ := l b (by simp)
  obtain ⟨C,ec,hC⟩ := t c (by simp)
  obtain ⟨D,ed,hD⟩ := t d (by simp)
  apply Deletion.no_four M R hcard hH B A C D hB hA hC hD
  · change M.Y.Adj B.val A.val
    rw [eb,ea]; exact E.adj.symm
  · change M.Y.Adj A.val C.val
    rwa [ea,ec]
  · change M.Y.Adj C.val D.val
    rw [ec,ed]; exact F.adj
  · exact fun h => ne b c (by simp) (by simp) (eb.symm.trans ((congrArg Subtype.val h).trans ec))
  · exact fun h => ne b d (by simp) (by simp) (eb.symm.trans ((congrArg Subtype.val h).trans ed))
  · exact fun h => ne a d (by simp) (by simp) (ea.symm.trans ((congrArg Subtype.val h).trans ed))

private lemma separated : C.FanSeparation := by
  intro z _ i d hd e he h₁ h₂ hne
  obtain ⟨_,_,hx,hlx,_,_,_,_,a,b,E,h⟩ := h₁
  obtain ⟨_,_,hy,hly,_,_,_,_,u,v,F,g⟩ := h₂
  have hxy : d.snd ≠ e.snd := by
    intro hEq
    exact hne (Dart.ext d e (Prod.ext (((C.unit_mem i z _).mp hd).1.trans
      ((C.unit_mem i z _).mp he).1.symm) hEq))
  obtain ⟨_,ed⟩ := E.orient (h i d hd rfl).2.2.1
  obtain ⟨_,ee⟩ := F.orient (g i e he rfl).2.2.2
  exact edge_separation hx hy hxy hlx hly ed ee


private lemma private_subset {x : M.Vert} {H T : Finset M.Vert}
    (ht : T ⊆ M.centers) (ht8 : 8 ≤ T.card)
    (hw : ∀ w ∈ H, M.IsDoubleVert w ∧ M.IsPrivateTo w x ∧ ∀ z ∈ T, M.Y.Adj w z) :
    H ⊆ privatePool M x ∧ ∀ z ∈ T, H ⊆ privNbrs M x z := by
  constructor
  · intro w h
    obtain ⟨hd,hp,ha⟩ := hw w h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,?_⟩,hp⟩
    exact ht8.trans (card_le_card fun z hz => mem_filter.mpr ⟨ht hz,ha z hz⟩)
  · intro z hz w h
    obtain ⟨hd,hp,ha⟩ := hw w h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,(ha z hz).symm,hp⟩

private lemma TriangleData.deferred {x : M.Vert} (h : TriangleData M x) : Deferred M x := by
  have tri := h
  obtain ⟨H,T,hH,ht,ht8,_,_,hw⟩ := h
  obtain ⟨hp,hn⟩ := private_subset ht ht8 hw
  refine ⟨hH ▸ card_le_card hp,Or.inr ?_,Or.inr tri⟩
  unfold Enough
  calc
    8 ≤ T.card := ht8
    _ = ∑ _z ∈ T, (1 : ℕ) := by simp
    _ ≤ ∑ z ∈ T, (privNbrs M x z).card / 3 := sum_le_sum fun z hz => by
      have := card_le_card (hn z hz)
      omega
    _ ≤ _ := sum_le_sum_of_subset ht

private lemma PathData.deferred {x : M.Vert} (h : PathData M x) : Deferred M x := by
  classical
  have path := h
  obtain ⟨a,b,c,d,hp,hw,h₁,h₂⟩ := h
  have hn := hp.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  let A : Finset M.Vert := {a,b}
  let B : Finset M.Vert := {c,d}
  let P := fun z => M.Y.Adj a z ∧ M.Y.Adj b z
  let Q := fun z => M.Y.Adj c z ∧ M.Y.Adj d z
  have he : A.card = 2 := by simp [A,hn.1.1]
  have hf : B.card = 2 := by simp [B,hn.2.2.1]
  have hAB : Disjoint A B := by simp [A,B]; grind
  have hu : (A ∪ B).card = 4 := by rw [card_union_of_disjoint hAB,he,hf]
  obtain ⟨ha,ha'⟩ := private_subset (x := x) (H := A) (filter_subset P M.centers) h₁ (by
    intro w h
    have hm := hw w (by simp [A] at h; simp; tauto)
    refine ⟨hm.1,hm.2,fun z hz => ?_⟩
    have e := (mem_filter.mp hz).2
    simp [A] at h
    rcases h with rfl|rfl
    · exact e.1
    · exact e.2)
  obtain ⟨hb,hb'⟩ := private_subset (x := x) (H := B) (filter_subset Q M.centers) h₂ (by
    intro w h
    have hm := hw w (by simp [B] at h; simp; tauto)
    refine ⟨hm.1,hm.2,fun z hz => ?_⟩
    have e := (mem_filter.mp hz).2
    simp [B] at h
    rcases h with rfl|rfl
    · exact e.1
    · exact e.2)
  refine ⟨by have := card_le_card (union_subset ha hb); omega,Or.inl ?_,Or.inl path⟩
  unfold Enough
  have hle : (M.centers.filter P).card + (M.centers.filter Q).card ≤
      ∑ z ∈ M.centers, (privNbrs M x z).card / 2 := by
    rw [card_filter,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    change (if P z then 1 else 0) + (if Q z then 1 else 0) ≤ _
    by_cases hp : P z
    · have e := ha' z (mem_filter.mpr ⟨hz,hp⟩)
      by_cases hq : Q z
      · have := card_le_card (union_subset e (hb' z (mem_filter.mpr ⟨hz,hq⟩)))
        simp only [hp,hq,↓reduceIte]; omega
      · have := card_le_card e
        simp only [hp,hq,↓reduceIte]; omega
    · by_cases hq : Q z
      · have := card_le_card (hb' z (mem_filter.mpr ⟨hz,hq⟩))
        simp only [hp,hq,↓reduceIte]; omega
      · simp [hp,hq]
  exact (Nat.add_le_add h₁ h₂).trans hle



private lemma triple_zero (R : ProperChargedRestriction M) (hc : 9 ≤ R.fVerts.card)
    (hH : R.H = 12) (a b v : R.FVert)
    (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hv : R.IsCUnit v)
    (hab : R.F.Adj a b) (hav : R.F.Adj a v) (hne : b ≠ v) : R.charge a = 0 := by
  classical
  have hbv := (excess_twelve_unit_cliques_and_double_indep M R hH).1 b a v hb ha hv hne hab.symm hav
  have hh := (excess_thirteen_no_unit_k8_and_edge_charge M R hc (by omega)).2 hH
  apply (hh.2.2 {a,b,v} (by simp [hab.ne,hav.ne,hne]) ?_ ?_).1 a (by simp)
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  · intro w hw u hu h
    simp only [mem_coe,mem_insert,mem_singleton] at hw hu
    rcases hw with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl <;>
      first | contradiction | assumption | exact Adj.symm (by assumption)

private lemma private_flank {x z a b : M.Vert} (hx : M.IsIsolatedUnit x)
    (hxz : M.Y.Adj x z) (hl : M.load z < M.load x)
    (ha : M.IsDoubleVert a) (hb : M.IsDoubleVert b) (ha0 : M.load a = 0)
    (hxa : M.Y.Adj x a) (hxb : M.Y.Adj x b) (hza : M.Y.Adj z a) (hzb : M.Y.Adj z b)
    (hab : M.Y.Adj a b) : M.IsPrivateTo a x := by
  intro v hv
  refine ⟨fun h => ?_,by rintro rfl; exact hxa.symm⟩
  by_contra hne
  have hvz : v ≠ z := fun e => hx.2 _ (e ▸ hv) hxz
  obtain ⟨R,hsize,hH,hverts,hq,hd⟩ := Deletion.single M hx.1 hxz hl
  have hcard : 9 ≤ R.fVerts.card := by
    have he := ha
    change (deg M.Y a : ℤ) + M.load a - 10 = 2 at he
    have hh : deg M.Y a < M.verts.card := by
      rw [← UnitRoot.size_eq,deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
      exact M.Y.degree_lt_card_verts a
    omega
  let A : R.FVert := ⟨a,(hverts a).mpr ⟨hxa.ne',hza.ne'⟩⟩
  let B : R.FVert := ⟨b,(hverts b).mpr ⟨hxb.ne',hzb.ne'⟩⟩
  let W : R.FVert := ⟨v,(hverts v).mpr ⟨hne,hvz⟩⟩
  have ca : R.IsCUnit A := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]
    simp [A,show M.demand a = 2 from ha,hxa.symm]
  have cb : R.IsCUnit B := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]
    simp [B,show M.demand b = 2 from hb,hxb.symm]
  have cv : R.IsCUnit W := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]
    simp [W,show M.demand v = 1 from hv,mt Adj.symm (hx.2 v hv)]
  have hh := triple_zero R hcard hH A B W ca cb cv hab h (fun e =>
    nonunit hb ((show b = v from congrArg Subtype.val e).symm ▸ hv))
  rw [hq] at hh
  simp [A,hza.symm] at hh

private lemma reserve_demand {x z a b w : M.Vert} (hx : M.IsIsolatedUnit x)
    (hz : M.IsCenterVert z) (hxz : M.Y.Adj x z)
    (ha : M.IsDoubleVert a) (hb : M.IsDoubleVert b)
    (hxa : M.Y.Adj x a) (hxb : M.Y.Adj x b) (hza : M.Y.Adj z a) (hzb : M.Y.Adj z b)
    (hab : M.Y.Adj a b) (hw : w ∉ ({z,a,b} : Finset M.Vert))
    (hxw : M.Y.Adj x w) (hl : M.load w < M.load x) : 4 ≤ M.demand z := by
  by_contra! hh
  have he : M.demand z = 3 := by unfold LoadedMinFailure.IsCenterVert at hz; omega
  obtain ⟨R,_,hH,hverts,_,hd⟩ := Deletion.single M hx.1 hxw hl
  simp only [mem_insert,mem_singleton,not_or] at hw
  let A : R.FVert := ⟨a,(hverts a).mpr ⟨hxa.ne',Ne.symm hw.2.1⟩⟩
  let B : R.FVert := ⟨b,(hverts b).mpr ⟨hxb.ne',Ne.symm hw.2.2⟩⟩
  let Z : R.FVert := ⟨z,(hverts z).mpr ⟨hxz.ne',Ne.symm hw.1⟩⟩
  apply (excess_twelve_unit_cliques_and_double_indep M R hH).2 Z A B ?_ ?_ ?_ hza hzb hab
  · unfold ProperChargedRestriction.IsCDouble
    rw [hd]
    simp [Z,he,hxz.symm]
  · unfold ProperChargedRestriction.IsCUnit
    rw [hd]
    simp [A,show M.demand a = 2 from ha,hxa.symm]
  · unfold ProperChargedRestriction.IsCUnit
    rw [hd]
    simp [B,show M.demand b = 2 from hb,hxb.symm]



-- In the unloaded neighborhood case, each center-free double run
-- has length at most two. An unbroken order then supplies a fan.
private structure RunShape (x : M.Vert) : Prop where
  layer : ∀ i, ∃ z, (C.layerGraph i).Adj x z ∧ M.IsCenterVert z ∧
    ∀ v, (C.layerGraph i).Adj x v → v ≠ z → M.IsDoubleVert v
  matching : ∀ a b c, M.Y.Adj x a → M.Y.Adj x b → M.Y.Adj x c →
    M.IsDoubleVert a → M.IsDoubleVert b → M.IsDoubleVert c →
    M.Y.Adj a b → M.Y.Adj a c → b = c

private structure ShortRuns (x : M.Vert) : Prop extends C.RunShape x where
  iso : M.IsIsolatedUnit x
  unloaded : ∀ w, M.Y.Adj x w → M.load w = 0

private lemma corner_adj {d : (C.tri ℓ).graph.Dart} (h : C.IsWhollyOriginalDart ℓ d) :
    M.Y.Adj d.snd (C.prevSpoke ℓ d).snd ∧ (C.layerGraph ℓ).Adj d.fst (C.prevSpoke ℓ d).snd := by
  constructor
  · rw [prev_tgt,← C.face_src ℓ d]
    exact C.layer_le ℓ h.2.1
  · rw [← C.prev_src ℓ d]
    exact ((C.good_iff ℓ _).mp h).2.2

private lemma RunShape.spokes {x z : M.Vert} (h : C.RunShape x)
    (hz : (C.layerGraph ℓ).Adj x z)
    (hw : ∀ v, (C.layerGraph ℓ).Adj x v → v ≠ z → M.IsDoubleVert v)
    (d : (C.tri ℓ).graph.Dart) (hx : d.fst = x)
    (hh : C.IsWhollyOriginalDart ℓ d) (hk : C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d)) :
    let e : (C.tri ℓ).graph.Dart := ⟨(x,z),C.layer_le_tri ℓ hz⟩
    d = e ∨ d = C.prevSpoke ℓ e ∨ d = C.nextSpoke ℓ e := by
  intro e
  obtain ⟨ha,hb⟩ := C.corner_adj ℓ hh
  obtain ⟨hc,hd⟩ := C.corner_adj ℓ hk
  rw [prev_next] at hc
  have ht : (C.layerGraph ℓ).Adj x (C.nextSpoke ℓ d).snd := by
    rw [← hx,← C.next_src ℓ d]
    exact hk.1
  have hs : (C.layerGraph ℓ).Adj x d.snd := by rw [← hx]; exact hh.1
  rw [hx] at hb
  by_cases h₁ : d.snd = z
  · exact .inl (Dart.ext _ _ (Prod.ext hx h₁))
  by_cases h₂ : (C.nextSpoke ℓ d).snd = z
  · have he : C.nextSpoke ℓ d = e := Dart.ext _ _ (Prod.ext ((C.next_src ℓ d).trans hx) h₂)
    exact .inr (.inl (by rw [← he,prev_next]))
  by_cases h₃ : (C.prevSpoke ℓ d).snd = z
  · have he : C.prevSpoke ℓ d = e := Dart.ext _ _ (Prod.ext ((C.prev_src ℓ d).trans hx) h₃)
    exact .inr (.inr (by rw [← he,next_prev]))
  have he := h.matching _ _ _ (C.layer_le ℓ hs) (C.layer_le ℓ hb) (C.layer_le ℓ ht)
    (hw _ hs h₁) (hw _ hb h₃) (hw _ ht h₂) ha hc.symm
  rw [prev_tgt] at he
  exact (C.opposite_ne ℓ d he).elim

private lemma RunShape.degree_bound {x : M.Vert} (h : C.RunShape x) :
    deg (C.layerGraph ℓ) x ≤ 3 + 2 * C.fLayer ℓ x := by
  classical
  obtain ⟨z,hz,_,hw⟩ := h.layer ℓ
  let e : (C.tri ℓ).graph.Dart := ⟨(x,z),C.layer_le_tri ℓ hz⟩
  let A : Finset (C.tri ℓ).graph.Dart := {e,C.prevSpoke ℓ e,C.nextSpoke ℓ e}
  let B := fun b : Bool => (C.dartsAt ℓ x).filter fun d =>
    C.original ℓ d ∧ ¬ C.IsWhollyOriginalDart ℓ (if b then C.nextSpoke ℓ d else d)
  have hs : (C.dartsAt ℓ x).filter (C.original ℓ) ⊆ A ∪ B false ∪ B true := by
    intro d hd
    obtain ⟨ha,ho⟩ := mem_filter.mp hd
    by_cases h₁ : C.IsWhollyOriginalDart ℓ d
    · by_cases h₂ : C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d)
      · refine mem_union_left _ (mem_union_left _ ?_)
        simp only [A,mem_insert,mem_singleton]
        exact h.spokes C ℓ hz hw d ((C.at_iff ℓ _ _).mp ha) h₁ h₂
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,ho,h₂⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,ho,h₁⟩))
  have ho : ((C.dartsAt ℓ x).filter (C.original ℓ)).card = deg (C.layerGraph ℓ) x := by
    rw [card_filter]; exact C.orig_count ℓ x
  have ht : A.card ≤ 3 := by
    have h₁ := card_insert_le e ({C.prevSpoke ℓ e,C.nextSpoke ℓ e} : Finset _)
    have h₂ := card_insert_le (C.prevSpoke ℓ e) ({C.nextSpoke ℓ e} : Finset _)
    rw [card_singleton] at h₂
    unfold A
    omega
  have hh := card_le_card hs
  have he (b) : (B b).card = C.fLayer ℓ x := C.broken_card ℓ x b
  have := card_union_le A (B false)
  have := card_union_le (A ∪ B false) (B true)
  have := he true
  have := he false
  omega



private lemma rotate_face {d : (C.tri ℓ).graph.Dart} (h : C.IsWhollyOriginalDart ℓ d) :
    C.IsWhollyOriginalDart ℓ (C.facePerm ℓ d) := by
  exact ⟨h.2.1,h.2.2,by rw [face_cube]; exact h.1⟩

private lemma same_layer {i j : Fin 2} {x y : M.Vert}
    (hi : (C.layerGraph i).Adj x y) (hj : (C.layerGraph j).Adj x y) : i = j := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rfl
  · exact (SimpleGraph.disjoint_left.mp C.layers_disjoint x y hi hj).elim
  · exact (SimpleGraph.disjoint_left.mp C.layers_disjoint x y hj hi).elim
  · rfl

private lemma ShortRuns.reserve {x z : M.Vert} (h : C.ShortRuns x)
    (hz : (C.layerGraph ℓ).Adj x z) (hc : M.IsCenterVert z)
    (hw : ∀ v, (C.layerGraph ℓ).Adj x v → v ≠ z → M.IsDoubleVert v)
    (hf : C.fLayer ℓ x = 0) (he : C.Eligible x) (hn : ¬ Deferred M x)
    (hl : 3 ≤ M.load x) : C.Reservation x z := by
  classical
  let e : (C.tri ℓ).graph.Dart := ⟨(x,z),C.layer_le_tri ℓ hz⟩
  let a := (C.prevSpoke ℓ e).snd
  let b := (C.nextSpoke ℓ e).snd
  have full (d : (C.tri ℓ).graph.Dart) (hd : d.fst = x) (ho : C.original ℓ d) :
      C.IsWhollyOriginalDart ℓ d ∧ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d) := by
    have hh (k : Bool) : C.IsWhollyOriginalDart ℓ (if k then C.nextSpoke ℓ d else d) := by
      by_contra h'
      exact (card_pos.mpr ⟨d,mem_filter.mpr ⟨(C.at_iff ℓ x d).mpr hd,ho,h'⟩⟩).ne'
        ((C.broken_card ℓ x k).trans hf)
    exact ⟨hh false,hh true⟩
  obtain ⟨h₁,h₂⟩ := full e rfl hz
  obtain ⟨hza,hxa⟩ := C.corner_adj ℓ h₁
  obtain ⟨hbz,_⟩ := C.corner_adj ℓ h₂
  rw [prev_next] at hbz
  change M.Y.Adj z a at hza
  change M.Y.Adj b z at hbz
  change (C.layerGraph ℓ).Adj x a at hxa
  have hxb : (C.layerGraph ℓ).Adj x b := by
    have ht := h₂.1
    rw [next_src] at ht
    exact ht
  have ha := hw a hxa hza.ne'
  have hb := hw b hxb hbz.ne
  have hab : M.Y.Adj a b := by
    let u := C.prevSpoke ℓ e
    let v := C.prevSpoke ℓ u
    have hu : u.fst = x := C.prev_src ℓ e
    have hv : v.fst = x := (C.prev_src ℓ u).trans hu
    have hg := (full u hu ((C.good_iff ℓ _).mp h₁).2.2).1
    obtain ⟨had,_⟩ := C.corner_adj ℓ hg
    obtain ⟨h₃,h₄⟩ := full v hv ((C.good_iff ℓ _).mp hg).2.2
    have hv' : v = e ∨ v = u ∨ v = C.nextSpoke ℓ e := h.spokes C ℓ hz hw v hv h₃ h₄
    change M.Y.Adj a v.snd at had
    rcases hv' with eq|eq|eq
    · have hvu : C.nextSpoke ℓ v = u := C.next_prev ℓ u
      rw [eq] at hvu
      have hh : a = b := congrArg (fun t : (C.tri ℓ).graph.Dart => t.snd) hvu.symm
      unfold a at hh
      rw [prev_tgt] at hh
      exact (C.opposite_ne ℓ e hh).elim
    · rw [eq] at had
      exact (had.ne rfl).elim
    · rw [eq] at had
      exact had
  have xz := C.layer_le ℓ hz
  have xa := C.layer_le ℓ hxa
  have xb := C.layer_le ℓ hxb
  have pz := h.unloaded z xz
  have pa := h.unloaded a xa
  have pb := h.unloaded b xb
  have hmarks : 3 ≤ (outside M x z a b).card := by
    have hs : M.Y.neighborFinset x ⊆ outside M x z a b ∪ {z,a,b} := by
      intro w hw
      have hxw := (mem_neighborFinset _ _ _).mp hw
      by_cases hm : w ∈ ({z,a,b} : Finset M.Vert)
      · exact mem_union_right _ hm
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hm,hxw,h.unloaded _ hxw⟩)
    have hle := (card_le_card hs).trans (card_union_le _ _)
    have hsize := UnitRoot.unit_deg M h.iso.1
    have := UnitRoot.five M x
    rw [show ({z,a,b} : Finset M.Vert).card = 3 by simp [hza.ne,hbz.ne',hab.ne]] at hle
    omega
  obtain ⟨w,hw'⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hmarks)
  obtain ⟨_,hwn,hxw,pw⟩ := mem_filter.mp hw'
  have hm := reserve_demand h.iso hc xz ha hb xa xb hza hbz.symm hab hwn hxw (by omega)
  have hpa := private_flank h.iso xz (by omega) ha hb pa xa xb hza hbz.symm hab
  have hpb := private_flank h.iso xz (by omega) hb ha pb xb xa hbz.symm hza hab.symm
  refine ⟨he,hn,h.iso,hl,mem_filter.mpr ⟨mem_univ _,hc⟩,hm,pz,xz.symm,a,b,
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,hza,hpa⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,hbz.symm,hpb⟩,hab,pa,pb,hmarks⟩,?_⟩
  intro i d hd eq
  obtain ⟨ed,ho,_⟩ := (C.unit_mem i _ _).mp hd
  unfold original at ho
  rw [ed,eq] at ho
  have : i = ℓ := C.same_layer ho.symm hz
  subst i
  have de : d = e.symm := Dart.ext d _ (Prod.ext ed eq)
  rw [de]
  have hh := C.rotate_face ℓ (C.rotate_face ℓ h₂)
  unfold nextSpoke at hh
  rw [face_cube] at hh
  refine ⟨hh,?_,?_,?_⟩
  · rw [nextSpoke,Dart.symm_symm]
    exact C.rotate_face ℓ h₁
  · rw [prev_tgt]; exact mem_insert_of_mem (mem_singleton_self _)
  · rw [nextSpoke,Dart.symm_symm,← C.prev_tgt ℓ e]; exact mem_insert_self _ _



private lemma ShortRuns.cover {x : M.Vert} (h : C.ShortRuns x)
    (he : C.Eligible x) (hn : ¬ Deferred M x) :
    C.deficit x ≤ (univ.filter (C.Reservation x)).card := by
  classical
  have ht := he.2.2.2.1
  unfold deficit f at ht ⊢
  have hl : 3 ≤ M.load x := by
    have ha := h.degree_bound C 0
    have hb := h.degree_bound C 1
    have hu := UnitRoot.unit_deg M h.iso.1
    have eq : M.Y.neighborFinset x =
        (C.layerGraph 0).neighborFinset x ∪ (C.layerGraph 1).neighborFinset x := by
      ext w
      simp only [mem_neighborFinset,mem_union,← C.layers_sup,sup_adj]
    rw [eq] at hu
    have hs := card_union_le ((C.layerGraph 0).neighborFinset x) ((C.layerGraph 1).neighborFinset x)
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree] at ha hb
    omega
  obtain ⟨a,ha,ca,wa⟩ := h.layer 0
  obtain ⟨b,hb,cb,wb⟩ := h.layer 1
  have hne : a ≠ b := by
    rintro rfl
    exact SimpleGraph.disjoint_left.mp C.layers_disjoint x a ha hb
  let S := univ.filter (C.Reservation x)
  have h₀ (hf : C.fLayer 0 x = 0) : a ∈ S :=
    mem_filter.mpr ⟨mem_univ _,h.reserve C 0 ha ca wa hf he hn hl⟩
  have h₁ (hf : C.fLayer 1 x = 0) : b ∈ S :=
    mem_filter.mpr ⟨mem_univ _,h.reserve C 1 hb cb wb hf he hn hl⟩
  change _ ≤ S.card
  by_cases ha' : C.fLayer 0 x = 0
  · by_cases hb' : C.fLayer 1 x = 0
    · have := one_lt_card.mpr ⟨a,h₀ ha',b,h₁ hb',hne⟩
      omega
    · have := card_pos.mpr ⟨a,h₀ ha'⟩
      omega
  · have := card_pos.mpr ⟨b,h₁ (by omega)⟩
    omega

private def LocalAlternatives : Prop :=
  ∀ x, C.Eligible x → PathData M x ∨ TriangleData M x ∨ C.ShortRuns x ∨
    (¬ Deferred M x → C.deficit x ≤ (univ.filter fun z => ∃ S, C.Six x z S).card)

private lemma owner_cases (h : C.LocalAlternatives) : C.OwnerCases := by
  intro x he hn
  rcases h x he with hp|ht|hs|hg
  · exact (hn hp.deferred).elim
  · exact (hn ht.deferred).elim
  · exact .inl (hs.cover C he hn)
  · exact .inr (hg hn)


private lemma lower_triangle {x r : M.Vert} (hx : M.IsUnitVert x) (hxr : M.Y.Adj x r)
    (hl : M.load r < M.load x) (hsize : 11 ≤ M.verts.card)
    (H : Finset M.Vert) (hH : H.card = 3) (hc : M.Y.IsClique (H : Set M.Vert))
    (hn : r ∉ H) (hd : ∀ w ∈ H, M.IsDoubleVert w ∧ M.Y.Adj x w) :
    TriangleData M x := by
  classical
  obtain ⟨R,hcR,h12,hv,hq,hb⟩ := Deletion.single M hx hxr hl
  let K := univ.filter fun u : R.FVert => u.val ∈ H
  have mem (u : R.FVert) : u ∈ K ↔ u.val ∈ H := by simp [K]
  have lift (w) (hw : w ∈ H) : w ∈ R.fVerts := (hv w).mpr
    ⟨(hd w hw).2.ne',fun e => hn (e ▸ hw)⟩
  have hK : K.card = 3 := by
    rw [← hH]
    exact card_bij (fun u _ => u.val) (fun u hu => (mem u).mp hu)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w,lift w hw⟩,(mem _).mpr hw,rfl⟩)
  have hu (u : R.FVert) (h : u ∈ K) : R.IsCUnit u := by
    obtain ⟨he,ha⟩ := hd u.val ((mem _).mp h)
    unfold ProperChargedRestriction.IsCUnit
    rw [hb]
    simp [show M.demand u.val = 2 from he,ha.symm]
  have hcl : R.F.IsClique (K : Set R.FVert) :=
    fun u h v g e => hc ((mem u).mp h) ((mem v).mp g) (fun t => e (Subtype.ext t))
  obtain ⟨hzero,hext⟩ := ((excess_thirteen_no_unit_k8_and_edge_charge M R (by omega)
    (by omega)).2 h12).2.2 K hK hu hcl
  have zero (w) (hw : w ∈ H) : M.load w = 0 ∧ ¬ M.Y.Adj w r := by
    have hh := hzero ⟨w,lift w hw⟩ ((mem _).mpr hw)
    rw [hq] at hh
    simpa using hh
  have common (u) (hU : u ∈ H) (w) (hw : w ∉ H) (hwx : w ≠ x) (huw : M.Y.Adj u w) :
      M.IsCenterVert w ∧ ∀ v ∈ H, M.Y.Adj v w := by
    have hwr : w ≠ r := fun e => (zero u hU).2 (e ▸ huw)
    let W : R.FVert := ⟨w,(hv w).mpr ⟨hwx,hwr⟩⟩
    obtain ⟨hlo,hp⟩ := hext W (fun h => hw ((mem W).mp h))
    have hw0 := (hp ⟨⟨u,lift u hU⟩,(mem _).mpr hU,huw.symm⟩).1
    rw [hq] at hw0
    have hw' : M.load w = 0 := by simpa using (Nat.eq_zero_of_add_eq_zero_right hw0)
    have all (v) (hV : v ∈ H) : M.Y.Adj v w := by
      by_cases e : u = v
      · exact e ▸ huw
      have hcard : 0 < ((H.erase u).erase v).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm e,hV⟩),card_erase_of_mem hU,hH]
        decide
      obtain ⟨k,hk⟩ := card_pos.mp hcard
      obtain ⟨hkv,hk⟩ := mem_erase.mp hk
      obtain ⟨hku,hk⟩ := mem_erase.mp hk
      exact (Deletion.shared M hx (hd u hU).1 (hd k hk).1 (hd u hU).2 (hd v hV).2
        (hd k hk).2 (hc hU hV e) (hc hU hk hku.symm) (hc hV hk hkv.symm)
        (by rw [(zero v hV).1]; omega) hwx (fun e => hw (e.symm ▸ hV)) huw hw').symm
    have hfilter : K.filter (R.F.Adj W) = K :=
      filter_eq_self.mpr fun v h => (all v.val ((mem _).mp h)).symm
    rw [hfilter,hK,hb] at hlo
    change 1 + (↑(3 : ℕ) : ℤ) ≤ M.demand w - if M.Y.Adj w x then 1 else 0 at hlo
    exact ⟨by unfold LoadedMinFailure.IsCenterVert; split at hlo <;> omega,all⟩
  obtain ⟨u,hU⟩ := card_pos.mp (show 0 < H.card by omega)
  let T := M.Y.neighborFinset u \ insert x H
  have hT (w) (h : w ∈ T) : M.IsCenterVert w ∧ ∀ v ∈ H, M.Y.Adj v w := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    exact common u hU w (fun e => hb (mem_insert_of_mem e))
      (fun e => hb (mem_insert.mpr (.inl e))) ((mem_neighborFinset _ _ _).mp ha)
  refine ⟨H,T,hH,fun w hw => mem_filter.mpr ⟨mem_univ _,(hT w hw).1⟩,?_,hc,?_,?_⟩
  · have hle := card_le_card (show M.Y.neighborFinset u ⊆ insert x H ∪ T by
      intro w hw; by_cases h : w ∈ insert x H
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,h⟩))
    have hh := hle.trans (card_union_le _ _)
    have := card_insert_le x H
    have he := (hd u hU).1
    change (deg M.Y u : ℤ) + M.load u - 10 = 2 at he
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree,(zero u hU).1] at he
    omega
  · intro v hV w adj ne out
    exact mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr ((common v hV w out ne adj).2 u hU),
      by simp [ne,out]⟩
  · intro v hV
    refine ⟨(hd v hV).1,?_,fun w hw => (hT w hw).2 v hV⟩
    intro w hw
    refine ⟨fun ha => ?_,by rintro rfl; exact (hd v hV).2.symm⟩
    by_contra hne
    have hout : w ∉ H := fun h => nonunit (hd w h).1 hw
    have hcen := (common v hV w hout hne ha).1
    unfold LoadedMinFailure.IsCenterVert at hcen
    unfold LoadedMinFailure.IsUnitVert at hw
    omega



namespace Short
open MvPolynomial Finsupp
open UnitRoot
variable {A : Type*} [Fintype A]

private lemma edge_dvd {G : SimpleGraph A} (ω : EdgeOrientation G) {x y : A} (h : G.Adj x y) :
    X x - X y ∣ graphPolynomial G ω := by
  classical
  let e : G.edgeSet := ⟨s(x,y),h⟩
  have he : s((ω.chooseDart e).fst,(ω.chooseDart e).snd) = s(x,y) := ω.edge_eq e
  unfold graphPolynomial
  rw [← Finset.mul_prod_erase _ _ (mem_univ e)]
  apply dvd_mul_of_dvd_left
  rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b]; exact ⟨-1,by ring⟩

-- On the diagonal i + r = a(i)+1, the intermediate coefficients
-- vanish at the original caps. The endpoint with i=0 vanishes too
-- because the second neighbor s has exponent zero.
omit [Fintype A] in
private lemma diagonal (F : MvPolynomial A ℚ) (a : A → ℕ) {i r s : A}
    (hir : i ≠ r) (_his : i ≠ s) (hrs : r ≠ s) (ha : a i ≤ a r)
    (hf : CapFails a F) (hr : X i - X r ∣ F) (hs : X i - X s ∣ F)
    (α : A →₀ ℕ) (hi : α i = a i + 1) (hr0 : α r = 0) (hs0 : α s = 0)
    (hb : ∀ w, w ≠ i → α w ≤ a w) : F.coeff α = 0 := by
  classical
  have coeff_sub (p q : MvPolynomial A ℚ) (t) : (p-q).coeff t = p.coeff t - q.coeff t := by simp
  let β := α - single i (a i + 1)
  have bi : β i = 0 := by simp [β,tsub_apply,hi]
  have br : β r = 0 := by simp [β,tsub_apply,hr0]
  have bs : β s = 0 := by simp [β,tsub_apply,hs0]
  obtain ⟨P,hP⟩ := hr
  let t (k : ℕ) := β + single i k + single r (a i - k)
  have hh (k) (hk : k ≤ a i) : P.coeff (t k) = 0 := by
    induction k with
    | zero =>
      have hz : F.coeff (single r 1 + t 0) = 0 := by
        obtain ⟨Q,hQ⟩ := hs
        rw [hQ,sub_mul,coeff_sub,coeff_X_mul',coeff_X_mul']
        simp [t,hir.symm,hrs,bi,bs]
      rw [hP,sub_mul,coeff_sub,coeff_X_mul',coeff_X_mul] at hz
      simpa [t,bi,single_apply,hir,hir.symm] using hz
    | succ k ih =>
      have hl : single i 1 + t k = single r 1 + t (k+1) := by
        unfold t
        rw [show a i - k = 1 + (a i - (k+1)) by omega,single_add,single_add]
        abel
      have hz := hf (single i 1 + t k) (by
        intro v
        by_cases hv : v = i
        · subst v; simp [t,bi,hir.symm]; omega
        by_cases hv' : v = r
        · subst v; simp [t,br,hir]; omega
        have := hb v hv
        simp [t,β,tsub_apply,Ne.symm hv,Ne.symm hv',this])
      rw [hP,sub_mul,coeff_sub,coeff_X_mul,hl,coeff_X_mul,ih (by omega)] at hz
      simpa using hz
  have hα : α = single i 1 + t (a i) := by
    ext v
    by_cases hv : v = i
    · subst v; simp [t,bi,hi,add_comm]
    · simp [t,β,tsub_apply,Ne.symm hv]
  rw [hP,sub_mul,coeff_sub,coeff_X_mul',coeff_X_mul',ite_eq_right (by simp [hr0] : r ∉ α.support)]
  rw [ite_eq_left (by simp [hi] : i ∈ α.support),hα]
  simp [hh]


private lemma exterior (M : LoadedMinFailure D) (U : Finset M.Vert) {i r s : M.Vert}
    (hU : 3 ≤ U.card ∨ 7 ≤ M.load r + M.load s)
    (hi : i ∈ U) (hr : r ∉ U) (hs : s ∉ U) (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) :
    let R := (U : Set M.Vert)ᶜ
    let B : Finset R := {⟨r,hr⟩,⟨s,hs⟩}
    ∃ ω : EdgeOrientation (M.Y.induce R), ∃ α : R →₀ ℕ, (∀ v, α v ≤ M.cap v.1) ∧
      (∀ v ∈ B, α v = 0) ∧ (graphPolynomial _ ω).coeff α ≠ 0 := by
  classical
  let R := (U : Set M.Vert)ᶜ
  let G := M.Y.induce R
  let x : R := ⟨r,hr⟩
  let y : R := ⟨s,hs⟩
  have hxy : x ≠ y := fun e => hrs (congrArg Subtype.val e)
  let B : Finset R := {x,y}
  let K := (B : Set R)ᶜ
  let f : K ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  let T : Finset M.Vert := {r,s}
  let q := fun v => M.load v + degIn M.Y T v
  have eq (v : R) : degIn M.Y T v.val = degIn G B v := by
    simp only [T,B,degIn_sum,sum_pair hrs,sum_pair hxy]
    rfl
  have hlt : Fintype.card K < M.verts.card := by
    rw [← UnitRoot.size_eq]
    apply Fintype.card_lt_of_injective_not_surjective f f.injective
    intro sur
    obtain ⟨v,hv⟩ := sur i
    exact v.val.property (show f v ∈ U from hv.symm ▸ hi)
  have hrest := restriction M (H := G.induce K) f (fun _ _ => Iff.rfl) hlt q (by
    intro v
    change M.load v.val.val + degIn M.Y T v.val.val + deg (G.induce K) v ≤ deg D v.val.val.val
    rw [eq]
    have hh : degIn G B v.val + deg (G.induce K) v = deg G v.val := deg_out G B v
    have hh' : deg G v.val ≤ deg M.Y v.val.val :=
      Nat.card_le_card_of_injective (fun z => ⟨z.1.1,z.2⟩) (fun i j e =>
        Subtype.ext (Subtype.ext (congrArg (fun t : M.Y.neighborSet v.val.val => t.val) e)))
    have h : M.load v.val.val + deg M.Y v.val.val ≤ deg D v.val.val.val := M.load_le_deg_loss _
    omega) (by
    intro Z hz
    have h₁ : 0 < U.card := card_pos.mpr ⟨i,hi⟩
    have hp : 3 ≤ U.card ∨ 7 ≤ ∑ v ∈ T, (M.load v : ℤ) := by
      rw [show T = {r,s} from rfl,sum_pair hrs]; omega
    have := upper M
    apply charged_budget_core M U T Z (by omega) (by simp [T,hrs]) (by omega)
    · apply Finset.disjoint_left.mpr
      intro v hv h
      obtain ⟨w,rfl⟩ := hz v hv
      apply w.property
      rcases mem_insert.mp h with he|he
      · exact mem_insert.mpr (.inl (Subtype.ext he))
      · exact mem_insert.mpr (.inr (mem_singleton.mpr (Subtype.ext (mem_singleton.mp he))))
    · apply Finset.disjoint_left.mpr
      intro v hv h
      rcases mem_union.mp h with h|h
      · obtain ⟨w,rfl⟩ := hz v h
        exact w.val.property hv
      · simp only [T,mem_insert,mem_singleton] at h
        rcases h with rfl|rfl <;> contradiction)
  have hv : GraphCapSurvivesInt (G.induce K)
      (fun v => (M.cap v.val.val : ℤ) - degIn G B v.val) := by
    have he : (fun v : K => (M.cap v.val.val : ℤ) - degIn G B v.val) =
        fun v => ((10 - q (f v) : ℕ) : ℤ) := by
      funext v
      have hh := hrest.1 v
      change M.load v.val.val + degIn M.Y T v.val.val ≤ 10 at hh
      change (M.cap v.val.val : ℤ) - degIn G B v.val =
        ((10 - (M.load v.val.val + degIn M.Y T v.val.val) : ℕ) : ℤ)
      rw [eq] at hh ⊢
      unfold LoadedMinFailure.cap
      omega
    rw [he]
    exact hrest.2
  have hind : G.IsIndepSet (B : Set R) := by
    rw [isIndepSet_iff]
    intro a ha b hb ne
    simp only [B,mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (ne rfl).elim
    · exact hn
    · exact fun h => hn h.symm
    · exact (ne rfl).elim
  exact specialize G (fun v => M.cap v.val) B inferInstance hind hv

private lemma short_pair (M : LoadedMinFailure D) (U : Finset M.Vert) (hU : 3 ≤ U.card)
    {i r s : M.Vert} (hi : i ∈ U) (hr : r ∉ U) (hs : s ∉ U) (hrs : r ≠ s)
    (hir : M.Y.Adj i r) (his : M.Y.Adj i s) (hl : M.load r ≤ M.load i)
    (hp : PaysDemands M.Y U (fun v => M.demand v - if v = i then 1 else 0)) :
    M.Y.Adj r s := by
  classical
  by_contra hn
  have hh := exterior M U (Or.inl hU) hi hr hs hrs hn
  let R := (U : Set M.Vert)ᶜ
  let G := M.Y.induce R
  let x : R := ⟨r,hr⟩
  let y : R := ⟨s,hs⟩
  let B : Finset R := {x,y}
  obtain ⟨ω,α,hα,h0,hne⟩ := hh
  change (graphPolynomial G ω).coeff α ≠ 0 at hne
  let a := fun v : M.Vert => if v = r ∨ v = s then (0 : ℤ) else
    (M.cap v : ℤ) + if v = i then 1 else 0
  have hs' : GraphCapSurvivesInt G (fun v => a v.val) := by
    have hh (v : R) : (α v : ℤ) ≤ a v.val := by
      unfold a
      split
      · next h =>
        have hm : v ∈ B := by
          rcases h with e|e
          · exact mem_insert.mpr (.inl (Subtype.ext e))
          · exact mem_insert.mpr (.inr (mem_singleton.mpr (Subtype.ext e)))
        simp [h0 v hm]
      · have := hα v
        split <;> omega
    refine ⟨fun v => le_trans (by simp) (hh v),fun ω' => ⟨α,hh,?_⟩⟩
    obtain ⟨_,hε,he⟩ := capFails_iff_coeff_zero.1 G ω ω'
    rcases hε with rfl|rfl <;> simp [he,hne]
  have ht := (reciprocal_reversal_and_cut_gluing M.Y).2.1 a U (by convert! hs' using 1)
    (Or.inr (by
      refine ⟨hp.1,fun o => ?_⟩
      obtain ⟨t,hrow,hb⟩ := hp.2 o
      refine ⟨t,hrow,fun u => ?_⟩
      have h := hb u
      have h₁ : u.val ≠ r := fun e => hr (e ▸ u.property)
      have h₂ : u.val ≠ s := fun e => hs (e ▸ u.property)
      simp only [a,h₁,h₂,or_self,↓reduceIte]
      simp only [demand_eq] at h
      omega))
  obtain ⟨o⟩ : Nonempty (EdgeOrientation M.Y) := by
    have h : ∀ e : M.Y.edgeSet, ∃ d : M.Y.Dart, d.edge = e.1 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v => exact ⟨⟨(u,v), he⟩, rfl⟩
    exact ⟨⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩⟩
  obtain ⟨t,ht,ht'⟩ := ht.2 o
  have hbt (w : M.Vert) (hwi : w ≠ i) : t w ≤ M.cap w := by
    have h := ht w
    simp only [a,hwi,↓reduceIte] at h
    split at h <;> omega
  have hu : t i = M.cap i + 1 := by
    have h := ht i
    simp [a,hir.ne,his.ne] at h
    by_contra hh
    apply ht' (M.fails_loaded_caps o t _)
    intro v
    by_cases hvi : v = i
    · subst v
      change t i ≤ M.cap i
      omega
    exact hbt v hvi
  apply ht'
  apply diagonal _ M.cap hir.ne his.ne hrs (by unfold LoadedMinFailure.cap; omega)
    (M.fails_loaded_caps o) (edge_dvd o hir) (edge_dvd o his) _ hu _ _ hbt
  · simpa [a] using ht r
  · simpa [a] using ht s


omit [Fintype A] in
private theorem squareRow (a b c d : A) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) (k : Prop) [Decidable k] :
    ∃ t : A →₀ ℕ, ((X a - X c) * (X a - X d) * (X b - X c) * (X b - X d) *
      (if k then X c - X d else 1) : MvPolynomial A ℚ).coeff t ≠ 0 ∧ (∀ i, 1 ≤ t i) ∧ (k → 2 ≤ t c) := by
  classical
  have eq (m n : A →₀ ℕ) : m = n ↔ m a = n a ∧ m b = n b ∧ m c = n c ∧ m d = n d := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      ext i
      rcases all i with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c (if k then 2 else 1) +
    Finsupp.single d 1,?_,?_⟩
  · by_cases h : k <;>
      simp only [h,ite_true,ite_false,mul_one,mul_sub,sub_mul, X,monomial_mul_monomial,
        AddMonoidAlgebra.coeff_sub_apply,coeff_monomial] <;>
      norm_num [eq,Finsupp.single_apply,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]
  · constructor
    · intro i
      rcases all i with rfl|rfl|rfl|rfl <;> simp [Finsupp.single_apply] <;> split_ifs <;> omega

    · intro h; simp [h]; omega

set_option maxHeartbeats 800000 in
private theorem squarePay (G : SimpleGraph A) (a b c d : A) (ab : a ≠ b) (cd : c ≠ d)
    (ac : G.Adj a c) (ad : G.Adj a d) (bc : G.Adj b c) (bd : G.Adj b d)
    (miss : ¬G.Adj a b) (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (ω : EdgeOrientation G) :
    ∃ t : A →₀ ℕ, (graphPolynomial G ω).coeff t ≠ 0 ∧ (∀ i, 1 ≤ t i) ∧ (G.Adj c d → 2 ≤ t c) := by
  classical
  let p (e : G.edgeSet) : MvPolynomial A ℚ :=
    X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  have sign (x y : A) (h : G.Adj x y) : ∃ z : ℚ, z ≠ 0 ∧
      p ⟨s(x,y),h⟩ = MvPolynomial.C z * (X x - X y) := by
    have he : s((ω.chooseDart ⟨s(x,y),h⟩).fst,(ω.chooseDart ⟨s(x,y),h⟩).snd) = s(x,y) :=
      ω.edge_eq _
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨1,one_ne_zero,by simp [p,h₁,h₂]⟩
    · exact ⟨-1,by simp,by simp [p,h₁,h₂]⟩
  let E : Finset G.edgeSet := if h : G.Adj c d then {⟨s(c,d),h⟩} else ∅
  have hz : ∃ z : ℚ, z ≠ 0 ∧ (∏ e ∈ E, p e) =
      MvPolynomial.C z * (if G.Adj c d then X c - X d else 1) := by
    by_cases h : G.Adj c d
    · simpa [E,h] using sign c d h
    exact ⟨1,one_ne_zero,by simp [E,h]⟩
  have sub (x y : G.edgeSet) : x = y ↔ x.val = y.val := Subtype.ext_iff
  have he : (univ : Finset G.edgeSet) = insert ⟨s(a,c),ac⟩ (insert ⟨s(a,d),ad⟩
      (insert ⟨s(b,c),bc⟩ (insert ⟨s(b,d),bd⟩ E))) := by
    ext e
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have hh : G.Adj x y := he
      have hne := hh.ne
      have hE : (⟨s(x,y),he⟩ : G.edgeSet) ∈ E ↔ s(x,y) = s(c,d) := by
        by_cases h : G.Adj c d
        · simp [E,h,sub]
        simp [E,h]
        grind [Adj.symm]
      simp only [mem_univ,true_iff,mem_insert,hE,sub,Sym2.eq_iff]
      have := all x
      have := all y
      grind [Adj.symm]
  have no (x y : A) (h : G.Adj x y) (hx : x ≠ c) (hx' : x ≠ d) :
      (⟨s(x,y),h⟩ : G.edgeSet) ∉ E := by
    unfold E
    split <;> simp [sub,hx,hx']
  obtain ⟨z,hz,ez⟩ := hz
  obtain ⟨z₁,h₁,e₁⟩ := sign a c ac
  obtain ⟨z₂,h₂,e₂⟩ := sign a d ad
  obtain ⟨z₃,h₃,e₃⟩ := sign b c bc
  obtain ⟨z₄,h₄,e₄⟩ := sign b d bd
  obtain ⟨t,hn,ht⟩ := squareRow a b c d ab ac.ne ad.ne bc.ne bd.ne cd all (G.Adj c d)
  refine ⟨t,?_,ht⟩
  change (∏ e, p e).coeff t ≠ 0
  rw [he,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,ez,e₁,e₂,e₃,e₄]
  · have hm : ∀ x y w z' l : MvPolynomial A ℚ,
        MvPolynomial.C z₁ * x * (C z₂ * y * (C z₃ * w * (C z₄ * z' * (C z * l)))) =
        MvPolynomial.C (z₁*z₂*z₃*z₄*z) * (x*y*w*z'*l) := by
      intros
      simp only [map_mul]
      ac_rfl
    rw [hm,coeff_C_mul]
    exact mul_ne_zero (by simp [h₁,h₂,h₃,h₄,hz]) hn
  all_goals simp [sub,no,ab,ac.ne,ad.ne,bc.ne,bd.ne,cd,cd.symm,bc.ne.symm,bd.ne.symm]



private lemma diamond (M : LoadedMinFailure D) {x y a b : M.Vert}
    (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (ha : M.IsDoubleVert a) (hb : M.IsDoubleVert b)
    (hxy : x ≠ y) (hn : ¬ M.Y.Adj x y)
    (hxa : M.Y.Adj x a) (hxb : M.Y.Adj x b) (hya : M.Y.Adj y a) (hyb : M.Y.Adj y b)
    (hab : M.Y.Adj a b) :
    PaysDemands M.Y {x,y,a,b} (fun v => M.demand v - if v = a then 1 else 0) := by
  classical
  let U : Finset M.Vert := {x,y,a,b}
  let X : ↥U := ⟨x,by simp [U]⟩
  let Y : ↥U := ⟨y,by simp [U]⟩
  let A : ↥U := ⟨a,by simp [U]⟩
  let B : ↥U := ⟨b,by simp [U]⟩
  have hall (v : ↥U) : v = X ∨ v = Y ∨ v = B ∨ v = A := by
    have h := v.property
    simp only [U,mem_insert,mem_singleton] at h
    simp only [Subtype.ext_iff,X,Y,B,A]
    tauto
  refine ⟨by simp,fun ω => ?_⟩
  obtain ⟨t,ht,h1,h2⟩ := squarePay (M.Y.induce (U : Set M.Vert)) X Y B A
    (fun e => hxy (congrArg Subtype.val e)) (fun e => hab.ne' (congrArg Subtype.val e))
    hxb hxa hyb hya hn hall ω
  refine ⟨t,ht,?_⟩
  intro v
  have hv := h1 v
  have hh := h2 hab.symm
  change M.demand v.val - (if v.val = a then 1 else 0) ≤ ↑(t v)
  rcases hall v with e|e|e|e <;> rw [e] at hv ⊢
  · change M.demand x - _ ≤ _
    rw [show M.demand x = 1 from hx]; split <;> omega
  · change M.demand y - _ ≤ _
    rw [show M.demand y = 1 from hy]; split <;> omega
  · change M.demand b - _ ≤ _
    rw [show M.demand b = 2 from hb]; split <;> omega
  · change M.demand a - (if a = a then 1 else 0) ≤ _
    rw [show M.demand a = 2 from ha,ite_eq_left rfl]
    omega

private lemma diamond_bound (M : LoadedMinFailure D) {x y a b : M.Vert}
    (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (ha : M.IsDoubleVert a) (hb : M.IsDoubleVert b)
    (hxy : x ≠ y) (hn : ¬ M.Y.Adj x y)
    (hxa : M.Y.Adj x a) (hxb : M.Y.Adj x b) (hya : M.Y.Adj y a) (hyb : M.Y.Adj y b)
    (hab : M.Y.Adj a b) (ha0 : M.load a = 0)
    (hz : ∀ w, w ≠ x → w ≠ y → w ≠ b → M.Y.Adj a w → M.load w = 0) : False := by
  classical
  let U : Finset M.Vert := {x,y,a,b}
  let T := M.Y.neighborFinset a \ U
  have hc : M.Y.IsClique (T : Set M.Vert) := by
    intro r hr s hs e
    obtain ⟨hr,hr'⟩ := mem_sdiff.mp hr
    obtain ⟨hs,hs'⟩ := mem_sdiff.mp hs
    rw [mem_neighborFinset] at hr hs
    have hru := hr'
    simp only [U,mem_insert,mem_singleton,not_or] at hru
    exact short_pair M U (by simp [U,hxy,hxa.ne,hxb.ne,hya.ne,hyb.ne,hab.ne])
      (by simp [U]) hr' hs' e hr hs (by rw [hz r hru.1 hru.2.1 hru.2.2.2 hr]; omega)
      (diamond M hx hy ha hb hxy hn hxa hxb hya hyb hab)
  have hu : (M.Y.neighborFinset a).card = 12 := by
    change (deg M.Y a : ℤ) + M.load a - 10 = 2 at ha
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree] at ha
    omega
  have hle : M.Y.neighborFinset a ⊆ T ∪ {x,y,b} := by
    intro v hv
    by_cases he : v ∈ ({x,y,b} : Finset M.Vert)
    · exact mem_union_right _ he
    have hne := ((mem_neighborFinset _ _ _).mp hv).ne'
    exact mem_union_left _ (mem_sdiff.mpr ⟨hv,by simp [U,hne]; simpa using he⟩)
  have hh := (card_le_card hle).trans (card_union_le _ _)
  have := clique_bound M T hc
  rw [hu,show ({x,y,b} : Finset M.Vert).card = 3 by simp [hxy,hxb.ne,hyb.ne]] at hh
  omega


end Short


-- In a lower-neighbor deletion, a second unit meeting a surviving
-- double edge completes a residual triangle. Its zero-charge neighborhood
-- would give an exterior clique of order at least nine in the original graph.
private lemma lower_private {x r a b : M.Vert} (hx : M.IsIsolatedUnit x)
    (hxr : M.Y.Adj x r) (hl : M.load r < M.load x) (hsize : 11 ≤ M.verts.card)
    (ha : M.IsDoubleVert a) (hb : M.IsDoubleVert b) (hxa : M.Y.Adj x a)
    (hxb : M.Y.Adj x b) (har : a ≠ r) (hbr : b ≠ r) (hab : M.Y.Adj a b) :
    M.IsPrivateTo a x := by
  classical
  intro y hy
  refine ⟨fun h => ?_,by rintro rfl; exact hxa.symm⟩
  by_contra hne
  have hyr : y ≠ r := fun e => hx.2 _ (e ▸ hy) hxr
  obtain ⟨R,hc,hH,hv,hq,hd⟩ := Deletion.single M hx.1 hxr hl
  let A : R.FVert := ⟨a,(hv a).mpr ⟨hxa.ne',har⟩⟩
  let B : R.FVert := ⟨b,(hv b).mpr ⟨hxb.ne',hbr⟩⟩
  let Y : R.FVert := ⟨y,(hv y).mpr ⟨hne,hyr⟩⟩
  have ca : R.IsCUnit A := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [A,show M.demand a = 2 from ha,hxa.symm]
  have cb : R.IsCUnit B := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [B,show M.demand b = 2 from hb,hxb.symm]
  have cy : R.IsCUnit Y := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [Y,show M.demand y = 1 from hy,mt Adj.symm (hx.2 y hy)]
  have hby : B ≠ Y := fun e => nonunit hb ((show b = y from congrArg Subtype.val e).symm ▸ hy)
  have hAB : R.F.Adj A B := hab
  have hAY : R.F.Adj A Y := h
  have hBY := (excess_twelve_unit_cliques_and_double_indep M R hH).1 B A Y cb ca cy hby
    hAB.symm hAY
  let K : Finset R.FVert := {A,B,Y}
  have hK : K.card = 3 := by simp [K,hAB.ne,hAY.ne,hby]
  have hu (w) (hw : w ∈ K) : R.IsCUnit w := by
    simp only [K,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  have hcl : R.F.IsClique (K : Set R.FVert) := by
    intro w hw u hu hne
    simp only [K,mem_coe,mem_insert,mem_singleton] at hw hu
    rcases hw with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl <;>
      first | contradiction | assumption | exact Adj.symm (by assumption)
  obtain ⟨hzero,hext⟩ := ((excess_thirteen_no_unit_k8_and_edge_charge M R (by omega)
    (by omega)).2 hH).2.2 K hK hu hcl
  have ha0 := hzero A (by simp [K])
  rw [hq] at ha0
  have he : M.load a = 0 ∧ ¬ M.Y.Adj a r := by simpa [A] using ha0
  apply Short.diamond_bound M hx.1 hy ha hb (Ne.symm hne) (hx.2 y hy) hxa hxb h.symm
    (show M.Y.Adj b y from hBY).symm hab he.1
  intro w hwx hwy hwb haw
  let W : R.FVert := ⟨w,(hv w).mpr ⟨hwx,fun e => he.2 (e ▸ haw)⟩⟩
  have hw : W ∉ K := by
    simp only [K,mem_insert,mem_singleton,not_or]
    exact ⟨fun e => haw.ne' (congrArg Subtype.val e),fun e => hwb (congrArg Subtype.val e),
      fun e => hwy (congrArg Subtype.val e)⟩
  have hh := ((hext W hw).2 ⟨A,by simp [K],haw.symm⟩).1
  rw [hq] at hh
  exact Nat.eq_zero_of_add_eq_zero_right hh


private def MatchedDoubles (M : LoadedMinFailure D) (x : M.Vert) : Prop :=
  ∀ a b c, M.Y.Adj x a → M.Y.Adj x b → M.Y.Adj x c →
    M.IsDoubleVert a → M.IsDoubleVert b → M.IsDoubleVert c →
    M.Y.Adj a b → M.Y.Adj a c → b = c

private noncomputable def lowerSet (M : LoadedMinFailure D) (x : M.Vert) :=
  univ.filter fun v => M.Y.Adj x v ∧ M.load v < M.load x

private lemma away_from {x : M.Vert} (hl : 4 ≤ (lowerSet M x).card)
    (a b c : M.Vert) : ∃ r, r ∉ ({a,b,c} : Finset M.Vert) ∧ M.Y.Adj x r ∧ M.load r < M.load x := by
  classical
  have h := card_insert_le a ({b,c} : Finset M.Vert)
  have h' := card_insert_le b ({c} : Finset M.Vert)
  rw [card_singleton] at h'
  have hn : ¬ lowerSet M x ⊆ {a,b,c} := fun hh => by have := card_le_card hh; omega
  obtain ⟨r,h₁,h₂⟩ := not_subset.mp hn
  exact ⟨r,h₂,(mem_filter.mp h₁).2⟩

private lemma matched_of_lower {x : M.Vert} (hx : M.IsUnitVert x)
    (hsize : 11 ≤ M.verts.card) (hl : 4 ≤ (lowerSet M x).card)
    (hn : ¬ TriangleData M x) : MatchedDoubles M x := by
  classical
  intro a b c xa xb xc da db dc ab ac
  by_contra ne
  obtain ⟨r,hr,xr,hlt⟩ := away_from hl a b c
  have he := hr
  simp only [mem_insert,mem_singleton,not_or] at he
  obtain ⟨R,_,hH,hv,_,hd⟩ := Deletion.single M hx xr hlt
  let A : R.FVert := ⟨a,(hv _).mpr ⟨xa.ne',Ne.symm he.1⟩⟩
  let B : R.FVert := ⟨b,(hv _).mpr ⟨xb.ne',Ne.symm he.2.1⟩⟩
  let C : R.FVert := ⟨c,(hv _).mpr ⟨xc.ne',Ne.symm he.2.2⟩⟩
  have cu (v : R.FVert) (d : M.IsDoubleVert v.val) (h : M.Y.Adj x v.val) : R.IsCUnit v := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]
    simp [show M.demand v.val = 2 from d,h.symm]
  have bc : M.Y.Adj b c := (excess_twelve_unit_cliques_and_double_indep M R hH).1 B A C
    (cu B db xb) (cu A da xa) (cu C dc xc) (fun e => ne (congrArg Subtype.val e)) ab.symm ac
  apply hn
  apply lower_triangle hx xr hlt hsize {a,b,c} (by simp [ab.ne,ac.ne,ne]) _ hr
  · intro v h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact ⟨by assumption,by assumption⟩
  · intro u hu v hv hne
    simp only [mem_coe,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | contradiction | assumption | exact Adj.symm (by assumption)

private lemma no_center_bound {x : M.Vert} (hm : MatchedDoubles M x)
    (hw : ∀ v, (C.layerGraph ℓ).Adj x v → M.IsDoubleVert v) :
    deg (C.layerGraph ℓ) x ≤ 2 * C.fLayer ℓ x := by
  classical
  let B := fun b : Bool => (C.dartsAt ℓ x).filter fun d =>
    C.original ℓ d ∧ ¬ C.IsWhollyOriginalDart ℓ (if b then C.nextSpoke ℓ d else d)
  have hs : (C.dartsAt ℓ x).filter (C.original ℓ) ⊆ B false ∪ B true := by
    intro d hd
    obtain ⟨ha,ho⟩ := mem_filter.mp hd
    by_cases h₁ : C.IsWhollyOriginalDart ℓ d
    · by_cases h₂ : C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d)
      · have hx := (C.at_iff ℓ _ _).mp ha
        obtain ⟨hab,hb⟩ := C.corner_adj ℓ h₁
        obtain ⟨hac,_⟩ := C.corner_adj ℓ h₂
        rw [prev_next] at hac
        have hc := h₂.1
        rw [next_src,hx] at hc
        rw [hx] at hb
        unfold original at ho
        rw [hx] at ho
        have he := hm _ _ _ (C.layer_le ℓ ho) (C.layer_le ℓ hb) (C.layer_le ℓ hc)
          (hw _ ho) (hw _ hb) (hw _ hc) hab hac.symm
        rw [prev_tgt] at he
        exact (C.opposite_ne ℓ d he).elim
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,ho,h₂⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,ho,h₁⟩)
  have ho : ((C.dartsAt ℓ x).filter (C.original ℓ)).card = deg (C.layerGraph ℓ) x := by
    rw [card_filter]; exact C.orig_count ℓ x
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have he (b) : (B b).card = C.fLayer ℓ x := C.broken_card ℓ x b
  rw [ho,he,he] at hh
  omega

private lemma link_neighbor {x u v : M.Vert} (h : (C.origLink ℓ x).Adj u v) :
    (C.layerGraph ℓ).Adj x v := by
  rw [origLink,fromRel_adj] at h
  rcases h.2 with ⟨d,rfl,hd,rfl,rfl⟩|⟨d,rfl,hd,rfl,rfl⟩
  · exact (C.corner_adj ℓ hd).2
  · exact hd.1

private lemma link_small {x w : M.Vert} (h : deg (C.layerGraph ℓ) x ≤ 2)
    (hw : (C.layerGraph ℓ).Adj x w) : deg (C.origLink ℓ x) w ≤ 1 := by
  classical
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at h ⊢
  have ht : (C.origLink ℓ x).neighborFinset w ⊆ ((C.layerGraph ℓ).neighborFinset x).erase w :=
    fun v hv => by
      rw [mem_neighborFinset] at hv
      exact mem_erase.mpr ⟨hv.ne',by rw [mem_neighborFinset]; exact C.link_neighbor ℓ hv⟩
  have hh := card_le_card ht
  rw [card_erase_of_mem (by rw [mem_neighborFinset]; exact hw)] at hh
  omega



private lemma layer_center {x : M.Vert} (he : C.Eligible x)
    (hx : M.IsIsolatedUnit x) (hm : MatchedDoubles M x)
    (hsize : 11 ≤ M.verts.card) (hl : 4 ≤ (lowerSet M x).card) :
    ∃ z, (C.layerGraph ℓ).Adj x z ∧ M.IsCenterVert z := by
  classical
  by_contra! hn
  obtain ⟨hu,he,hj,hf,_⟩ := he
  have hw (v) (hv : (C.layerGraph ℓ).Adj x v) : M.IsDoubleVert v := by
    have hp := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).1
    have hy : ¬ M.IsUnitVert v := fun h => hx.2 _ h (C.layer_le ℓ hv)
    have hz := hn v hv
    unfold LoadedMinFailure.IsCenterVert at hz
    unfold LoadedMinFailure.IsUnitVert at hy
    unfold LoadedMinFailure.IsDoubleVert
    omega
  have hb := C.no_center_bound ℓ hm hw
  have hp : 0 < deg (C.layerGraph ℓ) x := by
    by_contra! hh
    apply he
    apply mem_filter.mpr
    exact ⟨hu,by rcases (show ℓ = 0 ∨ ℓ = 1 by omega) with rfl|rfl <;> omega⟩
  have hft : C.fLayer ℓ x ≤ C.f x := by
    unfold f
    rcases (show ℓ = 0 ∨ ℓ = 1 by omega) with rfl|rfl <;> omega
  unfold deficit at hf
  have h1 : C.fLayer ℓ x = 1 := by omega
  apply hj
  refine mem_filter.mpr ⟨hu,he,hx,by omega,ℓ,?_⟩
  by_cases h2 : deg (C.layerGraph ℓ) x = 1
  · obtain ⟨v,hv⟩ : ∃ v, (C.layerGraph ℓ).Adj x v := by
      rw [deg,Nat.card_eq_fintype_card,Fintype.card_pos_iff] at hp
      exact ⟨hp.some.val,hp.some.property⟩
    have hh := C.link_small ℓ (by omega) hv
    exact ⟨v,v,h1,hw _ hv,hw _ hv,hv,hv,hh,hh,fun _ => rfl,by omega,.inl rfl⟩
  · have hpos : 0 < C.whollyOriginalFacesAt ℓ x := by unfold fLayer at h1; omega
    rw [whollyOriginalFacesAt,Nat.card_eq_fintype_card,Fintype.card_pos_iff] at hpos
    obtain ⟨⟨d,hd,hg⟩⟩ := hpos
    obtain ⟨hab,hb'⟩ := C.corner_adj ℓ hg
    have ha := hg.1
    rw [hd] at ha hb'
    obtain ⟨r,hr,hxr,hlr⟩ := away_from hl d.snd (C.prevSpoke ℓ d).snd x
    simp only [mem_insert,mem_singleton,not_or] at hr
    have hpr := lower_private hx hxr hlr hsize (hw _ ha) (hw _ hb')
      (C.layer_le ℓ ha) (C.layer_le ℓ hb') (Ne.symm hr.1) (Ne.symm hr.2.1) hab
    exact ⟨_,_,h1,hw _ ha,hw _ hb',ha,hb',C.link_small ℓ (by omega) ha,
      C.link_small ℓ (by omega) hb',fun e => (h2 e).elim,fun _ => hab.ne,
      .inr (fun y hy h _ => (hpr y hy).mp h)⟩

private lemma layers_of_lower {x : M.Vert} (he : C.Eligible x)
    (hx : M.IsIsolatedUnit x) (hm : MatchedDoubles M x)
    (hsize : 11 ≤ M.verts.card) (hl : 4 ≤ (lowerSet M x).card) :
    ∃ z, (C.layerGraph ℓ).Adj x z ∧ M.IsCenterVert z ∧
      ∀ v, (C.layerGraph ℓ).Adj x v → v ≠ z → M.IsDoubleVert v := by
  classical
  obtain ⟨z,hz,hc⟩ := C.layer_center ℓ he hx hm hsize hl
  let i : Fin 2 := if ℓ = 0 then 1 else 0
  have hi : i ≠ ℓ := by unfold i; split <;> omega
  obtain ⟨u,hu,ht⟩ := C.layer_center i he hx hm hsize hl
  refine ⟨z,hz,hc,?_⟩
  intro v hv hne
  have hnc : ¬ M.IsCenterVert v := by
    intro hv'
    have hzu : z ≠ u := by rintro rfl; exact hi (C.same_layer hu hz)
    have hvu : v ≠ u := by rintro rfl; exact hi (C.same_layer hu hv)
    have hs : ({v,z,u} : Finset M.Vert) ⊆ M.centers.filter (M.Y.Adj x) := by
      intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv'⟩,C.layer_le ℓ hv⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,C.layer_le ℓ hz⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,C.layer_le i hu⟩
    have hh := (card_le_card hs).trans he.2.2.2.2
    simp [hne,hzu,hvu] at hh
  have hp := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).1
  have hy : ¬ M.IsUnitVert v := fun h => hx.2 _ h (C.layer_le ℓ hv)
  unfold LoadedMinFailure.IsCenterVert at hnc
  unfold LoadedMinFailure.IsUnitVert at hy
  unfold LoadedMinFailure.IsDoubleVert
  omega

private lemma all_lower {x : M.Vert} (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hp : 0 < M.load x) (hz : ∀ w, M.Y.Adj x w → M.load w = 0)
    (hn : ¬ TriangleData M x) : C.ShortRuns x := by
  classical
  have hl : 4 ≤ (lowerSet M x).card := by
    have hs : M.Y.neighborFinset x ⊆ lowerSet M x := by
      intro w h
      rw [mem_neighborFinset] at h
      exact mem_filter.mpr ⟨mem_univ _,h,by rw [hz w h]; exact hp⟩
    have := UnitRoot.unit_deg M hx.1
    have := UnitRoot.five M x
    have := card_le_card hs
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (lowerSet M x).card by omega)
  have hsize : 11 ≤ M.verts.card := by
    have hw' := hz w (mem_filter.mp hw).2.1
    have hd := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 w).1
    unfold LoadedMinFailure.demand at hd
    have hh : deg M.Y w < M.verts.card := by
      rw [← UnitRoot.size_eq,deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
      exact M.Y.degree_lt_card_verts w
    omega
  have hm := matched_of_lower hx.1 hsize hl hn
  exact ⟨⟨fun i => C.layers_of_lower i he hx hm hsize hl,hm⟩,hx,hz⟩

namespace Separation
open UnitRoot Finset
variable {A B : Type*} [Fintype A] [Fintype B]

private noncomputable def orient (G : SimpleGraph A) : EdgeOrientation G := by
  have h : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y), he⟩, rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩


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

open Polynomial in
private lemma omit_pair {R : Type*} [CommRing R] (x y : R) (P : R[X]) (n : ℕ)
    (hx : x ^ n = 0) (hy : y ^ n = 0) (hd : Polynomial.C (x - y) ∣ P)
    (h : X ^ (n+1) ∣ (X - Polynomial.C y) * ((X - Polynomial.C x) * P)) : P.coeff 0 = 0 := by
  rw [recur₂ x y P n h,hx,zero_mul,zero_add]
  have hd' : Polynomial.C (x-y) ∣ (X - Polynomial.C x) * P := dvd_mul_of_dvd_right hd _
  obtain ⟨Q,hQ⟩ := hd'
  rw [hQ,coeff_C_mul,← mul_assoc,kernel,geom_sum₂_mul,hx,hy,sub_self,zero_mul]

open Polynomial in
private lemma omit_clique {R : Type*} [CommRing R] (J : SimpleGraph B)
    (ω : EdgeOrientation J) (z : B → R) (K : Finset B) (n : ℕ) (P : R[X])
    (hK : K.card ≤ 2) (hc : J.IsClique (K : Set B))
    (hz : ∀ i ∈ K, z i ^ n = 0)
    (h : X ^ (n+1) ∣ (∏ i ∈ K, (X - Polynomial.C (z i))) * (P * Polynomial.C (gval ω z))) :
    (P * Polynomial.C (gval ω z)).coeff 0 = 0 := by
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
  change X ^ (a u + 1) ∣ (∏ i ∈ N, (X - Polynomial.C (z i))) * Polynomial.C (gval ω z) at hv
  let P := ∏ i ∈ N \ K, (X - Polynomial.C (z i))
  rw [← prod_sdiff sub,mul_assoc] at hv
  have hh := omit_clique (G.induce W) ω z K (a u) P hK hc (by
    intro i hi
    have hz : z i ^ (a i.val + 1) = 0 := by
      unfold z
      rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i,rfl⟩
    exact pow_eq_zero_of_le (hk i hi).2 hz) (dvd_trans hv (dvd_of_eq (mul_left_comm _ _ _)))
  have hn := residue_nonzero (G.induce W) (fun i => a i.val) b (N \ K)
    (by intro i; simpa [N] using hb i) (survive_of_not_fail h) ω
  rw [coeff_mul_C,← constantCoeff_apply] at hh
  simp only [P,_root_.map_prod,_root_.map_sub,show constantCoeff (X : (MvPolynomial W ℚ ⧸ I)[X]) = 0 by simp [constantCoeff_apply],
    show ∀ i : W, constantCoeff (Polynomial.C (z i)) = z i by simp [constantCoeff_apply],zero_sub] at hh
  apply hn
  exact prod_sign_zero (N \ K) z _ hh


private lemma budget (M : LoadedMinFailure D) {x r : M.Vert} (hx : M.IsUnitVert x)
    (hr : M.Y.Adj x r) (q : M.Vert → ℕ) (hq : ∀ i, q i ≤ M.load i + degIn M.Y {r} i)
    (hne : 0 < M.load r ∨ ∃ w, w ≠ x ∧ w ≠ r ∧ q w < M.load w + degIn M.Y {r} w)
    (Z : Finset M.Vert) (hxz : x ∉ Z) (hrz : r ∉ Z) :
    inducedEdges M.Y Z + ∑ i ∈ Z, q i ≤ 6 * Z.card + excessCapK Z.card := by
  classical
  have hd : Disjoint Z {r} := by simp [hrz]
  let U := univ \ (Z ∪ {r})
  have hm : x ∈ U := by simp [U,hxz,hr.ne]
  have hle := sum_le_sum (s := Z) (fun i _ => hq i)
  by_cases h : 2 ≤ U.card
  · exact (Nat.add_le_add_left hle _).trans
      (charged_budget M U {r} Z h (by simp) (.inr (.inl (by simp))) hd sdiff_disjoint)
  have he : univ \ (Z ∪ {r}) = {x} := eq_singleton_iff_unique_mem.mpr
    ⟨hm,fun _ hv => card_le_one.mp (show U.card ≤ 1 by omega) _ hv _ hm⟩
  have hsize := congrArg Finset.card he
  rw [card_sdiff_of_subset (subset_univ _),card_univ,size_eq,card_union_of_disjoint hd,
    card_singleton,card_singleton] at hsize
  have hpot : M.potential {x} = 5 := by
    have h := handshake_in M.Y {x}
    simp only [sum_singleton,degIn_sum] at h
    simp at h
    simp [LoadedMinFailure.potential,show M.demand x = 1 from hx,h]
  have ht := complement_eq M (Z ∪ {r})
  rw [he,hpot,edge_add M.Y Z _ hd,sum_union hd,card_union_of_disjoint hd,
    sum_singleton,card_singleton,← Nat.cast_sum] at ht
  have := order_lower M
  have := upper M
  have hh : (∑ i ∈ Z, q i) < (∑ i ∈ Z, (M.load i + degIn M.Y {r} i)) + M.load r := by
    rcases hne with hp|⟨w,hwx,hwr,hw⟩
    · omega
    have hwz : w ∈ Z := by
      by_contra hn
      have hh : w ∈ univ \ (Z ∪ {r}) := by simp [hn,hwr]
      rw [he] at hh
      exact hwx (mem_singleton.mp hh)
    exact lt_of_lt_of_le (sum_lt_sum (fun i _ => hq i) ⟨w,hwz,hw⟩) (Nat.le_add_right _ _)
  rw [sum_add_distrib] at hh
  unfold excessCapK
  omega

private lemma zero (M : LoadedMinFailure D) {x r : M.Vert} (hx : M.IsUnitVert x)
    (hr : M.Y.Adj x r) (hl : M.load r < M.load x) : M.load r = 0 := by
  classical
  by_contra! hh
  let S := ((univ : Finset M.Vert).erase x).erase r
  let q := fun i => M.load i + degIn M.Y {r} i
  have hv (v : ↥S) : v.val ≠ r ∧ v.val ≠ x := by simpa [S] using v.property
  have hsize : Fintype.card ↥S < M.verts.card := by
    rw [Fintype.card_coe,← size_eq]
    exact card_lt_univ_of_notMem (x := r) (by simp [S])
  have hsurv := (restriction M (H := M.Y.induce (S : Set M.Vert)) (Function.Embedding.subtype _)
    (fun _ _ => Iff.rfl) (by change Fintype.card ↥S < _; exact hsize) q (by
      intro v
      change M.load v.val + degIn M.Y {r} v.val + deg (M.Y.induce (S : Set M.Vert)) v ≤ _
      rw [deg_ind,add_assoc,degIn_sum,degIn_sum,← sum_union (show Disjoint {r} S by simp [S])]
      have hm := sum_le_sum_of_subset (f := fun i => if M.Y.Adj v.val i then 1 else 0)
        (subset_univ ({r} ∪ S))
      rw [← degIn_sum M.Y univ,deg_univ] at hm
      exact le_trans (Nat.add_le_add_left hm _) (M.load_le_deg_loss v.val)) (by
      intro Z hz
      apply budget M hx hr q (fun _ => le_rfl) (.inl (by omega))
      · intro h
        obtain ⟨v,he⟩ := hz x h
        exact (hv v).2 he
      · intro h
        obtain ⟨v,he⟩ := hz r h
        exact (hv v).1 he)).2
  have hd : degIn M.Y univ x + M.load x = 11 := by
    rw [deg_univ]
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
    omega
  have hf := Deletion.lower M (Deletion.start M) (fun i => (five M i).trans (by decide))
    (mem_univ _) (mem_univ _) hd hr hl
  have eq : Deletion.boost M M.load r = q := by
    funext i; simp only [q,Deletion.boost,degIn_sum,sum_singleton]
  rw [eq] at hf
  obtain ⟨t,ht,ht'⟩ := hsurv.2 (orient _)
  exact ht' (hf _ _ (fun v => Int.ofNat_le.mp (ht v)))



private lemma apart (M : LoadedMinFailure D) {x r w : M.Vert} (hx : M.IsUnitVert x)
    (hr : M.Y.Adj x r) (hl : M.load r < M.load x)
    (hw : M.Y.Adj x w) (hp : 0 < M.load w) : ¬ M.Y.Adj r w := by
  classical
  intro hrw
  have hr0 := zero M hx hr hl
  let W := {v : M.Vert | v ≠ r}
  let G := M.Y.induce W
  let X : W := ⟨x,hr.ne⟩
  let Y : W := ⟨w,hrw.ne'⟩
  let K : Finset W := {X,Y}
  let q (v : M.Vert) := M.load v + if M.Y.Adj v r ∧ v ≠ x ∧ v ≠ w then 1 else 0
  let b : W → ℕ := fun v => 10 - q v.val
  have hq (v) : q v ≤ M.load v + degIn M.Y {r} v := by
    rw [degIn_sum,sum_singleton]
    unfold q
    split_ifs <;> grind
  have hf : GraphCapFails G b := by
    apply omit_spokes M.Y M.cap r W (fun _ => Iff.rfl) M.fails_loaded_caps K
    · exact le_trans (card_insert_le _ _) (by simp)
    · intro a ha c hc ne
      simp only [K,mem_coe,mem_insert,mem_singleton] at ha hc
      rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
      · contradiction
      · exact hw
      · exact hw.symm
      · contradiction
    · intro i hi
      simp only [K,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ⟨hr.symm,by change M.cap x < _; unfold LoadedMinFailure.cap; omega⟩
      · exact ⟨hrw,by change M.cap w < _; unfold LoadedMinFailure.cap; omega⟩
    · intro i
      have hne : i ∉ K ↔ i.val ≠ x ∧ i.val ≠ w := by
        simp only [K,mem_insert,mem_singleton,not_or]
        exact and_congr (not_congr Subtype.ext_iff) (not_congr Subtype.ext_iff)
      have := five M i.val
      simp only [hne,adj_comm (u := r),b,q,LoadedMinFailure.cap]
      split <;> omega
  let A : Finset W := {X}
  let T := (A : Set W)ᶜ
  let f : T ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  have hx' (v : T) : f v ≠ x := fun e => v.property (mem_singleton.mpr (Subtype.ext e))
  have hr' (v : T) : f v ≠ r := v.val.property
  have hlt : Fintype.card T < M.verts.card := by
    rw [← size_eq]
    apply Fintype.card_lt_of_injective_not_surjective f f.injective
    intro hs
    obtain ⟨v,hv⟩ := hs r
    exact hr' v hv
  have hs := (restriction M (H := G.induce T) f (fun _ _ => Iff.rfl) hlt q (by
    intro v
    have hd : deg (G.induce T) v ≤ deg G v.val :=
      Nat.card_le_card_of_injective (fun z => ⟨z.1.1,z.2⟩) (fun i j e =>
        Subtype.ext (Subtype.ext (congrArg (fun t : G.neighborSet v.val => t.val) e)))
    have he : degIn M.Y {r} (f v) + deg G v.val = deg M.Y (f v) := by
      have h : W = (↑({r} : Finset M.Vert) : Set M.Vert)ᶜ := by ext; simp [W]
      have ht (S : Set M.Vert) [Fintype S] (hh : S = (↑({r} : Finset M.Vert) : Set M.Vert)ᶜ)
          (a : S) : degIn M.Y {r} a.val + deg (M.Y.induce S) a = deg M.Y a.val := by
        subst S
        exact deg_out M.Y {r} a
      exact ht W h v.val
    have hh : M.load (f v) + deg M.Y (f v) ≤ deg D (f v).val := M.load_le_deg_loss _
    have := hq (f v)
    omega) (by
    intro Z hz
    apply budget M hx hr q hq (.inr ⟨w,hw.ne',hrw.ne',?_⟩)
    · intro h
      obtain ⟨v,he⟩ := hz x h
      exact hx' v he
    · intro h
      obtain ⟨v,he⟩ := hz r h
      exact hr' v he
    · rw [degIn_sum,sum_singleton]; simp [q,hrw.symm])).2
  have ht := (reciprocal_reversal_and_cut_gluing G).2.1 (fun v => (b v : ℤ)) A
    (by convert! hs using 1) (Or.inr (by
      refine ⟨singleton_nonempty _,fun ω => ⟨0,?_,?_⟩⟩
      · have h : IsEmpty (G.induce (A : Set W)).edgeSet := by
          constructor
          intro e
          let d := ω.chooseDart e
          exact d.adj.ne (Subtype.ext ((mem_singleton.mp d.fst.property).trans
            (mem_singleton.mp d.snd.property).symm))
        simp [graphPolynomial]
      · intro v
        have he : v.val = X := mem_singleton.mp v.property
        rw [he]
        have hd : 1 + deg G X = deg M.Y x := by
          have hs' : deg G X = degIn M.Y (univ.erase r) x := by
            exact Nat.card_congr ⟨fun w => ⟨w.val.val,mem_erase.mpr ⟨w.val.property,mem_univ _⟩,w.property⟩,
              fun w => ⟨⟨w.val,(mem_erase.mp w.property.1).1⟩,w.property.2⟩,
              fun _ => rfl,fun _ => rfl⟩
          rw [hs',← deg_univ,degIn_sum,degIn_sum,add_comm]
          simpa only [hr,↓reduceIte] using sum_erase_add univ
            (fun v => if M.Y.Adj x v then 1 else 0 : M.Vert → ℕ) (mem_univ r)
        have hqX : b X = 10 - M.load x := by simp [b,q,X]
        dsimp only
        rw [hqX]
        change (deg G X : ℤ) - ↑(10 - M.load x : ℕ) ≤ 0
        unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
        omega))
  obtain ⟨t,ht,hn⟩ := ht.2 (orient _)
  exact hn (hf _ _ (fun v => Int.ofNat_le.mp (ht v)))


end Separation


private lemma one_break {x : M.Vert} (he : C.Eligible x) : C.fLayer ℓ x ≤ 1 := by
  have hf := he.2.2.2.1
  unfold deficit f at hf
  rcases (show ℓ = 0 ∨ ℓ = 1 by omega) with rfl|rfl <;> omega

private lemma transition {x : M.Vert} (P : (C.tri ℓ).graph.Dart → Prop)
    {a b : (C.tri ℓ).graph.Dart} (ha : a.fst = x) (hb : b.fst = x) (h : P a) (k : ¬ P b) :
    ∃ d ∈ C.dartsAt ℓ x, P d ∧ ¬ P (C.nextSpoke ℓ d) := by
  by_contra! hn
  obtain ⟨n,he⟩ := ((C.tri ℓ).map.rot_single_cycle a b (ha.trans hb.symm)).exists_nat_pow_eq
  have hh (m : ℕ) : (((C.tri ℓ).map.rot ^ m) a).fst = x ∧ P (((C.tri ℓ).map.rot ^ m) a) := by
    induction m with
    | zero => exact ⟨ha,h⟩
    | succ m ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact ⟨((C.tri ℓ).map.rot_fst _).trans ih.1,hn _ ((C.at_iff ℓ _ _).mpr ih.1) ih.2⟩
  exact k (he ▸ (hh n).2)

private lemma uniform_layer {x : M.Vert} (he : C.Eligible x) (hx : M.IsUnitVert x)
    (hl : 0 < M.load x) {a b : M.Vert}
    (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (h : M.load a = 0) : M.load b = 0 := by
  by_contra hn
  let A : (C.tri ℓ).graph.Dart := ⟨(x,a),C.layer_le_tri ℓ ha⟩
  let B : (C.tri ℓ).graph.Dart := ⟨(x,b),C.layer_le_tri ℓ hb⟩
  obtain ⟨d,hd,⟨od,zd⟩,hnd⟩ := C.transition ℓ (x := x) (a := A) (b := B)
    (fun d => C.original ℓ d ∧ M.load d.snd = 0) rfl rfl ⟨ha,h⟩ (fun h => hn h.2)
  obtain ⟨e,hg,⟨oe,ze⟩,hne⟩ := C.transition ℓ (x := x) (a := B) (b := A)
    (fun d => C.original ℓ d ∧ M.load d.snd ≠ 0) rfl rfl ⟨hb,hn⟩ (fun g => g.2 h)
  have eq (v : (C.tri ℓ).graph.Dart) (hv : v ∈ C.dartsAt ℓ x)
      (ho : C.original ℓ v) (hk : C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ v)) :
      M.load v.snd = 0 ↔ M.load (C.nextSpoke ℓ v).snd = 0 := by
    have h₁ := hk.1
    have h₂ := (C.corner_adj ℓ hk).1
    rw [prev_next] at h₂
    unfold original at ho
    rw [(C.at_iff ℓ _ _).mp hv] at ho
    rw [next_src,(C.at_iff ℓ _ _).mp hv] at h₁
    constructor
    · intro hh
      by_contra! h'
      exact Separation.apart M hx (C.layer_le ℓ ho) (by omega)
        (C.layer_le ℓ h₁) (by omega) h₂.symm
    · intro hh
      by_contra! h'
      exact Separation.apart M hx (C.layer_le ℓ h₁) (by omega)
        (C.layer_le ℓ ho) (by omega) h₂
  have hcard := (C.broken_card ℓ x true).le.trans (C.one_break ℓ he)
  have hh := card_le_one.mp hcard d (mem_filter.mpr ⟨hd,od,fun g =>
    hnd ⟨g.1,(eq d hd od g).mp zd⟩⟩) e (mem_filter.mpr ⟨hg,oe,fun g =>
    hne ⟨g.1,mt (eq e hg oe g).mpr ze⟩⟩)
  exact ze (hh ▸ zd)

private lemma break_degree {d : (C.tri ℓ).graph.Dart}
    (h : ¬ C.IsWhollyOriginalDart ℓ d ∨ ¬ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d)) :
    deg (C.origLink ℓ d.fst) d.snd ≤ 1 := by
  classical
  have sub (v) (hv : (C.origLink ℓ d.fst).Adj d.snd v) :
      (C.IsWhollyOriginalDart ℓ d ∧ v = (C.prevSpoke ℓ d).snd) ∨
      (C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d) ∧ v = (C.nextSpoke ℓ d).snd) := by
    rw [origLink,fromRel_adj] at hv
    rcases hv.2 with ⟨e,he,hg,hs,rfl⟩|⟨e,he,hg,rfl,hs⟩
    · have : e = d := Dart.ext _ _ (Prod.ext he hs)
      subst e
      exact .inl ⟨hg,rfl⟩
    · have eq : C.prevSpoke ℓ e = d := Dart.ext _ _ (Prod.ext ((C.prev_src ℓ e).trans he) hs)
      rw [← eq,next_prev]
      exact .inr ⟨hg,rfl⟩
  rw [deg,Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton]
  constructor
  intro a b
  apply Subtype.ext
  rcases sub a.val a.property with ha|ha <;> rcases sub b.val b.property with hb|hb <;>
    first | exact ha.2.trans hb.2.symm | exact (h.elim (· ha.1) (· hb.1)).elim | exact (h.elim (· hb.1) (· ha.1)).elim


private lemma ends_mem_J {x : M.Vert} (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hf : C.fLayer ℓ x = 1)
    (a b : (C.tri ℓ).graph.Dart) (ha : a ∈ C.dartsAt ℓ x) (hb : b ∈ C.dartsAt ℓ x)
    (ha₀ : C.original ℓ a) (hb₀ : C.original ℓ b)
    (ha₁ : ¬ C.IsWhollyOriginalDart ℓ a)
    (hb₁ : ¬ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ b))
    (da : M.IsDoubleVert a.snd) (db : M.IsDoubleVert b.snd)
    (hp : a.snd ≠ b.snd → ∀ y, M.IsUnitVert y → M.Y.Adj a.snd y → M.Y.Adj b.snd y → y = x) :
    False := by
  classical
  have ha' := (C.at_iff ℓ _ _).mp ha
  have hb' := (C.at_iff ℓ _ _).mp hb
  have h1 := C.break_degree ℓ (d := a) (.inl ha₁)
  have h2 := C.break_degree ℓ (d := b) (.inr hb₁)
  unfold original at ha₀ hb₀
  rw [ha'] at h1 ha₀
  rw [hb'] at h2 hb₀
  have hft : C.f x = 1 := by
    have ht := he.2.2.2.1
    unfold deficit f at ht
    unfold f
    rcases (show ℓ = 0 ∨ ℓ = 1 by omega) with rfl|rfl <;> omega
  apply he.2.2.1
  refine mem_filter.mpr ⟨he.1,he.2.1,hx,hft,ℓ,a.snd,b.snd,hf,da,db,ha₀,hb₀,h1,h2,?_,?_,em _ |>.imp_right hp⟩
  · intro hd
    rw [deg,Nat.card_eq_fintype_card] at hd
    exact congrArg Subtype.val ((Fintype.card_le_one_iff_subsingleton.mp hd.le).elim ⟨_,ha₀⟩ ⟨_,hb₀⟩)
  · intro hd eq
    have hab : b = a := Dart.ext _ _ (Prod.ext (hb'.trans ha'.symm) eq.symm)
    subst b
    have ho : ((C.dartsAt ℓ x).filter (C.original ℓ)).card = deg (C.layerGraph ℓ) x := by
      rw [card_filter]; exact C.orig_count ℓ x
    obtain ⟨v,hv,hne⟩ := exists_mem_ne (by omega : 1 < ((C.dartsAt ℓ x).filter (C.original ℓ)).card) a
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨d,hd,⟨ho',hn⟩,ht⟩ := C.transition ℓ (fun d => C.original ℓ d ∧ d ≠ a)
      ((C.at_iff ℓ _ _).mp hv) ha' ⟨hv',hne⟩ (fun h => h.2 rfl)
    have hg : ¬ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d) :=
      fun h => ht ⟨h.1,fun e => ha₁ (e ▸ h)⟩
    exact hn (card_le_one.mp ((C.broken_card ℓ x true).trans hf).le d
      (mem_filter.mpr ⟨hd,ho',hg⟩) a (mem_filter.mpr ⟨ha,by unfold original; rwa [ha'],hb₁⟩))

private lemma heavy_neighborhood {x r : M.Vert} (hx : M.IsIsolatedUnit x) (hr : M.Y.Adj x r)
    (hl : M.load r < M.load x) (hc : 11 ≤ M.verts.card)
    {a b : M.Vert} (ha : M.Y.Adj x a) (hb : M.Y.Adj x b)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (hab : a ≠ b)
    (pa : 0 < M.load a) (pb : 0 < M.load b) :
    (M.Y.Adj a b → M.load a ≤ 1) ∧
    (∀ w, w ≠ x → w ≠ r → w ≠ a → w ≠ b → M.demand w - (if M.Y.Adj w x then 1 else 0) = 1 →
      ¬(M.Y.Adj w a ∧ M.Y.Adj w b)) := by
  have h0 := Separation.zero M hx.1 hr hl
  obtain ⟨R,hs,hH,hv,hq,hd⟩ := Deletion.single M hx.1 hr hl
  let A : R.FVert := ⟨a,(hv a).mpr ⟨ha.ne',by rintro rfl; omega⟩⟩
  let B : R.FVert := ⟨b,(hv b).mpr ⟨hb.ne',by rintro rfl; omega⟩⟩
  have ca : R.IsCUnit A := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [A,show M.demand a = 2 from da,ha.symm]
  have cb : R.IsCUnit B := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [B,show M.demand b = 2 from db,hb.symm]
  have hsize : 9 ≤ R.fVerts.card := by omega
  have haa : M.load a ≤ R.charge A := by rw [hq]; exact Nat.le_add_right _ _
  constructor
  · intro h
    exact haa.trans ((((excess_thirteen_no_unit_k8_and_edge_charge M R hsize
      (by omega)).2 hH).1 A B ca cb h).1)
  · rintro w hwx hwr hwa hwb hw ⟨h₁,h₂⟩
    let W : R.FVert := ⟨w,(hv w).mpr ⟨hwx,hwr⟩⟩
    have cw : R.IsCUnit W := (hd W).trans hw
    have ne : A ≠ B := fun e => hab (congrArg Subtype.val e)
    have hAB := (excess_twelve_unit_cliques_and_double_indep M R hH).1 A W B ca cw cb ne h₁.symm h₂
    have hh := triple_zero R hsize hH A B W ca cb cw hAB h₁.symm
      (fun e => hwb (congrArg Subtype.val e.symm))
    omega



private lemma heavy_order {x r : M.Vert} (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hr : M.Y.Adj x r) (hl : M.load r < M.load x) (hc : 11 ≤ M.verts.card)
    (hh : ∀ w, (C.layerGraph ℓ).Adj x w → 0 < M.load w) :
    let t := (M.centers.filter ((C.layerGraph ℓ).Adj x)).card
    deg (C.layerGraph ℓ) x ≤ 3 * t ∧ (2 ≤ M.load x → deg (C.layerGraph ℓ) x ≤ 2 * t) := by
  classical
  intro t
  let S := C.dartsAt ℓ x
  let c := fun d : (C.tri ℓ).graph.Dart => C.original ℓ d ∧ M.IsCenterVert d.snd
  let g := fun d => C.IsWhollyOriginalDart ℓ d
  let u := fun d => if c d then 1 else 0
  let v := fun d => if C.original ℓ d then 1 else 0
  let L := fun d => if c d ∧ g d then 1 else 0
  let R := fun d => if c d ∧ g (C.nextSpoke ℓ d) then 1 else 0
  let B := fun (k : Bool) => S.filter fun d =>
    C.original ℓ d ∧ ¬ g (if k then C.nextSpoke ℓ d else d)
  let D := fun (k : Bool) => (B k).filter fun d => ¬ c d
  have ho (d) (hd : d ∈ S) (h : C.original ℓ d) : (C.layerGraph ℓ).Adj x d.snd := by
    rw [← (C.at_iff ℓ _ _).mp hd]; exact h
  have hw (d) (hd : d ∈ S) (h : C.original ℓ d) (hn : ¬ c d) : M.IsDoubleVert d.snd := by
    have ht : ¬ M.IsCenterVert d.snd := fun e => hn ⟨h,e⟩
    have hy : ¬ M.IsUnitVert d.snd := fun e => hx.2 _ e (C.layer_le ℓ (ho d hd h))
    have hp := (((loaded_minimum_properties _ M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 d.snd).1
    unfold LoadedMinFailure.IsCenterVert at ht
    unfold LoadedMinFailure.IsUnitVert at hy
    unfold LoadedMinFailure.IsDoubleVert
    omega
  have hcard (k) : (B k).card = C.fLayer ℓ x := C.broken_card ℓ x k
  have hD : (D false).card + (D true).card ≤ C.fLayer ℓ x := by
    have hle (k) : (D k).card ≤ C.fLayer ℓ x :=
      (card_filter_le _ _).trans (hcard k).le
    have := hle true
    have := hle false
    have := C.one_break ℓ he
    by_contra! h
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (D false).card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (D true).card by omega)
    obtain ⟨ha,na⟩ := mem_filter.mp ha
    obtain ⟨hb,nb⟩ := mem_filter.mp hb
    obtain ⟨ha,oa,ba⟩ := mem_filter.mp ha
    obtain ⟨hb,ob,bb⟩ := mem_filter.mp hb
    have da := hw _ ha oa na
    have db := hw _ hb ob nb
    apply C.ends_mem_J ℓ he hx (by omega) a b ha hb oa ob ba bb da db
    intro ne y hy h₁ h₂
    by_contra ny
    have hp := heavy_neighborhood hx hr hl hc (C.layer_le ℓ (ho _ ha oa))
      (C.layer_le ℓ (ho _ hb ob)) da db ne (hh _ (ho _ ha oa)) (hh _ (ho _ hb ob))
    exact hp.2 y ny (fun e => hx.2 _ (e ▸ hy) hr) h₁.ne' h₂.ne'
      (by simp [show M.demand y = 1 from hy,mt Adj.symm (hx.2 y hy)]) ⟨h₁.symm,h₂.symm⟩
  have hu : ∑ d ∈ S, u d = t := by
    unfold u t
    rw [← card_filter]
    apply card_bij (fun d _ => d.snd)
    · intro d hd
      obtain ⟨hd,ho',hz⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,ho _ hd ho'⟩
    · intro d hd e hg eq
      exact Dart.ext _ _ (Prod.ext (((C.at_iff ℓ _ _).mp (mem_filter.mp hd).1).trans
        ((C.at_iff ℓ _ _).mp (mem_filter.mp hg).1).symm) eq)
    · intro z hz
      obtain ⟨hz,ha⟩ := mem_filter.mp hz
      exact ⟨⟨(x,z),C.layer_le_tri ℓ ha⟩,mem_filter.mpr
        ⟨(C.at_iff ℓ _ _).mpr rfl,ha,(mem_filter.mp hz).2⟩,rfl⟩
  have hv : ∑ d ∈ S, v d = deg (C.layerGraph ℓ) x := C.orig_count ℓ x
  have hbal (k : Bool) : (∑ d ∈ S, if k then R d else L d) + (B k).card =
      t + (D k).card := by
    rw [← hu]
    unfold D B
    rw [filter_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    have : c d → C.original ℓ d := And.left
    cases k <;> simp only [R,L,u,Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> grind
  have hL := hbal false
  have hR := hbal true
  simp only [hcard,Bool.false_eq_true,↓reduceIte] at hL hR
  suffices hbound : ∀ k : ℕ, (k = 1 ∨ k = 2 ∧ 2 ≤ M.load x) →
      k * deg (C.layerGraph ℓ) x ≤ k * t + 2 * t by
    have h := hbound 1 (.inl rfl)
    refine ⟨by omega,fun hp => ?_⟩
    have := hbound 2 (.inr ⟨rfl,hp⟩)
    omega
  intro k hk
  have aux (d) (hd : d ∈ S) : k * v d ≤ k * u d + R (C.prevSpoke ℓ d) +
      L (C.nextSpoke ℓ d) + (if d ∈ D false then 1 else 0) + (if d ∈ D true then 1 else 0) := by
    by_cases od : C.original ℓ d
    · by_cases cd : c d
      · simp [v,u,od,cd]; omega
      have da := hw d hd od cd
      have xa := ho _ hd od
      let p := C.prevSpoke ℓ d
      let n := C.nextSpoke ℓ d
      have h₁ : R p + (if d ∈ D false then 1 else 0) = 0 →
          (C.layerGraph ℓ).Adj x p.snd ∧ M.IsDoubleVert p.snd ∧ M.Y.Adj d.snd p.snd := by
        intro e
        have hg : g d := by
          by_contra hn
          have h : d ∈ D false := mem_filter.mpr ⟨mem_filter.mpr ⟨hd,od,hn⟩,cd⟩
          simp [h] at e
        have hp : ¬ c p := by
          intro h
          have : R p = 1 := by simp [R,h,show C.nextSpoke ℓ p = d from C.next_prev ℓ _,hg]
          omega
        have hm : p ∈ S := (C.at_iff ℓ _ _).mpr ((C.prev_src ℓ d).trans ((C.at_iff ℓ _ _).mp hd))
        have op := ((C.good_iff ℓ _).mp hg).2.2
        exact ⟨ho _ hm op,hw _ hm op hp,(C.corner_adj ℓ hg).1⟩
      have h₂ : L n + (if d ∈ D true then 1 else 0) = 0 →
          (C.layerGraph ℓ).Adj x n.snd ∧ M.IsDoubleVert n.snd ∧ M.Y.Adj d.snd n.snd := by
        intro e
        have hg : g n := by
          by_contra hn
          have h : d ∈ D true := mem_filter.mpr ⟨mem_filter.mpr ⟨hd,od,hn⟩,cd⟩
          simp [h] at e
        have hp : ¬ c n := by intro h; simp [L,h,hg] at e
        have hm : n ∈ S := (C.at_iff ℓ _ _).mpr ((C.next_src ℓ d).trans ((C.at_iff ℓ _ _).mp hd))
        have h := (C.corner_adj ℓ hg).1
        rw [show C.prevSpoke ℓ n = d from C.prev_next ℓ _] at h
        exact ⟨ho _ hm hg.1,hw _ hm hg.1 hp,h.symm⟩
      have light (j) (hj : (C.layerGraph ℓ).Adj x j) (dj : M.IsDoubleVert j) (adj : M.Y.Adj d.snd j) :
          M.load x ≤ 1 := by
        have ht := (heavy_neighborhood hx hr hl hc (C.layer_le ℓ xa) (C.layer_le ℓ hj)
          da dj adj.ne (hh _ xa) (hh _ hj)).1 adj
        by_contra! ht'
        have := Separation.zero M hx.1 (C.layer_le ℓ xa) (by omega)
        have := hh _ xa
        omega
      have notBoth : ¬ ((R p + (if d ∈ D false then 1 else 0) = 0) ∧
          (L n + (if d ∈ D true then 1 else 0) = 0)) := by
        rintro ⟨h₁',h₂'⟩
        obtain ⟨xp,dp,ap⟩ := h₁ h₁'
        obtain ⟨xn,dn,an⟩ := h₂ h₂'
        have ne : p.snd ≠ n.snd := by unfold p; rw [prev_tgt]; exact C.opposite_ne ℓ d
        have h := heavy_neighborhood hx hr hl hc (C.layer_le ℓ xp) (C.layer_le ℓ xn)
          dp dn ne (hh _ xp) (hh _ xn)
        have hdr : d.snd ≠ r := by
          have hpos := hh _ xa
          have h0 := Separation.zero M hx.1 hr hl
          intro e; rw [e,h0] at hpos; omega
        exact h.2 d.snd xa.ne' hdr ap.ne an.ne
          (by simp [show M.demand d.snd = 2 from da,(C.layer_le ℓ xa).symm]) ⟨ap,an⟩
      have h₃ := fun e => light _ (h₁ e).1 (h₁ e).2.1 (h₁ e).2.2
      have h₄ := fun e => light _ (h₂ e).1 (h₂ e).2.1 (h₂ e).2.2
      change k * v d ≤ k * u d + R p + L n + _ + _
      simp only [v,u,od,cd,↓reduceIte,mul_one,mul_zero]
      omega
    · simp [v,od]
  have ht := sum_le_sum aux
  have hD' (j : Bool) : ∑ d ∈ S, (if d ∈ D j then 1 else 0) = (D j).card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr]
    exact (filter_subset _ _).trans (filter_subset _ _)
  rw [← mul_sum,hv,sum_add_distrib,hD',sum_add_distrib,hD',sum_add_distrib,
    C.sum_next ℓ x L,sum_add_distrib,C.sum_prev ℓ x R,← mul_sum,hu] at ht
  unfold S at hL hR
  omega



private lemma high_clique {x : M.Vert} (hx : M.IsUnitVert x) (_hp : 4 ≤ M.load x)
    {r s : M.Vert} (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) (ne : r ≠ s)
    (pr : 4 ≤ M.load r) (ps : 4 ≤ M.load s) : M.Y.Adj r s := by
  classical
  by_contra hn
  let R := (↑({x} : Finset M.Vert) : Set M.Vert)ᶜ
  let a : R := ⟨r,by simpa [R] using hr.ne'⟩
  let b : R := ⟨s,by simpa [R] using hs.ne'⟩
  have ha : a ≠ b := fun e => ne (congrArg Subtype.val e)
  obtain ⟨ω,α,hα,h0,hne⟩ := Short.exterior M {x} (i := x) (Or.inr (by omega))
    (mem_singleton_self _) (by simp [hr.ne']) (by simp [hs.ne']) ne hn
  have hu : (deg M.Y x : ℤ) - M.cap x = 1 := by
    unfold LoadedMinFailure.IsUnitVert at hx
    rwa [UnitRoot.demand_eq] at hx
  have hk : M.cap x ≤ M.cap r + M.cap s := by
    have := UnitRoot.five M r
    have := UnitRoot.five M s
    unfold LoadedMinFailure.cap
    omega
  exact UnitRoot.detect_pair (fun v : R => M.cap v.val) _ a b ha α hα
    (h0 a (mem_insert_self _ _)) (h0 b (mem_insert_of_mem (mem_singleton_self _))) hne _ hk
    (UnitRoot.annihilate M.Y M.cap x hu R (by simp [R]) M.fails_loaded_caps ω a b ha hr hs)

private lemma high_bound {x : M.Vert} (hx : M.IsUnitVert x)
    (hp : 4 ≤ M.load x) (hc : 11 ≤ M.verts.card)
    (hh : ∀ w, (C.layerGraph ℓ).Adj x w → 0 < M.load w) :
    deg (C.layerGraph ℓ) x + M.load x ≤ 7 := by
  classical
  by_contra! hn
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at hn
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (s := (C.layerGraph ℓ).neighborFinset x)
    (show 8 - M.load x ≤ _ by omega)
  have ha (y) (hy : y ∈ U) : (C.layerGraph ℓ).Adj x y := by simpa using hU hy
  have hl (y) (hy : y ∈ U) : M.load x ≤ M.load y := by
    by_contra! ht
    exact (hh y (ha y hy)).ne' (Separation.zero M hx (C.layer_le ℓ (ha y hy)) ht)
  let S := insert x U
  have hs : S.card = 8 - M.load x + 1 := by
    rw [← hu,← card_insert_of_notMem (show x ∉ U from fun e => (ha x e).ne rfl)]
  have hcl : M.Y.IsClique (S : Set M.Vert) := by
    rw [show S = insert x U from rfl,coe_insert,isClique_insert]
    refine ⟨?_, fun y hy _ => C.layer_le ℓ (ha _ hy)⟩
    intro y hy z hz ne
    exact high_clique hx hp (C.layer_le ℓ (ha _ hy)) (C.layer_le ℓ (ha _ hz))
      ne (hp.trans (hl y hy)) (hp.trans (hl z hz))
  have hsum : S.card * M.load x ≤ ∑ v ∈ S, M.load v := by
    simpa using (sum_le_sum (s := S) (f := fun _ => M.load x) (g := M.load) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact le_rfl
      · exact hl _ h))
  have hcard : (univ \ S).card = M.verts.card - S.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,UnitRoot.size_eq]
  have hf := UnitRoot.strict_floor M _ (card_pos.mp (by omega : 0 < (univ \ S).card)) (by omega)
  have ht := UnitRoot.complement_eq M S
  rw [UnitRoot.clique_edges M.Y S hcl,← Nat.cast_sum] at ht
  have := UnitRoot.upper M
  have := UnitRoot.five M x
  unfold excessCapK at hf
  rcases (show M.load x = 4 ∨ M.load x = 5 by omega) with e|e <;>
    rw [hs,e] at ht hsum <;> norm_num only [Nat.choose] at ht hsum <;> omega

private lemma closed_order {x z : M.Vert} (hz : (C.layerGraph ℓ).Adj x z)
    (hf : C.fLayer ℓ x = 0) : 3 ≤ deg (C.layerGraph ℓ) x := by
  classical
  let e : (C.tri ℓ).graph.Dart := ⟨(x,z),C.layer_le_tri ℓ hz⟩
  let a := (C.prevSpoke ℓ e).snd
  let b := (C.nextSpoke ℓ e).snd
  have full (d : (C.tri ℓ).graph.Dart) (hd : d.fst = x) (ho : C.original ℓ d) :
      C.IsWhollyOriginalDart ℓ d ∧ C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ d) := by
    have hh (k : Bool) : C.IsWhollyOriginalDart ℓ (if k then C.nextSpoke ℓ d else d) := by
      by_contra h'
      exact (card_pos.mpr ⟨d,mem_filter.mpr ⟨(C.at_iff ℓ x d).mpr hd,ho,h'⟩⟩).ne'
        ((C.broken_card ℓ x k).trans hf)
    exact ⟨hh false,hh true⟩
  obtain ⟨h₁,h₂⟩ := full e rfl hz
  obtain ⟨hza,hxa⟩ := C.corner_adj ℓ h₁
  obtain ⟨hbz,_⟩ := C.corner_adj ℓ h₂
  rw [prev_next] at hbz
  change M.Y.Adj z a at hza
  change M.Y.Adj b z at hbz
  change (C.layerGraph ℓ).Adj x a at hxa
  have hxb : (C.layerGraph ℓ).Adj x b := by
    have ht := h₂.1
    rw [next_src] at ht
    exact ht
  have ne : a ≠ b := by unfold a; rw [prev_tgt]; exact C.opposite_ne ℓ e
  have hs : ({z,a,b} : Finset M.Vert) ⊆ (C.layerGraph ℓ).neighborFinset x := by
    intro y hy
    rw [mem_neighborFinset]
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact hz
    · exact hxa
    · exact hxb
  have ht := card_le_card hs
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree]
  simpa [hza.ne,hbz.ne',ne] using ht

private lemma mixed_layer {x r : M.Vert} (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hr : M.Y.Adj x r) (hl : M.load r < M.load x) (i j : Fin 2) (hne : i ≠ j)
    (hz : ∀ w, (C.layerGraph i).Adj x w → M.load w = 0)
    (hh : ∀ w, (C.layerGraph j).Adj x w → 0 < M.load w) :
    TriangleData M x := by
  classical
  by_contra hn
  have hc : 11 ≤ M.verts.card := by
    have h0 := Separation.zero M hx.1 hr hl
    have hd := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 r).1
    unfold LoadedMinFailure.demand at hd
    have ht : deg M.Y r < M.verts.card := by
      rw [← UnitRoot.size_eq,deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
      exact M.Y.degree_lt_card_verts r
    omega
  have hu : 11 ≤ deg (C.layerGraph i) x + deg (C.layerGraph j) x + M.load x := by
    have hy := UnitRoot.unit_deg M hx.1
    have eq : M.Y.neighborFinset x =
        (C.layerGraph 0).neighborFinset x ∪ (C.layerGraph 1).neighborFinset x := by
      ext w
      simp only [mem_neighborFinset,mem_union,← C.layers_sup,sup_adj]
    rw [eq] at hy
    have hs := card_union_le ((C.layerGraph 0).neighborFinset x) ((C.layerGraph 1).neighborFinset x)
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> omega
  obtain ⟨h₁,h₂⟩ := C.heavy_order j he hx hr hl hc hh
  have ht : (M.centers.filter ((C.layerGraph j).Adj x)).card ≤ 2 := by
    refine le_trans (card_le_card ?_) he.2.2.2.2
    intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,C.layer_le j (mem_filter.mp hw).2⟩
  have hd : 4 ≤ deg (C.layerGraph i) x := by
    by_cases hp : 4 ≤ M.load x
    · have := C.high_bound j hx.1 hp hc hh
      omega
    by_cases hp' : 2 ≤ M.load x
    · have := h₂ hp'
      omega
    omega
  have hlow : 4 ≤ (lowerSet M x).card := by
    have hs : (C.layerGraph i).neighborFinset x ⊆ lowerSet M x := by
      intro w hw
      rw [mem_neighborFinset] at hw
      exact mem_filter.mpr ⟨mem_univ _,C.layer_le i hw,by rw [hz w hw]; omega⟩
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at hd
    exact hd.trans (card_le_card hs)
  have hm := matched_of_lower hx.1 hc hlow hn
  have hshape : C.RunShape x := ⟨fun k => C.layers_of_lower k he hx hm hc hlow,hm⟩
  have hi := hshape.degree_bound C i
  obtain ⟨z,hzj,_,hw⟩ := hshape.layer j
  have ht' : (M.centers.filter ((C.layerGraph j).Adj x)).card ≤ 1 := by
    let : Nonempty M.Vert := ⟨x⟩
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨z,fun w h => mem_singleton.mpr ?_⟩
    by_contra ne
    obtain ⟨h',h''⟩ := mem_filter.mp h
    have h₃ : 3 ≤ M.demand w := (mem_filter.mp h').2
    have h₄ : M.demand w = 2 := hw w h'' ne
    omega
  have hf : C.fLayer i x + C.fLayer j x ≤ 1 := by
    have := he.2.2.2.1
    unfold deficit f at this
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> omega
  have := C.closed_order j hzj (by omega)
  have := h₂ (by omega)
  omega

private lemma lower_case {x r : M.Vert} (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hr : M.Y.Adj x r) (hl : M.load r < M.load x) :
    TriangleData M x ∨ C.ShortRuns x := by
  by_cases hn : TriangleData M x
  · exact .inl hn
  right
  refine C.all_lower he hx (by omega) ?_ hn
  intro w hw
  by_contra hp
  have hz := Separation.zero M hx.1 hr hl
  have layer (u) (h : M.Y.Adj x u) : ∃ i, (C.layerGraph i).Adj x u := by
    rw [← C.layers_sup,sup_adj] at h
    exact h.elim (fun a => ⟨0,a⟩) (fun a => ⟨1,a⟩)
  obtain ⟨i,hi⟩ := layer _ hr
  obtain ⟨j,hj⟩ := layer _ hw
  have h₀ (v) (h : (C.layerGraph i).Adj x v) :=
    C.uniform_layer i he hx.1 (by omega) hi h hz
  have h₁ (v) (h : (C.layerGraph j).Adj x v) : 0 < M.load v :=
    Nat.pos_of_ne_zero fun e => hp (C.uniform_layer j he hx.1 (by omega) h hj e)
  exact hn (C.mixed_layer he hx hr hl i j (by rintro rfl; exact hp (h₀ _ hj)) h₀ h₁)

namespace Deletion
open UnitRoot
variable (M)
private lemma two_marks {S : Finset M.Vert} {q : M.Vert → ℕ} (hf : failsOn M S q)
    (hc : ∀ v, q v ≤ 8) {x r s : M.Vert} (hx : x ∈ S) (hr : r ∈ S)
    (hu : degIn M.Y S x + q x = 11)
    (hs : s ∈ S) (ha : M.Y.Adj x r) (hb : M.Y.Adj x s)
    (hrs : r ≠ s) (hnon : ¬ M.Y.Adj r s) (hk : 10 - q x ≤ (10 - q r) + (10 - q s)) :
    failsOn M (((S.erase x).erase r).erase s) (boost M (boost M q r) s) := by
  classical
  let u : ↥S := ⟨x,hx⟩
  let W := {i : ↥S | i ≠ u}
  let j : W := ⟨⟨r,hr⟩,fun h => ha.ne' (congrArg Subtype.val h)⟩
  let k : W := ⟨⟨s,hs⟩,fun h => hb.ne' (congrArg Subtype.val h)⟩
  have hjk : j ≠ k := fun e => hrs (congrArg (fun v : W => v.val.val) e)
  let G := subG M S
  let H := G.induce W
  let B : Finset W := {j,k}
  let K := (B : Set W)ᶜ
  let a := fun v : ↥S => 10 - q v.val
  have hd : (deg G u : ℤ) - a u = 1 := by
    change (deg (M.Y.induce (S : Set M.Vert)) u : ℤ) - (↑(10 - q x : ℕ)) = 1
    rw [deg_ind]
    change (degIn M.Y S x : ℤ) - (↑(10 - q x : ℕ)) = 1
    have := hc x
    omega
  let T := ((S.erase x).erase r).erase s
  let f : K → M.Vert := fun v => v.val.val.val
  have ht (v : K) : f v ∈ T := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,v.val.val.property⟩⟩⟩
    · exact fun h => v.property (mem_insert_of_mem (mem_singleton.mpr (Subtype.ext (Subtype.ext h))))
    · exact fun h => v.property (mem_insert.mpr (.inl (Subtype.ext (Subtype.ext h))))
    · exact fun h => v.val.property (Subtype.ext h)
  let e : H.induce K ≃g subG M T :=
    { Equiv.ofBijective (fun v => (⟨f v,ht v⟩ : ↥T)) ⟨
        fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun t : ↥T => t.val) h))),
        fun v => by
          obtain ⟨hs',hv⟩ := mem_erase.mp v.property
          obtain ⟨hr',hv⟩ := mem_erase.mp hv
          obtain ⟨hx',hv⟩ := mem_erase.mp hv
          let w : W := ⟨⟨v.val,hv⟩,fun h => hx' (congrArg Subtype.val h)⟩
          refine ⟨⟨w,fun h => ?_⟩,rfl⟩
          rcases mem_insert.mp h with eq|eq
          · exact hr' (congrArg (fun w : W => w.val.val) eq)
          · exact hs' (congrArg (fun w : W => w.val.val) (mem_singleton.mp eq))⟩ with
      map_rel_iff' := Iff.rfl }
  by_contra hn
  have hsurv : GraphCapSurvivesInt (H.induce K)
      (fun v => (a v.val.val : ℤ) - degIn H B v.val) := by
    have he : (fun v : K => (a v.val.val : ℤ) - degIn H B v.val) =
        fun v => ((10 - boost M (boost M q r) s (f v) : ℕ) : ℤ) := by
      funext v
      rw [degIn_sum,show B = {j,k} from rfl,sum_pair hjk]
      change (↑(10 - q (f v) : ℕ) : ℤ) - ↑((if M.Y.Adj (f v) r then 1 else 0) + (if M.Y.Adj (f v) s then 1 else 0) : ℕ) = _
      have := hc (f v)
      unfold boost
      split_ifs <;> omega
    rw [he]
    apply survive_of_not_fail
    intro hh
    apply hn
    apply fail_iso e.symm hh
    intro v
    exact congrArg (fun t : ↥T => 10 - boost M (boost M q r) s t.val) (e.apply_symm_apply v)
  obtain ⟨ω,α,hα,h0,hne⟩ := specialize H (fun v => a v.val) B inferInstance
    (by
      rw [isIndepSet_iff]
      intro a ha b hb ne
      simp only [B,mem_coe,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · contradiction
      · exact hnon
      · exact fun h => hnon (Adj.symm h)
      · contradiction) hsurv
  exact detect_pair _ _ j k hjk α hα (h0 j (mem_insert_self _ _))
    (h0 k (mem_insert_of_mem (mem_singleton_self _))) hne _ hk
    (annihilate G a u hd W (fun _ => Iff.rfl) hf ω j k hjk ha hb)

end Deletion

namespace Deletion
open UnitRoot
private lemma marked_neighbors (M : LoadedMinFailure D) {x r s : M.Vert} (hx : M.IsUnitVert x)
    (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) (ne : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (hp : 3 ≤ M.load r + M.load s) :
    ∃ R : ProperChargedRestriction M, R.fVerts.card + 3 = M.verts.card ∧ 12 ≤ R.H ∧
      R.H ≤ 18 - (M.load r : ℤ) - M.load s ∧
      (∀ v, v ∈ R.fVerts ↔ v ≠ x ∧ v ≠ r ∧ v ≠ s) ∧
      (∀ v : R.FVert, R.charge v = M.load v.val + degIn M.Y {r,s} v.val) ∧
      ∀ v : R.FVert, R.cDemand v = M.demand v.val - if M.Y.Adj v.val x then 1 else 0 := by
  classical
  have hu : M.demand x = 1 := hx
  have hd : degIn M.Y univ x + M.load x = 11 := by
    rw [deg_univ]
    unfold LoadedMinFailure.demand at hu
    omega
  have hf := two_marks M (start M) (fun v => (five M v).trans (by decide))
    (mem_univ _) (mem_univ _) hd (mem_univ _) hr hs ne hn
    (by have := five M r; have := five M s; omega)
  let S := (((univ : Finset M.Vert).erase x).erase r).erase s
  have he : boost M (boost M M.load r) s = fun v => M.load v + degIn M.Y {r,s} v := by
    funext v
    simp only [boost,degIn_sum,sum_pair ne,add_assoc]
  rw [he] at hf
  have hSB : Disjoint S {r,s} := by simp [S,disjoint_insert_right]
  have hSU : Disjoint (S ∪ {r,s}) {x} := by simp [S,hr.ne,hs.ne]
  have hall : S ∪ {r,s} ∪ {x} = univ := by ext; simp [S]; tauto
  have hpot : M.potential {x} = 5 := by
    have h := handshake_in M.Y {x}
    simp only [sum_singleton,degIn_sum] at h
    simp at h
    simp [LoadedMinFailure.potential,hu]; omega
  have hB : ({r,s} : Finset M.Vert).card = 2 := card_pair ne
  obtain ⟨R,e,lo,hi,hq,hc⟩ := marked_core M S {r,s} {x} (by omega) hB.le (by simp)
    (by rw [sum_pair ne]; omega) (7 - (M.load r : ℤ) - M.load s)
    (by rw [sum_pair ne]; omega) hSB hSU hall hf
  refine ⟨R,?_,lo,by omega,?_,?_,?_⟩
  · rw [e]
    have h := congrArg Finset.card hall
    rw [card_union_of_disjoint hSU,card_union_of_disjoint hSB,hB,card_singleton,card_univ,size_eq] at h
    omega
  · intro v
    rw [e]; simp [S]; tauto
  · exact hq
  · intro v; rw [hc,degIn_sum,sum_singleton]; split <;> simp
end Deletion

include C in
private lemma local_size {x : M.Vert} (hx : M.IsIsolatedUnit x) (hp : 3 ≤ M.load x)
    (hm : ∀ w, M.Y.Adj x w → M.load x ≤ M.load w) : 12 ≤ M.verts.card := by
  classical
  let N := M.Y.neighborFinset x
  have hN : N.card + M.load x = 11 := UnitRoot.unit_deg M hx.1
  have hdis : Disjoint M.units N := by
    apply Finset.disjoint_left.mpr
    exact fun w hw h => hx.2 w (mem_filter.mp hw).2 ((mem_neighborFinset _ _ _).mp h)
  have hu := card_le_univ (M.units ∪ N)
  rw [card_union_of_disjoint hdis,UnitRoot.size_eq] at hu
  have hsum : (N.card + 1) * M.load x ≤ ∑ w, M.load w := by
    calc
      _ = ∑ _w ∈ insert x N, M.load x := by simp [N]
      _ ≤ ∑ w ∈ insert x N, M.load w := by
        apply sum_le_sum
        intro w hw
        rcases mem_insert.mp hw with rfl|e
        · exact le_rfl
        · exact hm _ ((mem_neighborFinset _ _ _).mp e)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have hbudget : 0 ≤ C.centerBudget := by
    apply sum_nonneg
    intro z hz
    have h : 3 ≤ M.demand z := (mem_filter.mp hz).2
    omega
  have h := C.units_count (fun y =>
    (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 y).1)
  have := C.sigma_count
  have := UnitRoot.upper M
  have := UnitRoot.five M x
  unfold LoadedMinFailure.excess at *
  rw [← Nat.cast_sum] at *
  change (N.card + 1) * M.load x ≤ ∑ w : M.Vert, M.load w at hsum
  have : M.load x = 3 ∨ M.load x = 4 ∨ M.load x = 5 := by omega
  rcases this with e|e|e <;> rw [e] at hsum <;> omega

include C in
private lemma no_heavy_seven {x : M.Vert} (hx : M.IsIsolatedUnit x) (hp : 3 ≤ M.load x)
    (hm : ∀ w, M.Y.Adj x w → M.load x ≤ M.load w) (U : Finset M.Vert)
    (hU : U ⊆ M.Y.neighborFinset x) (hu : 6 ≤ U.card)
    (hc : M.Y.IsClique (U : Set M.Vert)) : False := by
  classical
  have hn := C.local_size hx hp hm
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hu
  have ha (w) (hw : w ∈ T) : M.Y.Adj x w := (mem_neighborFinset _ _ _).mp (hU (hT hw))
  let S := insert x T
  have hs : S.card = 7 := by
    rw [show S = insert x T from rfl,card_insert_of_notMem (fun e => (ha x e).ne rfl),ht]
  have hcl : M.Y.IsClique (S : Set M.Vert) := by
    rw [show S = insert x T from rfl,coe_insert,isClique_insert]
    exact ⟨fun _ h _ g => hc (hT h) (hT g), fun y hy _ => ha y hy⟩
  have hsum : S.card * 3 ≤ ∑ v ∈ S, M.load v := by
    simpa using (sum_le_sum (s := S) (f := fun _ => 3) (g := M.load) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact hp
      · exact hp.trans (hm v (ha v h))))
  have hcard : (univ \ S).card = M.verts.card - S.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,UnitRoot.size_eq]
  have hf := UnitRoot.strict_floor M _ (card_pos.mp (by omega : 0 < (univ \ S).card)) (by omega)
  have ht' := UnitRoot.complement_eq M S
  rw [UnitRoot.clique_edges M.Y S hcl,← Nat.cast_sum,hs] at ht'
  have := UnitRoot.upper M
  unfold excessCapK at hf
  norm_num only [Nat.choose] at ht'
  omega

include C in
private lemma local_three {x : M.Vert} (hx : M.IsIsolatedUnit x) (hp : 3 ≤ M.load x)
    (hm : ∀ w, M.Y.Adj x w → M.load x ≤ M.load w) :
    M.load x = 3 ∧
    ∀ a b, M.Y.Adj x a → M.Y.Adj x b → M.IsDoubleVert a → M.IsDoubleVert b → ¬ M.Y.Adj a b := by
  classical
  have hu := UnitRoot.unit_deg M hx.1
  have := UnitRoot.five M x
  have hg : M.load x = 3 := by
    by_contra hn
    apply C.no_heavy_seven hx hp hm _ (Finset.Subset.refl (M.Y.neighborFinset x)) (by omega)
    intro r hr s hs ne
    have hr' := (mem_neighborFinset _ _ _).mp hr
    have hs' := (mem_neighborFinset _ _ _).mp hs
    exact high_clique hx.1 (by omega) hr' hs' ne (by have := hm _ hr'; omega)
      (by have := hm _ hs'; omega)
  refine ⟨hg,?_⟩
  intro a b xa xb da db ab
  let U := M.Y.neighborFinset x \ {a,b}
  apply C.no_heavy_seven hx hp hm U sdiff_subset
  · have h := card_le_card (show M.Y.neighborFinset x ⊆ U ∪ {a,b} by
      intro w hw
      by_cases e : w ∈ ({a,b} : Finset M.Vert)
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hw,e⟩))
    have := card_union_le U {a,b}
    rw [card_pair ab.ne] at this
    omega
  intro r hr s hs ne
  obtain ⟨hr,hr'⟩ := mem_sdiff.mp hr
  obtain ⟨hs,hs'⟩ := mem_sdiff.mp hs
  rw [mem_neighborFinset] at hr hs
  simp only [mem_insert,mem_singleton,not_or] at hr' hs'
  by_contra hn
  have h₁ := hm r hr
  have h₂ := hm s hs
  obtain ⟨R,hc,lo,hi,hv,hq,hd⟩ :=
    Deletion.marked_neighbors M hx.1 hr hs ne hn (by omega)
  have := C.local_size hx hp hm
  let A : R.FVert := ⟨a,(hv _).mpr ⟨xa.ne',Ne.symm hr'.1,Ne.symm hs'.1⟩⟩
  let B : R.FVert := ⟨b,(hv _).mpr ⟨xb.ne',Ne.symm hr'.2,Ne.symm hs'.2⟩⟩
  have ca : R.IsCUnit A := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [A,show M.demand a = 2 from da,xa.symm]
  have cb : R.IsCUnit B := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [B,show M.demand b = 2 from db,xb.symm]
  have hle := (((excess_thirteen_no_unit_k8_and_edge_charge M R (by omega) (by omega)).2
    (by omega)).1 A B ca cb ab).1
  have : M.load a ≤ 1 := by rw [hq] at hle; change M.load a + _ ≤ _ at hle; omega
  have := hm _ xa
  omega

private lemma independent_order {x : M.Vert} (hx : M.IsIsolatedUnit x)
    (hn : ∀ a b, M.Y.Adj x a → M.Y.Adj x b → M.IsDoubleVert a →
      M.IsDoubleVert b → ¬ M.Y.Adj a b) :
    let t := (M.centers.filter ((C.layerGraph ℓ).Adj x)).card
    deg (C.layerGraph ℓ) x ≤ 2 * t + C.fLayer ℓ x := by
  classical
  intro t
  let S := C.dartsAt ℓ x
  let c := fun d : (C.tri ℓ).graph.Dart => C.original ℓ d ∧ M.IsCenterVert d.snd
  let g := fun d => C.IsWhollyOriginalDart ℓ d
  let u := fun d => if c d then 1 else 0
  let v := fun d => if C.original ℓ d then 1 else 0
  have ho (d) (hd : d ∈ S) (h : C.original ℓ d) : (C.layerGraph ℓ).Adj x d.snd := by
    rw [← (C.at_iff ℓ _ _).mp hd]; exact h
  have hw (d) (hd : d ∈ S) (h : C.original ℓ d) (hn : ¬ c d) : M.IsDoubleVert d.snd := by
    have ht : ¬ M.IsCenterVert d.snd := fun e => hn ⟨h,e⟩
    have hy : ¬ M.IsUnitVert d.snd := fun e => hx.2 _ e (C.layer_le ℓ (ho d hd h))
    have hp := (((loaded_minimum_properties _ M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 d.snd).1
    unfold LoadedMinFailure.IsCenterVert at ht
    unfold LoadedMinFailure.IsUnitVert at hy
    unfold LoadedMinFailure.IsDoubleVert
    omega
  have hu : ∑ d ∈ S, u d = t := by
    unfold u t
    rw [← card_filter]
    apply card_bij (fun d _ => d.snd)
    · intro d hd
      obtain ⟨hd,ho',hz⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,ho _ hd ho'⟩
    · intro d hd e hg eq
      exact Dart.ext _ _ (Prod.ext (((C.at_iff ℓ _ _).mp (mem_filter.mp hd).1).trans
        ((C.at_iff ℓ _ _).mp (mem_filter.mp hg).1).symm) eq)
    · intro z hz
      obtain ⟨hz,ha⟩ := mem_filter.mp hz
      exact ⟨⟨(x,z),C.layer_le_tri ℓ ha⟩,mem_filter.mpr
        ⟨(C.at_iff ℓ _ _).mpr rfl,ha,(mem_filter.mp hz).2⟩,rfl⟩
  have hv : ∑ d ∈ S, v d = deg (C.layerGraph ℓ) x := C.orig_count ℓ x
  let B := S.filter fun d => C.original ℓ d ∧ ¬ g d
  have hh : ∑ d ∈ S, (if d ∈ B then 1 else 0) = C.fLayer ℓ x := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
    exact C.broken_card ℓ x false
  have hle (d) (hd : d ∈ S) : v d ≤ u d + u (C.prevSpoke ℓ d) +
      (if d ∈ B then 1 else 0) := by
    by_cases od : C.original ℓ d
    · by_cases hg : g d
      · have hc : c d ∨ c (C.prevSpoke ℓ d) := by
          by_contra! h
          have hp : C.prevSpoke ℓ d ∈ S :=
            (C.at_iff ℓ _ _).mpr ((C.prev_src ℓ d).trans ((C.at_iff ℓ _ _).mp hd))
          have op := ((C.good_iff ℓ _).mp hg).2.2
          exact hn _ _ (C.layer_le ℓ (ho _ hd od)) (C.layer_le ℓ (ho _ hp op))
            (hw _ hd od h.1) (hw _ hp op h.2) (C.corner_adj ℓ hg).1
        unfold v u
        split_ifs <;> grind
      · have hb : d ∈ B := mem_filter.mpr ⟨hd,od,hg⟩
        simp [v,hb,od]
    · simp [v,od]
  have := sum_le_sum hle
  rw [hv,sum_add_distrib,hh,sum_add_distrib,C.sum_prev ℓ x u,hu] at this
  omega

private lemma double_edge {x : M.Vert} (he : C.Eligible x) (hx : M.IsIsolatedUnit x) :
    ∃ a b, M.Y.Adj x a ∧ M.Y.Adj x b ∧ M.IsDoubleVert a ∧ M.IsDoubleVert b ∧ M.Y.Adj a b := by
  classical
  by_contra! hn
  have h₀ := C.independent_order 0 hx hn
  have h₁ := C.independent_order 1 hx hn
  let T (i) := M.centers.filter ((C.layerGraph i).Adj x)
  have ht : (T 0).card + (T 1).card ≤ 2 := by
    have hd : Disjoint (T 0) (T 1) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact SimpleGraph.disjoint_left.mp C.layers_disjoint x z (mem_filter.mp hz).2 (mem_filter.mp hz').2
    rw [← card_union_of_disjoint hd]
    refine (card_le_card ?_).trans he.2.2.2.2
    intro w hw
    rcases mem_union.mp hw with hw|hw
    · exact mem_filter.mpr ⟨(mem_filter.mp hw).1,C.layer_le 0 (mem_filter.mp hw).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hw).1,C.layer_le 1 (mem_filter.mp hw).2⟩
  have hu := UnitRoot.unit_deg M hx.1
  have eq : M.Y.neighborFinset x =
      (C.layerGraph 0).neighborFinset x ∪ (C.layerGraph 1).neighborFinset x := by
    ext w
    simp only [mem_neighborFinset,mem_union,← C.layers_sup,sup_adj]
  rw [eq] at hu
  have hs := card_union_le ((C.layerGraph 0).neighborFinset x) ((C.layerGraph 1).neighborFinset x)
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at h₀ h₁
  have hf := he.2.2.2.1
  unfold deficit f at hf
  have := UnitRoot.five M x
  unfold T at ht
  omega

private lemma remaining_load {x : M.Vert} (he : C.Eligible x)
    (hm : M.IsIsolatedUnit x → ∀ r, M.Y.Adj x r → M.load x ≤ M.load r) : M.load x ≤ 2 := by
  have hx : M.IsUnitVert x := (mem_filter.mp he.1).2
  by_contra! hp
  have hi : M.IsIsolatedUnit x := ⟨hx,fun y hy h => by
    have := UnitRoot.light_end M hx hy h
    omega⟩
  obtain ⟨a,b,xa,xb,da,db,ab⟩ := C.double_edge he hi
  exact (C.local_three hi hp (hm hi)).2 a b xa xb da db ab

-- Residual potential and deletion tests adapted from ExcessTwelveThirteen.
-- At excess fourteen we keep the charge ceiling as a separate hypothesis.
namespace Fourteen
open Finset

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
    ∃ W ⊆ T, (∀ U, ¬ PaysDemands (R.F.induce (W : Set R.FVert)) U
      (fun i => (deg (R.F.induce (W : Set R.FVert)) i : ℤ) + p i.val - 10)) ∧
      (∀ i ∈ W, 11 ≤ degIn R.F W i + p i) ∧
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
  refine ⟨W,hwt,?_,?_,?_⟩
  · have h := ((reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hfw,surv⟩).2
    have he : (fun i : W => (deg G i : ℤ) - (a i : ℤ)) =
        fun i : W => (deg G i : ℤ) + p i.val - 10 := by
      funext i
      have := (hp _ (hwt i.property)).1
      unfold a; omega
    exact fun U hU => h U ((congrArg (PaysDemands G U) he).mpr hU)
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
  obtain ⟨W,hw,_,_,Z,hz,hbad⟩ := witness R hf (fun i hi => ⟨(hq i hi).trans (by decide),le_rfl⟩)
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


private def Small (S : Finset R.FVert) :=
  R.piPot S ≤ 14 ∧ ∀ i ∈ S, q R S i ≤ 7

private theorem bound {S : Finset R.FVert} (_hs : 4 ≤ S.card) (hp : ∀ i ∈ S, q R S i ≤ 7)
    {v : R.FVert} (hv : v ∈ S) : q R S v ≤ 7 := hp _ hv

private theorem start {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : ∀ i ∈ S, q R S i ≤ 7) :
    Failed R S (q R S) := by
  exact initial R (by omega) (fun _ hi => (bound R hs hp hi).trans (by decide))

set_option maxHeartbeats 450000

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
  have hmul := UnitRoot.annihilate G a u hu B (by simp [B]) hf ω x y hxy hr hs
  exact UnitRoot.detect_pair (fun i : B => a i.val) _ x y hxy t ht
    (hz x (mem_insert_self ..)) (hz y (mem_insert_of_mem (mem_singleton_self _))) hn
    (a u) hsum (by convert! hmul using 1)

private theorem twoDeg {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) {r s : A}
    (h : r ≠ s) (x : A) :
    degIn G {r,s} x = (if G.Adj r x then 1 else 0) + (if G.Adj s x then 1 else 0) := by
  have hh : degIn G {r,s} x = ∑ z ∈ ({r,s} : Finset A), if G.Adj x z then 1 else 0 := by rw [degIn_card,card_filter]
  rw [hh, sum_insert (by simp [h]), sum_singleton, adj_comm (u := x) (v := r), adj_comm (u := x) (v := s)]

set_option maxHeartbeats 320000 in
private theorem marked_full {S : Finset R.FVert} (hs : 1 ≤ S.card) (hp : ∀ i ∈ S, q R S i ≤ 10)
    {u r s : R.FVert} (hu : u ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hc : R.IsCUnit u) (hur : R.F.Adj u r) (hus : R.F.Adj u s)
    (hne : r ≠ s) (hna : ¬R.F.Adj r s) (hle : q R S r + q R S s ≤ 10 + q R S u)
    (htop : ∀ i ∈ S \ {r,s}, q R (S \ {r,s}) i ≤ 10) :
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
    have := hp _ i.2
    omega
  have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
  have hn := pairFail G a (initial R hs hp)
    v x y ((he v).trans hc) hur hus hxy hna (by
      change 10 - q R S u ≤ 10 - q R S r + (10 - q R S s)
      have := hp _ hu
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
    have := htop _ (mem_erase.mp i.property).2
    rw [qdiff R hsub,twoDeg _ hne] at this
    split_ifs at this ⊢ <;> omega
    ) (survives_of_not_fails h)

set_option maxHeartbeats 320000 in
private theorem marked {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : ∀ i ∈ S, q R S i ≤ 7)
    {u r s : R.FVert} (hu : u ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hc : R.IsCUnit u) (hur : R.F.Adj u r) (hus : R.F.Adj u s)
    (hne : r ≠ s) (hna : ¬R.F.Adj r s) (hle : q R S r + q R S s ≤ 10 + q R S u) :
    Failed R ((S \ {r,s}).erase u) (q R (S \ {r,s})) := by
  apply marked_full R (by omega) (fun i hi => (hp _ hi).trans (by decide)) hu hr ht hc hur hus hne hna hle
  intro i hi
  rw [qdiff R (insert_subset hr (singleton_subset_iff.mpr ht)),twoDeg R.F hne]
  have := hp _ (mem_sdiff.mp hi).1
  split_ifs <;> omega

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
  obtain ⟨W,hw,_,hpos,Z,hz,hbad⟩ := witness R hf (fun i hi => by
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

private theorem pairBound {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : ∀ i ∈ S, q R S i ≤ 7)
    {u r s : R.FVert} (hu : u ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hc : R.IsCUnit u) (hur : R.F.Adj u r) (hus : R.F.Adj u s)
    (hne : r ≠ s) (hna : ¬R.F.Adj r s) (hle : q R S r + q R S s ≤ 10 + q R S u) :
    ∃ A ⊆ S \ {r,s}, ∃ B ⊆ A, u ∈ B ∧ Closed R (S \ {r,s}) B ∧
      R.piPot A + q R S r + q R S s ≤ R.piPot S := by
  have hf := marked R hs hp hu hr ht hc hur hus hne hna hle
  have hsub : ({r,s} : Finset R.FVert) ⊆ S := insert_subset hr (singleton_subset_iff.mpr ht)
  have he : inducedEdges R.F {r,s} = 0 := by
    have h := sum_degIn R.F {r,s}
    simp [twoDeg R.F hne,hne,hna,show ¬ R.F.Adj s r from fun e => hna e.symm] at h
    omega
  have hd := delta R hsub
  simp only [he, sum_insert (show r ∉ ({s} : Finset R.FVert) by simp [hne]),sum_singleton,
    card_insert_of_notMem (show r ∉ ({s} : Finset R.FVert) by simp [hne]),card_singleton] at hd
  obtain ⟨A,ha,B,hb,hu',hcl,hp',_⟩ := obstruction R (erase_subset _ _) hf (fun i hi => by
    have h := bound R hs hp (mem_sdiff.mp (mem_erase.mp hi).2).1
    refine ⟨?_,le_rfl⟩
    rw [qdiff R hsub,twoDeg _ hne]
    split_ifs <;> omega)
  exact ⟨A,ha,B,hb,hu' (by simp [hu,hur.ne,hus.ne]),hcl,by omega⟩

private noncomputable def chargeAfter (p : R.FVert → ℕ) (v : R.FVert)
    (E : Finset R.FVert) (i : R.FVert) := p i + if R.F.Adj v i ∧ i ∉ E then 1 else 0

private theorem delete_full {S E : Finset R.FVert} {v : R.FVert} {p : R.FVert → ℕ}
    (hf : Failed R S p) (hp : ∀ i ∈ S, p i ≤ 10) (hv : v ∈ S)
    (hb : ∀ i ∈ S, R.F.Adj v i → p i ≤ 9)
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
  have hdel := Separation.omit_spokes G a x W (fun _ => Iff.rfl) hf K hcard hcl (by
    intro i hi
    obtain ⟨adj,le⟩ := hle _ (mem_filter.mp hi).2
    have := hp _ i.val.property
    exact ⟨adj,show 10 - p i.val.val < 10 - p v by omega⟩) b (by
      intro i
      change 10 - p i.val.val = b i + if R.F.Adj v i.val.val ∧ i ∉ K then 1 else 0
      simp only [b,K,mem_filter,mem_univ,true_and,chargeAfter]
      have := hp _ i.val.property
      have := hb _ i.val.property
      split_ifs <;> first | omega | solve_by_elim | grind)
  let g : G.induce W ≃g R.F.induce (↑(S.erase v) : Set R.FVert) := {
    toFun := fun i => ⟨i.val.val,mem_erase.mpr
      ⟨fun e => i.property (Subtype.ext e),i.val.property⟩⟩
    invFun := fun j => ⟨⟨j.val,(mem_erase.mp j.property).2⟩,
      fun h => (mem_erase.mp j.property).1 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact transfer_failure g (fun _ => rfl) (fail_cast hdel)

private theorem delete {S E : Finset R.FVert} {v : R.FVert} {p : R.FVert → ℕ}
    (hf : Failed R S p) (hp : ∀ i ∈ S, p i ≤ 9) (hv : v ∈ S)
    (hsmall : E.card ≤ 2) (he : R.F.IsClique (E : Set R.FVert))
    (hle : ∀ i ∈ E, R.F.Adj v i ∧ p v < p i) :
    Failed R (S.erase v) (chargeAfter R p v E) := by
  exact delete_full R hf (fun i h => (hp i h).trans (by decide)) hv (fun i h _ => hp i h) hsmall he hle

private theorem size : (univ : Finset R.FVert).card = R.fVerts.card :=
  card_univ.trans (Fintype.card_coe _)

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

private theorem compareQ {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : Small R S)
    {u v r : R.FVert} (hu : u ∈ S) (hv : v ∈ S) (hr : r ∈ S)
    (cu : R.IsCUnit u) (cv : R.IsCUnit v) (uv : R.F.Adj u v)
    (ur : R.F.Adj u r) (ne : v ≠ r) : q R S u ≤ q R S r := by
  by_contra! bad
  have hf := delete R (E := {u}) (start R hs hp.2)
    (fun _ hi => (bound R hs hp.2 hi).trans (by decide)) hr
    (by simp) (by simp) (by simpa using And.intro ur.symm bad)
  have hq (i : R.FVert) : q R (S.erase r) i =
      q R S i + if R.F.Adj r i then 1 else 0 := by
    rw [← sdiff_singleton_eq_erase, qdiff R (singleton_subset_iff.mpr hr),degIn_card,
      filter_singleton,adj_comm (u := i) (v := r)]
    split <;> simp
  obtain ⟨A,ha,B,hb,_,cl,le,_,hroot⟩ :=
    obstruction R (Subset.refl _) hf (fun i hi => by
      have := bound R hs hp.2 (mem_erase.mp hi).2
      rw [hq]
      unfold chargeAfter
      split_ifs <;> first | omega | tauto)
  have ub := hroot u (mem_erase.mpr ⟨ur.ne,hu⟩) (by simp [hq,chargeAfter,ur.symm]) cu
  have vb := spread R cl ub (mem_erase.mpr ⟨ne,hv⟩) cv uv
  have hk := card_le_card (insert_subset (hb ub) (singleton_subset_iff.mpr (hb vb)))
  rw [card_pair uv.ne] at hk
  have := (lower R A).2.1 hk
  rw [erase R S _ hr] at le
  have := hp.1
  omega



private lemma heavy_side {S : Finset R.FVert} (hs : 9 ≤ S.card) (hp : Small R S)
    {u v : R.FVert} (hu : u ∈ S) (hv : v ∈ S)
    (cu : R.IsCUnit u) (cv : R.IsCUnit v) (ha : R.F.Adj u v) (neg : 3 ≤ q R S u) :
    let K := insert u (side R S {u,v} u)
    K.card = 8 ∧ S.card ≤ 10 ∧ R.F.IsClique (K : Set R.FVert) := by
  classical
  intro K
  have sub : K ⊆ S := insert_subset hu (fun i hi => (mem_sdiff.mp (mem_filter.mp hi).1).1)
  have le (i) (hi : i ∈ K) : q R S u ≤ q R S i := by
    rcases mem_insert.mp hi with e|h
    · rw [e]
    exact compareQ R (by omega) hp hu hv (sub hi) cu cv ha
      (mem_filter.mp h).2 (fun eq => (mem_sdiff.mp (mem_filter.mp h).1).2
        (mem_insert_of_mem (mem_singleton.mpr eq.symm)))
  have hk : K.card + q R S u = 11 := by
    have ht := sideSize R (insert_subset hu (singleton_subset_iff.mpr hv)) cu
    simp [twoDeg R.F ha.ne,ha.symm] at ht
    unfold K
    rw [card_insert_of_notMem (fun h => (mem_filter.mp h).2.ne rfl)]
    omega
  have hc := hp.1
  have bad (r) (hr : r ∈ K) (s) (ht : s ∈ K) (ne : r ≠ s) (hn : ¬ R.F.Adj r s) :
      q R S r = 7 ∧ q R S u = 3 := by
    have hqr := le _ hr
    have hqs := le _ ht
    have h₁ := sub hr
    have h₂ := sub ht
    rcases mem_insert.mp hr with er|er <;> rcases mem_insert.mp ht with es|es
    · exact (ne (er.trans es.symm)).elim
    · subst r; exact (hn (mem_filter.mp es).2).elim
    · subst s; exact (hn (mem_filter.mp er).2.symm).elim
    have := hp.2 r h₁
    have := hp.2 s h₂
    by_contra h
    obtain ⟨A,a,B,b,ub,hcl,hd⟩ := pairBound R (by omega) hp.2
      hu h₁ h₂ cu (mem_filter.mp er).2 (mem_filter.mp es).2 ne hn (by omega)
    have vr : v ≠ r := by
      rintro rfl
      exact (mem_sdiff.mp (mem_filter.mp er).1).2 (by simp)
    have vs : v ≠ s := by
      rintro rfl
      exact (mem_sdiff.mp (mem_filter.mp es).1).2 (by simp)
    have vb := spread R hcl ub (show v ∈ S \ {r,s} by simp [hv,vr,vs]) cv ha
    have ht := card_le_card (insert_subset (b ub) (singleton_subset_iff.mpr (b vb)))
    rw [card_pair ha.ne] at ht
    have := (lower R A).2.1 ht
    omega
  let f (i : R.FVert) : ℤ := degIn R.F K i + 2 * (q R S i : ℤ)
  let m : ℤ := K.card - 1 + 2 * (q R S u : ℤ)
  have big (i) (hi : i ∈ K) (e : q R S i = 7 ∧ q R S u = 3) : m + 2 ≤ f i := by
    have hn : i ≠ u := by rintro rfl; omega
    have hiu := (mem_filter.mp ((mem_insert.mp hi).resolve_left hn)).2
    have := touch R (show u ∈ K from mem_insert_self _ _) hiu.symm
    unfold m f; omega
  have hle (i) (hi : i ∈ K) : m ≤ f i := by
    by_cases h : q R S i = 7 ∧ q R S u = 3
    · have := big i hi h; omega
    have hs : K.erase i ⊆ K.filter (R.F.Adj i) := by
      intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨hj,by_contra fun hn => h (bad i hi j hj ne.symm hn)⟩
    have ht := card_le_card hs
    rw [card_erase_of_mem hi,← degIn_card] at ht
    have := le i hi
    unfold m f; omega
  have hh : ∑ i ∈ K, f i = 2 * (R.piPot S - R.piPot (S \ K) + 6 * K.card) := by
    rw [delta R sub]
    unfold f
    rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_degIn]
    push_cast; ring
  have hh' := sum_le_sum hle
  rw [hh,sum_const,nsmul_eq_mul] at hh'
  have hq := hp.2 u hu
  have ht := card_sdiff_add_card_eq_card sub
  have h₁ := (lower R (S \ K)).2.1
  have h₂ := (lower R (S \ K)).2.2.1
  have he : K.card = 8 ∧ S.card ≤ 10 := by
    unfold m at hh'
    have hkl : 4 ≤ K.card := by omega
    have hku : K.card ≤ 8 := by omega
    interval_cases K.card <;> norm_num at hh' <;> omega
  refine ⟨he.1,he.2,?_⟩
  intro r hr s ht' ne
  by_contra hn
  let H := K.filter fun i => q R S i = 7
  have hsub : H ⊆ K := filter_subset _ _
  have hr' : r ∈ H := mem_filter.mpr ⟨hr,(bad _ hr _ ht' ne hn).1⟩
  have hs' : s ∈ H := mem_filter.mpr ⟨ht',(bad _ ht' _ hr ne.symm (mt Adj.symm hn)).1⟩
  have hlow : 2 ≤ H.card := one_lt_card.mpr ⟨r,hr',s,hs',ne⟩
  have hhigh : H.card ≤ 7 := by
    have : u ∉ H := by simp [H,show q R S u = 3 by omega]
    have := card_lt_card (show H ⊂ K from ⟨hsub,fun h => this (h (mem_insert_self _ _))⟩)
    omega
  have hc' := card_sdiff_add_card_eq_card hsub
  have he' : m = 13 := by unfold m; omega
  have hsum := sum_le_sum (s := K \ H) (fun i hi => hle i (mem_sdiff.mp hi).1)
  rw [sum_const,nsmul_eq_mul,he'] at hsum
  have hsum' : ∑ _ ∈ H, (22 - (H.card : ℤ)) ≤ ∑ i ∈ H, f i := by
    apply sum_le_sum
    intro i hi
    have hmem : K \ H ⊆ K.filter (R.F.Adj i) := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      refine mem_filter.mpr ⟨hj,?_⟩
      by_contra h
      exact hj' (mem_filter.mpr ⟨hj,(bad _ hj _ (hsub hi) (fun e => hj' (e.symm ▸ hi))
        (mt Adj.symm h)).1⟩)
    have := card_le_card hmem
    rw [← degIn_card] at this
    have := (mem_filter.mp hi).2
    unfold f; omega
  rw [sum_const,nsmul_eq_mul] at hsum'
  rw [← sum_sdiff hsub,he.1] at hh
  have := (lower R (S \ K)).1 (card_pos.mp (by omega))
  interval_cases H.card <;> norm_num at hsum' hh <;> omega

private lemma edge_light (hc : 9 ≤ R.fVerts.card) (hh : R.H ≤ 14)
    (hq : ∀ w, R.charge w ≤ 7) (hu : 5 ≤ R.cUnits.card)
    (u v : R.FVert) (cu : R.IsCUnit u) (cv : R.IsCUnit v) (ha : R.F.Adj u v) :
    R.charge u ≤ 2 := by
  classical
  by_contra! hn
  have hq' (i) : q R univ i = R.charge i := by rw [q,degIn_univ]; omega
  have hs : 9 ≤ (univ : Finset R.FVert).card := by rwa [size]
  have hp : Small R univ := ⟨by rwa [total],fun i _ => by rw [hq']; exact hq i⟩
  have neg : 3 ≤ q R univ u := by rwa [hq']
  have h := heavy_side R hs hp (mem_univ _) (mem_univ _) cu cv ha neg
  let T := insert u (univ.filter (R.F.Adj u))
  let K := insert u (side R univ {u,v} u)
  have hk : K.card = 8 := h.1
  have hT : T.card = 9 := by
    have he : T = insert v K := by
      ext i
      simp only [K,T,side,mem_insert,mem_sdiff,mem_univ,true_and,mem_filter,mem_singleton]
      grind
    rw [he,card_insert_of_notMem, hk]
    simp [K,side,ha.ne']
  have hcl : R.F.IsClique (T : Set R.FVert) := by
    intro a ha' b hb' ne
    have hh : ¬ R.cUnits ⊆ (univ \ T) ∪ {u,a,b} := by
      intro e
      have he := (card_le_card e).trans (card_union_le _ _)
      rw [card_sdiff_of_subset (subset_univ _),hT] at he
      have h₀ := card_insert_le u ({a,b} : Finset R.FVert)
      rw [card_pair ne] at h₀
      have h₁ := h.2.1
      omega
    obtain ⟨w,hw,hw'⟩ := not_subset.mp hh
    simp only [mem_union,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or,not_not] at hw'
    have huw := (mem_filter.mp ((mem_insert.mp hw'.1).resolve_left hw'.2.1)).2
    have cw : R.IsCUnit w := (mem_filter.mp hw).2
    have sub (i) (hi : i ∈ T) (e : w ≠ i) : i ∈ insert u (side R univ {u,w} u) := by
      rcases mem_insert.mp hi with rfl|g
      · exact mem_insert_self _ _
      have := (mem_filter.mp g).2
      simp [side,this.ne',this,e.symm]
    exact (heavy_side R hs hp (mem_univ _) (mem_univ _) cu cw huw neg).2.2
      (sub a ha' hw'.2.2.1) (sub b hb' hw'.2.2.2) ne
  have bound := not_isBiplanar_completeGraph_nine.2.2 R.F
    (UnitRoot.bip_ind M.Y (UnitRoot.bip_ind D M.isBiplanar_D _) _) T hcl
  omega

end Fourteen

private lemma missing_edges (M : LoadedMinFailure D) (S : Finset M.Vert) :
    inducedEdges M.Y S + S.card ≤ S.card.choose 2 + 8 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hc : M.Y.IsClique (S : Set M.Vert)
    · rw [UnitRoot.clique_edges _ _ hc]; have := UnitRoot.clique_bound M S hc; omega
    change ¬ (∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → i ≠ j → M.Y.Adj i j) at hc
    push Not at hc
    obtain ⟨i,hi,j,hj,ne,hn⟩ := hc
    let T := S.erase i
    have hT := ih T (erase_ssubset hi)
    have hcard : S.card = T.card + 1 := (card_erase_add_one hi).symm
    have hlt : degIn M.Y T i < T.card := by
      rw [UnitRoot.degIn_sum,← card_filter]
      exact card_lt_card ⟨filter_subset _ _,fun sub =>
        hn (mem_filter.mp (sub (mem_erase.mpr ⟨ne.symm,hj⟩))).2⟩
    have h := UnitRoot.edge_add M.Y {i} T (by simp [T])
    have h0 := UnitRoot.edge_le M.Y {i}
    norm_num at h0
    rw [show {i} ∪ T = S by simp [T,hi],sum_singleton] at h
    rw [hcard,Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
    omega

include C in
private lemma isolated_size {x : M.Vert} (hx : M.IsIsolatedUnit x) (hp : M.load x ≤ 2) :
    12 ≤ M.verts.card := by
  classical
  have hN := UnitRoot.unit_deg M hx.1
  have hdis : Disjoint M.units (M.Y.neighborFinset x) := by
    apply Finset.disjoint_left.mpr
    exact fun w hw h => hx.2 w (mem_filter.mp hw).2 ((mem_neighborFinset _ _ _).mp h)
  have hu := card_le_univ (M.units ∪ M.Y.neighborFinset x)
  rw [card_union_of_disjoint hdis,UnitRoot.size_eq] at hu
  have hbudget : 0 ≤ C.centerBudget := by
    apply sum_nonneg
    intro z hz
    have h : 3 ≤ M.demand z := (mem_filter.mp hz).2
    omega
  have h := C.units_count (fun y =>
    (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 y).1)
  have := C.sigma_count
  have := UnitRoot.upper M
  have he := missing_edges M univ
  rw [Fourteen.edges_univ,card_univ,UnitRoot.size_eq] at he
  by_contra! hn
  rcases (show M.verts.card = 10 ∨ M.verts.card = 11 by omega) with e|e <;>
    rw [e] at he <;> norm_num only [Nat.choose] at he <;> omega

private lemma marked_edge {x a b r s : M.Vert} (he : C.Eligible x)
    (hx : M.IsIsolatedUnit x) (hp : M.load x = 2)
    (hm : ∀ w, M.Y.Adj x w → M.load x ≤ M.load w)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (ab : M.Y.Adj a b) (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (ne : r ≠ s) (ar : M.Y.Adj a r) (br : b ≠ r) (as' : a ≠ s) (bs : b ≠ s) :
    M.Y.Adj r s := by
  classical
  by_contra hn
  have h₁ := hm _ xr
  have h₂ := hm _ xs
  obtain ⟨R,hc,lo,hi,hv,hq,hd⟩ :=
    Deletion.marked_neighbors M hx.1 xr xs ne hn (by omega)
  have := C.isolated_size hx hp.le
  let A : R.FVert := ⟨a,(hv _).mpr ⟨xa.ne',ar.ne,as'⟩⟩
  let B : R.FVert := ⟨b,(hv _).mpr ⟨xb.ne',br,bs⟩⟩
  have cu (i : R.FVert) (d : M.IsDoubleVert i.val) (h : M.Y.Adj x i.val) : R.IsCUnit i := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [show M.demand i.val = 2 from d,h.symm]
  have hq' (i) : R.charge i ≤ 7 := by
    have := UnitRoot.five M i.val
    rw [hq,UnitRoot.degIn_sum,sum_pair ne]
    split_ifs <;> omega
  have hc' : 5 ≤ R.cUnits.card := by
    let T := M.centers.filter (M.Y.Adj x)
    let U := R.cUnits.image Subtype.val
    have sub : M.Y.neighborFinset x ⊆ T ∪ {r,s} ∪ U := by
      intro i hi
      rw [mem_neighborFinset] at hi
      by_cases ht : M.IsCenterVert i
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,hi⟩))
      by_cases hg : i ∈ ({r,s} : Finset M.Vert)
      · exact mem_union_left _ (mem_union_right _ hg)
      have hh : M.IsDoubleVert i := by
        have hp' := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i).1
        have hy : ¬ M.IsUnitVert i := fun e => hx.2 _ e hi
        unfold LoadedMinFailure.IsCenterVert at ht
        unfold LoadedMinFailure.IsUnitVert at hy
        unfold LoadedMinFailure.IsDoubleVert
        omega
      simp only [mem_insert,mem_singleton,not_or] at hg
      let w : R.FVert := ⟨i,(hv _).mpr ⟨hi.ne',hg⟩⟩
      exact mem_union_right _ (mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,cu w hh hi⟩,rfl⟩)
    have hcard := (card_le_card sub).trans (card_union_le _ _)
    have hbound := card_union_le T ({r,s} : Finset M.Vert)
    rw [card_pair ne] at hbound
    have : U.card ≤ R.cUnits.card := card_image_le
    have : T.card ≤ 2 := he.2.2.2.2
    have := UnitRoot.unit_deg M hx.1
    omega
  have hle := Fourteen.edge_light R (by omega) (by omega) hq' hc' A B (cu A da xa) (cu B db xb) ab
  rw [hq,UnitRoot.degIn_sum,sum_pair ne] at hle
  have := hm _ xa
  simp [A,ar] at hle
  omega

private lemma matching_from_marks {x : M.Vert} (he : C.Eligible x)
    (N : Finset M.Vert) (hn : N.card = 9)
    (spec : ∀ w ∈ N, M.Y.Adj x w ∧ ¬ M.IsUnitVert w)
    (mem : ∀ w, M.Y.Adj x w → M.IsDoubleVert w → w ∈ N)
    (mark : ∀ a b r s, M.Y.Adj x a → M.Y.Adj x b → M.IsDoubleVert a → M.IsDoubleVert b →
      M.Y.Adj a b → r ∈ N → s ∈ N → r ≠ s → M.Y.Adj a r → b ≠ r → a ≠ s → b ≠ s →
      M.Y.Adj r s) : MatchedDoubles M x := by
  classical
  intro b a c xb xa xc db da dc ba bc
  by_contra ne
  let T := (N.erase c).erase a
  have ht : T.card = 7 := by
    rw [show T = (N.erase c).erase a from rfl,card_erase_of_mem (by simp [ne,mem a xa da]),
      card_erase_of_mem (by simp [mem c xc dc]),hn]
  have had (d) (hd : d ∈ T) : M.Y.Adj a d := by
    obtain ⟨had,hd⟩ := mem_erase.mp hd
    obtain ⟨hcd,hd⟩ := mem_erase.mp hd
    by_cases h : d = b
    · exact h.symm ▸ ba.symm
    exact mark _ _ _ _ xb xc db dc bc (mem a xa da) hd
      had.symm ba (Ne.symm ne) (Ne.symm h) hcd.symm
  have cl : M.Y.IsClique (T : Set M.Vert) := by
    intro r hr s hs hrs
    let A := M.centers.filter (M.Y.Adj x)
    have hh : ¬ T ⊆ A ∪ {r,s} := by
      intro h
      have h' := (card_le_card h).trans (card_union_le _ _)
      rw [card_pair hrs] at h'
      have : A.card ≤ 2 := he.2.2.2.2
      omega
    obtain ⟨d,hd,hd'⟩ := not_subset.mp hh
    simp only [mem_union,mem_insert,mem_singleton,not_or] at hd'
    have sub : T ⊆ N := (erase_subset _ _).trans (erase_subset _ _)
    have xd := (spec _ (sub hd)).1
    have dd : M.IsDoubleVert d := by
      have h₁ : ¬ M.IsCenterVert d := fun e => hd'.1
        (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,xd⟩)
      have h₂ : ¬ M.IsUnitVert d := (spec _ (sub hd)).2
      have h₃ := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 d).1
      unfold LoadedMinFailure.IsCenterVert at h₁
      unfold LoadedMinFailure.IsUnitVert at h₂
      unfold LoadedMinFailure.IsDoubleVert
      omega
    exact mark _ _ _ _ xa xd da dd (had d hd)
      (sub hr) (sub hs)
      hrs (had _ hr) hd'.2.1 (had _ hs).ne hd'.2.2
  have hc : M.Y.IsClique (↑(insert x (insert a T)) : Set M.Vert) := by
    rw [coe_insert,coe_insert,isClique_insert,isClique_insert]
    refine ⟨⟨cl,fun _ hv _ => had _ hv⟩,?_⟩
    intro w hw _
    rcases hw with rfl|hw
    · exact xa
    exact (spec _ (mem_erase.mp (mem_erase.mp hw).2).2).1
  have h := UnitRoot.clique_bound M _ hc
  rw [card_insert_of_notMem (by simp [T,xa.ne,show x ∉ N from fun h => (spec x h).1.ne rfl]),card_insert_of_notMem (by simp [T]),ht] at h
  omega

private lemma local_two_matching {x : M.Vert} (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hp : M.load x = 2) (hm : ∀ w, M.Y.Adj x w → M.load x ≤ M.load w) :
    MatchedDoubles M x := by
  classical
  apply C.matching_from_marks he (M.Y.neighborFinset x)
  · have := UnitRoot.unit_deg M hx.1; omega
  · intro w hw
    rw [mem_neighborFinset] at hw
    exact ⟨hw,fun h => hx.2 w h hw⟩
  · intro w hw _; simpa using hw
  · intro a b r s xa xb da db ab hr hs
    rw [mem_neighborFinset] at hr hs
    exact C.marked_edge he hx hp hm xa xb da db ab hr hs

namespace Deletion
open UnitRoot

private lemma release_one {B : Type*} [Fintype B] (G : SimpleGraph B) (a : B → ℕ)
    (hf : GraphCapFails G a) (u : B) (hdeg : deg G u ≤ a u) :
    let A : Finset B := {u}
    let W := (A : Set B)ᶜ
    ¬ GraphCapSurvivesInt (G.induce W) (fun i => (a i.val : ℤ)) := by
  classical
  intro A W hs
  have ht : GraphCapSurvivesInt G (fun v => (a v : ℤ)) := (reciprocal_reversal_and_cut_gluing G).2.1 (fun v => (a v : ℤ)) A (by convert! hs using 1)
    (Or.inr (by
      refine ⟨singleton_nonempty _,fun ω => ⟨0,?_,?_⟩⟩
      · have h : IsEmpty (G.induce (A : Set B)).edgeSet := by
          constructor
          intro e
          let d := ω.chooseDart e
          exact d.adj.ne (Subtype.ext ((mem_singleton.mp d.fst.property).trans
            (mem_singleton.mp d.snd.property).symm))
        simp [graphPolynomial]
      · intro v
        have he : v.val = u := mem_singleton.mp v.property
        rw [he]
        change (deg G u : ℤ) - ↑(a u) ≤ 0
        omega))
  obtain ⟨t,ht,hn⟩ := ht.2 (Fourteen.orient _)
  exact hn (hf _ _ (fun v => Int.ofNat_le.mp (ht v)))

private lemma release_in {A : Type*} [Fintype A] [DecidableEq A] (J : SimpleGraph A)
    {S : Finset A} {q : A → ℕ}
    (hf : GraphCapFails (J.induce (S : Set A)) (fun i => 10 - q i.val))
    {x : A} (hx : x ∈ S) (hdeg : degIn J S x + q x ≤ 10) :
    GraphCapFails (J.induce (↑(S.erase x) : Set A)) (fun i => 10 - q i.val) := by
  classical
  let G := J.induce (S : Set A)
  let u : ↥S := ⟨x,hx⟩
  let A₀ : Finset ↥S := {u}
  let W := (A₀ : Set ↥S)ᶜ
  let a (v : ↥S) := 10 - q v.val
  have he (v : ↥S) : v ∈ W ↔ v.val ≠ x := by
    simp only [W,A₀,Set.mem_compl_iff,mem_coe,mem_singleton]
    exact not_congr Subtype.ext_iff
  let e : G.induce W ≃g J.induce (↑(S.erase x) : Set A) :=
    { Equiv.ofBijective (fun i : W => (⟨i.val.val,mem_erase.mpr
        ⟨(he i.val).mp i.property,i.val.property⟩⟩ : ↥(S.erase x))) ⟨
          fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : ↥(S.erase x) => t.val) h)),
          fun v => ⟨⟨⟨v.val,(mem_erase.mp v.property).2⟩,
            (he _).mpr (mem_erase.mp v.property).1⟩,rfl⟩⟩ with map_rel_iff' := Iff.rfl }
  by_contra hn
  have hs : GraphCapSurvivesInt (G.induce W) (fun i => (a i.val : ℤ)) := by
    apply survive_of_not_fail
    intro hh
    apply hn
    apply fail_iso e.symm hh
    intro v
    exact congrArg (fun t : ↥(S.erase x) => 10 - q t.val) (e.apply_symm_apply v)
  have hd : deg G u ≤ a u := by
    rw [show deg G u = degIn J S x from deg_ind J S u]
    change degIn J S x ≤ 10 - q x
    omega
  exact release_one G a hf u hd (by convert! hs using 1)

private lemma release (M : LoadedMinFailure D) {S : Finset M.Vert} {q : M.Vert → ℕ}
    (hf : failsOn M S q) {x : M.Vert} (hx : x ∈ S) (hdeg : degIn M.Y S x + q x ≤ 10) :
    failsOn M (S.erase x) q := by
  exact release_in M.Y (q := q) hf hx hdeg

private lemma mates (M : LoadedMinFailure D) {x y r s : M.Vert}
    (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (yr : y ≠ r) (ys : y ≠ s)
    (ne : r ≠ s) (hn : ¬ M.Y.Adj r s) :
    ∃ R : ProperChargedRestriction M, R.fVerts.card + 4 = M.verts.card ∧ 12 ≤ R.H ∧
      R.H ≤ 14 - (M.load r : ℤ) - M.load s ∧
      (∀ v, v ∈ R.fVerts ↔ v ≠ x ∧ v ≠ y ∧ v ≠ r ∧ v ≠ s) ∧
      (∀ v : R.FVert, R.charge v = M.load v.val + degIn M.Y {r,s} v.val) ∧
      ∀ v : R.FVert, R.cDemand v = M.demand v.val - degIn M.Y {x,y} v.val := by
  classical
  have dx : M.demand x = 1 := hx
  have dy : M.demand y = 1 := hy
  have hd : degIn M.Y univ x + M.load x = 11 := by
    rw [deg_univ]; unfold LoadedMinFailure.demand at dx; omega
  have hf := two_marks M (start M) (fun v => (five M v).trans (by decide))
    (mem_univ _) (mem_univ _) hd (mem_univ _) xr xs ne hn
    (by have := five M r; have := five M s; omega)
  let T := (((univ : Finset M.Vert).erase x).erase r).erase s
  let S := T.erase y
  have he : boost M (boost M M.load r) s = fun v => M.load v + degIn M.Y {r,s} v := by
    funext v
    simp only [boost,degIn_sum,sum_pair ne,add_assoc]
  rw [he] at hf
  have hSB : Disjoint S {r,s} := by simp [S,T,disjoint_insert_right]
  have hSU : Disjoint (S ∪ {r,s}) {x,y} := by simp [S,T,disjoint_insert_right,xr.ne,xs.ne,yr,ys]
  have hall : S ∪ {r,s} ∪ {x,y} = univ := by ext; simp [S,T]; tauto
  have hpot : M.potential {x,y} = 9 := by
    have h := handshake_in M.Y {x,y}
    simp only [sum_pair xy.ne,degIn_sum] at h
    simp [xy,xy.symm] at h
    simp [LoadedMinFailure.potential,xy.ne,dx,dy]; omega
  have hB : ({r,s} : Finset M.Vert).card = 2 := card_pair ne
  have hU : ({x,y} : Finset M.Vert).card = 2 := card_pair xy.ne
  have hg := release M hf (show y ∈ T by simp [T,yr,ys,xy.ne']) (by
    have h : T ∪ {r,s} ∪ {x} = univ := by ext; simp [T]; tauto
    have ht : Disjoint T {r,s} := by simp [T,disjoint_insert_right]
    have htx : Disjoint (T ∪ {r,s}) {x} := by simp [T,xr.ne,xs.ne]
    have hu := deg_univ M.Y y
    rw [← h] at hu
    simp only [degIn_sum,sum_union htx,sum_union ht,sum_singleton,xy.symm,↓reduceIte] at hu
    unfold LoadedMinFailure.demand at dy
    change degIn M.Y T y + (M.load y + degIn M.Y {r,s} y) ≤ 10
    rw [degIn_sum,degIn_sum]
    omega)
  obtain ⟨R,e,lo,hi,hq,hc⟩ := marked_core M S {r,s} {x,y} (by omega) hB.le (by omega)
    (by omega) (3 - (M.load r : ℤ) - M.load s)
    (by rw [sum_pair ne]; omega) hSB hSU hall hg
  refine ⟨R,?_,lo,by omega,?_,hq,hc⟩
  · rw [e]
    have h := congrArg Finset.card hall
    rw [card_union_of_disjoint hSU,card_union_of_disjoint hSB,hU,hB,card_univ,size_eq] at h
    omega
  · intro v
    rw [e]; simp [S,T]; tauto

end Deletion

private lemma mate_misses {x y : M.Vert} (hx : M.IsUnitVert x) (hy : M.IsUnitVert y)
    (xy : M.Y.Adj x y) {w : M.Vert} (dw : M.IsDoubleVert w) (xw : M.Y.Adj x w) :
    ¬ M.Y.Adj y w := by
  classical
  intro yw
  let N := (M.Y.neighborFinset x).erase y
  let K := N.erase w
  have hs (v) (h : v ∈ K) : M.Y.Adj x v ∧ y ≠ v ∧ w ≠ v := by
    simp only [K,N,mem_erase,mem_neighborFinset] at h
    exact ⟨h.2.2,h.2.1.symm,h.1.symm⟩
  have hcl : M.Y.IsClique (↑(insert x K) : Set M.Vert) := by
    rw [coe_insert,isClique_insert]
    refine ⟨?_, fun v hv _ => (hs v hv).1⟩
    intro r hr s ht ne
    obtain ⟨xr,yr,wr⟩ := hs r hr
    obtain ⟨xs,ys,ws⟩ := hs s ht
    by_contra hn
    obtain ⟨R,_,_,_,hv,_,hd⟩ := Deletion.mates M hx hy xy xr xs yr ys ne hn
    let W : R.FVert := ⟨w,(hv w).mpr ⟨xw.ne',yw.ne',wr,ws⟩⟩
    have h : 1 ≤ R.cDemand W := R.pos_demands W
    rw [hd,UnitRoot.degIn_sum,sum_pair xy.ne] at h
    simp [W,xw.symm,yw.symm,show M.demand w = 2 from dw] at h
  have ht := UnitRoot.clique_bound M _ hcl
  have hu := UnitRoot.unit_deg M hx
  have hl := UnitRoot.light_end M hx hy xy
  unfold K N at ht
  rw [card_insert_of_notMem (by simp),card_erase_of_mem (by simp [yw.ne',xw]),
    card_erase_of_mem (by simp [xy])] at ht
  omega

private lemma matching_order {x : M.Vert} (hx : M.IsUnitVert x)
    (hm : MatchedDoubles M x) :
    let t := (M.centers.filter ((C.layerGraph ℓ).Adj x)).card
    deg (C.layerGraph ℓ) x ≤ 3 * t + 2 * C.fLayer ℓ x := by
  classical
  intro t
  let S := C.dartsAt ℓ x
  let c := fun d : (C.tri ℓ).graph.Dart => C.original ℓ d ∧ M.IsCenterVert d.snd
  let g := fun d => C.IsWhollyOriginalDart ℓ d
  let u := fun d => if c d then 1 else 0
  let v := fun d => if C.original ℓ d then 1 else 0
  have ho (d) (hd : d ∈ S) (h : C.original ℓ d) : (C.layerGraph ℓ).Adj x d.snd := by
    rw [← (C.at_iff ℓ _ _).mp hd]; exact h
  have hw (d) (hd : d ∈ S) (h : C.original ℓ d) (hn : ¬ c d) (hy : ¬ M.IsUnitVert d.snd) : M.IsDoubleVert d.snd := by
    have ht : ¬ M.IsCenterVert d.snd := fun e => hn ⟨h,e⟩
    have hp := (((loaded_minimum_properties _ M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 d.snd).1
    unfold LoadedMinFailure.IsCenterVert at ht
    unfold LoadedMinFailure.IsUnitVert at hy
    unfold LoadedMinFailure.IsDoubleVert
    omega
  have hu : ∑ d ∈ S, u d = t := by
    unfold u t
    rw [← card_filter]
    apply card_bij (fun d _ => d.snd)
    · intro d hd
      obtain ⟨hd,ho',hz⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,ho _ hd ho'⟩
    · intro d hd e hg eq
      exact Dart.ext _ _ (Prod.ext (((C.at_iff ℓ _ _).mp (mem_filter.mp hd).1).trans
        ((C.at_iff ℓ _ _).mp (mem_filter.mp hg).1).symm) eq)
    · intro z hz
      obtain ⟨hz,ha⟩ := mem_filter.mp hz
      exact ⟨⟨(x,z),C.layer_le_tri ℓ ha⟩,mem_filter.mpr
        ⟨(C.at_iff ℓ _ _).mpr rfl,ha,(mem_filter.mp hz).2⟩,rfl⟩
  have hv : ∑ d ∈ S, v d = deg (C.layerGraph ℓ) x := C.orig_count ℓ x
  let B := fun (k : Bool) => S.filter fun d =>
    C.original ℓ d ∧ ¬ g (if k then C.nextSpoke ℓ d else d)
  have hh (k) : ∑ d ∈ S, (if d ∈ B k then 1 else 0) = C.fLayer ℓ x := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
    exact C.broken_card ℓ x k
  have hle (d) (hd : d ∈ S) : v d ≤ u d + u (C.prevSpoke ℓ d) + u (C.nextSpoke ℓ d) +
      (if d ∈ B false then 1 else 0) + (if d ∈ B true then 1 else 0) := by
    by_cases od : C.original ℓ d
    · by_cases hg : g d
      · by_cases hg' : g (C.nextSpoke ℓ d)
        · have hc : c d ∨ c (C.prevSpoke ℓ d) ∨ c (C.nextSpoke ℓ d) := by
            by_contra! h
            have hp : C.prevSpoke ℓ d ∈ S :=
              (C.at_iff ℓ _ _).mpr ((C.prev_src ℓ d).trans ((C.at_iff ℓ _ _).mp hd))
            have ht : C.nextSpoke ℓ d ∈ S :=
              (C.at_iff ℓ _ _).mpr ((C.next_src ℓ d).trans ((C.at_iff ℓ _ _).mp hd))
            have op := ((C.good_iff ℓ _).mp hg).2.2
            have ot := (C.corner_adj ℓ hg').1
            rw [prev_next] at ot
            have dx := C.layer_le ℓ (ho _ hd od)
            have px := C.layer_le ℓ (ho _ hp op)
            have tx := C.layer_le ℓ (ho _ ht hg'.1)
            have dp := (C.corner_adj ℓ hg).1
            have nd : ¬ M.IsUnitVert d.snd := by
              intro du
              have np : ¬ M.IsUnitVert (C.prevSpoke ℓ d).snd :=
                fun e => dp.ne (mate_unique hx du e dx px)
              exact mate_misses hx du dx (hw _ hp op h.2.1 np) px dp
            have dd := hw _ hd od h.1 nd
            have he := hm _ _ _ (C.layer_le ℓ (ho _ hd od)) (C.layer_le ℓ (ho _ hp op))
              (C.layer_le ℓ (ho _ ht hg'.1)) dd
              (hw _ hp op h.2.1 (fun e => mate_misses hx e px dd dx dp.symm))
              (hw _ ht hg'.1 h.2.2 (fun e => mate_misses hx e tx dd dx ot)) dp ot.symm
            rw [prev_tgt] at he
            exact C.opposite_ne ℓ d he
          unfold v u
          grind
        · have hb : d ∈ B true := mem_filter.mpr ⟨hd,od,hg'⟩
          simp [v,hb,od]
      · have hb : d ∈ B false := mem_filter.mpr ⟨hd,od,hg⟩
        simp [v,hb,od]; omega
    · simp [v,od]
  have := sum_le_sum hle
  rw [hv,sum_add_distrib,hh,sum_add_distrib,hh,sum_add_distrib,C.sum_next ℓ x u,
    sum_add_distrib,C.sum_prev ℓ x u,hu] at this
  omega

private lemma matched_load {x : M.Vert} (he : C.Eligible x) (hx : M.IsUnitVert x)
    (hm : MatchedDoubles M x) : 3 ≤ M.load x := by
  classical
  have h₀ := C.matching_order 0 hx hm
  have h₁ := C.matching_order 1 hx hm
  let T (i) := M.centers.filter ((C.layerGraph i).Adj x)
  have ht : (T 0).card + (T 1).card ≤ 2 := by
    have hd : Disjoint (T 0) (T 1) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact SimpleGraph.disjoint_left.mp C.layers_disjoint x z (mem_filter.mp hz).2 (mem_filter.mp hz').2
    rw [← card_union_of_disjoint hd]
    refine (card_le_card ?_).trans he.2.2.2.2
    intro w hw
    rcases mem_union.mp hw with hw|hw
    · exact mem_filter.mpr ⟨(mem_filter.mp hw).1,C.layer_le 0 (mem_filter.mp hw).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hw).1,C.layer_le 1 (mem_filter.mp hw).2⟩
  have hu := UnitRoot.unit_deg M hx
  have eq : M.Y.neighborFinset x =
      (C.layerGraph 0).neighborFinset x ∪ (C.layerGraph 1).neighborFinset x := by
    ext w
    simp only [mem_neighborFinset,mem_union,← C.layers_sup,sup_adj]
  rw [eq] at hu
  have hs := card_union_le ((C.layerGraph 0).neighborFinset x) ((C.layerGraph 1).neighborFinset x)
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at h₀ h₁
  have hf := he.2.2.2.1
  unfold deficit f at hf
  unfold T at ht
  omega

private lemma low_load {x : M.Vert} (he : C.Eligible x)
    (hm : M.IsIsolatedUnit x → ∀ r, M.Y.Adj x r → M.load x ≤ M.load r) : M.load x ≤ 1 := by
  have hx : M.IsUnitVert x := (mem_filter.mp he.1).2
  have hle := C.remaining_load he hm
  by_contra! hn
  have hi : M.IsIsolatedUnit x := ⟨hx,fun y hy h => by
    have := UnitRoot.light_end M hx hy h
    omega⟩
  have := C.matched_load he hx (C.local_two_matching he hi (by omega) (hm hi))
  omega



private lemma mate_size {x y : M.Vert} (he : C.Eligible x)
    (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y) :
    18 ≤ M.verts.card := by
  classical
  have sub : M.Y.neighborFinset x ∩ M.Y.neighborFinset y ⊆ M.centers.filter (M.Y.Adj x) := by
    intro w hw
    simp only [mem_inter,mem_neighborFinset] at hw
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hw.1⟩
    have h₁ : ¬ M.IsUnitVert w := fun e => hw.2.ne (mate_unique hx hy e xy hw.1)
    have h₂ : ¬ M.IsDoubleVert w := fun e => mate_misses hx hy xy e hw.1 hw.2
    have h₃ := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 w).1
    unfold LoadedMinFailure.IsUnitVert at h₁
    unfold LoadedMinFailure.IsDoubleVert at h₂
    unfold LoadedMinFailure.IsCenterVert
    omega
  have h := (card_le_card sub).trans he.2.2.2.2
  have := card_union_add_card_inter (M.Y.neighborFinset x) (M.Y.neighborFinset y)
  have hle := card_le_univ (M.Y.neighborFinset x ∪ M.Y.neighborFinset y)
  rw [UnitRoot.size_eq] at hle
  have := UnitRoot.unit_deg M hx
  have := UnitRoot.unit_deg M hy
  have := UnitRoot.light_end M hx hy xy
  have := UnitRoot.light_end M hy hx xy.symm
  omega

private lemma mate_unloaded {x y : M.Vert} (he : C.Eligible x)
    (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y) : M.load x = 0 := by
  classical
  by_contra hn
  have hp := UnitRoot.light_end M hx hy xy
  have hd := UnitRoot.unit_deg M hx
  suffices MatchedDoubles M x by have := C.matched_load he hx this; omega
  apply C.matching_from_marks he ((M.Y.neighborFinset x).erase y)
  · rw [card_erase_of_mem (by simp [xy])]; omega
  · intro w hw
    simp only [mem_erase,mem_neighborFinset] at hw
    exact ⟨hw.2,fun h => hw.1 (mate_unique hx h hy hw.2 xy)⟩
  · intro w hw dw
    simp only [mem_erase,mem_neighborFinset]
    exact ⟨fun e => nonunit dw (e.symm ▸ hy),hw⟩
  · intro a b r s xa xb da db ab hr hs ne ar br as' bs
    simp only [mem_erase,mem_neighborFinset] at hr hs
    by_contra h
    obtain ⟨R,hc,lo,hi,hv,hq,hb⟩ :=
      Deletion.mates M hx hy xy hr.2 hs.2 hr.1.symm hs.1.symm ne h
    have := C.mate_size he hx hy xy
    have := UnitRoot.edge_mono M hx hy xy hr.1 hr.2
    have := UnitRoot.edge_mono M hx hy xy hs.1 hs.2
    let A : R.FVert := ⟨a,(hv _).mpr ⟨xa.ne',fun e => nonunit da (e.symm ▸ hy),ar.ne,as'⟩⟩
    let B : R.FVert := ⟨b,(hv _).mpr ⟨xb.ne',fun e => nonunit db (e.symm ▸ hy),br,bs⟩⟩
    have cu (i : R.FVert) (d : M.IsDoubleVert i.val) (g : M.Y.Adj x i.val) : R.IsCUnit i := by
      unfold ProperChargedRestriction.IsCUnit
      rw [hb,UnitRoot.degIn_sum,sum_pair xy.ne]
      simp [show M.demand i.val = 2 from d,g.symm,mt Adj.symm (mate_misses hx hy xy d g)]
    have hle := (((excess_thirteen_no_unit_k8_and_edge_charge M R (by omega) (by omega)).2
      (by omega)).1 A B (cu A da xa) (cu B db xb) ab).1
    rw [hq,UnitRoot.degIn_sum,sum_pair ne] at hle
    have := UnitRoot.edge_mono M hx hy xy (show a ≠ y from fun e => nonunit da (e.symm ▸ hy)) xa
    simp [A,ar] at hle
    omega

namespace Merge
open Polynomial UnitRoot
section
variable {R : Type*} [CommRing R]

private noncomputable def geometric (s : R) (L : ℕ) :=
  ∑ j ∈ Finset.range (L+1), Polynomial.C (s ^ (L-j)) * X ^ j

private theorem geometric_eval (s : R) (L : ℕ) (hs : s ^ (L+1) = 0) (G : R[X]) :
    (geometric s L * G).coeff L = G.eval s := by
  have he : G.eval s = ∑ i ∈ range (L + 1), G.coeff i * s ^ i := by
    rw [eval_eq_sum_range' (by omega : G.natDegree < G.natDegree + L + 1)]
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro i _ hi
    rw [pow_eq_zero_of_le (show L + 1 ≤ i by simp at hi; omega) hs,mul_zero]
  unfold geometric
  rw [he,← Finset.sum_range_reflect (fun i => G.coeff i * s ^ i),Finset.sum_mul,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_right_comm,coeff_mul_X_pow',show L+1-1-j = L-j by omega,
    ite_eq_left h,coeff_C_mul,mul_comm]

private theorem one_factor {s x : R} {L : ℕ} (hs : s ^ (L+1) = 0) (hx : x ^ (L+1) = 0) :
    (geometric s L).eval x * (x - s) = 0 := by
  have e := geom_sum₂_mul x s (L+1)
  rw [hx,hs,sub_self] at e
  simpa only [geometric,Polynomial.eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    Nat.add_sub_cancel,mul_comm (x ^ _)] using e

private theorem two_factors {s x y : R} {L : ℕ} (hs : s ^ (L+1) = 0)
    (hx : x ^ (L+1) = 0) (hy : y ^ (L+1) = 0) :
    ∃ Q : R[X], geometric s L * Polynomial.C ((x - s) * (y - s) * (y - x)) =
      (X - Polynomial.C x) * (X - Polynomial.C y) * Polynomial.C ((x - s) * (y - s) * (y - x)) * Q := by
  obtain ⟨P,hP⟩ := (dvd_iff_isRoot.mpr (show IsRoot
      (geometric s L - Polynomial.C ((geometric s L).eval x)) x by simp [IsRoot.def]))
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr (show IsRoot (P - Polynomial.C (P.eval y)) y by simp [IsRoot.def]))
  have he := congrArg (Polynomial.eval y) hP
  simp only [eval_mul,eval_sub,eval_X,eval_C] at he
  have ha := one_factor hs hx
  have hb := one_factor hs hy
  have hc : P.eval y * ((x - s) * (y - s) * (y - x)) = 0 := by
    rw [← mul_assoc,mul_comm _ (y - x),← mul_assoc,← he]
    calc
      _ = (geometric s L).eval y * (y - s) * (x - s) -
          (geometric s L).eval x * (x - s) * (y - s) := by ring
      _ = _ := by rw [hb,ha]; ring
  have hd : (geometric s L).eval x * ((x - s) * (y - s) * (y - x)) = 0 := by
    rw [← mul_assoc,← mul_assoc,ha,zero_mul,zero_mul]
  refine ⟨Q,?_⟩
  rw [sub_eq_iff_eq_add.mp hP, sub_eq_iff_eq_add.mp hQ]
  have hc' := congrArg Polynomial.C hc
  have hd' := congrArg Polynomial.C hd
  rw [_root_.map_mul,_root_.map_zero] at hc' hd'
  rw [add_mul,hd',mul_assoc,add_mul,hc']; ring

private theorem suppress {s x y : R} {L : ℕ} (hs : s ^ (L+1) = 0)
    (hx : x ^ (L+1) = 0) (hy : y ^ (L+1) = 0) (F : R[X])
    (hV : Polynomial.C ((x - s) * (y - s) * (y - x)) ∣ F)
    (hf : X ^ (L+1) ∣ (X - Polynomial.C x) * (X - Polynomial.C y) * F) : F.eval s = 0 := by
  obtain ⟨H,hH⟩ := hV
  obtain ⟨Q,hQ⟩ := two_factors hs hx hy
  have hd : X ^ (L+1) ∣ geometric s L * F := by
    rw [hH,← mul_assoc,hQ]
    rw [hH] at hf
    -- The product with the kernel retains the Vandermonde factor.
    exact dvd_trans hf (by use Q; ring)
  rw [← geometric_eval s L hs]
  exact X_pow_dvd_iff.mp hd L (by omega)
end
variable {A : Type*} [Fintype A]

private lemma triangle_factor {R : Type*} [CommRing R] {G : SimpleGraph A}
    (ω : EdgeOrientation G) (z : A → R) {x y s : A}
    (xs : G.Adj x s) (ys : G.Adj y s) (yx : G.Adj y x) :
    (z x - z s) * (z y - z s) * (z y - z x) ∣ gval ω z := by
  classical
  let E (a b : A) (h : G.Adj a b) : G.edgeSet := ⟨s(a,b),h⟩
  let p := fun e => z (ω.chooseDart e).fst - z (ω.chooseDart e).snd
  have fac (a b) (h : G.Adj a b) : z a - z b ∣ p (E a b h) := by
    have he : s((ω.chooseDart (E a b h)).fst,(ω.chooseDart (E a b h)).snd) = s(a,b) :=
      ω.edge_eq _
    unfold p
    rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    · rw [a,b]; exact ⟨-1,by ring⟩
  have eq (e f : G.edgeSet) : e = f ↔ e.val = f.val := Subtype.ext_iff
  let S := univ.erase (E y x yx)
  have h₁ : E x s xs ∈ S := by simp [S,eq,E,yx.ne',xs.ne',ys.ne']
  have h₂ : E y s ys ∈ S.erase (E x s xs) := by simp [S,eq,E,yx.ne,xs.ne',ys.ne]
  change _ ∣ ∏ e, p e
  rw [← mul_prod_erase _ p (mem_univ (E y x yx)),mul_comm (p (E y x yx))]
  apply mul_dvd_mul _ (fac _ _ yx)
  rw [← mul_prod_erase _ p h₁,← mul_prod_erase _ p h₂,← mul_assoc]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (fac _ _ xs) (fac _ _ ys)) _

private lemma shifted_product {R : Type*} [CommRing R] {A : Type*}
    (T : Finset A) (z : A → R) (s : R) (n : ℕ) (hs : s ^ (n+1) = 0) :
    s^n * ∏ i ∈ T, (s - z i) = s^n * ∏ i ∈ T, -z i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,← mul_assoc,mul_sub,← pow_succ,hs,zero_sub]
    rw [neg_mul,mul_right_comm,ih]
    ring

private lemma merged_zero [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ) (r : A)
    (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ r)
    (hf : GraphCapFails G a) (ω : EdgeOrientation (G.induce W))
    (s x y : W) (xs : G.Adj x.val s.val) (ys : G.Adj y.val s.val) (yx : G.Adj y.val x.val)
    (rx : G.Adj r x.val) (ry : G.Adj r y.val)
    (ha : ∀ i, a i ≤ 10) (hsum : 10 ≤ a r + a s.val) :
    let I := cappedIdeal (fun i : W => a i.val)
    let z := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
    let T := ((univ.filter (fun i : W => G.Adj r i.val)).erase x).erase y
    (z s ^ a s.val * ∏ i ∈ T, z i) * gval ω z = 0 := by
  classical
  intro I z T
  let N := univ.filter (fun i : W => G.Adj r i.val)
  let P := ∏ i ∈ T, (X - Polynomial.C (z i))
  let F := X ^ (10 - a r) * P * Polynomial.C (gval ω z)
  have hz (i : W) : z i ^ (a i.val + 1) = 0 := by
    unfold z
    rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i,rfl⟩
  have hz' (i) : z i ^ (10+1) = 0 := pow_eq_zero_of_le (Nat.add_le_add_right (ha _) _) (hz i)
  have hd : X ^ (10+1) ∣ (X - Polynomial.C (z x)) * (X - Polynomial.C (z y)) * F := by
    have h := vertex_slice G a r W hw hf ω
    change X ^ (a r + 1) ∣ (∏ i ∈ N, (X - Polynomial.C (z i))) * Polynomial.C (gval ω z) at h
    have hx : x ∈ N := mem_filter.mpr ⟨mem_univ _,rx⟩
    have hy : y ∈ N.erase x := mem_erase.mpr ⟨fun e => yx.ne (congrArg Subtype.val e),mem_filter.mpr ⟨mem_univ _,ry⟩⟩
    rw [← mul_prod_erase _ _ hx,← mul_prod_erase _ _ hy] at h
    have h' := mul_dvd_mul_left (X ^ (10 - a r)) h
    rw [← pow_add,show 10 - a r + (a r + 1) = 10+1 by have := ha r; omega] at h'
    convert h' using 1
    unfold F P T N; ring
  have hV := triangle_factor ω z (s := s) (x := x) (y := y) xs ys yx
  have he := suppress (hz' s) (hz' x) (hz' y) F
    (by
      apply dvd_mul_of_dvd_right
      obtain ⟨b,hb⟩ := hV
      exact ⟨Polynomial.C b, by rw [hb, _root_.map_mul Polynomial.C _ b]⟩) hd
  unfold F P at he
  rw [eval_mul,eval_mul,eval_pow,eval_X,eval_C,Polynomial.eval_prod] at he
  simp only [eval_sub,eval_X,eval_C] at he
  have h := congrArg (fun w => z s ^ (a s.val - (10 - a r)) * w) he
  simp only [mul_zero,← mul_assoc,← pow_add,show a s.val - (10 - a r) + (10 - a r) = a s.val by omega] at h
  rw [shifted_product T z _ _ (hz s),mul_comm (z s ^ _),mul_assoc] at h
  rw [mul_comm (z s ^ _),mul_assoc]
  exact Separation.prod_sign_zero T z _ h

private lemma merged_fail [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ) (r : A)
    (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ r)
    (hf : GraphCapFails G a) (s x y : W)
    (xs : G.Adj x.val s.val) (ys : G.Adj y.val s.val) (yx : G.Adj y.val x.val)
    (rx : G.Adj r x.val) (ry : G.Adj r y.val) (rs : ¬ G.Adj r s.val)
    (ha : ∀ i, a i ≤ 10) (h : ∀ i, a i ≠ 0) (hsum : 10 ≤ a r + a s.val) :
    let T := ((univ.filter (fun i : W => G.Adj r i.val)).erase x).erase y
    let c (i : W) := a i.val - if i ∈ T then 1 else 0
    let B : Finset W := {s}
    ¬ GraphCapSurvivesInt ((G.induce W).induce (B : Set W)ᶜ)
      (fun w => (c w.val : ℤ) - degIn (G.induce W) B w.val) := by
  classical
  intro T c B hsurv
  obtain ⟨ω,α,hα,h0,hne⟩ := specialize (G.induce W) c B inferInstance
    (by simp [B,SimpleGraph.IsIndepSet,Set.Pairwise]) hsurv
  let t : W →₀ ℕ := Finsupp.single s (a s.val) + ∑ i ∈ T, Finsupp.single i 1
  have ht (i : W) : t i = (if s = i then a s.val else 0) + if i ∈ T then 1 else 0 := by
    simp [t,Finsupp.single_apply,eq_comm]
  let b (i : W) := a i.val
  have hzero := merged_zero G a r W hw hf ω s x y xs ys yx rx ry ha hsum
  have hz : MvPolynomial.monomial t (1 : ℚ) * graphPolynomial _ ω ∈ cappedIdeal b := by
    have hm : MvPolynomial.monomial t (1 : ℚ) =
        (MvPolynomial.X s) ^ a s.val * ∏ i ∈ T, MvPolynomial.X i := by
      have hp : MvPolynomial.monomial (∑ i ∈ T, Finsupp.single i 1) (1 : ℚ) =
          ∏ i ∈ T, MvPolynomial.X i := MvPolynomial.monomial_sum_one _ _
      rw [MvPolynomial.X_pow_eq_monomial,← hp,
        MvPolynomial.monomial_mul_monomial,one_mul]
    rw [hm,← Ideal.Quotient.eq_zero_iff_mem]
    simpa only [b,graphPolynomial,gval,_root_.map_mul,_root_.map_pow,
      _root_.map_prod,_root_.map_sub] using hzero
  apply hne
  have hh := (capFails_iff_coeff_zero.2.1 b _).mp hz (t + α) (by
    intro i
    rw [add_apply,ht]
    by_cases hi : s = i
    · subst i
      simp [b,T,rs,h0 s (mem_singleton_self _)]
    have ht' := hα i
    have := h i.val
    unfold c at ht'
    unfold b
    split_ifs at ht' ⊢ <;> omega)
  simpa only [MvPolynomial.coeff_monomial_mul,one_mul] using hh

end Merge

namespace Deletion
open UnitRoot
private noncomputable def omitTwo (M : LoadedMinFailure D) (q : M.Vert → ℕ)
    (r s x y w : M.Vert) :=
  q w + (if M.Y.Adj w r ∧ w ≠ x ∧ w ≠ y then 1 else 0) + (if M.Y.Adj w s then 1 else 0)

private lemma merge_pair (M : LoadedMinFailure D) {S : Finset M.Vert} {q : M.Vert → ℕ}
    (hf : failsOn M S q) (hc : ∀ v, q v ≤ 8) {r s x y : M.Vert}
    (hr : r ∈ S) (hs : s ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (ne : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (yr : M.Y.Adj y r) (ys : M.Y.Adj y s)
    (xy : M.Y.Adj x y) (hl : q r + q s ≤ 10) :
    failsOn M ((S.erase r).erase s) (omitTwo M q r s x y) := by
  classical
  let G := subG M S
  let u : ↥S := ⟨r,hr⟩
  let W := {i : ↥S | i ≠ u}
  let a := fun v : ↥S => 10 - q v.val
  let j : W := ⟨⟨s,hs⟩,fun e => ne.symm (congrArg Subtype.val e)⟩
  let X : W := ⟨⟨x,hx⟩,fun e => xr.ne (congrArg Subtype.val e)⟩
  let Y : W := ⟨⟨y,hy⟩,fun e => yr.ne (congrArg Subtype.val e)⟩
  have h := Merge.merged_fail G a u W (fun _ => Iff.rfl) hf j X Y xs ys xy.symm
    xr.symm yr.symm hn (fun i => Nat.sub_le _ _)
    (fun i => by have := hc i.val; unfold a; omega)
    (by change 10 ≤ 10 - q r + (10 - q s); omega)
  let H := G.induce W
  let B : Finset W := {j}
  let K := (B : Set W)ᶜ
  let T := (S.erase r).erase s
  let f : K → M.Vert := fun v => v.val.val.val
  have ht (v : K) : f v ∈ T := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,v.val.val.property⟩⟩
    · exact fun h => v.property (mem_singleton.mpr (Subtype.ext (Subtype.ext h)))
    · exact fun h => v.val.property (Subtype.ext h)
  let e : H.induce K ≃g subG M T :=
    { Equiv.ofBijective (fun v => (⟨f v,ht v⟩ : ↥T)) ⟨
        fun _ _ e => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun t : ↥T => t.val) e))),
        fun v => by
          obtain ⟨hs',hv⟩ := mem_erase.mp v.property
          obtain ⟨hr',hv⟩ := mem_erase.mp hv
          let w : W := ⟨⟨v.val,hv⟩,fun h => hr' (congrArg Subtype.val h)⟩
          exact ⟨⟨w,fun h => hs' (congrArg (fun w : W => w.val.val) (mem_singleton.mp h))⟩,rfl⟩⟩ with
      map_rel_iff' := Iff.rfl }
  by_contra hbad
  apply h
  let U := ((univ.filter (fun i : W => G.Adj u i.val)).erase X).erase Y
  have eq (w : K) : w.val ∈ U ↔ M.Y.Adj (f w) r ∧ f w ≠ x ∧ f w ≠ y := by
    simp only [U,mem_erase,mem_filter,mem_univ,true_and]
    have e₁ : w.val = X ↔ f w = x := Subtype.ext_iff.trans Subtype.ext_iff
    have e₂ : w.val = Y ↔ f w = y := Subtype.ext_iff.trans Subtype.ext_iff
    simp only [ne_eq,e₁,e₂]
    rw [adj_comm]
    change _ ∧ _ ∧ M.Y.Adj (f w) r ↔ _
    tauto
  have hb : (fun w : K => ((a w.val.val - if w.val ∈ U then 1 else 0 : ℕ) : ℤ) -
      degIn H B w.val) = fun w => ((10 - omitTwo M q r s x y (f w) : ℕ) : ℤ) := by
    funext w
    simp only [eq]
    rw [degIn_sum,show B = {j} from rfl,sum_singleton]
    change (↑(10 - q (f w) - _ : ℕ) : ℤ) - ↑(if M.Y.Adj (f w) s then 1 else 0 : ℕ) = _
    have := hc (f w)
    unfold omitTwo
    split_ifs <;> omega
  change GraphCapSurvivesInt (H.induce K) (fun w : K =>
    ((a w.val.val - if w.val ∈ U then 1 else 0 : ℕ) : ℤ) - degIn H B w.val)
  rw [hb]
  apply survive_of_not_fail
  intro hh
  apply hbad
  apply fail_iso e.symm hh
  intro v
  exact congrArg (fun t : ↥T => 10 - omitTwo M q r s x y t.val) (e.apply_symm_apply v)
end Deletion

namespace Deletion
open UnitRoot

private lemma common (M : LoadedMinFailure D) {x v r s : M.Vert}
    (hx : M.IsUnitVert x) (hv : M.IsDoubleVert v) (xv : M.Y.Adj x v)
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (vr : M.Y.Adj v r) (vs : M.Y.Adj v s)
    (ne : r ≠ s) (hn : ¬ M.Y.Adj r s) :
    ∃ R : ProperChargedRestriction M, R.fVerts.card + 4 = M.verts.card ∧ 12 ≤ R.H ∧
      R.H ≤ 13 - (M.load r : ℤ) - M.load s ∧
      (∀ w, w ∈ R.fVerts ↔ w ≠ x ∧ w ≠ v ∧ w ≠ r ∧ w ≠ s) ∧
      (∀ w : R.FVert, R.charge w = M.load w.val + degIn M.Y {r,s} w.val) ∧
      ∀ w : R.FVert, R.cDemand w = M.demand w.val - degIn M.Y {x,v} w.val := by
  classical
  have dx : M.demand x = 1 := hx
  have dv : M.demand v = 2 := hv
  have hf := merge_pair M (start M) (fun w => (five M w).trans (by decide))
    (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) ne hn xr xs vr vs xv
    (by have := five M r; have := five M s; omega)
  let T := ((univ : Finset M.Vert).erase r).erase s
  let S := (T.erase x).erase v
  let q := omitTwo M M.load r s x v
  have dis : Disjoint T {r,s} := by simp [T,disjoint_insert_right]
  have hdeg (i) (ir : M.Y.Adj i r) (is' : M.Y.Adj i s) :
      degIn M.Y T i + 2 = deg M.Y i := by
    have h : T ∪ {r,s} = univ := by ext; simp [T]; tauto
    rw [← deg_univ,← h,degIn_sum,degIn_sum,sum_union dis,sum_pair ne]
    simp [ir,is']
  have hx' : x ∈ T := by simp [T,xr.ne,xs.ne]
  have hv' : v ∈ T.erase x := by simp [T,vr.ne,vs.ne,xv.ne']
  have gx := release M hf hx' (by
    have := hdeg x xr xs
    unfold LoadedMinFailure.demand at dx
    change degIn M.Y T x + q x ≤ 10
    simp [q,omitTwo,xs]; omega)
  have gv := release M gx hv' (by
    have hh : degIn M.Y (T.erase x) v + 1 = degIn M.Y T v := by
      rw [degIn_sum,degIn_sum]
      simpa only [xv.symm,↓reduceIte] using sum_erase_add T
        (fun w => if M.Y.Adj v w then 1 else 0 : M.Vert → ℕ) hx'
    have := hdeg v vr vs
    unfold LoadedMinFailure.demand at dv
    change degIn M.Y (T.erase x) v + q v ≤ 10
    simp [q,omitTwo,vs]; omega)
  have hg : failsOn M S (fun w => M.load w + degIn M.Y {r,s} w) := by
    have eq : (fun w : ↥S => 10 - (M.load w.val + degIn M.Y {r,s} w.val)) =
        fun w => 10 - q w.val := by
      funext w
      have h := mem_erase.mp w.property
      simp [q,omitTwo,h.1,(mem_erase.mp h.2).1,degIn_sum,sum_pair ne,add_assoc]
    exact (congrArg (GraphCapFails (subG M S)) eq).mpr gv
  have hSB : Disjoint S {r,s} := by simp [S,T,disjoint_insert_right]
  have hSU : Disjoint (S ∪ {r,s}) {x,v} := by simp [S,T,disjoint_insert_right,xr.ne,xs.ne,vr.ne,vs.ne]
  have hall : S ∪ {r,s} ∪ {x,v} = univ := by ext; simp [S,T]; tauto
  have hpot : M.potential {x,v} = 10 := by
    have h := handshake_in M.Y {x,v}
    simp only [sum_pair xv.ne,degIn_sum] at h
    simp [xv,xv.symm] at h
    simp [LoadedMinFailure.potential,xv.ne,dx,dv]; omega
  have hB : ({r,s} : Finset M.Vert).card = 2 := card_pair ne
  have hU : ({x,v} : Finset M.Vert).card = 2 := card_pair xv.ne
  obtain ⟨R,e,lo,hi,hq,hc⟩ := marked_core M S {r,s} {x,v} (by omega) hB.le (by omega)
    (by omega) (2 - (M.load r : ℤ) - M.load s)
    (by rw [sum_pair ne]; omega) hSB hSU hall hg
  refine ⟨R,?_,lo,by omega,?_,hq,hc⟩
  · rw [e]
    have h := congrArg Finset.card hall
    rw [card_union_of_disjoint hSU,card_union_of_disjoint hSB,hU,hB,card_univ,size_eq] at h
    omega
  · intro w
    rw [e]; simp [S,T]; tauto
end Deletion


private lemma common_bound {x v r s : M.Vert}
    (hx : M.IsUnitVert x) (hv : M.IsDoubleVert v) (xv : M.Y.Adj x v)
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (vr : M.Y.Adj v r) (vs : M.Y.Adj v s)
    (ne : r ≠ s) (hn : ¬ M.Y.Adj r s) :
    M.load r + M.load s ≤ 1 ∧ M.IsIsolatedUnit x ∧
      ∀ w, M.IsDoubleVert w → M.Y.Adj x w → M.Y.Adj v w → w = r ∨ w = s := by
  classical
  obtain ⟨R,_,lo,hi,hv',_,hc⟩ := Deletion.common M hx hv xv xr xs vr vs ne hn
  have h (w : M.Vert) (xw : M.Y.Adj x w) (wv : w ≠ v) (wr : w ≠ r) (ws : w ≠ s) :
      2 + (if M.Y.Adj w v then 1 else 0 : ℤ) ≤ M.demand w := by
    let u : R.FVert := ⟨w,(hv' _).mpr ⟨xw.ne',wv,wr,ws⟩⟩
    have hu : 1 ≤ R.cDemand u := R.pos_demands u
    rw [hc,UnitRoot.degIn_sum,sum_pair xv.ne] at hu
    simp [u,xw.symm] at hu
    split <;> rename_i hw <;> simp [hw] at hu <;> omega
  refine ⟨by omega,⟨hx,?_⟩,?_⟩
  · intro y hy xy
    have n := mate_misses hx hy xy hv xv
    have := h y xy (fun e => nonunit hv (e ▸ hy)) (fun e => n (e.symm ▸ vr.symm))
      (fun e => n (e.symm ▸ vs.symm))
    rw [ite_eq_right n,show M.demand y = 1 from hy] at this
    omega
  · intro w hw xw vw
    by_contra! hn'
    have := h w xw vw.ne' hn'.1 hn'.2
    rw [ite_eq_left vw.symm,show M.demand w = 2 from hw] at this
    omega

private def CliqueLinks (M : LoadedMinFailure D) (x : M.Vert) : Prop :=
  ∀ v r s, M.IsDoubleVert v → M.Y.Adj x v → M.Y.Adj x r → M.Y.Adj x s →
    M.Y.Adj v r → M.Y.Adj v s → r ≠ s → M.Y.Adj r s

private lemma clique_links {x : M.Vert} (hx : M.IsUnitVert x)
    (hm : M.IsIsolatedUnit x → ∀ r, M.Y.Adj x r → M.load x ≤ M.load r)
    (hn : ¬ (M.IsIsolatedUnit x ∧ M.load x = 0)) : CliqueLinks M x := by
  intro v r s hv xv xr xs vr vs ne
  by_contra h
  obtain ⟨hl,hi,_⟩ := common_bound hx hv xv xr xs vr vs ne h
  exact hn ⟨hi,by have := hm hi r xr; have := hm hi s xs; omega⟩

-- A triangle in the double neighborhood has uniform contacts throughout
-- the neighborhood of the unit, including at both active centers.
private lemma triangle_contacts {x a b c z : M.Vert} (hx : M.IsUnitVert x)
    (ha : M.IsDoubleVert a) (hc : M.IsDoubleVert c)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (xc : M.Y.Adj x c)
    (ab : M.Y.Adj a b) (ac : M.Y.Adj a c) (bc : M.Y.Adj b c)
    (xz : M.Y.Adj x z) (az : M.Y.Adj a z) (zb : z ≠ b) (zc : z ≠ c) : M.Y.Adj z b := by
  by_contra hn
  exact (common_bound hx ha xa xz xb az ab zb hn).2.2 c hc xc ac |>.elim zc.symm bc.ne'


private def DoubleWedge (M : LoadedMinFailure D) (x a b c : M.Vert) : Prop :=
  M.Y.Adj x a ∧ M.Y.Adj x b ∧ M.Y.Adj x c ∧
    M.IsDoubleVert a ∧ M.IsDoubleVert b ∧ M.IsDoubleVert c ∧
    M.Y.Adj a b ∧ M.Y.Adj a c ∧ b ≠ c

private lemma wedge {x : M.Vert} (he : C.Eligible x) (hx : M.IsUnitVert x)
    (hp : M.load x ≤ 1) : ∃ a b c, DoubleWedge M x a b c := by
  by_contra hn
  have hm : MatchedDoubles M x := by
    intro a b c xa xb xc da db dc ab ac
    exact of_not_not fun e => hn ⟨a,b,c,xa,xb,xc,da,db,dc,ab,ac,e⟩
  have := C.matched_load he hx hm
  omega

private def RigidCases : Prop :=
  ∀ x, C.Eligible x → CliqueLinks M x →
    ((M.load x = 0 ∧ ∃ y, M.IsUnitVert y ∧ M.Y.Adj x y) ∨
     (M.load x = 1 ∧ M.IsIsolatedUnit x ∧ ∀ y, M.Y.Adj x y → 1 ≤ M.load y)) →
    (∃ a b c, DoubleWedge M x a b c ∧ M.Y.Adj b c) → TriangleData M x

private def UnloadedCases : Prop :=
  ∀ x, C.Eligible x → M.IsIsolatedUnit x → M.load x = 0 →
    (∃ a b c, DoubleWedge M x a b c) →
    PathData M x ∨ TriangleData M x ∨
      (¬ Deferred M x → C.deficit x ≤ (univ.filter fun z => ∃ S, C.Six x z S).card)


namespace Fourteen
variable (R : ProperChargedRestriction M)

private lemma restrict_nonpaying {W : Finset R.FVert} {p : R.FVert → ℕ}
    (hQ : ∀ i ∈ W, p i ≤ 9 ∧ p i ≤ q R W i)
    (hn : ∀ U, ¬ PaysDemands (R.F.induce (W : Set R.FVert)) U
      (fun i => (deg (R.F.induce (W : Set R.FVert)) i : ℤ) + p i.val - 10))
    (hp : ∀ i ∈ W, 11 ≤ degIn R.F W i + p i)
    : ∃ (A : ProperChargedRestriction M) (f : R.F.induce (W : Set R.FVert) ≃g A.F),
      (∀ i : W, (f i).val = i.val.val) ∧ A.fVerts.card = W.card ∧
      A.H = (inducedEdges R.F W : ℤ) + (∑ i ∈ W, p i : ℕ) - 6 * (W.card : ℤ) ∧
      (∀ i : W, A.charge (f i) = p i.val) ∧
      ∀ i : W, A.cDemand (f i) = (degIn R.F W i.val : ℤ) + p i.val - 10 := by
  classical
  let e : R.F ↪g M.Y := Embedding.induce _
  let T := W.map e.toEmbedding
  let G := M.Y.induce (T : Set M.Vert)
  let f : R.F.induce (W : Set R.FVert) ≃g G := mapIso e W
  let P (i : T) := p (f.symm i).val
  have hdeg (i : W) : deg G (f i) = degIn R.F W i.val :=
    (Nat.card_congr (f.mapNeighborSet i)).symm.trans (deg_induced R.F W i)
  have hP (i : W) : P (f i) = p i.val := by simp [P]
  have ct : T.card = W.card := card_map _
  have hlt : T.card < M.verts.card := by
    rw [ct]
    exact (card_le_univ W).trans_lt ((Fintype.card_coe _).trans_lt R.proper)
  have h₁ (i : T) : P i ≤ 10 := by
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [hP]; exact (hQ _ j.2).1.trans (by decide)
  have h₂ (i : T) : P i + deg G i ≤ deg D i.val.val := by
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [hP,hdeg]
    have := (hQ _ j.2).2
    have := qeq R W j.val
    have hl : R.charge j.val + deg R.F j.val ≤ deg D (f j).val.val := R.charge_le_deg_loss _
    unfold ProperChargedRestriction.cDemand at *
    omega
  have h₃ (i : T) : 1 ≤ (deg G i : ℤ) + P i - 10 := by
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [hP,hdeg]; have := hp _ j.2; omega
  have h₄ (U : Finset T) : ¬ PaysDemands G U (fun i => (deg G i : ℤ) + P i - 10) := by
    intro h
    apply hn (U.map f.symm.toRelEmbedding.toEmbedding)
    apply map_pay (c := fun i : W => (deg (R.F.induce (W : Set R.FVert)) i : ℤ) + p i.val - 10)
      f.symm.toRelEmbedding
    have eq : (fun i : T => (deg G i : ℤ) + P i - 10) =
        fun i => (deg (R.F.induce (W : Set R.FVert)) (f.symm i) : ℤ) + p (f.symm i).val - 10 := by
      funext i
      obtain ⟨j,rfl⟩ := f.surjective i
      rw [hdeg,hP,f.symm_apply_apply,deg_induced]
    exact (congrArg (PaysDemands G U) eq).mp h
  let A : ProperChargedRestriction M := ⟨T,hlt,P,h₁,h₂,h₃,h₄⟩
  refine ⟨A,f,fun _ => rfl,ct,?_,hP,?_⟩
  · change (inducedEdges M.Y T : ℤ) + (∑ i : T, (P i : ℤ)) - 6 * (T.card : ℤ) = _
    have hsum : (∑ i : T, (P i : ℤ)) = ∑ i : W, (p i.val : ℤ) :=
      (Fintype.sum_equiv (show ↥T ≃ ↥W from f.symm.toEquiv) _ _ fun _ => rfl)
    rw [ct, map_edges,hsum,← attach_eq_univ,sum_attach W (fun i => (p i : ℤ)),← Nat.cast_sum]
  · intro i
    change (deg G (f i) : ℤ) + P (f i) - 10 = _
    rw [hdeg,hP]

private lemma inherit_edge {W : Finset R.FVert} {p : R.FVert → ℕ}
    (hw : 9 ≤ W.card) (hQ : ∀ i ∈ W, p i ≤ 9 ∧ p i ≤ q R W i)
    (hn : ∀ U, ¬ PaysDemands (R.F.induce (W : Set R.FVert)) U
      (fun i => (deg (R.F.induce (W : Set R.FVert)) i : ℤ) + p i.val - 10))
    (hp : ∀ i ∈ W, 11 ≤ degIn R.F W i + p i)
    (hh : inducedEdges R.F W + ∑ i ∈ W, p i ≤ 12 + 6 * W.card ∨
      (11 ≤ W.card ∧ (∀ i ∈ W, p i ≤ 7) ∧
       inducedEdges R.F W + ∑ i ∈ W, p i ≤ 14 + 6 * W.card))
    {c d : R.FVert} (hc : c ∈ W) (hd : d ∈ W) (cd : R.F.Adj c d)
    (ec : degIn R.F W c + p c = 11) (ed : degIn R.F W d + p d = 11) :
    p c ≤ 2 ∧ (inducedEdges R.F W + ∑ i ∈ W, p i ≤ 12 + 6 * W.card → p c ≤ 1) := by
  classical
  obtain ⟨A,f,_,ca,he,hP,hD⟩ := restrict_nonpaying R hQ hn hp
  have ha : 9 ≤ A.fVerts.card := by omega
  have hL := floor12 A (U := univ) (by rw [size]; omega)
  rw [total] at hL
  let u : W := ⟨c,hc⟩
  let v : W := ⟨d,hd⟩
  have cu : A.IsCUnit (f u) := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hD]; change (degIn R.F W c : ℤ) + p c - 10 = 1; omega
  have cv : A.IsCUnit (f v) := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hD]; change (degIn R.F W d : ℤ) + p d - 10 = 1; omega
  have uv : A.F.Adj (f u) (f v) := f.map_rel_iff.mpr cd
  have small (h : A.H ≤ 12) : p c ≤ 1 := by
    have e := (((excess_thirteen_no_unit_k8_and_edge_charge M A ha (by omega)).2 (by omega)).1
      (f u) (f v) cu cv uv).1
    rwa [hP] at e
  refine ⟨?_,fun h => small (by omega)⟩
  rcases hh with lo|⟨big,bnd,hi⟩
  · exact (small (by omega)).trans (by decide)
  have hq (i) : q A univ i = A.charge i := by rw [q,degIn_univ]; omega
  have sm : Small A univ := by
    refine ⟨by rw [total]; omega,?_⟩
    intro i _
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [hq,hP]; exact bnd _ j.property
  by_contra! high
  have bound := (heavy_side A (by rw [size]; omega : 9 ≤ (univ : Finset A.FVert).card)
    sm (mem_univ _) (mem_univ _) cu cv uv (by rw [hq,hP]; exact high)).2.1
  rw [size] at bound
  omega

-- If deleting a root already costs nine units of potential, every
-- minimal failure must contain all vertices except the two endpoints.
private lemma tight_edge {T : Finset R.FVert} {a b c d : R.FVert}
    (ht : 11 ≤ T.card) (hpot : R.piPot T ≤ 23)
    (alt : R.piPot T ≤ 21 ∨ (13 ≤ T.card ∧ ∀ i ∈ T, q R T i ≤ 7)) (hq : ∀ i ∈ T, q R T i ≤ 9)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (ub : R.IsCUnit b) (uc : R.IsCUnit c) (ud : R.IsCUnit d)
    (ab : R.F.Adj a b) (cd : R.F.Adj c d)
    (miss : ∀ i ∈ ({c,d} : Finset R.FVert), i ≠ a ∧ i ≠ b ∧ ¬ R.F.Adj i a ∧ ¬ R.F.Adj i b)
    (hf : Failed R (T.erase a) (q R T)) :
    q R T c ≤ 2 ∧ (R.piPot T ≤ 21 → q R T c ≤ 1) := by
  classical
  obtain ⟨W,hw,hn,hpos,Z,hz,hbad⟩ := witness R hf (fun i hi => by
    have := mono R (erase_subset a T) i
    have := qeq R T i
    have := qeq R (T.erase a) i
    exact ⟨hq _ (mem_erase.mp hi).2,by omega⟩)
  have hwt : W ⊆ T := hw.trans (erase_subset _ _)
  have hz' := hz.trans hwt
  have hsub : ({a,b} : Finset R.FVert) ⊆ T \ W := by
    refine insert_subset (mem_sdiff.mpr ⟨ha,fun h => (mem_erase.mp (hw h)).1 rfl⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hb,?_⟩))
    intro bw
    have := hpos _ bw
    have := touch R (mem_sdiff.mpr ⟨ha,show a ∉ W from fun h => (mem_erase.mp (hw h)).1 rfl⟩)
      ab.symm
    have := degIn_sdiff R.F hwt b
    have := qeq R T b
    unfold ProperChargedRestriction.IsCUnit at ub
    omega
  have le := delta R hz'
  rw [← Nat.cast_sum] at le
  have hzw : T \ W ⊆ T \ Z := fun i hi =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun g => (mem_sdiff.mp hi).2 (hz g)⟩
  have hle : (T \ Z).card ≤ 2 := by
    by_contra! h
    have := floor12 R (U := T \ Z) (by omega)
    omega
  have hsz : ({a,b} : Finset R.FVert).card = 2 := card_pair ab.ne
  have he : ({a,b} : Finset R.FVert) = T \ Z :=
    eq_of_subset_of_card_le (hsub.trans hzw) (by omega)
  have he' : T \ W = {a,b} := Subset.antisymm (he.symm ▸ hzw) hsub
  have hwz : Z = W := eq_of_subset_of_card_le hz (by
    have := card_sdiff_add_card_eq_card hz'
    have := card_sdiff_add_card_eq_card hwt
    rw [he'] at this
    omega)
  subst Z
  have h9 : 9 ≤ R.piPot (T \ W) := (lower R _).2.1 (by rw [he']; omega)
  have hsz' := card_sdiff_add_card_eq_card hwt
  rw [he'] at hsz'
  have aux (i) (hi : i ∈ T) (ui : R.IsCUnit i) (mi : i ∈ ({c,d} : Finset R.FVert)) :
      i ∈ W ∧ degIn R.F W i + q R T i = 11 := by
    obtain ⟨na,nb,ma,mb⟩ := miss _ mi
    constructor
    · by_contra h
      have h' := mem_sdiff.mpr ⟨hi,h⟩
      simp [he',na,nb] at h'
    · have h := degIn_sdiff R.F hwt i
      rw [he',twoDeg R.F ab.ne] at h
      simp only [mt Adj.symm ma,mt Adj.symm mb,↓reduceIte] at h
      have := qeq R T i
      unfold ProperChargedRestriction.IsCUnit at ui
      omega
  obtain ⟨cw,ec⟩ := aux c hc uc (by simp)
  obtain ⟨dw,ed⟩ := aux d hd ud (by simp)
  have h := inherit_edge R (by omega : 9 ≤ W.card) (p := q R T) (by
    intro i hi
    have := mono R hwt i
    have := qeq R T i
    have := qeq R W i
    exact ⟨hq i (hwt hi),by omega⟩) hn hpos (by
      rcases alt with h|⟨h,hu⟩
      · exact .inl (by omega)
      exact .inr ⟨by omega,fun i hi => hu i (hwt hi),by omega⟩) cw dw cd ec ed
  exact ⟨h.1,fun _ => h.2 (by omega)⟩

private lemma clique_size {K : Finset R.FVert} (hk : R.F.IsClique (K : Set R.FVert)) :
    K.card ≤ 8 := by
  let e : R.F ↪g M.Y := Embedding.induce _
  rw [← card_map e.toEmbedding]
  apply UnitRoot.clique_bound
  intro a ha b hb ne
  obtain ⟨a,ga,rfl⟩ := mem_map.mp ha
  obtain ⟨b,gb,rfl⟩ := mem_map.mp hb
  exact hk ga gb (fun g => ne (congrArg e.toEmbedding g))

private structure TwoEdges (U : Finset R.FVert) (z a b c d : R.FVert) : Prop where
  eq : U = {z,a,b,c,d}
  dz : R.IsCDouble z
  ua : R.IsCUnit a
  ub : R.IsCUnit b
  uc : R.IsCUnit c
  ud : R.IsCUnit d
  za : R.F.Adj z a
  zb : R.F.Adj z b
  zc : R.F.Adj z c
  zd : R.F.Adj z d
  ab : R.F.Adj a b
  cd : R.F.Adj c d
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  nac : ¬ R.F.Adj a c
  nad : ¬ R.F.Adj a d
  nbc : ¬ R.F.Adj b c
  nbd : ¬ R.F.Adj b d

variable {R} {U S : Finset R.FVert} {z a b c d : R.FVert}

private lemma TwoEdges.flip (h : TwoEdges R U z a b c d) : TwoEdges R U z b a c d :=
  ⟨by rw [h.eq]; ext; simp; tauto,h.dz,h.ub,h.ua,h.uc,h.ud,h.zb,h.za,h.zc,h.zd,
    h.ab.symm,h.cd,h.bc,h.bd,h.ac,h.ad,h.nbc,h.nbd,h.nac,h.nad⟩

private lemma TwoEdges.symm (h : TwoEdges R U z a b c d) : TwoEdges R U z c d a b :=
  ⟨by rw [h.eq]; ext; simp; tauto,h.dz,h.uc,h.ud,h.ua,h.ub,h.zc,h.zd,h.za,h.zb,
    h.cd,h.ab,h.ac.symm,h.bc.symm,h.ad.symm,h.bd.symm,mt Adj.symm h.nac,mt Adj.symm h.nbc,
    mt Adj.symm h.nad,mt Adj.symm h.nbd⟩

private lemma TwoEdges.count (h : TwoEdges R U z a b c d) : U.card = 5 := by
  simp [h.eq,h.za.ne,h.zb.ne,h.zc.ne,h.zd.ne,h.ab.ne,h.cd.ne,h.ac,h.ad,h.bc,h.bd]

private lemma TwoEdges.large (h : TwoEdges R U z a b c d) (sub : U ⊆ S)
    (hl : R.piPot S ≤ 13) : 9 ≤ S.card := by
  classical
  have hc := card_le_card sub
  rw [h.count] at hc
  by_contra! hn
  have h8 : S.card = 8 := by have := (lower R S).2.2.2; omega
  have hz : z ∈ S := sub (by simp [h.eq])
  have ha : a ∈ S := sub (by simp [h.eq])
  have hd : 8 + 1 ≤ ∑ i ∈ S, R.cDemand i := by
    rw [← sum_erase_add S R.cDemand hz,show R.cDemand z = 2 from h.dz]
    have he := sum_le_sum (s := S.erase z) (f := fun _ => (1 : ℤ)) (g := R.cDemand)
      (fun i _ => R.pos_demands i)
    simp [card_erase_of_mem hz,h8] at he
    omega
  have he : ∑ i ∈ S, degIn R.F S i < ∑ _ ∈ S, 7 := by
    apply sum_lt_sum
    · intro i hi
      rw [degIn_card]
      have := card_lt_card (show S.filter (R.F.Adj i) ⊂ S from
        ⟨filter_subset _ _,fun g => (mem_filter.mp (g hi)).2.ne rfl⟩)
      omega
    · refine ⟨a,ha,?_⟩
      rw [degIn_card]
      have hlt := card_lt_card (show S.filter (R.F.Adj a) ⊂ S.erase a from
        ⟨fun _ e => mem_erase.mpr ⟨(mem_filter.mp e).2.ne',(mem_filter.mp e).1⟩,
         fun g => h.nac (mem_filter.mp (g (mem_erase.mpr
           ⟨h.ac.symm,sub (by simp [h.eq])⟩))).2⟩)
      rw [card_erase_of_mem ha] at hlt
      omega
  rw [sum_degIn,sum_const,h8] at he
  norm_num at he
  unfold ProperChargedRestriction.piPot at hl
  omega

private structure Least (R : ProperChargedRestriction M) (U S : Finset R.FVert) : Prop where
  sub : U ⊆ S
  low : R.piPot S ≤ 13
  least : ∀ A, U ⊆ A → R.piPot A ≤ 13 → S.card ≤ A.card

private lemma Least.small (g : Least R U S) (hs : 9 ≤ S.card) : Small R S := by
  refine ⟨g.low.trans (by decide),?_⟩
  intro i hi
  have h := floor12 R (U := S.erase i) (by rw [card_erase_of_mem hi]; omega)
  rw [erase R S _ hi] at h
  have := g.low
  omega

private lemma Least.out (g : Least R U S) {i : R.FVert} (hi : i ∈ S \ U) : q R S i ≤ 5 := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have ht : 13 < R.piPot (S.erase i) := lt_of_not_ge fun e =>
    (card_erase_lt_of_mem hi).not_ge (g.least _ (subset_erase.mpr ⟨g.sub,hn⟩) e)
  rw [erase R S _ hi] at ht
  have := g.low
  omega


private lemma TwoEdges.outer (h : TwoEdges R U z a b c d) (g : Least R U S) :
    R.F.IsClique (↑(insert a (side R S U a)) : Set R.FVert) ∧
    q R S a = 2 ∧ (side R S U a).card = 7 := by
  classical
  have hs := h.large g.sub g.low
  have sm := g.small hs
  have ha : a ∈ S := g.sub (by simp [h.eq])
  have hb : b ∈ S := g.sub (by simp [h.eq])
  have hcl : R.F.IsClique (↑(insert a (side R S U a)) : Set R.FVert) := by
    rw [coe_insert,isClique_insert]
    refine ⟨?_,fun i hi _ => (mem_filter.mp hi).2⟩
    intro r hr s ht ne
    obtain ⟨mr,ar⟩ := mem_filter.mp hr
    obtain ⟨ms,as'⟩ := mem_filter.mp ht
    by_contra hn
    obtain ⟨A,ha',B,hb',ab,cl,le⟩ := pairBound R (by omega) sm.2 ha
      (mem_sdiff.mp mr).1 (mem_sdiff.mp ms).1 h.ua ar as' ne hn
      (by have := g.out mr; have := g.out ms; omega)
    have sub : U ⊆ S \ {r,s} := by
      intro i hi
      refine mem_sdiff.mpr ⟨g.sub hi,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact (mem_sdiff.mp mr).2 hi
      · exact (mem_sdiff.mp ms).2 hi
    have bb := spread R cl ab (sub (by simp [h.eq])) h.ub h.ab
    have zb : z ∈ B := by
      by_contra bad
      have hz := cl z (sub (by simp [h.eq])) bad
      rw [show R.cDemand z = 2 from h.dz,degIn_card] at hz
      have hh : 1 < (B.filter (R.F.Adj z)).card := one_lt_card.mpr
        ⟨a,mem_filter.mpr ⟨ab,h.za⟩,b,mem_filter.mpr ⟨bb,h.zb⟩,h.ab.ne⟩
      omega
    have cb := spread R cl zb (sub (by simp [h.eq])) h.uc h.zc
    have db := spread R cl zb (sub (by simp [h.eq])) h.ud h.zd
    have hu : U ⊆ B := by simp [h.eq,insert_subset_iff,zb,ab,bb,cb,db]
    have := g.least A (hu.trans hb') (by have := g.low; omega)
    have := card_lt_card (show A ⊂ S from ⟨ha'.trans sdiff_subset,fun e =>
      (mem_sdiff.mp (ha' (e (mem_sdiff.mp mr).1))).2 (by simp)⟩)
    omega
  have hc := clique_size R hcl
  rw [card_insert_of_notMem (fun e => (mem_filter.mp e).2.ne rfl)] at hc
  have he := sideSize R g.sub h.ua
  have hdeg : degIn R.F U a = 2 := by
    rw [degIn_card,h.eq]
    simp [filter_insert,filter_singleton,h.za.symm,h.ab,h.nac,h.nad,h.zb.ne]
  suffices hq : q R S a ≤ 2 by exact ⟨hcl,by omega,by omega⟩
  by_contra! high
  obtain ⟨hk,small,_⟩ := heavy_side R hs sm ha hb h.ua h.ub h.ab high
  have hh := sideSize R (insert_subset ha (singleton_subset_iff.mpr hb)) h.ua
  rw [twoDeg R.F h.ab.ne] at hh
  simp [h.ab.symm] at hh
  rw [card_insert_of_notMem (fun e => (mem_filter.mp e).2.ne rfl)] at hk
  have bound := card_le_card (show side R S U a ⊆ S \ U from filter_subset _ _)
  have := card_sdiff_add_card_eq_card g.sub
  rw [h.count] at this
  omega


private lemma TwoEdges.impossible (h : TwoEdges R U z a b c d) (hl : ∃ X, U ⊆ X ∧ R.piPot X ≤ 13) :
    False := by
  classical
  obtain ⟨X,sub,hl⟩ := hl
  obtain ⟨S,hS,hmin⟩ := (univ.filter fun S => U ⊆ S ∧ R.piPot S ≤ 13).exists_min_image
    Finset.card ⟨X,mem_filter.mpr ⟨mem_univ _,sub,hl⟩⟩
  have g : Least R U S := ⟨(mem_filter.mp hS).2.1,(mem_filter.mp hS).2.2,
    fun A h₁ h₂ => hmin A (mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩)⟩
  obtain ⟨hcl,qa,n⟩ := h.outer g
  have hs := h.large g.sub g.low
  have sm := g.small hs
  have hz : z ∈ S := g.sub (by simp [h.eq])
  have ha : a ∈ S := g.sub (by simp [h.eq])
  have hb : b ∈ S := g.sub (by simp [h.eq])
  have K (w : R.FVert) (hw : w ∈ side R S U a) : w ∈ S ∧ w ∉ U ∧ R.F.Adj a w :=
    ⟨(mem_sdiff.mp (mem_filter.mp hw).1).1,(mem_sdiff.mp (mem_filter.mp hw).1).2,
      (mem_filter.mp hw).2⟩
  have big : 13 ≤ S.card := by
    by_contra! bad
    have ht := card_sdiff_add_card_eq_card g.sub
    rw [h.count] at ht
    have eq : side R S U a = S \ U :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have eq' : side R S U b = S \ U :=
      eq_of_subset_of_card_le (filter_subset _ _) (by have := (h.flip.outer g).2.2; omega)
    have he : R.F.IsClique (↑(insert b (insert a (side R S U a))) : Set R.FVert) := by
      rw [coe_insert,isClique_insert]
      refine ⟨hcl,?_⟩
      intro w hw _
      rcases mem_insert.mp hw with rfl|e
      · exact h.ab.symm
      · rw [eq,← eq'] at e
        exact (mem_filter.mp e).2
    have hh := clique_size R he
    rw [card_insert_of_notMem,card_insert_of_notMem,n] at hh
    · omega
    · exact fun e => (K _ e).2.2.ne rfl
    · simp [h.ab.ne',side,h.eq]
  obtain ⟨i,hi,miss⟩ : ∃ i ∈ side R S U a, ¬ R.F.Adj z i := by
    by_contra! comp
    have he : R.F.IsClique (↑(insert z (insert a (side R S U a))) : Set R.FVert) := by
      rw [coe_insert,isClique_insert]
      refine ⟨hcl,?_⟩
      intro w hw _
      rcases mem_insert.mp hw with rfl|e
      · exact h.za
      · exact comp _ e
    have hh := clique_size R he
    rw [card_insert_of_notMem,card_insert_of_notMem,n] at hh
    · omega
    · exact fun e => (K _ e).2.2.ne rfl
    · simp [h.za.ne,side,h.eq]
  obtain ⟨is',iu,ai⟩ := K i hi
  have ni (j : R.FVert) (hj : j ∈ U) : j ≠ i := fun e => iu (e ▸ hj)
  have zi := ni z (by simp [h.eq])
  have bi := ni b (by simp [h.eq])
  have qi := compareQ R (by omega) sm ha hb is' h.ua h.ub h.ab ai bi
  have qz := compareQ R (by omega) sm ha hb hz h.ua h.ub h.ab h.za.symm h.zb.ne'
  have hf := marked R (by omega) sm.2 ha hz is' h.ua h.za.symm ai zi miss (by
    have := g.out (mem_sdiff.mpr ⟨is',iu⟩)
    have := sm.2 z hz
    omega)
  have sub : ({z,i} : Finset R.FVert) ⊆ S := insert_subset hz (singleton_subset_iff.mpr is')
  let T := S \ {z,i}
  have ht : 11 ≤ T.card := by
    have := card_sdiff_add_card_eq_card sub
    rw [card_pair zi] at this
    unfold T; omega
  have hp : R.piPot T ≤ 21 := by
    have := delta R sub
    rw [card_pair zi,sum_pair zi] at this
    have := g.low
    unfold T; omega
  have hq (j) (hj : j ∈ T) : q R T j ≤ 9 := by
    have := sm.2 _ (mem_sdiff.mp hj).1
    unfold T
    rw [qdiff R sub,twoDeg R.F zi]
    split_ifs <;> omega
  have mem (j) (hj : j ∈ U) (zj : R.F.Adj z j) : j ∈ T :=
    mem_sdiff.mpr ⟨g.sub hj,by simp [zj.ne',ni _ hj]⟩
  have bound := tight_edge R ht (by omega) (.inl hp) hq (mem a (by simp [h.eq]) h.za)
    (mem b (by simp [h.eq]) h.zb) (mem c (by simp [h.eq]) h.zc)
    (mem d (by simp [h.eq]) h.zd) h.ub h.uc h.ud h.ab h.cd (by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact ⟨h.ac.symm,h.bc.symm,mt Adj.symm h.nac,mt Adj.symm h.nbc⟩
      · exact ⟨h.ad.symm,h.bd.symm,mt Adj.symm h.nad,mt Adj.symm h.nbd⟩) hf
  replace bound := bound.2 hp
  unfold T at bound
  rw [qdiff R sub,(h.symm.outer g).2.1] at bound
  omega


-- The outer units form a matching, and all are neighbors of the same double.
private structure Fans (R : ProperChargedRestriction M) (z : R.FVert)
    (B : Finset R.FVert) : Prop where
  center : R.IsCDouble z
  adj : ∀ a ∈ B, R.F.Adj z a
  unit : ∀ a ∈ B, R.IsCUnit a
  mate : ∀ a ∈ B, ∃ b ∈ B, R.F.Adj a b ∧ ∀ i ∈ B, R.F.Adj a i → i = b

namespace Fans
variable {B : Finset R.FVert}

private lemma drop (h : Fans R z B) (ha : a ∈ B) (hb : b ∈ B) (ab : R.F.Adj a b) :
    Fans R z (B \ {a,b}) := by
  refine ⟨h.center,fun _ e => h.adj _ (mem_sdiff.mp e).1,fun _ e => h.unit _ (mem_sdiff.mp e).1,?_⟩
  intro i hmi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hmi
  obtain ⟨j,hj,ij,k⟩ := h.mate _ hi
  refine ⟨j,mem_sdiff.mpr ⟨hj,?_⟩,ij,fun _ e => k _ (mem_sdiff.mp e).1⟩
  intro e
  obtain ⟨_,_,_,fa⟩ := h.mate _ ha
  obtain ⟨_,_,_,fb⟩ := h.mate _ hb
  simp only [mem_insert,mem_singleton] at e hn
  rcases e with rfl|rfl
  · exact hn (.inr ((fa _ hi ij.symm).trans (fa _ hb ab).symm))
  · exact hn (.inl ((fb _ hi ij.symm).trans (fb _ ha ab.symm).symm))

private lemma away (h : Fans R z B) (ha : a ∈ B) (hb : b ∈ B) (ab : R.F.Adj a b)
    (hc : c ∈ B \ {a,b}) : c ≠ a ∧ c ≠ b ∧ ¬ R.F.Adj c a ∧ ¬ R.F.Adj c b := by
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hn
  obtain ⟨_,_,_,fa⟩ := h.mate _ ha
  obtain ⟨_,_,_,fb⟩ := h.mate _ hb
  exact ⟨hn.1,hn.2,fun e => hn.2 ((fa _ hc e.symm).trans (fa _ hb ab).symm),
    fun e => hn.1 ((fb _ hc e.symm).trans (fb _ ha ab.symm).symm)⟩

private lemma four (h : Fans R z B) (n : B.card = 4)
    (sub : insert z B ⊆ S) (low : R.piPot S ≤ 13) : False := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨b,hb,ab,_⟩ := h.mate _ ha
  have sub' := insert_subset ha (singleton_subset_iff.mpr hb)
  have e := card_sdiff_add_card_eq_card sub'
  rw [card_pair ab.ne] at e
  have hp := h.drop ha hb ab
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (B \ {a,b}).card by omega)
  obtain ⟨d,hd,cd,_⟩ := hp.mate _ hc
  have nc := h.away ha hb ab hc
  have nd := h.away ha hb ab hd
  have T : TwoEdges R {z,a,b,c,d} z a b c d := ⟨rfl,h.center,h.unit _ ha,h.unit _ hb,
    hp.unit _ hc,hp.unit _ hd,h.adj _ ha,h.adj _ hb,hp.adj _ hc,hp.adj _ hd,ab,cd,
    nc.1.symm,nd.1.symm,nc.2.1.symm,nd.2.1.symm,
    mt Adj.symm nc.2.2.1,mt Adj.symm nd.2.2.1,mt Adj.symm nc.2.2.2,mt Adj.symm nd.2.2.2⟩
  exact T.impossible ⟨S,Subset.trans (by
    simp [insert_subset_iff,ha,hb,(mem_sdiff.mp hc).1,(mem_sdiff.mp hd).1]) sub,low⟩

private lemma deg (h : Fans R z B) (ha : a ∈ B) :
    degIn R.F (insert z B) a = 2 := by
  obtain ⟨b,hb,ab,f⟩ := h.mate _ ha
  rw [degIn_card,show (insert z B).filter (R.F.Adj a) = {z,b} by
    ext i
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨e|e,k⟩
      · exact .inl e
      · exact .inr (f _ e k)
    · rintro (rfl|rfl)
      · exact ⟨.inl rfl,(h.adj _ ha).symm⟩
      · exact ⟨.inr hb,ab⟩,card_pair (h.adj _ hb).ne]


private structure Minimal (R : ProperChargedRestriction M) (z : R.FVert)
    (B S : Finset R.FVert) : Prop extends Fans R z B where
  n : B.card = 6 ∨ B.card = 8
  sub : insert z B ⊆ S
  hi : R.piPot S ≤ 11 + (B.card : ℤ) / 2
  least : ∀ A, insert z B ⊆ A → R.piPot A ≤ R.piPot S → S.card ≤ A.card
  prev : ∀ B' S', Fans R z B' → B'.card + 2 = B.card →
    insert z B' ⊆ S' → R.piPot S' ≤ 10 + (B.card : ℤ) / 2 → False

namespace Minimal
variable (g : Minimal R z B S)
include g

private lemma subB : B ⊆ S := (subset_insert _ _).trans g.sub

private lemma zs : z ∈ S := g.sub (mem_insert_self _ _)

private lemma zB : z ∉ B := fun h => (g.adj _ h).ne rfl

private lemma sizeB : (insert z B).card = B.card + 1 := card_insert_of_notMem g.zB

private lemma out {i : R.FVert} (hi : i ∈ S \ insert z B) : q R S i ≤ 5 := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have ht : R.piPot S < R.piPot (S.erase i) := lt_of_not_ge fun e =>
    (card_erase_lt_of_mem hi).not_ge (g.least _ (subset_erase.mpr ⟨g.sub,hn⟩) e)
  rw [erase R S _ hi] at ht
  omega

private lemma boundB (ha : a ∈ B) : q R S a ≤ 6 := by
  by_contra! h
  obtain ⟨b,hb,ab,_⟩ := g.mate _ ha
  apply g.prev (B \ {a,b}) (S.erase a) (g.drop ha hb ab)
  · have he := card_sdiff_add_card_eq_card (insert_subset ha (singleton_subset_iff.mpr hb))
    rwa [card_pair ab.ne] at he
  · apply insert_subset (mem_erase.mpr ⟨(g.adj _ ha).ne,g.zs⟩)
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_erase.mpr ⟨fun e => hn (by simp [e]),g.subB hi⟩
  · rw [erase R S _ (g.subB ha)]
    have := g.hi
    omega

private lemma boundZ : q R S z + B.card ≤ 12 := by
  have ht := card_le_card (show B ⊆ S.filter (R.F.Adj z) from
    fun _ hi => mem_filter.mpr ⟨g.subB hi,g.adj _ hi⟩)
  rw [← degIn_card] at ht
  have := qeq R S z
  rw [show R.cDemand z = 2 from g.center] at this
  omega

private lemma bound (i) (hi : i ∈ S) : q R S i ≤ 6 := by
  by_cases hu : i ∈ insert z B
  · rcases mem_insert.mp hu with rfl|hm
    · have := g.boundZ; have := g.n; omega
    · exact g.boundB hm
  exact (g.out (mem_sdiff.mpr ⟨hi,hu⟩)).trans (by decide)

private lemma sideSizeB (ha : a ∈ B) :
    (side R S (insert z B) a).card + q R S a = 9 := by
  have := sideSize R g.sub (g.unit _ ha)
  rw [g.deg ha] at this
  omega

private lemma sizeS (ha : a ∈ B) : B.card + 10 ≤ S.card + q R S a := by
  have := g.sideSizeB ha
  have := card_le_card (show side R S (insert z B) a ⊆ S \ insert z B from filter_subset _ _)
  have := card_sdiff_add_card_eq_card g.sub
  rw [g.sizeB] at this
  omega

private lemma cardS : 10 ≤ S.card := by
  have := g.n
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < B.card by omega)
  have := g.sizeS ha
  have := g.boundB ha
  omega

private lemma sideClique (ha : a ∈ B) :
    R.F.IsClique (↑(insert a (side R S (insert z B) a)) : Set R.FVert) := by
  classical
  rw [coe_insert,isClique_insert]
  refine ⟨?_,fun i hi _ => (mem_filter.mp hi).2⟩
  intro r hr s ht ne
  obtain ⟨mr,ar⟩ := mem_filter.mp hr
  obtain ⟨ms,as'⟩ := mem_filter.mp ht
  by_contra hn
  obtain ⟨A,ha',X,hb',ax,cl,le⟩ := pairBound R (by have := g.cardS; omega)
    (fun j hj => (g.bound j hj).trans (by decide)) (g.subB ha)
    (mem_sdiff.mp mr).1 (mem_sdiff.mp ms).1 (g.unit _ ha) ar as' ne hn
    (by have := g.out mr; have := g.out ms; omega)
  have sub : insert z B ⊆ S \ {r,s} := by
    intro i hi
    refine mem_sdiff.mpr ⟨g.sub hi,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact (mem_sdiff.mp mr).2 hi
    · exact (mem_sdiff.mp ms).2 hi
  obtain ⟨b,hb,ab,_⟩ := g.mate _ ha
  have bx := spread R cl ax (sub (mem_insert_of_mem hb)) (g.unit _ hb) ab
  have zx : z ∈ X := by
    by_contra bad
    have hz := cl z (sub (mem_insert_self _ _)) bad
    rw [show R.cDemand z = 2 from g.center,degIn_card] at hz
    have hh : 1 < (X.filter (R.F.Adj z)).card := one_lt_card.mpr
      ⟨a,mem_filter.mpr ⟨ax,g.adj _ ha⟩,b,mem_filter.mpr ⟨bx,g.adj _ hb⟩,ab.ne⟩
    omega
  have hu : insert z B ⊆ X := insert_subset zx fun _ hi =>
    spread R cl zx (sub (mem_insert_of_mem hi)) (g.unit _ hi) (g.adj _ hi)
  have := g.least A (hu.trans hb') (by omega)
  have := card_lt_card (show A ⊂ S from ⟨ha'.trans sdiff_subset,fun e =>
    (mem_sdiff.mp (ha' (e (mem_sdiff.mp mr).1))).2 (by simp)⟩)
  omega

private lemma two (ha : a ∈ B) : 2 ≤ q R S a := by
  have h := clique_size R (g.sideClique ha)
  rw [card_insert_of_notMem (fun he => (mem_filter.mp he).2.ne rfl)] at h
  have := g.sideSizeB ha
  omega


private lemma compare (ha : a ∈ B) {w : R.FVert} (hw : w ∈ S) (wn : w ∉ B)
    (aw : R.F.Adj a w) : q R S a ≤ q R S w := by
  classical
  obtain ⟨b,hb,ab,_⟩ := g.mate _ ha
  have bw : b ≠ w := fun e => wn (e ▸ hb)
  have hs := g.cardS
  have hp := g.hi
  rcases g.n with n|n
  · exact compareQ R (by omega) ⟨by omega,fun i hi => (g.bound i hi).trans (by decide)⟩
      (g.subB ha) (g.subB hb) hw (g.unit _ ha) (g.unit _ hb) ab aw bw
  by_contra! bad
  have hf := delete R (E := {a}) (initial R (by omega : 1 ≤ S.card)
    (fun i hi => (g.bound i hi).trans (by decide)))
    (fun i hi => (g.bound i hi).trans (by decide)) hw (by simp) (by simp)
    (by simpa using And.intro aw.symm bad)
  let T := S.erase w
  have hq (i : R.FVert) : q R T i = q R S i + if R.F.Adj w i then 1 else 0 := by
    unfold T
    rw [← sdiff_singleton_eq_erase, qdiff R (singleton_subset_iff.mpr hw),degIn_card,
      filter_singleton,adj_comm (u := i) (v := w)]
    split <;> simp
  have sub : B ⊆ T := fun i hi => mem_erase.mpr ⟨fun e => wn (e ▸ hi),g.subB hi⟩
  have hf' : Failed R (T.erase a) (q R T) := by
    let p := chargeAfter R (q R S) w {a}
    have hl : degIn R.F T a + p a ≤ 10 := by
      have eq := qeq R T a
      rw [hq,ite_eq_left aw.symm,show R.cDemand a = 1 from g.unit _ ha] at eq
      simp [p,chargeAfter]; omega
    have eq : (fun i : (↑(T.erase a) : Set R.FVert) => 10 - q R T i.val) =
        fun i => 10 - p i.val := by
      funext i
      simp [p,chargeAfter,hq,(mem_erase.mp i.property).1]
    unfold Failed
    rw [eq]
    exact Deletion.release_in R.F (q := p) hf (sub ha) hl
  have sizeT : 11 ≤ T.card := by
    have := g.sizeS ha
    have := g.boundB ha
    unfold T; rw [card_erase_of_mem hw]; omega
  have pot : R.piPot T ≤ 21 := by unfold T; rw [erase R S _ hw]; omega
  have bound (i) (hi : i ∈ T) : q R T i ≤ 9 := by
    have := g.bound _ (mem_erase.mp hi).2
    rw [hq]; split <;> omega
  have hn := card_sdiff_add_card_eq_card (insert_subset ha (singleton_subset_iff.mpr hb))
  rw [card_pair ab.ne] at hn
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (B \ {a,b}).card by omega)
  obtain ⟨d,hd,cd,_⟩ := (g.drop ha hb ab).mate _ hc
  have cB := (mem_sdiff.mp hc).1
  have dB := (mem_sdiff.mp hd).1
  have h := tight_edge R sizeT (by omega) (.inl pot) bound (sub ha) (sub hb)
    (sub cB) (sub dB) (g.unit _ hb) (g.unit _ cB) (g.unit _ dB) ab cd
    (fun _ e => g.away ha hb ab (insert_subset hc (singleton_subset_iff.mpr hd) e)) hf'
  have e := h.2 pot
  rw [hq] at e
  have := g.two cB
  omega


private lemma not_complete (ha : a ∈ B) :
    ∃ i ∈ side R S (insert z B) a, ¬ R.F.Adj z i := by
  classical
  by_contra! comp
  let L := side R S (insert z B) a
  let K := insert z (insert a L)
  have az := (g.adj _ ha).symm
  have zn : z ∉ L := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_self _ _)
  have an : a ∉ L := fun h => (mem_filter.mp h).2.ne rfl
  have sizeK : K.card + q R S a = 11 := by
    unfold K
    rw [card_insert_of_notMem (by simp [az.ne',zn]),card_insert_of_notMem an]
    have h : L.card + q R S a = 9 := g.sideSizeB ha
    omega
  have hcl : R.F.IsClique (K : Set R.FVert) := by
    rw [show K = insert z (insert a L) from rfl,coe_insert,isClique_insert]
    refine ⟨g.sideClique ha,?_⟩
    intro i hi _
    rcases mem_insert.mp hi with rfl|e
    · exact g.adj _ ha
    · exact comp _ e
  have ks : K ⊆ S := insert_subset g.zs (insert_subset (g.subB ha)
    fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1)
  have ht := clique_size R hcl
  have hh := sum_le_sum (s := K) (f := fun _ => (q R S a : ℤ)) (g := fun i => (q R S i : ℤ))
    (fun i hi => by
      apply Int.ofNat_le.mpr
      rcases mem_insert.mp hi with rfl|e
      · exact g.compare ha g.zs g.zB az
      rcases mem_insert.mp e with rfl|k
      · exact le_rfl
      have v := mem_filter.mp k
      exact g.compare ha (mem_sdiff.mp v.1).1
        (fun e => (mem_sdiff.mp v.1).2 (mem_insert_of_mem e)) v.2)
  rw [sum_const,nsmul_eq_mul] at hh
  have he := delta R ks
  rw [UnitRoot.clique_edges _ K hcl] at he
  have hcard := card_sdiff_add_card_eq_card ks
  have := g.sizeS ha
  have := g.boundB ha
  have := g.n
  have := g.hi
  have := floor12 R (U := S \ K) (by omega)
  have kl : 5 ≤ K.card := by omega
  interval_cases K.card <;> norm_num [Nat.choose] at he hh <;> omega

private lemma big (ha : a ∈ B) (qa : q R S a = 2) : 15 ≤ S.card := by
  classical
  by_contra! small
  have ht := card_sdiff_add_card_eq_card g.sub
  rw [g.sizeB] at ht
  have := g.n
  have := g.sizeS ha
  obtain ⟨b,hb,ab,_⟩ := g.mate _ ha
  have qb : q R S b = 2 := by
    have h := g.two hb
    by_contra hn
    have hp : Small R S := ⟨by have := g.hi; omega,fun i hi => (g.bound i hi).trans (by decide)⟩
    have h' := (heavy_side R (g.cardS.trans' (by decide)) hp (g.subB hb) (g.subB ha)
      (g.unit _ hb) (g.unit _ ha) ab.symm (by omega)).2.1
    omega
  let L := side R S (insert z B) a
  have ls : L.card = 7 := by have := g.sideSizeB ha; unfold L; omega
  have eq : L = S \ insert z B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have eq' : side R S (insert z B) b = S \ insert z B :=
    eq_of_subset_of_card_le (filter_subset _ _) (by have := g.sideSizeB hb; omega)
  have he : R.F.IsClique (↑(insert b (insert a L)) : Set R.FVert) := by
    rw [coe_insert,isClique_insert]
    refine ⟨g.sideClique ha,?_⟩
    intro w hw _
    rcases mem_insert.mp hw with rfl|e
    · exact ab.symm
    · rw [eq,← eq'] at e
      exact (mem_filter.mp e).2
  have hh := clique_size R he
  rw [card_insert_of_notMem,card_insert_of_notMem,ls] at hh
  · omega
  · exact fun e => (mem_filter.mp e).2.ne rfl
  · rw [eq]; simp [ab.ne',hb]


private lemma contradiction : False := by
  classical
  have n := g.n
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨b,hb,ab,_⟩ := g.mate _ ha
  have hn := card_sdiff_add_card_eq_card (insert_subset ha (singleton_subset_iff.mpr hb))
  rw [card_pair ab.ne] at hn
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (B \ {a,b}).card by omega)
  obtain ⟨d,hd,cd,_⟩ := (g.drop ha hb ab).mate _ hc
  have cB := (mem_sdiff.mp hc).1
  have dB := (mem_sdiff.mp hd).1
  obtain ⟨i,hi,miss⟩ := g.not_complete ha
  obtain ⟨mi,ai⟩ := mem_filter.mp hi
  obtain ⟨is',iu⟩ := mem_sdiff.mp mi
  have zi : z ≠ i := fun e => iu (e ▸ mem_insert_self _ _)
  have iB : i ∉ B := fun e => iu (mem_insert_of_mem e)
  have qa := g.two ha
  have qi := g.compare ha is' iB ai
  have qz := g.compare ha g.zs g.zB (g.adj _ ha).symm
  have qz' := g.boundZ
  have amax : q R S a ≤ 4 := by
    rcases n with n|n
    · by_contra! bad
      have hp : Small R S := ⟨by have := g.hi; omega,fun j hj => (g.bound j hj).trans (by decide)⟩
      have hh := heavy_side R (g.cardS.trans' (by decide)) hp (g.subB ha) (g.subB hb)
        (g.unit _ ha) (g.unit _ hb) ab (by omega)
      have h := sideSize R (insert_subset (g.subB ha) (singleton_subset_iff.mpr (g.subB hb)))
        (g.unit _ ha)
      rw [twoDeg R.F ab.ne] at h
      simp [ab.symm] at h
      have e := hh.1
      rw [card_insert_of_notMem (fun k => (mem_filter.mp k).2.ne rfl)] at e
      omega
    · omega
  have hf := marked R (g.cardS.trans' (by decide)) (fun j hj => (g.bound j hj).trans (by decide))
    (g.subB ha) g.zs is' (g.unit _ ha) (g.adj _ ha).symm ai zi miss (by
      have := g.out mi; omega)
  let T := S \ {z,i}
  have sub : ({z,i} : Finset R.FVert) ⊆ S := insert_subset g.zs (singleton_subset_iff.mpr is')
  have hsub : B ⊆ T := by
    intro j hj
    exact mem_sdiff.mpr ⟨g.subB hj,by simp [(g.adj j hj).ne',show j ≠ i from
      fun e => iB (e ▸ hj)]⟩
  have ht : T.card + 2 = S.card := by
    have := card_sdiff_add_card_eq_card sub
    rwa [card_pair zi] at this
  have le : R.piPot T + (q R S z : ℤ) + q R S i ≤ R.piPot S + 12 := by
    have := delta R sub
    rw [card_pair zi,sum_pair zi] at this
    unfold T; omega
  have hq (j) (hj : j ∈ T) : q R T j ≤ q R S j + 2 := by
    unfold T
    rw [qdiff R sub,twoDeg R.F zi]
    split_ifs <;> omega
  have hi := g.hi
  have hs : 11 ≤ T.card := by
    have := g.sizeS ha
    by_cases h : q R S a = 2
    · have := g.big ha h; omega
    rcases n with h|h
    · have hp : Small R S := ⟨by omega,fun j hj => (g.bound j hj).trans (by decide)⟩
      have := (heavy_side R (g.cardS.trans' (by decide)) hp (g.subB ha) (g.subB hb)
        (g.unit _ ha) (g.unit _ hb) ab (by omega)).2.1
      omega
    · omega
  have alt : R.piPot T ≤ 21 ∨ (13 ≤ T.card ∧ ∀ j ∈ T, q R T j ≤ 7) := by
    by_cases e : R.piPot T ≤ 21
    · exact .inl e
    have := g.big ha (by omega)
    refine .inr ⟨by omega,?_⟩
    intro j hj
    have := hq j hj
    by_cases hb : j ∈ B
    · have := g.compare hb g.zs g.zB (g.adj _ hb).symm
      omega
    have := g.out (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,show j ∉ insert z B from
      fun h => (mem_sdiff.mp hj).2 (mem_insert.mpr (.inl ((mem_insert.mp h).resolve_right hb)))⟩)
    omega
  have h := (tight_edge R hs (by omega) alt (fun j hj => by
    have := hq j hj; have := g.bound j (mem_sdiff.mp hj).1; omega) (hsub ha) (hsub hb)
    (hsub cB) (hsub dB) (g.unit _ hb) (g.unit _ cB) (g.unit _ dB) ab cd
    (fun _ e => g.away ha hb ab (insert_subset hc (singleton_subset_iff.mpr hd) e)) hf).1
  unfold T at h
  rw [qdiff R sub,twoDeg R.F zi,ite_eq_left (g.adj _ cB)] at h
  have := g.two cB
  omega

end Minimal


private lemma exclude (h : Fans R z B) (n : B.card = 6 ∨ B.card = 8)
    (prev : ∀ B' S', Fans R z B' → B'.card + 2 = B.card →
      insert z B' ⊆ S' → R.piPot S' ≤ 10 + (B.card : ℤ) / 2 → False)
    (sub : insert z B ⊆ S) (hi : R.piPot S ≤ 11 + (B.card : ℤ) / 2) : False := by
  classical
  obtain ⟨X,hX,hmin⟩ := (univ.filter fun A => insert z B ⊆ A ∧ R.piPot A ≤ R.piPot S).exists_min_image
    Finset.card ⟨S,mem_filter.mpr ⟨mem_univ _,sub,le_rfl⟩⟩
  obtain ⟨s,e⟩ := (mem_filter.mp hX).2
  exact Minimal.contradiction (R := R) (z := z) (B := B) (S := X)
    ⟨h,n,s,e.trans hi,fun A ha he => hmin A (mem_filter.mpr ⟨mem_univ _,ha,he.trans e⟩),prev⟩

private lemma six (h : Fans R z B) (n : B.card = 6)
    (sub : insert z B ⊆ S) (hi : R.piPot S ≤ 14) : False :=
  h.exclude (.inl n) (fun _ _ h' e hs hl => h'.four (by omega) hs (by omega)) sub (by omega)

private lemma eight (h : Fans R z B) (n : B.card = 8)
    (sub : insert z B ⊆ S) (hi : R.piPot S ≤ 15) : False :=
  h.exclude (.inr n) (fun _ _ h' e hs hl => h'.six (by omega) hs (by omega)) sub (by omega)

end Fans


variable (R)

private lemma lower_step (hh : R.H ≤ 14) (le : ∀ j, R.charge j ≤ 8)
    {x r : R.FVert} (hx : R.IsCUnit x) (hr : R.F.Adj x r) (hl : R.charge r < R.charge x) :
    ∃ A : ProperChargedRestriction M, A.H ≤ R.H + 1 ∧
      (∀ j, j ∈ A.fVerts ↔ j ∈ R.fVerts ∧ j ≠ x.val ∧ j ≠ r.val) ∧
      (∀ i : A.FVert, ∀ j : R.FVert, i.val = j.val →
        A.charge i = R.charge j + (if R.F.Adj j r then 1 else 0) ∧
        A.cDemand i = R.cDemand j - (if R.F.Adj j x then 1 else 0)) := by
  classical
  let T := univ.erase r
  let W := T.erase x
  have hq (i) : q R univ i = R.charge i := by rw [q,degIn_univ]; omega
  have hq' (i) : q R T i = R.charge i + (if R.F.Adj i r then 1 else 0) := by
    unfold T
    rw [← sdiff_singleton_eq_erase, qdiff R (singleton_subset_iff.mpr (mem_univ r)),hq,
      degIn_card,filter_singleton]
    split <;> simp
  have hf : Failed R univ R.charge := by
    rw [← funext hq]
    exact initial R (card_pos.mpr ⟨x,mem_univ _⟩) (fun i _ => by rw [hq]; have := le i; omega)
  have hf' := delete R (E := {x}) hf (fun i _ => (le i).trans (by decide))
    (mem_univ r) (by simp) (by simp) (by simpa using And.intro hr.symm hl)
  have hxt : x ∈ T := by simp [T,hr.ne]
  have hf'' : Failed R W (q R T) := by
    let p := chargeAfter R R.charge r {x}
    have bound : degIn R.F T x + p x ≤ 10 := by
      have e := qeq R T x
      rw [hq',ite_eq_left hr,show R.cDemand x = 1 from hx] at e
      simp [p,chargeAfter]; omega
    have eq : (fun i : (↑W : Set R.FVert) => 10 - q R T i.val) =
        fun i => 10 - p i.val := by
      funext i
      simp [p,chargeAfter,hq',(mem_erase.mp i.property).1,adj_comm (u := r)]
    unfold Failed
    rw [eq]
    exact Deletion.release_in R.F (q := p) hf' hxt bound
  have hwt : W ⊆ T := erase_subset _ _
  have h₀ (i) (_ : i ∈ W) : q R T i ≤ 9 ∧ q R T i ≤ q R W i := by
    have := mono R hwt i
    have := qeq R T i
    have := qeq R W i
    have := le i
    exact ⟨by rw [hq']; split <;> omega,by omega⟩
  obtain ⟨L,hw,hn,hpos,Z,hz,hbad⟩ := witness R hf'' h₀
  have hz' := hz.trans (hw.trans hwt)
  have he := delta R hz'
  rw [← Nat.cast_sum] at he
  have hT : R.piPot T ≤ R.H + 6 := by
    unfold T
    rw [erase R _ _ (mem_univ _),total]; omega
  have ha : x ∈ T \ Z := mem_sdiff.mpr ⟨hxt,fun h => (mem_erase.mp (hw (hz h))).1 rfl⟩
  have h5 := (lower R _).1 ⟨x,ha⟩
  have hc : (T \ Z).card ≤ 1 := by
    by_contra! bad
    have := (lower R (T \ Z)).2.1 bad
    omega
  have zw : Z = W := by
    have := card_sdiff_add_card_eq_card hz'
    have hc' : W.card = T.card - 1 := card_erase_of_mem hxt
    exact eq_of_subset_of_card_le (hz.trans hw) (by omega)
  have lw := Subset.antisymm hw (zw ▸ hz)
  subst L Z
  obtain ⟨A,f,val,ca,eq,charge,dem⟩ := restrict_nonpaying R h₀ hn hpos
  -- The embedding used by the restriction preserves the original vertex names.

  refine ⟨A,by omega,?_,?_⟩
  · intro j
    constructor
    · intro hj
      obtain ⟨i,hi⟩ := f.surjective (⟨j,hj⟩ : A.FVert)
      have e : i.val.val = j := (val i).symm.trans (congrArg Subtype.val hi)
      rw [← e]
      exact ⟨i.val.property,fun g => (mem_erase.mp i.2).1 (Subtype.ext g),
        fun g => (mem_erase.mp (mem_erase.mp i.2).2).1 (Subtype.ext g)⟩
    · rintro ⟨hj,hx,hr⟩
      let i : W := ⟨⟨j,hj⟩,mem_erase.mpr ⟨fun e => hx (congrArg Subtype.val e),
        mem_erase.mpr ⟨fun e => hr (congrArg Subtype.val e),mem_univ _⟩⟩⟩
      exact (show (f i).val = j from val i) ▸ (f i).property
  · intro i j e
    obtain ⟨k,rfl⟩ := f.surjective i
    have eq : k.val = j := Subtype.ext ((val k).symm.trans e)
    rw [charge,dem,eq,hq']
    have := degIn_sdiff R.F (singleton_subset_iff.mpr hxt) j
    rw [sdiff_singleton_eq_erase,degIn_card R.F {x},filter_singleton] at this
    have := qeq R T j
    rw [hq'] at this
    unfold W
    refine ⟨rfl,?_⟩
    split_ifs <;> simp_all only [ite_true,ite_false,card_singleton,card_empty] <;> omega

end Fourteen


private lemma reservation_unique {z x y : M.Vert} (hz : M.demand z = 4)
    (hr : C.Reservation x z) (hs : C.Reservation y z) : x = y := by
  classical
  by_contra hxy
  obtain ⟨_,_,hx,hlx,_,_,_,zx,a,b,E,_⟩ := hr
  obtain ⟨_,_,hy,hly,_,_,_,zy,c,d,F,_⟩ := hs
  obtain ⟨R,_,hH,l,t,ne,hz'⟩ := edge_pair hx hy hxy hlx hly E F
  obtain ⟨A,ea,hA⟩ := l a (by simp)
  obtain ⟨B,eb,hB⟩ := l b (by simp)
  obtain ⟨C',ec,hC⟩ := t c (by simp)
  obtain ⟨D',ed,hD⟩ := t d (by simp)
  obtain ⟨Z,ez,hZ⟩ := hz' zx zy hz
  have sep (i j : R.FVert) (hi : i.val ∈ ({a,b} : Finset M.Vert))
      (hj : j.val ∈ ({c,d} : Finset M.Vert)) : i ≠ j ∧ ¬ R.F.Adj i j := by
    obtain ⟨_,g⟩ := E.orient hi
    obtain ⟨_,k⟩ := F.orient hj
    exact ⟨fun e => ne _ _ hi hj (congrArg Subtype.val e),edge_separation hx hy hxy hlx hly g k⟩
  have ac := sep A C' (by simp [ea]) (by simp [ec])
  have ad := sep A D' (by simp [ea]) (by simp [ed])
  have bc := sep B C' (by simp [eb]) (by simp [ec])
  have bd := sep B D' (by simp [eb]) (by simp [ed])
  have e (i : R.FVert) (h : i.val ∈ privNbrs M x z ∨ i.val ∈ privNbrs M y z) :
      R.F.Adj Z i := by
    change M.Y.Adj Z.val i.val
    rw [ez]
    rcases h with h|h <;> exact (mem_filter.mp h).2.1
  apply Fourteen.TwoEdges.impossible (R := R) (U := {Z,A,B,C',D'}) (z := Z)
    (a := A) (b := B) (c := C') (d := D') _ ⟨univ,subset_univ _,by rwa [Fourteen.total]⟩
  refine ⟨rfl,hZ,hA,hB,hC,hD,e A (.inl (ea.symm ▸ E.left)),e B (.inl (eb.symm ▸ E.right)),
    e C' (.inr (ec.symm ▸ F.left)),e D' (.inr (ed.symm ▸ F.right)),?_,?_,
    ac.1,ad.1,bc.1,bd.1,ac.2,ad.2,bc.2,bd.2⟩
  · change M.Y.Adj A.val B.val
    rw [ea,eb]; exact E.adj
  · change M.Y.Adj C'.val D'.val
    rw [ec,ed]; exact F.adj

private lemma reservation_four {z : M.Vert} (hz : M.demand z = 4) :
    (atCenter C.reservations z).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp,ep⟩ := mem_filter.mp hp
  obtain ⟨hq,eq⟩ := mem_filter.mp hq
  have rp := C.mem_res.mp hp
  have rq := C.mem_res.mp hq
  rw [ep] at rp
  rw [eq] at rq
  exact Prod.ext (C.reservation_unique hz rp rq) (ep.trans eq.symm)


namespace ReservationProof
variable {z : M.Vert} {X P : Finset M.Vert}

private structure Stage (M : LoadedMinFailure D) (X P : Finset M.Vert)
    (R : ProperChargedRestriction M) : Prop where
  size : P.card = X.card
  high : R.H ≤ 11 + (X.card : ℤ)
  verts : ∀ i, i ∈ R.fVerts ↔ i ∉ X ∧ i ∉ P
  charge : ∀ i : R.FVert, R.charge i = M.load i.val + degIn M.Y P i.val
  dem : ∀ i : R.FVert, R.cDemand i = M.demand i.val - degIn M.Y X i.val

variable {R : ProperChargedRestriction M}

private lemma Stage.single {x r : M.Vert} (hx : M.IsIsolatedUnit x)
    (xr : M.Y.Adj x r) (hl : M.load r < M.load x) :
    ∃ R, Stage M {x} {r} R := by
  obtain ⟨A,_,he,hv,hq,hd⟩ := Deletion.single M hx.1 xr hl
  refine ⟨A,by simp,by simp [he],by simpa using hv,?_,?_⟩
  · intro i; rw [UnitRoot.degIn_sum,sum_singleton]; exact hq i
  · intro i
    rw [hd,UnitRoot.degIn_sum,sum_singleton]
    split <;> simp

private lemma Stage.step (g : Stage M X P R) (n : X.card ≤ 3)
    {x r : M.Vert} (hx : M.IsIsolatedUnit x)
    (xr : M.Y.Adj x r) (hr : M.load r = 0)
    (xX : x ∉ X) (xP : x ∉ P) (rX : r ∉ X) (rP : r ∉ P)
    (uX : ∀ i ∈ X, M.IsUnitVert i) (h : degIn M.Y P r < M.load x) :
    ∃ A, Stage M (insert x X) (insert r P) A := by
  classical
  let u : R.FVert := ⟨x,(g.verts x).mpr ⟨xX,xP⟩⟩
  let v : R.FVert := ⟨r,(g.verts r).mpr ⟨rX,rP⟩⟩
  have hh := g.high
  have size := g.size
  have hq (j : R.FVert) : R.charge j ≤ 8 := by
    rw [g.charge,Fourteen.degIn_card]
    have := card_filter_le P (M.Y.Adj j.val)
    have := UnitRoot.five M j.val
    omega
  have cu : R.IsCUnit u := by
    have he : X.filter (M.Y.Adj x) = ∅ := filter_eq_empty_iff.mpr (fun i hi => hx.2 i (uX i hi))
    unfold ProperChargedRestriction.IsCUnit
    rw [g.dem,Fourteen.degIn_card]
    simp [u,he,show M.demand x = 1 from hx.1]
  have lt : R.charge v < R.charge u := by rw [g.charge,g.charge]; simp [v,u,hr]; omega
  obtain ⟨A,hA,hv,hb⟩ := Fourteen.lower_step R (r := v) (by omega) hq cu xr lt
  have lift (j : A.FVert) : ∃ i : R.FVert, j.val = i.val :=
    ⟨⟨_,((hv _).mp j.2).1⟩,rfl⟩
  refine ⟨A,by simp [card_insert_of_notMem,xX,rP,size],?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem xX]; omega
  · intro i
    rw [hv,g.verts]
    simp [u,v]; tauto
  · intro j
    obtain ⟨i,e⟩ := lift j
    rw [(hb j i e).1,g.charge,e,UnitRoot.degIn_sum,UnitRoot.degIn_sum,sum_insert rP]
    change _ + (if M.Y.Adj i.val r then 1 else 0) = _
    omega
  · intro j
    obtain ⟨i,e⟩ := lift j
    rw [(hb j i e).2,g.dem,e,UnitRoot.degIn_sum,UnitRoot.degIn_sum,sum_insert xX]
    change _ - (if M.Y.Adj i.val x then 1 else 0) = _
    split <;> omega

private structure Family (C : TwoLayerCompletion M) (z : M.Vert) (X : Finset M.Vert)
    (a b : M.Vert → M.Vert) : Prop where
  res : ∀ x ∈ X, C.Reservation x z
  edge : ∀ x ∈ X, EdgeData M x z (a x) (b x)

variable {C} {a b : M.Vert → M.Vert}
namespace Family
variable (f : Family C z X a b)
include f

private lemma iso {x} (hx : x ∈ X) : M.IsIsolatedUnit x := (f.res _ hx).2.2.1
private lemma load {x} (hx : x ∈ X) : 3 ≤ M.load x := (f.res _ hx).2.2.2.1
private lemma zx {x} (hx : x ∈ X) : M.Y.Adj z x := (f.res _ hx).2.2.2.2.2.2.2.1
private lemma restrict {Y} (sub : Y ⊆ X) : Family C z Y a b :=
  ⟨fun _ e => f.res _ (sub e),fun _ e => f.edge _ (sub e)⟩

private def Marks (M : LoadedMinFailure D) (z : M.Vert) (X P : Finset M.Vert)
    (a b : M.Vert → M.Vert) :=
  ∀ i ∈ P, ∃ x ∈ X, i ∈ outside M x z (a x) (b x)

private lemma add (g : Stage M X P R) (m : Marks M z X P a b)
    (n : X.card ≤ 3) {x r : M.Vert} (nx : x ∉ X) (res : C.Reservation x z)
    (hr : r ∈ outside M x z (a x) (b x)) (rp : r ∉ P)
    (lt : degIn M.Y P r < M.load x) :
    ∃ A, Stage M (insert x X) (insert r P) A ∧ Marks M z (insert x X) (insert r P) a b := by
  obtain ⟨_,_,adj,zero⟩ := mem_filter.mp hr
  have lo := res.2.2.2.1
  have xp : x ∉ P := by
    intro h
    obtain ⟨y,_,e⟩ := m x h
    have := (mem_filter.mp e).2.2.2
    omega
  have rx : r ∉ X := by intro e; have := f.load e; omega
  obtain ⟨A,hA⟩ := g.step n res.2.2.1 adj zero nx xp rx rp (fun _ e => (f.iso e).1) lt
  refine ⟨A,hA,?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|e
  · exact ⟨x,mem_insert_self _ _,hr⟩
  obtain ⟨y,hy,ey⟩ := m i e
  exact ⟨y,mem_insert_of_mem hy,ey⟩


private lemma three (n : X.card ≤ 3) {x r : M.Vert} (hx : x ∈ X)
    (hr : r ∈ outside M x z (a x) (b x)) :
    ∃ P R, Stage M X P R ∧ Marks M z X P a b ∧ r ∈ P := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : 1 < X.card
    · obtain ⟨y,hy,ne⟩ := exists_mem_ne h x
      have g := f.restrict (erase_subset y X)
      have e := card_erase_of_mem hy
      obtain ⟨P,R,hR,m,rP⟩ := ih (X.erase y) (erase_ssubset hy) g (by omega)
        (mem_erase.mpr ⟨ne.symm,hx⟩)
      have np := hR.size
      have ht : ¬ outside M y z (a y) (b y) ⊆ P := by
        intro hsub
        have := (f.edge _ hy).marks.trans (card_le_card hsub)
        omega
      obtain ⟨s,hs,ns⟩ := not_subset.mp ht
      have lt : degIn M.Y P s < M.load y := by
        rw [Fourteen.degIn_card]
        have := card_filter_le P (M.Y.Adj s)
        have := f.load hy
        omega
      obtain ⟨A,hA,m'⟩ := g.add hR m (by omega) (notMem_erase _ _) (f.res _ hy) hs ns lt
      rw [insert_erase hy] at hA m'
      exact ⟨_,A,hA,m',mem_insert_of_mem rP⟩
    · have e : {x} = X := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
        (by rw [card_singleton]; omega)
      obtain ⟨_,_,adj,zero⟩ := mem_filter.mp hr
      obtain ⟨A,hA⟩ := Stage.single (f.iso hx) adj (by have := f.load hx; omega)
      rw [e] at hA
      refine ⟨_,A,hA,?_,mem_singleton_self _⟩
      intro i hi
      rw [mem_singleton] at hi
      exact ⟨x,hx,hi.symm ▸ hr⟩

private lemma small (n : X.card ≤ 3) (hne : X.Nonempty) :
    ∃ P R, Stage M X P R ∧ Marks M z X P a b := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (f.edge _ hx).marks)
  obtain ⟨P,R,g,m,_⟩ := f.three n hx hr
  exact ⟨P,R,g,m⟩

private lemma finish (g : Stage M X P R) (m : Marks M z X P a b)
    (n : X.card = 3 ∨ X.card = 4) (hz : M.demand z = X.card + (2 : ℤ)) : False := by
  classical
  let pair (x : M.Vert) := ({a x,b x} : Finset M.Vert)
  let B := X.biUnion pair
  have sub : B ⊆ R.fVerts := by
    intro i hi
    obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
    obtain ⟨di,pi⟩ := (f.edge _ hx).mem hi
    refine (g.verts i).mpr ⟨fun e => nonunit di (f.iso e).1,fun e => ?_⟩
    obtain ⟨y,hy,h⟩ := m i e
    obtain ⟨_,hn,adj,_⟩ := mem_filter.mp h
    have eq := (pi y (f.iso hy).1).mp adj.symm
    subst y
    exact hn (mem_insert_of_mem hi)
  have dis (x) (hx : x ∈ X) (y) (hy : y ∈ X) (ne : x ≠ y) :
      Disjoint (pair x) (pair y) := by
    apply Finset.disjoint_left.mpr
    intro i h k
    exact ne ((((f.edge _ hy).mem k).2 x (f.iso hx).1).mp
      ((((f.edge _ hx).mem h).2 x (f.iso hx).1).mpr rfl))
  have count : B.card = X.card * 2 := by
    unfold B
    rw [card_biUnion (fun _ hx _ hy ne => dis _ hx _ hy ne)]
    have ee : ∀ i ∈ X, (pair i).card = 2 := fun _ hi => card_pair (f.edge _ hi).adj.ne
    simp [sum_congr rfl ee]
  have zmem : z ∈ R.fVerts := by
    refine (g.verts z).mpr ⟨fun e => (f.zx e).ne rfl,fun e => ?_⟩
    obtain ⟨_,_,h⟩ := m z e
    exact (mem_filter.mp h).2.1 (mem_insert_self _ _)
  let Z : R.FVert := ⟨z,zmem⟩
  let U := univ.filter fun w : R.FVert => w.val ∈ B
  have cu : U.card = B.card := by
    apply card_bij (fun w _ => w.val) (fun w h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Subtype.ext h)
    exact fun i hi => ⟨⟨i,sub hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  have fans : Fourteen.Fans R Z U := by
    constructor
    · unfold ProperChargedRestriction.IsCDouble
      rw [g.dem,Fourteen.degIn_card]
      change M.demand z - ((X.filter (M.Y.Adj z)).card : ℤ) = 2
      rw [filter_eq_self.mpr (fun _ hi => f.zx hi)]
      omega
    · intro w hw
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp (mem_filter.mp hw).2
      obtain ⟨_,e⟩ := (f.edge _ hx).orient h
      exact (mem_filter.mp e.left).2.1
    · intro w hw
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp (mem_filter.mp hw).2
      obtain ⟨dw,pw⟩ := (f.edge _ hx).mem h
      unfold ProperChargedRestriction.IsCUnit
      rw [g.dem,show M.demand w.val = 2 from dw,Fourteen.degIn_card,
        show X.filter (M.Y.Adj w.val) = {x} by
          ext y
          rw [mem_filter,mem_singleton]
          exact ⟨fun k => (pw y (f.iso k.1).1).mp k.2,by
            rintro rfl; exact ⟨hx,(pw _ (f.iso hx).1).mpr rfl⟩⟩]
      norm_num
    · intro w hw
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp (mem_filter.mp hw).2
      have aux : ∃ j ∈ pair x, M.Y.Adj w.val j := by
        simp only [pair,mem_insert,mem_singleton] at h
        rcases h with e|e
        · rw [e]; exact ⟨_,mem_insert_of_mem (mem_singleton_self _),(f.edge _ hx).adj⟩
        · rw [e]; exact ⟨_,mem_insert_self _ _,(f.edge _ hx).adj.symm⟩
      obtain ⟨j,hj,adj⟩ := aux
      have jB : j ∈ B := mem_biUnion.mpr ⟨x,hx,hj⟩
      refine ⟨⟨j,sub jB⟩,mem_filter.mpr ⟨mem_univ _,jB⟩,adj,?_⟩
      intro i hi wi
      obtain ⟨y,hy,k⟩ := mem_biUnion.mp (mem_filter.mp hi).2
      by_cases e : x = y
      · subst y
        apply Subtype.ext
        change i.val = j
        have := adj.ne
        have : w.val ≠ i.val := fun e => wi.ne (Subtype.ext e)
        simp only [pair,mem_insert,mem_singleton] at h k hj
        grind
      obtain ⟨_,ew⟩ := (f.edge _ hx).orient h
      obtain ⟨_,ei⟩ := (f.edge _ hy).orient k
      exact (edge_separation (f.iso hx) (f.iso hy) e (f.load hx) (f.load hy) ew ei wi).elim
  have := g.high
  rcases n with n|n
  · exact fans.six (by omega) (subset_univ _) (by rw [Fourteen.total]; omega)
  · exact fans.eight (by omega) (subset_univ _) (by rw [Fourteen.total]; omega)


private noncomputable def choices (M : LoadedMinFailure D) (z : M.Vert)
    (a b : M.Vert → M.Vert) (x : M.Vert) :=
  (outside M x z (a x) (b x)).filter M.IsDoubleVert

private lemma many {x} (hx : x ∈ X) :
    7 ≤ (choices M z a b x).card + M.load x := by
  classical
  have hr := f.res _ hx
  have he := hr.1
  have hx' := f.iso hx
  have dz := hr.2.2.2.2.2.1
  have edge := f.edge _ hx
  have hl := f.load hx
  have hh := C.lower_case he hx' (f.zx hx).symm (by rw [hr.2.2.2.2.2.2.1]; omega)
  have run := hh.resolve_left fun ht => hr.2.1 ht.deferred
  have sub : M.Y.neighborFinset x ⊆ choices M z a b x ∪
      (M.centers.filter (M.Y.Adj x)) ∪ {a x,b x} := by
    intro i hi
    rw [mem_neighborFinset] at hi
    by_cases hu : i ∈ ({a x,b x} : Finset M.Vert)
    · exact mem_union_right _ hu
    apply mem_union_left
    by_cases ht : 3 ≤ M.demand i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,hi⟩)
    have h1 : M.demand i ≠ 1 := fun e => hx'.2 i e hi
    have h2 := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i).1
    have hz : i ≠ z := by rintro rfl; omega
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      fun e => hu ((mem_insert.mp e).resolve_left hz),hi,run.unloaded i hi⟩,
      show M.demand i = 2 by omega⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_pair edge.adj.ne] at hc
  have := card_union_le (choices M z a b x) (M.centers.filter (M.Y.Adj x))
  have := he.2.2.2.2
  have := UnitRoot.unit_deg M hx'.1
  omega

private lemma pair_off {x y} (hx : x ∈ X) (hy : y ∈ X) (e : x ≠ y) :
    ∃ A : ProperChargedRestriction M, 9 ≤ A.fVerts.card ∧ A.H ≤ 13 ∧
      ∀ w ∈ choices M z a b x ∪ choices M z a b y,
        (¬ (M.Y.Adj x w ∧ M.Y.Adj y w)) ∧ ∃ i : A.FVert, i.val = w ∧ A.IsCUnit i := by
  classical
  have ex := f.edge _ hx
  have ey := f.edge _ hy
  obtain ⟨dx,px⟩ := ex.mem (mem_insert_self _ _)
  obtain ⟨dy,py⟩ := ey.mem (mem_insert_self _ _)
  have ix := f.iso hx
  have iy := f.iso hy
  have xa := ((px x ix.1).mpr rfl).symm
  have ya := ((py y iy.1).mpr rfl).symm
  have ne : a x ≠ a y := fun g => e ((py x ix.1).mp (g ▸ xa.symm))
  obtain ⟨A,hc,hh,hv,hd⟩ := Deletion.pair M ix iy e ne xa ya (f.load hx) (f.load hy)
    ex.zero ey.zero
  have big : 9 ≤ A.fVerts.card := by
    have h : deg M.Y (a x) < M.verts.card := by
      rw [← UnitRoot.size_eq,deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
      exact M.Y.degree_lt_card_verts _
    change (deg M.Y (a x) : ℤ) + M.load (a x) - 10 = 2 at dx
    rw [ex.zero] at dx
    omega
  refine ⟨A,big,hh,?_⟩
  intro w hw
  have q : M.IsDoubleVert w ∧ w ≠ a x ∧ w ≠ a y ∧ (M.Y.Adj x w ∨ M.Y.Adj y w) := by
    rcases mem_union.mp hw with h|h
    · obtain ⟨mw,dw⟩ := mem_filter.mp h
      obtain ⟨_,n,xw,_⟩ := mem_filter.mp mw
      exact ⟨dw,fun he => n (by simp [he]),fun he => e ((py x ix.1).mp (he ▸ xw.symm)),.inl xw⟩
    · obtain ⟨mw,dw⟩ := mem_filter.mp h
      obtain ⟨_,n,yw,_⟩ := mem_filter.mp mw
      exact ⟨dw,fun he => e.symm ((px y iy.1).mp (he ▸ yw.symm)),fun he => n (by simp [he]),.inr yw⟩
  obtain ⟨dw,h₁,h₂,hw'⟩ := q
  let i : A.FVert := ⟨w,(hv w).mpr ⟨fun g => nonunit dw (g.symm ▸ ix.1),
    fun g => nonunit dw (g.symm ▸ iy.1),h₁,h₂⟩⟩
  have hp : 1 ≤ A.cDemand i := A.pos_demands i
  have de := hd i
  rw [Fourteen.twoDeg M.Y e] at de
  change A.cDemand i = M.demand w - ↑((if M.Y.Adj x w then 1 else 0) +
    (if M.Y.Adj y w then 1 else 0) : ℕ) at de
  rw [show M.demand w = 2 from dw] at de
  suffices ¬ (M.Y.Adj x w ∧ M.Y.Adj y w) ∧ A.cDemand i = 1 from ⟨this.1,i,rfl,this.2⟩
  split_ifs at de <;> simp_all only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] <;>
    constructor <;> tauto


private lemma last_mark {x y r} (hx : x ∈ X) (hy : y ∈ X) (e : x ≠ y)
    (hr : r ∈ choices M z a b x) (ly : M.load y ≤ M.load x) :
    ∃ s ∈ choices M z a b y, M.load x ≥ 4 ∨ ¬ M.Y.Adj r s := by
  classical
  have ht := f.many hy
  have := UnitRoot.five M y
  by_cases h : 4 ≤ M.load x
  · obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (choices M z a b y).card by omega)
    exact ⟨s,hs,.inl h⟩
  by_contra! all
  obtain ⟨A,hc,hh,g⟩ := f.pair_off hx hy e
  obtain ⟨i,ei,ui⟩ := (g r (mem_union_left _ hr)).2
  let G := A.F.induce (A.cUnits : Set A.FVert)
  let v : ↥A.cUnits := ⟨i,mem_filter.mpr ⟨mem_univ _,ui⟩⟩
  let K := G.connectedComponentMk v
  let W := {u : ↥A.cUnits // G.connectedComponentMk u = K}
  let t : W → M.Vert := fun w => w.val.val.val
  have sub : choices M z a b y ⊆ univ.image t := by
    intro s hs
    obtain ⟨j,ej,uj⟩ := (g s (mem_union_right _ hs)).2
    let w : ↥A.cUnits := ⟨j,mem_filter.mpr ⟨mem_univ _,uj⟩⟩
    have a : G.Adj v w := by
      change M.Y.Adj i.val j.val
      rw [ei,ej]; exact (all s hs).2
    exact mem_image.mpr ⟨⟨w,ConnectedComponent.sound a.symm.reachable⟩,mem_univ _,ej⟩
  have bound : Nat.card W ≤ 3 := (excess_thirteen_unit_component_le_three M A hc hh).1 K
  have le := (card_le_card sub).trans card_image_le
  rw [Nat.card_eq_fintype_card] at bound
  rw [card_univ] at le
  omega

private lemma four (n : X.card = 4) :
    ∃ P R, Stage M X P R ∧ Marks M z X P a b := by
  classical
  obtain ⟨x,hx,mx⟩ := exists_max_image X M.load (card_pos.mp (by omega))
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < X.card by omega) x
  have := f.many hx
  have := UnitRoot.five M x
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (choices M z a b x).card by omega)
  obtain ⟨s,hs,u⟩ := f.last_mark hx hy ne.symm hr (mx y hy)
  have e : (X.erase x).card = 3 := by rw [card_erase_of_mem hx,n]
  have g := f.restrict (erase_subset x X)
  obtain ⟨P,R,hR,m,sp⟩ := g.three e.le (mem_erase.mpr ⟨ne,hy⟩) (mem_filter.mp hs).1
  have rp : r ∉ P := by
    intro hp
    obtain ⟨w,hw,h⟩ := m r hp
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    obtain ⟨_,_,_,g'⟩ := f.pair_off hx hw ne.symm
    exact (g' r (mem_union_left _ hr)).1
      ⟨(mem_filter.mp (mem_filter.mp hr).1).2.2.1,(mem_filter.mp h).2.2.1⟩
  have lt : degIn M.Y P r < M.load x := by
    rw [Fourteen.degIn_card]
    have := hR.size
    have := f.load hx
    rcases u with high|miss
    · have := card_filter_le P (M.Y.Adj r); omega
    have := card_lt_card (show P.filter (M.Y.Adj r) ⊂ P from
      ⟨filter_subset _ _,fun h => miss (mem_filter.mp (h sp)).2⟩)
    omega
  obtain ⟨A,hA,m'⟩ := g.add hR m e.le (notMem_erase _ _) (f.res _ hx) (mem_filter.mp hr).1 rp lt
  rw [insert_erase hx] at hA m'
  exact ⟨_,A,hA,m'⟩

private lemma exclude (n : X.card = 3 ∨ X.card = 4) (hz : M.demand z = X.card + (2 : ℤ)) :
    False := by
  obtain ⟨P,A,g,m⟩ := (show ∃ P R, Stage M X P R ∧ Marks M z X P a b by
    rcases n with h|h
    · exact f.small h.le (card_pos.mp (by omega))
    · exact f.four h)
  exact f.finish g m n hz

end Family
end ReservationProof


private lemma reservation_cap {z : M.Vert} (n : ℕ) (hn : n = 3 ∨ n = 4)
    (hz : M.demand z = n + (2 : ℤ)) : (atCenter C.reservations z).card < n := by
  classical
  rw [← Bookings.card_selected]
  by_contra! h
  obtain ⟨X,sub,count⟩ := exists_subset_card_eq h
  have res (x) (hx : x ∈ X) : C.Reservation x z :=
    C.mem_res.mp ((Bookings.mem_selected _ _ _).mp (sub hx))
  have choose (x : M.Vert) : ∃ a b, x ∈ X → EdgeData M x z a b := by
    by_cases hx : x ∈ X
    · obtain ⟨_,_,_,_,_,_,_,_,a,b,e,_⟩ := res _ hx
      exact ⟨a,b,fun _ => e⟩
    exact ⟨x,x,fun e => (hx e).elim⟩
  choose a b h using choose
  have g : ReservationProof.Family C z X a b := ⟨res,h⟩
  exact g.exclude (by omega) (by omega)


namespace Fourteen
variable {R : ProperChargedRestriction M} {U S T : Finset R.FVert} {i j k : R.FVert}

-- All unit sets used below are connected. Express connectedness by
-- closure under taking a neighbor in U, to make cascade release direct.
private structure Block (R : ProperChargedRestriction M) (U : Finset R.FVert) : Prop where
  unit : ∀ i ∈ U, R.IsCUnit i
  spread : ∀ X : Finset R.FVert, ∀ i ∈ U, i ∈ X →
    (∀ j ∈ U, ∀ k ∈ U, j ∈ X → R.F.Adj j k → k ∈ X) → U ⊆ X

private lemma Block.extend (g : Block R U) (ci : R.IsCUnit i) (hj : j ∈ U)
    (ij : R.F.Adj i j) : Block R (insert i U) := by
  refine ⟨?_,?_⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact ci
    · exact g.unit k e
  intro X v hv vx cl
  have ju : j ∈ insert i U := mem_insert_of_mem hj
  have sub : U ⊆ X := by
    have step := fun p hp q hq => cl p (mem_insert_of_mem hp) q (mem_insert_of_mem hq)
    rcases mem_insert.mp hv with rfl|e
    · exact g.spread X j hj (cl _ (mem_insert_self _ _) _ ju vx ij) step
    exact g.spread X v e vx step
  exact insert_subset (cl _ ju _ (mem_insert_self _ _) (sub hj) ij.symm) sub

private lemma Block.singleton (ci : R.IsCUnit i) : Block R {i} := by
  refine ⟨by simpa,?_⟩
  intro X j hj h _
  simp only [mem_singleton] at hj
  exact singleton_subset_iff.mpr (hj ▸ h)

private lemma Block.cascade (g : Block R U) (sub : U ⊆ T) (hi : i ∈ U)
    (hf : Failed R (T.erase i) (q R T)) (hq : ∀ j ∈ T \ U, q R T j ≤ 9) :
    ∃ A, U ⊆ A ∧ A ⊆ T ∧ R.piPot A + 12 ≤ R.piPot T := by
  classical
  obtain ⟨W,hw,hmin⟩ := ((T.erase i).powerset.filter fun W => Failed R W (q R T)).exists_min_image
    Finset.card ⟨T.erase i,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hf⟩⟩
  obtain ⟨hw,hf'⟩ := mem_filter.mp hw
  have he := mem_powerset.mp hw
  have wt := he.trans (erase_subset i T)
  have sep : U ⊆ T \ W := by
    apply g.spread _ i hi (mem_sdiff.mpr ⟨sub hi,fun h => (mem_erase.mp (he h)).1 rfl⟩)
    intro j _ k hk hj jk
    refine mem_sdiff.mpr ⟨sub hk,?_⟩
    intro kw
    have le : degIn R.F W k + q R T k ≤ 10 := by
      have := degIn_sdiff R.F wt k
      have := touch R hj jk.symm
      have eq := qeq R T k
      rw [show R.cDemand k = 1 from g.unit k hk] at eq
      omega
    have hh : Failed R (W.erase k) (q R T) :=
      Deletion.release_in R.F (q := q R T) hf' kw le
    exact (card_erase_lt_of_mem kw).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans he),hh⟩))
  obtain ⟨A,ha,X,hx,hu,_,le,_⟩ := obstruction R wt hf' (fun j hj =>
    ⟨hq _ (mem_sdiff.mpr ⟨wt hj,fun e => (mem_sdiff.mp (sep e)).2 hj⟩),le_rfl⟩)
  exact ⟨A,sep.trans (hu.trans hx),ha,le⟩

private structure Tight (R : ProperChargedRestriction M) (U S : Finset R.FVert) : Prop
    extends Block R U where
  sub : U ⊆ S
  many : 2 ≤ U.card
  minimal : ∀ A, U ⊆ A → R.piPot A ≤ R.piPot S → S.card ≤ A.card

namespace Tight
variable (g : Tight R U S)
include g

private lemma out (hi : i ∈ S \ U) : q R S i ≤ 5 := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have ht : R.piPot S < R.piPot (S.erase i) := lt_of_not_ge fun e =>
    (card_erase_lt_of_mem hi).not_ge (g.minimal _ (subset_erase.mpr ⟨g.sub,hn⟩) e)
  rw [erase R S _ hi] at ht
  omega

private lemma cap (us : U ⊆ T) (low : ∀ j ∈ T \ U, q R T j ≤ 9)
    (j) (hj : j ∈ T) : q R T j ≤ 10 := by
  by_cases ju : j ∈ U
  · have hn : ∃ k ∈ U, R.F.Adj j k := by
      by_contra! h
      have sub := g.spread {j} j ju (mem_singleton_self _) (by
        intro u _ w hw e uw
        rw [mem_singleton] at e
        exact (h _ hw (e ▸ uw)).elim)
      have := card_le_card sub
      rw [card_singleton] at this
      have := g.many; omega
    obtain ⟨k,hk,adj⟩ := hn
    have := touch R (us hk) adj
    have eq := qeq R T j
    rw [show R.cDemand j = 1 from g.unit _ ju] at eq
    omega
  exact (low j (mem_sdiff.mpr ⟨hj,ju⟩)).trans (by decide)


private lemma capS (j) (hj : j ∈ S) : q R S j ≤ 10 :=
  g.cap g.sub (fun _ e => (g.out e).trans (by decide)) j hj

private lemma pos : 1 ≤ S.card := by
  have := g.many
  have := card_le_card g.sub
  omega

private lemma exterior (hi : i ∈ U) (hj : j ∈ side R S U i) : q R S i ≤ q R S j := by
  classical
  obtain ⟨hj,ij⟩ := mem_filter.mp hj
  obtain ⟨js,jn⟩ := mem_sdiff.mp hj
  let T := S.erase j
  have ut : U ⊆ T := subset_erase.mpr ⟨g.sub,jn⟩
  have eq (w) : q R T w = q R S w + if R.F.Adj j w then 1 else 0 := by
    unfold T
    rw [← sdiff_singleton_eq_erase,qdiff R (singleton_subset_iff.mpr js),
      degIn_card,filter_singleton,adj_comm (u := w) (v := j)]
    split <;> simp
  have low (w) (hw : w ∈ T \ U) : q R T w ≤ 9 := by
    have := g.out (mem_sdiff.mpr ⟨(mem_erase.mp (mem_sdiff.mp hw).1).2,(mem_sdiff.mp hw).2⟩)
    rw [eq]; split <;> omega
  have bound := g.cap ut low
  by_contra! bad
  have hf := delete_full R (E := {i}) (initial R g.pos g.capS) g.capS js (by
    intro k ks jk
    have := bound k (mem_erase.mpr ⟨jk.ne',ks⟩)
    rw [eq,ite_eq_left jk] at this
    omega) (by simp) (by simp) (by simpa using And.intro ij.symm bad)
  have hf' : Failed R (T.erase i) (q R T) := by
    let p := chargeAfter R (q R S) j {i}
    have hl : degIn R.F T i + p i ≤ 10 := by
      have h := qeq R T i
      rw [eq,ite_eq_left ij.symm,show R.cDemand i = 1 from g.unit _ hi] at h
      simp [p,chargeAfter]; omega
    have he : (fun v : (↑(T.erase i) : Set R.FVert) => 10 - q R T v.val) =
        fun v => 10 - p v.val := by
      funext v
      simp [p,chargeAfter,eq,(mem_erase.mp v.property).1]
    unfold Failed
    rw [he]
    exact Deletion.release_in R.F (q := p) hf (ut hi) hl
  obtain ⟨A,ua,at',le⟩ := g.cascade ut hi hf' low
  unfold T at le
  rw [erase R _ _ js] at le
  exact (card_erase_lt_of_mem js).not_ge ((g.minimal _ ua (by omega)).trans (card_le_card at'))

private lemma clique (hi : i ∈ U) :
    R.F.IsClique (↑(insert i (side R S U i)) : Set R.FVert) := by
  classical
  rw [coe_insert,isClique_insert]
  refine ⟨?_,fun _ e _ => (mem_filter.mp e).2⟩
  intro r hr s hs ne
  obtain ⟨mr,ir⟩ := mem_filter.mp hr
  obtain ⟨ms,is'⟩ := mem_filter.mp hs
  have rs := (mem_sdiff.mp mr).1
  have ss := (mem_sdiff.mp ms).1
  have sub := insert_subset rs (singleton_subset_iff.mpr ss)
  let T := S \ {r,s}
  have us : U ⊆ T := by
    intro w hw
    exact mem_sdiff.mpr ⟨g.sub hw,by
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact (mem_sdiff.mp mr).2 hw
      · exact (mem_sdiff.mp ms).2 hw⟩
  have low (w) (hw : w ∈ T \ U) : q R T w ≤ 9 := by
    have := g.out (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hw).1).1,(mem_sdiff.mp hw).2⟩)
    unfold T
    rw [qdiff R sub,twoDeg R.F ne]
    split_ifs <;> omega
  by_contra hn
  have hf := marked_full R g.pos g.capS (g.sub hi) rs ss (g.unit _ hi) ir is' ne hn
    (by have := g.out mr; have := g.out ms; omega) (g.cap us low)
  obtain ⟨A,ua,at',le⟩ := g.cascade us hi hf low
  have hd := delta R sub
  rw [card_pair ne,← Nat.cast_sum] at hd
  unfold T at le
  exact (card_lt_card (show A ⊂ S from ⟨at'.trans sdiff_subset,fun e =>
    (mem_sdiff.mp (at' (e rs))).2 (by simp)⟩)).not_ge (g.minimal _ ua (by omega))


private lemma leaf_cost (hi : i ∈ U) (hd : degIn R.F U i = 1) :
    ∃ A, U.erase i ⊆ A ∧ R.piPot A + 4 ≤ R.piPot S := by
  classical
  let K := insert i (side R S U i)
  have ks : K ⊆ S := insert_subset (g.sub hi)
    (fun _ e => (mem_sdiff.mp (mem_filter.mp e).1).1)
  have hc := g.clique hi
  have hk : K.card ≤ 8 := clique_size R hc
  have ht : K.card + q R S i = 11 := by
    have := sideSize R g.sub (g.unit _ hi)
    unfold K
    rw [card_insert_of_notMem (fun h => (mem_filter.mp h).2.ne rfl)]
    omega
  have hsum := sum_le_sum (s := K) (f := fun _ => (q R S i : ℤ))
    (g := fun j => (q R S j : ℤ)) (fun j hj => by
      rcases mem_insert.mp hj with rfl|e
      · exact le_rfl
      · exact Int.ofNat_le.mpr (g.exterior hi e))
  rw [sum_const,nsmul_eq_mul] at hsum
  refine ⟨S \ K,?_,?_⟩
  · intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    exact mem_sdiff.mpr ⟨g.sub hj,fun e =>
      (mem_sdiff.mp (mem_filter.mp ((mem_insert.mp e).resolve_left ne)).1).2 hj⟩
  · have h := delta R ks
    rw [UnitRoot.clique_edges _ K hc] at h
    have := g.capS i (g.sub hi)
    have hk' : 1 ≤ K.card := by omega
    interval_cases K.card <;> norm_num [Nat.choose] at h hsum <;> omega

end Tight
end Fourteen


namespace Fourteen
variable {R : ProperChargedRestriction M} {U S : Finset R.FVert} {i j k : R.FVert}

private lemma Block.leaf (g : Block R U) (hi : i ∈ U)
    (hd : degIn R.F U i = 1) (us : U ⊆ S) :
    ∃ A, U.erase i ⊆ A ∧ R.piPot A + 4 ≤ R.piPot S := by
  classical
  obtain ⟨X,hX,m⟩ := (univ.filter fun A => U ⊆ A ∧ R.piPot A ≤ R.piPot S).exists_min_image
    Finset.card ⟨S,mem_filter.mpr ⟨mem_univ _,us,le_rfl⟩⟩
  obtain ⟨s,e⟩ := (mem_filter.mp hX).2
  have h2 : 2 ≤ U.card := by
    rw [degIn_card] at hd
    have := card_lt_card (show U.filter (R.F.Adj i) ⊂ U from
      ⟨filter_subset _ _,fun h => (mem_filter.mp (h hi)).2.ne rfl⟩)
    omega
  have t : Tight R U X :=
    ⟨g,s,h2,fun A ha he => m A (mem_filter.mpr ⟨mem_univ _,ha,he.trans e⟩)⟩
  obtain ⟨A,sub,h⟩ := t.leaf_cost hi hd
  exact ⟨A,sub,h.trans e⟩

private lemma Block.add_leaf (g : Block R U) (ci : R.IsCUnit i) (hj : j ∈ U)
    (ij : R.F.Adj i j) (ni : i ∉ U) (h : ∀ k ∈ U, R.F.Adj i k → k = j)
    (us : U ⊆ S) (is' : i ∈ S) :
    ∃ A, U ⊆ A ∧ R.piPot A + 4 ≤ R.piPot S := by
  classical
  have hd : degIn R.F (insert i U) i = 1 := by
    rw [degIn_card,show (insert i U).filter (R.F.Adj i) = {j} by
      ext k
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨e|e,ik⟩
        · exact (ik.ne' e).elim
        exact h _ e ik
      · rintro rfl; exact ⟨.inr hj,ij⟩,card_singleton]
  simpa only [erase_insert ni] using
    (g.extend ci hj ij).leaf (mem_insert_self _ _) hd (insert_subset is' us)

private lemma Block.star {z : R.FVert} (cz : R.IsCUnit z)
    (hu : ∀ i ∈ U, R.IsCUnit i) (hz : ∀ i ∈ U, R.F.Adj z i) : Block R (insert z U) := by
  refine ⟨?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|e
    · exact cz
    exact hu _ e
  intro X i hi e cl
  have zx : z ∈ X := by
    rcases mem_insert.mp hi with rfl|k
    · exact e
    exact cl _ (mem_insert_of_mem k) _ (mem_insert_self _ _) e (hz _ k).symm
  exact insert_subset zx (fun j hj =>
    cl _ (mem_insert_self _ _) _ (mem_insert_of_mem hj) zx (hz _ hj))

end Fourteen


namespace Deletion
open UnitRoot
variable (M)

-- Positive demands exclude singleton payments, so it suffices to check
-- survival on complements that omit at least two sites.
private lemma nonpay_large {A : Type*} [Fintype A] (G : SimpleGraph A)
    (p : A → ℕ) (hp : ∀ v, p v ≤ 10) (hf : GraphCapFails G (fun v => 10 - p v))
    (pos : ∀ v, 1 ≤ (deg G v : ℤ) + p v - 10)
    (hs : ∀ Z : Finset A, Z.card + 2 ≤ Fintype.card A →
      GraphCapSurvivesInt (G.induce (Z : Set A)) (fun i => ((10 - p i.val : ℕ) : ℤ))) :
    ∀ U, ¬ PaysDemands G U (fun v => (deg G v : ℤ) + p v - 10) := by
  classical
  intro U hu
  have hc : 2 ≤ U.card := by
    by_contra! h
    obtain ⟨v,hv⟩ := hu.1
    have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by rw [card_singleton]; omega)
    subst U
    let W := ({v} : Finset A)
    have : IsEmpty (G.induce (W : Set A)).edgeSet := by
      constructor
      intro e
      let d := (Fourteen.orient _).chooseDart e
      exact d.adj.ne (Subtype.ext ((mem_singleton.mp d.fst.property).trans
        (mem_singleton.mp d.snd.property).symm))
    obtain ⟨t,ht,le⟩ := hu.2 (Fourteen.orient (G.induce (W : Set A)))
    have he : t = 0 := by
      by_contra hn
      apply ht
      change (graphPolynomial (G.induce (W : Set A)) _).coeff _ = _
      simp [graphPolynomial,MvPolynomial.coeff_one,hn]
    have hle := le ⟨v,mem_singleton_self _⟩
    rw [he] at hle
    have : (deg G v : ℤ) + p v - 10 ≤ 0 := by simpa using hle
    exact (pos v).not_gt (by omega)
  let a : A → ℤ := fun v => (10 - p v : ℕ)
  have h : GraphCapSurvivesInt (G.induce (U : Set A)ᶜ) (fun v => a v.val) := by
    have aux (S : Set A) [Fintype S] (he : S = (Uᶜ : Finset A)) :
        GraphCapSurvivesInt (G.induce S) (fun v => a v.val) := by
      subst S
      convert! hs Uᶜ (by rw [card_compl]; have := card_le_univ U; omega) using 1
    exact aux _ (coe_compl U).symm
  have eq : (fun v => (deg G v : ℤ) - a v) = fun v => (deg G v : ℤ) + p v - 10 := by
    funext i; have := hp i; unfold a; omega
  have surv := (reciprocal_reversal_and_cut_gluing G).2.1 a U h (Or.inr (by rwa [eq]))
  obtain ⟨t,ht,ne⟩ := surv.2 (Fourteen.orient G)
  exact ne (hf _ t (fun v => Int.ofNat_le.mp (ht v)))

end Deletion


namespace Deletion
open UnitRoot
variable (M)

-- The optional set E records a second suppressed common spoke.
private lemma root_pair {x r s : M.Vert} (hx : M.IsIsolatedUnit x)
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (ne : r ≠ s)
    (S E : Finset M.Vert) (hv : ∀ i, i ∈ S ↔ i ≠ x ∧ i ≠ r ∧ i ≠ s)
    (hs : E ⊆ S) (hc : ∀ i ∈ E, M.IsCenterVert i ∧ M.Y.Adj i r)
    (hf : failsOn M S (fun i => M.load i + degIn M.Y {r,s} i - if i ∈ E then 1 else 0)) :
    ∃ R : ProperChargedRestriction M, R.fVerts = S ∧
      R.H ≤ 18 - (M.load r : ℤ) - M.load s - E.card ∧
      (∀ i : R.FVert, R.charge i = M.load i.val + degIn M.Y {r,s} i.val -
        if i.val ∈ E then 1 else 0) ∧
      ∀ i : R.FVert, R.cDemand i = M.demand i.val - (if M.Y.Adj i.val x then 1 else 0)
        - (if i.val ∈ E then 1 else 0) := by
  classical
  let p := fun i => M.load i + degIn M.Y {r,s} i - if i ∈ E then 1 else 0
  let G := subG M S
  have sb : Disjoint S {r,s} := by simp [disjoint_insert_right,hv]
  have sx : Disjoint (S ∪ {r,s}) {x} := by simp [hv,xr.ne,xs.ne]
  have hall : S ∪ {r,s} ∪ {x} = univ := by ext; simp [hv]; tauto
  have count := congrArg Finset.card hall
  rw [card_union_of_disjoint sx,card_union_of_disjoint sb,card_pair ne,card_singleton,
    card_univ,size_eq] at count
  have hq (i) : p i ≤ 10 := by
    have := five M i
    unfold p
    rw [Fourteen.twoDeg M.Y ne]
    split_ifs <;> omega
  have ep (i) : (p i : ℤ) = (M.load i : ℤ) + degIn M.Y {r,s} i -
      (if i ∈ E then 1 else 0) := by
    by_cases h : i ∈ E
    · have e := (hc _ h).2
      simp only [p,h,↓reduceIte,degIn_sum,sum_pair ne,e]; omega
    simp [p,h]
  have hd (v : ↥S) : deg G v + degIn M.Y {r,s} v.val +
      (if M.Y.Adj v.val x then 1 else 0) = deg M.Y v.val := by
    change deg (M.Y.induce (S : Set M.Vert)) v + _ + _ = _
    rw [deg_ind,← deg_univ,← hall]
    simp only [degIn_sum,sum_union sx,sum_union sb,sum_singleton]
  have hl (v : ↥S) : p v.val + deg G v ≤ deg D v.val.val := by
    have hh : M.load v.val + deg M.Y v.val ≤ deg D v.val.val := M.load_le_deg_loss _
    have := hd v
    unfold p; omega
  have eq (i : ↥S) : (deg G i : ℤ) + p i.val - 10 =
      M.demand i.val - (if M.Y.Adj i.val x then 1 else 0) - (if i.val ∈ E then 1 else 0) := by
    have d := hd i
    rw [ep]; unfold LoadedMinFailure.demand
    split_ifs at d ⊢ <;> omega
  have pos (v : ↥S) : 1 ≤ (deg G v : ℤ) + p v.val - 10 := by
    rw [eq]
    have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v.val).1
    have h (e : v.val ∈ E) : 3 ≤ M.demand v.val := (hc _ e).1
    have n (e : M.Y.Adj v.val x) : M.demand v.val ≠ 1 := fun g => hx.2 v.val g e.symm
    split_ifs <;> grind
  have hn : ∀ A, ¬ PaysDemands G A (fun i => (deg G i : ℤ) + p i.val - 10) := by
    apply nonpay_large G (fun i => p i.val) (fun v => hq _) hf pos
    intro Z hz
    let f : ↥Z ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    change Z.card + 2 ≤ Fintype.card ↥S at hz
    rw [Fintype.card_coe] at hz
    apply (restriction M (H := G.induce (Z : Set ↥S)) f (fun _ _ => Iff.rfl)
      (by change Fintype.card ↥Z < _; rw [Fintype.card_coe]; omega) p ?_ ?_).2
    · intro v
      have hm : deg (G.induce (Z : Set ↥S)) v ≤ deg G v.val :=
        Nat.card_le_card_of_injective (fun z => ⟨z.1.1,z.2⟩) (fun i j e =>
          Subtype.ext (Subtype.ext (congrArg (fun t : G.neighborSet v.val => t.val) e)))
      exact le_trans (Nat.add_le_add_left hm _) (hl v.val)
    · intro A ha
      have hsub : A ⊆ S := by
        intro v hv
        obtain ⟨w,rfl⟩ := ha v hv
        exact w.val.property
      have hcard : A.card ≤ Z.card := by
        have h : A ⊆ Z.image Subtype.val := by
          intro v hv
          obtain ⟨w,rfl⟩ := ha v hv
          exact mem_image.mpr ⟨w.val,w.property,rfl⟩
        exact (card_le_card h).trans card_image_le
      have hh := disjoint_of_subset_left hsub sb
      have h3 : 3 ≤ (univ \ (A ∪ {r,s})).card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,size_eq,card_union_of_disjoint hh,card_pair ne]
        omega
      apply le_trans _ (charged_budget M (univ \ (A ∪ {r,s})) {r,s} A (by omega)
        (card_pair ne).le (.inl h3) hh sdiff_disjoint)
      exact Nat.add_le_add_left (sum_le_sum fun _ _ => Nat.sub_le _ _) _
  let R : ProperChargedRestriction M := ⟨S,by omega,fun i => p i.val,fun _ => hq _,hl,pos,hn⟩
  refine ⟨R,rfl,?_,fun _ => rfl,eq⟩
  have hu : univ \ (S ∪ {r,s}) = {x} := by rw [← hall,union_sdiff_cancel_left sx]
  have hp : M.potential {x} = 5 := by
    have h := handshake_in M.Y {x}
    simp only [sum_singleton,degIn_sum] at h
    simp at h
    simp [LoadedMinFailure.potential,show M.demand x = 1 from hx.1]; omega
  have ht := complement_eq M (S ∪ {r,s})
  rw [hu,hp,edge_add M.Y S _ sb,sum_union sb,card_union_of_disjoint sb,card_pair ne,sum_pair ne] at ht
  change (inducedEdges M.Y S : ℤ) + (∑ v : ↥S, (p v.val : ℤ)) - 6 * (S.card : ℤ) ≤ _
  rw [← attach_eq_univ,sum_attach S (fun v => (p v : ℤ))]
  simp only [ep,sum_sub_distrib,sum_add_distrib,← Nat.cast_sum]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]
  have := upper M
  rw [← Nat.cast_sum] at ht
  omega

end Deletion


namespace Deletion
open UnitRoot
variable (M)

private lemma plain {x r s : M.Vert} (hx : M.IsIsolatedUnit x) (xr : M.Y.Adj x r)
    (xs : M.Y.Adj x s) (ne : r ≠ s) (hn : ¬ M.Y.Adj r s) :
    ∃ R : ProperChargedRestriction M,
      (∀ i, i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ r ∧ i ≠ s) ∧
      R.H ≤ 18 - (M.load r : ℤ) - M.load s ∧
      (∀ i : R.FVert, R.charge i = M.load i.val + degIn M.Y {r,s} i.val) ∧
      ∀ i : R.FVert, R.cDemand i = M.demand i.val - (if M.Y.Adj i.val x then 1 else 0) := by
  classical
  have hu : M.demand x = 1 := hx.1
  have hd : degIn M.Y univ x + M.load x = 11 := by
    rw [deg_univ]; unfold LoadedMinFailure.demand at hu; omega
  have hf := two_marks M (start M) (fun v => (five M v).trans (by decide))
    (mem_univ _) (mem_univ _) hd (mem_univ _) xr xs ne hn
    (by have := five M r; have := five M s; omega)
  let S := (((univ : Finset M.Vert).erase x).erase r).erase s
  have he : boost M (boost M M.load r) s = fun v => M.load v + degIn M.Y {r,s} v := by
    funext v
    simp only [boost,degIn_sum,sum_pair ne,add_assoc]
  rw [he] at hf
  have hv (i) : i ∈ S ↔ i ≠ x ∧ i ≠ r ∧ i ≠ s := by simp [S]; tauto
  obtain ⟨R,e,h,eq,dem⟩ := root_pair M hx xr xs ne S ∅ hv (empty_subset _) (by simp)
    (by simpa [S] using hf)
  exact ⟨R,by rwa [e],by simpa using h,by simpa using eq,by simpa using dem⟩

private lemma extra {x z r s : M.Vert} (hx : M.IsIsolatedUnit x) (hz : M.IsCenterVert z)
    (xz : M.Y.Adj x z) (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (zr : M.Y.Adj z r) (zs : M.Y.Adj z s) (ne : r ≠ s) (hn : ¬ M.Y.Adj r s) :
    ∃ R : ProperChargedRestriction M,
      (∀ i, i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ r ∧ i ≠ s) ∧
      R.H ≤ 17 - (M.load r : ℤ) - M.load s ∧
      (∀ i : R.FVert, R.charge i = M.load i.val + degIn M.Y {r,s} i.val -
        if i.val = z then 1 else 0) ∧
      ∀ i : R.FVert, R.cDemand i = M.demand i.val - (if M.Y.Adj i.val x then 1 else 0)
        - (if i.val = z then 1 else 0) := by
  classical
  have hf := merge_pair M (start M) (fun w => (five M w).trans (by decide))
    (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) ne hn xr xs zr zs xz
    (by have := five M r; have := five M s; omega)
  let T := ((univ : Finset M.Vert).erase r).erase s
  let S := T.erase x
  have hv (i) : i ∈ S ↔ i ≠ x ∧ i ≠ r ∧ i ≠ s := by simp [S,T]; tauto
  have zS := (hv z).mpr ⟨xz.ne',zr.ne,zs.ne⟩
  have dis : Disjoint T {r,s} := by simp [T,disjoint_insert_right]
  have hdeg : degIn M.Y T x + 2 = deg M.Y x := by
    have h : T ∪ {r,s} = univ := by ext; simp [T]; tauto
    rw [← deg_univ,← h,degIn_sum,degIn_sum,sum_union dis,sum_pair ne]
    simp [xr,xs]
  have gx := release M hf (show x ∈ T by simp [T,xr.ne,xs.ne]) (by
    have dx : (deg M.Y x : ℤ) + M.load x - 10 = 1 := hx.1
    change degIn M.Y T x + omitTwo M M.load r s x z x ≤ 10
    simp [omitTwo,xs]; omega)
  have hg : failsOn M S (fun w => M.load w + degIn M.Y {r,s} w - if w ∈ ({z} : Finset M.Vert) then 1 else 0) := by
    have eq : (fun w : ↥S => 10 - (M.load w.val + degIn M.Y {r,s} w.val -
        if w.val ∈ ({z} : Finset M.Vert) then 1 else 0)) =
        fun w => 10 - omitTwo M M.load r s x z w.val := by
      funext w
      have wx := ((hv w.val).mp w.property).1
      by_cases h : w.val = z
      · simp [omitTwo,h,zr,zs,degIn_sum,sum_pair ne]
      simp [omitTwo,h,wx,degIn_sum,sum_pair ne,add_assoc]
    exact (congrArg (GraphCapFails (subG M S)) eq).mpr gx
  obtain ⟨R,e,h,eq,dem⟩ := root_pair M hx xr xs ne S {z} hv
    (singleton_subset_iff.mpr zS) (by simpa using And.intro hz zr) hg
  rw [card_singleton] at h
  exact ⟨R,by rwa [e],by omega,by simpa using eq,by simpa using dem⟩

end Deletion


namespace Fourteen
variable (R : ProperChargedRestriction M)

-- The second deletion may leave a smaller minimal failure. Every edge
-- whose endpoints have residual demand at most one must survive intact.
private lemma lower_keep (hh : R.H ≤ 17) (le : ∀ j, R.charge j ≤ 8)
    {x r : R.FVert} (hx : R.IsCUnit x) (hr : R.F.Adj x r) (hl : R.charge r < R.charge x) :
    let d := fun v : R.FVert => R.cDemand v - (if R.F.Adj v x then 1 else 0 : ℤ)
    ∃ (A : ProperChargedRestriction M) (f : A.FVert → R.FVert),
      A.H ≤ R.H + 1 - R.charge r ∧
      (∀ i, (f i).val = i.val ∧ f i ≠ x ∧ f i ≠ r ∧ A.cDemand i ≤ d (f i)) ∧
      (14 < A.H → ∀ i, A.cDemand i = d (f i)) ∧
      ∀ i j, i ≠ x → i ≠ r → j ≠ x → j ≠ r → R.F.Adj i j →
        d i ≤ 1 → d j ≤ 1 → ∃ v, f v = i ∧ A.IsCUnit v := by
  intro d
  classical
  let T := univ.erase r
  let W := T.erase x
  have hq (i) : q R univ i = R.charge i := by rw [q,degIn_univ]; omega
  have hq' (i) : q R T i = R.charge i + (if R.F.Adj i r then 1 else 0) := by
    unfold T
    rw [← sdiff_singleton_eq_erase, qdiff R (singleton_subset_iff.mpr (mem_univ r)),hq,
      degIn_card,filter_singleton]
    split <;> simp
  have hf : Failed R univ R.charge := by
    rw [← funext hq]
    exact initial R (card_pos.mpr ⟨x,mem_univ _⟩) (fun i _ => by rw [hq]; have := le i; omega)
  have hf' := delete R (E := {x}) hf (fun i _ => (le i).trans (by decide))
    (mem_univ r) (by simp) (by simp) (by simpa using And.intro hr.symm hl)
  have hxt : x ∈ T := by simp [T,hr.ne]
  have hf'' : Failed R W (q R T) := by
    let p := chargeAfter R R.charge r {x}
    have bound : degIn R.F T x + p x ≤ 10 := by
      have e := qeq R T x
      rw [hq',ite_eq_left hr,show R.cDemand x = 1 from hx] at e
      simp [p,chargeAfter]; omega
    have eq : (fun i : (↑W : Set R.FVert) => 10 - q R T i.val) =
        fun i => 10 - p i.val := by
      funext i
      simp [p,chargeAfter,hq',(mem_erase.mp i.property).1,adj_comm (u := r)]
    unfold Failed
    rw [eq]
    exact Deletion.release_in R.F (q := p) hf' hxt bound
  have hwt : W ⊆ T := erase_subset _ _
  have h₀ (i) (_ : i ∈ W) : q R T i ≤ 9 ∧ q R T i ≤ q R W i := by
    have := mono R hwt i
    have := qeq R T i
    have := qeq R W i
    have := le i
    exact ⟨by rw [hq']; split <;> omega,by omega⟩
  obtain ⟨L,hw,hn,hpos,Z,hz,hbad⟩ := witness R hf'' h₀
  have hz' := hz.trans (hw.trans hwt)
  have he := delta R hz'
  rw [← Nat.cast_sum] at he
  have hT : R.piPot T = R.H + 6 - R.charge r := by
    unfold T
    rw [erase R _ _ (mem_univ _),total,hq]
  have ha : x ∈ T \ Z := mem_sdiff.mpr ⟨hxt,fun h => (mem_erase.mp (hw (hz h))).1 rfl⟩
  have hc : (T \ Z).card ≤ 2 := by
    by_contra! bad
    have := floor12 R (U := T \ Z) (by omega)
    omega
  have lt := hw.trans hwt
  have h2 : (T \ L).card ≤ 2 := le_trans (card_le_card (show T \ L ⊆ T \ Z from fun i hi =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2 (hz h)⟩)) hc
  have ht := delta R lt
  rw [← Nat.cast_sum] at ht
  have hxl : x ∈ T \ L := mem_sdiff.mpr ⟨hxt,fun h => (mem_erase.mp (hw h)).1 rfl⟩
  have h5 := (lower R _).1 ⟨x,hxl⟩
  have hc' : L = W ∨ R.piPot (T \ L) ≥ 9 := by
    by_cases h : 2 ≤ (T \ L).card
    · exact .inr ((lower R _).2.1 h)
    have := card_sdiff_add_card_eq_card lt
    have hc' : W.card = T.card - 1 := card_erase_of_mem hxt
    exact .inl (eq_of_subset_of_card_le hw (by omega))
  obtain ⟨A,e,val,ca,eq,charge,dem⟩ := restrict_nonpaying R (W := L) (p := q R T) (fun i hi => by
    have := mono R lt i
    have := qeq R T i
    have := qeq R L i
    exact ⟨(h₀ i (hw hi)).1,by omega⟩) hn hpos
  let f (v : A.FVert) := (e.symm v).val
  have dd (i) : d i = (degIn R.F W i : ℤ) + q R T i - 10 := by
    have h := degIn_sdiff R.F (singleton_subset_iff.mpr hxt) i
    rw [sdiff_singleton_eq_erase,degIn_card R.F {x},filter_singleton] at h
    have := qeq R T i
    unfold W d
    split_ifs at h ⊢ <;> simp at h <;> omega
  have df (i : A.FVert) : A.cDemand i = (degIn R.F L (f i) : ℤ) + q R T (f i) - 10 := by
    unfold f
    simpa only [RelIso.apply_symm_apply] using dem (e.symm i)
  have fe (i : L) : f (e i) = i.val := by simp [f]
  refine ⟨A,f,by omega,?_,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    have mem := hw j.property
    rw [fe]
    refine ⟨(val j).symm,(mem_erase.mp mem).1,(mem_erase.mp (mem_erase.mp mem).2).1,?_⟩
    rw [dem,dd]
    have := mono R hw j.val
    omega
  · intro big i
    have h : L = W := hc'.resolve_right (by omega)
    rw [df,dd,h]
  · intro i j ix ir jx jr ij di dj
    have ii : i ∈ W := by simp [W,T,ix,ir]
    have jj : j ∈ W := by simp [W,T,jx,jr]
    have il : i ∈ L := by
      by_contra h
      have jl : j ∉ L := by
        intro mem
        have := hpos _ mem
        have := touch R (mem_sdiff.mpr ⟨ii,h⟩) ij.symm
        have := degIn_sdiff R.F hw j
        rw [dd] at dj
        omega
      have hcard := card_le_card (insert_subset hxl (insert_subset
        (mem_sdiff.mpr ⟨hwt ii,h⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hwt jj,jl⟩))))
      simp [ix.symm,jx.symm,ij.ne] at hcard
      omega
    let v : L := ⟨i,il⟩
    refine ⟨e v,fe v,?_⟩
    have pos : 1 ≤ A.cDemand (e v) := A.pos_demands _
    unfold ProperChargedRestriction.IsCUnit
    rw [df,fe] at pos ⊢
    rw [dd] at di
    have := mono R hw v.val
    change (degIn R.F W v.val : ℤ) + q R T v.val - 10 ≤ 1 at di
    omega

end Fourteen

namespace Fourteen
variable (R : ProperChargedRestriction M)

private lemma square {x y a b : R.FVert}
    (hx : R.IsCUnit x) (hy : R.IsCUnit y) (ha : R.IsCUnit a) (hb : R.IsCUnit b)
    (hxy : x ≠ y) (hab : a ≠ b)
    (hxa : R.F.Adj x a) (hxb : R.F.Adj x b) (hya : R.F.Adj y a) (hyb : R.F.Adj y b) :
    R.F.Adj x y := by
  classical
  by_contra hn
  let U : Finset R.FVert := {x,y,a,b}
  let X : ↥U := ⟨x,by simp [U]⟩
  let Y : ↥U := ⟨y,by simp [U]⟩
  let A : ↥U := ⟨a,by simp [U]⟩
  let B : ↥U := ⟨b,by simp [U]⟩
  have hall (v : ↥U) : v = X ∨ v = Y ∨ v = B ∨ v = A := by
    have h := v.property
    simp only [U,mem_insert,mem_singleton] at h
    simp only [Subtype.ext_iff,X,Y,B,A]
    tauto
  apply R.nonpaying U
  refine ⟨by simp [U],fun ω => ?_⟩
  obtain ⟨t,ht,h1,_⟩ := Short.squarePay (R.F.induce (U : Set R.FVert)) X Y B A
    (fun e => hxy (congrArg Subtype.val e)) (fun e => hab.symm (congrArg Subtype.val e))
    hxb hxa hyb hya hn hall ω
  refine ⟨t,ht,?_⟩
  intro v
  have h : R.cDemand v.val = 1 := by
    rcases hall v with rfl|rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hb
    · exact ha
  change R.cDemand v.val ≤ ↑(t v)
  rw [h]
  exact_mod_cast h1 v

private lemma induced_tight {W : Finset R.FVert} (hc : 4 ≤ W.card) (h : R.piPot W ≤ 15) :
    ∃ (A : ProperChargedRestriction M) (f : R.F.induce (W : Set R.FVert) ≃g A.F),
      A.fVerts.card = W.card ∧ A.H = R.piPot W ∧
      (∀ i : W, A.charge (f i) = q R W i.val) ∧
      ∀ i : W, A.cDemand (f i) = R.cDemand i.val := by
  classical
  have hQ (i) (hi : i ∈ W) : q R W i ≤ 9 ∧ q R W i ≤ q R W i := by
    have := floor12 R (U := W.erase i) (by rw [card_erase_of_mem hi]; omega)
    rw [erase R _ _ hi] at this
    omega
  have hp (i) (_ : i ∈ W) : 11 ≤ degIn R.F W i + q R W i := by
    have : 1 ≤ R.cDemand i := R.pos_demands i
    have := qeq R W i
    omega
  have hn (Z) : ¬ PaysDemands (R.F.induce (W : Set R.FVert)) Z
      (fun i => (deg (R.F.induce (W : Set R.FVert)) i : ℤ) + q R W i.val - 10) := by
    let e : R.F.induce (W : Set R.FVert) ↪g R.F := Embedding.induce _
    intro hz
    apply R.nonpaying (Z.map e.toEmbedding)
    apply map_pay (c := R.cDemand) e
    have he : (fun i : W => R.cDemand (e i)) = fun i : W =>
        (deg (R.F.induce (W : Set R.FVert)) i : ℤ) + q R W i.val - 10 := by
      funext i
      change R.cDemand i.val = _
      rw [deg_induced,qeq]
      omega
    exact (congrArg (PaysDemands _ Z) he).mpr hz
  obtain ⟨A,f,_,ca,he,hp',hd⟩ := restrict_nonpaying R hQ hn hp
  refine ⟨A,f,ca,?_,hp',?_⟩
  · have e := delta R (Subset.rfl : W ⊆ W)
    rw [sdiff_self,bot_eq_empty,show R.piPot ∅ = 0 from by
      have := twice_edges_le R.F ∅
      simp at this
      simp [ProperChargedRestriction.piPot]; omega] at e
    rw [he,Nat.cast_sum]
    omega
  intro i
  rw [hd,qeq]; omega

-- At order eight, potential at most thirteen leaves at most two
-- vertices which are not universal units.
private lemma eight_dense {W : Finset R.FVert} (hc : W.card = 8) (h : R.piPot W ≤ 13) :
    6 ≤ (W.filter fun i => R.IsCUnit i ∧ ∀ j ∈ W, i ≠ j → R.F.Adj i j).card := by
  let P (i : R.FVert) := R.IsCUnit i ∧ ∀ j ∈ W, i ≠ j → R.F.Adj i j
  have step (i) (hi : i ∈ W) : (1 : ℤ) ≤
      2 * R.cDemand i - degIn R.F W i + 5 + (if P i then 1 else 0 : ℤ) := by
    have hsub : W.filter (R.F.Adj i) ⊆ W.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨(mem_filter.mp hj).2.ne',(mem_filter.mp hj).1⟩
    have hn : (W.erase i).card = 7 := by rw [card_erase_of_mem hi,hc]
    rw [degIn_card]
    have : 1 ≤ R.cDemand i := R.pos_demands i
    have le := card_le_card hsub
    split
    · omega
    next he =>
      by_contra! h'
      apply he
      refine ⟨show R.cDemand i = 1 by omega,?_⟩
      intro j hj ne
      have eq := eq_of_subset_of_card_le hsub (by omega)
      exact (mem_filter.mp (eq.symm ▸ mem_erase.mpr ⟨ne.symm,hj⟩ : j ∈ W.filter (R.F.Adj i))).2
  have hsum := sum_le_sum step
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,← Nat.cast_sum,
    sum_degIn, Nat.cast_mul,Nat.cast_ofNat,hc] at hsum
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one] at hsum
  unfold ProperChargedRestriction.piPot at h
  change 6 ≤ (W.filter P).card
  change 8 ≤ 2 * (∑ i ∈ W, R.cDemand i) - 2 * ↑(inducedEdges R.F W) + 8 * 5 +
    ((W.filter P).card : ℤ) * 1 at hsum
  omega

end Fourteen


namespace Fourteen
variable {R : ProperChargedRestriction M} {z b c d e : R.FVert}

private lemma fork (hz : R.IsCUnit z) (hb : R.IsCUnit b) (hc : R.IsCUnit c)
    (hd : R.IsCUnit d) (he : R.IsCUnit e)
    (zb : R.F.Adj z b) (zc : R.F.Adj z c) (zd : R.F.Adj z d) (ze : R.F.Adj z e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (bd' : ¬ R.F.Adj b d) (be' : ¬ R.F.Adj b e) (cd' : ¬ R.F.Adj c d)
    (ce' : ¬ R.F.Adj c e) (de' : ¬ R.F.Adj d e) : 20 ≤ R.H := by
  classical
  let U : Finset R.FVert := {z,b,c}
  have g : Block R U := Block.star (U := {b,c}) hz
    (by simp [hb,hc]) (by simp [zb,zc])
  have j : z ∈ U := mem_insert_self _ _
  have v := g.extend hd j zd.symm
  obtain ⟨S,sub,h⟩ := v.add_leaf he (mem_insert_of_mem j) ze.symm
    (by simp [U,de.symm,ze.ne',be.symm,ce.symm]) (by
      intro k hk ek
      simp only [U,mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl
      · exact (de' ek.symm).elim
      · rfl
      · exact (be' ek.symm).elim
      · exact (ce' ek.symm).elim) (subset_univ _) (mem_univ _)
  obtain ⟨T,sub',h'⟩ := g.add_leaf hd j zd.symm (by simp [U,zd.ne',bd.symm,cd.symm]) (by
    intro k hk dk
    simp only [U,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · rfl
    · exact (bd' dk.symm).elim
    · exact (cd' dk.symm).elim) (insert_subset_iff.mp sub).2 (insert_subset_iff.mp sub).1
  have ht := card_le_card sub'
  simp [U,card_insert_of_notMem,zb.ne,zc.ne,bc] at ht
  have := floor12 R (U := T) (by omega)
  rw [total] at h
  omega

private lemma star_four (hz : R.IsCUnit z) (hb : R.IsCUnit b) (hc : R.IsCUnit c)
    (hd : R.IsCUnit d) (he : R.IsCUnit e)
    (zb : R.F.Adj z b) (zc : R.F.Adj z c) (zd : R.F.Adj z d) (ze : R.F.Adj z e)
    (bc : R.F.Adj b c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (ce' : ¬ R.F.Adj c e) (de' : ¬ R.F.Adj d e)
    (hh : R.H ≤ 17) :
    14 < R.H ∧ 2 ≤ (univ.filter fun i => R.IsCUnit i ∧ i ≠ z ∧ i ≠ d ∧
      R.F.Adj b i ∧ R.F.Adj c i).card := by
  classical
  have be' : ¬ R.F.Adj b e := fun h => ce' (square R hc he hz hb ce zb.ne zc.symm
    bc.symm ze.symm h.symm)
  have bd' : R.F.Adj b d := by
    by_contra hn
    have n : ¬ R.F.Adj c d := fun h => hn (square R hb hd hz hc bd zc.ne
      zb.symm bc zd.symm h.symm)
    have := fork hz hb hc hd he zb zc zd ze bc.ne bd be cd ce de hn be' n ce' de'
    omega
  let U : Finset R.FVert := {z,b,c,d}
  have g : Block R U := Block.star (U := {b,c,d}) hz (by simp [hb,hc,hd]) (by simp [zb,zc,zd])
  obtain ⟨S,sub,h⟩ := g.add_leaf he (mem_insert_self _ _) ze.symm
    (by simp [U,ze.ne',be.symm,ce.symm,de.symm]) (by
      intro k hk ek
      simp only [U,mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl
      · rfl
      · exact (be' ek.symm).elim
      · exact (ce' ek.symm).elim
      · exact (de' ek.symm).elim) (subset_univ _) (mem_univ _)
  have n : U.card = 4 := by simp [U,card_insert_of_notMem,zb.ne,zc.ne,zd.ne,bc.ne,bd,cd]
  have ht : 4 ≤ S.card := n ▸ card_le_card sub
  rw [total] at h
  have low := floor12 R (U := S) (by omega)
  refine ⟨by omega,?_⟩
  by_cases high : 9 ≤ S.card
  · obtain ⟨A,f,ca,eq,_,dem⟩ := induced_tight R ht (by omega)
    let v : ∀ i, i ∈ U → ↥S := fun i hi => ⟨i,sub hi⟩
    have unit (i) (hi : i ∈ U) : A.IsCUnit (f (v i hi)) := by
      unfold ProperChargedRestriction.IsCUnit
      rw [dem]; exact g.unit i hi
    have ne {i j} {hi : i ∈ U} {hj : j ∈ U} (ij : i ≠ j) :
        f (v i hi) ≠ f (v j hj) := fun e => ij (congrArg Subtype.val (f.injective e))
    exfalso
    exact Deletion.no_four M A (by omega) (by omega) _ _ _ _
      (unit c (by simp [U])) (unit b (by simp [U])) (unit z (by simp [U])) (unit d (by simp [U]))
      (f.map_rel_iff.mpr bc.symm) (f.map_rel_iff.mpr zb.symm) (f.map_rel_iff.mpr zd)
      (ne (hi := by simp [U]) (hj := by simp [U]) zc.ne')
      (ne (hi := by simp [U]) (hj := by simp [U]) cd)
      (ne (hi := by simp [U]) (hj := by simp [U]) bd)
  have hc8 : S.card = 8 := by
    have hp := parabola R S
    interval_cases S.card <;> norm_num at hp <;> omega
  let T := S.filter fun i => R.IsCUnit i ∧ ∀ j ∈ S, i ≠ j → R.F.Adj i j
  have t : 6 ≤ T.card := eight_dense R hc8 (by omega)
  refine le_trans (b := (T \ U).card) (by have := le_card_sdiff U T; omega) (card_le_card ?_)
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨_,ci,all⟩ := mem_filter.mp hi
  have v (j) (hj : j ∈ U) : i ≠ j := fun e => hn (e ▸ hj)
  exact mem_filter.mpr ⟨mem_univ _,ci,v z (by simp [U]),v d (by simp [U]),
    (all b (sub (by simp [U])) (v b (by simp [U]))).symm,
    (all c (sub (by simp [U])) (v c (by simp [U]))).symm⟩

end Fourteen


namespace Mixed

private lemma erase {u x z a b r s : M.Vert} (E : EdgeData M u z a b)
    (hu : M.IsIsolatedUnit u) (up : 3 ≤ M.load u) (hx : M.IsIsolatedUnit x)
    (ux : u ≠ x) (hz : M.demand z = 4) (zu : M.Y.Adj z u) (xz : M.Y.Adj x z)
    (hr : M.IsDoubleVert r) (hs : M.IsDoubleVert s) (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (zr : M.Y.Adj z r) (zs : M.Y.Adj z s) (rs : r ≠ s) (nn : ¬ M.Y.Adj r s) :
    ∃ A : ProperChargedRestriction M, A.H ≤ 18 ∧
      (M.Y.Adj a r ∨ M.Y.Adj a s → A.H ≤ 17) ∧
      (∀ i : A.FVert, i.val ≠ r ∧ i.val ≠ s ∧ i.val ≠ a ∧ i.val ≠ u) ∧
      (14 < A.H → ∀ i : A.FVert, i.val ≠ z →
        A.cDemand i = M.demand i.val - (if M.Y.Adj i.val x then 1 else 0) -
          (if M.Y.Adj i.val u then 1 else 0)) ∧
      (∃ Z : A.FVert, Z.val = z ∧ A.IsCUnit Z) ∧
      (∃ B : A.FVert, B.val = b ∧ A.IsCUnit B) ∧
      ∀ w, M.IsDoubleVert w → M.Y.Adj x w → M.Y.Adj z w → w ≠ r → w ≠ s →
        ∃ W : A.FVert, W.val = w ∧ A.IsCUnit W := by
  classical
  have hzc : M.IsCenterVert z := by unfold LoadedMinFailure.IsCenterVert; omega
  obtain ⟨R,hv,hh,hq,hd⟩ := Deletion.extra M hx hzc xz xr xs zr zs rs nn
  obtain ⟨ha,pa⟩ := E.mem (mem_insert_self _ _)
  obtain ⟨hb,pb⟩ := E.mem (mem_insert_of_mem (mem_singleton_self _))
  have ua := ((pa u hu.1).mpr rfl).symm
  have ub := ((pb u hu.1).mpr rfl).symm
  have za := (mem_filter.mp E.left).2.1
  have zb := (mem_filter.mp E.right).2.1
  have na : ¬ M.Y.Adj a x := fun h => ux.symm ((pa x hx.1).mp h)
  have nb : ¬ M.Y.Adj b x := fun h => ux.symm ((pb x hx.1).mp h)
  let U : R.FVert := ⟨u,(hv u).mpr ⟨ux,fun e => nonunit hr (e ▸ hu.1),
    fun e => nonunit hs (e ▸ hu.1)⟩⟩
  let Z : R.FVert := ⟨z,(hv z).mpr ⟨xz.ne',zr.ne,zs.ne⟩⟩
  let P : R.FVert := ⟨a,(hv a).mpr ⟨fun e => nonunit ha (e.symm ▸ hx.1),
    fun e => na (e.symm ▸ xr.symm),fun e => na (e.symm ▸ xs.symm)⟩⟩
  let B : R.FVert := ⟨b,(hv b).mpr ⟨fun e => nonunit hb (e.symm ▸ hx.1),
    fun e => nb (e.symm ▸ xr.symm),fun e => nb (e.symm ▸ xs.symm)⟩⟩
  have cu : R.IsCUnit U := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [U,hu.2 x hx.1,zu.ne',show M.demand u = 1 from hu.1]
  have le (w) : R.charge w ≤ 8 := by
    rw [hq, UnitRoot.degIn_sum,sum_pair rs]
    have := UnitRoot.five M w.val
    split_ifs <;> omega
  have hl : R.charge P < R.charge U := by
    rw [hq,hq,UnitRoot.degIn_sum,sum_pair rs]
    simp only [U,P,zu.ne',E.zero,ite_false]
    split_ifs <;> omega
  obtain ⟨A,f,hH,mem,dem,keep⟩ := Fourteen.lower_keep R (by omega) le cu
    (show R.F.Adj U P from ua) hl
  have translate {i j : R.FVert} (nu : i ≠ U) (np : i ≠ P) (mu : j ≠ U) (mp : j ≠ P)
      (ij : R.F.Adj i j)
      (di : R.cDemand i - (if R.F.Adj i U then 1 else 0 : ℤ) ≤ 1)
      (dj : R.cDemand j - (if R.F.Adj j U then 1 else 0 : ℤ) ≤ 1) :
      ∃ I : A.FVert, I.val = i.val ∧ A.IsCUnit I := by
    obtain ⟨I,e,c⟩ := keep i j nu np mu mp ij di dj
    exact ⟨I,(mem I).1.symm.trans (congrArg Subtype.val e),c⟩
  have dz : R.cDemand Z - (if R.F.Adj Z U then 1 else 0 : ℤ) ≤ 1 := by
    rw [hd,ite_eq_left (show R.F.Adj Z U from zu)]; simp [Z,hz,xz.symm]
  have db : R.cDemand B - (if R.F.Adj B U then 1 else 0 : ℤ) ≤ 1 := by
    rw [hd,ite_eq_left (show R.F.Adj B U from ub.symm)]
    simp [B,nb,zb.ne',show M.demand b = 2 from hb]
  have nz : Z ≠ U := fun e => zu.ne (congrArg Subtype.val e)
  have nz' : Z ≠ P := fun e => za.ne (congrArg Subtype.val e)
  have nB : B ≠ U := fun e => ub.ne' (congrArg Subtype.val e)
  have nB' : B ≠ P := fun e => E.adj.ne' (congrArg Subtype.val e)
  refine ⟨A,by omega,?_,?_,?_,translate nz nz' nB nB' zb dz db,
    translate nB nB' nz nz' zb.symm db dz,?_⟩
  · intro hit
    rw [hq,UnitRoot.degIn_sum,sum_pair rs] at hH
    simp only [P,za.ne',ite_false] at hH
    rcases hit with h|h <;> rw [ite_eq_left h] at hH <;> omega
  · intro i
    obtain ⟨e,nu,np,_⟩ := mem i
    rw [← e]
    exact ⟨((hv _).mp (f i).property).2.1,((hv _).mp (f i).property).2.2,
      fun h => np (Subtype.ext h),fun h => nu (Subtype.ext h)⟩
  · intro h i ne
    rw [dem h i]
    dsimp only
    rw [hd, ← (mem i).1]
    have no : (f i).val ≠ z := (mem i).1.symm ▸ ne
    rw [ite_eq_right no,sub_zero]
    rfl
  intro w hw xw _zw nr ns
  let W : R.FVert := ⟨w,(hv w).mpr ⟨xw.ne',nr,ns⟩⟩
  apply translate (i := W) (j := Z) (fun e => nonunit hw
    ((show w = u from congrArg Subtype.val e).symm ▸ hu.1))
    (fun e => na ((show w = a from congrArg Subtype.val e) ▸ xw.symm)) nz nz' _zw.symm _ dz
  rw [hd]
  simp only [W,show M.demand w = 2 from hw, xw.symm,ite_true]
  split_ifs <;> omega

end Mixed


namespace Mixed

set_option maxHeartbeats 1000000 in
private lemma incompatible {u x z a b r s : M.Vert} {L N : Finset M.Vert}
    (E : EdgeData M u z a b) (hu : C.ShortRuns u) (up : 3 ≤ M.load u)
    (hx : M.IsIsolatedUnit x) (ux : u ≠ x) (hz : M.demand z = 4)
    (zu : M.Y.Adj z u) (xz : M.Y.Adj x z)
    (ct : (M.centers.filter (M.Y.Adj x)).card = 2)
    (dis : Disjoint L N) (ln : L.card = 3) (nn : N.card = 3)
    (anti : IsAnticomplete M.Y L N)
    (good : ∀ w ∈ L ∪ N, M.IsDoubleVert w ∧ M.Y.Adj x w ∧ M.Y.Adj z w)
    (cl : ∀ w ∈ L ∪ N, ∀ v, M.IsDoubleVert v → M.Y.Adj x v → M.Y.Adj w v → v ∈ L ∪ N)
    (rl : r ∈ L) (sn : s ∈ N)
    (choice : ∀ w ∈ L ∪ N, M.Y.Adj b w → M.Y.Adj a r ∨ M.Y.Adj a s) : False := by
  classical
  obtain ⟨dr,xr,zr⟩ := good r (mem_union_left _ rl)
  obtain ⟨ds,xs,zs⟩ := good s (mem_union_right _ sn)
  have rs : r ≠ s := fun eq => disjoint_left.mp dis rl (eq ▸ sn)
  obtain ⟨A,hH,hH',hv,dem,⟨Z,ez,cz⟩,⟨B,eb,cb⟩,lift⟩ :=
    erase E hu.iso up hx ux hz zu xz dr ds xr xs zr zs rs (anti rl sn)
  obtain ⟨ha,pa⟩ := E.mem (mem_insert_self _ _)
  obtain ⟨hb,pb⟩ := E.mem (mem_insert_of_mem (mem_singleton_self _))
  have ua := ((pa u hu.iso.1).mpr rfl).symm
  have ub := ((pb u hu.iso.1).mpr rfl).symm
  have zb : A.F.Adj Z B := by
    change M.Y.Adj Z.val B.val
    rw [ez,eb]; exact (mem_filter.mp E.right).2.1
  let T := (L ∪ N).erase r |>.erase s
  have mem (w) (hw : w ∈ T) : w ∈ L ∪ N :=
    mem_of_mem_erase (mem_of_mem_erase hw)
  have vl (w) (hw : w ∈ T) : ∃ W : A.FVert, W.val = w ∧ A.IsCUnit W := by
    obtain ⟨dw,xw,zw⟩ := good w (mem w hw)
    exact lift w dw xw zw (mem_erase.mp (mem_of_mem_erase hw)).1 (mem_erase.mp hw).1
  choose f val unit using vl
  have ad (w) (hw : w ∈ T) : A.F.Adj Z (f w hw) := by
    change M.Y.Adj Z.val (f w hw).val
    rw [val,ez]; exact (good _ (mem _ hw)).2.2
  have ne (w) (hw : w ∈ T) : B ≠ f w hw := by
    intro eq
    have h : b = w := eb.symm.trans ((congrArg Subtype.val eq).trans (val _ _))
    exact ux.symm ((pb x hx.1).mp (h.symm ▸ (good w (mem w hw)).2.1.symm))
  have inj {v w} {hv : v ∈ T} {hw : w ∈ T} (e : f v hv = f w hw) : v = w :=
    (val v hv).symm.trans ((congrArg Subtype.val e).trans (val w hw))
  have miss {v w} {hv : v ∈ T} {hw : w ∈ T} (e : ¬ M.Y.Adj v w) :
      ¬ A.F.Adj (f v hv) (f w hw) := by
    change ¬ M.Y.Adj (f v hv).val (f w hw).val
    rwa [val,val]
  have blocked (c d e) (hc : c ∈ T) (hd : d ∈ T) (he : e ∈ T)
      (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
      (mc : ¬ M.Y.Adj c e) (md : ¬ M.Y.Adj d e)
      (side : ∀ w ∈ T, M.Y.Adj c w → w = d) : ¬ A.F.Adj B (f c hc) := by
    intro hit
    have bc : M.Y.Adj b c := by
      rw [← eb,← val c hc]; exact hit
    have low := hH' (choice c (mem _ hc) bc)
    obtain ⟨large,h⟩ := Fourteen.star_four cz cb (unit _ hc) (unit _ hd) (unit _ he)
      zb (ad _ hc) (ad _ hd) (ad _ he) hit (ne _ hd) (ne _ he)
      (fun eq => cd (inj eq)) (fun eq => ce (inj eq)) (fun eq => de (inj eq)) (miss mc) (miss md) low
    have cen (i : A.FVert) (hi : A.IsCUnit i ∧ i ≠ Z ∧ i ≠ f d hd ∧
        A.F.Adj B i ∧ A.F.Adj (f c hc) i) :
        i.val ∈ (M.centers.filter (M.Y.Adj x)).erase z := by
      obtain ⟨ci,nz,nd,bi,wi⟩ := hi
      have iz : i.val ≠ z := fun eq => nz (Subtype.ext (eq.trans ez.symm))
      have ib : M.Y.Adj b i.val := eb ▸ (show M.Y.Adj B.val i.val from bi)
      have ic : M.Y.Adj c i.val := val c hc ▸ (show M.Y.Adj (f c hc).val i.val from wi)
      have nw : i.val ∉ T := by
        intro it
        exact nd (Subtype.ext ((side _ it ic).trans (val d hd).symm))
      have eq := dem large i iz
      rw [show A.cDemand i = 1 from ci] at eq
      have nu : M.demand i.val ≠ 1 := fun h => (hv i).2.2.2 ((pb i.val h).mp ib)
      have ndw : M.demand i.val ≠ 2 := by
        intro h
        by_cases xw : M.Y.Adj i.val x
        · exact nw (mem_erase.mpr ⟨(hv i).2.1,mem_erase.mpr ⟨(hv i).1,
            cl c (mem _ hc) i.val h xw.symm ic⟩⟩)
        have uw : M.Y.Adj i.val u := by split_ifs at eq <;> first | assumption | omega
        exact (hv i).2.2.1 (hu.matching b i.val a ub uw.symm ua hb h ha ib E.adj.symm)
      have xw : M.Y.Adj i.val x := by split_ifs at eq <;> first | assumption | omega
      refine mem_erase.mpr ⟨iz,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,xw.symm⟩⟩
      unfold LoadedMinFailure.IsCenterVert
      split_ifs at eq <;> omega
    have zmem : z ∈ M.centers.filter (M.Y.Adj x) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,show 3 ≤ M.demand z by omega⟩,xz⟩
    have upper := card_le_card_of_injOn (fun i : A.FVert => i.val)
      (s := univ.filter fun i => A.IsCUnit i ∧ i ≠ Z ∧ i ≠ f d hd ∧ A.F.Adj B i ∧ A.F.Adj (f c hc) i)
      (t := (M.centers.filter (M.Y.Adj x)).erase z)
      (fun i hi => cen i (mem_filter.mp hi).2) (fun _ _ _ _ eq => Subtype.ext eq)
    rw [card_erase_of_mem zmem,ct] at upper
    exact (by decide : ¬ 2 ≤ 2 - 1) (h.trans upper)
  obtain ⟨c,d,cd,eqL⟩ := card_eq_two.mp (show (L.erase r).card = 2 by rw [card_erase_of_mem rl,ln])
  obtain ⟨e,k,ek,eqN⟩ := card_eq_two.mp (show (N.erase s).card = 2 by rw [card_erase_of_mem sn,nn])
  have lc : c ∈ L.erase r := by simp [eqL]
  have ld : d ∈ L.erase r := by simp [eqL]
  have re : e ∈ N.erase s := by simp [eqN]
  have rk : k ∈ N.erase s := by simp [eqN]
  have dl {v w} (l : v ∈ L.erase r) (n : w ∈ N.erase s) : v ≠ w :=
    fun eq => disjoint_left.mp dis (mem_of_mem_erase l) (eq ▸ mem_of_mem_erase n)
  have al {v w} (l : v ∈ L.erase r) (n : w ∈ N.erase s) : ¬ M.Y.Adj v w :=
    anti (mem_of_mem_erase l) (mem_of_mem_erase n)
  have tl {v} (l : v ∈ L.erase r) : v ∈ T := by
    obtain ⟨nr,m⟩ := mem_erase.mp l
    exact mem_erase.mpr ⟨fun e => disjoint_left.mp dis m (e ▸ sn),
      mem_erase.mpr ⟨nr,mem_union_left _ m⟩⟩
  have tr {w} (n : w ∈ N.erase s) : w ∈ T := by
    obtain ⟨ns,m⟩ := mem_erase.mp n
    exact mem_erase.mpr ⟨ns,mem_erase.mpr ⟨fun e => disjoint_left.mp dis rl (e ▸ m),
      mem_union_right _ m⟩⟩
  have side {v w} (l : v ∈ L.erase r) (eq : L.erase r = {v,w}) (i) (hi : i ∈ T)
      (vi : M.Y.Adj v i) : i = w := by
    rcases mem_union.mp (mem i hi) with m|m
    · have it := mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hi)).1,m⟩
      rw [eq] at it; exact (mem_insert.mp it).resolve_left vi.ne' |> mem_singleton.mp
    exact (anti (mem_of_mem_erase l) m vi).elim
  have opp (i) (hi : i ∈ T) (ei : M.Y.Adj e i) : i = k := by
    rcases mem_union.mp (mem i hi) with m|m
    · exact (anti m (mem_of_mem_erase re) ei.symm).elim
    have it := mem_erase.mpr ⟨(mem_erase.mp hi).1,m⟩
    rw [eqN] at it; exact (mem_insert.mp it).resolve_left ei.ne' |> mem_singleton.mp
  have bc := blocked c d e (tl lc) (tl ld) (tr re) cd (dl lc re) (dl ld re)
    (al lc re) (al ld re) (side lc eqL)
  have bd := blocked d c e (tl ld) (tl lc) (tr re) cd.symm (dl ld re) (dl lc re)
    (al ld re) (al lc re) (side ld (eqL.trans (pair_comm _ _)))
  have be := blocked e k c (tr re) (tr rk) (tl lc) ek (dl lc re).symm (dl lc rk).symm
    (fun h => al lc re h.symm) (fun h => al lc rk h.symm) opp
  have := Fourteen.fork cz (unit c (tl lc)) (unit d (tl ld)) cb (unit e (tr re))
    (ad _ (tl lc)) (ad _ (tl ld)) zb (ad _ (tr re)) (fun h => cd (inj h)) (ne _ _).symm
    (fun h => dl lc re (inj h)) (ne _ _).symm (fun h => dl ld re (inj h)) (ne _ _)
    (fun h => bc h.symm) (miss (al lc re)) (fun h => bd h.symm) (miss (al ld re)) be
  omega

end Mixed


namespace Merge
open Polynomial UnitRoot
variable {A R : Type*} [Fintype A] [CommRing R] {G : SimpleGraph A}

-- Multiply by the internal edge product before division. This allows
-- interpolation even when the differences are zero divisors.
private noncomputable def inner (ω : EdgeOrientation G) (z : A → R) (T : Finset A) : R :=
  ∏ e : G.edgeSet with (ω.chooseDart e).fst ∈ T ∧ (ω.chooseDart e).snd ∈ T,
    (z (ω.chooseDart e).fst - z (ω.chooseDart e).snd)

private lemma inner_dvd (ω : EdgeOrientation G) (z : A → R) (T : Finset A) :
    inner ω z T ∣ gval ω z :=
  Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

private lemma inner_step (ω : EdgeOrientation G) (z : A → R) {i : A} {T : Finset A}
    (hn : i ∉ T) (hc : ∀ j ∈ T, G.Adj i j) :
    (∏ j ∈ T, (z i - z j)) * inner ω z T ∣ inner ω z (insert i T) := by
  classical
  let P (S : Finset A) := univ.filter fun e : G.edgeSet =>
    (ω.chooseDart e).fst ∈ S ∧ (ω.chooseDart e).snd ∈ S
  let D := P (insert i T) \ P T
  let p := fun e => z (ω.chooseDart e).fst - z (ω.chooseDart e).snd
  have sub : P T ⊆ P (insert i T) := by
    intro e h
    obtain ⟨m,a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨m,mem_insert_of_mem a,mem_insert_of_mem b⟩
  change _ * (∏ e ∈ P T, p e) ∣ ∏ e ∈ P (insert i T), p e
  rw [← prod_sdiff sub]
  apply mul_dvd_mul_right
  let f (j : T) : G.edgeSet := ⟨s(i,j.val),hc _ j.property⟩
  have inj : Function.Injective f := by
    intro a b e
    have h : i ≠ b.val := (hc _ b.property).ne
    simpa [f,h] using congrArg Subtype.val e
  have ff (j : T) : f j ∈ D ∧ z i - z j.val ∣ p (f j) := by
    have e : s((ω.chooseDart (f j)).fst,(ω.chooseDart (f j)).snd) = s(i,j.val) :=
      ω.edge_eq _
    rcases Sym2.eq_iff.mp e with ⟨h,k⟩|⟨h,k⟩
    · simp [D,P,p,h,k,hn,j.property]
    · refine ⟨by simp [D,P,h,k,hn,j.property],-1,?_⟩
      unfold p; rw [h,k]; ring
  rw [prod_subtype T (p := fun j => j ∈ T) (fun _ => Iff.rfl)]
  let g : T ↪ G.edgeSet := ⟨f,inj⟩
  have le : univ.map g ⊆ D := by
    intro e he
    obtain ⟨j,_,rfl⟩ := mem_map.mp he
    exact (ff j).1
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ p le)
  rw [prod_map]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => (ff j).2

private lemma interpolate (ω : EdgeOrientation G) (z : A → R) (P : R[X])
    (K L : Finset A) (hd : Disjoint K L) (hc : G.IsClique (↑(K ∪ L) : Set A))
    (hz : ∀ i ∈ K, P.eval (z i) * ∏ j ∈ L, (z i - z j) = 0) :
    ∃ Q : R[X], P * Polynomial.C (inner ω z (K ∪ L)) =
      Q * (∏ i ∈ K, (X - Polynomial.C (z i))) * Polynomial.C (inner ω z (K ∪ L)) := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨P,by simp⟩
  | @insert i K hi ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union] at hc ⊢
    have hn : i ∉ K ∪ L := by simp [hi,hd.1]
    have hh := inner_step ω z hn (fun j hj =>
      hc (mem_insert_self _ _) (mem_insert_of_mem hj) (fun e => hn (e ▸ hj)))
    obtain ⟨B,hB⟩ := id hh
    obtain ⟨Q,hQ⟩ := ih hd.2 (hc.subset (by simp)) (fun j hj => hz j (mem_insert_of_mem hj))
    have e := congrArg (Polynomial.eval (z i)) hQ
    simp only [eval_mul,eval_C,Polynomial.eval_prod,eval_sub,eval_X] at e
    have root : Q.eval (z i) * inner ω z (insert i (K ∪ L)) = 0 := by
      rw [hB,prod_union hd.2]
      calc
        _ = (Q.eval (z i) * (∏ j ∈ K, (z i - z j)) * inner ω z (K ∪ L)) *
            (∏ j ∈ L, (z i - z j)) * B := by ring
        _ = _ := by rw [← e,mul_right_comm (P.eval _),hz _ (mem_insert_self _ _),zero_mul,zero_mul]
    obtain ⟨Q',eq⟩ := dvd_iff_isRoot.mpr (show IsRoot
      (Q - Polynomial.C (Q.eval (z i))) (z i) by simp [IsRoot.def])
    have hdvd : inner ω z (K ∪ L) ∣ inner ω z (insert i (K ∪ L)) :=
      dvd_trans (dvd_mul_left _ _) hh
    obtain ⟨v,hv⟩ := hdvd
    have he := congrArg (· * Polynomial.C v) hQ
    simp only [mul_assoc,← _root_.map_mul,← hv] at he
    have zero := congrArg Polynomial.C root
    rw [_root_.map_mul,_root_.map_zero] at zero
    refine ⟨Q',?_⟩
    rw [prod_insert hi,he,sub_eq_iff_eq_add.mp eq,add_mul]
    rw [mul_left_comm (Polynomial.C _), zero,mul_zero,add_zero]
    ring

end Merge


namespace Merge
open Polynomial UnitRoot
variable {A R : Type*} [Fintype A] [CommRing R] {G : SimpleGraph A}

private lemma multiply (ω : EdgeOrientation G) (z : A → R) (K L : Finset A) (P Q : R[X])
    (eq : P * Polynomial.C (inner ω z (K ∪ L)) =
      Q * (∏ i ∈ K, (X - Polynomial.C (z i))) * Polynomial.C (inner ω z (K ∪ L))) :
    P * Polynomial.C (gval ω z) =
      Q * (∏ i ∈ K, (X - Polynomial.C (z i))) * Polynomial.C (gval ω z) := by
  obtain ⟨v,hv⟩ := inner_dvd ω z (K ∪ L)
  rw [hv,_root_.map_mul,← mul_assoc,eq,mul_assoc]

private lemma transfer_kernel (F H B Q P : R[X]) (e : F * H = Q * B * H) :
    P * H * F = B * (P * H) * Q ∧ F * (P * H) = B * (P * H) * Q := by
  have : P * (F * H) = B * (P * H) * Q := by rw [e]; ring
  constructor <;> rw [← this] <;> ring

open Polynomial Separation in
private lemma omit_set [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ) (u : A)
    (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ u)
    (hf : GraphCapFails G a) (K : Finset W)
    (hc : (G.induce W).IsClique (K : Set W))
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
  change X ^ (a u + 1) ∣ (∏ i ∈ N, (X - Polynomial.C (z i))) * Polynomial.C (gval ω z) at hv
  let P := ∏ i ∈ N \ K, (X - Polynomial.C (z i))
  rw [← prod_sdiff sub,mul_assoc] at hv
  have hz0 : ∀ i ∈ K, Polynomial.eval (z i) (X ^ (a u)) *
      ∏ j ∈ (∅ : Finset W), (z i - z j) = 0 := by
    intro i hi
    have hz : z i ^ (a i.val + 1) = 0 := by
      unfold z
      rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i,rfl⟩
    simpa using pow_eq_zero_of_le (hk i hi).2 hz
  obtain ⟨Q,hQ⟩ := interpolate ω z (X ^ a u) K ∅ (by simp) (by simpa using hc) hz0
  have hv' : X ^ (a u + 1) ∣ (∏ i ∈ K, (X - Polynomial.C (z i))) *
      (P * Polynomial.C (gval ω z)) := by
    convert hv using 1; unfold P; ring
  have hm : X ^ (a u + 1) ∣ (P * Polynomial.C (gval ω z)) * X ^ a u := by
    have ht := multiply ω z _ _ _ _ hQ
    exact dvd_trans hv' ⟨Q,(transfer_kernel _ _ _ _ P ht).1⟩
  have hh := X_pow_dvd_iff.mp hm (a u) (by omega)
  rw [coeff_mul_X_pow'] at hh
  simp only [le_refl,ite_true,tsub_self] at hh
  have hn := residue_nonzero (G.induce W) (fun i => a i.val) b (N \ K)
    (by intro i; simpa [N] using hb i) (survive_of_not_fail h) ω
  rw [coeff_mul_C,← constantCoeff_apply] at hh
  simp only [P,_root_.map_prod,_root_.map_sub,show constantCoeff (X : (MvPolynomial W ℚ ⧸ I)[X]) = 0 by simp [constantCoeff_apply],
    show ∀ i : W, constantCoeff (Polynomial.C (z i)) = z i by simp [constantCoeff_apply],zero_sub] at hh
  apply hn
  exact Separation.prod_sign_zero (N \ K) z _ hh



private noncomputable def addExcept (M : LoadedMinFailure D) (p : M.Vert → ℕ) (v : M.Vert)
    (E : Finset M.Vert) (i : M.Vert) := p i + if M.Y.Adj v i ∧ i ∉ E then 1 else 0

private theorem delete_set {S E : Finset M.Vert} {v : M.Vert} {p : M.Vert → ℕ}
    (hf : Deletion.failsOn M S p) (hp : ∀ i ∈ S, p i ≤ 10) (hv : v ∈ S)
    (hb : ∀ i ∈ S, M.Y.Adj v i → p i ≤ 9)
    (he : M.Y.IsClique (E : Set M.Vert))
    (hle : ∀ i ∈ E, M.Y.Adj v i ∧ p v < p i) :
    Deletion.failsOn M (S.erase v) (addExcept M p v E) := by
  classical
  let G := M.Y.induce (S : Set M.Vert)
  let a (i : S) := 10 - p i.val
  let x : S := ⟨v,hv⟩
  let W : Set S := {i | i ≠ x}
  let K := univ.filter (fun i : W => i.val.val ∈ E)
  let b (i : W) := 10 - addExcept M p v E i.val.val
  have hcl : (G.induce W).IsClique (K : Set W) := by
    intro i hi j hj ne
    exact he (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (fun h => ne (Subtype.ext (Subtype.ext h)))
  have hdel := omit_set G a x W (fun _ => Iff.rfl) hf K hcl (by
    intro i hi
    obtain ⟨adj,le⟩ := hle _ (mem_filter.mp hi).2
    have := hp _ i.val.property
    exact ⟨adj,show 10 - p i.val.val < 10 - p v by omega⟩) b (by
      intro i
      change 10 - p i.val.val = b i + if M.Y.Adj v i.val.val ∧ i ∉ K then 1 else 0
      simp only [b,K,mem_filter,mem_univ,true_and,addExcept]
      have := hp _ i.val.property
      have := hb _ i.val.property
      split_ifs <;> first | omega | solve_by_elim | grind)
  let g : G.induce W ≃g M.Y.induce (↑(S.erase v) : Set M.Vert) := {
    toFun := fun i => ⟨i.val.val,mem_erase.mpr
      ⟨fun e => i.property (Subtype.ext e),i.val.property⟩⟩
    invFun := fun j => ⟨⟨j.val,(mem_erase.mp j.property).2⟩,
      fun h => (mem_erase.mp j.property).1 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact fail_iso g.symm hdel (fun _ => rfl)


end Merge

namespace Merge
open Polynomial UnitRoot
variable {A : Type*} [Fintype A]
private lemma merged_set_zero [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ) (r : A)
    (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ r)
    (hf : GraphCapFails G a) (ω : EdgeOrientation (G.induce W))
    (s : W) (J : Finset W) (sj : s ∉ J) (hc : (G.induce W).IsClique (↑(J ∪ {s}) : Set W))
    (hr : ∀ i ∈ J, G.Adj r i.val)
    (ha : ∀ i, a i ≤ 10) (hsum : 10 ≤ a r + a s.val) :
    let I := cappedIdeal (fun i : W => a i.val)
    let z := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
    let T := (univ.filter (fun i : W => G.Adj r i.val)) \ J
    (z s ^ a s.val * ∏ i ∈ T, z i) * gval ω z = 0 := by
  classical
  intro I z T
  let N := univ.filter (fun i : W => G.Adj r i.val)
  let P := ∏ i ∈ T, (X - Polynomial.C (z i))
  let F := X ^ (10 - a r) * P * Polynomial.C (gval ω z)
  have hz (i : W) : z i ^ (a i.val + 1) = 0 := by
    unfold z
    rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i,rfl⟩
  have hz' (i) : z i ^ (10+1) = 0 := pow_eq_zero_of_le (Nat.add_le_add_right (ha _) _) (hz i)
  have hd : X ^ (10+1) ∣ (∏ i ∈ J, (X - Polynomial.C (z i))) * F := by
    have h := vertex_slice G a r W hw hf ω
    change X ^ (a r + 1) ∣ (∏ i ∈ N, (X - Polynomial.C (z i))) * Polynomial.C (gval ω z) at h
    have sub : J ⊆ N := fun i hi => mem_filter.mpr ⟨mem_univ _,hr i hi⟩
    rw [← prod_sdiff sub] at h
    have h' := mul_dvd_mul_left (X ^ (10 - a r)) h
    rw [← pow_add,show 10 - a r + (a r + 1) = 10+1 by have := ha r; omega] at h'
    convert h' using 1
    unfold F P T N; ring
  have he : F.eval (z s) = 0 := by
    obtain ⟨Q,hQ⟩ := interpolate ω z (geometric (z s) 10) J {s} (by simp [sj]) (by apply hc.subset; intro v hv; simpa using hv) (by
      intro i _
      rw [prod_singleton]; exact one_factor (hz' s) (hz' i))
    have ht := multiply ω z _ _ _ _ hQ
    have hm : X ^ (10+1) ∣ geometric (z s) 10 * F := by
      apply dvd_trans hd
      refine ⟨Q,?_⟩
      let L := X ^ (10 - a r) * P
      exact (transfer_kernel _ _ _ _ L ht).2
    rw [← geometric_eval _ _ (hz' s)]
    exact X_pow_dvd_iff.mp hm _ (by omega)
  unfold F P at he
  rw [eval_mul,eval_mul,eval_pow,eval_X,eval_C,Polynomial.eval_prod] at he
  simp only [eval_sub,eval_X,eval_C] at he
  have h := congrArg (fun w => z s ^ (a s.val - (10 - a r)) * w) he
  simp only [mul_zero,← mul_assoc,← pow_add,show a s.val - (10 - a r) + (10 - a r) = a s.val by omega] at h
  rw [shifted_product T z _ _ (hz s),mul_comm (z s ^ _),mul_assoc] at h
  rw [mul_comm (z s ^ _),mul_assoc]
  exact Separation.prod_sign_zero T z _ h

private lemma merged_set_fail [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ) (r : A)
    (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ r)
    (hf : GraphCapFails G a) (s : W) (J : Finset W)
    (sj : s ∉ J) (hc : (G.induce W).IsClique (↑(J ∪ {s}) : Set W))
    (hr : ∀ i ∈ J, G.Adj r i.val)
    (rs : ¬ G.Adj r s.val)
    (ha : ∀ i, a i ≤ 10) (h : ∀ i, a i ≠ 0) (hsum : 10 ≤ a r + a s.val) :
    let T := (univ.filter (fun i : W => G.Adj r i.val)) \ J
    let c (i : W) := a i.val - if i ∈ T then 1 else 0
    let B : Finset W := {s}
    ¬ GraphCapSurvivesInt ((G.induce W).induce (B : Set W)ᶜ)
      (fun w => (c w.val : ℤ) - degIn (G.induce W) B w.val) := by
  classical
  intro T c B hsurv
  obtain ⟨ω,α,hα,h0,hne⟩ := specialize (G.induce W) c B inferInstance
    (by simp [B,SimpleGraph.IsIndepSet,Set.Pairwise]) hsurv
  let t : W →₀ ℕ := Finsupp.single s (a s.val) + ∑ i ∈ T, Finsupp.single i 1
  have ht (i : W) : t i = (if s = i then a s.val else 0) + if i ∈ T then 1 else 0 := by
    simp [t,Finsupp.single_apply,eq_comm]
  let b (i : W) := a i.val
  have hzero := merged_set_zero G a r W hw hf ω s J sj hc hr ha hsum
  have hz : MvPolynomial.monomial t (1 : ℚ) * graphPolynomial _ ω ∈ cappedIdeal b := by
    have hm : MvPolynomial.monomial t (1 : ℚ) =
        (MvPolynomial.X s) ^ a s.val * ∏ i ∈ T, MvPolynomial.X i := by
      have hp : MvPolynomial.monomial (∑ i ∈ T, Finsupp.single i 1) (1 : ℚ) =
          ∏ i ∈ T, MvPolynomial.X i := MvPolynomial.monomial_sum_one _ _
      rw [MvPolynomial.X_pow_eq_monomial,← hp,
        MvPolynomial.monomial_mul_monomial,one_mul]
    rw [hm,← Ideal.Quotient.eq_zero_iff_mem]
    simpa only [b,graphPolynomial,gval,_root_.map_mul,_root_.map_pow,
      _root_.map_prod,_root_.map_sub] using hzero
  apply hne
  have hh := (capFails_iff_coeff_zero.2.1 b _).mp hz (t + α) (by
    intro i
    rw [add_apply,ht]
    by_cases hi : s = i
    · subst i
      simp [b,T,rs,h0 s (mem_singleton_self _)]
    have ht' := hα i
    have := h i.val
    unfold c at ht'
    unfold b
    split_ifs at ht' ⊢ <;> omega)
  simpa only [MvPolynomial.coeff_monomial_mul,one_mul] using hh


end Merge
namespace Deletion
open UnitRoot
private noncomputable def omitSet (M : LoadedMinFailure D) (q : M.Vert → ℕ)
    (r s : M.Vert) (L : Finset M.Vert) (w : M.Vert) :=
  q w + (if M.Y.Adj w r ∧ w ∉ L then 1 else 0) + (if M.Y.Adj w s then 1 else 0)
private lemma merge_set (M : LoadedMinFailure D) {S : Finset M.Vert} {q : M.Vert → ℕ}
    (hf : failsOn M S q) (hc : ∀ v, q v ≤ 8) {r s : M.Vert} (L : Finset M.Vert)
    (hr : r ∈ S) (hs : s ∈ S)
    (ne : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (cl : M.Y.IsClique (L : Set M.Vert)) (adj : ∀ i ∈ L, M.Y.Adj i r ∧ M.Y.Adj i s)
    (hl : q r + q s ≤ 10) :
    failsOn M ((S.erase r).erase s) (omitSet M q r s L) := by
  classical
  let G := subG M S
  let u : ↥S := ⟨r,hr⟩
  let W := {i : ↥S | i ≠ u}
  let a := fun v : ↥S => 10 - q v.val
  let j : W := ⟨⟨s,hs⟩,fun e => ne.symm (congrArg Subtype.val e)⟩
  let J := univ.filter fun i : W => i.val.val ∈ L
  have sj : j ∉ J := fun h => (adj _ (mem_filter.mp h).2).2.ne rfl
  have hlc : (G.induce W).IsClique (↑(J ∪ {j}) : Set W) := by
    intro i hi k hk e
    simp only [mem_coe,mem_union,mem_singleton] at hi hk
    rcases hi with hi|rfl <;> rcases hk with hk|rfl
    · exact cl (mem_filter.mp hi).2 (mem_filter.mp hk).2 (fun h => e (Subtype.ext (Subtype.ext h)))
    · exact (adj _ (mem_filter.mp hi).2).2
    · exact (adj _ (mem_filter.mp hk).2).2.symm
    · exact (e rfl).elim
  have h := Merge.merged_set_fail G a u W (fun _ => Iff.rfl) hf j J sj hlc
    (fun i hi => (adj _ (mem_filter.mp hi).2).1.symm) hn (fun i => Nat.sub_le _ _)
    (fun i => by have := hc i.val; unfold a; omega)
    (by change 10 ≤ 10 - q r + (10 - q s); omega)
  let H := G.induce W
  let B : Finset W := {j}
  let K := (B : Set W)ᶜ
  let T := (S.erase r).erase s
  let f : K → M.Vert := fun v => v.val.val.val
  have ht (v : K) : f v ∈ T := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,v.val.val.property⟩⟩
    · exact fun h => v.property (mem_singleton.mpr (Subtype.ext (Subtype.ext h)))
    · exact fun h => v.val.property (Subtype.ext h)
  let e : H.induce K ≃g subG M T :=
    { Equiv.ofBijective (fun v => (⟨f v,ht v⟩ : ↥T)) ⟨
        fun _ _ e => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun t : ↥T => t.val) e))),
        fun v => by
          obtain ⟨hs',hv⟩ := mem_erase.mp v.property
          obtain ⟨hr',hv⟩ := mem_erase.mp hv
          let w : W := ⟨⟨v.val,hv⟩,fun h => hr' (congrArg Subtype.val h)⟩
          exact ⟨⟨w,fun h => hs' (congrArg (fun w : W => w.val.val) (mem_singleton.mp h))⟩,rfl⟩⟩ with
      map_rel_iff' := Iff.rfl }
  by_contra hbad
  apply h
  let U := (univ.filter (fun i : W => G.Adj u i.val)) \ J
  have eq (w : K) : w.val ∈ U ↔ M.Y.Adj (f w) r ∧ f w ∉ L := by
    simp only [U,J,mem_sdiff,mem_filter,mem_univ,true_and]
    exact and_congr (M.Y.adj_comm _ _) Iff.rfl
  have hb : (fun w : K => ((a w.val.val - if w.val ∈ U then 1 else 0 : ℕ) : ℤ) -
      degIn H B w.val) = fun w => ((10 - omitSet M q r s L (f w) : ℕ) : ℤ) := by
    funext w
    simp only [eq]
    rw [degIn_sum,show B = {j} from rfl,sum_singleton]
    change (↑(10 - q (f w) - _ : ℕ) : ℤ) - ↑(if M.Y.Adj (f w) s then 1 else 0 : ℕ) = _
    have := hc (f w)
    unfold omitSet
    split_ifs <;> omega
  change GraphCapSurvivesInt (H.induce K) (fun w : K =>
    ((a w.val.val - if w.val ∈ U then 1 else 0 : ℕ) : ℤ) - degIn H B w.val)
  rw [hb]
  apply survive_of_not_fail
  intro hh
  apply hbad
  apply fail_iso e.symm hh
  intro v
  exact congrArg (fun t : ↥T => 10 - omitSet M q r s L t.val) (e.apply_symm_apply v)

end Deletion


namespace Deletion
open UnitRoot
private lemma paid_size {A : Type*} [Fintype A] (G : SimpleGraph A)
    (b : A → ℤ) (pos : ∀ v, 1 ≤ b v) (U : Finset A) (py : PaysDemands G U b) :
    3 ≤ U.card := by
  classical
  by_contra! bad
  let H := G.induce (U : Set A)
  let ω := Fourteen.orient H
  obtain ⟨t,ht,le⟩ := py.2 ω
  have hp (i : ↥U) : 1 ≤ t i := by exact_mod_cast (pos i.val).trans (le i)
  have h : (univ : Finset H.edgeSet).card ≤ 1 := by
    rw [card_univ,← Nat.card_eq_fintype_card]
    exact (edge_le G U).trans (by interval_cases U.card <;> decide)
  have eq : (graphPolynomial H ω).coeff t = 0 := by
    change (∏ i : H.edgeSet, (MvPolynomial.X (ω.chooseDart i).fst - MvPolynomial.X (ω.chooseDart i).snd : MvPolynomial ↥U ℚ)).coeff t = 0
    rcases Nat.eq_zero_or_pos (univ : Finset H.edgeSet).card with e|e
    · obtain ⟨i,hi⟩ := py.1
      have n : t ≠ 0 := fun h => by have := hp ⟨i,hi⟩; simp [h] at this
      rw [card_eq_zero.mp e,prod_empty]
      simp [MvPolynomial.coeff_one,n]
    obtain ⟨a,ha⟩ := card_eq_one.mp (show (univ : Finset H.edgeSet).card = 1 by omega)
    let d := ω.chooseDart a
    have n (u v : ↥U) (ne : v ≠ u) : Finsupp.single u 1 ≠ t := by
      intro e
      have := hp v
      rw [← e,Finsupp.single_eq_of_ne ne] at this
      omega
    rw [ha,prod_singleton,AddMonoidAlgebra.coeff_sub_apply]
    simp [MvPolynomial.X,MvPolynomial.coeff_monomial,(n d.fst d.snd d.adj.ne').symm,
      (n d.snd d.fst d.adj.ne).symm,d]
  exact ht eq

end Deletion


namespace Deletion
open UnitRoot
private lemma nonpay_three {A : Type*} [Fintype A] (G : SimpleGraph A)
    (p : A → ℕ) (hp : ∀ v, p v ≤ 10) (hf : GraphCapFails G (fun v => 10 - p v))
    (pos : ∀ v, 1 ≤ (deg G v : ℤ) + p v - 10)
    (hs : ∀ Z : Finset A, Z.card + 3 ≤ Fintype.card A →
      GraphCapSurvivesInt (G.induce (Z : Set A)) (fun i => ((10 - p i.val : ℕ) : ℤ))) :
    ∀ U, ¬ PaysDemands G U (fun v => (deg G v : ℤ) + p v - 10) := by
  classical
  intro U hu
  have hc := paid_size G _ pos U hu
  let a : A → ℤ := fun v => (10 - p v : ℕ)
  have h : GraphCapSurvivesInt (G.induce (U : Set A)ᶜ) (fun v => a v.val) := by
    have aux (S : Set A) [Fintype S] (he : S = (Uᶜ : Finset A)) :
        GraphCapSurvivesInt (G.induce S) (fun v => a v.val) := by
      subst S
      convert! hs Uᶜ (by rw [card_compl]; have := card_le_univ U; omega) using 1
    exact aux _ (coe_compl U).symm
  have eq : (fun v => (deg G v : ℤ) - a v) = fun v => (deg G v : ℤ) + p v - 10 := by
    funext i; have := hp i; unfold a; omega
  have surv := (reciprocal_reversal_and_cut_gluing G).2.1 a U h (Or.inr (by rwa [eq]))
  obtain ⟨t,ht,ne⟩ := surv.2 (Fourteen.orient G)
  exact ne (hf _ t (fun v => Int.ofNat_le.mp (ht v)))


private lemma merged_restriction (M : LoadedMinFailure D) {r s : M.Vert} (E : Finset M.Vert)
    (ne : r ≠ s) (hn : ¬ M.Y.Adj r s) (cl : M.Y.IsClique (E : Set M.Vert))
    (hc : ∀ i ∈ E, M.IsDoubleVert i ∧ M.Y.Adj i r ∧ M.Y.Adj i s) :
    ∃ R : ProperChargedRestriction M,
      (∀ i, i ∈ R.fVerts ↔ i ≠ r ∧ i ≠ s) ∧
      R.H ≤ 23 - (M.load r : ℤ) - M.load s - E.card ∧
      (∀ i : R.FVert, R.charge i = M.load i.val + degIn M.Y {r,s} i.val -
        if i.val ∈ E then 1 else 0) ∧
      ∀ i : R.FVert, R.cDemand i = M.demand i.val - (if i.val ∈ E then 1 else 0) := by
  classical
  let S := ((univ : Finset M.Vert).erase r).erase s
  have hv (i) : i ∈ S ↔ i ≠ r ∧ i ≠ s := by simp [S,and_comm]
  have hs : E ⊆ S := fun i hi => (hv i).mpr ⟨(hc i hi).2.1.ne,(hc i hi).2.2.ne⟩
  have hf' := merge_set M (start M) (fun v => (five M v).trans (by decide)) E
    (mem_univ _) (mem_univ _) ne hn cl (fun i hi => (hc i hi).2)
    (by have := five M r; have := five M s; omega)
  have hf : failsOn M S (fun i => M.load i + degIn M.Y {r,s} i - if i ∈ E then 1 else 0) := by
    have eq : (fun i => M.load i + degIn M.Y {r,s} i - if i ∈ E then 1 else 0) =
        omitSet M M.load r s E := by
      funext i
      rw [Fourteen.twoDeg M.Y ne]
      rw [M.Y.adj_comm r i,M.Y.adj_comm s i]
      unfold omitSet
      by_cases h : i ∈ E
      · simp [h,(hc _ h).2.1,(hc _ h).2.2]
      simp [h,add_assoc]
    rw [eq]; exact hf'
  let p := fun i => M.load i + degIn M.Y {r,s} i - if i ∈ E then 1 else 0
  let G := subG M S
  have sb : Disjoint S {r,s} := by simp [disjoint_insert_right,hv]
  have hall : S ∪ {r,s} = univ := by ext; simp [hv]; tauto
  have count := congrArg Finset.card hall
  rw [card_union_of_disjoint sb,card_pair ne,
    card_univ,size_eq] at count
  have hq (i) : p i ≤ 10 := by
    have := five M i
    unfold p
    rw [Fourteen.twoDeg M.Y ne]
    split_ifs <;> omega
  have ep (i) : (p i : ℤ) = (M.load i : ℤ) + degIn M.Y {r,s} i -
      (if i ∈ E then 1 else 0) := by
    by_cases h : i ∈ E
    · have e := (hc _ h).2.1
      simp only [p,h,↓reduceIte,degIn_sum,sum_pair ne,e]; omega
    simp [p,h]
  have hd (v : ↥S) : deg G v + degIn M.Y {r,s} v.val = deg M.Y v.val := by
    change deg (M.Y.induce (S : Set M.Vert)) v + _ = _
    rw [deg_ind,← deg_univ,← hall]
    simp only [degIn_sum,sum_union sb]
  have hl (v : ↥S) : p v.val + deg G v ≤ deg D v.val.val := by
    have hh : M.load v.val + deg M.Y v.val ≤ deg D v.val.val := M.load_le_deg_loss _
    have := hd v
    unfold p; omega
  have eq (i : ↥S) : (deg G i : ℤ) + p i.val - 10 =
      M.demand i.val - (if i.val ∈ E then 1 else 0) := by
    have d := hd i
    rw [ep]; unfold LoadedMinFailure.demand
    split_ifs at d ⊢ <;> omega
  have pos (v : ↥S) : 1 ≤ (deg G v : ℤ) + p v.val - 10 := by
    rw [eq]
    have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v.val).1
    have h (e : v.val ∈ E) : M.demand v.val = 2 := (hc _ e).1
    split_ifs <;> grind
  have hn : ∀ A, ¬ PaysDemands G A (fun i => (deg G i : ℤ) + p i.val - 10) := by
    apply nonpay_three G (fun i => p i.val) (fun v => hq _) hf pos
    intro Z hz
    let f : ↥Z ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    change Z.card + 3 ≤ Fintype.card ↥S at hz
    rw [Fintype.card_coe] at hz
    apply (restriction M (H := G.induce (Z : Set ↥S)) f (fun _ _ => Iff.rfl)
      (by change Fintype.card ↥Z < _; rw [Fintype.card_coe]; omega) p ?_ ?_).2
    · intro v
      have hm : deg (G.induce (Z : Set ↥S)) v ≤ deg G v.val :=
        Nat.card_le_card_of_injective (fun z => ⟨z.1.1,z.2⟩) (fun i j e =>
          Subtype.ext (Subtype.ext (congrArg (fun t : G.neighborSet v.val => t.val) e)))
      exact le_trans (Nat.add_le_add_left hm _) (hl v.val)
    · intro A ha
      have hsub : A ⊆ S := by
        intro v hv
        obtain ⟨w,rfl⟩ := ha v hv
        exact w.val.property
      have hcard : A.card ≤ Z.card := by
        have h : A ⊆ Z.image Subtype.val := by
          intro v hv
          obtain ⟨w,rfl⟩ := ha v hv
          exact mem_image.mpr ⟨w.val,w.property,rfl⟩
        exact (card_le_card h).trans card_image_le
      have hh := disjoint_of_subset_left hsub sb
      have h3 : 3 ≤ (univ \ (A ∪ {r,s})).card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,size_eq,card_union_of_disjoint hh,card_pair ne]
        omega
      apply le_trans _ (charged_budget M (univ \ (A ∪ {r,s})) {r,s} A (by omega)
        (card_pair ne).le (.inl h3) hh sdiff_disjoint)
      exact Nat.add_le_add_left (sum_le_sum fun _ _ => Nat.sub_le _ _) _
  let R : ProperChargedRestriction M := ⟨S,by omega,fun i => p i.val,fun _ => hq _,hl,pos,hn⟩
  refine ⟨R,by rw [show R.fVerts = S from rfl]; exact hv,?_,fun _ => rfl,eq⟩
  have emp : M.potential ∅ = 0 := by
    have : inducedEdges M.Y ∅ = 0 := Nat.eq_zero_of_le_zero (by simpa using edge_le M.Y ∅)
    simp [LoadedMinFailure.potential,this]
  have ht := complement_eq M (S ∪ {r,s})
  rw [show univ \ (S ∪ {r,s}) = ∅ by rw [hall]; simp,emp,edge_add M.Y S _ sb,sum_union sb,card_union_of_disjoint sb,card_pair ne,sum_pair ne] at ht
  change (inducedEdges M.Y S : ℤ) + (∑ v : ↥S, (p v.val : ℤ)) - 6 * (S.card : ℤ) ≤ _
  rw [← attach_eq_univ,sum_attach S (fun v => (p v : ℤ))]
  simp only [ep,sum_sub_distrib,sum_add_distrib,← Nat.cast_sum]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]
  have := upper M
  rw [← Nat.cast_sum] at ht
  omega


end Deletion

namespace Fourteen
variable (R : ProperChargedRestriction M)

private lemma small_old {W K : Finset R.FVert} (n : W.card = 8)
    (h : R.piPot W + K.card ≤ 17) (hk : 4 ≤ K.card)
    (old : ∀ i ∈ W, i ∉ K → R.IsCUnit i → M.IsUnitVert i.val) : False := by
  classical
  have low := floor12 R (U := W) (by omega)
  let T := W.filter fun i => R.IsCUnit i ∧ ∀ j ∈ W, i ≠ j → R.F.Adj i j
  have t : 6 ≤ T.card := eight_dense R n (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (T \ K).card by have := le_card_sdiff K T; omega)
  obtain ⟨it,ik⟩ := mem_sdiff.mp hi
  obtain ⟨iw,ci,all⟩ := mem_filter.mp it
  let U := W.filter R.IsCUnit
  have ub : ((U \ K).erase i).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨nj,hj⟩ := mem_erase.mp hj
    obtain ⟨nk,hk⟩ := mem_erase.mp hk
    obtain ⟨hj,jk⟩ := mem_sdiff.mp hj
    obtain ⟨hk,kk⟩ := mem_sdiff.mp hk
    obtain ⟨jw,cj⟩ := mem_filter.mp hj
    obtain ⟨kw,ck⟩ := mem_filter.mp hk
    exact Subtype.ext (mate_unique (old _ iw ik ci) (old _ jw jk cj) (old _ kw kk ck)
      (all _ jw nj.symm) (all _ kw nk.symm))
  have e := card_erase_add_one (show i ∈ U \ K from mem_sdiff.mpr ⟨mem_filter.mpr ⟨iw,ci⟩,ik⟩)
  have u := le_card_sdiff K U
  have v := sum_le_sum (s := W) (f := fun _ => (2 : ℤ))
    (g := fun j => R.cDemand j + (if R.IsCUnit j then 1 else 0 : ℤ)) (by
      intro j _
      have : 1 ≤ R.cDemand j := R.pos_demands j
      unfold ProperChargedRestriction.IsCUnit
      split <;> omega)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,n] at v
  have ve : (↑(8 : ℕ) : ℤ) * 2 ≤ ∑ j ∈ W, R.cDemand j + (U.card : ℤ) := v
  have ed := twice_edges_le R.F W
  rw [n] at ed
  unfold ProperChargedRestriction.piPot at h
  rw [n] at h
  norm_num at h ed ve
  omega

private lemma large_block {W K : Finset R.FVert} (sub : K ⊆ W) (hk : 4 ≤ K.card)
    (ck : ∀ i ∈ K, R.IsCUnit i) (cl : R.F.IsClique (K : Set R.FVert))
    (old : ∀ i ∈ W, i ∉ K → R.IsCUnit i → M.IsUnitVert i.val) :
    18 ≤ R.piPot W + K.card := by
  classical
  by_contra! h
  have n := card_le_card sub
  by_cases high : 9 ≤ W.card
  · obtain ⟨A,f,ca,eq,_,dem⟩ := induced_tight R (W := W) (by omega) (by omega)
    obtain ⟨B,hb,cb⟩ := exists_subset_card_eq hk
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp cb
    let v : ∀ i, i ∈ K → ↥W := fun i hi => ⟨i,sub hi⟩
    have unit (i) (hi : i ∈ K) : A.IsCUnit (f (v i hi)) := by
      unfold ProperChargedRestriction.IsCUnit
      rw [dem]; exact ck _ hi
    have ne {i j} (hi : i ∈ K) (hj : j ∈ K) (ij : i ≠ j) :
        f (v i hi) ≠ f (v j hj) := fun e => ij (congrArg Subtype.val (f.injective e))
    have ha := hb (show a ∈ ({a,b,c,d} : Finset _) by simp)
    have hc := hb (show c ∈ ({a,b,c,d} : Finset _) by simp)
    have hd := hb (show d ∈ ({a,b,c,d} : Finset _) by simp)
    have hb' := hb (show b ∈ ({a,b,c,d} : Finset _) by simp)
    exact Deletion.no_four M A (by omega) (by omega) _ _ _ _
      (unit a ha) (unit b hb') (unit c hc) (unit d hd)
      (f.map_rel_iff.mpr (cl ha hb' ab)) (f.map_rel_iff.mpr (cl hb' hc bc))
      (f.map_rel_iff.mpr (cl hc hd cd)) (ne ha hc ac) (ne ha hd ad) (ne hb' hd bd)
  have hc8 : W.card = 8 := by
    have hp := parabola R W
    interval_cases W.card <;> norm_num at hp <;> omega
  exact small_old R hc8 (by omega) hk old

private lemma lower_block {K : Finset R.FVert} {x i : R.FVert} (g : Block R K)
    (hi : i ∈ K) (hx : x ∉ K) (ix : R.F.Adj i x) (hl : R.charge x < R.charge i)
    (le : ∀ v, R.charge v ≤ 8) :
    ∃ W, K ⊆ W ∧ x ∉ W ∧ R.piPot W ≤ R.H - 6 - R.charge x := by
  classical
  let T := univ.erase x
  have hq (j) : q R univ j = R.charge j := by rw [q,degIn_univ]; omega
  have qt (j) : q R T j = R.charge j + if R.F.Adj j x then 1 else 0 := by
    unfold T
    rw [← sdiff_singleton_eq_erase,qdiff R (singleton_subset_iff.mpr (mem_univ x)),hq,
      degIn_card,filter_singleton]
    split <;> simp
  have hf : Failed R univ R.charge := by
    rw [← funext hq]
    exact initial R (card_pos.mpr ⟨x,mem_univ _⟩) (fun j _ => by rw [hq]; have := le j; omega)
  have hd := delete R (E := {i}) hf (fun j _ => (le j).trans (by decide))
    (mem_univ x) (by simp) (by simp) (by simpa using And.intro ix.symm hl)
  have sub : K ⊆ T := subset_erase.mpr ⟨subset_univ _,hx⟩
  let p := chargeAfter R R.charge x {i}
  have hh : degIn R.F T i + p i ≤ 10 := by
    have h := qeq R T i
    rw [qt,ite_eq_left ix,show R.cDemand i = 1 from g.unit _ hi] at h
    simp [p,chargeAfter]; omega
  have he : (fun v : (↑(T.erase i) : Set R.FVert) => 10 - q R T v.val) =
      fun v => 10 - p v.val := by
    funext v
    simp [p,chargeAfter,qt,(mem_erase.mp v.property).1,adj_comm]
  have hf' : Failed R (T.erase i) (q R T) := by
    unfold Failed
    rw [he]
    exact Deletion.release_in R.F (q := p) hd (sub hi) hh
  obtain ⟨W,kw,wt,b⟩ := g.cascade sub hi hf' (fun j _ => by rw [qt]; have := le j; split <;> omega)
  unfold T at b
  rw [erase R _ _ (mem_univ x),total,hq] at b
  exact ⟨W,kw,fun h => (mem_erase.mp (wt h)).1 rfl,by omega⟩

end Fourteen


namespace Group
variable {x : M.Vert} {K : Finset M.Vert}

private structure Cluster (M : LoadedMinFailure D) (x : M.Vert) (K : Finset M.Vert) : Prop where
  unit : M.IsUnitVert x
  many : 3 ≤ K.card
  doubles : ∀ i ∈ K, M.IsDoubleVert i
  spoke : ∀ i ∈ K, M.Y.Adj x i
  clique : M.Y.IsClique (K : Set M.Vert)

variable (g : Cluster M x K)
include g

private lemma outside_clique (h : 4 ≤ K.card) (lo : ∀ i ∈ K, M.load x ≤ M.load i)
    {r s : M.Vert} (xr : x ≠ r) (xs : x ≠ s) (mr : ¬ M.Y.Adj x r) (ms : ¬ M.Y.Adj x s)
    (cr : ∀ i ∈ K, M.Y.Adj i r) (cs : ∀ i ∈ K, M.Y.Adj i s)
    (rs : r ≠ s) : M.Y.Adj r s := by
  classical
  by_contra bad
  obtain ⟨R,hv,hh,hq,hd⟩ := Deletion.merged_restriction M K rs bad g.clique
    (fun i k => ⟨g.doubles i k,cr i k,cs i k⟩)
  let L := univ.filter fun i : R.FVert => i.val ∈ K
  have mem (i : R.FVert) : i ∈ L ↔ i.val ∈ K := by simp [L]
  have le (i) (k : i ∈ K) : i ∈ R.fVerts :=
    (hv i).mpr ⟨(cr _ k).ne,(cs _ k).ne⟩
  have size : L.card = K.card :=
    card_bij (fun i _ => i.val) (fun i hi => (mem i).mp hi)
      (fun _ _ _ _ e => Subtype.ext e) (fun i hi => ⟨⟨i,le i hi⟩,(mem _).mpr hi,rfl⟩)
  have cl : R.F.IsClique (L : Set R.FVert) :=
    fun i m j n e => g.clique ((mem _).mp m) ((mem _).mp n) (fun a => e (Subtype.ext a))
  have unit (i : R.FVert) (hi : i ∈ L) : R.IsCUnit i := by
    have a := (mem _).mp hi
    unfold ProperChargedRestriction.IsCUnit
    rw [hd,show M.demand i.val = 2 from g.doubles _ a,ite_eq_left a]; decide
  have b : Fourteen.Block R L := by
    refine ⟨unit,?_⟩
    intro T i il it prop j jl
    exact (eq_or_ne i j).elim (fun e => e ▸ it) (fun e => prop i il j jl it (cl il jl e))
  let X : R.FVert := ⟨x,(hv x).mpr ⟨xr,xs⟩⟩
  have nx : x ∉ K := fun e => (g.spoke x e).ne rfl
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.card by omega)
  have k := (mem i).mp hi
  have hl : R.charge X < R.charge i := by
    rw [hq,hq,UnitRoot.degIn_sum,UnitRoot.degIn_sum,sum_pair rs,sum_pair rs]
    simp [X,mr,ms,nx,cr i.val k,cs i.val k,k]
    have := lo _ k; omega
  have high (j) : R.charge j ≤ 8 := by
    rw [hq,Fourteen.twoDeg _ rs]
    have := UnitRoot.five M j.val
    split_ifs <;> omega
  obtain ⟨W,sub,_,w⟩ := Fourteen.lower_block R b hi
    (show X ∉ L from fun e => nx ((mem _).mp e)) (g.spoke _ k).symm hl high
  have bound := Fourteen.large_block R sub (by omega) unit cl (by
    intro j _ n c
    unfold ProperChargedRestriction.IsCUnit at c
    rw [hd,ite_eq_right (mt (mem _).mpr n),sub_zero] at c
    exact c)
  omega

private lemma third {i j : M.Vert} :
    ∃ k ∈ K, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have hh : K ⊆ {i,j} := fun k hk =>
    mem_insert.mpr ((eq_or_ne k i).imp_right fun e => mem_singleton.mpr (h k hk e))
  have := (card_le_card hh).trans (card_insert_le _ _)
  rw [card_singleton] at this
  have := g.many; omega

private lemma full {i z : M.Vert} (hi : i ∈ K) (xz : M.Y.Adj x z) (zn : z ∉ K)
    (iz : M.Y.Adj i z) : ∀ j ∈ K, M.Y.Adj j z := by
  intro j hj
  by_cases ne : i = j
  · exact ne ▸ iz
  obtain ⟨k,hk,ki,kj⟩ := third g (i := i) (j := j)
  exact (triangle_contacts g.unit (g.doubles i hi) (g.doubles k hk)
    (g.spoke i hi) (g.spoke j hj) (g.spoke k hk) (g.clique hi hj ne)
    (g.clique hi hk ki.symm) (g.clique hj hk kj.symm) xz iz
    (fun e => zn (e ▸ hj)) (fun e => zn (e ▸ hk))).symm

private lemma inner_clique {r s : M.Vert} (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (rn : r ∉ K) (sn : s ∉ K) (cr : ∀ i ∈ K, M.Y.Adj i r) (cs : ∀ i ∈ K, M.Y.Adj i s)
    (rs : r ≠ s) : M.Y.Adj r s := by
  by_contra bad
  obtain ⟨i,hi⟩ := card_pos.mp ((show 0 < 3 by decide).trans_le g.many)
  obtain ⟨k,hk,ki,_⟩ := third g (i := i) (j := i)
  have := (common_bound g.unit (g.doubles i hi) (g.spoke i hi) xr xs (cr i hi)
    (cs i hi) rs bad).2.2 k (g.doubles k hk) (g.spoke k hk) (g.clique hi hk ki.symm)
  rcases this with rfl|rfl <;> contradiction

private lemma not_mem : x ∉ K := fun h => (g.spoke x h).ne rfl

private lemma no_large (he : C.Eligible x) (lo : ∀ i ∈ K, M.load x ≤ M.load i)
    (light : ∃ i ∈ K, M.load i ≤ 1)
    (closed : ∀ i ∈ K, ∀ w, M.IsDoubleVert w → M.Y.Adj x w → M.Y.Adj i w → w ∈ K)
    (same : ∀ i ∈ K, ∀ w, w ≠ x → w ∉ K → M.Y.Adj i w → ∀ j ∈ K, M.Y.Adj j w) :
    K.card = 3 := by
  classical
  have := g.many
  by_contra hn
  obtain ⟨i,hi,hp⟩ := light
  let N := (M.Y.neighborFinset i) \ insert x K
  let T := N.filter (M.Y.Adj x)
  let S := N \ T
  have q (r) (hr : r ∈ N) : r ≠ x ∧ r ∉ K ∧ ∀ j ∈ K, M.Y.Adj j r := by
    obtain ⟨adj,m⟩ := mem_sdiff.mp hr
    simp only [mem_insert,not_or] at m
    exact ⟨m.1,m.2,same i hi r m.1 m.2 ((mem_neighborFinset _ _ _).mp adj)⟩
  have st (r) (hr : r ∈ S) : ¬ M.Y.Adj x r := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hr
    exact fun h => n (mem_filter.mpr ⟨m,h⟩)
  have cl : M.Y.IsClique (↑(K ∪ S) : Set M.Vert) := by
    intro r hr s hs rs
    rcases mem_union.mp hr with kr|sr <;> rcases mem_union.mp hs with ks|ss
    · exact g.clique kr ks rs
    · exact (q _ (mem_sdiff.mp ss).1).2.2 _ kr
    · exact ((q _ (mem_sdiff.mp sr).1).2.2 _ ks).symm
    obtain ⟨nr,_,cr⟩ := q _ (mem_sdiff.mp sr).1
    obtain ⟨ns,_,cs⟩ := q _ (mem_sdiff.mp ss).1
    exact outside_clique g (by omega) lo nr.symm ns.symm (st _ sr) (st _ ss) cr cs rs
  have ht : T ⊆ M.centers.filter (M.Y.Adj x) := by
    intro w hw
    obtain ⟨m,xw⟩ := mem_filter.mp hw
    obtain ⟨_,n,all⟩ := q w m
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,xw⟩
    have p := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 w).1
    have d : M.demand w ≠ 2 := fun h => n (closed i hi w h xw (all _ hi))
    have u : M.demand w ≠ 1 := fun h => mate_misses g.unit h xw (g.doubles _ hi)
      (g.spoke _ hi) (all _ hi).symm
    unfold LoadedMinFailure.IsCenterVert
    omega
  have bound := (card_le_card ht).trans he.2.2.2.2
  have sub : M.Y.neighborFinset i ⊆ insert x ((K ∪ S) \ {i} ∪ T) := by
    intro w hw
    by_cases wx : w = x
    · exact mem_insert.mpr (.inl wx)
    apply mem_insert_of_mem
    by_cases wt : w ∈ T
    · exact mem_union_right _ wt
    apply mem_union_left
    have nw := ((mem_neighborFinset _ _ _).mp hw).ne'
    refine mem_sdiff.mpr ⟨?_,by simpa using nw⟩
    by_cases wk : w ∈ K
    · exact mem_union_left _ wk
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw,by simp [wx,wk]⟩,wt⟩)
  have le := (card_le_card sub).trans (card_insert_le _ _)
  have bu := (card_union_le ((K ∪ S) \ {i}) T)
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_union_left _ hi)),card_singleton] at bu
  have := UnitRoot.clique_bound M _ cl
  have d := g.doubles _ hi
  change (deg M.Y i : ℤ) + M.load i - 10 = 2 at d
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at d
  omega

end Group


namespace Short
open MvPolynomial Finsupp UnitRoot
variable {A : Type*} [Fintype A]

private lemma double_factor {G : SimpleGraph A} (ω : EdgeOrientation G)
    {i r s : A} (ir : G.Adj i r) (is' : G.Adj i s) (ne : r ≠ s) :
    ∃ P : MvPolynomial A ℚ, graphPolynomial G ω = (X i - X r) * P ∧ X i - X s ∣ P := by
  classical
  let E (j : A) (h : G.Adj i j) : G.edgeSet := ⟨s(i,j),h⟩
  let p (e : G.edgeSet) : MvPolynomial A ℚ :=
    X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  have d (j) (ij : G.Adj i j) : X i - X j ∣ p (E j ij) := by
    have h : s((ω.chooseDart (E j ij)).fst,(ω.chooseDart (E j ij)).snd) = s(i,j) :=
      ω.edge_eq _
    rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · simp [p,a,b]
    exact ⟨-1,by simp [p,a,b]⟩
  have h : E s is' ∈ univ.erase (E r ir) := by
    simp [E,Subtype.ext_iff,ne.symm,ir.ne,is'.ne']
  obtain ⟨U,u⟩ := d r ir
  refine ⟨U * ∏ e ∈ univ.erase (E r ir), p e,?_,?_⟩
  · change ∏ e, p e = _
    rw [← Finset.mul_prod_erase _ _ (mem_univ (E r ir)),u,mul_assoc]
  rw [← Finset.mul_prod_erase _ p h]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (d s is') _) _

-- Propagate along the first coordinate to its cap. On that slice
-- the second factor telescopes the remaining coefficients.
omit [Fintype A] in
private lemma diagonal_two (F : MvPolynomial A ℚ) (a : A → ℕ) {i r s : A}
    (ir : i ≠ r) (is' : i ≠ s) (rs : r ≠ s) (ha : a i ≤ a r + a s)
    (hf : CapFails a F) (fac : ∃ P, F = (X i - X r) * P ∧ X i - X s ∣ P)
    (α : A →₀ ℕ) (hi : α i = a i + 1) (hr0 : α r = 0) (hs0 : α s = 0)
    (hb : ∀ w, w ≠ i → α w ≤ a w) : F.coeff α = 0 := by
  classical
  let β := α - single i (a i + 1)
  have bi : β i = 0 := by simp [β,tsub_apply,hi]
  have br : β r = 0 := by simp [β,tsub_apply,hr0]
  have bs : β s = 0 := by simp [β,tsub_apply,hs0]
  obtain ⟨P,hP,fac⟩ := fac
  let t (n k l : ℕ) := β + single i n + single r k + single s l
  have ti (n k l) : single i 1 + t n k l = t (n+1) k l := by
    unfold t; rw [single_add]; abel
  have tr (n k l) : single r 1 + t n k l = t n (k+1) l := by
    unfold t; rw [single_add]; abel
  have ts (n k l) : single s 1 + t n k l = t n k (l+1) := by
    unfold t; rw [single_add]; abel
  have eq (k l n) (nk : n + k + l = a i) (kr : k ≤ a r) (ls : l ≤ a s) :
      P.coeff (t n k l) = if l = 0 then P.coeff (t (a i) 0 0) else 0 := by
    induction k generalizing n with
    | zero =>
      by_cases e : l = 0
      · subst l; simp at nk; simp [nk]
      have zero := hf (single i 1 + t n 0 l) (by
        intro v
        by_cases vi : v = i
        · subst v; simp [t,bi,is'.symm]; omega
        by_cases vs : v = s
        · subst v; simp [t,bs,is',ls]
        have := hb v vi
        simp [t,β,tsub_apply,Ne.symm vi,Ne.symm vs,this])
      rw [hP,sub_mul,AddMonoidAlgebra.coeff_sub_apply,coeff_X_mul,coeff_X_mul',
        ite_eq_right (by simp [t,br,ir,rs.symm]),sub_zero] at zero
      simpa [e] using zero
    | succ k ih =>
      -- Move one degree from r back to i.
      have step := hf (single r 1 + t (n+1) k l) (by
        intro v
        by_cases vi : v = i
        · subst v; simp [t,bi,ir.symm,is'.symm]; omega
        by_cases vr : v = r
        · subst v; simp [t,br,ir,rs.symm]; omega
        by_cases vs : v = s
        · subst v; simp [t,bs,is',rs,ls]
        have := hb v vi
        simp [t,β,tsub_apply,Ne.symm vi,Ne.symm vr,Ne.symm vs,this])
      rw [hP,sub_mul,AddMonoidAlgebra.coeff_sub_apply,coeff_X_mul (s := r),tr,
        ← ti,coeff_X_mul,sub_eq_zero,ih (n+1) (by omega) (by omega)] at step
      exact step
  let k := min (a i) (a r)
  let m := a i - k
  have km : m + k = a i := by unfold m k; omega
  have kr : k ≤ a r := min_le_right _ _
  have ms : m ≤ a s := by unfold m k; omega
  obtain ⟨Q,hQ⟩ := fac
  have zz (n l) (e : n+l = m) : Q.coeff (t n k (l-1)) = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    left
    induction n generalizing l with
    | zero =>
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      have a' := eq k (l+1) 0 (by omega) kr (by omega)
      rw [hQ,sub_mul,AddMonoidAlgebra.coeff_sub_apply,coeff_X_mul',
        ite_eq_right (by simp [t,bi,ir.symm,is'.symm]),← ts,coeff_X_mul] at a'
      simpa using a'
    | succ n ih =>
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      have a' := eq k (l+1) (n+1) (by omega) kr (by omega)
      have b : Q.coeff (t n k (l+1)) = 0 := by
        simpa using ih (l+2) (by omega) (by omega)
      rw [hQ,sub_mul,AddMonoidAlgebra.coeff_sub_apply,← ti,coeff_X_mul,b,ti,← ts,
        coeff_X_mul] at a'
      simpa using a'
  have endp : P.coeff (t m k 0) = 0 := by
    rw [hQ,sub_mul,AddMonoidAlgebra.coeff_sub_apply,coeff_X_mul' (s := s),
      ite_eq_right (by simp [t,bs,is',rs]),sub_zero]
    cases e : m with
    | zero => rw [coeff_X_mul',ite_eq_right (by simp [t,bi,ir.symm])]
    | succ n =>
      rw [← ti,coeff_X_mul]
      simpa using (zz n 1 (by omega)).resolve_right (by decide)
  have z := eq k 0 m (by omega) kr (by omega)
  rw [endp,ite_eq_left rfl] at z
  have ea : α = single i 1 + t (a i) 0 0 := by
    ext v
    by_cases hv : v = i
    · subst v; simp [t,bi,hi,add_comm]
    simp [t,β,tsub_apply,Ne.symm hv]
  rw [hP,sub_mul,AddMonoidAlgebra.coeff_sub_apply,coeff_X_mul' (s := r),
    ite_eq_right (by simp [hr0]),ea,coeff_X_mul,z.symm,sub_zero]

end Short


namespace Short
open MvPolynomial Finsupp UnitRoot
variable {A : Type*} [Fintype A]
private lemma short_clique (M : LoadedMinFailure D) (U : Finset M.Vert) (hU : 3 ≤ U.card)
    {i r s : M.Vert} (hi : i ∈ U) (hr : r ∉ U) (hs : s ∉ U) (hrs : r ≠ s)
    (hir : M.Y.Adj i r) (his : M.Y.Adj i s)
    (hp : PaysDemands M.Y U (fun v => M.demand v - if v = i then 1 else 0)) :
    M.Y.Adj r s := by
  classical
  by_contra hn
  have hh := exterior M U (Or.inl hU) hi hr hs hrs hn
  let R := (U : Set M.Vert)ᶜ
  let G := M.Y.induce R
  let x : R := ⟨r,hr⟩
  let y : R := ⟨s,hs⟩
  let B : Finset R := {x,y}
  obtain ⟨ω,α,hα,h0,hne⟩ := hh
  change (graphPolynomial G ω).coeff α ≠ 0 at hne
  let a := fun v : M.Vert => if v = r ∨ v = s then (0 : ℤ) else
    (M.cap v : ℤ) + if v = i then 1 else 0
  have hs' : GraphCapSurvivesInt G (fun v => a v.val) := by
    have hh (v : R) : (α v : ℤ) ≤ a v.val := by
      unfold a
      split
      · next h =>
        have hm : v ∈ B := by
          rcases h with e|e
          · exact mem_insert.mpr (.inl (Subtype.ext e))
          · exact mem_insert.mpr (.inr (mem_singleton.mpr (Subtype.ext e)))
        simp [h0 v hm]
      · have := hα v
        split <;> omega
    refine ⟨fun v => le_trans (by simp) (hh v),fun ω' => ⟨α,hh,?_⟩⟩
    obtain ⟨_,hε,he⟩ := capFails_iff_coeff_zero.1 G ω ω'
    rcases hε with rfl|rfl <;> simp [he,hne]
  have ht := (reciprocal_reversal_and_cut_gluing M.Y).2.1 a U (by convert! hs' using 1)
    (Or.inr (by
      refine ⟨hp.1,fun o => ?_⟩
      obtain ⟨t,hrow,hb⟩ := hp.2 o
      refine ⟨t,hrow,fun u => ?_⟩
      have h := hb u
      have h₁ : u.val ≠ r := fun e => hr (e ▸ u.property)
      have h₂ : u.val ≠ s := fun e => hs (e ▸ u.property)
      simp only [a,h₁,h₂,or_self,↓reduceIte]
      simp only [demand_eq] at h
      omega))
  obtain ⟨o⟩ : Nonempty (EdgeOrientation M.Y) := by
    have h : ∀ e : M.Y.edgeSet, ∃ d : M.Y.Dart, d.edge = e.1 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v => exact ⟨⟨(u,v), he⟩, rfl⟩
    exact ⟨⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩⟩
  obtain ⟨t,ht,ht'⟩ := ht.2 o
  have hbt (w : M.Vert) (hwi : w ≠ i) : t w ≤ M.cap w := by
    have h := ht w
    simp only [a,hwi,↓reduceIte] at h
    split at h <;> omega
  have hu : t i = M.cap i + 1 := by
    have h := ht i
    simp [a,hir.ne,his.ne] at h
    by_contra hh
    apply ht' (M.fails_loaded_caps o t _)
    intro v
    by_cases hvi : v = i
    · subst v
      change t i ≤ M.cap i
      omega
    exact hbt v hvi
  apply ht'
  apply diagonal_two _ M.cap hir.ne his.ne hrs (by
    have := five M r; have := five M s; unfold LoadedMinFailure.cap; omega)
    (M.fails_loaded_caps o) (double_factor o hir his hrs) _ hu _ _ hbt
  · simpa [a] using ht r
  · simpa [a] using ht s



omit [Fintype A] in
private lemma peel (a b : A) (P : MvPolynomial A ℚ) (t : A →₀ ℕ) [DecidableEq A] :
    ((X a - X b) * P).coeff t =
      (if t a = 0 then 0 else P.coeff (t - single a 1)) -
      (if t b = 0 then 0 else P.coeff (t - single b 1)) := by
  simp [sub_mul,coeff_X_mul',Finsupp.mem_support_iff,ite_not]

set_option maxHeartbeats 2500000 in
omit [Fintype A] in
private lemma five_row (a b c d e : A) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (ae : a ≠ e) (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e)
    (t : A →₀ ℕ) (ta : t a = 1) (tb : t b = 2) (tc : t c = 1) (td : t d = 2) (te : t e = 3) :
    ((X a - X c) * ((X a - X d) * ((X a - X e) * ((X c - X d) * ((X c - X e) *
      ((X b - X c) * ((X b - X d) * ((X b - X e) * ((X d - X e) * 1)))))))) :
        MvPolynomial A ℚ).coeff t ≠ 0 := by
  classical
  have co (m : A →₀ ℕ) : (1 : MvPolynomial A ℚ).coeff m =
      if m a = 0 ∧ m b = 0 ∧ m c = 0 ∧ m d = 0 ∧ m e = 0 then 1 else 0 := by
    have eq : m = 0 ↔ m a = 0 ∧ m b = 0 ∧ m c = 0 ∧ m d = 0 ∧ m e = 0 := by
      constructor
      · rintro rfl; simp
      rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
      ext i
      rcases all i with rfl|rfl|rfl|rfl|rfl <;> exact ‹m _ = 0›
    simp [MvPolynomial.coeff_one,eq]
  norm_num only [peel,co,tsub_apply,single_apply,ta,tb,tc,td,te,ab,ac,ad,ae,bc,bd,be,cd,ce,de,
    Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm ae,Ne.symm bc,Ne.symm bd,Ne.symm be,
    Ne.symm cd,Ne.symm ce,Ne.symm de,ite_true,ite_false,not_false_eq_true,eq_self,
    and_true,true_and,false_and,and_false]

end Short

namespace Short
open MvPolynomial Finsupp UnitRoot
variable {A : Type*} [Fintype A]
set_option maxHeartbeats 900000 in
set_option linter.unusedSimpArgs false in
private theorem five_pay (G : SimpleGraph A) (a b c d e : A) (ab : a ≠ b)
    (ac : G.Adj a c) (ad : G.Adj a d) (ae : G.Adj a e)
     (cd : G.Adj c d) (ce : G.Adj c e) (bc : G.Adj b c)
     (bd : G.Adj b d) (be : G.Adj b e) (de : G.Adj d e)
    (miss : ¬ G.Adj a b) (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e)
    (ω : EdgeOrientation G) :
    ∃ t : A →₀ ℕ, (graphPolynomial G ω).coeff t ≠ 0 ∧
      t a = 1 ∧ t b = 2 ∧ t c = 1 ∧ t d = 2 ∧ t e = 3 := by
  classical
  let p (e : G.edgeSet) : MvPolynomial A ℚ :=
    X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  have sign (x y : A) (h : G.Adj x y) : ∃ z : ℚ, z ≠ 0 ∧
      p ⟨s(x,y),h⟩ = MvPolynomial.C z * (X x - X y) := by
    have he : s((ω.chooseDart ⟨s(x,y),h⟩).fst,(ω.chooseDart ⟨s(x,y),h⟩).snd) = s(x,y) :=
      ω.edge_eq _
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨1,one_ne_zero,by simp [p,h₁,h₂]⟩
    · exact ⟨-1,by simp,by simp [p,h₁,h₂]⟩
  have sub (x y : G.edgeSet) : x = y ↔ x.val = y.val := Subtype.ext_iff
  have he : (univ : Finset G.edgeSet) = {⟨s(a,c),ac⟩,⟨s(a,d),ad⟩,⟨s(a,e),ae⟩,⟨s(c,d),cd⟩,⟨s(c,e),ce⟩,⟨s(b,c),bc⟩,⟨s(b,d),bd⟩,⟨s(b,e),be⟩,⟨s(d,e),de⟩} := by
    ext f
    obtain ⟨f,hf⟩ := f
    induction f using Sym2.ind with
    | _ x y =>
      have hh : G.Adj x y := hf
      have hne := hh.ne
      simp only [mem_univ,true_iff,mem_insert,mem_singleton,sub,Sym2.eq_iff]
      have := all x
      have := all y
      grind [Adj.symm]
  let t : A →₀ ℕ := single a 1 + single b 2 + single c 1 + single d 2 + single e 3
  have hh : t a = 1 ∧ t b = 2 ∧ t c = 1 ∧ t d = 2 ∧ t e = 3 := by
    simp [t,single_apply,ab, ac.ne, ad.ne, ae.ne, cd.ne, ce.ne, bc.ne, bd.ne, be.ne, de.ne,ab.symm, ac.ne', ad.ne', ae.ne', cd.ne', ce.ne', bc.ne', bd.ne', be.ne', de.ne']
  refine ⟨t,?_,hh⟩
  have row := five_row a b c d e ab ac.ne ad.ne ae.ne bc.ne bd.ne be.ne cd.ne ce.ne de.ne all t hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
  rw [mul_one] at row
  obtain ⟨z0,h0,e0⟩ := sign a c ac
  obtain ⟨z1,h1,e1⟩ := sign a d ad
  obtain ⟨z2,h2,e2⟩ := sign a e ae
  obtain ⟨z3,h3,e3⟩ := sign c d cd
  obtain ⟨z4,h4,e4⟩ := sign c e ce
  obtain ⟨z5,h5,e5⟩ := sign b c bc
  obtain ⟨z6,h6,e6⟩ := sign b d bd
  obtain ⟨z7,h7,e7⟩ := sign b e be
  obtain ⟨z8,h8,e8⟩ := sign d e de
  change (∏ f, p f).coeff t ≠ 0
  rw [he,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,prod_singleton,e0,e1,e2,e3,e4,e5,e6,e7,e8]
  · have eq : (C z0 * (X a - X c)) * ((C z1 * (X a - X d)) * ((C z2 * (X a - X e)) * ((C z3 * (X c - X d)) * ((C z4 * (X c - X e)) * ((C z5 * (X b - X c)) * ((C z6 * (X b - X d)) * ((C z7 * (X b - X e)) * ((C z8 * (X d - X e)))))))))) =
        C (z0 * z1 * z2 * z3 * z4 * z5 * z6 * z7 * z8) * ((X a - X c) * ((X a - X d) * ((X a - X e) * ((X c - X d) * ((X c - X e) * ((X b - X c) * ((X b - X d) * ((X b - X e) * ((X d - X e)))))))))) := by
      simp only [_root_.map_mul]
      ac_rfl
    rw [eq,coeff_C_mul]
    exact mul_ne_zero (by simp [h0,h1,h2,h3,h4,h5,h6,h7,h8]) row
  all_goals simp [sub,Sym2.eq_iff,ab, ac.ne, ad.ne, ae.ne, cd.ne, ce.ne, bc.ne, bd.ne, be.ne, de.ne,ab.symm, ac.ne', ad.ne', ae.ne', cd.ne', ce.ne', bc.ne', bd.ne', be.ne', de.ne']


end Short

namespace Short

private lemma five_short {x y c d e : M.Vert}
    (hx : M.IsUnitVert x) (hy : M.demand y ≤ 2) (ne : x ≠ y) (miss : ¬ M.Y.Adj x y)
    (hc : M.IsDoubleVert c) (hd : M.IsDoubleVert d) (he : M.IsDoubleVert e)
    (xc : M.Y.Adj x c) (xd : M.Y.Adj x d) (xe : M.Y.Adj x e)
    (yc : M.Y.Adj y c) (yd : M.Y.Adj y d) (ye : M.Y.Adj y e)
    (cd : M.Y.Adj c d) (ce : M.Y.Adj c e) (de : M.Y.Adj d e) :
    PaysDemands M.Y {x,y,c,d,e} (fun v => M.demand v - if v = c then 1 else 0) := by
  classical
  let U : Finset M.Vert := {x,y,c,d,e}
  let X : ↥U := ⟨x,by simp [U]⟩
  let Y : ↥U := ⟨y,by simp [U]⟩
  let A : ↥U := ⟨c,by simp [U]⟩
  let B : ↥U := ⟨d,by simp [U]⟩
  let E : ↥U := ⟨e,by simp [U]⟩
  have all (v : ↥U) : v = X ∨ v = Y ∨ v = A ∨ v = B ∨ v = E := by
    simpa only [Subtype.ext_iff,X,Y,A,B,E,mem_insert,mem_singleton] using
      (show v.val ∈ ({x,y,c,d,e} : Finset M.Vert) from v.property)
  refine ⟨by simp,fun ω => ?_⟩
  obtain ⟨t,ht,tx,ty,ta,tb,te⟩ := five_pay (M.Y.induce (U : Set M.Vert)) X Y A B E
    (fun eq => ne (congrArg Subtype.val eq)) xc xd xe cd ce yc yd ye de miss all ω
  refine ⟨t,ht,?_⟩
  intro v
  change M.demand v.val - (if v.val = c then 1 else 0) ≤ ↑(t v)
  rcases all v with rfl|rfl|rfl|rfl|rfl
  · rw [tx]; change M.demand x - _ ≤ _
    have : M.demand x = 1 := hx; split <;> omega
  · rw [ty]; change M.demand y - _ ≤ _; split <;> omega
  · rw [ta]; simp [A,show M.demand c = 2 from hc]
  · rw [tb]; change M.demand d - _ ≤ _
    have : M.demand d = 2 := hd; split <;> omega
  · rw [te]; change M.demand e - _ ≤ _
    have : M.demand e = 2 := he; split <;> omega

end Short

namespace Group
variable {x : M.Vert} {K : Finset M.Vert}
variable (g : Cluster M x K)
include g

private lemma triangle (he : C.Eligible x) (lo : ∀ i ∈ K, M.load x ≤ M.load i)
    (light : ∃ i ∈ K, M.load i ≤ 1)
    (closed : ∀ i ∈ K, ∀ w, M.IsDoubleVert w → M.Y.Adj x w → M.Y.Adj i w → w ∈ K)
    (same : ∀ i ∈ K, ∀ w, w ≠ x → w ∉ K → M.Y.Adj i w → ∀ j ∈ K, M.Y.Adj j w) :
    TriangleData M x := by
  classical
  have n := no_large C g he lo light closed same
  obtain ⟨i,hi,hp⟩ := light
  let T := M.Y.neighborFinset i \ insert x K
  have info (w) (hw : w ∈ T) : w ≠ x ∧ w ∉ K ∧ ∀ j ∈ K, M.Y.Adj j w := by
    obtain ⟨adj,m⟩ := mem_sdiff.mp hw
    simp only [mem_insert,not_or] at m
    exact ⟨m.1,m.2,same i hi w m.1 m.2 ((mem_neighborFinset _ _ _).mp adj)⟩
  have low : 8 ≤ T.card := by
    have sub : M.Y.neighborFinset i ⊆ insert x (K.erase i ∪ T) := by
      intro v hv
      by_cases vx : v = x
      · exact mem_insert.mpr (.inl vx)
      apply mem_insert_of_mem
      by_cases vk : v ∈ K
      · exact mem_union_left _ (mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp hv).ne',vk⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hv,by simp [vx,vk]⟩)
    have le := (card_le_card sub).trans (card_insert_le _ _)
    have bu := card_union_le (K.erase i) T
    rw [card_erase_of_mem hi,n] at bu
    have d := g.doubles _ hi
    change (deg M.Y i : ℤ) + M.load i - 10 = 2 at d
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree] at d
    omega
  have high (y) (hy : y ∈ T) : M.IsCenterVert y := by
    obtain ⟨yx,yn,all⟩ := info y hy
    unfold LoadedMinFailure.IsCenterVert
    by_contra! bad
    have miss : ¬ M.Y.Adj x y := by
      intro xy
      have p := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 y).1
      have d : M.demand y ≠ 2 := fun h => yn (closed i hi y h xy (all _ hi))
      exact mate_misses g.unit (by unfold LoadedMinFailure.IsUnitVert; omega) xy
        (g.doubles _ hi) (g.spoke _ hi) (all _ hi).symm
    obtain ⟨d,e,de,eq⟩ := card_eq_two.mp
      (show (K.erase i).card = 2 by rw [card_erase_of_mem hi,n])
    obtain ⟨di,dk⟩ := mem_erase.mp (show d ∈ K.erase i by simp [eq])
    obtain ⟨ei,ek⟩ := mem_erase.mp (show e ∈ K.erase i by simp [eq])
    have key := Short.five_short g.unit (show M.demand y ≤ 2 by omega) yx.symm miss
      (g.doubles _ hi) (g.doubles _ dk) (g.doubles _ ek) (g.spoke _ hi)
      (g.spoke _ dk) (g.spoke _ ek) (all _ hi).symm (all _ dk).symm (all _ ek).symm
      (g.clique hi dk di.symm) (g.clique hi ek ei.symm) (g.clique dk ek de)
    let U : Finset M.Vert := {x,y,i,d,e}
    have nu (v) (h : v ∈ T.erase y) : v ∉ U := by
      obtain ⟨ne,m⟩ := mem_erase.mp h
      obtain ⟨vx,vk,_⟩ := info _ m
      simp only [U,mem_insert,mem_singleton,not_or]
      exact ⟨vx,ne,fun e => vk (e ▸ hi),fun e => vk (e ▸ dk),fun e => vk (e ▸ ek)⟩
    have cl : M.Y.IsClique (↑(K ∪ T.erase y) : Set M.Vert) := by
      intro v hv w hw vw
      rcases mem_union.mp hv with m|m <;> rcases mem_union.mp hw with k|k
      · exact g.clique m k vw
      · exact (info _ (mem_of_mem_erase k)).2.2 v m
      · exact ((info _ (mem_of_mem_erase m)).2.2 w k).symm
      exact Short.short_clique M U (by
        have l := card_le_card (show ({i,d,e} : Finset M.Vert) ⊆ U from
          (subset_insert _ _).trans (subset_insert _ _))
        simpa [di.symm,ei.symm,de] using l) (by simp [U]) (nu v m) (nu w k) vw
        ((info _ (mem_of_mem_erase m)).2.2 i hi) ((info _ (mem_of_mem_erase k)).2.2 i hi) key
    have lim := UnitRoot.clique_bound M _ cl
    rw [card_union_of_disjoint (disjoint_left.mpr fun w hw h =>
      (info _ (mem_of_mem_erase h)).2.1 hw),card_erase_of_mem hy] at lim
    omega
  refine ⟨K,T,n,fun w h => mem_filter.mpr ⟨mem_univ _,high w h⟩,low,g.clique,?_,?_⟩
  · intro v hv w adj ne out
    exact mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (same v hv w ne out adj i hi),
      by simp [ne,out]⟩
  intro v hv
  refine ⟨g.doubles _ hv,?_,fun w h => (info w h).2.2 v hv⟩
  intro y hy
  refine ⟨fun vy => ?_,fun e => e.symm ▸ (g.spoke _ hv).symm⟩
  by_contra ne
  have ny : y ∉ K := fun m => nonunit (g.doubles _ m) hy
  have ty : y ∈ T := mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (same v hv y ne ny vy i hi),
    by simp [ne,ny]⟩
  have : 3 ≤ M.demand y := high _ ty
  have : M.demand y = 1 := hy
  omega

end Group


namespace Cut
open UnitRoot Deletion

private noncomputable def charge (M : LoadedMinFailure D) (B E : Finset M.Vert) (v : M.Vert) :=
  M.load v + degIn M.Y B v - if v ∈ E then 1 else 0

private structure Marked (M : LoadedMinFailure D) (B E : Finset M.Vert) : Prop where
  active : ∀ v ∈ E, 1 ≤ degIn M.Y B v
  fail : failsOn M (univ \ B) (charge M B E)

variable {B E F : Finset M.Vert}

private lemma start (M : LoadedMinFailure D) : Marked M ∅ ∅ := by
  refine ⟨by simp,?_⟩
  rw [show charge M ∅ ∅ = M.load by funext i; simp [charge,degIn_sum],sdiff_empty]
  exact Deletion.start M

private lemma top (h : B.card ≤ 3) (i : M.Vert) : charge M B E i ≤ 8 := by
  have := five M i
  have e : degIn M.Y B i ≤ B.card := by
    rw [degIn_sum,← card_filter]; exact card_filter_le _ _
  unfold charge
  omega

private lemma Marked.add (g : Marked M B E) {v : M.Vert} (vn : v ∉ B) (n : B.card ≤ 3)
    (d : Disjoint F E) (hc : M.Y.IsClique (F : Set M.Vert))
    (hl : ∀ i ∈ F, M.Y.Adj v i ∧ charge M B E v < charge M B E i) :
    Marked M (insert v B) (F ∪ E) := by
  classical
  have e (i) : degIn M.Y (insert v B) i = (if M.Y.Adj v i then 1 else 0) + degIn M.Y B i := by
    simp only [degIn_sum,sum_insert vn,M.Y.adj_comm i v]
  refine ⟨?_,?_⟩
  · intro i hi
    rw [e]
    rcases mem_union.mp hi with f|f
    · rw [ite_eq_left (hl _ f).1]; omega
    have := g.active _ f; omega
  have eq : charge M (insert v B) (F ∪ E) = Merge.addExcept M (charge M B E) v F := by
    funext i
    unfold Merge.addExcept charge
    rw [e]
    by_cases h : i ∈ F
    · simp [h,(hl _ h).1,disjoint_left.mp d h]; omega
    have := g.active i
    simp only [mem_union,h,false_or,not_false_eq_true,and_true]
    split_ifs <;> grind
  have hf := Merge.delete_set g.fail (fun i _ => (top n i).trans (by decide))
    (mem_sdiff.mpr ⟨mem_univ _,vn⟩) (fun i _ _ => (top n i).trans (by decide)) hc hl
  rw [eq,show univ \ insert v B = (univ \ B).erase v by ext; simp]
  exact hf

private lemma Marked.plain (g : Marked M B E) {v : M.Vert} (vn : v ∉ B) (n : B.card ≤ 3) :
    Marked M (insert v B) E := by
  simpa using g.add (F := ∅) vn n (by simp) (by simp) (by simp)

private lemma one (M : LoadedMinFailure D) (v : M.Vert) : Marked M {v} ∅ :=
  (start M).plain (by simp) (by simp)

private lemma two (M : LoadedMinFailure D) {v w : M.Vert} (ne : v ≠ w) :
    Marked M {v,w} ∅ :=
  (one M w).plain (by simpa using ne) (by simp)

-- A minimal surviving set of vertices in the failed graph cannot
-- contain a vertex whose residual demand has become nonpositive.
private structure Witness (M : LoadedMinFailure D) (B E : Finset M.Vert)
    (U A : Finset M.Vert) : Prop where
  sub : U ⊆ A
  dis : Disjoint A B
  closed : ∀ v ∉ B, v ∉ U →
    (degIn M.Y U v : ℤ) + (if v ∈ E then 1 else 0) < M.demand v
  bound : M.potential A + ∑ v ∈ B, (M.load v : ℤ) + inducedEdges M.Y B +
    ((E \ (A ∪ B)).card : ℤ) ≤ 6 * B.card - 1
  active : ∀ v ∈ E, 1 ≤ degIn M.Y B v
  minimal : ∀ Z ⊆ univ \ (U ∪ B), failsOn M Z (charge M B E) →
    (univ \ (U ∪ B)).card ≤ Z.card
  failed : failsOn M (univ \ (U ∪ B)) (charge M B E)

variable {U A : Finset M.Vert}

private lemma violation {p : M.Vert → ℕ} {W : Finset M.Vert}
    (hf : failsOn M W p) (wb : Disjoint W B) (hb : B.Nonempty)
    (hp : ∀ v ∈ W, p v ≤ 9 ∧ p v ≤ M.load v + degIn M.Y B v) :
    ∃ Z ⊆ W, 12 + 6 * Z.card ≤ inducedEdges M.Y Z + ∑ i ∈ Z, p i := by
  classical
  by_contra! h
  have n : W.card < M.verts.card := by
    have le := card_le_univ (W ∪ B)
    rw [card_union_of_disjoint wb,size_eq] at le
    have := card_pos.mpr hb; omega
  let e : ↥W ↪ M.Vert := Function.Embedding.subtype _
  have H := (restriction M (H := subG M W) e (fun _ _ => Iff.rfl)
    (by change Fintype.card ↥W < _; rw [Fintype.card_coe]; exact n) p (by
      intro v
      change p v.val + deg (M.Y.induce (W : Set M.Vert)) v ≤ _
      rw [deg_ind]
      have d := Fourteen.degIn_sdiff M.Y (subset_univ B) v.val
      rw [deg_univ] at d
      have le : degIn M.Y W v.val ≤ degIn M.Y (univ \ B) v.val := by
        rw [Fourteen.degIn_card,Fourteen.degIn_card]
        exact card_le_card (filter_subset_filter _ (subset_sdiff.mpr ⟨subset_univ _,wb⟩))
      have := (hp v.val v.property).2
      have : M.load v.val + deg M.Y v.val ≤ deg D (e v).val := M.load_le_deg_loss v.val
      omega) (by
      intro Z hz
      have sub : Z ⊆ W := by
        intro i hi
        obtain ⟨v,rfl⟩ := hz i hi
        exact v.property
      by_cases hn : Z.card < 3
      · exact Fourteen.small_budget M.Y p Z (fun i hi => (hp _ (sub hi)).1) hn
      have := h _ sub
      unfold excessCapK; omega)).2
  obtain ⟨t,ht,he⟩ := H.2 (Fourteen.orient _)
  exact he (hf _ t (fun v => Int.ofNat_le.mp (ht v)))

private lemma Marked.squeeze (g : Marked M B E) (n : B.card ≤ 3) (ne : B.Nonempty) :
    ∃ U A, Witness M B E U A := by
  classical
  let T := univ \ B
  let p := charge M B E
  obtain ⟨W,hm,min⟩ := (T.powerset.filter fun W => failsOn M W p).exists_min_image
    Finset.card ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),g.fail⟩⟩
  obtain ⟨hw,hf⟩ := mem_filter.mp hm
  have wt := mem_powerset.mp hw
  have wb := (subset_sdiff.mp wt).2
  obtain ⟨Z,zw,l⟩ := violation hf wb ne (by
    intro i _
    exact ⟨(top n i).trans (by decide),Nat.sub_le _ _⟩)
  let A := univ \ (Z ∪ B)
  let U := univ \ (W ∪ B)
  have sub : U ⊆ A := sdiff_subset_sdiff (Subset.refl _) (union_subset_union zw (Subset.refl _))
  have eq : univ \ (U ∪ B) = W := by
    ext i
    have : i ∈ W → i ∉ B := fun h => disjoint_left.mp wb h
    simp [U]; tauto
  refine ⟨U,A,sub,disjoint_left.mpr (fun i hi hb => (mem_sdiff.mp hi).2 (mem_union_right _ hb)),
    ?_,?_,g.active,by
      rw [eq]
      exact fun Z h hz => min Z (mem_filter.mpr ⟨mem_powerset.mpr (h.trans wt),hz⟩),
    by rw [eq]; exact hf⟩
  · intro v vn vu
    have vw : v ∈ W := eq ▸ mem_sdiff.mpr ⟨mem_univ _,by simp [vu,vn]⟩
    have high : 11 ≤ degIn M.Y W v + p v := le_of_not_gt fun bad =>
      (card_erase_lt_of_mem vw).not_ge (min _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans wt),release M hf vw (by omega)⟩))
    have d := Fourteen.degIn_sdiff M.Y (subset_univ (W ∪ B)) v
    rw [deg_univ,show degIn M.Y (W ∪ B) v = degIn M.Y W v + degIn M.Y B v by simp only [degIn_sum,sum_union wb]] at d
    unfold U
    unfold p charge at high
    unfold LoadedMinFailure.demand
    have := g.active v
    split_ifs at high ⊢ <;> grind
  have zb := disjoint_of_subset_left zw wb
  have h := complement_eq M (Z ∪ B)
  rw [edge_add _ _ _ zb,sum_union zb,card_union_of_disjoint zb,
    ← Nat.cast_sum,← Nat.cast_sum] at h
  have eq' : E \ (A ∪ B) = Z.filter (· ∈ E) := by
    ext i
    have : i ∈ Z → i ∉ B := fun h => disjoint_left.mp zb h
    simp [A]; tauto
  have e : (∑ i ∈ Z, p i) + (Z.filter (· ∈ E)).card =
      (∑ i ∈ Z, M.load i) + ∑ i ∈ Z, degIn M.Y B i := by
    rw [card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have := g.active i
    unfold p charge
    split <;> grind
  rw [eq',← Nat.cast_sum]
  have := upper M
  unfold A
  omega

end Cut


namespace Cut
open UnitRoot
variable {B E U A : Finset M.Vert}

private lemma degree_one {x y : M.Vert} (hy : y ∈ U) (h : M.Y.Adj x y) :
    1 ≤ degIn M.Y U x := by
  rw [degIn_sum,← card_filter]
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨hy,h⟩⟩

private lemma degree_two {x y z : M.Vert} (hy : y ∈ U) (hz : z ∈ U) (ne : y ≠ z)
    (xy : M.Y.Adj x y) (xz : M.Y.Adj x z) : 2 ≤ degIn M.Y U x := by
  rw [degIn_sum,← card_filter,← card_pair ne]
  exact card_le_card (insert_subset (mem_filter.mpr ⟨hy,xy⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz,xz⟩)))

variable (w : Witness M B E U A)
include w

private lemma Witness.first {x} (hx : M.IsUnitVert x) (n : x ∉ B) (e : x ∈ E) :
    x ∈ U := by
  by_contra bad
  have := w.closed x n bad
  rw [ite_eq_left e,show M.demand x = 1 from hx] at this
  omega

private lemma Witness.next {x y} (hx : x ∈ U) (xy : M.Y.Adj x y) (n : y ∉ B)
    (e : M.IsUnitVert y ∨ (M.IsDoubleVert y ∧ y ∈ E)) : y ∈ U := by
  by_contra bad
  have h := w.closed y n bad
  have := degree_one hx xy.symm
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.IsDoubleVert at e
  split_ifs at h <;> grind

private lemma Witness.both {x y z} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (hz : M.IsDoubleVert z) (xz : M.Y.Adj x z) (yz : M.Y.Adj y z) (n : z ∉ B) : z ∈ U := by
  by_contra bad
  have h := w.closed z n bad
  have := degree_two hx hy ne xz.symm yz.symm
  unfold LoadedMinFailure.IsDoubleVert at hz
  split at h <;> omega

private lemma Witness.small (n : B.card ≤ 2) (ne : B.Nonempty) (sub : 3 ≤ A.card) : False := by
  have b := w.bound
  rw [← Nat.cast_sum] at b
  have lt := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint w.dis,size_eq] at lt
  have := card_pos.mpr ne
  have := strict_floor M A (card_pos.mp (by omega)) (by omega)
  unfold excessCapK at this; omega

omit w in
private lemma potential_remove {P : Finset M.Vert} (R : ProperChargedRestriction M)
    (pa : P ⊆ A) (le : A \ P ⊆ R.fVerts)
    (d : ∀ v : R.FVert, R.cDemand v = M.demand v.val - degIn M.Y P v.val) :
    ∃ S : Finset R.FVert, S.card + P.card = A.card ∧
      M.potential A = M.potential P + R.piPot S ∧ ∀ i, i ∈ S ↔ i.val ∈ A \ P := by
  classical
  let S := univ.filter fun i : R.FVert => i.val ∈ A \ P
  let e : R.F ↪g M.Y := Embedding.induce _
  have m (i : R.FVert) : i ∈ S ↔ i.val ∈ A \ P := by simp [S]
  have h : S.map e.toEmbedding = A \ P := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact (m i).mp hi
    intro hv
    exact mem_map.mpr ⟨⟨v,le hv⟩,(m _).mpr hv,rfl⟩
  have hs := card_sdiff_add_card_eq_card pa
  have hg := Fourteen.map_edges e S
  rw [h] at hg
  rw [← h,card_map] at hs
  refine ⟨S,hs,?_,m⟩
  have hu := sdiff_union_of_subset pa
  have he := edge_add M.Y (A \ P) P sdiff_disjoint
  rw [hu,hg] at he
  have eq : ∑ i ∈ S, R.cDemand i =
      (∑ i ∈ A, M.demand i) - (∑ i ∈ P, M.demand i) - ∑ i ∈ A \ P, (degIn M.Y P i : ℤ) := by
    have hh := sum_union (f := M.demand) (s₁ := A \ P) (s₂ := P) sdiff_disjoint
    rw [hu] at hh
    simp only [d,sum_sub_distrib]
    rw [hh,add_sub_cancel_right,← h,sum_map,sum_map]
    rfl
  unfold LoadedMinFailure.potential ProperChargedRestriction.piPot
  rw [he,eq,← Nat.cast_sum]
  omega

omit w in
private lemma edge_potential {x y : M.Vert} (hx : M.IsUnitVert x) (hy : M.IsUnitVert y)
    (xy : M.Y.Adj x y) : M.potential {x,y} = 9 := by
  have h := handshake_in M.Y {x,y}
  rw [sum_pair xy.ne,degIn_sum,degIn_sum,sum_pair xy.ne,sum_pair xy.ne] at h
  simp [xy,xy.symm] at h
  unfold LoadedMinFailure.potential
  rw [card_pair xy.ne,sum_pair xy.ne,show M.demand x = 1 from hx,show M.demand y = 1 from hy]
  omega

omit w in
private lemma root_potential {x : M.Vert} (hx : M.IsUnitVert x) : M.potential {x} = 5 := by
  have h := handshake_in M.Y {x}
  simp only [sum_singleton,degIn_sum] at h
  simp at h
  simp [LoadedMinFailure.potential,show M.demand x = 1 from hx]; omega

end Cut


namespace Cut
open UnitRoot Deletion

private lemma single_set {r : M.Vert} {E : Finset M.Vert} (g : Marked M {r} E)
    (hc : ∀ i ∈ E, M.IsDoubleVert i ∧ M.Y.Adj i r) :
    ∃ R : ProperChargedRestriction M,
      (∀ i, i ∈ R.fVerts ↔ i ≠ r) ∧
      R.H ≤ 17 - (M.load r : ℤ) - E.card ∧
      (∀ i : R.FVert, R.charge i = M.load i.val + degIn M.Y {r} i.val -
        if i.val ∈ E then 1 else 0) ∧
      ∀ i : R.FVert, R.cDemand i = M.demand i.val - (if i.val ∈ E then 1 else 0) := by
  classical
  let S := (univ : Finset M.Vert) \ {r}
  have hv (i) : i ∈ S ↔ i ≠ r := by simp [S]
  have hs : E ⊆ S := fun i hi => (hv i).mpr (hc i hi).2.ne
  have hf := g.fail
  let p := fun i => M.load i + degIn M.Y {r} i - if i ∈ E then 1 else 0
  let G := subG M S
  have sb : Disjoint S {r} := by simp [hv]
  have hall : S ∪ {r} = univ := by ext; simp [hv]; tauto
  have count := congrArg Finset.card hall
  rw [card_union_of_disjoint sb,card_singleton,
    card_univ,size_eq] at count
  have hq (i) : p i ≤ 10 := by
    have := five M i
    unfold p
    simp only [degIn_sum,sum_singleton]; split_ifs <;> omega
  have ep (i) : (p i : ℤ) = (M.load i : ℤ) + degIn M.Y {r} i -
      (if i ∈ E then 1 else 0) := by
    by_cases h : i ∈ E
    · have e := (hc _ h).2
      simp only [p,h,↓reduceIte,degIn_sum,sum_singleton,e]; omega
    simp [p,h]
  have hd (v : ↥S) : deg G v + degIn M.Y {r} v.val = deg M.Y v.val := by
    change deg (M.Y.induce (S : Set M.Vert)) v + _ = _
    rw [deg_ind,← deg_univ,← hall]
    simp only [degIn_sum,sum_union sb]
  have hl (v : ↥S) : p v.val + deg G v ≤ deg D v.val.val := by
    have hh : M.load v.val + deg M.Y v.val ≤ deg D v.val.val := M.load_le_deg_loss _
    have := hd v
    unfold p; omega
  have eq (i : ↥S) : (deg G i : ℤ) + p i.val - 10 =
      M.demand i.val - (if i.val ∈ E then 1 else 0) := by
    have d := hd i
    rw [ep]; unfold LoadedMinFailure.demand
    split_ifs at d ⊢ <;> omega
  have pos (v : ↥S) : 1 ≤ (deg G v : ℤ) + p v.val - 10 := by
    rw [eq]
    have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v.val).1
    have h (e : v.val ∈ E) : M.demand v.val = 2 := (hc _ e).1
    split_ifs <;> grind
  have hn : ∀ A, ¬ PaysDemands G A (fun i => (deg G i : ℤ) + p i.val - 10) := by
    apply nonpay_three G (fun i => p i.val) (fun v => hq _) hf pos
    intro Z hz
    let f : ↥Z ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
    change Z.card + 3 ≤ Fintype.card ↥S at hz
    rw [Fintype.card_coe] at hz
    apply (restriction M (H := G.induce (Z : Set ↥S)) f (fun _ _ => Iff.rfl)
      (by change Fintype.card ↥Z < _; rw [Fintype.card_coe]; omega) p ?_ ?_).2
    · intro v
      have hm : deg (G.induce (Z : Set ↥S)) v ≤ deg G v.val :=
        Nat.card_le_card_of_injective (fun z => ⟨z.1.1,z.2⟩) (fun i j e =>
          Subtype.ext (Subtype.ext (congrArg (fun t : G.neighborSet v.val => t.val) e)))
      exact le_trans (Nat.add_le_add_left hm _) (hl v.val)
    · intro A ha
      have hsub : A ⊆ S := by
        intro v hv
        obtain ⟨w,rfl⟩ := ha v hv
        exact w.val.property
      have hcard : A.card ≤ Z.card := by
        have h : A ⊆ Z.image Subtype.val := by
          intro v hv
          obtain ⟨w,rfl⟩ := ha v hv
          exact mem_image.mpr ⟨w.val,w.property,rfl⟩
        exact (card_le_card h).trans card_image_le
      have hh := disjoint_of_subset_left hsub sb
      have h3 : 3 ≤ (univ \ (A ∪ {r})).card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,size_eq,card_union_of_disjoint hh,card_singleton]
        omega
      apply le_trans _ (charged_budget M (univ \ (A ∪ {r})) {r} A (by omega)
        (by simp) (.inl h3) hh sdiff_disjoint)
      exact Nat.add_le_add_left (sum_le_sum fun _ _ => Nat.sub_le _ _) _
  let R : ProperChargedRestriction M := ⟨S,by omega,fun i => p i.val,fun _ => hq _,hl,pos,hn⟩
  refine ⟨R,by rw [show R.fVerts = S from rfl]; exact hv,?_,fun _ => rfl,eq⟩
  have emp : M.potential ∅ = 0 := by
    have : inducedEdges M.Y ∅ = 0 := Nat.eq_zero_of_le_zero (by simpa using edge_le M.Y ∅)
    simp [LoadedMinFailure.potential,this]
  have ht := complement_eq M (S ∪ {r})
  rw [show univ \ (S ∪ {r}) = ∅ by rw [hall]; simp,emp,edge_add M.Y S _ sb,sum_union sb,card_union_of_disjoint sb,card_singleton,sum_singleton] at ht
  change (inducedEdges M.Y S : ℤ) + (∑ v : ↥S, (p v.val : ℤ)) - 6 * (S.card : ℤ) ≤ _
  rw [← attach_eq_univ,sum_attach S (fun v => (p v : ℤ))]
  simp only [ep,sum_sub_distrib,sum_add_distrib,← Nat.cast_sum]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]
  have := upper M
  have : inducedEdges M.Y {r} = 0 := Nat.eq_zero_of_le_zero (by simpa using edge_le M.Y {r})
  rw [← Nat.cast_sum] at ht
  omega



end Cut

namespace Group
variable {x t : M.Vert} {K : Finset M.Vert}

private def Whole (M : LoadedMinFailure D) (x : M.Vert) (K : Finset M.Vert) : Prop :=
  ∀ i ∈ K, ∀ w, M.IsDoubleVert w → M.Y.Adj x w → M.Y.Adj i w → w ∈ K

private def Away (M : LoadedMinFailure D) (x : M.Vert) (K : Finset M.Vert) (t : M.Vert) : Prop :=
  M.Y.Adj x t ∧ t ∉ K ∧ ∀ i ∈ K, ¬ M.Y.Adj i t

private lemma component {a b c : M.Vert} (hx : M.IsUnitVert x)
    (links : CliqueLinks M x) (w : DoubleWedge M x a b c) :
    ∃ K, Cluster M x K ∧ Whole M x K ∧ a ∈ K ∧ b ∈ K ∧ c ∈ K := by
  classical
  obtain ⟨xa,xb,xc,da,db,dc,ab,ac,bc⟩ := w
  let K := insert a (univ.filter fun i => M.IsDoubleVert i ∧ M.Y.Adj x i ∧ M.Y.Adj a i)
  have mem (i) : i ∈ K ↔ i = a ∨ M.IsDoubleVert i ∧ M.Y.Adj x i ∧ M.Y.Adj a i := by simp [K]
  have h (i) (hi : i ∈ K) : M.IsDoubleVert i ∧ M.Y.Adj x i := by
    rcases (mem _).mp hi with rfl|e
    · exact ⟨da,xa⟩
    exact ⟨e.1,e.2.1⟩
  have ma : a ∈ K := mem_insert_self _ _
  have mb := (mem b).mpr (.inr ⟨db,xb,ab⟩)
  have mc := (mem c).mpr (.inr ⟨dc,xc,ac⟩)
  refine ⟨K,⟨hx,?_,fun i hi => (h i hi).1,fun i hi => (h i hi).2,?_⟩,?_,ma,mb,mc⟩
  · have := card_le_card (insert_subset ma (insert_subset mb (singleton_subset_iff.mpr mc)))
    simpa [ab.ne,ac.ne,bc] using this
  · intro i hi j hj ne
    rcases (mem _).mp hi with rfl|p <;> rcases (mem _).mp hj with rfl|q
    · contradiction
    · exact q.2.2
    · exact p.2.2.symm
    exact links a i j da xa p.2.1 q.2.1 p.2.2 q.2.2 ne
  intro i hi j dj xj ij
  apply (mem j).mpr
  rcases eq_or_ne j a with e|e
  · exact .inl e
  refine .inr ⟨dj,xj,?_⟩
  rcases (mem _).mp hi with rfl|p
  · exact ij
  exact links i a j p.1 p.2.1 xa xj p.2.2.symm ij e.symm

variable (g : Cluster M x K)
include g

private lemma bigger (he : C.Eligible x) (h0 : M.load x = 0 ∨ M.load x = 1 ∧ M.IsIsolatedUnit x) :
    8 ≤ (M.doubles.filter (M.Y.Adj x)).card := by
  classical
  have sub : M.Y.neighborFinset x ⊆ (M.units.filter (M.Y.Adj x) ∪ M.centers.filter (M.Y.Adj x)) ∪
      M.doubles.filter (M.Y.Adj x) := by
    intro i hi
    have p := (((loaded_minimum_properties _ M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i).1
    rw [mem_neighborFinset] at hi
    simp only [LoadedMinFailure.units,LoadedMinFailure.doubles,LoadedMinFailure.centers,
      LoadedMinFailure.IsUnitVert,LoadedMinFailure.IsDoubleVert,LoadedMinFailure.IsCenterVert,
      mem_union,mem_filter,mem_univ,true_and,hi,and_true]
    omega
  have h := (card_le_card sub).trans (card_union_le _ _)
  have l := card_union_le (M.units.filter (M.Y.Adj x)) (M.centers.filter (M.Y.Adj x))
  have u : (M.units.filter (M.Y.Adj x)).card + M.load x ≤ 1 := by
    rcases h0 with e|⟨e,iso⟩
    · rw [e,add_zero]
      apply card_le_one.mpr
      intro i hi j hj
      exact mate_unique g.unit (mem_filter.mp (mem_filter.mp hi).1).2
        (mem_filter.mp (mem_filter.mp hj).1).2 (mem_filter.mp hi).2 (mem_filter.mp hj).2
    rw [show M.units.filter (M.Y.Adj x) = ∅ from filter_eq_empty_iff.mpr
      fun i hi => iso.2 i (mem_filter.mp hi).2]
    simp [e]
  have := he.2.2.2.2
  have := UnitRoot.unit_deg M g.unit
  omega

private lemma away (he : C.Eligible x) (h0 : M.load x = 0 ∨ M.load x = 1 ∧ M.IsIsolatedUnit x)
    (cl : Whole M x K) : ∃ t, M.IsDoubleVert t ∧ Away M x K t := by
  classical
  have hcl : M.Y.IsClique (↑(insert x K) : Set M.Vert) := by
    rw [coe_insert,isClique_insert]; exact ⟨g.clique,fun i hi _ => g.spoke _ hi⟩
  have h := UnitRoot.clique_bound M _ hcl
  rw [card_insert_of_notMem (not_mem g)] at h
  have := bigger C g he h0
  have hns : ¬ M.doubles.filter (M.Y.Adj x) ⊆ K := fun sub => by
    have := card_le_card sub; omega
  obtain ⟨t,ht,nt⟩ := not_subset.mp hns
  obtain ⟨ht,xt⟩ := mem_filter.mp ht
  have dt := (mem_filter.mp ht).2
  exact ⟨t,dt,xt,nt,fun i k a => nt (cl i k t dt xt a)⟩

private lemma heavy (high : ∀ i ∈ K, M.load x < M.load i) :
    K.card = 3 := by
  classical
  have h := g.many
  by_contra bad
  have m : Cut.Marked M {x} K := by
    simpa using (Cut.start M).add (v := x) (F := K) (by simp) (by simp) (by simp)
      g.clique (by simpa [Cut.charge,UnitRoot.degIn_sum] using
        (show ∀ i ∈ K, M.Y.Adj x i ∧ M.load x < M.load i from
          fun i hi => ⟨g.spoke _ hi,high _ hi⟩))
  obtain ⟨R,hv,hh,_,hd⟩ := Cut.single_set m (fun i hi => ⟨g.doubles _ hi,(g.spoke _ hi).symm⟩)
  let L := univ.filter fun i : R.FVert => i.val ∈ K
  have mem (i : R.FVert) : i ∈ L ↔ i.val ∈ K := by simp [L]
  have size : L.card = K.card :=
    card_bij (fun i _ => i.val) (fun i hi => (mem i).mp hi)
      (fun _ _ _ _ e => Subtype.ext e) (fun i hi =>
        ⟨⟨i,(hv i).mpr (g.spoke i hi).ne'⟩,(mem _).mpr hi,rfl⟩)
  have cl : R.F.IsClique (L : Set R.FVert) :=
    fun i m j n e => g.clique ((mem _).mp m) ((mem _).mp n) (fun a => e (Subtype.ext a))
  have unit (i : R.FVert) (hi : i ∈ L) : R.IsCUnit i := by
    have a := (mem _).mp hi
    unfold ProperChargedRestriction.IsCUnit
    rw [hd,show M.demand i.val = 2 from g.doubles _ a,ite_eq_left a]; decide
  have bound := Fourteen.large_block R (subset_univ L) (by omega) unit cl (by
    intro j _ n c
    unfold ProperChargedRestriction.IsCUnit at c
    rw [hd,ite_eq_right (mt (mem _).mpr n),sub_zero] at c
    exact c)
  rw [Fourteen.total] at bound
  omega

private lemma uniform (a : Away M x K t) {r : M.Vert} (hr : r ∈ K)
    (l : M.load r ≤ M.load x) : ∀ j ∈ K, M.load j ≤ M.load r := by
  classical
  intro j hj
  by_contra! high
  have rj : r ≠ j := fun h => high.ne (congrArg M.load h)
  have rt : r ≠ t := fun h => a.2.1 (h ▸ hr)
  have jt : j ≠ t := fun h => a.2.1 (h ▸ hj)
  have hl : ∀ i ∈ ({x,j} : Finset M.Vert), M.Y.Adj r i ∧
      Cut.charge M {t} ∅ r < Cut.charge M {t} ∅ i := by
    simp only [mem_insert,mem_singleton,Cut.charge,UnitRoot.degIn_sum,sum_singleton,
      a.2.2 r hr,notMem_empty,ite_false,Nat.sub_zero]
    rintro i (rfl|rfl)
    · exact ⟨(g.spoke _ hr).symm,by simp [a.1]; omega⟩
    exact ⟨g.clique hr hj rj,by split <;> omega⟩
  have m : Cut.Marked M {r,t} {x,j} := by
    simpa using (Cut.one M t).add (by simpa using rt) (by simp) (by simp)
      (by simp [g.spoke _ hj]) hl
  obtain ⟨U,A,w⟩ := m.squeeze (by simp [rt]) (by simp)
  have xu := w.first g.unit (by simp [(g.spoke r hr).ne,a.1.ne]) (by simp)
  have ju := w.next xu (g.spoke _ hj) (by simp [rj.symm,jt]) (.inr ⟨g.doubles _ hj,by simp⟩)
  obtain ⟨k,hk,kr,kj⟩ := third g (i := r) (j := j)
  have kt : k ≠ t := fun e => a.2.1 (e ▸ hk)
  have ku := w.both xu ju (g.spoke _ hj).ne (g.doubles _ hk) (g.spoke _ hk)
    (g.clique hj hk kj.symm) (by simp [kr,kt])
  have := card_le_card (insert_subset (w.sub xu) (insert_subset (w.sub ju)
    (singleton_subset_iff.mpr (w.sub ku))))
  exact w.small (by simp [rt]) (by simp) (by
    simpa [(g.spoke _ hj).ne,(g.spoke _ hk).ne,kj.symm] using this)

end Group


namespace Group
variable {x y t r s j : M.Vert} {K : Finset M.Vert}
variable (g : Cluster M x K)
include g

private lemma partial_marks (a : Away M x K t) (hr : r ∈ K) (hj : j ∈ K)
    (lr : M.load r ≤ M.load x) (lj : M.load r ≤ M.load j)
    (ns : s ∉ K) (sx : s ≠ x) (miss : ¬ M.Y.Adj r s) (hit : M.Y.Adj j s)
    (E : Finset M.Vert) (ex : x ∈ E) (ej : j ∈ E) (cl : M.Y.IsClique (E : Set M.Vert))
    (other : ∀ i ∈ E, i ≠ x → i ≠ j → M.Y.Adj r i ∧
      M.load r < Cut.charge M {t,s} ∅ i) :
    ∃ U A, Cut.Witness M {r,t,s} E U A ∧ x ∈ U ∧ K.erase r ⊆ U ∧
      M.potential A + (M.load r : ℤ) + M.load t + M.load s +
        ((E \ (A ∪ {r,t,s})).card : ℤ) ≤ 17 := by
  classical
  have rt : r ≠ t := fun e => a.2.1 (e ▸ hr)
  have rs : r ≠ s := fun e => ns (e ▸ hr)
  have ts : t ≠ s := fun e => a.2.2 _ hj (e.symm ▸ hit)
  have jr : j ≠ r := fun e => miss (e ▸ hit)
  have hl (i) (hi : i ∈ E) : M.Y.Adj r i ∧
      Cut.charge M {t,s} ∅ r < Cut.charge M {t,s} ∅ i := by
    rw [show Cut.charge M {t,s} ∅ r = M.load r by
      simp [Cut.charge,UnitRoot.degIn_sum,sum_pair ts,a.2.2 r hr,miss]]
    by_cases ix : i = x
    · subst i
      exact ⟨(g.spoke _ hr).symm,by
        simp [Cut.charge,UnitRoot.degIn_sum,sum_pair ts,a.1]; omega⟩
    by_cases ij : i = j
    · subst i
      exact ⟨g.clique hr hj jr.symm,by
        simp [Cut.charge,UnitRoot.degIn_sum,sum_pair ts,hit]; omega⟩
    exact other i hi ix ij
  have m : Cut.Marked M {r,t,s} E := by
    simpa using (Cut.two M ts).add (v := r) (by simp [rt,rs]) (by simp [ts]) (by simp) cl hl
  obtain ⟨U,A,w⟩ := m.squeeze (by simp [rt,rs,ts]) (by simp)
  have xu := w.first g.unit (by simp [(g.spoke _ hr).ne,a.1.ne,sx.symm]) ex
  have nb (i) (hi : i ∈ K) (ir : i ≠ r) : i ∉ ({r,t,s} : Finset M.Vert) := by
    simp [ir,show i ≠ t from fun e => a.2.1 (e ▸ hi),show i ≠ s from fun e => ns (e ▸ hi)]
  have ju := w.next xu (g.spoke _ hj) (nb j hj jr) (.inr ⟨g.doubles _ hj,ej⟩)
  refine ⟨U,A,w,xu,?_,?_⟩
  · intro i hi
    obtain ⟨ir,m⟩ := mem_erase.mp hi
    by_cases e : i = j
    · exact e.symm ▸ ju
    exact w.both xu ju (g.spoke _ hj).ne (g.doubles _ m)
      (g.spoke _ m) (g.clique hj m (Ne.symm e)) (nb i m ir)
  have h := w.bound
  rw [sum_insert (by simp [rt,rs]),sum_pair ts,card_insert_of_notMem (by simp [rt,rs]),
    card_pair ts] at h
  omega

private lemma mated_common (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (a : Away M x K t) (dt : M.IsDoubleVert t)
    (load : ∀ i ∈ K, M.load i = M.load x)
    (hj : j ∈ K) (sx : s ≠ x) (ns : s ∉ K) (js : M.Y.Adj j s) :
    ∀ r ∈ K, M.Y.Adj r s := by
  classical
  intro r hr
  by_contra miss
  obtain ⟨U,A,w,xu,ku,h⟩ := partial_marks g a hr hj (load _ hr).le
    ((load _ hr).trans (load _ hj).symm).le ns sx miss js {x,j} (by simp) (by simp)
    (by simp [g.spoke _ hj]) (by simp)
  have yr : y ≠ r := fun e => nonunit (g.doubles _ hr) (e ▸ hy)
  have yt : y ≠ t := fun e => nonunit dt (e ▸ hy)
  have ys : y ≠ s := fun e => mate_misses g.unit hy xy (g.doubles _ hj)
    (g.spoke _ hj) (e.symm ▸ js.symm)
  have yu := w.next xu xy (by simp [yr,yt,ys]) (.inl hy)
  have rt : r ≠ t := fun e => a.2.1 (e ▸ hr)
  obtain ⟨R,_,_,_,hv,_,hd⟩ := Deletion.mates M g.unit hy xy (g.spoke _ hr) a.1 yr yt rt
    (a.2.2 _ hr)
  have sub : ({x,y} : Finset M.Vert) ⊆ A :=
    insert_subset (w.sub xu) (singleton_subset_iff.mpr (w.sub yu))
  have le : A \ {x,y} ⊆ R.fVerts := by
    intro i hi
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    have out := disjoint_left.mp w.dis m
    simp only [mem_insert,mem_singleton,not_or] at n out
    exact (hv i).mpr ⟨n.1,n.2,out.1,out.2.1⟩
  obtain ⟨S,size,eq,_⟩ := Cut.potential_remove R sub le hd
  have sub' : K.erase r ⊆ A \ {x,y} := by
    intro i hi
    have d := g.doubles i (mem_of_mem_erase hi)
    exact mem_sdiff.mpr ⟨w.sub (ku hi),by
      simp [show i ≠ x from fun e => nonunit d (e.symm ▸ g.unit),
        show i ≠ y from fun e => nonunit d (e.symm ▸ hy)]⟩
  have n := card_le_card sub'
  rw [card_erase_of_mem hr,card_sdiff_of_subset sub] at n
  have := g.many
  have := (Fourteen.lower R S).2.1 (by omega)
  rw [Cut.edge_potential g.unit hy xy] at eq
  omega

private lemma mated_triangle (he : C.Eligible x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (cl : Whole M x K) (hr : r ∈ K) (lr : M.load r = 0) : TriangleData M x := by
  have h0 := C.mate_unloaded he g.unit hy xy
  obtain ⟨t,dt,at'⟩ := away C g he (.inl h0) cl
  have eq (i) (hi : i ∈ K) : M.load i = M.load x := by
    have := uniform g at' hr (by omega) i hi
    omega
  exact triangle C g he (fun _ h => (eq _ h).ge) ⟨r,hr,by omega⟩ cl
    (fun _ hi _ n m h => mated_common g hy xy at' dt eq hi n m h)

end Group


set_option maxHeartbeats 600000 in
private lemma wedge_order {x : M.Vert} (hx : M.IsUnitVert x)
    (K : Finset M.Vert) (hm : ∀ a b c, DoubleWedge M x a b c → a ∈ K) :
    let t := (M.centers.filter ((C.layerGraph ℓ).Adj x)).card
    deg (C.layerGraph ℓ) x + (M.units.filter ((C.layerGraph ℓ).Adj x)).card ≤
      3 * t + 2 * C.fLayer ℓ x + (K.filter ((C.layerGraph ℓ).Adj x)).card := by
  classical
  intro t
  let S := C.dartsAt ℓ x
  let c := fun d : (C.tri ℓ).graph.Dart => C.original ℓ d ∧ M.IsCenterVert d.snd
  let g := fun d => C.IsWhollyOriginalDart ℓ d
  let u := fun d => if c d then 1 else 0
  let v := fun d => if C.original ℓ d then 1 else 0
  have ho (d) (hd : d ∈ S) (h : C.original ℓ d) : (C.layerGraph ℓ).Adj x d.snd := by
    rw [← (C.at_iff ℓ _ _).mp hd]; exact h
  have hw (d) (hd : d ∈ S) (h : C.original ℓ d) (hn : ¬ c d) (hy : ¬ M.IsUnitVert d.snd) : M.IsDoubleVert d.snd := by
    have ht : ¬ M.IsCenterVert d.snd := fun e => hn ⟨h,e⟩
    have hp := (((loaded_minimum_properties _ M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 d.snd).1
    unfold LoadedMinFailure.IsCenterVert at ht
    unfold LoadedMinFailure.IsUnitVert at hy
    unfold LoadedMinFailure.IsDoubleVert
    omega
  have hu : ∑ d ∈ S, u d = t := by
    unfold u t
    rw [← card_filter]
    apply card_bij (fun d _ => d.snd)
    · intro d hd
      obtain ⟨hd,ho',hz⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,ho _ hd ho'⟩
    · intro d hd e hg eq
      exact Dart.ext _ _ (Prod.ext (((C.at_iff ℓ _ _).mp (mem_filter.mp hd).1).trans
        ((C.at_iff ℓ _ _).mp (mem_filter.mp hg).1).symm) eq)
    · intro z hz
      obtain ⟨hz,ha⟩ := mem_filter.mp hz
      exact ⟨⟨(x,z),C.layer_le_tri ℓ ha⟩,mem_filter.mpr
        ⟨(C.at_iff ℓ _ _).mpr rfl,ha,(mem_filter.mp hz).2⟩,rfl⟩
  let indic (T : Finset M.Vert) := fun d : (C.tri ℓ).graph.Dart =>
    if C.original ℓ d ∧ d.snd ∈ T then 1 else 0
  have ind (T : Finset M.Vert) : ∑ d ∈ S, indic T d = (T.filter ((C.layerGraph ℓ).Adj x)).card := by
    unfold indic
    rw [← card_filter]
    apply card_bij (fun d _ => d.snd)
    · intro d hd
      obtain ⟨hd,ho',hz⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hz,ho _ hd ho'⟩
    · intro d hd e hg eq
      exact Dart.ext _ _ (Prod.ext (((C.at_iff ℓ _ _).mp (mem_filter.mp hd).1).trans
        ((C.at_iff ℓ _ _).mp (mem_filter.mp hg).1).symm) eq)
    · intro z hz
      obtain ⟨hz,ha⟩ := mem_filter.mp hz
      exact ⟨⟨(x,z),C.layer_le_tri ℓ ha⟩,mem_filter.mpr
        ⟨(C.at_iff ℓ _ _).mpr rfl,ha,hz⟩,rfl⟩
  have hv : ∑ d ∈ S, v d = deg (C.layerGraph ℓ) x := C.orig_count ℓ x
  let B := fun (k : Bool) => S.filter fun d =>
    C.original ℓ d ∧ ¬ g (if k then C.nextSpoke ℓ d else d)
  have hh (k) : ∑ d ∈ S, (if d ∈ B k then 1 else 0) = C.fLayer ℓ x := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
    exact C.broken_card ℓ x k
  have hle (d) (hd : d ∈ S) : v d + indic M.units d ≤ u d + u (C.prevSpoke ℓ d) + u (C.nextSpoke ℓ d) +
      (if d ∈ B false then 1 else 0) + (if d ∈ B true then 1 else 0) + indic K d := by
    by_cases hu' : C.original ℓ d ∧ d.snd ∈ M.units
    · have xd := C.layer_le ℓ (ho d hd hu'.1)
      have du := (mem_filter.mp hu'.2).2
      have flank {j} (m : j ∈ S) (oj : C.original ℓ j) (dj : M.Y.Adj d.snd j.snd) : c j := by
        by_contra hn
        have xj := C.layer_le ℓ (ho _ m oj)
        have hj := hw _ m oj hn (fun h => dj.ne (mate_unique hx du h xd xj))
        exact mate_misses hx du xd hj xj dj
      have prev : c (C.prevSpoke ℓ d) ∨ d ∈ B false := by
        by_cases h : g d
        · exact .inl (flank ((C.at_iff ℓ _ _).mpr ((C.prev_src ℓ d).trans ((C.at_iff ℓ _ _).mp hd)))
            (((C.good_iff ℓ _).mp h).2.2) (C.corner_adj ℓ h).1)
        exact .inr (mem_filter.mpr ⟨hd,hu'.1,h⟩)
      have next : c (C.nextSpoke ℓ d) ∨ d ∈ B true := by
        by_cases h : g (C.nextSpoke ℓ d)
        · have hh := (C.corner_adj ℓ h).1
          rw [prev_next] at hh
          exact .inl (flank ((C.at_iff ℓ _ _).mpr ((C.next_src ℓ d).trans ((C.at_iff ℓ _ _).mp hd)))
            h.1 hh.symm)
        exact .inr (mem_filter.mpr ⟨hd,hu'.1,h⟩)
      unfold v indic u
      grind
    rw [show indic M.units d = 0 from ite_eq_right hu',add_zero]
    by_cases od : C.original ℓ d
    · by_cases hg : g d
      · by_cases hg' : g (C.nextSpoke ℓ d)
        · have hc : c d ∨ c (C.prevSpoke ℓ d) ∨ c (C.nextSpoke ℓ d) ∨ d.snd ∈ K := by
            by_contra! h
            have hp : C.prevSpoke ℓ d ∈ S :=
              (C.at_iff ℓ _ _).mpr ((C.prev_src ℓ d).trans ((C.at_iff ℓ _ _).mp hd))
            have ht : C.nextSpoke ℓ d ∈ S :=
              (C.at_iff ℓ _ _).mpr ((C.next_src ℓ d).trans ((C.at_iff ℓ _ _).mp hd))
            have op := ((C.good_iff ℓ _).mp hg).2.2
            have ot := (C.corner_adj ℓ hg').1
            rw [prev_next] at ot
            have dx := C.layer_le ℓ (ho _ hd od)
            have px := C.layer_le ℓ (ho _ hp op)
            have tx := C.layer_le ℓ (ho _ ht hg'.1)
            have dp := (C.corner_adj ℓ hg).1
            have nd : ¬ M.IsUnitVert d.snd := by
              intro du
              have np : ¬ M.IsUnitVert (C.prevSpoke ℓ d).snd :=
                fun e => dp.ne (mate_unique hx du e dx px)
              exact mate_misses hx du dx (hw _ hp op h.2.1 np) px dp
            have dd := hw _ hd od h.1 nd
            apply h.2.2.2
            refine hm d.snd (C.prevSpoke ℓ d).snd (C.nextSpoke ℓ d).snd ⟨dx,px,tx,dd,
              (hw _ hp op h.2.1 (fun e => mate_misses hx e px dd dx dp.symm)),
              (hw _ ht hg'.1 h.2.2.1 (fun e => mate_misses hx e tx dd dx ot)),dp,ot.symm,?_⟩
            intro he
            rw [prev_tgt] at he
            exact C.opposite_ne ℓ d he
          unfold v u indic
          grind
        · have hb : d ∈ B true := mem_filter.mpr ⟨hd,od,hg'⟩
          simp [v,hb,od]; omega
      · have hb : d ∈ B false := mem_filter.mpr ⟨hd,od,hg⟩
        simp [v,hb,od]; omega
    · simp [v,od]
  have := sum_le_sum hle
  rw [sum_add_distrib,hv,ind,sum_add_distrib,ind,sum_add_distrib,hh,sum_add_distrib,hh,sum_add_distrib,C.sum_next ℓ x u,
    sum_add_distrib,C.sum_prev ℓ x u,hu] at this
  omega


private lemma second_wedge {x y : M.Vert} (he : C.Eligible x)
    (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (xy : M.Y.Adj x y)
    (K : Finset M.Vert) (hk : K.card = 3) :
    ∃ a b c, DoubleWedge M x a b c ∧ a ∉ K := by
  classical
  by_contra! hn
  have h₀ := C.wedge_order 0 hx K hn
  have h₁ := C.wedge_order 1 hx K hn
  have cnt (A : Finset M.Vert) :
      (A.filter ((C.layerGraph 0).Adj x)).card + (A.filter ((C.layerGraph 1).Adj x)).card =
      (A.filter (M.Y.Adj x)).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun i h k =>
      SimpleGraph.disjoint_left.mp C.layers_disjoint x i (mem_filter.mp h).2 (mem_filter.mp k).2)]
    congr 1
    ext i
    simp only [mem_union,mem_filter,← C.layers_sup,sup_adj,and_or_left]
  have ct := (cnt M.centers).le.trans he.2.2.2.2
  have ck := (cnt K).le.trans (card_filter_le _ _)
  have cu := cnt M.units
  have m : y ∈ M.units.filter (M.Y.Adj x) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,xy⟩
  have := card_pos.mpr (show (M.units.filter (M.Y.Adj x)).Nonempty from ⟨y,m⟩)
  have hu := UnitRoot.unit_deg M hx
  rw [C.mate_unloaded he hx hy xy] at hu
  have eq : M.Y.neighborFinset x =
      (C.layerGraph 0).neighborFinset x ∪ (C.layerGraph 1).neighborFinset x := by
    ext w
    simp only [mem_neighborFinset,mem_union,← C.layers_sup,sup_adj]
  rw [eq] at hu
  have hs := card_union_le ((C.layerGraph 0).neighborFinset x) ((C.layerGraph 1).neighborFinset x)
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at h₀ h₁
  have hf := he.2.2.2.1
  unfold deficit f at hf
  omega

private lemma mated_case {x y : M.Vert} (he : C.Eligible x)
    (hy : M.IsUnitVert y) (xy : M.Y.Adj x y) (links : CliqueLinks M x)
    (wedge : ∃ a b c, DoubleWedge M x a b c ∧ M.Y.Adj b c) : TriangleData M x := by
  classical
  have hx := (mem_filter.mp he.1).2
  by_contra bad
  have high {K} (g : Group.Cluster M x K) (cl : Group.Whole M x K) (i) (hi : i ∈ K) :
      0 < M.load i := Nat.pos_of_ne_zero (fun e =>
    bad (Group.mated_triangle C g he hy xy cl hi e))
  obtain ⟨r,a,b,w,_⟩ := wedge
  obtain ⟨K,g,cl,hr,ha,hb⟩ := Group.component hx links w
  have kp := high g cl
  have k := Group.heavy g (by rw [C.mate_unloaded he hx hy xy]; exact kp)
  obtain ⟨s,d,e,w',ns⟩ := C.second_wedge he hx hy xy K k
  obtain ⟨L,g',cl',hs,_,_⟩ := Group.component hx links w'
  have ps := high g' cl' s hs
  obtain ⟨xr,xa,xb,dr,da,db,ra,rb,ab⟩ := w
  have xs := g'.spoke _ hs
  have ds := g'.doubles _ hs
  have ne (i) (hi : i ∈ K) : i ≠ s := fun e => ns (e ▸ hi)
  have miss : ¬ M.Y.Adj r s := fun h => ns (cl r hr s ds xs h)
  have rs := ne r hr
  obtain ⟨R,hc,_,hh,hv,hq,hd⟩ := Deletion.mates M hx hy xy xr xs
    (fun e => nonunit dr (e ▸ hy)) (fun e => nonunit ds (e ▸ hy)) rs miss
  have big := C.mate_size he hx hy xy
  have pr := kp r hr
  let A : R.FVert := ⟨a,(hv _).mpr ⟨xa.ne',fun e => nonunit da (e.symm ▸ hy),ra.ne',ne _ ha⟩⟩
  let B : R.FVert := ⟨b,(hv _).mpr ⟨xb.ne',fun e => nonunit db (e.symm ▸ hy),rb.ne',ne _ hb⟩⟩
  have cu (i : R.FVert) (d : M.IsDoubleVert i.val) (h : M.Y.Adj x i.val) : R.IsCUnit i := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd,UnitRoot.degIn_sum,sum_pair xy.ne]
    simp [show M.demand i.val = 2 from d,h.symm,mt Adj.symm (mate_misses hx hy xy d h)]
  have bound := (((excess_thirteen_no_unit_k8_and_edge_charge M R (by omega) (by omega)).2
    (by omega)).1 A B (cu A da xa) (cu B db xb) (g.clique ha hb ab)).1
  rw [hq,UnitRoot.degIn_sum,sum_pair rs] at bound
  have := kp a ha
  simp [A,ra.symm] at bound
  omega


namespace Group
variable {x y t r s j : M.Vert} {K : Finset M.Vert}

private lemma iso_potential {A : Finset M.Vert} (hx : M.IsIsolatedUnit x)
    (xr : M.Y.Adj x r) (xt : M.Y.Adj x t) (rt : r ≠ t) (nt : ¬ M.Y.Adj r t)
    (xa : x ∈ A) (rn : r ∉ A) (tn : t ∉ A) :
    (3 ≤ A.card → 14 ≤ M.potential A) ∧ (4 ≤ A.card → 17 ≤ M.potential A) := by
  classical
  obtain ⟨R,hv,_,_,hd⟩ := Deletion.plain M hx xr xt rt nt
  have sub : A \ {x} ⊆ R.fVerts := by
    intro i h
    obtain ⟨ia,ix⟩ := mem_sdiff.mp h
    exact (hv _).mpr ⟨mt mem_singleton.mpr ix,fun e => rn (e ▸ ia),fun e => tn (e ▸ ia)⟩
  obtain ⟨S,n,e,_⟩ := Cut.potential_remove R (singleton_subset_iff.mpr xa) sub (by
    intro v
    rw [hd,UnitRoot.degIn_sum,sum_singleton]; split <;> simp)
  rw [Cut.root_potential hx.1] at e
  rw [card_singleton] at n
  have h := Fourteen.lower R S
  constructor <;> intro h'
  · have := h.2.1 (by omega); omega
  have := h.2.2.1 (by omega); omega

variable (g : Cluster M x K)
include g

private lemma locally_min (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hp : M.load x = 1) (hm : ∀ w, M.Y.Adj x w → 1 ≤ M.load w)
    (cl : Whole M x K) : K.card = 3 := by
  classical
  by_cases heavy' : ∀ i ∈ K, M.load x < M.load i
  · exact heavy g heavy'
  push Not at heavy'
  obtain ⟨i,hi,lo⟩ := heavy'
  obtain ⟨t,_,a⟩ := away C g he (.inr ⟨hp,hx⟩) cl
  have load (v) (hv : v ∈ K) : M.load v = 1 := by
    have := uniform g a hi lo v hv
    have := hm _ (g.spoke v hv); omega
  have hk := g.many
  by_contra! hn
  apply hn
  refine no_large C g he (by rw [hp]; exact fun v h => hm _ (g.spoke _ h))
    ⟨i,hi,by omega⟩ cl ?_
  intro j hj s sx ns js r hr
  by_contra miss
  obtain ⟨U,A,w,xu,ku,h⟩ := partial_marks g a hr hj (by rw [hp,load _ hr])
    (by rw [load _ hj,load _ hr]) ns sx miss js {x,j} (by simp) (by simp)
    (by simp [g.spoke _ hj]) (by simp)
  have sub : insert x (K.erase r) ⊆ A := insert_subset (w.sub xu) (ku.trans w.sub)
  have le := card_le_card sub
  rw [card_insert_of_notMem (fun e => not_mem g (mem_of_mem_erase e)),card_erase_of_mem hr] at le
  have rt : r ≠ t := fun e => a.2.1 (e ▸ hr)
  have := (iso_potential hx (g.spoke _ hr) a.1 rt (a.2.2 _ hr) (w.sub xu)
    (fun m => disjoint_left.mp w.dis m (by simp))
    (fun m => disjoint_left.mp w.dis m (by simp))).2 (by omega)
  have := hm _ a.1
  omega

private lemma order_bound (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hp : M.load x = 1) (cl : Whole M x K) (n : K.card = 3)
    (j : M.Vert) (hj : j ∈ K) (lj : M.load j = 1) : 17 ≤ M.verts.card := by
  classical
  let X := M.Y.neighborFinset x
  let Y := M.Y.neighborFinset j
  have sub : X ∩ Y ⊆ K.erase j ∪ M.centers.filter (M.Y.Adj x) := by
    intro i hi
    simp only [X,Y,mem_inter,mem_neighborFinset] at hi
    by_cases hc : M.IsCenterVert i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,hi.1⟩)
    have d : M.IsDoubleVert i := by
      have p := (((loaded_minimum_properties _ M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i).1
      have u : M.demand i ≠ 1 := fun h => hx.2 _ h hi.1
      unfold LoadedMinFailure.IsCenterVert at hc
      unfold LoadedMinFailure.IsDoubleVert; omega
    exact mem_union_left _ (mem_erase.mpr ⟨hi.2.ne',cl _ hj _ d hi.1 hi.2⟩)
  have hi := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem hj,n] at hi
  have le := card_le_univ (X ∪ Y)
  rw [UnitRoot.size_eq] at le
  have eq := card_union_add_card_inter X Y
  have dx := UnitRoot.unit_deg M hx.1
  have dj := g.doubles _ hj
  change (deg M.Y j : ℤ) + M.load j - 10 = 2 at dj
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at dj
  have := he.2.2.2.2
  unfold X Y at *
  omega

end Group


namespace Cut
open UnitRoot Deletion

private lemma Witness.residual {B E U A : Finset M.Vert} (w : Witness M B E U A)
    (sizeB : 1 ≤ B.card) (n : B.card ≤ 3) :
    ∃ R : ProperChargedRestriction M, R.fVerts.card + U.card + B.card = M.verts.card ∧
      (∀ i, i ∈ R.fVerts ↔ i ∉ U ∧ i ∉ B) ∧
      R.H ≤ 11 + 6 * B.card - M.potential U - (∑ v ∈ B, (M.load v : ℤ)) -
        ((E \ (U ∪ B)).card : ℤ) ∧
      (∀ i : R.FVert, R.charge i = charge M B E i.val) ∧
      ∀ i : R.FVert, R.cDemand i = M.demand i.val - degIn M.Y U i.val -
        (if i.val ∈ E then 1 else 0) := by
  classical
  let W := univ \ (U ∪ B)
  let p := charge M B E
  let G := M.Y.induce (W : Set M.Vert)
  let e : G ↪g M.Y := Embedding.induce _
  let a (i : W) := 10 - p i.val
  have surv (Z : Finset W) (hu : Z.card < Fintype.card W) :
      GraphCapSurvivesInt (G.induce (Z : Set W)) (fun i => (a i.val : ℤ)) := by
    apply survive_of_not_fail
    intro h
    have hsub : Z.map e.toEmbedding ⊆ W := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.property
    have hh : W.card ≤ (Z.map e.toEmbedding).card :=
      w.minimal _ hsub (Fourteen.transfer_failure (Fourteen.mapIso e Z)
        (fun _ => rfl) (Fourteen.fail_cast h))
    rw [card_map] at hh
    rw [Fintype.card_coe] at hu
    omega
  have hp (v) : p v ≤ 10 := (top n v).trans (by decide)
  have H := (reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨w.failed,surv⟩
  have hn : ∀ U, ¬ PaysDemands G U (fun i => (deg G i : ℤ) + p i.val - 10) := by
    have he : (fun i : W => (deg G i : ℤ) - (a i : ℤ)) =
        fun i : W => (deg G i : ℤ) + p i.val - 10 := by
      funext i; have := hp i.val; unfold a; omega
    exact fun U hU => H.2 U ((congrArg (PaysDemands G U) he).mpr hU)
  have pos (i : ↥W) : 1 ≤ (deg G i : ℤ) + p i.val - 10 := by
    have := H.1 i
    have := hp i.val
    unfold a at *
    omega
  have dis := disjoint_of_subset_left w.sub w.dis
  have wb : Disjoint W B := disjoint_of_subset_right (subset_union_right (s₁ := U)) sdiff_disjoint
  have card := card_sdiff_add_card_eq_card (subset_univ (U ∪ B))
  rw [card_union_of_disjoint dis,card_univ,size_eq] at card
  have size : W.card + U.card + B.card = M.verts.card := by unfold W; omega
  have d (v : W) : deg G v + (degIn M.Y U v.val + degIn M.Y B v.val) = deg M.Y v.val := by
    have de := Fourteen.degIn_sdiff M.Y (subset_univ (U ∪ B)) v.val
    rw [deg_univ] at de
    change deg (M.Y.induce (W : Set M.Vert)) v + _ = _
    rw [deg_ind]
    simpa only [W,degIn_sum,sum_union dis,add_comm] using de
  have hl (v : W) : p v.val + deg G v ≤ deg D v.val.val := by
    have hh : M.load v.val + deg M.Y v.val ≤ deg D v.val.val := M.load_le_deg_loss _
    have := d v
    unfold p charge; omega
  let R : ProperChargedRestriction M :=
    ⟨W,by omega,fun i => p i.val,fun _ => hp _,hl,pos,hn⟩
  refine ⟨R,size,fun i => by change i ∈ W ↔ _; simp [W],?_,fun _ => rfl,?_⟩
  · have h := complement_eq M (W ∪ B)
    have eq : univ \ (W ∪ B) = U := by
      ext i
      have : i ∈ U → i ∉ B := fun hi => disjoint_left.mp dis hi
      simp [W]; tauto
    rw [eq,edge_add _ _ _ wb,sum_union wb,card_union_of_disjoint wb,
      ← Nat.cast_sum] at h
    have hs : (∑ i ∈ W, p i) + (E \ (U ∪ B)).card =
        (∑ i ∈ W, M.load i) + ∑ i ∈ W, degIn M.Y B i := by
      rw [show E \ (U ∪ B) = W.filter (· ∈ E) by ext; simp [W]; tauto,
        card_filter,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have := w.active i
      unfold p charge
      split <;> grind
    change (inducedEdges M.Y W : ℤ) + (∑ v : ↥W, (p v.val : ℤ)) - 6 * (W.card : ℤ) ≤ _
    rw [← attach_eq_univ,sum_attach W (fun v => (p v : ℤ)),← Nat.cast_sum]
    have := upper M
    omega
  intro i
  change (deg G i : ℤ) + p i.val - 10 = _
  have hi := d i
  have ha := w.active i.val
  unfold p charge LoadedMinFailure.demand
  split_ifs <;> grind

end Cut


namespace Group
variable {x t z r s a b : M.Vert} {K L : Finset M.Vert}

private lemma extra_edge (he : C.Eligible x) (hx : M.IsIsolatedUnit x) (px : M.load x ≤ 1)
    (hz : M.IsCenterVert z) (xz : M.Y.Adj x z) (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (zr : M.Y.Adj z r) (zs : M.Y.Adj z s) (ne : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (high : 3 ≤ M.load r + M.load s)
    (da : M.IsDoubleVert a) (xa : M.Y.Adj x a) (ar : M.Y.Adj a r) (as' : a ≠ s)
    (br : b ≠ r) (bs : b ≠ s) (ab : M.Y.Adj a b)
    (hb : (M.IsDoubleVert b ∧ M.Y.Adj x b) ∨ (M.IsUnitVert b ∧ b ≠ x)) :
    M.load a ≤ 1 := by
  classical
  obtain ⟨R,hv,hh,hq,hd⟩ := Deletion.extra M hx hz xz xr xs zr zs ne hn
  have card : 9 ≤ R.fVerts.card := by
    have e : R.fVerts = univ \ {x,r,s} := by ext; simp [hv]
    rw [e,card_sdiff_of_subset (subset_univ _),card_univ,UnitRoot.size_eq]
    have := C.isolated_size hx (by omega)
    simp [xr.ne,xs.ne,ne]; omega
  have cu (i : R.FVert) (d : M.IsDoubleVert i.val) (h : M.Y.Adj x i.val) : R.IsCUnit i := by
    have nz : i.val ≠ z := fun e => by
      rw [e] at d
      unfold LoadedMinFailure.IsDoubleVert at d
      unfold LoadedMinFailure.IsCenterVert at hz; omega
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [show M.demand i.val = 2 from d,h.symm,nz]
  have hq' (i) : R.charge i ≤ 7 := by
    have := UnitRoot.five M i.val
    rw [hq,UnitRoot.degIn_sum,sum_pair ne]
    split_ifs <;> omega
  have hc' : 5 ≤ R.cUnits.card := by
    let T := M.centers.filter (M.Y.Adj x)
    let U := R.cUnits.image Subtype.val
    have sub : M.Y.neighborFinset x ⊆ T ∪ {r,s} ∪ U := by
      intro i hi
      rw [mem_neighborFinset] at hi
      by_cases ht : M.IsCenterVert i
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,hi⟩))
      by_cases hg : i ∈ ({r,s} : Finset M.Vert)
      · exact mem_union_left _ (mem_union_right _ hg)
      have di : M.IsDoubleVert i := by
        have hp' := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i).1
        have hy : ¬ M.IsUnitVert i := fun e => hx.2 _ e hi
        unfold LoadedMinFailure.IsCenterVert at ht
        unfold LoadedMinFailure.IsUnitVert at hy
        unfold LoadedMinFailure.IsDoubleVert
        omega
      simp only [mem_insert,mem_singleton,not_or] at hg
      let w : R.FVert := ⟨i,(hv _).mpr ⟨hi.ne',hg⟩⟩
      exact mem_union_right _ (mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,cu w di hi⟩,rfl⟩)
    have hcard := (card_le_card sub).trans (card_union_le _ _)
    have hbound := card_union_le T ({r,s} : Finset M.Vert)
    rw [card_pair ne] at hbound
    have : U.card ≤ R.cUnits.card := card_image_le
    have : T.card ≤ 2 := he.2.2.2.2
    have := UnitRoot.unit_deg M hx.1
    omega
  let A : R.FVert := ⟨a,(hv _).mpr ⟨xa.ne',ar.ne,as'⟩⟩
  let B : R.FVert := ⟨b,(hv _).mpr ⟨hb.elim (fun h => h.2.ne') And.right,br,bs⟩⟩
  have cb : R.IsCUnit B := by
    rcases hb with h|⟨d,_⟩
    · exact cu B h.1 h.2
    unfold ProperChargedRestriction.IsCUnit
    have nz : b ≠ z := fun e => by
      rw [e] at d
      unfold LoadedMinFailure.IsUnitVert at d
      unfold LoadedMinFailure.IsCenterVert at hz; omega
    rw [hd]; simp [B,show M.demand b = 1 from d,mt Adj.symm (hx.2 b d),nz]
  have az : a ≠ z := fun e => by
    rw [e] at da
    unfold LoadedMinFailure.IsDoubleVert at da
    unfold LoadedMinFailure.IsCenterVert at hz; omega
  have hle := Fourteen.edge_light R card (by omega) hq' hc' A B (cu A da xa) cb ab
  rw [hq,UnitRoot.degIn_sum,sum_pair ne] at hle
  simp [A,ar,az] at hle
  omega

private def Bridge (M : LoadedMinFailure D) (x : M.Vert) (K : Finset M.Vert) : Prop :=
  ∃ z t, M.IsCenterVert z ∧ M.Y.Adj x z ∧ (∀ i ∈ K, M.Y.Adj i z) ∧
    Away M x K t ∧ M.Y.Adj z t

variable (g : Cluster M x K)
include g

private lemma bridge_light (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hp : M.load x = 1) (hm : ∀ w, M.Y.Adj x w → 1 ≤ M.load w)
    (br : Bridge M x K) : ∀ i ∈ K, M.load i = 1 := by
  classical
  obtain ⟨z,t,hz,xz,kz,at',zt⟩ := br
  suffices ∃ i ∈ K, M.load i ≤ 1 by
    obtain ⟨i,hi,li⟩ := this
    intro j hj
    have := uniform g at' hi (by omega) j hj
    have := hm _ (g.spoke _ hj); omega
  by_contra! high
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < K.card from lt_of_lt_of_le (by decide) g.many)
  obtain ⟨a,ha,ar,_⟩ := third g (i := r) (j := r)
  obtain ⟨b,hb,ba,br⟩ := third g (i := a) (j := r)
  have ne (i) (hi : i ∈ K) : i ≠ t := fun e => at'.2.1 (e ▸ hi)
  exact (high _ ha).not_ge (extra_edge C he hx hp.le hz xz (g.spoke _ hr) at'.1
    (kz _ hr).symm zt (ne _ hr) (at'.2.2 _ hr) (by have := high _ hr; have := hm _ at'.1; omega)
    (g.doubles _ ha) (g.spoke _ ha) (g.clique ha hr ar) (ne _ ha)
    br (ne _ hb) (g.clique ha hb ba.symm) (.inl ⟨g.doubles _ hb,g.spoke _ hb⟩))

end Group


namespace Group
variable {x t z r s : M.Vert} {K L : Finset M.Vert}
variable (g : Cluster M x K)
include g

private lemma bridge_triangle (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hp : M.load x = 1) (hm : ∀ w, M.Y.Adj x w → 1 ≤ M.load w)
    (cl : Whole M x K) (bridge : Bridge M x K)
    (o : Cluster M x L) (dis : Disjoint K L) : TriangleData M x := by
  classical
  have load := bridge_light C g he hx hp hm bridge
  have n := locally_min C g he hx hp hm cl
  obtain ⟨z,t,hz,xz,kz,a,zt⟩ := bridge
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < K.card by omega)
  have big := order_bound C g he hx hp cl n _ hv (load _ hv)
  refine triangle C g he (fun i hi => by rw [load _ hi,hp]) ⟨v,hv,(load _ hv).le⟩ cl ?_
  intro j hj s sx ns js r hr
  by_contra miss
  have xs : ¬ M.Y.Adj x s := fun e => miss (full g hj e ns js r hr)
  have rt : r ≠ t := fun e => a.2.1 (e ▸ hr)
  have rs : r ≠ s := fun e => ns (e ▸ hr)
  have ts : t ≠ s := fun e => xs (e ▸ a.1)
  have zn (w : M.Vert) (dw : M.IsDoubleVert w) : w ≠ z := fun e => by
    rw [e] at dw
    unfold LoadedMinFailure.IsDoubleVert at dw
    unfold LoadedMinFailure.IsCenterVert at hz; omega
  have lt := hm t a.1
  have lr := load r hr
  obtain ⟨U,A,w,xu,ku,h⟩ := partial_marks g a hr hj (by omega)
    (by rw [load _ hj,lr]) ns sx miss js {x,j,z} (by simp) (by simp)
    (by simp [g.spoke _ hj,xz,kz _ hj]) (by
      intro i hi ix ij
      have : i = z := by simpa [ix,ij] using hi
      subst i
      refine ⟨kz _ hr,?_⟩
      have := hm _ xz
      simp [Cut.charge,UnitRoot.degIn_sum,sum_pair ts,zt]
      omega)
  have sub : insert x (K.erase r) ⊆ U := insert_subset xu ku
  have size : (insert x (K.erase r)).card = 3 := by
    rw [card_insert_of_notMem (fun e => not_mem g (mem_of_mem_erase e)),card_erase_of_mem hr,n]
  have le := card_le_card (sub.trans w.sub)
  have floor := iso_potential hx (g.spoke _ hr) a.1 rt (a.2.2 _ hr) (w.sub xu)
    (fun m => disjoint_left.mp w.dis m (by simp))
    (fun m => disjoint_left.mp w.dis m (by simp))
  have bound : A.card ≤ 3 := by
    by_contra! h'
    have := floor.2 h'; omega
  have ua := eq_of_subset_of_card_le w.sub (by have := card_le_card sub; omega)
  subst A
  have eq := eq_of_subset_of_card_le sub (by omega)
  have zu : z ∉ U := by
    rw [← eq]
    exact fun m => (mem_insert.mp m).elim xz.ne'
      (fun e => zn _ (g.doubles _ (mem_of_mem_erase e)) rfl)
  have ez : 1 ≤ (({x,j,z} : Finset M.Vert) \ (U ∪ {r,t,s})).card := by
    exact card_pos.mpr ⟨z,by simp [zu,(kz _ hr).ne',zt.ne,show z ≠ s from fun e => xs (e ▸ xz)]⟩
  obtain ⟨R,hc,mem,hi,hq,hd⟩ := w.residual (by simp [rt,rs,ts]) (by simp [rt,rs,ts])
  rw [card_insert_of_notMem (by simp [rt,rs]),card_pair ts] at hc hi
  rw [sum_insert (by simp [rt,rs]),sum_pair ts] at hi
  have low := floor.1 (by omega)
  have hl := Fourteen.lower R univ
  have card : 9 ≤ R.fVerts.card := by omega
  have lo := hl.2.2.1 (by rw [Fourteen.size]; omega)
  rw [Fourteen.total] at lo
  have hH : R.H = 12 := by omega
  have outside (i) (il : i ∈ L) : i ∉ K := disjoint_left.mp dis.symm il
  have vert (i) (il : i ∈ L) (it : i ≠ t) : i ∈ R.fVerts := by
    have ir : i ≠ r := fun e => outside _ il (e.symm ▸ hr)
    have is' : i ≠ s := fun e => xs (e ▸ o.spoke _ il)
    rw [mem,← eq]; simp [(o.spoke _ il).ne',ir,it,is',outside _ il]
  let f (i) (h : i ∈ L) (it : i ≠ t) : R.FVert := ⟨i,vert _ h it⟩
  have unit (i) (il : i ∈ L) (it : i ≠ t) : R.IsCUnit (f i il it) := by
    have ij : i ≠ j := fun e => outside _ il (e.symm ▸ hj)
    have d : degIn M.Y U i = 1 := by
      rw [← eq,UnitRoot.degIn_sum,sum_insert (fun e => not_mem g (mem_of_mem_erase e)),
        ite_eq_left (o.spoke _ il).symm]
      rw [sum_eq_zero,add_zero]
      intro b hb
      exact ite_eq_right (fun e => outside _ il
        (cl b (mem_of_mem_erase hb) _ (o.doubles _ il) (o.spoke _ il) e.symm))
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [f,show M.demand i = 2 from o.doubles _ il,d,
      (o.spoke _ il).ne',ij,zn _ (o.doubles _ il)]
  have charge (i) (il : i ∈ L) (it : i ≠ t) :
      1 + (if M.Y.Adj i t then 1 else 0) ≤ R.charge (f i il it) := by
    have ij : i ≠ j := fun e => outside _ il (e.symm ▸ hj)
    rw [hq]
    simp [f,Cut.charge,UnitRoot.degIn_sum,sum_insert (show r ∉ ({t,s} : Finset M.Vert) by simp [rt,rs]),sum_pair ts,
      (o.spoke _ il).ne',ij,zn _ (o.doubles _ il)]
    have := hm _ (o.spoke _ il)
    split_ifs <;> omega
  obtain ⟨i,il,it,_⟩ := third o (i := t) (j := t)
  obtain ⟨b,bl,bt,bi⟩ := third o (i := t) (j := i)
  have ib : R.F.Adj (f _ il it) (f _ bl bt) := o.clique il bl bi.symm
  have cost := charge _ il it
  by_cases tl : t ∈ L
  · have := (((excess_thirteen_no_unit_k8_and_edge_charge M R card (by omega)).2 hH).1
      _ _ (unit _ il it) (unit _ bl bt) ib).1
    rw [ite_eq_left (show M.Y.Adj i t from o.clique il tl it)] at cost
    omega
  obtain ⟨u,ul,ui,ub⟩ := third o (i := i) (j := b)
  have ut : u ≠ t := fun e => tl (e ▸ ul)
  have iu : R.F.Adj (f _ il it) (f _ ul ut) := o.clique il ul ui.symm
  have := triple_zero R card hH _ _ _ (unit _ il it) (unit _ bl bt) (unit _ ul ut)
    ib iu (fun e => ub (congrArg Subtype.val e.symm))
  omega

end Group


-- Both original links may be viewed on a single vertex set, since their
-- nonisolated vertices belong to disjoint layer neighborhoods.
private noncomputable def linksAt (x : M.Vert) := C.origLink 0 x ⊔ C.origLink 1 x

private lemma rim_iff {x v w : M.Vert} :
    (C.linksAt x).Adj v w ↔ ∃ i, (C.origLink i x).Adj v w := by
  rw [linksAt,sup_adj]
  exact ⟨fun h => h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩),fun ⟨i,h⟩ => by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> tauto⟩

private lemma rim_adj {x v w : M.Vert} (h : (C.linksAt x).Adj v w) :
    M.Y.Adj x v ∧ M.Y.Adj x w ∧ M.Y.Adj v w := by
  obtain ⟨i,h⟩ := C.rim_iff.mp h
  refine ⟨C.layer_le i (C.link_neighbor i h.symm),C.layer_le i (C.link_neighbor i h),?_⟩
  rw [origLink,fromRel_adj] at h
  rcases h.2 with ⟨d,rfl,hd,rfl,rfl⟩|⟨d,rfl,hd,rfl,rfl⟩
  · exact (C.corner_adj i hd).1
  exact (C.corner_adj i hd).1.symm

private lemma layer_of {x v : M.Vert} (h : M.Y.Adj x v) : ∃ i, (C.layerGraph i).Adj x v := by
  rw [← C.layers_sup,sup_adj] at h
  exact h.elim (fun e => ⟨0,e⟩) fun e => ⟨1,e⟩

private lemma rim_layer {x v w : M.Vert} (h : (C.layerGraph ℓ).Adj x v) :
    (C.linksAt x).Adj v w ↔ (C.origLink ℓ x).Adj v w := by
  refine ⟨fun e => ?_,fun e => C.rim_iff.mpr ⟨ℓ,e⟩⟩
  obtain ⟨i,k⟩ := C.rim_iff.mp e
  rwa [C.same_layer h (C.link_neighbor i k.symm)]

private lemma rim_nbr {x v : M.Vert} (h : (C.layerGraph ℓ).Adj x v) :
    (C.linksAt x).neighborFinset v = (C.origLink ℓ x).neighborFinset v := by
  ext w; simp only [mem_neighborFinset,C.rim_layer ℓ h]

private lemma rim_upper {x : M.Vert} (v : M.Vert) : ((C.linksAt x).neighborFinset v).card ≤ 2 := by
  classical
  by_cases hv : M.Y.Adj x v
  · obtain ⟨i,hi⟩ := C.layer_of hv
    let d : (C.tri i).graph.Dart := ⟨(x,v),C.layer_le_tri i hi⟩
    have sub : (C.origLink i x).neighborFinset v ⊆
        {(C.prevSpoke i d).snd,(C.nextSpoke i d).snd} := by
      intro w hw
      rw [mem_neighborFinset,origLink,fromRel_adj] at hw
      rcases hw.2 with ⟨e,he,hg,hs,rfl⟩|⟨e,he,hg,rfl,hs⟩
      · have eq : e = d := Dart.ext _ _ (Prod.ext he hs)
        subst e
        exact mem_insert_self _ _
      have eq : C.prevSpoke i e = d := Dart.ext _ _ (Prod.ext ((C.prev_src i e).trans he) hs)
      exact mem_insert.mpr (.inr (mem_singleton.mpr (by rw [← eq,next_prev])))
    rw [C.rim_nbr i hi]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have h : (C.linksAt x).neighborFinset v = ∅ := eq_empty_of_forall_notMem
    fun _ h => hv (C.rim_adj ((mem_neighborFinset _ _ _).mp h)).1
  simp [h]

private lemma rim_uniform {x : M.Vert} (he : C.Eligible x) (P : M.Vert → Prop)
    (cl : ∀ u v, (C.linksAt x).Adj u v → P u → P v) {a b : M.Vert}
    (ha : (C.layerGraph ℓ).Adj x a) (hb : (C.layerGraph ℓ).Adj x b)
    (h : P a) : P b := by
  by_contra hn
  let A : (C.tri ℓ).graph.Dart := ⟨(x,a),C.layer_le_tri ℓ ha⟩
  let B : (C.tri ℓ).graph.Dart := ⟨(x,b),C.layer_le_tri ℓ hb⟩
  obtain ⟨d,hd,⟨od,zd⟩,hnd⟩ := C.transition ℓ (x := x) (a := A) (b := B)
    (fun d => C.original ℓ d ∧ P d.snd) rfl rfl ⟨ha,h⟩ (fun h => hn h.2)
  obtain ⟨e,hg,⟨oe,ze⟩,hne⟩ := C.transition ℓ (x := x) (a := B) (b := A)
    (fun d => C.original ℓ d ∧ ¬ P d.snd) rfl rfl ⟨hb,hn⟩ (fun g => g.2 h)
  have eq (v : (C.tri ℓ).graph.Dart) (hv : v ∈ C.dartsAt ℓ x)
      (hk : C.IsWhollyOriginalDart ℓ (C.nextSpoke ℓ v)) :
      P v.snd ↔ P (C.nextSpoke ℓ v).snd := by
    have h₂ := C.corner_link ℓ _ hk
    rw [prev_next,next_src,(C.at_iff ℓ _ _).mp hv] at h₂
    have h' := C.rim_iff.mpr ⟨ℓ,h₂⟩
    exact ⟨cl _ _ h'.symm,cl _ _ h'⟩
  have hcard := (C.broken_card ℓ x true).le.trans (C.one_break ℓ he)
  have hh := card_le_one.mp hcard d (mem_filter.mpr ⟨hd,od,fun g =>
    hnd ⟨g.1,(eq d hd g).mp zd⟩⟩) e (mem_filter.mpr ⟨hg,oe,fun g =>
    hne ⟨g.1,mt (eq e hg g).mpr ze⟩⟩)
  exact ze (hh ▸ zd)

private lemma rim_two {x a b c : M.Vert} (he : C.Eligible x)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (xc : M.Y.Adj x c)
    (P Q : M.Vert → Prop) (p : ∀ u v, (C.linksAt x).Adj u v → P u → P v)
    (q : ∀ u v, (C.linksAt x).Adj u v → Q u → Q v)
    (pa : P a) (qb : Q b) (pb : ¬ P b) (pc : ¬ P c) (qc : ¬ Q c) : False := by
  obtain ⟨i,hi⟩ := C.layer_of xa
  obtain ⟨j,hj⟩ := C.layer_of xb
  obtain ⟨k,hk⟩ := C.layer_of xc
  rcases (show i = j ∨ i = k ∨ j = k by omega) with rfl|rfl|rfl
  · exact pb (C.rim_uniform i he P p hi hj pa)
  · exact pc (C.rim_uniform i he P p hi hk pa)
  exact qc (C.rim_uniform j he Q q hj hk qb)


private structure Tips (x a b : M.Vert) : Prop where
  degree : ∀ i, M.Y.Adj x i → ((C.linksAt x).neighborFinset i).card +
    (if i = a then 1 else 0) + (if i = b then 1 else 0) = 2
  shared : M.IsDoubleVert a → M.IsDoubleVert b → a ≠ b ∧
    ∃ v, M.IsUnitVert v ∧ M.Y.Adj a v ∧ M.Y.Adj b v ∧ v ≠ x

private lemma open_tips {x : M.Vert} (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hf : C.fLayer ℓ x = 1) : ∃ a b, C.Tips x a b ∧ M.Y.Adj x a ∧ M.Y.Adj x b := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.zero_lt_one.trans_eq ((C.broken_card ℓ x false).trans hf).symm)
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.zero_lt_one.trans_eq ((C.broken_card ℓ x true).trans hf).symm)
  obtain ⟨ha,oa,ba⟩ := mem_filter.mp ha
  obtain ⟨hb,ob,bb⟩ := mem_filter.mp hb
  have ax := (C.at_iff ℓ _ _).mp ha
  have bx := (C.at_iff ℓ _ _).mp hb
  have xa : (C.layerGraph ℓ).Adj x a.snd := ax ▸ oa
  have xb : (C.layerGraph ℓ).Adj x b.snd := bx ▸ ob
  refine ⟨a.snd,b.snd,⟨?_,?_⟩,C.layer_le ℓ xa,C.layer_le ℓ xb⟩
  · intro i xi
    obtain ⟨j,hj⟩ := C.layer_of xi
    let d : (C.tri j).graph.Dart := ⟨(x,i),C.layer_le_tri j hj⟩
    have fj (h : 1 ≤ C.fLayer j x) : j = ℓ := by
      have := he.2.2.2.1
      unfold deficit f at this
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
        rcases (show ℓ = 0 ∨ ℓ = 1 by omega) with rfl|rfl <;> omega
    have u (k : Bool) (e : (C.tri ℓ).graph.Dart) (ex : e.fst = x)
        (oe : C.original ℓ e)
        (be : ¬ C.IsWhollyOriginalDart ℓ (if k then C.nextSpoke ℓ e else e)) :
        ¬ C.IsWhollyOriginalDart j (if k then C.nextSpoke j d else d) ↔ i = e.snd := by
      by_cases je : j = ℓ
      · subst j
        have de : d = e ↔ i = e.snd :=
          ⟨fun h => congrArg (fun w : (C.tri ℓ).graph.Dart => w.snd) h,
            fun h => Dart.ext _ _ (Prod.ext ex.symm h)⟩
        rw [← de]
        exact ⟨fun h => card_le_one.mp ((C.broken_card ℓ x k).trans hf).le d
          (mem_filter.mpr ⟨(C.at_iff ℓ _ _).mpr rfl,hj,h⟩) e
          (mem_filter.mpr ⟨(C.at_iff ℓ _ _).mpr ex,oe,be⟩),fun h => h.symm ▸ be⟩
      refine ⟨fun h => (je (fj ?_)).elim,fun h => (je (C.same_layer hj ?_)).elim⟩
      · rw [← C.broken_card j x k]
        exact card_pos.mpr ⟨d,mem_filter.mpr ⟨(C.at_iff j _ _).mpr rfl,hj,h⟩⟩
      rw [h,← ex]; exact oe
    have l : ¬ C.IsWhollyOriginalDart j d ↔ i = a.snd := u false a ax oa ba
    have r : ¬ C.IsWhollyOriginalDart j (C.nextSpoke j d) ↔ i = b.snd := u true b bx ob bb
    have eq : (C.linksAt x).neighborFinset i =
        (if C.IsWhollyOriginalDart j d then {(C.prevSpoke j d).snd} else ∅) ∪
        (if C.IsWhollyOriginalDart j (C.nextSpoke j d) then {(C.nextSpoke j d).snd} else ∅) := by
      rw [C.rim_nbr j hj]
      ext w
      rw [mem_neighborFinset,mem_union]
      have m (P : Prop) [Decidable P] (u : M.Vert) : w ∈ (if P then ({u} : Finset M.Vert) else ∅) ↔ P ∧ w = u := by
        split <;> rename_i h <;> simp [h]
      rw [m,m]
      constructor
      · intro h
        rw [origLink,fromRel_adj] at h
        rcases h.2 with ⟨e,he,hg,hs,rfl⟩|⟨e,he,hg,rfl,hs⟩
        · have : e = d := Dart.ext _ _ (Prod.ext he hs)
          subst e
          exact .inl ⟨hg,rfl⟩
        have eq : C.prevSpoke j e = d := Dart.ext _ _ (Prod.ext ((C.prev_src j e).trans he) hs)
        rw [← eq,next_prev]
        exact .inr ⟨hg,rfl⟩
      rintro (⟨h,rfl⟩|⟨h,rfl⟩)
      · exact C.corner_link j _ h
      have g := (C.corner_link j _ h).symm
      rw [prev_next,next_src] at g
      exact g
    have ne : (C.prevSpoke j d).snd ≠ (C.nextSpoke j d).snd := by
      rw [prev_tgt]; exact C.opposite_ne j d
    rw [eq]
    split_ifs <;> simp [ne] <;> grind
  intro da db
  by_contra! hn
  exact C.ends_mem_J ℓ he hx hf a b ha hb oa ob ba bb da db hn

private lemma tips {x : M.Vert} (he : C.Eligible x) (hx : M.IsIsolatedUnit x) :
    ∃ a b, C.Tips x a b ∧ ((M.Y.Adj x a ∧ M.Y.Adj x b ∧ C.deficit x = 1) ∨
      (a = x ∧ b = x ∧ C.deficit x = 2)) := by
  have hf := he.2.2.2.1
  unfold deficit f at hf
  by_cases h : ∃ i, C.fLayer i x = 1
  · obtain ⟨i,hi⟩ := h
    obtain ⟨a,b,t,xa,xb⟩ := C.open_tips i he hx hi
    exact ⟨a,b,t,.inl ⟨xa,xb,by unfold deficit f
                                rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> omega⟩⟩
  have closed (i) : C.fLayer i x = 0 := by
    have := C.one_break i he
    have := not_exists.mp h i; omega
  refine ⟨x,x,⟨?_,fun d => (nonunit d hx.1).elim⟩,.inr ⟨rfl,rfl,by simp [deficit,f,closed]⟩⟩
  intro v xv
  simp only [xv.ne',ite_false,add_zero]
  refine le_antisymm (C.rim_upper _) ?_
  by_contra! bad
  obtain ⟨i,hi⟩ := C.layer_of xv
  rw [C.rim_nbr i hi] at bad
  let d : (C.tri i).graph.Dart := ⟨(x,v),C.layer_le_tri i hi⟩
  have g (k : Bool) : C.IsWhollyOriginalDart i (if k then C.nextSpoke i d else d) := by
    by_contra hn
    exact (not_lt_of_ge ((C.broken_card i x k).trans (closed i)).le) (card_pos.mpr ⟨d,mem_filter.mpr ⟨(C.at_iff i _ _).mpr rfl,show C.original i d from hi,hn⟩⟩)
  have b : deg (C.origLink i x) v ≤ 1 := by
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree]
    omega
  exact (C.end_break i d b).elim (fun e => e (g false)) (fun e => e (g true))


namespace Group
variable {x a b : M.Vert} {K L : Finset M.Vert}

private lemma types (hx : M.IsIsolatedUnit x) {i} (xi : M.Y.Adj x i) :
    M.IsDoubleVert i ∨ M.IsCenterVert i := by
  have p := (((loaded_minimum_properties _ M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i).1
  have n : M.demand i ≠ 1 := fun h => hx.2 _ h xi
  unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.IsCenterVert; omega

private def Zone (M : LoadedMinFailure D) (K : Finset M.Vert) (z : M.Vert) : Prop :=
  z ∈ K ∨ (M.IsCenterVert z ∧ ∀ i ∈ K, M.Y.Adj i z)

private lemma zone_closed (hx : M.IsIsolatedUnit x) (g : Cluster M x K) (cl : Whole M x K)
    (nb : ¬ Bridge M x K) (i j) (e : (C.linksAt x).Adj i j) (h : Zone M K i) :
    Zone M K j := by
  obtain ⟨xi,xj,ij⟩ := C.rim_adj e
  by_cases jk : j ∈ K
  · exact .inl jk
  have ex : ∃ w ∈ K, M.Y.Adj w j := by
    rcases h with h|⟨di,f⟩
    · exact ⟨i,h,ij⟩
    by_contra! miss
    exact nb ⟨i,j,di,xi,f,⟨xj,jk,miss⟩,ij⟩
  obtain ⟨w,hw,wj⟩ := ex
  exact .inr ⟨(types hx xj).resolve_left (fun d => jk (cl w hw _ d xj wj)),full g hw xj jk wj⟩

private lemma two_groups (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hp : M.load x = 1) (hm : ∀ w, M.Y.Adj x w → 1 ≤ M.load w)
    (g : Cluster M x K) (cl : Whole M x K) (o : Cluster M x L) (cl' : Whole M x L)
    (dis : Disjoint K L) : TriangleData M x := by
  classical
  by_contra hn
  have z := zone_closed C hx g cl (fun h => hn (bridge_triangle C g he hx hp hm cl h o dis))
  have z' := zone_closed C hx o cl' (fun h => hn (bridge_triangle C o he hx hp hm cl' h g dis.symm))
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by have := g.many; omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < L.card by have := o.many; omega)
  have sub : M.doubles.filter (M.Y.Adj x) ⊆ K ∪ L := by
    intro w hw
    obtain ⟨dw,xw⟩ := mem_filter.mp hw
    have no {U} {v} (d : M.IsDoubleVert v) (nv : v ∉ U) : ¬ Zone M U v := by
      rintro (e|⟨e,_⟩)
      · exact nv e
      unfold LoadedMinFailure.IsCenterVert at e
      unfold LoadedMinFailure.IsDoubleVert at d; omega
    by_contra bad
    exact C.rim_two he (g.spoke _ hi) (o.spoke _ hj) xw _ _ z z' (.inl hi) (.inl hj)
      (no (o.doubles _ hj) (disjoint_left.mp dis.symm hj))
      (no (mem_filter.mp dw).2 (fun h => bad (mem_union_left _ h)))
      (no (mem_filter.mp dw).2 (fun h => bad (mem_union_right _ h)))
  have := (card_le_card sub).trans (card_union_le _ _)
  have := bigger C g he (.inr ⟨hp,hx⟩)
  have := locally_min C g he hx hp hm cl
  have := locally_min C o he hx hp hm cl'; omega

private lemma outside_matching (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (hp : M.load x = 1) (hm : ∀ w, M.Y.Adj x w → 1 ≤ M.load w)
    (g : Cluster M x K) (cl : Whole M x K) (links : CliqueLinks M x)
    (bad : ¬ TriangleData M x) (a b c) (w : DoubleWedge M x a b c) : a ∈ K := by
  by_contra h
  obtain ⟨L,o,cl',al,_⟩ := component hx.1 links w
  refine bad (two_groups C he hx hp hm g cl o cl' ?_)
  refine disjoint_left.mpr fun i hi il =>
    h (cl i hi a (o.doubles _ al) (o.spoke _ al) (o.clique il al (fun e => h (e ▸ hi))))

end Group

namespace Tips
open UnitRoot
variable {x a b : M.Vert} (f : C.Tips x a b)
include f

private lemma count {X T : Finset M.Vert} (sub : ∀ i ∈ X, M.Y.Adj x i)
    (dis : Disjoint X T)
    (cl : ∀ i ∈ X, ∀ j, (C.linksAt x).Adj i j → j ∈ X ∪ T) :
    2 * inducedEdges (C.linksAt x) X + (∑ z ∈ T, degIn (C.linksAt x) X z) +
      (if a ∈ X then 1 else 0) + (if b ∈ X then 1 else 0) = 2 * X.card := by
  classical
  have deg (i) (hi : i ∈ X) : degIn (C.linksAt x) X i + degIn (C.linksAt x) T i =
      ((C.linksAt x).neighborFinset i).card := by
    rw [← show degIn (C.linksAt x) (X ∪ T) i = degIn (C.linksAt x) X i +
        degIn (C.linksAt x) T i from by simp only [degIn_sum,sum_union dis],
      Fourteen.degIn_card]
    congr 1
    ext j
    simp only [mem_filter,mem_neighborFinset,and_iff_right_of_imp (cl i hi j)]
  have h := sum_congr (s₁ := X) (s₂ := X) rfl fun i hi => f.degree i (sub _ hi)
  rw [sum_add_distrib,sum_add_distrib,sum_congr rfl (fun i hi => (deg i hi).symm)] at h
  simp only [sum_add_distrib,handshake_in,cross (C.linksAt x) X T,sum_ite_eq',sum_const,
    smul_eq_mul,mul_comm X.card] at h
  exact h

end Tips

private lemma degIn_le_rim {x : M.Vert} (S : Finset M.Vert) (v) :
    degIn (C.linksAt x) S v ≤ 2 := by
  rw [Fourteen.degIn_card]
  exact (card_le_card (show S.filter ((C.linksAt x).Adj v) ⊆ (C.linksAt x).neighborFinset v
    from fun i hi => by rw [mem_neighborFinset]; exact (mem_filter.mp hi).2)).trans (C.rim_upper v)


private lemma rim_full {x : M.Vert} {X : Finset M.Vert} {v}
    (h : degIn (C.linksAt x) X v = 2) :
    ∀ i, (C.linksAt x).Adj v i → i ∈ X := by
  classical
  rw [Fourteen.degIn_card] at h
  have eq := eq_of_subset_of_card_le
    (show X.filter ((C.linksAt x).Adj v) ⊆ (C.linksAt x).neighborFinset v
      from fun i hi => by rw [mem_neighborFinset]; exact (mem_filter.mp hi).2)
    ((C.rim_upper v).trans h.ge)
  intro i hi
  exact (mem_filter.mp (eq.symm ▸ (mem_neighborFinset _ _ _).mpr hi :
    i ∈ X.filter ((C.linksAt x).Adj v))).1

private lemma rim_one {x a b : M.Vert} (h : ((C.linksAt x).neighborFinset a).card ≤ 1)
    (ab : (C.linksAt x).Adj a b) {v} (av : (C.linksAt x).Adj a v) : v = b :=
  card_le_one.mp h _ ((mem_neighborFinset _ _ _).mpr av) _ ((mem_neighborFinset _ _ _).mpr ab)

private lemma rim_other {x a b : M.Vert} (h : 2 ≤ ((C.linksAt x).neighborFinset a).card) :
    ∃ v, (C.linksAt x).Adj a v ∧ v ≠ b := by
  obtain ⟨v,hv,n⟩ := exists_mem_ne h b
  exact ⟨v,(mem_neighborFinset _ _ _).mp hv,n⟩

private lemma rim_sum {x} {T X : Finset M.Vert} :
    (∑ z ∈ T, degIn (C.linksAt x) X z) ≤ 2 * T.card := by
  simpa [mul_comm] using sum_le_sum (s := T) fun z _ => C.degIn_le_rim (x := x) X z

private lemma rim_eq {x} {T X : Finset M.Vert}
    (h : 2 * T.card ≤ ∑ z ∈ T, degIn (C.linksAt x) X z) (v) (hv : v ∈ T) :
    degIn (C.linksAt x) X v = 2 := by
  by_contra hn
  have := sum_lt_sum (s := T) (fun z _ => C.degIn_le_rim (x := x) X z)
    ⟨v,hv,lt_of_le_of_ne (C.degIn_le_rim X v) hn⟩
  simpa [mul_comm] using this.not_ge (by simpa [mul_comm] using h)

private lemma diamond_high {x y a b : M.Vert}
    (hx : M.IsIsolatedUnit x) (hy : M.IsUnitVert y) (ha : M.IsDoubleVert a) (hb : M.IsDoubleVert b)
    (hxy : x ≠ y) (hxa : M.Y.Adj x a) (hxb : M.Y.Adj x b)
    (hya : M.Y.Adj y a) (hyb : M.Y.Adj y b) (hab : M.Y.Adj a b) : 2 ≤ M.load a := by
  classical
  let U : Finset M.Vert := {x,y,a,b}
  let T := M.Y.neighborFinset a \ U
  have hc : M.Y.IsClique (T : Set M.Vert) := by
    intro r hr s hs e
    obtain ⟨hr,hr'⟩ := mem_sdiff.mp hr
    obtain ⟨hs,hs'⟩ := mem_sdiff.mp hs
    rw [mem_neighborFinset] at hr hs
    exact Short.short_clique M U (by simp [U,hxy,hxa.ne,hxb.ne,hya.ne,hyb.ne,hab.ne])
      (by simp [U]) hr' hs' e hr hs
      (Short.diamond M hx.1 hy ha hb hxy (hx.2 _ hy) hxa hxb hya hyb hab)
  have hu : (M.Y.neighborFinset a).card + M.load a = 12 := by
    change (deg M.Y a : ℤ) + M.load a - 10 = 2 at ha
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree] at ha
    omega
  have hle : M.Y.neighborFinset a ⊆ T ∪ {x,y,b} := by
    intro v hv
    by_cases he : v ∈ ({x,y,b} : Finset M.Vert)
    · exact mem_union_right _ he
    have hne := ((mem_neighborFinset _ _ _).mp hv).ne'
    exact mem_union_left _ (mem_sdiff.mpr ⟨hv,by simp [U,hne]; simpa using he⟩)
  have hh := (card_le_card hle).trans (card_union_le _ _)
  have bound := UnitRoot.clique_bound M (insert a T) (by
    rw [coe_insert,isClique_insert]
    exact ⟨hc,fun i hi _ => (mem_neighborFinset _ _ _).mp (mem_sdiff.mp hi).1⟩)
  rw [card_insert_of_notMem (by simp [T])] at bound
  rw [show ({x,y,b} : Finset M.Vert).card = 3 by simp [hxy,hxb.ne,hyb.ne]] at hh
  omega

namespace Fourteen
variable (R : ProperChargedRestriction M)

private lemma path_four {a b c d : R.FVert}
    (ca : R.IsCUnit a) (cb : R.IsCUnit b) (cc : R.IsCUnit c) (cd : R.IsCUnit d)
    (ab : R.F.Adj a b) (bc : R.F.Adj b c) (dc : R.F.Adj d c)
    (ac : a ≠ c) (bd : b ≠ d) (ad : a ≠ d)
    (nac : ¬ R.F.Adj a c) (nbd : ¬ R.F.Adj b d) : 17 ≤ R.H := by
  classical
  have nad : ¬ R.F.Adj a d := fun e => nac (square R ca cc cb cd ac bd ab e bc.symm dc.symm)
  have B : Block R {b,a,c} := Block.star cb
    (by simp [ca,cc]) (by simp [ab.symm,bc])
  obtain ⟨S,sub,s⟩ := B.add_leaf cd (show c ∈ ({b,a,c} : Finset _) by simp)
    dc (by simp [ad.symm,bd.symm,dc.ne]) (by simp [mt Adj.symm nbd,mt Adj.symm nad])
    (subset_univ _) (mem_univ _)
  rw [total] at s
  have B' : Block R {b,c} := Block.star cb (by simp [cc]) (by simp [bc])
  have bs : ({b,c} : Finset _) ⊆ S := (show ({b,c} : Finset _) ⊆ {b,a,c} by simp).trans sub
  obtain ⟨T,t,e⟩ := B'.add_leaf ca (show b ∈ ({b,c} : Finset _) by simp)
    ab (by simp [ab.ne,ac]) (by simp [nac]) bs (sub (by simp))
  have n := card_le_card t
  rw [card_pair bc.ne] at n
  have l := lower R T
  rcases (show T.card = 2 ∨ 3 ≤ T.card by omega) with h|h
  · have := l.2.1 h.ge; omega
  have := l.2.2.1 h; omega

end Fourteen


namespace Group
variable {x a b c r s v : M.Vert} {K X T : Finset M.Vert}

private lemma end_cost (hx : M.IsIsolatedUnit x)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (dc : M.IsDoubleVert c)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (xc : M.Y.Adj x c)
    (hv : M.IsUnitVert v) (vx : v ≠ x) (av : M.Y.Adj a v) (bv : M.Y.Adj b v)
    (ac : M.Y.Adj a c) (ab : a ≠ b) (bc : b ≠ c) (miss : ¬ M.Y.Adj a b)
    (cv : ¬ M.Y.Adj c v) (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (ne : r ≠ s)
    (hn : ¬ M.Y.Adj r s) (ar : a ≠ r) (br : b ≠ r) (cr : c ≠ r)
    (as' : a ≠ s) (bs : b ≠ s) (cs : c ≠ s) : M.load r + M.load s ≤ 1 := by
  obtain ⟨R,mem,hi,_,hd⟩ := Deletion.plain M hx xr xs ne hn
  let A : R.FVert := ⟨a,(mem a).mpr ⟨xa.ne',ar,as'⟩⟩
  let B : R.FVert := ⟨b,(mem b).mpr ⟨xb.ne',br,bs⟩⟩
  let D : R.FVert := ⟨c,(mem c).mpr ⟨xc.ne',cr,cs⟩⟩
  let Y : R.FVert := ⟨v,(mem v).mpr ⟨vx,fun e => hx.2 _ hv (e.symm ▸ xr),
    fun e => hx.2 _ hv (e.symm ▸ xs)⟩⟩
  have cu (i : R.FVert) (d : M.IsDoubleVert i.val) (h : M.Y.Adj x i.val) : R.IsCUnit i := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [show M.demand i.val = 2 from d,h.symm]
  have cy : R.IsCUnit Y := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [Y,show M.demand v = 1 from hv,mt Adj.symm (hx.2 _ hv)]
  have := Fourteen.path_four R (cu D dc xc) (cu A da xa) cy (cu B db xb) ac.symm av bv
    (fun e => nonunit dc ((show v = c from congrArg Subtype.val e.symm) ▸ hv)) (fun e => ab (congrArg Subtype.val e))
    (fun e => bc (congrArg Subtype.val e.symm)) cv miss
  omega

private lemma tip_conflict (he : C.Eligible x) (hx : M.IsIsolatedUnit x)
    (alt : (M.load x = 1 ∧ ∀ w, M.Y.Adj x w → 1 ≤ M.load w) ∨ M.Y.Adj a b)
    (g : Cluster M x K)
    (gcl : ∀ i j, (C.linksAt x).Adj i j → i ∈ K → j ∈ K)
    (xx : X.card = 5) (dis : Disjoint K X)
    (dx : ∀ i ∈ X, M.IsDoubleVert i ∧ M.Y.Adj x i)
    (miss : ∀ i ∈ K, ∀ j ∈ X, ¬ M.Y.Adj i j)
    (matching : ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ X, M.Y.Adj i j → M.Y.Adj i k → j = k)
    (flank : ∀ i ∈ X, ∀ z, (C.linksAt x).Adj i z → z ∉ X →
      M.IsCenterVert z ∧ degIn (C.linksAt x) X z = 2)
    (ax : a ∈ X) (bx : b ∈ X) (ab : a ≠ b)
    (hv : M.IsUnitVert v) (vx : v ≠ x) (av : M.Y.Adj a v) (bv : M.Y.Adj b v)
    (ad : ((C.linksAt x).neighborFinset a).card = 1)
    (bd : ((C.linksAt x).neighborFinset b).card = 1)
    (full' : ∀ i ∈ X, i ≠ a → i ≠ b → ((C.linksAt x).neighborFinset i).card = 2)
    (cx : c ∈ X) (ac : (C.linksAt x).Adj a c) : False := by
  classical
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < K.card by have := g.many; omega)
  have ex : ¬ X ⊆ {a,b,c} := by
    intro h
    have l := (card_le_card h).trans (card_insert_le _ _)
    have := card_insert_le b ({c} : Finset M.Vert)
    rw [card_singleton] at this; omega
  obtain ⟨s,sx,ns⟩ := not_subset.mp ex
  simp only [mem_insert,mem_singleton,not_or] at ns
  have bc : b ≠ c := by
    intro e
    subst c
    have cl : ∀ i j, (C.linksAt x).Adj i j → i ∈ ({a,b} : Finset M.Vert) → j ∈ ({a,b} : Finset M.Vert) := by
      intro i j ij m
      rcases mem_insert.mp m with rfl|h
      · rw [C.rim_one ad.le ac ij]; simp
      rw [mem_singleton.mp h] at ij
      rw [C.rim_one bd.le ac.symm ij]; simp
    exact C.rim_two he (g.spoke _ hr) (dx _ ax).2 (dx _ sx).2
      (· ∈ K) (· ∈ ({a,b} : Finset M.Vert)) gcl cl hr (by simp)
      (disjoint_left.mp dis.symm ax) (disjoint_left.mp dis.symm sx) (by simp [ns])
  obtain ⟨da,xa⟩ := dx _ ax
  obtain ⟨db,xb⟩ := dx _ bx
  obtain ⟨dc,xc⟩ := dx _ cx
  have adj := (C.rim_adj ac).2.2
  have nab : ¬ M.Y.Adj a b := fun h => bc (matching _ ax _ bx _ cx h adj)
  obtain ⟨hp,hm⟩ := alt.resolve_right nab
  have cv : ¬ M.Y.Adj c v := by
    intro h
    have la := diamond_high hx hv da dc vx.symm xa xc av.symm h.symm adj
    have lc := diamond_high hx hv dc da vx.symm xc xa h.symm av.symm adj.symm
    obtain ⟨z,cz,za⟩ := C.rim_other (b := a) (full' _ cx ac.ne' bc.symm).ge
    have nz : z ∉ X := fun zx => za (matching _ cx _ zx _ ax (C.rim_adj cz).2.2 adj.symm)
    obtain ⟨hz,hz'⟩ := flank _ cx z cz nz
    rw [Fourteen.degIn_card] at hz'
    obtain ⟨t,ht,tc⟩ := exists_mem_ne (by omega : 1 <
      (X.filter ((C.linksAt x).Adj z)).card) c
    obtain ⟨tx,zt⟩ := mem_filter.mp ht
    have ta : t ≠ a := fun e => cz.ne' (C.rim_one ad.le ac (e ▸ zt.symm))
    have nt : ¬ M.Y.Adj c t := fun e => ta (matching _ cx _ tx _ ax e adj.symm)
    have nv (i) (hi : M.IsDoubleVert i) : v ≠ i := fun e => nonunit hi (e ▸ hv)
    obtain ⟨dt,xt⟩ := dx _ tx
    have bound := extra_edge C he hx hp.le hz (C.rim_adj zt).1 xc xt
      (C.rim_adj cz.symm).2.2 (C.rim_adj zt).2.2 tc.symm nt (by have := hm _ xt; omega)
      da xa adj ta.symm (nv c dc) (nv t dt) av (.inr ⟨hv,vx⟩)
    omega
  have nr (i) (h : i ∈ X) : i ≠ r := fun e => disjoint_left.mp dis hr (e ▸ h)
  have := end_cost hx da db dc xa xb xc hv vx av bv adj ab bc nab cv
    (g.spoke _ hr) (dx _ sx).2 (nr _ sx).symm (miss _ hr _ sx)
    (nr _ ax) (nr _ bx) (nr _ cx) (Ne.symm ns.1) (Ne.symm ns.2.1) (Ne.symm ns.2.2)
  have := hm _ (g.spoke _ hr)
  have := hm _ (dx _ sx).2; omega

end Group


private lemma no_matching_rest {x : M.Vert} {K : Finset M.Vert}
    (he : C.Eligible x) (hx : M.IsIsolatedUnit x) (g : Group.Cluster M x K) (cl : Group.Whole M x K)
    (nk : K.card + M.load x = 4) (wh : ∀ i j k, DoubleWedge M x i j k → i ∈ K)
    (cases' : (M.load x = 1 ∧ ∀ w, M.Y.Adj x w → 1 ≤ M.load w) ∨
      (∀ a b v, M.Y.Adj x a → M.Y.Adj x b → M.IsDoubleVert a → M.IsDoubleVert b →
        a ∉ K → b ∉ K → a ≠ b → M.IsUnitVert v → v ≠ x → M.Y.Adj a v → M.Y.Adj b v → M.Y.Adj a b)) :
    False := by
  classical
  let X := M.doubles.filter (M.Y.Adj x) \ K
  let T := M.centers.filter (M.Y.Adj x)
  have dis : Disjoint K X := disjoint_sdiff_self_left.symm
  have dx (i) (hi : i ∈ X) : M.IsDoubleVert i ∧ M.Y.Adj x i :=
    ⟨(mem_filter.mp (mem_filter.mp (mem_sdiff.mp hi).1).1).2,(mem_filter.mp (mem_sdiff.mp hi).1).2⟩
  have miss (i) (hi : i ∈ K) (j) (hj : j ∈ X) : ¬ M.Y.Adj i j :=
    fun e => (mem_sdiff.mp hj).2 (cl i hi j (dx j hj).1 (dx j hj).2 e)
  have matching (i) (hi : i ∈ X) (j) (hj : j ∈ X) (k) (hk : k ∈ X)
      (ij : M.Y.Adj i j) (ik : M.Y.Adj i k) : j = k := by
    by_contra ne
    exact (mem_sdiff.mp hi).2 (wh i j k
      ⟨(dx _ hi).2,(dx _ hj).2,(dx _ hk).2,(dx _ hi).1,(dx _ hj).1,(dx _ hk).1,ij,ik,ne⟩)
  have nt : T.card ≤ 2 := he.2.2.2.2
  have nx : 5 ≤ X.card := by
    have sub : M.Y.neighborFinset x ⊆ K ∪ X ∪ T := by
      intro i hi
      rw [mem_neighborFinset] at hi
      rcases Group.types hx hi with d|d
      · refine mem_union_left _ (mem_union.mpr (or_iff_not_imp_left.mpr fun ne => ?_))
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,d⟩,hi⟩,ne⟩
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,d⟩,hi⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le K X
    have := UnitRoot.unit_deg M hx.1; omega
  obtain ⟨a,b,tips,_⟩ := C.tips he hx
  have nd {v} (dv : M.IsDoubleVert v) (cv : M.IsCenterVert v) : False := by
    unfold LoadedMinFailure.IsDoubleVert at dv
    unfold LoadedMinFailure.IsCenterVert at cv; omega
  have dt : Disjoint X T := disjoint_left.mpr fun i hi h =>
    nd (dx _ hi).1 (mem_filter.mp (mem_filter.mp h).1).2
  have left (i) (hi : i ∈ X) (j) (ij : (C.linksAt x).Adj i j) (nj : j ∉ X) : j ∈ T := by
    obtain ⟨_,xj,e⟩ := C.rim_adj ij
    rcases Group.types hx xj with h|h
    · exact (nj (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,xj⟩,
        fun k => miss _ k _ hi e.symm⟩)).elim
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,xj⟩
  have cnt := tips.count C (fun i h => (dx _ h).2) dt
    (fun i hi j ij => mem_union.mpr (or_iff_not_imp_left.mpr (left i hi j ij)))
  have up := C.rim_sum (x := x) (T := T) (X := X)
  let D := fun v => degIn (C.linksAt x) X v
  have ub (v) (h : v ∈ X) : D v ≤ 1 := by
    unfold D
    rw [Fourteen.degIn_card]
    exact card_le_one.mpr fun i hi j hj =>
      matching _ h _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
        (C.rim_adj (mem_filter.mp hi).2).2.2 (C.rim_adj (mem_filter.mp hj).2).2.2
  have hsum : 2 * inducedEdges (C.linksAt x) X ≤ X.card := by
    rw [← UnitRoot.handshake_in]
    simpa using sum_le_sum ub
  have total : X.card + T.card ≤ 7 := by
    have eq : Disjoint (K ∪ X) T := disjoint_union_left.mpr ⟨disjoint_left.mpr
      (fun i hi h => nd (g.doubles _ hi) (mem_filter.mp (mem_filter.mp h).1).2),dt⟩
    have sub : K ∪ X ∪ T ⊆ M.Y.neighborFinset x := by
      intro i hi
      rw [mem_neighborFinset]
      rcases mem_union.mp hi with k|k
      · exact (mem_union.mp k).elim (g.spoke _) (fun h => (dx _ h).2)
      exact (mem_filter.mp k).2
    have := card_le_card sub
    rw [card_union_of_disjoint eq,card_union_of_disjoint dis] at this
    have := UnitRoot.unit_deg M hx.1; omega
  have vals : X.card = 5 ∧ inducedEdges (C.linksAt x) X = 2 ∧ a ∈ X ∧ b ∈ X ∧
      2 * T.card ≤ ∑ z ∈ T, degIn (C.linksAt x) X z := by
    split_ifs at cnt <;> simp_all only [true_and] <;> omega
  obtain ⟨xx,edges,ax,bx,hfull⟩ := vals
  have gcl (i j) (ij : (C.linksAt x).Adj i j) (hi : i ∈ K) : j ∈ K := by
    obtain ⟨_,xj,e⟩ := C.rim_adj ij
    rcases Group.types hx xj with h|h
    · exact cl _ hi _ h xj e
    have h' : j ∈ T := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,xj⟩
    exact (disjoint_left.mp dis hi (C.rim_full (C.rim_eq hfull _ h') _ ij.symm)).elim
  have fl (i) (hi : i ∈ X) (j) (ij : (C.linksAt x).Adj i j) (nj : j ∉ X) :=
    And.intro (mem_filter.mp (mem_filter.mp (left i hi j ij nj)).1).2
      (C.rim_eq hfull _ (left i hi j ij nj))
  obtain ⟨ab,v,hv,av,bv,vx⟩ := tips.shared (dx _ ax).1 (dx _ bx).1
  have ad := tips.degree _ (dx _ ax).2
  have bd := tips.degree _ (dx _ bx).2
  simp only [ab,ite_true,ite_false] at ad
  simp only [ab.symm,ite_true,ite_false] at bd
  have full' (i) (hi : i ∈ X) (ia : i ≠ a) (ib : i ≠ b) :
      ((C.linksAt x).neighborFinset i).card = 2 := by
    simpa [ia,ib] using tips.degree _ (dx _ hi).2
  have alt := cases'.imp_right (fun h => h a b v (dx _ ax).2 (dx _ bx).2
    (dx _ ax).1 (dx _ bx).1 (mem_sdiff.mp ax).2 (mem_sdiff.mp bx).2 ab hv vx av bv)
  have za : D a = 0 := by
    unfold D
    rw [Fourteen.degIn_card]
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun c hc =>
      Group.tip_conflict C he hx alt g gcl xx dis dx miss matching fl ax bx ab hv vx av bv
        (by omega) (by omega) full' (mem_filter.mp hc).1 (mem_filter.mp hc).2)
  have zb : D b = 0 := by
    unfold D
    rw [Fourteen.degIn_card]
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun c hc =>
      Group.tip_conflict C he hx (alt.imp_right Adj.symm) g gcl xx dis dx miss matching fl bx ax ab.symm hv vx bv av
        (by omega) (by omega) (fun i h u t => full' i h t u) (mem_filter.mp hc).1 (mem_filter.mp hc).2)
  have sub : ({a,b} : Finset M.Vert) ⊆ X := insert_subset ax (singleton_subset_iff.mpr bx)
  have sum := sum_sdiff sub (f := D)
  rw [sum_pair ab,za,zb,show ∑ i ∈ X, D i = 2 * inducedEdges (C.linksAt x) X from
    UnitRoot.handshake_in _ _] at sum
  have := sum_le_sum (s := X \ {a,b}) (fun i hi => ub _ (mem_sdiff.mp hi).1)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card_pair ab] at this
  omega


private lemma rigid : C.RigidCases := by
  classical
  intro x he links h w
  rcases h with ⟨_,y,hy,xy⟩|⟨hp,hx,hm⟩
  · exact C.mated_case he hy xy links w
  obtain ⟨d,e,f,w,_⟩ := w
  obtain ⟨K,g,cl,_⟩ := Group.component hx.1 links w
  by_contra bad
  have nk := Group.locally_min C g he hx hp hm cl
  exact C.no_matching_rest he hx g cl (by omega)
    (Group.outside_matching C he hx hp hm g cl links bad) (.inl ⟨hp,hm⟩)

namespace Fourteen
variable (R : ProperChargedRestriction M)

private lemma equality_small {S : Finset R.FVert}
    (n : S.card = 3 ∨ S.card = 8) (h : R.piPot S ≤ 12) :
    (∀ i ∈ S, R.IsCUnit i) ∧ R.F.IsClique (S : Set R.FVert) := by
  classical
  have bound (i) (hi : i ∈ S) :
      2 ≤ 2 * R.cDemand i + (S.card : ℤ) - 1 - degIn R.F S i := by
    rw [degIn_card]
    have hsub : S.filter (R.F.Adj i) ⊆ S.erase i :=
      fun _ e => mem_erase.mpr ⟨(mem_filter.mp e).2.ne',(mem_filter.mp e).1⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hi] at this
    have : 1 ≤ R.cDemand i := R.pos_demands i; omega
  have eq (i) (hi : i ∈ S) : 2 = 2 * R.cDemand i + (S.card : ℤ) - 1 - degIn R.F S i := by
    by_contra ne
    have lt := sum_lt_sum bound ⟨i,hi,lt_of_le_of_ne (bound i hi) ne⟩
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
      ← Nat.cast_sum,sum_degIn,Nat.cast_mul,Nat.cast_ofNat] at lt
    unfold ProperChargedRestriction.piPot at h
    rcases n with n|n <;> rw [n] at h lt <;> norm_num at h lt <;> omega
  have spec (i) (hi : i ∈ S) :
      R.IsCUnit i ∧ S.filter (R.F.Adj i) = S.erase i := by
    have hsub : S.filter (R.F.Adj i) ⊆ S.erase i :=
      fun _ e => mem_erase.mpr ⟨(mem_filter.mp e).2.ne',(mem_filter.mp e).1⟩
    have e := eq i hi
    rw [degIn_card] at e
    have := card_le_card hsub
    rw [card_erase_of_mem hi] at this
    have : 1 ≤ R.cDemand i := R.pos_demands i
    exact ⟨show R.cDemand i = 1 by omega,eq_of_subset_of_card_le hsub (by
      rw [card_erase_of_mem hi]; omega)⟩
  exact ⟨fun i hi => (spec i hi).1,fun i hi j hj ne =>
    (mem_filter.mp (show j ∈ S.filter (R.F.Adj i) by rw [(spec i hi).2]; exact mem_erase.mpr ⟨ne.symm,hj⟩)).2⟩

end Fourteen

namespace Cut
open UnitRoot
variable {x a b r t : M.Vert} {A K : Finset M.Vert}

-- Tightness after deleting x and two of its nonadjacent neighbors.
-- If the surviving edge has a charged endpoint, the only possible
-- small tight set is the triangle on three residual units.
private lemma tight (hx : M.IsIsolatedUnit x) (xr : M.Y.Adj x r) (xt : M.Y.Adj x t)
    (rt : r ≠ t) (miss : ¬ M.Y.Adj r t) (rn : r ∉ A) (tn : t ∉ A)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (ab : M.Y.Adj a b) (m : x ∈ A) (ma : a ∈ A) (mb : b ∈ A)
    (n : 4 ≤ A.card) (h : M.potential A ≤ 17)
    (charge : 2 ≤ M.load a + degIn M.Y (univ \ A) a)
    (k : K.card ≤ 6) (ak : a ∈ K)
    (cl : ∀ i ∈ A, M.IsDoubleVert i → M.Y.Adj x i → M.Y.Adj a i → i ∈ K) :
    A.card = 4 ∧ (∀ i ∈ A, i ≠ x → M.demand i - (if M.Y.Adj i x then 1 else 0) = 1) ∧
      M.Y.IsClique ((A.erase x) : Set M.Vert) := by
  classical
  obtain ⟨R,hv,_,_,hd⟩ := Deletion.plain M hx xr xt rt miss
  have sub : A \ {x} ⊆ R.fVerts := by
    intro i h
    obtain ⟨ia,ix⟩ := mem_sdiff.mp h
    exact (hv _).mpr ⟨mt mem_singleton.mpr ix,fun e => rn (e ▸ ia),fun e => tn (e ▸ ia)⟩
  obtain ⟨S,ns,e,mem⟩ := potential_remove R (singleton_subset_iff.mpr m) sub (by
    intro v
    rw [hd,degIn_sum,sum_singleton]; split <;> simp)
  rw [root_potential hx.1] at e
  rw [card_singleton] at ns
  have eq : R.piPot S = 12 := by
    have := Fourteen.floor12 R (U := S) (by omega); omega
  let f (i) (hi : i ∈ A) (ne : i ≠ x) : R.FVert := ⟨i,sub (by simp [hi,ne])⟩
  have fs (i) (hi : i ∈ A) (ne : i ≠ x) : f i hi ne ∈ S := (mem _).mpr (by simp [f,hi,ne])
  let u := f a ma xa.ne'
  let v := f b mb xb.ne'
  have us : u ∈ S := fs a ma xa.ne'
  have vs : v ∈ S := fs b mb xb.ne'
  have cu : R.IsCUnit u := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [u,f,show M.demand a = 2 from da,xa.symm]
  have cv : R.IsCUnit v := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [v,f,show M.demand b = 2 from db,xb.symm]
  have small : S.card ≤ 8 := by
    by_contra! big
    obtain ⟨P,ι,size,hh,hq,dem⟩ := Fourteen.induced_tight R (W := S) (by omega) (by omega)
    have light := (((excess_thirteen_no_unit_k8_and_edge_charge M P (by omega) (by omega)).2
      (by omega)).1 (ι ⟨u,us⟩) (ι ⟨v,vs⟩) (by
        unfold ProperChargedRestriction.IsCUnit; rw [dem]; exact cu)
      (by unfold ProperChargedRestriction.IsCUnit; rw [dem]; exact cv)
      (ι.map_rel_iff.mpr ab)).1
    rw [hq] at light
    have le : degIn R.F S u ≤ degIn M.Y (A.erase x) a := by
      rw [Fourteen.degIn_card,Fourteen.degIn_card]
      exact card_le_card_of_injOn Subtype.val
        (fun i hi => mem_filter.mpr ⟨by rw [← sdiff_singleton_eq_erase]; exact (mem _).mp (mem_filter.mp hi).1,
                                      (mem_filter.mp hi).2⟩)
        Subtype.val_injective.injOn
    have d := Fourteen.degIn_sdiff M.Y (subset_univ A) a
    rw [deg_univ] at d
    have d' := Fourteen.degIn_sdiff M.Y (singleton_subset_iff.mpr m) a
    rw [sdiff_singleton_eq_erase,degIn_sum M.Y {x},sum_singleton,ite_eq_left xa.symm] at d'
    have qu := Fourteen.qeq R S u
    rw [show R.cDemand u = 1 from cu] at qu
    change Fourteen.q R S u ≤ 1 at light
    change (deg M.Y a : ℤ) + M.load a - 10 = 2 at da
    omega
  have ns' : S.card = 3 ∨ S.card = 8 := by
    have low := Fourteen.parabola R S
    interval_cases S.card <;> norm_num at low <;> omega
  obtain ⟨unit,clique⟩ := Fourteen.equality_small R ns' eq.le
  have one : (S.filter (fun i => i.val ∉ K)).card ≤ 1 := by
    have old (i) (hi : i ∈ S.filter fun i => i.val ∉ K) : M.IsUnitVert i.val := by
      obtain ⟨is,ni⟩ := mem_filter.mp hi
      have c : R.cDemand i = 1 := unit _ is
      rw [hd] at c
      split at c
      next e =>
        have ne : u ≠ i := fun h => ni (h ▸ (show u.val ∈ K from ak))
        exact (ni (cl _ (mem_sdiff.mp ((mem _).mp is)).1 (by unfold LoadedMinFailure.IsDoubleVert; omega)
          e.symm (clique us is ne))).elim
      exact show M.demand i.val = 1 by omega
    refine card_le_one.mpr fun i hi j hj => ?_
    by_contra ne
    have ai : M.Y.Adj i.val a := clique (mem_filter.mp hi).1 us
      (fun e => (mem_filter.mp hi).2 (e.symm ▸ (show u.val ∈ K from ak)))
    have aj : M.Y.Adj j.val a := clique (mem_filter.mp hj).1 us
      (fun e => (mem_filter.mp hj).2 (e.symm ▸ (show u.val ∈ K from ak)))
    exact mate_misses (old i hi) (old j hj)
      (clique (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne) da ai aj
  have l : (S.filter (fun i => i.val ∈ K)).card ≤ K.card :=
    card_le_card_of_injOn Subtype.val (fun i hi => (mem_filter.mp hi).2) Subtype.val_injective.injOn
  have := card_filter_add_card_filter_not (s := S) (fun i : R.FVert => i.val ∈ K)
  refine ⟨by omega,fun i hi ne => (hd (f i hi ne)).symm.trans (unit _ (fs _ hi ne)),?_⟩
  intro i hi j hj ne
  obtain ⟨ix,ia⟩ := mem_erase.mp hi
  obtain ⟨jx,ja⟩ := mem_erase.mp hj
  exact clique (fs _ ia ix) (fs _ ja jx) (fun e => ne (congrArg Subtype.val e))

end Cut


namespace Group
variable {x j r s t z : M.Vert} {K E : Finset M.Vert}

private structure Split (M : LoadedMinFailure D) (x : M.Vert) (K : Finset M.Vert)
    (j r s : M.Vert) : Prop extends Cluster M x K where
  cl : Whole M x K
  big : 4 ≤ K.card
  hj : j ∈ K
  hr : r ∈ K
  sx : s ≠ x
  ns : s ∉ K
  hit : M.Y.Adj j s
  miss : ¬ M.Y.Adj r s
  zero : M.load x = 0
  flat : ∀ i ∈ K, M.load i = 0
  iso : M.IsIsolatedUnit x

namespace Split
variable (g : Split M x K j r s)
include g

private lemma xs : ¬ M.Y.Adj x s :=
  fun h => g.miss (full g.toCluster g.hj h g.ns g.hit _ g.hr)

private lemma reduce (a : Away M x K t) (ex : x ∈ E) (ej : j ∈ E)
    (ecl : M.Y.IsClique (E : Set M.Vert))
    (other : ∀ i ∈ E, i ≠ x → i ≠ j → M.Y.Adj r i ∧
      M.load r < Cut.charge M {t,s} ∅ i) :
    K.card = 4 ∧ ¬ M.Y.Adj t s ∧
      ∃ U, Cut.Witness M {r,t,s} E U U ∧ U = insert x (K.erase r) ∧
        M.potential U = 17 ∧ E ⊆ U ∪ {r,t,s} := by
  classical
  obtain ⟨U,A,w,xu,ku,h⟩ := partial_marks g.toCluster a g.hr g.hj
    (by simp [g.flat _ g.hr]) (by simp [g.flat _ g.hr]) g.ns g.sx g.miss g.hit E ex ej ecl other
  have sub := insert_subset xu ku
  have sa := sub.trans w.sub
  have le := card_le_card sa
  have n := g.big
  have cnt : (insert x (K.erase r)).card = K.card := by
    rw [card_insert_of_notMem (fun e => not_mem g.toCluster (mem_of_mem_erase e)),card_erase_of_mem g.hr]
    omega
  have nb (i) (hi : i ∈ ({r,t,s} : Finset M.Vert)) : i ∉ A :=
    fun m => disjoint_left.mp w.dis m hi
  have rt : r ≠ t := fun e => a.2.1 (e ▸ g.hr)
  have rs : r ≠ s := fun e => g.ns (e ▸ g.hr)
  have ts : t ≠ s := fun e => g.xs (e ▸ a.1)
  have jr : j ≠ r := fun e => g.miss (e ▸ g.hit)
  have ge := (iso_potential g.iso (g.spoke _ g.hr) a.1 rt (a.2.2 _ g.hr)
    (w.sub xu) (nb _ (by simp)) (nb _ (by simp))).2 (by omega)
  have m : j ∈ A := w.sub (ku (mem_erase.mpr ⟨jr,g.hj⟩))
  obtain ⟨b,hb,bj,br⟩ := third g.toCluster (i := j) (j := r)
  have bound := UnitRoot.clique_bound M (insert x K) (by
    rw [coe_insert,isClique_insert]; exact ⟨g.clique,fun i hi _ => g.spoke _ hi⟩)
  rw [card_insert_of_notMem (not_mem g.toCluster)] at bound
  have eq := (Cut.tight g.iso (g.spoke _ g.hr) a.1 rt (a.2.2 _ g.hr)
    (nb _ (by simp)) (nb _ (by simp)) (g.spoke _ g.hj) (g.spoke _ hb)
    (g.doubles _ g.hj) (g.doubles _ hb) (g.clique g.hj hb bj.symm) (w.sub xu) m
    (w.sub (ku (mem_erase.mpr ⟨br,hb⟩))) (by omega) (by omega)
    (Nat.le_add_left_of_le (Cut.degree_two
      (mem_sdiff.mpr ⟨mem_univ _,nb _ (by simp)⟩) (mem_sdiff.mpr ⟨mem_univ _,nb _ (by simp)⟩)
      rs (g.clique g.hj g.hr jr) g.hit))
    (K := K.erase r) (by rw [card_erase_of_mem g.hr]; omega)
    (mem_erase.mpr ⟨jr,g.hj⟩) (fun i ia d xi ji =>
      mem_erase.mpr ⟨fun e => nb r (by simp) (e ▸ ia),g.cl _ g.hj i d xi ji⟩)).1
  have ua := eq_of_subset_of_card_le w.sub (by have := card_le_card sub; omega)
  subst A
  have b := w.bound
  rw [card_insert_of_notMem (by simp [rt,rs]),card_pair ts,← Nat.cast_sum] at b
  refine ⟨by omega,?_,U,w,(eq_of_subset_of_card_le sub (by omega)).symm,by omega,
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))⟩
  intro st
  have hs := UnitRoot.handshake_in M.Y {r,t,s}
  have hh := Cut.degree_one (U := {r,t,s}) (by simp) st
  rw [sum_insert (by simp [rt,rs]),sum_pair ts] at hs
  omega

private theorem ordinary (a : Away M x K t) :
    K.card = 4 ∧ ¬ M.Y.Adj t s ∧ ∃ U, Cut.Witness M {r,t,s} {x,j} U U ∧
      U = insert x (K.erase r) ∧ M.potential U = 17 ∧ ({x,j} : Finset M.Vert) ⊆ U ∪ {r,t,s} :=
  g.reduce a (E := {x,j}) (by simp) (by simp) (by simp [g.spoke _ g.hj]) (by simp)

private lemma separate (he : C.Eligible x) (xz : M.Y.Adj x z) (nz : z ∉ K)
    (kz : ∀ i ∈ K, M.Y.Adj i z) : False := by
  classical
  obtain ⟨t,dt,a⟩ := away C g.toCluster he (.inl g.zero) g.cl
  obtain ⟨n,_,_⟩ := g.ordinary a
  have zr := (kz _ g.hr).symm
  have zj := (kz _ g.hj).symm
  have zt : z ≠ t := fun e => a.2.2 _ g.hr (e ▸ kz _ g.hr)
  have zs : z ≠ s := fun e => g.xs (e ▸ xz)
  have ts : t ≠ s := fun e => g.xs (e ▸ a.1)
  have low : Cut.charge M {t,s} ∅ z = 0 := by
    by_contra hn
    obtain ⟨_,_,U,_,eq,_,sub⟩ := g.reduce a (E := {x,j,z}) (by simp) (by simp)
      (by simp [g.spoke _ g.hj,xz,kz _ g.hj]) (by
        intro i hi ix ij
        have : i = z := by simpa [ix,ij] using hi
        subst i
        exact ⟨zr.symm,by rw [g.flat _ g.hr]; omega⟩)
    have m := sub (show z ∈ ({x,j,z} : Finset M.Vert) by simp)
    simp [eq,nz,zr.ne,xz.ne',zt,zs] at m
  have m : Cut.Marked M {z,t,s} {x,j} := by
    have l : ∀ i ∈ ({x,j} : Finset M.Vert), M.Y.Adj z i ∧
        Cut.charge M {t,s} ∅ z < Cut.charge M {t,s} ∅ i := by
      simp [low,xz.symm,zj]
      simp [Cut.charge,UnitRoot.degIn_sum,sum_pair ts,g.hit,a.1]
    simpa using (Cut.two M ts).add (v := z) (by simp [zt,zs]) (by simp [ts])
      (by simp) (by simp [g.spoke _ g.hj]) l
  obtain ⟨U,A,w⟩ := m.squeeze (by simp [zt,zs,ts]) (by simp)
  have xu := w.first g.unit (by simp [xz.ne,a.1.ne,g.sx.symm]) (by simp)
  have nb (i) (hi : i ∈ K) : i ∉ ({z,t,s} : Finset M.Vert) := by
    simp [(kz _ hi).ne,show i ≠ t from fun e => a.2.1 (e ▸ hi),show i ≠ s from fun e => g.ns (e ▸ hi)]
  have ju := w.next xu (g.spoke _ g.hj) (nb _ g.hj) (.inr ⟨g.doubles _ g.hj,by simp⟩)
  have sub : insert x K ⊆ A := by
    refine insert_subset (w.sub xu) fun i hi => w.sub ?_
    rcases eq_or_ne i j with rfl|ij
    · exact ju
    exact w.both xu ju (g.spoke _ g.hj).ne (g.doubles _ hi) (g.spoke _ hi)
      (g.clique g.hj hi ij.symm) (nb _ hi)
  have le := card_le_card sub
  rw [card_insert_of_notMem (not_mem g.toCluster),n] at le
  have b := w.bound
  rw [← Nat.cast_sum,card_insert_of_notMem (by simp [zt,zs]),card_pair ts] at b
  have miss : ¬ M.Y.Adj z t := by
    simp [Cut.charge,UnitRoot.degIn_sum,sum_pair ts] at low
    grind
  have h := (Cut.tight g.iso xz a.1 zt miss
    (fun e => disjoint_left.mp w.dis e (by simp)) (fun e => disjoint_left.mp w.dis e (by simp))
    (g.spoke _ g.hj) (g.spoke _ g.hr) (g.doubles _ g.hj) (g.doubles _ g.hr)
    (g.clique g.hj g.hr (fun e => g.miss (e ▸ g.hit))) (w.sub xu) (w.sub ju)
    (sub (mem_insert_of_mem g.hr)) (by omega) (by omega)
    (Nat.le_add_left_of_le (Cut.degree_two
      (mem_sdiff.mpr ⟨mem_univ _,fun e => disjoint_left.mp w.dis e (by simp)⟩)
      (mem_sdiff.mpr ⟨mem_univ _,fun e => disjoint_left.mp w.dis e (by simp)⟩)
      zs zj.symm g.hit)) (by omega : K.card ≤ 6) g.hj (fun _ _ => g.cl _ g.hj _)).1
  omega

end Split
end Group


namespace Group.Split
variable {x j r s t z : M.Vert} {K : Finset M.Vert}
variable (g : Split M x K j r s)
include g

private lemma free (he : C.Eligible x) (xt : M.Y.Adj x t) (nt : t ∉ K) :
    Away M x K t :=
  ⟨xt,nt,fun _ hi it => g.separate C he xt nt (full g.toCluster hi xt nt it)⟩

private lemma closed (he : C.Eligible x) (i k) (e : (C.linksAt x).Adj i k)
    (hi : i ∈ K) : k ∈ K := by
  by_contra h
  exact (g.free C he (C.rim_adj e).2.1 h).2.2 _ hi (C.rim_adj e).2.2

private lemma residual (he : C.Eligible x) (xt : M.Y.Adj x t) (nt : t ∉ K) :
    ∃ R : ProperChargedRestriction M, 9 ≤ R.fVerts.card ∧ R.H = 12 ∧
      (∀ i, i ∈ R.fVerts ↔ i ≠ x ∧ i ∉ K ∧ i ≠ t ∧ i ≠ s) ∧
      (∀ i : R.FVert, M.Y.Adj i.val t → 1 ≤ R.charge i) ∧
      ∀ i : R.FVert, (M.IsDoubleVert i.val ∧ M.Y.Adj x i.val) ∨ M.IsUnitVert i.val →
        R.IsCUnit i := by
  classical
  have a := g.free C he xt nt
  have rt : r ≠ t := fun e => nt (e ▸ g.hr)
  have rs : r ≠ s := fun e => g.ns (e ▸ g.hr)
  have ts : t ≠ s := fun e => g.xs (e ▸ xt)
  obtain ⟨n,_,U,w,eq,p,_⟩ := g.ordinary a
  obtain ⟨R,size,mem,hH,hq,hd⟩ := w.residual (by simp [rt,rs,ts]) (by simp [rt,rs,ts])
  rw [card_insert_of_notMem (by simp [rt,rs]),card_pair ts] at size hH
  have big : 19 ≤ M.verts.card := by
    let X := M.Y.neighborFinset x
    let Y := M.Y.neighborFinset j
    have sub : X ∩ Y ⊆ K := by
      intro i hi
      simp only [X,Y,mem_inter,mem_neighborFinset] at hi
      by_contra h
      exact (g.free C he hi.1 h).2.2 _ g.hj hi.2
    have := card_le_card sub
    have le := card_le_univ (X ∪ Y)
    rw [UnitRoot.size_eq] at le
    have e := card_union_add_card_inter X Y
    have dx := UnitRoot.unit_deg M g.unit
    have dj := g.doubles _ g.hj
    change (deg M.Y j : ℤ) + M.load j - 10 = 2 at dj
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree] at dj
    rw [g.flat _ g.hj] at dj
    rw [g.zero] at dx
    unfold X Y at *; omega
  have cu : U.card = 4 := by
    rw [eq,card_insert_of_notMem (fun e => not_mem g.toCluster (mem_of_mem_erase e)),
      card_erase_of_mem g.hr,n]
  have lo := Fourteen.floor12 R (U := univ) (by rw [Fourteen.size]; omega)
  rw [Fourteen.total] at lo
  rw [← Nat.cast_sum] at hH
  have verts (i) : i ∈ R.fVerts ↔ i ≠ x ∧ i ∉ K ∧ i ≠ t ∧ i ≠ s := by
    rw [mem,eq]
    have : i = r → i ∈ K := fun e => e.symm ▸ g.hr
    simp; tauto
  refine ⟨R,by omega,by omega,verts,?_,?_⟩
  · intro i it
    have h := (verts _).mp i.property
    have ij : i.val ≠ j := fun e => h.2.1 (e.symm ▸ g.hj)
    rw [hq]
    simp [Cut.charge,h.1,ij,UnitRoot.degIn_sum,
      sum_insert (show r ∉ ({t,s} : Finset M.Vert) by simp [rt,rs]),sum_pair ts,it]
    omega
  intro i hi
  have h := (verts _).mp i.property
  have ij : i.val ≠ j := fun e => h.2.1 (e.symm ▸ g.hj)
  have k (w) (hw : w ∈ K.erase r) : ¬ M.Y.Adj i.val w := by
    rcases hi with ⟨_,xi⟩|u
    · exact mt Adj.symm ((g.free C he xi h.2.1).2.2 _ (mem_of_mem_erase hw))
    intro iw
    have pos := R.pos_demands i
    change 1 ≤ R.cDemand i at pos
    rw [hd,show M.demand i.val = 1 from u] at pos
    have := Cut.degree_one (show w ∈ U by rw [eq]; exact mem_insert_of_mem hw) iw
    split_ifs at pos <;> omega
  unfold ProperChargedRestriction.IsCUnit
  rw [hd,eq,UnitRoot.degIn_sum,sum_insert (fun e => not_mem g.toCluster (mem_of_mem_erase e)),
    sum_eq_zero (s := K.erase r) (fun w hw => ite_eq_right (k w hw))]
  rcases hi with ⟨d,xi⟩|u
  · simp [h.1,ij,xi.symm,show M.demand i.val = 2 from d]
  simp [h.1,ij,mt Adj.symm (g.iso.2 _ u),show M.demand i.val = 1 from u]

end Group.Split


namespace Group.Split
variable {x j r s a b c : M.Vert} {K : Finset M.Vert}
variable (g : Split M x K j r s)
include g

private lemma other {A : Finset M.Vert} (n : A.card ≤ 3) :
    ∃ t, M.Y.Adj x t ∧ t ∉ K ∧ t ∉ A := by
  classical
  have bound := UnitRoot.clique_bound M (insert x K) (by
    rw [coe_insert,isClique_insert]; exact ⟨g.clique,fun i hi _ => g.spoke _ hi⟩)
  rw [card_insert_of_notMem (not_mem g.toCluster)] at bound
  have dx := UnitRoot.unit_deg M g.unit
  rw [g.zero] at dx
  by_contra! h
  have sub : M.Y.neighborFinset x ⊆ K ∪ A := fun i hi => mem_union.mpr
    (or_iff_not_imp_left.mpr (h i ((mem_neighborFinset _ _ _).mp hi)))
  have := (card_le_card sub).trans (card_union_le _ _); omega

private lemma matching (he : C.Eligible x) (w : DoubleWedge M x a b c)
    (na : a ∉ K) (nb : b ∉ K) (nc : c ∉ K) : False := by
  classical
  obtain ⟨xa,xb,xc,da,db,dc,ab,ac,bc⟩ := w
  let L : Finset M.Vert := {a,b,c}
  have n : L.card = 3 := by simp [L,ab.ne,ac.ne,bc]
  obtain ⟨t,xt,nt,lt⟩ := g.other n.le
  have no (v) (xv : M.Y.Adj x v) (nv : v ∉ K) (lv : v ∉ L) :
      ¬ M.Y.Adj a v ∧ ¬ M.Y.Adj b v ∧ ¬ M.Y.Adj c v := by
    obtain ⟨R,size,hh,mem,hq,cu⟩ := g.residual C he xv nv
    have vs (i) (xi : M.Y.Adj x i) (m : i ∈ L) (ne : i ∉ K) : i ∈ R.fVerts :=
      (mem _).mpr ⟨xi.ne',ne,fun e => lv (e ▸ m),fun e => g.xs (e ▸ xi)⟩
    let A : R.FVert := ⟨a,vs _ xa (by simp [L]) na⟩
    let B : R.FVert := ⟨b,vs _ xb (by simp [L]) nb⟩
    let D : R.FVert := ⟨c,vs _ xc (by simp [L]) nc⟩
    have u := cu A (.inl ⟨da,xa⟩)
    have y := cu B (.inl ⟨db,xb⟩)
    have z := cu D (.inl ⟨dc,xc⟩)
    have ne : B ≠ D := fun e => bc (congrArg Subtype.val e)
    have e := (excess_twelve_unit_cliques_and_double_indep M R hh).1 B A D y u z ne ab.symm ac
    have qa := triple_zero R size hh A B D u y z ab ac ne
    have qb := triple_zero R size hh B A D y u z ab.symm e
      (fun k => ac.ne (congrArg Subtype.val k))
    have qc := triple_zero R size hh D A B z u y ac.symm e.symm
      (fun k => ab.ne (congrArg Subtype.val k))
    exact ⟨fun k => by have := hq A k; omega,fun k => by have := hq B k; omega,
      fun k => by have := hq D k; omega⟩
  have cl (i v) (e : (C.linksAt x).Adj i v) (il : i ∈ L) : v ∈ L := by
    by_contra lv
    have nv : v ∉ K := fun k => by
      have h := g.closed C he v i e.symm k
      simp only [L,mem_insert,mem_singleton] at il
      rcases il with rfl|rfl|rfl <;> contradiction
    have h := no v (C.rim_adj e).2.1 nv lv
    have := (C.rim_adj e).2.2
    simp only [L,mem_insert,mem_singleton] at il
    rcases il with rfl|rfl|rfl <;> tauto
  exact C.rim_two he (g.spoke _ g.hj) xa xt (· ∈ K) (· ∈ L)
    (g.closed C he) cl g.hj (by simp [L]) na nt lt

private lemma tips_adj (he : C.Eligible x) (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (na : a ∉ K) (nb : b ∉ K)
    (ab : a ≠ b) {v} (hv : M.IsUnitVert v) (vx : v ≠ x)
    (av : M.Y.Adj a v) (bv : M.Y.Adj b v) : M.Y.Adj a b := by
  obtain ⟨t,xt,nt,lt⟩ := g.other (A := {a,b}) (by simp [ab])
  obtain ⟨R,_,hh,mem,_,cu⟩ := g.residual C he xt nt
  let A : R.FVert := ⟨a,(mem _).mpr ⟨xa.ne',na,by grind,fun e => g.xs (e ▸ xa)⟩⟩
  let B : R.FVert := ⟨b,(mem _).mpr ⟨xb.ne',nb,by grind,fun e => g.xs (e ▸ xb)⟩⟩
  have vs : v ≠ s := fun e => (g.ordinary (g.free C he xa na)).2.1 (e ▸ av)
  let V : R.FVert := ⟨v,(mem _).mpr ⟨vx,fun e => nonunit (g.doubles _ e) hv,
    fun e => g.iso.2 _ hv (e.symm ▸ xt),vs⟩⟩
  exact (excess_twelve_unit_cliques_and_double_indep M R hh).1 A V B
    (cu A (.inl ⟨da,xa⟩)) (cu V (.inr hv)) (cu B (.inl ⟨db,xb⟩))
    (fun e => ab (congrArg Subtype.val e)) av bv.symm

end Group.Split


namespace Group
variable {x a b c : M.Vert} {K : Finset M.Vert}

private lemma order_three (he : C.Eligible x) (hx : M.IsIsolatedUnit x) (hp : M.load x = 0)
    (g : Cluster M x K) (cl : Whole M x K) : K.card = 3 := by
  classical
  have n := g.many
  by_cases h : ∀ i ∈ K, M.load x < M.load i
  · exact heavy g h
  push Not at h
  obtain ⟨i,hi,li⟩ := h
  obtain ⟨t,_,a⟩ := away C g he (.inl hp) cl
  have flat (j) (hj : j ∈ K) : M.load j = 0 := by
    have := uniform g a hi li j hj; omega
  by_contra bad
  refine bad (no_large C g he (fun j hj => by omega) ⟨i,hi,by omega⟩ cl ?_)
  intro j hj s sx ns js r hr
  by_contra miss
  have q : Split M x K j r s :=
    ⟨g,cl,by omega,hj,hr,sx,ns,js,miss,hp,flat,hx⟩
  have eq := (q.ordinary a).1
  refine C.no_matching_rest he hx g cl (by omega) ?_ (.inr ?_)
  · intro i u v w
    by_contra ni
    have ww := w
    obtain ⟨xi,xu,xv,di,_,_,iu,iv,_⟩ := w
    exact q.matching C he ww ni
      (fun h => ni (cl u h _ di xi iu.symm)) (fun h => ni (cl v h _ di xi iv.symm))
  exact fun _ _ v a b c d e f h => q.tips_adj C he a b c d e f h (v := v)

private lemma triangle_whole (he : C.Eligible x) (hx : M.IsIsolatedUnit x) (hp : M.load x = 0)
    (w : DoubleWedge M x a b c) (bc : M.Y.Adj b c) : Whole M x {a,b,c} := by
  classical
  obtain ⟨xa,xb,xc,da,db,dc,ab,ac,_⟩ := w
  let U : Finset M.Vert := {a,b,c}
  have e : Cluster M x U := ⟨hx.1,by simp [U,ab.ne,ac.ne,bc.ne],
    by simp [U,da,db,dc],by simp [U,xa,xb,xc],by simp [U,ab,ac,bc]⟩
  obtain ⟨L,hl,max⟩ := (univ.filter fun L => Cluster M x L ∧ U ⊆ L).exists_max_image
    Finset.card ⟨U,mem_filter.mpr ⟨mem_univ _,e,Subset.refl _⟩⟩
  obtain ⟨g,sub⟩ := (mem_filter.mp hl).2
  have cl : Whole M x L := by
    intro i hi j dj xj ij
    by_contra h
    have g' : Cluster M x (insert j L) := by
      refine ⟨hx.1,g.many.trans (card_le_card (subset_insert _ _)),?_,?_,?_⟩
      · intro z hz
        exact (mem_insert.mp hz).elim (fun e => e.symm ▸ dj) (g.doubles _)
      · intro z hz
        exact (mem_insert.mp hz).elim (fun e => e.symm ▸ xj) (g.spoke _)
      rw [coe_insert,isClique_insert]
      exact ⟨g.clique,fun k hk _ => (full g hi xj h ij _ hk).symm⟩
    have := max (insert j L) (mem_filter.mpr ⟨mem_univ _,g',sub.trans (subset_insert _ _)⟩)
    rw [card_insert_of_notMem h] at this; omega
  have eq := eq_of_subset_of_card_le sub ((order_three C he hx hp g cl).le.trans e.many)
  change Whole M x U
  rw [eq]; exact cl

private lemma nine (hx : M.IsIsolatedUnit x) (hp : M.load x = 0)
    (he : C.Eligible x) : 9 ≤ (M.doubles.filter (M.Y.Adj x)).card := by
  have sub : M.Y.neighborFinset x ⊆ M.doubles.filter (M.Y.Adj x) ∪ M.centers.filter (M.Y.Adj x) := by
    intro v h
    rw [mem_neighborFinset] at h
    rcases types hx h with d|d
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,d⟩,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,d⟩,h⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := he.2.2.2.2
  have := UnitRoot.unit_deg M hx.1; omega

private lemma marks (he : C.Eligible x) (hx : M.IsIsolatedUnit x) (hp : M.load x = 0)
    (S : Finset M.Vert) (le : S.card ≤ 5) :
    ∃ r t, M.IsDoubleVert r ∧ M.IsDoubleVert t ∧ M.Y.Adj x r ∧ M.Y.Adj x t ∧
      r ∉ S ∧ t ∉ S ∧ r ≠ t ∧ ¬ M.Y.Adj r t := by
  classical
  let W := M.doubles.filter (M.Y.Adj x) \ S
  have n : 4 ≤ W.card := by
    have := nine C hx hp he
    have h : (M.doubles.filter (M.Y.Adj x)).card ≤ W.card + S.card := card_le_card_sdiff_add_card
    omega
  have m (i) (hi : i ∈ W) := mem_filter.mp (mem_sdiff.mp hi).1
  by_contra! bad
  have cl : M.Y.IsClique (W : Set M.Vert) := fun i hi j hj ne =>
    bad i j (mem_filter.mp (m _ hi).1).2 (mem_filter.mp (m _ hj).1).2
      (m _ hi).2 (m _ hj).2 (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 ne
  obtain ⟨A,sub,h⟩ := exists_subset_card_eq n
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp h
  have ma := sub (show a ∈ ({a,b,c,d} : Finset _) by simp)
  have mb := sub (show b ∈ ({a,b,c,d} : Finset _) by simp)
  have mc := sub (show c ∈ ({a,b,c,d} : Finset _) by simp)
  have md := sub (show d ∈ ({a,b,c,d} : Finset _) by simp)
  have dw (i) (hi : i ∈ W) := (mem_filter.mp (m _ hi).1).2
  have := triangle_whole C he hx hp (a := a) (b := b) (c := c)
    ⟨(m _ ma).2,(m _ mb).2,(m _ mc).2,dw _ ma,dw _ mb,dw _ mc,cl ma mb ab,cl ma mc ac,bc⟩
    (cl mb mc bc) a (by simp) d (dw _ md) (m _ md).2 (cl ma md ad)
  simp [ad.symm,bd.symm,cd.symm] at this

end Group


namespace Short
open MvPolynomial Finsupp UnitRoot
variable {A : Type*} [Fintype A]

set_option maxHeartbeats 4200000 in
omit [Fintype A] in
private lemma loop_row (a b c d e f : A) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f) (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f) (cd : c ≠ d) (ce : c ≠ e) (cf : c ≠ f) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e ∨ i = f) (t : A →₀ ℕ)
    (ta : t a = 1) (tb : t b = 1) (tc : t c = 1) (td : t d = 2) (te : t e = 2) (tf : t f = 2) :
    (((X a - X c) * ((X a - X d) * ((X a - X e) * ((X a - X f) * ((X b - X c) * ((X b - X f) * ((X c - X d) * ((X d - X e) * ((X e - X f) * (1)))))))))) : MvPolynomial A ℚ).coeff t ≠ 0 := by
  classical
  have co (m : A →₀ ℕ) : (1 : MvPolynomial A ℚ).coeff m =
      if m a = 0 ∧ m b = 0 ∧ m c = 0 ∧ m d = 0 ∧ m e = 0 ∧ m f = 0 then 1 else 0 := by
    have eq : m = 0 ↔ m a = 0 ∧ m b = 0 ∧ m c = 0 ∧ m d = 0 ∧ m e = 0 ∧ m f = 0 := by
      constructor
      · rintro rfl; simp
      rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
      ext i
      rcases all i with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ‹m _ = 0›
    simp [MvPolynomial.coeff_one,eq]
  norm_num only [peel,co,tsub_apply,single_apply,ta,tb,tc,td,te,tf,ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,
    Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm ae,Ne.symm af,Ne.symm bc,Ne.symm bd,Ne.symm be,Ne.symm bf,Ne.symm cd,Ne.symm ce,Ne.symm cf,Ne.symm de,Ne.symm df,Ne.symm ef,ite_true,ite_false,not_false_eq_true,eq_self,
    and_true,true_and,false_and,and_false]

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
private theorem loop_pay (G : SimpleGraph A) (a b c d e f : A) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f) (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f) (cd : c ≠ d) (ce : c ≠ e) (cf : c ≠ f) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (hac : G.Adj a c) (had : G.Adj a d) (hae : G.Adj a e) (haf : G.Adj a f) (hbc : G.Adj b c) (hbf : G.Adj b f) (hcd : G.Adj c d) (hde : G.Adj d e) (hef : G.Adj e f) (nab : ¬ G.Adj a b) (nbd : ¬ G.Adj b d) (nbe : ¬ G.Adj b e) (nce : ¬ G.Adj c e) (ncf : ¬ G.Adj c f) (ndf : ¬ G.Adj d f)
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e ∨ i = f) (ω : EdgeOrientation G) :
    ∃ t : A →₀ ℕ, (graphPolynomial G ω).coeff t ≠ 0 ∧
      t a = 1 ∧ t b = 1 ∧ t c = 1 ∧ t d = 2 ∧ t e = 2 ∧ t f = 2 := by
  classical
  let p (e : G.edgeSet) : MvPolynomial A ℚ :=
    X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  have sign (x y : A) (h : G.Adj x y) : ∃ z : ℚ, z ≠ 0 ∧
      p ⟨s(x,y),h⟩ = MvPolynomial.C z * (X x - X y) := by
    have he : s((ω.chooseDart ⟨s(x,y),h⟩).fst,(ω.chooseDart ⟨s(x,y),h⟩).snd) = s(x,y) :=
      ω.edge_eq _
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨1,one_ne_zero,by simp [p,h₁,h₂]⟩
    · exact ⟨-1,by simp,by simp [p,h₁,h₂]⟩
  have sub (x y : G.edgeSet) : x = y ↔ x.val = y.val := Subtype.ext_iff
  have he : (univ : Finset G.edgeSet) = {⟨s(a,c),hac⟩,⟨s(a,d),had⟩,⟨s(a,e),hae⟩,⟨s(a,f),haf⟩,⟨s(b,c),hbc⟩,⟨s(b,f),hbf⟩,⟨s(c,d),hcd⟩,⟨s(d,e),hde⟩,⟨s(e,f),hef⟩} := by
    ext edge
    obtain ⟨edge,hf⟩ := edge
    induction edge using Sym2.ind with
    | _ x y =>
      have hh : G.Adj x y := hf
      have hne := hh.ne
      simp only [mem_univ,true_iff,mem_insert,mem_singleton,sub,Sym2.eq_iff]
      have := all x
      have := all y
      grind [Adj.symm]
  let t : A →₀ ℕ := single a 1 + single b 1 + single c 1 + single d 2 + single e 2 + single f 2
  have hh : t a = 1 ∧ t b = 1 ∧ t c = 1 ∧ t d = 2 ∧ t e = 2 ∧ t f = 2 := by
    simp [t,single_apply,ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]
  refine ⟨t,?_,hh⟩
  have row := loop_row a b c d e f ab ac ad ae af bc bd be bf cd ce cf de df ef all t hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2
  rw [mul_one] at row
  obtain ⟨z0,h0,e0⟩ := sign a c hac
  obtain ⟨z1,h1,e1⟩ := sign a d had
  obtain ⟨z2,h2,e2⟩ := sign a e hae
  obtain ⟨z3,h3,e3⟩ := sign a f haf
  obtain ⟨z4,h4,e4⟩ := sign b c hbc
  obtain ⟨z5,h5,e5⟩ := sign b f hbf
  obtain ⟨z6,h6,e6⟩ := sign c d hcd
  obtain ⟨z7,h7,e7⟩ := sign d e hde
  obtain ⟨z8,h8,e8⟩ := sign e f hef
  change (∏ f, p f).coeff t ≠ 0
  rw [he,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,Finset.prod_insert,prod_singleton,e0,e1,e2,e3,e4,e5,e6,e7,e8]
  · have eq : (C z0 * (X a - X c)) * ((C z1 * (X a - X d)) * ((C z2 * (X a - X e)) * ((C z3 * (X a - X f)) * ((C z4 * (X b - X c)) * ((C z5 * (X b - X f)) * ((C z6 * (X c - X d)) * ((C z7 * (X d - X e)) * ((C z8 * (X e - X f)))))))))) =
        C (z0 * z1 * z2 * z3 * z4 * z5 * z6 * z7 * z8) * ((X a - X c) * ((X a - X d) * ((X a - X e) * ((X a - X f) * ((X b - X c) * ((X b - X f) * ((X c - X d) * ((X d - X e) * ((X e - X f)))))))))) := by
      simp only [_root_.map_mul]
      ac_rfl
    rw [eq,coeff_C_mul]
    exact mul_ne_zero (by simp [h0,h1,h2,h3,h4,h5,h6,h7,h8]) row
  all_goals simp [sub,Sym2.eq_iff,ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,ab.symm,ac.symm,ad.symm,ae.symm,af.symm,bc.symm,bd.symm,be.symm,bf.symm,cd.symm,ce.symm,cf.symm,de.symm,df.symm,ef.symm]

end Short


namespace Merge
open Polynomial UnitRoot
variable {A : Type*} [Fintype A]

private lemma duplicate {R : Type*} [CommRing R] [Algebra ℚ R]
    {s u w : R} (hs : s ^ 11 = 0) (hu : u ^ 11 = 0)
    (e : (s-u)*w = 0) (h : s-u ∣ w) : s ^ 10 * w = 0 := by
  have eq (n : ℕ) : u ^ n * w = s ^ n * w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc,ih,mul_left_comm,← sub_eq_zero.mp
        (show s*w-u*w = 0 by rwa [← sub_mul]),mul_left_comm,mul_assoc]
  have a : (geometric u 10).eval s * w = 0 := by
    obtain ⟨q,hq⟩ := h
    rw [hq,← mul_assoc,one_factor hu hs,zero_mul]
  simp only [geometric,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,sum_mul] at a
  have b : (11 : R) * (s^10*w) = 0 := by
    have step (i) (hi : i ∈ range (10+1)) : u^(10-i)*s^i*w = s^10*w := by
      rw [mul_comm (u^_),mul_assoc,eq,← mul_assoc,← pow_add,
        Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [sum_congr rfl step,sum_const,card_range,nsmul_eq_mul] at a
    simpa using a
  have c := congrArg (fun z => algebraMap ℚ R (11⁻¹) * z) b
  simpa only [← mul_assoc,← map_ofNat (algebraMap ℚ R) 11,← _root_.map_mul,
    inv_mul_cancel₀ (by norm_num : (11:ℚ) ≠ 0),map_one,one_mul,mul_zero] using c

private lemma extra_zero [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ) (r : A)
    (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ r)
    (hf : GraphCapFails G a) (ω : EdgeOrientation (G.induce W))
    (s : W) (J : Finset W) (sj : s ∉ J) (hc : (G.induce W).IsClique (↑(J ∪ {s}) : Set W))
    (hr : ∀ i ∈ J, G.Adj r i.val) (u : W) (nu : u ∉ J)
    (ru : G.Adj r u.val) (su : G.Adj s.val u.val) (ar : a r = 10) (as' : a s.val = 10)
    (ha : ∀ i, a i ≤ 10) (_hsum : 10 ≤ a r + a s.val) :
    let I := cappedIdeal (fun i : W => a i.val)
    let z := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
    let T := (univ.filter (fun i : W => G.Adj r i.val)) \ insert u J
    (z s ^ a s.val * ∏ i ∈ T, z i) * gval ω z = 0 := by
  classical
  intro I z T
  let N := univ.filter (fun i : W => G.Adj r i.val)
  let T₀ := N \ J
  let P := ∏ i ∈ T₀, (X - Polynomial.C (z i))
  let F := X ^ (10 - a r) * P * Polynomial.C (gval ω z)
  have hz (i : W) : z i ^ (a i.val + 1) = 0 := by
    unfold z
    rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i,rfl⟩
  have hz' (i) : z i ^ (10+1) = 0 := pow_eq_zero_of_le (Nat.add_le_add_right (ha _) _) (hz i)
  have hd : X ^ (10+1) ∣ (∏ i ∈ J, (X - Polynomial.C (z i))) * F := by
    have h := vertex_slice G a r W hw hf ω
    change X ^ (a r + 1) ∣ (∏ i ∈ N, (X - Polynomial.C (z i))) * Polynomial.C (gval ω z) at h
    have sub : J ⊆ N := fun i hi => mem_filter.mpr ⟨mem_univ _,hr i hi⟩
    rw [← prod_sdiff sub] at h
    have h' := mul_dvd_mul_left (X ^ (10 - a r)) h
    rw [← pow_add,show 10 - a r + (a r + 1) = 10+1 by have := ha r; omega] at h'
    convert h' using 1
    unfold F P T₀ N; ring
  have he : F.eval (z s) = 0 := by
    obtain ⟨Q,hQ⟩ := interpolate ω z (geometric (z s) 10) J {s} (by simp [sj]) (by apply hc.subset; intro v hv; simpa using hv) (by
      intro i _
      rw [prod_singleton]; exact one_factor (hz' s) (hz' i))
    have ht := multiply ω z _ _ _ _ hQ
    have hm : X ^ (10+1) ∣ geometric (z s) 10 * F := by
      apply dvd_trans hd
      refine ⟨Q,?_⟩
      let L := X ^ (10 - a r) * P
      exact (transfer_kernel _ _ _ _ L ht).2
    rw [← geometric_eval _ _ (hz' s)]
    exact X_pow_dvd_iff.mp hm _ (by omega)
  unfold F P at he
  rw [eval_mul,eval_mul,eval_pow,eval_X,eval_C,Polynomial.eval_prod] at he
  simp only [eval_sub,eval_X,eval_C] at he
  have ut : u ∈ T₀ := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ru⟩,nu⟩
  have et : T₀.erase u = T := by ext; simp [T₀,N,T]; tauto
  rw [ar,Nat.sub_self,pow_zero,one_mul,← mul_prod_erase _ _ ut,et,mul_assoc] at he
  have fac : z s - z u ∣ gval ω z := by
    have fac := _root_.map_dvd (Ideal.Quotient.mk I)
      (Short.edge_dvd ω (show (G.induce W).Adj s u from su))
    simpa only [graphPolynomial,_root_.map_prod,_root_.map_sub,z,gval] using fac
  have h := duplicate (hz' s) (hz' u) he (dvd_mul_of_dvd_right fac _)
  rw [← as',← mul_assoc,shifted_product T z _ _ (hz s),mul_comm (z s ^ _),mul_assoc] at h
  rw [mul_comm (z s ^ _),mul_assoc]
  exact Separation.prod_sign_zero T z _ h

private lemma extra_fail [DecidableEq A] (G : SimpleGraph A) (a : A → ℕ) (r : A)
    (W : Set A) [Fintype W] (hw : ∀ i, i ∈ W ↔ i ≠ r)
    (hf : GraphCapFails G a) (s : W) (J : Finset W)
    (sj : s ∉ J) (hc : (G.induce W).IsClique (↑(J ∪ {s}) : Set W))
    (hr : ∀ i ∈ J, G.Adj r i.val) (u : W) (nu : u ∉ J)
    (ru : G.Adj r u.val) (su : G.Adj s.val u.val) (ar : a r = 10) (as' : a s.val = 10)
    (rs : ¬ G.Adj r s.val)
    (ha : ∀ i, a i ≤ 10) (h : ∀ i, a i ≠ 0) (hsum : 10 ≤ a r + a s.val) :
    let T := (univ.filter (fun i : W => G.Adj r i.val)) \ insert u J
    let c (i : W) := a i.val - if i ∈ T then 1 else 0
    let B : Finset W := {s}
    ¬ GraphCapSurvivesInt ((G.induce W).induce (B : Set W)ᶜ)
      (fun w => (c w.val : ℤ) - degIn (G.induce W) B w.val) := by
  classical
  intro T c B hsurv
  obtain ⟨ω,α,hα,h0,hne⟩ := specialize (G.induce W) c B inferInstance
    (by simp [B,SimpleGraph.IsIndepSet,Set.Pairwise]) hsurv
  let t : W →₀ ℕ := Finsupp.single s (a s.val) + ∑ i ∈ T, Finsupp.single i 1
  have ht (i : W) : t i = (if s = i then a s.val else 0) + if i ∈ T then 1 else 0 := by
    simp [t,Finsupp.single_apply,eq_comm]
  let b (i : W) := a i.val
  have hzero := extra_zero G a r W hw hf ω s J sj hc hr u nu ru su ar as' ha hsum
  have hz : MvPolynomial.monomial t (1 : ℚ) * graphPolynomial _ ω ∈ cappedIdeal b := by
    have hm : MvPolynomial.monomial t (1 : ℚ) =
        (MvPolynomial.X s) ^ a s.val * ∏ i ∈ T, MvPolynomial.X i := by
      have hp : MvPolynomial.monomial (∑ i ∈ T, Finsupp.single i 1) (1 : ℚ) =
          ∏ i ∈ T, MvPolynomial.X i := MvPolynomial.monomial_sum_one _ _
      rw [MvPolynomial.X_pow_eq_monomial,← hp,
        MvPolynomial.monomial_mul_monomial,one_mul]
    rw [hm,← Ideal.Quotient.eq_zero_iff_mem]
    simpa only [b,graphPolynomial,gval,_root_.map_mul,_root_.map_pow,
      _root_.map_prod,_root_.map_sub] using hzero
  apply hne
  have hh := (capFails_iff_coeff_zero.2.1 b _).mp hz (t + α) (by
    intro i
    rw [add_apply,ht]
    by_cases hi : s = i
    · subst i
      simp [b,T,rs,h0 s (mem_singleton_self _)]
    have ht' := hα i
    have := h i.val
    unfold c at ht'
    unfold b
    split_ifs at ht' ⊢ <;> omega)
  simpa only [MvPolynomial.coeff_monomial_mul,one_mul] using hh


end Merge
namespace Deletion
open UnitRoot
private lemma merge_extra (M : LoadedMinFailure D) {S : Finset M.Vert} {q : M.Vert → ℕ}
    (hf : failsOn M S q) (hc : ∀ v, q v ≤ 8) {r s : M.Vert} (L : Finset M.Vert)
    (hr : r ∈ S) (hs : s ∈ S)
    (ne : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (cl : M.Y.IsClique (L : Set M.Vert)) (adj : ∀ i ∈ L, M.Y.Adj i r ∧ M.Y.Adj i s)
    {v : M.Vert} (hv : v ∈ S) (nv : v ∉ L)
    (rv : M.Y.Adj r v) (sv : M.Y.Adj s v) (ar : q r = 0) (as' : q s = 0) :
    failsOn M ((S.erase r).erase s) (omitSet M q r s (insert v L)) := by
  classical
  let G := subG M S
  let u : ↥S := ⟨r,hr⟩
  let W := {i : ↥S | i ≠ u}
  let a := fun v : ↥S => 10 - q v.val
  let j : W := ⟨⟨s,hs⟩,fun e => ne.symm (congrArg Subtype.val e)⟩
  let J := univ.filter fun i : W => i.val.val ∈ L
  have sj : j ∉ J := fun h => (adj _ (mem_filter.mp h).2).2.ne rfl
  have hlc : (G.induce W).IsClique (↑(J ∪ {j}) : Set W) := by
    intro i hi k hk e
    simp only [mem_coe,mem_union,mem_singleton] at hi hk
    rcases hi with hi|rfl <;> rcases hk with hk|rfl
    · exact cl (mem_filter.mp hi).2 (mem_filter.mp hk).2 (fun h => e (Subtype.ext (Subtype.ext h)))
    · exact (adj _ (mem_filter.mp hi).2).2
    · exact (adj _ (mem_filter.mp hk).2).2.symm
    · exact (e rfl).elim
  let y : W := ⟨⟨v,hv⟩,fun e => rv.ne' (congrArg Subtype.val e)⟩
  have h := Merge.extra_fail G a u W (fun _ => Iff.rfl) hf j J sj hlc
    (fun i hi => (adj _ (mem_filter.mp hi).2).1.symm) y
    (fun h => nv (mem_filter.mp h).2) rv sv
    (show 10 - q r = 10 by simp [ar]) (show 10 - q s = 10 by simp [as'])
    hn (fun i => Nat.sub_le _ _)
    (fun i => by have := hc i.val; unfold a; omega)
    (by change 10 ≤ 10 - q r + (10 - q s); omega)
  let H := G.induce W
  let B : Finset W := {j}
  let K := (B : Set W)ᶜ
  let T := (S.erase r).erase s
  let f : K → M.Vert := fun v => v.val.val.val
  have ht (v : K) : f v ∈ T := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,v.val.val.property⟩⟩
    · exact fun h => v.property (mem_singleton.mpr (Subtype.ext (Subtype.ext h)))
    · exact fun h => v.val.property (Subtype.ext h)
  let e : H.induce K ≃g subG M T :=
    { Equiv.ofBijective (fun v => (⟨f v,ht v⟩ : ↥T)) ⟨
        fun _ _ e => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun t : ↥T => t.val) e))),
        fun v => by
          obtain ⟨hs',hv⟩ := mem_erase.mp v.property
          obtain ⟨hr',hv⟩ := mem_erase.mp hv
          let w : W := ⟨⟨v.val,hv⟩,fun h => hr' (congrArg Subtype.val h)⟩
          exact ⟨⟨w,fun h => hs' (congrArg (fun w : W => w.val.val) (mem_singleton.mp h))⟩,rfl⟩⟩ with
      map_rel_iff' := Iff.rfl }
  by_contra hbad
  apply h
  let U := (univ.filter (fun i : W => G.Adj u i.val)) \ insert y J
  have eq (w : K) : w.val ∈ U ↔ M.Y.Adj (f w) r ∧ f w ∉ insert v L := by
    simp only [U,J,mem_sdiff,mem_filter,mem_univ,true_and,mem_insert,Subtype.ext_iff]
    exact and_congr (M.Y.adj_comm _ _) Iff.rfl
  have hb : (fun w : K => ((a w.val.val - if w.val ∈ U then 1 else 0 : ℕ) : ℤ) -
      degIn H B w.val) = fun w => ((10 - omitSet M q r s (insert v L) (f w) : ℕ) : ℤ) := by
    funext w
    simp only [eq]
    rw [degIn_sum,show B = {j} from rfl,sum_singleton]
    change (↑(10 - q (f w) - _ : ℕ) : ℤ) - ↑(if M.Y.Adj (f w) s then 1 else 0 : ℕ) = _
    have := hc (f w)
    unfold omitSet
    split_ifs <;> omega
  change GraphCapSurvivesInt (H.induce K) (fun w : K =>
    ((a w.val.val - if w.val ∈ U then 1 else 0 : ℕ) : ℤ) - degIn H B w.val)
  rw [hb]
  apply survive_of_not_fail
  intro hh
  apply hbad
  apply fail_iso e.symm hh
  intro w
  exact congrArg (fun t : ↥T => 10 - omitSet M q r s (insert v L) t.val) (e.apply_symm_apply w)

end Deletion


namespace Cut
open UnitRoot Deletion
variable {B E F : Finset M.Vert} {x v r s t : M.Vert}

private lemma merge (g : Marked M B E) (n : B.card ≤ 1)
    (hr : r ∉ B) (hs : s ∉ B) (rs : r ≠ s) (miss : ¬ M.Y.Adj r s)
    (cl : M.Y.IsClique (F : Set M.Vert))
    (adj : ∀ i ∈ F, M.Y.Adj i r ∧ M.Y.Adj i s)
    (dis : Disjoint F E) (le : charge M B E r + charge M B E s ≤ 10) :
    Marked M (insert r (insert s B)) (F ∪ E) := by
  classical
  have eq (i) : degIn M.Y (insert r (insert s B)) i =
      (if M.Y.Adj i r then 1 else 0) + ((if M.Y.Adj i s then 1 else 0) + degIn M.Y B i) := by
    simp only [degIn_sum,sum_insert hs,sum_insert (show r ∉ insert s B by simp [rs,hr])]
  constructor
  · intro i hi
    rw [eq]
    rcases mem_union.mp hi with h|h
    · rw [ite_eq_left (adj _ h).1]; omega
    have := g.active i h; omega
  have hf := merge_set M g.fail (fun i => top (by omega) i) F
    (mem_sdiff.mpr ⟨mem_univ _,hr⟩) (mem_sdiff.mpr ⟨mem_univ _,hs⟩) rs miss cl adj le
  rw [show univ \ insert r (insert s B) = ((univ \ B).erase r).erase s by ext; simp; tauto,
    show charge M (insert r (insert s B)) (F ∪ E) = omitSet M (charge M B E) r s F by
      funext i
      unfold charge omitSet
      rw [eq]
      have := g.active i
      have hdis : i ∈ F → i ∉ E := fun m => disjoint_left.mp dis m
      have := adj i
      simp only [mem_union]
      split_ifs <;> grind]
  exact hf

private lemma special (rs : r ≠ s) (miss : ¬ M.Y.Adj r s)
    (cl : M.Y.IsClique (F : Set M.Vert)) (adj : ∀ i ∈ F, M.Y.Adj i r ∧ M.Y.Adj i s)
    (nt : t ∉ F) (tr : M.Y.Adj t r) (ts : M.Y.Adj t s)
    (z : M.Y.IsClique (↑(insert t F) : Set M.Vert) ∨ M.load r = 0 ∧ M.load s = 0) :
    Marked M {r,s} (insert t F) := by
  classical
  rcases z with h|⟨lr,ls⟩
  · simpa using merge (start M) (by simp) (by simp) (by simp) rs miss h
      (fun i hi => (mem_insert.mp hi).elim (by rintro rfl; exact ⟨tr,ts⟩) (adj i)) (by simp)
      (by simp [charge,degIn_sum]; have := five M r; have := five M s; omega)
  have h (i) (hi : i ∈ insert t F) : M.Y.Adj i r :=
    (mem_insert.mp hi).elim (by rintro rfl; exact tr) fun e => (adj i e).1
  refine ⟨fun i hi => degree_one (by simp) (h i hi),?_⟩
  rw [show univ \ ({r,s} : Finset M.Vert) = (univ.erase r).erase s by ext; simp; tauto,
    show charge M {r,s} (insert t F) = omitSet M M.load r s (insert t F) by
      funext i
      unfold charge omitSet
      rw [degIn_sum,sum_pair rs]
      have := h i
      split_ifs <;> grind]
  exact merge_extra M (Deletion.start M) (fun i => (five M i).trans (by decide))
    F (mem_univ _) (mem_univ _) rs miss cl adj (mem_univ _) nt tr.symm ts.symm lr ls

private lemma pair_release (g : Marked M {r,s} E) (ne : r ≠ s)
    (hx : M.IsUnitVert x) (hv : M.IsDoubleVert v) (xv : M.Y.Adj x v)
    (nx : x ∉ ({r,s} : Finset M.Vert)) (nv : v ∉ ({r,s} : Finset M.Vert))
    (ex : x ∈ E) (ev : v ∈ E) :
    ∃ R : ProperChargedRestriction M, R.fVerts.card + 4 = M.verts.card ∧
      R.H ≤ 13 - (M.load r : ℤ) - M.load s - ((E \ ({x,v} ∪ {r,s})).card : ℤ) ∧
      (∀ i, i ∈ R.fVerts ↔ i ≠ x ∧ i ≠ v ∧ i ≠ r ∧ i ≠ s) ∧
      (∀ i : R.FVert, R.charge i = charge M {r,s} E i.val) ∧
      ∀ i : R.FVert, R.cDemand i = M.demand i.val - degIn M.Y {x,v} i.val -
        (if i.val ∈ E then 1 else 0) := by
  classical
  obtain ⟨U,A,w⟩ := g.squeeze (by simp [ne]) (by simp)
  have xu := w.first hx nx ex
  have vu := w.next xu xv nv (.inr ⟨hv,ev⟩)
  have sub : ({x,v} : Finset M.Vert) ⊆ U := insert_subset xu (singleton_subset_iff.mpr vu)
  have small : U.card ≤ 2 := (card_le_card w.sub).trans
    (by by_contra! h; exact w.small (card_pair ne).le (by simp) h)
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair xv.ne]; exact small)
  subst U
  obtain ⟨R,n,mem,h,hq,hd⟩ := w.residual (by simp [ne]) (by simp [ne])
  rw [card_pair ne,card_pair xv.ne] at n
  rw [card_pair ne,sum_pair ne] at h
  have pot : M.potential {x,v} = 10 := by
    have e := handshake_in M.Y {x,v}
    rw [sum_pair xv.ne,degIn_sum,degIn_sum,sum_pair xv.ne,sum_pair xv.ne] at e
    simp [xv,xv.symm] at e
    unfold LoadedMinFailure.potential
    rw [card_pair xv.ne,sum_pair xv.ne,show M.demand x = 1 from hx,show M.demand v = 2 from hv]
    omega
  exact ⟨R,by omega,by omega,fun i => by rw [mem]; simp; tauto,hq,hd⟩

end Cut


namespace Fourteen
variable (R : ProperChargedRestriction M)

private lemma long_path {a b c d e : R.FVert}
    (ca : R.IsCUnit a) (cb : R.IsCUnit b) (cc : R.IsCUnit c) (cd : R.IsCUnit d) (ce : R.IsCUnit e)
    (ab : R.F.Adj a b) (bc : R.F.Adj b c) (dc : R.F.Adj d c) (eb : R.F.Adj e b)
    (ac : a ≠ c) (bd : b ≠ d) (ad : a ≠ d)
    (nac : ¬ R.F.Adj a c) (nbd : ¬ R.F.Adj b d)
    (ea : e ≠ a) (ec : e ≠ c) (ed : e ≠ d)
    (nea : ¬ R.F.Adj e a) (nec : ¬ R.F.Adj e c) (ned : ¬ R.F.Adj e d) : 21 ≤ R.H := by
  classical
  have nad : ¬ R.F.Adj a d := fun h => nac (square R ca cc cb cd ac bd ab h bc.symm dc.symm)
  have B : Block R {b,a,c} := Block.star cb
    (by simp [ca,cc]) (by simp [ab.symm,bc])
  have D := B.extend cd (show c ∈ ({b,a,c} : Finset _) by simp) dc
  obtain ⟨W,w,h⟩ := D.add_leaf ce (show b ∈ insert d ({b,a,c} : Finset _) by simp)
    eb (by simp [ed,ea,ec,eb.ne]) (by simp [nea,nec,ned]) (subset_univ _) (mem_univ _)
  rw [total] at h
  obtain ⟨S,sub,s⟩ := B.add_leaf cd (show c ∈ ({b,a,c} : Finset _) by simp)
    dc (by simp [ad.symm,bd.symm,dc.ne]) (by simp [mt Adj.symm nbd,mt Adj.symm nad])
    ((subset_insert _ _).trans w) (w (mem_insert_self _ _))
  have B' : Block R {b,c} := Block.star cb (by simp [cc]) (by simp [bc])
  have bs : ({b,c} : Finset _) ⊆ S := (show ({b,c} : Finset _) ⊆ {b,a,c} by simp).trans sub
  obtain ⟨T,t,l⟩ := B'.add_leaf ca (show b ∈ ({b,c} : Finset _) by simp)
    ab (by simp [ab.ne,ac]) (by simp [nac]) bs (sub (by simp))
  have n := card_le_card t
  rw [card_pair bc.ne] at n
  have := (lower R T).2.1 n; omega

private lemma path_five {a b c d e : R.FVert}
    (ca : R.IsCUnit a) (cb : R.IsCUnit b) (cc : R.IsCUnit c) (cd : R.IsCUnit d) (ce : R.IsCUnit e)
    (ab : R.F.Adj a b) (bc : R.F.Adj b c) (dc : R.F.Adj d c) (ed : R.F.Adj e d)
    (ac : a ≠ c) (bd : b ≠ d) (ad : a ≠ d)
    (nac : ¬ R.F.Adj a c) (nbd : ¬ R.F.Adj b d)
    (ea : e ≠ a) (ec : e ≠ c) (eb : e ≠ b)
    (nea : ¬ R.F.Adj e a) (nec : ¬ R.F.Adj e c) (neb : ¬ R.F.Adj e b) : 21 ≤ R.H := by
  classical
  have nad : ¬ R.F.Adj a d := fun h => nac (square R ca cc cb cd ac bd ab h bc.symm dc.symm)
  have B : Block R {b,a,c} := Block.star cb
    (by simp [ca,cc]) (by simp [ab.symm,bc])
  have D := B.extend cd (show c ∈ ({b,a,c} : Finset _) by simp) dc
  obtain ⟨W,w,h⟩ := D.add_leaf ce (mem_insert_self _ _) ed
    (by simp [ed.ne,ea,ec,eb]) (by simp [nea,nec,neb]) (subset_univ _) (mem_univ _)
  rw [total] at h
  obtain ⟨S,sub,s⟩ := B.add_leaf cd (show c ∈ ({b,a,c} : Finset _) by simp)
    dc (by simp [ad.symm,bd.symm,dc.ne]) (by simp [mt Adj.symm nbd,mt Adj.symm nad])
    ((subset_insert _ _).trans w) (w (mem_insert_self _ _))
  have B' : Block R {b,c} := Block.star cb (by simp [cc]) (by simp [bc])
  have bs : ({b,c} : Finset _) ⊆ S := (show ({b,c} : Finset _) ⊆ {b,a,c} by simp).trans sub
  obtain ⟨T,t,l⟩ := B'.add_leaf ca (show b ∈ ({b,c} : Finset _) by simp)
    ab (by simp [ab.ne,ac]) (by simp [nac]) bs (sub (by simp))
  have n := card_le_card t
  rw [card_pair bc.ne] at n
  have := (lower R T).2.1 n; omega

end Fourteen

private def Near (M : LoadedMinFailure D) (x a : M.Vert) :=
  M.IsDoubleVert a ∧ M.Y.Adj x a

private structure Track (M : LoadedMinFailure D) (x a b c d : M.Vert) : Prop where
  iso : M.IsIsolatedUnit x
  px : M.load x = 0
  ha : Near M x a
  hb : Near M x b
  hc : Near M x c
  hd : Near M x d
  ab : M.Y.Adj a b
  bc : M.Y.Adj b c
  cd : M.Y.Adj c d
  ac : a ≠ c
  bd : b ≠ d
  ad : a ≠ d
  nac : ¬ M.Y.Adj a c
  nbd : ¬ M.Y.Adj b d

namespace Track
variable {x a b c d e v : M.Vert} (p : Track M x a b c d)
include p

private lemma flip : Track M x d c b a :=
  ⟨p.iso,p.px,p.hd,p.hc,p.hb,p.ha,p.cd.symm,p.bc.symm,p.ab.symm,p.bd.symm,p.ac.symm,
    p.ad.symm,mt Adj.symm p.nbd,mt Adj.symm p.nac⟩

private lemma middle : M.load a + M.load c ≤ 1 ∧ M.IsIsolatedUnit x ∧
    ∀ w, M.IsDoubleVert w → M.Y.Adj x w → M.Y.Adj b w → w = a ∨ w = c :=
  common_bound p.iso.1 p.hb.1 p.hb.2 p.ha.2 p.hc.2 p.ab.symm p.bc p.ac p.nac

private lemma private_mid (hv : M.IsUnitVert v) (vb : M.Y.Adj v b) : v = x := by
  by_contra ne
  obtain ⟨R,_,_,_,mem,_,dem⟩ :=
    Deletion.common M p.iso.1 p.hb.1 p.hb.2 p.ha.2 p.hc.2 p.ab.symm p.bc p.ac p.nac
  let V : R.FVert := ⟨v,(mem _).mpr ⟨ne,vb.ne,fun h => nonunit p.ha.1 (h ▸ hv),
    fun h => nonunit p.hc.1 (h ▸ hv)⟩⟩
  have h : 1 ≤ R.cDemand V := R.pos_demands _
  rw [dem,UnitRoot.degIn_sum,sum_pair p.hb.2.ne] at h
  simp [V,vb,show M.demand v = 1 from hv] at h
  omega

private lemma no_end (he : C.Eligible x) : ¬ M.Y.Adj a d := by
  intro ad
  obtain ⟨r,s,_,_,xr,xs,hr,hs,rs,miss⟩ := Group.marks C he p.iso p.px {a,b,c,d}
    (by simp [p.ab.ne,p.ac,p.ad,p.bc.ne,p.bd,p.cd.ne])
  obtain ⟨R,mem,_,_,dem⟩ := Deletion.plain M p.iso xr xs rs miss
  let S : Finset M.Vert := {a,b,c,d}
  let f (i) (hi : Near M x i) (m : i ∈ S) : R.FVert := ⟨i,(mem i).mpr
    ⟨hi.2.ne',fun e => hr (e ▸ m),fun e => hs (e ▸ m)⟩⟩
  have u (i) (hi : Near M x i) (m : i ∈ S) : R.IsCUnit (f i hi m) := by
    unfold ProperChargedRestriction.IsCUnit
    rw [dem]; simp [f,hi.2.symm,show M.demand i = 2 from hi.1]
  exact p.nac (Fourteen.square R (u _ p.ha (by simp [S])) (u _ p.hc (by simp [S]))
    (u _ p.hb (by simp [S])) (u _ p.hd (by simp [S])) (fun e => p.ac (congrArg Subtype.val e))
    (fun e => p.bd (congrArg Subtype.val e)) p.ab ad p.bc.symm p.cd)

end Track


namespace Track
variable {x a b c d e v : M.Vert} (p : Track M x a b c d)
include p

private lemma close (he : C.Eligible x)
    (nv : v ≠ a) (vc : v ≠ c) (vb : v ≠ b)
    (vd : M.Y.Adj v d) (nb : ¬ M.Y.Adj v b) (nc : ¬ M.Y.Adj v c)
    (hv : Near M x v ∨ M.IsUnitVert v ∧ v ≠ x) : M.Y.Adj v a := by
  by_contra n
  let S : Finset M.Vert := {a,b,c,d,v}
  have id : v ≠ d := vd.ne
  obtain ⟨r,s,dr,ds,xr,xs,hr,hs,rs,miss⟩ := Group.marks C he p.iso p.px S
    (by simp [S,p.ab.ne,p.ac,p.ad,p.bc.ne,p.bd,p.cd.ne,nv.symm,vb.symm,vc.symm,id.symm])
  obtain ⟨R,mem,h,_,dem⟩ := Deletion.plain M p.iso xr xs rs miss
  let f (i) (hi : Near M x i) (m : i ∈ S) : R.FVert := ⟨i,(mem i).mpr
    ⟨hi.2.ne',fun e => hr (e ▸ m),fun e => hs (e ▸ m)⟩⟩
  have u (i) (hi : Near M x i) (m : i ∈ S) : R.IsCUnit (f i hi m) := by
    unfold ProperChargedRestriction.IsCUnit
    rw [dem]; simp [f,hi.2.symm,show M.demand i = 2 from hi.1]
  let V : R.FVert := ⟨v,(mem _).mpr
    ⟨hv.elim (fun h => h.2.ne') And.right,fun e => hr (by simp [S,← e]),fun e => hs (by simp [S,← e])⟩⟩
  have cy : R.IsCUnit V := by
    unfold ProperChargedRestriction.IsCUnit
    rw [dem]
    rcases hv with h|h
    · simp [V,h.2.symm,show M.demand v = 2 from h.1]
    simp [V,mt Adj.symm (p.iso.2 _ h.1),show M.demand v = 1 from h.1]
  have := Fourteen.path_five R (u _ p.ha (by simp [S])) (u _ p.hb (by simp [S]))
    (u _ p.hc (by simp [S])) (u _ p.hd (by simp [S])) cy p.ab p.bc p.cd.symm vd
    (fun e => p.ac (congrArg Subtype.val e)) (fun e => p.bd (congrArg Subtype.val e))
    (fun e => p.ad (congrArg Subtype.val e)) p.nac p.nbd
    (fun e => nv (congrArg Subtype.val e)) (fun e => vc (congrArg Subtype.val e))
    (fun e => vb (congrArg Subtype.val e)) n nc nb
  omega

private lemma private_end (he : C.Eligible x) (hv : M.IsUnitVert v) (vd : M.Y.Adj v d) :
    v = x := by
  classical
  by_contra vx
  have n {i} (h : Near M x i) : v ≠ i := fun e => nonunit h.1 (e ▸ hv)
  have nb : ¬ M.Y.Adj v b := fun e => vx (p.private_mid hv e)
  have nc : ¬ M.Y.Adj v c := fun e => vx (p.flip.private_mid hv e)
  have va := p.close C he (n p.ha) (n p.hc) (n p.hb) vd nb nc (.inr ⟨hv,vx⟩)
  let U : Finset M.Vert := {x,v,a,b,c,d}
  let X : ↥U := ⟨x,by simp [U]⟩
  let Y : ↥U := ⟨v,by simp [U]⟩
  let A : ↥U := ⟨a,by simp [U]⟩
  let B : ↥U := ⟨b,by simp [U]⟩
  let E : ↥U := ⟨c,by simp [U]⟩
  let D : ↥U := ⟨d,by simp [U]⟩
  have all (w : ↥U) : w = X ∨ w = Y ∨ w = A ∨ w = B ∨ w = E ∨ w = D := by
    simpa only [Subtype.ext_iff,X,Y,A,B,E,D,mem_insert,mem_singleton] using
      (show w.val ∈ ({x,v,a,b,c,d} : Finset M.Vert) from w.property)
  have row : PaysDemands M.Y U (fun i => M.demand i - if i = d then 1 else 0) := by
    refine ⟨by simp [U],fun ω => ?_⟩
    have all' (w : ↥U) : w = X ∨ w = Y ∨ w = D ∨ w = E ∨ w = B ∨ w = A := by
      have := all w; tauto
    obtain ⟨t,ht,tx,ty,td,tc,tb,ta⟩ := Short.loop_pay (M.Y.induce (U : Set M.Vert)) X Y D E B A
      (fun h => vx (congrArg Subtype.val h.symm)) (fun h => p.hd.2.ne (congrArg Subtype.val h))
      (fun h => p.hc.2.ne (congrArg Subtype.val h)) (fun h => p.hb.2.ne (congrArg Subtype.val h))
      (fun h => p.ha.2.ne (congrArg Subtype.val h)) (fun h => vd.ne (congrArg Subtype.val h))
      (fun h => n p.hc (congrArg Subtype.val h)) (fun h => n p.hb (congrArg Subtype.val h))
      (fun h => va.ne (congrArg Subtype.val h)) (fun h => p.cd.ne' (congrArg Subtype.val h))
      (fun h => p.bd.symm (congrArg Subtype.val h)) (fun h => p.ad.symm (congrArg Subtype.val h))
      (fun h => p.bc.ne' (congrArg Subtype.val h)) (fun h => p.ac.symm (congrArg Subtype.val h))
      (fun h => p.ab.ne' (congrArg Subtype.val h))
      p.hd.2 p.hc.2 p.hb.2 p.ha.2 vd va p.cd.symm p.bc.symm p.ab.symm (p.iso.2 _ hv) nc nb
      (mt Adj.symm p.nbd) (mt Adj.symm (p.no_end C he)) (mt Adj.symm p.nac) all' ω
    refine ⟨t,ht,?_⟩
    intro i
    change M.demand i.val - (if i.val = d then 1 else 0) ≤ ↑(t i)
    rcases all i with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [ta,tb,tc,td,tx,ty,X,Y,A,B,E,D,show M.demand x = 1 from p.iso.1,
        show M.demand v = 1 from hv,show M.demand a = 2 from p.ha.1,
        show M.demand b = 2 from p.hb.1,show M.demand c = 2 from p.hc.1,
        show M.demand d = 2 from p.hd.1,ite_true] <;> (try split_ifs) <;> omega
  let T := M.Y.neighborFinset d \ U
  have cl : M.Y.IsClique (T : Set M.Vert) := by
    intro i hi j hj ne
    obtain ⟨mi,ni⟩ := mem_sdiff.mp hi
    obtain ⟨mj,nj⟩ := mem_sdiff.mp hj
    exact Short.short_clique M U (by
      simp [U,Ne.symm vx,p.ha.2.ne,p.hb.2.ne,p.hc.2.ne,p.hd.2.ne,n p.ha,n p.hb,n p.hc,n p.hd,
        p.ab.ne,p.ac,p.ad,p.bc.ne,p.bd,p.cd.ne]) (by simp [U]) ni nj ne
      ((mem_neighborFinset _ _ _).mp mi) ((mem_neighborFinset _ _ _).mp mj) row
  have bound := UnitRoot.clique_bound M (insert d T) (by
    rw [coe_insert,isClique_insert]
    exact ⟨cl,fun i hi _ => (mem_neighborFinset _ _ _).mp (mem_sdiff.mp hi).1⟩)
  rw [card_insert_of_notMem (by simp [T])] at bound
  have sub : M.Y.neighborFinset d ⊆ T ∪ {x,v,c} := by
    intro i hi
    rw [mem_neighborFinset] at hi
    by_cases m : i ∈ U
    · apply mem_union_right
      simp only [U,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl
      · simp
      · simp
      · exact (p.no_end C he hi.symm).elim
      · exact (p.nbd hi.symm).elim
      · simp
      exact (hi.ne rfl).elim
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hi,m⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [show ({x,v,c} : Finset M.Vert).card = 3 by simp [Ne.symm vx,n p.hc,p.hc.2.ne]] at h
  have hd := p.hd.1
  change (deg M.Y d : ℤ) + M.load d - 10 = 2 at hd
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at hd
  have := p.flip.middle.1; omega

end Track


namespace Track
variable {x a b c d e v r s t : M.Vert} (p : Track M x a b c d)
include p

private lemma end_unique (hv : Near M x v) (nb : v ≠ b) (av : M.Y.Adj a v)
    (he : Near M x e) (eb : e ≠ b) (ae : M.Y.Adj a e) : e = v := by
  have bv : ¬ M.Y.Adj b v := fun h => (p.middle.2.2 v hv.1 hv.2 h).elim av.ne'
    (fun k => p.nac (k ▸ av))
  exact ((common_bound p.iso.1 p.ha.1 p.ha.2 p.hb.2 hv.2 p.ab av nb.symm bv).2.2
    e he.1 he.2 ae).resolve_left eb

private lemma remote (he : C.Eligible x) :
    ∃ t, Near M x t ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ d ∧ ¬ M.Y.Adj a t := by
  classical
  let X := M.doubles.filter (M.Y.Adj x) \ {a,b,c,d}
  have n : 5 ≤ X.card := by
    have h : (M.doubles.filter (M.Y.Adj x)).card ≤ X.card + ({a,b,c,d} : Finset M.Vert).card :=
      card_le_card_sdiff_add_card
    rw [show ({a,b,c,d} : Finset M.Vert).card = 4 by
      simp [p.ab.ne,p.ac,p.ad,p.bc.ne,p.bd,p.cd.ne]] at h
    have := Group.nine C p.iso p.px he; omega
  have m (i) (hi : i ∈ X) : Near M x i ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    exact ⟨⟨(mem_filter.mp (mem_filter.mp m).1).2,(mem_filter.mp m).2⟩,by simpa using n⟩
  by_contra! h
  have adj (i) (hi : i ∈ X) := h i (m i hi).1 (m i hi).2.1 (m i hi).2.2.1
    (m i hi).2.2.2.1 (m i hi).2.2.2.2
  have l : X.card ≤ 1 := card_le_one.mpr fun i hi j hj => p.end_unique
    (m _ hj).1 (m _ hj).2.2.1 (adj _ hj) (m _ hi).1 (m _ hi).2.2.1 (adj _ hi)
  omega

omit p in
private lemma force {x a b c r : M.Vert} (hx : M.IsUnitVert x)
    (hb : Near M x b) (hc : Near M x c) (bc : M.Y.Adj b c)
    (xa : M.Y.Adj x a) (xr : M.Y.Adj x r) (ar : a ≠ r)
    (ba : b ≠ a) (br : b ≠ r) (ca : c ≠ a) (cr : c ≠ r)
    (m : Cut.Marked M {a,r} {x,b}) : False := by
  obtain ⟨U,A,w⟩ := m.squeeze (by simp [ar]) (by simp)
  have xu := w.first hx (by simp [xa.ne,xr.ne]) (by simp)
  have bu := w.next xu hb.2 (by simp [ba,br]) (.inr ⟨hb.1,by simp⟩)
  have cu := w.both xu bu hb.2.ne hc.1 hc.2 bc (by simp [ca,cr])
  have h := card_le_card (insert_subset (w.sub xu) (insert_subset (w.sub bu)
    (singleton_subset_iff.mpr (w.sub cu))))
  exact w.small (card_pair ar).le (by simp) (by simpa [hb.2.ne,hc.2.ne,bc.ne] using h)

omit p in
private lemma force_zero {x a b c r : M.Vert} (hx : M.IsUnitVert x)
    (hb : Near M x b) (hc : Near M x c) (bc : M.Y.Adj b c)
    (xa : M.Y.Adj x a) (xr : M.Y.Adj x r) (ar : a ≠ r)
    (ab : M.Y.Adj a b) (br : b ≠ r) (ca : c ≠ a) (cr : c ≠ r)
    (la : M.load a = 0) (miss : ¬ M.Y.Adj a r) : M.load b = 0 := by
  by_contra hn
  apply force hx hb hc bc xa xr ar ab.ne' br ca cr
  have h : ∀ i ∈ ({x,b} : Finset M.Vert),
      M.Y.Adj a i ∧ Cut.charge M {r} ∅ a < Cut.charge M {r} ∅ i := by
    simp only [Cut.charge,UnitRoot.degIn_sum,sum_singleton]
    simp [miss,la,xa.symm,ab,xr]; omega
  simpa using (Cut.one M r).add (v := a) (by simp [ar]) (by simp)
    (by simp) (by simp [hb.2]) h

private lemma light (he : C.Eligible x) (la : M.load a = 0) :
    M.load b = 0 ∧ M.load c = 0 ∧ M.load d = 0 := by
  obtain ⟨t,ht,ta,tb,tc,td,at'⟩ := p.remote C he
  have bt : ¬ M.Y.Adj b t := fun h =>
    (p.middle.2.2 _ ht.1 ht.2 h).elim ta tc
  have lb := force_zero p.iso.1 p.hb p.hc p.bc p.ha.2 ht.2 ta.symm p.ab tb.symm
    p.ac.symm tc.symm la at'
  have lc := force_zero p.iso.1 p.hc p.hd p.cd p.hb.2 ht.2 tb.symm p.bc tc.symm
    p.bd.symm td.symm lb bt
  refine ⟨lb,lc,?_⟩
  by_contra hd
  have m : Cut.Marked M {c} {d} := by
    simpa [Cut.charge,UnitRoot.degIn_sum] using (Cut.start M).add (F := {d}) (v := c)
      (by simp) (by simp) (by simp) (by simp)
      (by simp [Cut.charge,UnitRoot.degIn_sum,p.cd,lc]; omega)
  have l : ∀ i ∈ ({x,b} : Finset M.Vert),
      M.Y.Adj a i ∧ Cut.charge M {c} {d} a < Cut.charge M {c} {d} i := by
    simp only [Cut.charge,UnitRoot.degIn_sum,sum_singleton]
    simp [p.nac,la,p.ha.2.symm,p.ab,p.hc.2,
      p.hd.2.ne,p.bd,p.bc]
  have g : Cut.Marked M {a,c} {x,b,d} := by
    simpa using m.add (v := a) (by simp [p.ac]) (by simp)
      (by simp [p.hd.2.ne',p.bd.symm]) (by simp [p.hb.2]) l
  obtain ⟨U,A,w⟩ := g.squeeze (by simp [p.ac]) (by simp)
  have xu := w.first p.iso.1 (by simp [p.ha.2.ne,p.hc.2.ne]) (by simp)
  have bu := w.next xu p.hb.2 (by simp [p.ab.ne',p.bc.ne]) (.inr ⟨p.hb.1,by simp⟩)
  have du := w.next xu p.hd.2 (by simp [p.ad.symm,p.cd.ne']) (.inr ⟨p.hd.1,by simp⟩)
  have h := card_le_card (insert_subset (w.sub xu) (insert_subset (w.sub bu)
    (singleton_subset_iff.mpr (w.sub du))))
  exact w.small (card_pair p.ac).le (by simp) (by simpa [p.hb.2.ne,p.hd.2.ne,p.bd] using h)

end Track


namespace Track
variable {x a b c d e v r s t : M.Vert} (p : Track M x a b c d)
include p

private lemma blocked {F : Finset M.Vert} {i j k u : M.Vert} (m : Cut.Marked M F {x,b})
    (n : F.card = 3) (ir : i ∈ F) (jr : j ∈ F) (xi : M.Y.Adj x i) (xj : M.Y.Adj x j)
    (ij : i ≠ j) (miss : ¬ M.Y.Adj i j)
    (charge : 2 ≤ M.load b + degIn M.Y F b)
    (hk : Near M x k) (du : M.IsDoubleVert u) (ku : M.Y.Adj k u)
    (bk : M.Y.Adj b k) (ub : u ≠ b) (ux : u ≠ x)
    (flank : (M.Y.Adj x u ∧ ¬ M.Y.Adj b u) ∨ (M.Y.Adj b u ∧ ¬ M.Y.Adj x u))
    (dis : ∀ w ∈ ({x,b,k,u} : Finset M.Vert), w ∉ F) : False := by
  classical
  obtain ⟨U,A,w⟩ := m.squeeze n.le (card_pos.mp (by omega))
  have xu := w.first p.iso.1 (dis _ (by simp)) (by simp)
  have bu := w.next xu p.hb.2 (dis _ (by simp)) (.inr ⟨p.hb.1,by simp⟩)
  have kk := w.both xu bu p.hb.2.ne hk.1 hk.2 bk (dis _ (by simp))
  have uu : u ∈ U := by
    rcases flank with h|h
    · exact w.both xu kk hk.2.ne du h.1 ku (dis _ (by simp))
    exact w.both bu kk bk.ne du h.1 ku (dis _ (by simp))
  have cnt := card_le_card (insert_subset (w.sub xu) (insert_subset (w.sub bu)
    (insert_subset (w.sub kk) (singleton_subset_iff.mpr (w.sub uu)))))
  have low : 4 ≤ A.card := by simpa [p.hb.2.ne,hk.2.ne,ux.symm,bk.ne,ub.symm,ku.ne] using cnt
  have bd := w.bound
  rw [← Nat.cast_sum,n] at bd
  have le : F ⊆ univ \ A := subset_sdiff.mpr ⟨subset_univ _,w.dis.symm⟩
  have sub : degIn M.Y F b ≤ degIn M.Y (univ \ A) b := by
    rw [Fourteen.degIn_card,Fourteen.degIn_card]
    exact card_le_card (filter_subset_filter _ le)
  obtain ⟨_,d,cl⟩ := Cut.tight p.iso xi xj ij miss
    (fun h => disjoint_left.mp w.dis h ir) (fun h => disjoint_left.mp w.dis h jr)
    p.hb.2 hk.2 p.hb.1 hk.1 bk (w.sub xu) (w.sub bu) (w.sub kk) low (by omega)
    (by omega) (K := {a,b,c}) (by simp [p.ab.ne,p.ac,p.bc.ne]) (by simp) (by
      intro z _ dz xz bz
      rcases p.middle.2.2 _ dz xz bz with rfl|rfl <;> simp)
  rcases flank with h|h
  · exact h.2 (cl (mem_erase.mpr ⟨p.hb.2.ne',w.sub bu⟩) (mem_erase.mpr ⟨ux,w.sub uu⟩) ub.symm)
  have := d u (w.sub uu) ux
  simp [show M.demand u = 2 from du,mt Adj.symm h.2] at this

omit p in
private lemma mark_three {x a b s t : M.Vert}
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b) (xt : M.Y.Adj x t)
    (ab : M.Y.Adj a b) (bs : M.Y.Adj b s)
    (at' : a ≠ t) (as' : a ≠ s) (ts : t ≠ s)
    (mt' : ¬ M.Y.Adj a t) (ms : ¬ M.Y.Adj a s) (la : M.load a = 0) :
    Cut.Marked M {a,t,s} {x,b} := by
  have l : ∀ i ∈ ({x,b} : Finset M.Vert),
      M.Y.Adj a i ∧ Cut.charge M {t,s} ∅ a < Cut.charge M {t,s} ∅ i := by
    simp [Cut.charge,UnitRoot.degIn_sum,sum_pair ts,mt',ms,la,xa.symm,ab,xt,bs]
  simpa using (Cut.two M ts).add (v := a) (by simp [at',as']) (by simp [ts])
    (by simp) (by simp [xb]) l

private lemma contact (he : C.Eligible x) (la : M.load a = 0)
    (bs : M.Y.Adj b s) (sx : s ≠ x) (sa : s ≠ a) (sc : s ≠ c) : M.Y.Adj a s := by
  classical
  by_contra h
  have sd : s ≠ d := fun e => p.nbd (e ▸ bs)
  obtain ⟨t,ht,ta,tb,tc,td,at'⟩ := p.remote C he
  have ts : t ≠ s := fun e => (p.middle.2.2 _ ht.1 ht.2 (e.symm ▸ bs)).elim ta tc
  have m := mark_three p.ha.2 p.hb.2 ht.2 p.ab bs ta.symm sa.symm ts at' h la
  exact p.blocked m (by simp [ta.symm,sa.symm,ts]) (by simp) (by simp) p.ha.2 ht.2
    ta.symm at' (Nat.le_add_left_of_le (Cut.degree_two (by simp) (by simp) sa.symm
      p.ab.symm bs)) p.hc p.hd.1 p.cd p.bc p.bd.symm p.hd.2.ne'
    (.inl ⟨p.hd.2,p.nbd⟩) (by
      simp [p.ha.2.ne,ht.2.ne,sx.symm,p.ab.ne',tb.symm,bs.ne,p.ac.symm,tc.symm,
        sc.symm,p.ad.symm,td.symm,sd.symm])

private lemma omit_double (he : C.Eligible x) (la : M.load a = 0)
    (bs : M.Y.Adj b s) (sx : s ≠ x) (sa : s ≠ a) (sc : s ≠ c) (ds : M.IsDoubleVert s) :
    ¬ M.Y.Adj c s := by
  intro cs
  have as' := p.contact C he la bs sx sa sc
  have lc := (p.light C he la).2.1
  have m := Cut.special p.ac p.nac (F := {x,b}) (by simp [p.hb.2])
    (by simp [p.ha.2,p.hc.2,p.ab.symm,p.bc]) (by simp [sx,bs.ne'])
    as'.symm cs.symm (.inr ⟨la,lc⟩)
  obtain ⟨U,A,w⟩ := m.squeeze (by simp [p.ac]) (by simp)
  have xu := w.first p.iso.1 (by simp [p.ha.2.ne,p.hc.2.ne]) (by simp)
  have bu := w.next xu p.hb.2 (by simp [p.ab.ne',p.bc.ne]) (.inr ⟨p.hb.1,by simp⟩)
  have su := w.next bu bs (by simp [sa,sc]) (.inr ⟨ds,by simp⟩)
  have h := card_le_card (insert_subset (w.sub xu) (insert_subset (w.sub bu)
    (singleton_subset_iff.mpr (w.sub su))))
  exact w.small (card_pair p.ac).le (by simp) (by simpa [p.hb.2.ne,sx.symm,bs.ne] using h)

private lemma unique (he : C.Eligible x) (la : M.load a = 0)
    (bs : M.Y.Adj b s) (sx : s ≠ x) (sa : s ≠ a) (sc : s ≠ c) (ds : M.IsDoubleVert s)
    (bv : M.Y.Adj b v) (vx : v ≠ x) (va : v ≠ a) (vc : v ≠ c) (dv : M.IsDoubleVert v) : v = s := by
  classical
  by_contra vs
  have cs := p.omit_double C he la bs sx sa sc ds
  have av := p.contact C he la bv vx va vc
  have lc := (p.light C he la).2.1
  obtain ⟨t,ht,td,tc,tb,ta,_⟩ := p.flip.remote C he
  have ct : ¬ M.Y.Adj c t := fun h => (p.flip.middle.2.2 _ ht.1 ht.2 h).elim td tb
  have ts : t ≠ s := fun e => (p.middle.2.2 _ ht.1 ht.2 (e.symm ▸ bs)).elim ta tc
  have xv : ¬ M.Y.Adj x v := fun h => (p.middle.2.2 v dv h bv).elim va vc
  have vt : v ≠ t := fun e => xv (e.symm ▸ ht.2)
  have m := mark_three p.hc.2 p.hb.2 ht.2 p.bc.symm bs tc.symm sc.symm ts ct cs lc
  exact p.blocked m (by simp [tc.symm,sc.symm,ts]) (by simp) (by simp) p.hc.2 ht.2
    tc.symm ct (Nat.le_add_left_of_le (Cut.degree_two (by simp) (by simp) sc.symm
      p.bc bs)) p.ha dv av p.ab.symm bv.ne' vx (.inr ⟨bv,xv⟩) (by
      simp [p.hc.2.ne,ht.2.ne,sx.symm,p.bc.ne,tb.symm,bs.ne,p.ac,ta.symm,sa.symm,
        vc,vt,vs])

end Track


namespace Track
variable {x a b c d z : M.Vert} (p : Track M x a b c d)
include p

private lemma many (he : C.Eligible x) (la : M.load a = 0) :
    8 ≤ (M.centers.filter fun z => M.Y.Adj a z ∧ M.Y.Adj b z).card := by
  classical
  let J := M.Y.neighborFinset b \ {x,a,c}
  let Q := M.centers.filter fun z => M.Y.Adj a z ∧ M.Y.Adj b z
  have spec (i) (hi : i ∈ J \ Q) :
      M.Y.Adj b i ∧ i ≠ x ∧ i ≠ a ∧ i ≠ c ∧ M.IsDoubleVert i := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    obtain ⟨e,h⟩ := mem_sdiff.mp m
    rw [mem_neighborFinset] at e
    simp only [mem_insert,mem_singleton,not_or] at h
    have nt : ¬ M.IsCenterVert i := fun t => n (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,t⟩,p.contact C he la e h.1 h.2.1 h.2.2,e⟩)
    have lo := (((loaded_minimum_properties _ M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i).1
    have u : M.demand i ≠ 1 := fun h' => h.1 (p.private_mid h' e.symm)
    unfold LoadedMinFailure.IsCenterVert at nt
    exact ⟨e,h.1,h.2.1,h.2.2,show M.demand i = 2 by omega⟩
  have le : (J \ Q).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨bi,ix,ia,ic,di⟩ := spec i hi
    obtain ⟨bj,jx,ja,jc,dj⟩ := spec j hj
    exact p.unique C he la bj jx ja jc dj bi ix ia ic di
  have h : J.card ≤ (J \ Q).card + Q.card := card_le_card_sdiff_add_card
  have n : (M.Y.neighborFinset b).card ≤ J.card + ({x,a,c} : Finset M.Vert).card :=
    card_le_card_sdiff_add_card
  rw [show ({x,a,c} : Finset M.Vert).card = 3 by simp [p.ha.2.ne,p.hc.2.ne,p.ac]] at n
  have hd := p.hb.1
  change (deg M.Y b : ℤ) + M.load b - 10 = 2 at hd
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at hd
  have := (p.light C he la).1
  change 8 ≤ Q.card
  omega

private lemma covered (he : C.Eligible x) (la : M.load a = 0) : PathData M x := by
  have nad := p.no_end C he
  refine ⟨a,b,c,d,⟨by simp [p.ab.ne,p.ac,p.ad,p.bc.ne,p.bd,p.cd.ne],?_⟩,?_,p.many C he la,?_⟩
  · change ∀ i j : Fin 4, _
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p.ab,p.bc,p.cd,p.ab.symm,p.bc.symm,p.cd.symm,
      p.nac,p.nbd,nad,mt Adj.symm p.nac,mt Adj.symm p.nbd,mt Adj.symm nad]
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨p.ha.1,fun u hu => ⟨fun h => p.flip.private_end C he hu h.symm,by
        rintro rfl; exact p.ha.2.symm⟩⟩
    · exact ⟨p.hb.1,fun u hu => ⟨fun h => p.private_mid hu h.symm,by
        rintro rfl; exact p.hb.2.symm⟩⟩
    · exact ⟨p.hc.1,fun u hu => ⟨fun h => p.flip.private_mid hu h.symm,by
        rintro rfl; exact p.hc.2.symm⟩⟩
    exact ⟨p.hd.1,fun u hu => ⟨fun h => p.private_end C he hu h.symm,by
      rintro rfl; exact p.hd.2.symm⟩⟩
  simpa only [and_comm] using p.flip.many C he (p.light C he la).2.2

private lemma loads (he : C.Eligible x) (bad : ¬ PathData M x) :
    M.load a = 1 ∧ M.load b = 0 ∧ M.load c = 0 ∧ M.load d = 1 := by
  have na : M.load a ≠ 0 := fun e => bad (p.covered C he e)
  have nd : M.load d ≠ 0 := fun e => bad (p.flip.covered C he e)
  have := p.middle.1
  have := p.flip.middle.1
  omega

private lemma big (he : C.Eligible x) (bad : ¬ PathData M x) : 13 ≤ M.verts.card := by
  classical
  have n := p.hb.1
  change (deg M.Y b : ℤ) + M.load b - 10 = 2 at n
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at n
  have := (p.loads C he bad).2.1
  have le := M.Y.degree_lt_card_verts b
  rw [UnitRoot.size_eq] at le
  omega

private lemma no_middle (he : C.Eligible x) (bad : ¬ PathData M x)
    (hz : M.IsCenterVert z) (xz : M.Y.Adj x z) (bz : M.Y.Adj b z) : False := by
  classical
  have nz (i) (h : Near M x i) : i ≠ z := fun e => by
    have d := h.1
    rw [e] at d
    unfold LoadedMinFailure.IsDoubleVert at d
    unfold LoadedMinFailure.IsCenterVert at hz; omega
  have az : M.Y.Adj a z := by
    by_contra h
    exact ((common_bound p.iso.1 p.hb.1 p.hb.2 p.ha.2 xz p.ab.symm bz (nz _ p.ha) h).2.2
      c p.hc.1 p.hc.2 p.bc).elim p.ac.symm (nz _ p.hc)
  have cz : M.Y.Adj c z := by
    by_contra h
    exact ((common_bound p.iso.1 p.hb.1 p.hb.2 p.hc.2 xz p.bc bz (nz _ p.hc) h).2.2
      a p.ha.1 p.ha.2 p.ab.symm).elim p.ac (nz _ p.ha)
  have m := Cut.special p.ac p.nac (F := {x,b}) (by simp [p.hb.2])
    (by simp [p.ha.2,p.hc.2,p.ab.symm,p.bc]) (by simp [xz.ne',bz.ne'])
    az.symm cz.symm (.inl (by simp [xz.symm,bz.symm,p.hb.2]))
  obtain ⟨R,n,hh,_⟩ := Cut.pair_release m p.ac p.iso.1 p.hb.1 p.hb.2
    (by simp [p.ha.2.ne,p.hc.2.ne]) (by simp [p.ab.ne',p.bc.ne]) (by simp) (by simp)
  have := p.big C he bad
  have lo := Fourteen.floor12 R (U := univ) (by rw [Fourteen.size]; omega)
  rw [Fourteen.total] at lo
  have h : 1 ≤ (({z,x,b} : Finset M.Vert) \ ({x,b} ∪ {a,c})).card :=
    card_pos.mpr ⟨z,by simp [xz.ne',bz.ne',(nz _ p.ha).symm,(nz _ p.hc).symm]⟩
  have := (p.loads C he bad).1; omega

end Track


namespace Track
variable {x a b c d z : M.Vert} (p : Track M x a b c d)
include p

private lemma no_center (he : C.Eligible x) (bad : ¬ PathData M x)
    (hz : M.IsCenterVert z) (xz : M.Y.Adj x z) (dz : M.Y.Adj d z) : False := by
  classical
  obtain ⟨la,lb,lc,ld⟩ := p.loads C he bad
  have bz : ¬ M.Y.Adj b z := p.no_middle C he bad hz xz
  have cz : ¬ M.Y.Adj c z := p.flip.no_middle C he bad hz xz
  have nz (i) (h : Near M x i) : i ≠ z := fun e => by
    have h' := h.1
    rw [e] at h'
    unfold LoadedMinFailure.IsDoubleVert at h'
    unfold LoadedMinFailure.IsCenterVert at hz; omega
  have big := p.big C he bad
  by_cases lz : M.load z = 0
  · obtain ⟨r,s,dr,ds,xr,xs,hr,hs,rs,miss⟩ := Group.marks C he p.iso p.px {a,b,c,d}
      (by simp [p.ab.ne,p.ac,p.ad,p.bc.ne,p.bd,p.cd.ne])
    simp only [mem_insert,mem_singleton,not_or] at hr hs
    obtain ⟨ra,rb,rc,rd⟩ := hr
    obtain ⟨sa,sb,sc,sd⟩ := hs
    have rz := nz r ⟨dr,xr⟩
    have sz := nz s ⟨ds,xs⟩
    have bound : M.load r + M.load s ≤ 6 := by
      obtain ⟨R,mem,h,_⟩ := Deletion.plain M p.iso xr xs rs miss
      have size : R.fVerts = univ \ {x,r,s} := by ext; simp [mem]
      have lo := Fourteen.floor12 R (U := univ) (by
        rw [Fourteen.size,size,card_sdiff_of_subset (subset_univ _),card_univ,UnitRoot.size_eq,
          show ({x,r,s} : Finset M.Vert).card = 3 by simp [xr.ne,xs.ne,rs]]; omega)
      rw [Fourteen.total] at lo; omega
    have m : Cut.Marked M {z} {d} := by
      simpa using (Cut.start M).add (F := {d}) (v := z)
        (by simp) (by simp) (by simp) (by simp) (by simp [Cut.charge,UnitRoot.degIn_sum,dz.symm,lz,ld])
    have g : Cut.Marked M {r,s,z} {x,d} := by
      simpa using Cut.merge m (by simp) (by simp [rz]) (by simp [sz]) rs miss (F := {x})
        (by simp) (by simp [xr,xs]) (by simp [p.hd.2.ne]) (by
          simp only [Cut.charge,UnitRoot.degIn_sum,sum_singleton]; split_ifs <;> omega)
    obtain ⟨U,A,w⟩ := g.squeeze (by simp [rs,rz,sz]) (by simp)
    have xu := w.first p.iso.1 (by simp [xr.ne,xs.ne,xz.ne]) (by simp)
    have du := w.next xu p.hd.2 (by simp [Ne.symm rd,Ne.symm sd,dz.ne]) (.inr ⟨p.hd.1,by simp⟩)
    have cu := w.both xu du p.hd.2.ne p.hc.1 p.hc.2 p.cd.symm
      (by simp [Ne.symm rc,Ne.symm sc,(nz _ p.hc)])
    have bu := w.both xu cu p.hc.2.ne p.hb.1 p.hb.2 p.bc.symm
      (by simp [Ne.symm rb,Ne.symm sb,(nz _ p.hb)])
    have cnt := card_le_card (insert_subset (w.sub xu) (insert_subset (w.sub du)
      (insert_subset (w.sub cu) (singleton_subset_iff.mpr (w.sub bu)))))
    have low : 4 ≤ A.card := by
      simpa [p.hd.2.ne,p.hc.2.ne,p.hb.2.ne,p.cd.ne',p.bd.symm,p.bc.ne'] using cnt
    have bd := w.bound
    rw [← Nat.cast_sum,show ({r,s,z} : Finset M.Vert).card = 3 by simp [rs,rz,sz]] at bd
    have rn (i) (hi : i ∈ ({r,s,z} : Finset M.Vert)) : i ∉ A :=
      fun h => disjoint_left.mp w.dis h hi
    let K := M.doubles.filter fun i => M.Y.Adj x i ∧ M.Y.Adj d i
    have lk : K.card ≤ 2 := by
      have hk : (K.erase c).card ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨ni,hi⟩ := mem_erase.mp hi
        obtain ⟨nj,hj⟩ := mem_erase.mp hj
        obtain ⟨di,xi,di'⟩ := mem_filter.mp hi
        obtain ⟨dj,xj,dj'⟩ := mem_filter.mp hj
        exact p.flip.end_unique ⟨(mem_filter.mp dj).2,xj⟩ nj dj'
          ⟨(mem_filter.mp di).2,xi⟩ ni di'
      have := card_erase_add_one (show c ∈ K from mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,p.hc.1⟩,p.hc.2,p.cd.symm⟩)
      omega
    have ch := Cut.degree_one (U := univ \ A) (mem_sdiff.mpr ⟨mem_univ _,rn _ (by simp)⟩) dz
    obtain ⟨_,_,cl⟩ := Cut.tight p.iso xr xs rs miss (rn _ (by simp)) (rn _ (by simp))
      p.hd.2 p.hc.2 p.hd.1 p.hc.1 p.cd.symm (w.sub xu) (w.sub du) (w.sub cu)
      low (by omega) (by omega) (K := insert d K)
      ((card_insert_le _ _).trans (by omega)) (mem_insert_self _ _)
      (fun i _ h xi di => mem_insert_of_mem (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h⟩,xi,di⟩))
    exact p.nbd (cl (mem_erase.mpr ⟨p.hb.2.ne',w.sub bu⟩)
      (mem_erase.mpr ⟨p.hd.2.ne',w.sub du⟩) p.bd)
  have m : Cut.Marked M {b,z} {x,a} := by
    have h : ∀ i ∈ ({x,a} : Finset M.Vert),
        M.Y.Adj b i ∧ Cut.charge M {z} ∅ b < Cut.charge M {z} ∅ i := by
      simp only [Cut.charge,UnitRoot.degIn_sum,sum_singleton]
      simp [bz,lb,la,p.hb.2.symm,p.ab.symm,xz]
    simpa using (Cut.one M z).add (v := b) (by simp [nz _ p.hb]) (by simp)
      (by simp) (by simp [p.ha.2]) h
  obtain ⟨R,n,h,mem,hq,hd⟩ := Cut.pair_release m (nz _ p.hb) p.iso.1 p.ha.1 p.ha.2
    (by simp [p.hb.2.ne,xz.ne]) (by simp [p.ab.ne,nz _ p.ha]) (by simp) (by simp)
  let D : R.FVert := ⟨d,(mem _).mpr ⟨p.hd.2.ne',p.ad.symm,p.bd.symm,dz.ne⟩⟩
  let E : R.FVert := ⟨c,(mem _).mpr ⟨p.hc.2.ne',p.ac.symm,p.bc.ne',nz _ p.hc⟩⟩
  have u (i : R.FVert) (hi : Near M x i.val) (na : ¬ M.Y.Adj a i.val) : R.IsCUnit i := by
    have ni := (mem _).mp i.property
    unfold ProperChargedRestriction.IsCUnit
    rw [hd,UnitRoot.degIn_sum,sum_pair p.ha.2.ne]
    simp [ni.1,ni.2.1,hi.2.symm,mt Adj.symm na,show M.demand i.val = 2 from hi.1]
  have lo := Fourteen.floor12 R (U := univ) (by rw [Fourteen.size]; omega)
  rw [Fourteen.total] at lo
  have light := (((excess_thirteen_no_unit_k8_and_edge_charge M R (by omega) (by omega)).2
    (by omega)).1 D E (u D p.hd (p.no_end C he)) (u E p.hc p.nac) p.cd.symm).1
  rw [hq] at light
  simp [D,Cut.charge,UnitRoot.degIn_sum,sum_pair (nz _ p.hb),p.hd.2.ne',p.ad.symm,ld,dz] at light

end Track


private structure Cold (C : TwoLayerCompletion M) (x : M.Vert) : Prop where
  he : C.Eligible x
  hx : M.IsIsolatedUnit x
  px : M.load x = 0
  path : ¬ PathData M x
  tri : ¬ TriangleData M x

namespace Cold
variable {C : TwoLayerCompletion M} {x a b c d e v : M.Vert} (h : C.Cold x)
include h

private lemma no_track (p : Track M x a b c d) : False := by
  classical
  have outside {a b c d} (p : Track M x a b c d) (v) (av : (C.linksAt x).Adj a v) :
      v = b := by
    obtain ⟨_,xv,e⟩ := C.rim_adj av
    rcases Group.types h.hx xv with dv|z
    · by_contra vb
      have vc : v ≠ c := fun k => p.nac (k ▸ e)
      have vd : v ≠ d := fun k => p.no_end C h.he (k ▸ e)
      have bv : ¬ M.Y.Adj b v := fun k => (p.middle.2.2 _ dv xv k).elim e.ne' vc
      have q : Track M x v a b c := ⟨h.hx,h.px,⟨dv,xv⟩,p.ha,p.hb,p.hc,e.symm,p.ab,p.bc,
        vb,p.ac,vc,mt Adj.symm bv,p.nac⟩
      have := (q.loads C h.he h.path).2.1
      have := (p.loads C h.he h.path).1; omega
    exact (p.flip.no_center C h.he h.path z xv e).elim
  obtain ⟨u,w,t,_⟩ := C.tips h.he h.hx
  have ends {a b c d} (p : Track M x a b c d) : a = u ∨ a = w := by
    by_contra! n
    have hd := t.degree _ p.ha.2
    simp only [n.1,n.2,ite_false,add_zero] at hd
    obtain ⟨v,av,ne⟩ := C.rim_other (b := b) hd.ge
    exact ne (outside p v av)
  have clash (ha : M.IsDoubleVert u) (hb : M.IsDoubleVert w) (e : a = u ∨ a = w) : False := by
    obtain ⟨_,i,hi,ui,wi,ix⟩ := t.shared ha hb
    exact ix (p.flip.private_end C h.he hi (Adj.symm (e.elim
      (fun e => e.symm ▸ ui) (fun e => e.symm ▸ wi))))
  have ea := ends p
  have ed := ends p.flip
  have ad := p.ad
  have da := p.ha.1
  have dd := p.hd.1
  apply clash _ _ ea <;> grind

private lemma whole (w : DoubleWedge M x a b c) : Group.Whole M x {a,b,c} := by
  by_cases bc : M.Y.Adj b c
  · exact Group.triangle_whole C h.he h.hx h.px w bc
  obtain ⟨xa,xb,xc,da,db,dc,ab,ac,ne⟩ := w
  have mid := (common_bound h.hx.1 da xa xb xc ab ac ne bc).2.2
  intro i m j dj xj ij
  by_contra n
  simp only [mem_insert,mem_singleton,not_or] at n
  have aj : ¬ M.Y.Adj a j := fun e => (mid j dj xj e).elim n.2.1 n.2.2
  simp only [mem_insert,mem_singleton] at m
  rcases m with eq|eq|eq <;> subst i
  · exact aj ij
  · exact h.no_track (a := c) (b := a) (c := b) (d := j) ⟨h.hx,h.px,⟨dc,xc⟩,⟨da,xa⟩,
      ⟨db,xb⟩,⟨dj,xj⟩,ac.symm,ab,ij,ne.symm,Ne.symm n.1,Ne.symm n.2.2,mt Adj.symm bc,aj⟩
  exact h.no_track (a := b) (b := a) (c := c) (d := j) ⟨h.hx,h.px,⟨db,xb⟩,⟨da,xa⟩,
      ⟨dc,xc⟩,⟨dj,xj⟩,ab.symm,ac,ij,ne,Ne.symm n.1,Ne.symm n.2.1,bc,aj⟩

private lemma load_size {i} (di : M.IsDoubleVert i) (xi : M.Y.Adj x i) :
    19 ≤ M.verts.card + M.load i := by
  classical
  let X := M.Y.neighborFinset x
  let Y := M.Y.neighborFinset i
  have le : (X ∩ Y).card ≤ 4 := by
    let W := (X ∩ Y).filter M.IsDoubleVert
    have small : W.card ≤ 2 := by
      by_contra! bad
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < W.card by omega)
      obtain ⟨u,hu,uv⟩ := exists_mem_ne (show 1 < W.card by omega) v
      have info (j) (m : j ∈ W) : M.Y.Adj x j ∧ M.Y.Adj i j ∧ M.IsDoubleVert j := by
        simpa [W,X,Y,and_assoc] using m
      have w : DoubleWedge M x i u v :=
        ⟨xi,(info u hu).1,(info v hv).1,di,(info u hu).2.2,
          (info v hv).2.2,(info u hu).2.1,(info v hv).2.1,uv⟩
      have sub : W ⊆ {u,v} := by
        intro j hj
        obtain ⟨xj,ij,dj⟩ := info j hj
        have := h.whole w i (by simp) j dj xj ij
        simpa [ij.ne'] using this
      have := card_le_card sub
      rw [card_pair uv] at this; omega
    have sub : X ∩ Y ⊆ W ∪ M.centers.filter (M.Y.Adj x) := by
      intro v hv
      have xv := (mem_neighborFinset _ _ _).mp (mem_inter.mp hv).1
      rcases Group.types h.hx xv with d|z
      · exact mem_union_left _ (mem_filter.mpr ⟨hv,d⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,z⟩,xv⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := h.he.2.2.2.2; omega
  have l := card_le_univ (X ∪ Y)
  rw [UnitRoot.size_eq] at l
  have union := card_union_add_card_inter X Y
  have dx := UnitRoot.unit_deg M h.hx.1
  rw [h.px] at dx
  have dy := di
  change (deg M.Y i : ℤ) + M.load i - 10 = 2 at dy
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at dy
  have := UnitRoot.five M i
  unfold X Y at *
  omega


private lemma size : 14 ≤ M.verts.card := by
  classical
  have n := Group.nine C h.hx h.px h.he
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (M.doubles.filter (M.Y.Adj x)).card by omega)
  obtain ⟨di,xi⟩ := mem_filter.mp hi
  have := h.load_size (mem_filter.mp di).2 xi
  have := UnitRoot.five M i; omega

private lemma three_shared (w : DoubleWedge M x a b c) (bc : M.Y.Adj b c)
    (uv : M.IsUnitVert v) (vx : v ≠ x)
    (va : M.Y.Adj v a) (vb : M.Y.Adj v b) (vc : M.Y.Adj v c) : False := by
  classical
  obtain ⟨xa,xb,xc,da,db,dc,ab,ac,ne⟩ := w
  have pa := diamond_high h.hx uv da db vx.symm xa xb va vb ab
  have pb := diamond_high h.hx uv db da vx.symm xb xa vb va ab.symm
  have pc := diamond_high h.hx uv dc da vx.symm xc xa vc va ac.symm
  let K : Finset M.Vert := {a,b,c}
  have nk : K.card = 3 := by simp [K,ab.ne,ac.ne,ne]
  have ck : M.Y.IsClique (K : Set M.Vert) := by
    simp [K,isClique_insert,ab,ac,bc]
  have m : Cut.Marked M {x} K := by
    simpa using (Cut.start M).add (v := x) (F := K) (by simp) (by simp) (by simp)
      ck (by simp [K,Cut.charge,UnitRoot.degIn_sum,xa,xb,xc,h.px]; omega)
  obtain ⟨R,hv,hh,hq,hd⟩ := Cut.single_set m (by
    simp [K,da,db,dc,xa.symm,xb.symm,xc.symm])
  have l : M.load a ≤ 2 := by
    by_contra! bad
    have n : 11 ≤ (univ : Finset R.FVert).card := by
      rw [Fourteen.size,show R.fVerts = univ.erase x by ext; simp [hv],
        card_erase_of_mem (mem_univ _),card_univ,UnitRoot.size_eq]
      have := h.size; omega
    let A : R.FVert := ⟨a,(hv _).mpr xa.ne'⟩
    let B : R.FVert := ⟨b,(hv _).mpr xb.ne'⟩
    have q (i) : Fourteen.q R univ i = R.charge i := by
      rw [Fourteen.q,Fourteen.degIn_univ]; omega
    have sm : Fourteen.Small R univ := by
      refine ⟨by rw [Fourteen.total]; omega,fun i _ => ?_⟩
      rw [q,hq,UnitRoot.degIn_sum,sum_singleton]
      have := UnitRoot.five M i.val; split_ifs <;> omega
    have cu (i : R.FVert) (d : M.IsDoubleVert i.val) (ik : i.val ∈ K) : R.IsCUnit i := by
      unfold ProperChargedRestriction.IsCUnit
      rw [hd,show M.demand i.val = 2 from d,ite_eq_left ik]; decide
    have ch : 3 ≤ Fourteen.q R univ A := by
      rw [q,hq,UnitRoot.degIn_sum,sum_singleton]
      simp [A,K,xa.symm]; omega
    have := (Fourteen.heavy_side R (by omega : 9 ≤ (univ : Finset R.FVert).card) sm
      (mem_univ _) (mem_univ _) (cu A da (by simp [A,K])) (cu B db (by simp [B,K])) ab ch).2.1
    omega
  let T := M.Y.neighborFinset a \ {x,v}
  have both {i} (hi : i ∈ T) : M.Y.Adj a i ∧ i ≠ x ∧ i ≠ v := by simpa [T] using hi
  have cl : M.Y.IsClique (T : Set M.Vert) := by
    intro i hi j hj ij
    obtain ⟨ai,ix,iv⟩ := both hi
    obtain ⟨aj,jx,jv⟩ := both hj
    by_cases p : i ≠ b ∧ j ≠ b
    · exact Short.short_clique M {x,v,a,b} (by simp [vx.symm,xa.ne,xb.ne,va.ne,vb.ne,ab.ne])
        (by simp) (by simp [ix,iv,ai.ne',p.1]) (by simp [jx,jv,aj.ne',p.2]) ij ai aj
        (Short.diamond M h.hx.1 uv da db vx.symm (h.hx.2 _ uv) xa xb va vb ab)
    by_cases r : i ≠ c ∧ j ≠ c
    · exact Short.short_clique M {x,v,a,c} (by simp [vx.symm,xa.ne,xc.ne,va.ne,vc.ne,ac.ne])
        (by simp) (by simp [ix,iv,ai.ne',r.1]) (by simp [jx,jv,aj.ne',r.2]) ij ai aj
        (Short.diamond M h.hx.1 uv da dc vx.symm (h.hx.2 _ uv) xa xc va vc ac)
    have := bc.symm
    grind
  have bound := UnitRoot.clique_bound M (insert a T) (by
    rw [coe_insert,isClique_insert]
    exact ⟨cl,fun i hi _ => (both hi).1⟩)
  rw [card_insert_of_notMem (by simp [T])] at bound
  have sub : M.Y.neighborFinset a ⊆ T ∪ {x,v} := by
    intro i hi; simp only [T,mem_union,mem_sdiff]; tauto
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_pair vx.symm] at le
  change (deg M.Y a : ℤ) + M.load a - 10 = 2 at da
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
    ← card_neighborFinset_eq_degree] at da
  omega


private lemma lift (S : Finset M.Vert) (hs : S.card ≤ 5)
    (good : ∀ i ∈ S, Near M x i ∨ (M.IsUnitVert i ∧ i ≠ x)) :
    ∃ (R : ProperChargedRestriction M) (f : M.Vert → R.FVert), R.H ≤ 18 ∧
      ∀ i ∈ S, (f i).val = i ∧ R.IsCUnit (f i) := by
  classical
  obtain ⟨r,t,_,_,xr,xt,rs,ts,ne,hn⟩ := Group.marks C h.he h.hx h.px S hs
  obtain ⟨R,hv,hh,_,hd⟩ := Deletion.plain M h.hx xr xt ne hn
  have e : R.fVerts = univ \ {x,r,t} := by ext; simp [hv]
  have pos : 0 < R.fVerts.card := by
    rw [e,card_sdiff_of_subset (subset_univ _),card_univ,UnitRoot.size_eq]
    have := h.size; simp [xr.ne,xt.ne,ne]; omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  let f := fun i => if m : i ∈ R.fVerts then (⟨i,m⟩ : R.FVert) else ⟨y,hy⟩
  refine ⟨R,f,by omega,fun i m => ?_⟩
  have k := good i m
  have ix : i ≠ x := k.elim (fun a => a.2.ne') And.right
  have fi : (f i).val = i := by
    have a := (hv i).mpr ⟨ix,fun e => rs (e ▸ m),fun e => ts (e ▸ m)⟩
    simp [f,a]
  refine ⟨fi,?_⟩
  unfold ProperChargedRestriction.IsCUnit
  rw [hd,fi]
  rcases k with ⟨d,z⟩|⟨u,_⟩
  · simp [show M.demand i = 2 from d,z.symm]
  simp [show M.demand i = 1 from u,mt Adj.symm (h.hx.2 _ u)]

private lemma close (w : DoubleWedge M x a b c) (uv : M.IsUnitVert v) (vx : v ≠ x)
    (vb : M.Y.Adj v b) (vc : M.Y.Adj v c) : M.Y.Adj v a ∧ M.Y.Adj b c := by
  classical
  obtain ⟨xa,xb,xc,da,db,dc,ab,ac,ne⟩ := w
  let S : Finset M.Vert := {v,a,b,c}
  have va : v ≠ a := fun e => nonunit da (e ▸ uv)
  obtain ⟨R,f,_,g⟩ := h.lift S (by simp [S,va,vb.ne,vc.ne,ab.ne,ac.ne,ne])
    (by simp [S,Near,uv,vx,xa,xb,xc,da,db,dc])
  obtain ⟨fa,ua⟩ := g a (by simp [S])
  obtain ⟨fb,ub⟩ := g b (by simp [S])
  obtain ⟨fc,uc⟩ := g c (by simp [S])
  obtain ⟨fv,uy⟩ := g v (by simp [S])
  have n : f v ≠ f a := fun e => va (fv.symm.trans ((congrArg Subtype.val e).trans fa))
  have n' : f b ≠ f c := fun e => ne (fb.symm.trans ((congrArg Subtype.val e).trans fc))
  have p : R.F.Adj (f a) (f b) := show M.Y.Adj (f a).val (f b).val by rwa [fa,fb]
  have q : R.F.Adj (f a) (f c) := show M.Y.Adj (f a).val (f c).val by rwa [fa,fc]
  have r : R.F.Adj (f v) (f b) := show M.Y.Adj (f v).val (f b).val by rwa [fv,fb]
  have s : R.F.Adj (f v) (f c) := show M.Y.Adj (f v).val (f c).val by rwa [fv,fc]
  rw [← fv,← fa,← fb,← fc]
  exact ⟨Fourteen.square R uy ua ub uc n n' r s p q,
    Fourteen.square R ub uc uy ua n' n r.symm p.symm s.symm q.symm⟩

private lemma no_two (w : DoubleWedge M x a b c) (uv : M.IsUnitVert v) (vx : v ≠ x)
    (va : M.Y.Adj v a) (vb : M.Y.Adj v b) : False := by
  have w' := w
  obtain ⟨xa,xb,xc,da,db,dc,ab,ac,ne⟩ := w
  have := diamond_high h.hx uv db da vx.symm xb xa vb va ab.symm
  by_cases bc : M.Y.Adj b c
  · have vc := (h.close (a := c) (b := a) (c := b)
      ⟨xc,xa,xb,dc,da,db,ac.symm,bc.symm,ab.ne⟩ uv vx va vb).1
    exact h.three_shared w' bc uv vx va vb vc
  have := (common_bound h.hx.1 da xa xb xc ab ac ne bc).1
  omega



omit h in
private def Trio (M : LoadedMinFailure D) (x : M.Vert) (K : Finset M.Vert) :=
  ∃ a b c, DoubleWedge M x a b c ∧ K = {a,b,c}

variable {K L : Finset M.Vert}
omit h in
private lemma Trio.card (g : Trio M x K) : K.card = 3 := by
  obtain ⟨a,b,c,⟨_,_,_,_,_,_,ab,ac,ne⟩,rfl⟩ := g
  simp [ab.ne,ac.ne,ne]

omit h in
private lemma Trio.near (g : Trio M x K) (i) (m : i ∈ K) : Near M x i := by
  obtain ⟨a,b,c,⟨xa,xb,xc,da,db,dc,_⟩,rfl⟩ := g
  simp only [mem_insert,mem_singleton] at m
  unfold Near; grind

private lemma closed (g : Trio M x K) : Group.Whole M x K := by
  obtain ⟨_,_,_,w,rfl⟩ := g
  exact h.whole w

private lemma unique (g : Trio M x K) (uv : M.IsUnitVert v) (vx : v ≠ x)
    (i) (hi : i ∈ K) (vi : M.Y.Adj v i) (j) (hj : j ∈ K) (vj : M.Y.Adj v j) :
    j = i := by
  obtain ⟨a,b,c,w,rfl⟩ := g
  have w' := w
  obtain ⟨xa,xb,xc,da,db,dc,ab,ac,ne⟩ := w
  have u : M.Y.Adj v a → ¬ M.Y.Adj v b := h.no_two w' uv vx
  have u' : M.Y.Adj v a → ¬ M.Y.Adj v c := h.no_two
    ⟨xa,xc,xb,da,dc,db,ac,ab,ne.symm⟩ uv vx
  have u'' : M.Y.Adj v b → ¬ M.Y.Adj v c := fun p q => u (h.close w' uv vx p q).1 p
  simp only [mem_insert,mem_singleton] at hi hj
  grind

private lemma shared (g : Trio M x K) (uv : M.IsUnitVert v) (vx : v ≠ x)
    (i) (hi : i ∈ K) (vi : M.Y.Adj v i) (nd : Near M x d) (vd : M.Y.Adj v d) :
    d = i := by
  classical
  by_cases dk : d ∈ K
  · exact h.unique g uv vx i hi vi d dk vd
  let S := insert v (insert d K)
  have vk (j) (m : j ∈ K) : v ≠ j := fun e => nonunit (g.near _ m).1 (e ▸ uv)
  obtain ⟨R,f,hh,p⟩ := h.lift S (by
    have := card_insert_le v (insert d K)
    have := card_insert_le d K
    unfold S; rw [g.card] at *; omega) (by
      intro u m
      rcases mem_insert.mp m with e|m
      · exact .inr (e.symm ▸ And.intro uv vx)
      rcases mem_insert.mp m with e|m
      · exact .inl (e.symm ▸ nd)
      exact .inl (g.near _ m))
  have sub : K ⊆ S := (subset_insert _ _).trans (subset_insert _ _)
  have pk (u) (m : u ∈ K) := p u (sub m)
  obtain ⟨fv,uy⟩ := p v (by simp [S])
  obtain ⟨fd,ud⟩ := p d (by simp [S])
  have inj : Set.InjOn f (↑K : Set M.Vert) := fun j m k n e =>
    (pk j m).1.symm.trans ((congrArg Subtype.val e).trans (pk k n).1)
  have block : Fourteen.Block R (K.image f) := by
    obtain ⟨a,b,c,w,rfl⟩ := g
    obtain ⟨_,_,_,_,_,_,ab,ac,_⟩ := w
    obtain ⟨fa,ua⟩ := pk a (by simp)
    obtain ⟨fb,ub⟩ := pk b (by simp)
    obtain ⟨fc,uc⟩ := pk c (by simp)
    have rab : R.F.Adj (f a) (f b) := show M.Y.Adj (f a).val (f b).val by rwa [fa,fb]
    have rac : R.F.Adj (f a) (f c) := show M.Y.Adj (f a).val (f c).val by rwa [fa,fc]
    rw [image_insert,image_insert,image_singleton]
    exact Fourteen.Block.star ua (by simp [ub,uc]) (by simp [rab,rac])
  have outside (u) (fu : (f u).val = u) (m : u ∉ K) : f u ∉ K.image f := by
    intro e
    obtain ⟨j,jk,ej⟩ := mem_image.mp e
    exact m ((((pk _ jk).1.symm.trans (congrArg Subtype.val ej)).trans fu) ▸ jk)
  have nv := outside v fv (fun m => vk _ m rfl)
  have ni := mem_image_of_mem f hi
  have rvi : R.F.Adj (f v) (f i) := show M.Y.Adj (f v).val (f i).val by rwa [fv,(pk i hi).1]
  have rvd : R.F.Adj (f v) (f d) := show M.Y.Adj (f v).val (f d).val by rwa [fv,fd]
  have plus := block.extend uy ni rvi
  obtain ⟨A,sa,ha⟩ := plus.add_leaf ud (mem_insert_self _ _) rvd.symm
    (by simp [outside d fd dk,rvd.ne']) (by
      intro j m e
      rcases mem_insert.mp m with r|m
      · exact r
      obtain ⟨k,km,rfl⟩ := mem_image.mp m
      change M.Y.Adj (f d).val (f k).val at e
      rw [fd,(pk _ km).1] at e
      exact (dk (h.closed g _ km _ nd.1 nd.2 e.symm)).elim) (subset_univ _) (mem_univ _)
  rw [Fourteen.total] at ha
  obtain ⟨B,sb,hb⟩ := block.add_leaf uy ni rvi nv (by
    intro j m e
    obtain ⟨k,km,rfl⟩ := mem_image.mp m
    change M.Y.Adj (f v).val (f k).val at e
    rw [fv,(pk _ km).1] at e
    exact congrArg f (h.unique g uv vx i hi vi _ km e))
    (insert_subset_iff.mp sa).2 (insert_subset_iff.mp sa).1
  have n := card_le_card sb
  rw [card_image_of_injOn inj,g.card] at n
  have := Fourteen.floor12 R n
  omega


omit h in
private noncomputable def X (M : LoadedMinFailure D) (x : M.Vert) :=
  M.doubles.filter (M.Y.Adj x)
omit h in
private noncomputable def T (M : LoadedMinFailure D) (x : M.Vert) :=
  M.centers.filter (M.Y.Adj x)

omit h in
private lemma xm : a ∈ X M x ↔ Near M x a := by simp [X,Near,LoadedMinFailure.doubles]
omit h in
private lemma tm : a ∈ T M x ↔ M.IsCenterVert a ∧ M.Y.Adj x a := by
  simp [T,LoadedMinFailure.centers]
omit h in
private lemma xt : Disjoint (X M x) (T M x) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have e : M.demand i = 2 := (xm.mp hi).1
  have f : 3 ≤ M.demand i := (tm.mp hj).1; omega

private lemma sizes : 9 ≤ (X M x).card ∧ (T M x).card ≤ 2 ∧
    11 ≤ (X M x).card + (T M x).card := by
  refine ⟨Group.nine C h.hx h.px h.he,h.he.2.2.2.2,?_⟩
  have sub : M.Y.neighborFinset x ⊆ X M x ∪ T M x := by
    intro i hi
    rw [mem_neighborFinset] at hi
    exact mem_union.mpr ((Group.types h.hx hi).imp (fun d => xm.mpr ⟨d,hi⟩)
      (fun d => tm.mpr ⟨d,hi⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  have := UnitRoot.unit_deg M h.hx.1
  have := h.px; omega

omit h in
private structure Part (M : LoadedMinFailure D) (x : M.Vert) (K : Finset M.Vert) : Prop where
  sub : K ⊆ X M x
  cl : Group.Whole M x K

omit h in
private structure Piece (M : LoadedMinFailure D) (x : M.Vert) (K : Finset M.Vert)
    : Prop extends Part M x K where
  pos : K.Nonempty
  small : K.card ≤ 2 ∨ Trio M x K

omit h in
private lemma Piece.le (g : Piece M x K) : K.card ≤ 3 :=
  g.small.elim (fun n => n.trans (by decide)) (fun t => t.card.le)

omit h in
private lemma Part.diff (g : Part M x K) (f : Part M x L) : Part M x (K \ L) := by
  refine ⟨sdiff_subset.trans g.sub,fun i m j dj xj ij => ?_⟩
  obtain ⟨mi,ni⟩ := mem_sdiff.mp m
  have di := xm.mp (g.sub mi)
  exact mem_sdiff.mpr ⟨g.cl _ mi _ dj xj ij,fun e => ni (f.cl j e i di.1 di.2 ij.symm)⟩

omit h in
private lemma all : Part M x (X M x) :=
  ⟨Subset.rfl,fun _ _ _ d z _ => xm.mpr ⟨d,z⟩⟩

private lemma piece (g : Part M x K) (m : a ∈ K) :
    ∃ L, Piece M x L ∧ a ∈ L ∧ L ⊆ K := by
  classical
  by_cases k : ∃ L, Trio M x L ∧ a ∈ L
  · obtain ⟨L,f,am⟩ := k
    refine ⟨L,⟨⟨fun i mi => xm.mpr (f.near _ mi),h.closed f⟩,⟨a,am⟩,.inr f⟩,am,?_⟩
    obtain ⟨i,j,l,⟨xi,xj,xl,di,dj,dl,ij,il,_⟩,rfl⟩ := f
    have im : i ∈ K := by
      simp only [mem_insert,mem_singleton] at am
      rcases am with e|e|e <;> subst a
      · exact m
      · exact g.cl j m _ di xi ij.symm
      exact g.cl l m _ di xi il.symm
    exact insert_subset im (insert_subset (g.cl _ im _ dj xj ij)
      (singleton_subset_iff.mpr (g.cl _ im _ dl xl il)))
  obtain ⟨da,xa⟩ := xm.mp (g.sub m)
  by_cases p : ∃ b, Near M x b ∧ M.Y.Adj a b
  · obtain ⟨b,⟨db,xb⟩,ab⟩ := p
    have sub : ({a,b} : Finset _) ⊆ K := insert_subset m
      (singleton_subset_iff.mpr (g.cl a m _ db xb ab))
    refine ⟨_,⟨⟨sub.trans g.sub,?_⟩,⟨a,by simp⟩,.inl (card_pair ab.ne).le⟩,by simp,sub⟩
    intro i mi j dj xj ij
    by_contra n
    simp only [mem_insert,mem_singleton,not_or] at mi n
    rcases mi with e|e <;> subst i
    · exact k ⟨_,⟨a,b,j,⟨xa,xb,xj,da,db,dj,ab,ij,Ne.symm n.2⟩,rfl⟩,by simp⟩
    exact k ⟨_,⟨b,a,j,⟨xb,xa,xj,db,da,dj,ab.symm,ij,Ne.symm n.1⟩,rfl⟩,by simp⟩
  refine ⟨{a},⟨⟨singleton_subset_iff.mpr (g.sub m),?_⟩,by simp,.inl (by simp)⟩,by simp,
    singleton_subset_iff.mpr m⟩
  intro i mi j dj xj ij
  rw [mem_singleton.mp mi] at ij
  exact (p ⟨j,⟨dj,xj⟩,ij⟩).elim

omit h in
private noncomputable def cost (C : TwoLayerCompletion M) (x a b : M.Vert) (K : Finset M.Vert) :=
  (∑ z ∈ T M x, degIn (C.linksAt x) K z) +
    (if a ∈ K then 1 else 0) + (if b ∈ K then 1 else 0)

omit h in
private lemma plus (dis : Disjoint K L) :
    cost C x a b (K ∪ L) = cost C x a b K + cost C x a b L := by
  classical
  simp only [cost,UnitRoot.degIn_sum,sum_union dis,sum_add_distrib,mem_union]
  have ha : a ∈ K → a ∉ L := fun e => disjoint_left.mp dis e
  have hb : b ∈ K → b ∉ L := fun e => disjoint_left.mp dis e
  split_ifs <;> grind

omit h in
private lemma minus (sub : L ⊆ K) :
    cost C x a b K = cost C x a b L + cost C x a b (K \ L) := by
  simpa [union_sdiff_of_subset sub] using
    (plus (C := C) (x := x) (a := a) (b := b) (K := L) (L := K \ L)
      disjoint_sdiff_self_left.symm)

private lemma edge (g : Part M x K) (i) (m : i ∈ K) (j) (ij : (C.linksAt x).Adj i j) :
    j ∈ K ∪ T M x := by
  obtain ⟨_,xj,e⟩ := C.rim_adj ij
  rcases Group.types h.hx xj with dj|z
  · exact mem_union_left _ (g.cl i m _ dj xj e)
  exact mem_union_right _ (tm.mpr ⟨z,xj⟩)

private lemma count (t : C.Tips x a b) (g : Part M x K) :
    2 * inducedEdges (C.linksAt x) K + cost C x a b K = 2 * K.card := by
  simpa only [cost,add_assoc] using t.count C (fun i m => (xm.mp (g.sub m)).2)
    (Disjoint.mono_left g.sub xt) (h.edge g)

private lemma zero (g : Part M x K) (l : cost C x a b K = 0) :
    ∀ i j, (C.linksAt x).Adj i j → i ∈ K → j ∈ K := by
  intro i j e m
  rcases mem_union.mp (h.edge g i m j e) with p|p
  · exact p
  have d := single_le_sum (f := fun z => degIn (C.linksAt x) K z) (fun _ _ => Nat.zero_le _) p
  have n : 0 < degIn (C.linksAt x) K j := by
    rw [Fourteen.degIn_card]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨m,e.symm⟩⟩
  unfold cost at l; omega



omit h in
private def Room (C : TwoLayerCompletion M) (x a b : M.Vert) (K : Finset M.Vert) :=
  ∀ L, Piece M x L → L ⊆ K → cost C x a b L ≠ 0

private lemma room (p : Piece M x L) (z : cost C x a b L = 0)
    (ds : Disjoint K L) : Room C x a b K := by
  intro A f sub zero'
  obtain ⟨i,mi⟩ := p.pos
  obtain ⟨j,mj⟩ := f.pos
  obtain ⟨k,mk,nk⟩ := not_subset.mp (show ¬ X M x ⊆ L ∪ A by
    intro u
    have := (card_le_card u).trans (card_union_le _ _)
    have := h.sizes.1
    have := p.le; have := f.le; omega)
  exact C.rim_two h.he (xm.mp (p.sub mi)).2 (xm.mp (f.sub mj)).2 (xm.mp mk).2
    (· ∈ L) (· ∈ A) (h.zero p.toPart z) (h.zero f.toPart zero') mi mj
    (disjoint_left.mp ds (sub mj)) (fun e => nk (mem_union_left _ e))
    (fun e => nk (mem_union_right _ e))

private lemma space (t : C.Tips x a b) (g : Part M x K) (r : Room C x a b K) :
    2 * K.card ≤ 3 * cost C x a b K := by
  classical
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases pos : K.Nonempty
    · obtain ⟨i,mi⟩ := pos
      obtain ⟨L,f,il,sub⟩ := h.piece g mi
      have sm := f.le
      have c := h.count t f.toPart
      have := r _ f sub
      have eq := minus (C := C) (x := x) (a := a) (b := b) sub
      have ne := card_pos.mpr f.pos
      have ll := card_le_card sub
      have lt : K \ L ⊂ K := ssubset_iff_of_subset sdiff_subset |>.mpr
        ⟨i,mi,fun m => (mem_sdiff.mp m).2 (by assumption)⟩
      have l := ih _ lt (g.diff f.toPart) (fun A u s => r A u (s.trans sdiff_subset))
      rw [card_sdiff_of_subset sub] at l
      omega
    rw [not_nonempty_iff_eq_empty.mp pos,card_empty]; omega

private lemma divide (t : C.Tips x a b) (g : Part M x K) (r : Room C x a b K)
    (n : 6 ≤ K.card) (l : cost C x a b K ≤ 5) :
    ∃ L N, Trio M x L ∧ Trio M x N ∧ Disjoint L N ∧ K = L ∪ N ∧
      cost C x a b L = 2 ∧ cost C x a b N = 2 := by
  classical
  obtain ⟨i,m⟩ := card_pos.mp (by omega : 0 < K.card)
  obtain ⟨L,f,_,s⟩ := h.piece g m
  have c := h.count t f.toPart
  have k := h.count t g
  have j := r _ f s
  have u := minus (C := C) (x := x) (a := a) (b := b) s
  have p := h.space t (g.diff f.toPart) (fun A z e => r A z (e.trans sdiff_subset))
  have e := card_sdiff_of_subset s
  have := f.le
  have n' : (K \ L).card = 3 := by omega
  obtain ⟨i,m⟩ := card_pos.mp (by omega : 0 < (K \ L).card)
  obtain ⟨N,d,_,sub⟩ := h.piece (g.diff f.toPart) m
  have c' := h.count t d.toPart
  have j' := r _ d (sub.trans sdiff_subset)
  have u' := minus (C := C) (x := x) (a := a) (b := b) sub
  have p' := h.space t ((g.diff f.toPart).diff d.toPart)
    (fun A z m => r A z ((m.trans sdiff_subset).trans sdiff_subset))
  rw [card_sdiff_of_subset sub] at p'
  have eq : N = K \ L := eq_of_subset_of_card_le sub (by omega)
  exact ⟨L,N,f.small.resolve_left (by omega),d.small.resolve_left (by omega),
    by rw [eq]; exact disjoint_sdiff_self_left.symm,by rw [eq,union_sdiff_of_subset s],
    by omega,by omega⟩

private lemma few (t : C.Tips x a b) (ma : a ∈ X M x) (mb : b ∈ X M x)
    (g : Piece M x K) (ak : a ∈ K) : K.card ≤ 2 := by
  obtain ⟨ne,v,uv,av,bv,vx⟩ := t.shared (xm.mp ma).1 (xm.mp mb).1
  exact g.small.resolve_right fun q => ne (h.shared q uv vx a ak av.symm (xm.mp mb) bv.symm).symm

private lemma base (t : C.Tips x a b) :
    ∃ O, Piece M x O ∧ cost C x a b O = 0 := by
  classical
  by_contra! z
  have r : Room C x a b (X M x) := fun L p _ => z L p
  have le := h.space t all r
  have ub := C.rim_sum (x := x) (X := X M x) (T := T M x)
  obtain ⟨n,l,_⟩ := h.sizes
  unfold cost at le
  split_ifs at le <;> try omega
  rename_i ma mb
  obtain ⟨K,g,ak,sub⟩ := h.piece all ma
  have sm := h.few t ma mb g ak
  have := h.count t g.toPart
  have := r K g sub
  have e := minus (C := C) (x := x) (a := a) (b := b) sub
  have bnd := h.space t (all.diff g.toPart) (fun L p _ => r L p p.sub)
  rw [card_sdiff_of_subset sub] at bnd
  have w : cost C x a b (X M x) ≤ 6 := by simp only [cost,ma,mb,ite_true]; omega
  omega

end Cold


namespace Fourteen
variable (R : ProperChargedRestriction M)

private lemma uq (i) : q R univ i = R.charge i := by rw [q,degIn_univ]; omega

private lemma block_pair {U : Finset R.FVert} (g : Block R U)
    (hh : 4 ≤ R.fVerts.card) (hq : ∀ i, R.charge i ≤ 7)
    {a i j} (ha : a ∈ U) (ni : i ∉ U) (nj : j ∉ U)
    (ai : R.F.Adj a i) (aj : R.F.Adj a j)
    (ne : i ≠ j) (hn : ¬ R.F.Adj i j) (le : R.charge i + R.charge j ≤ 10 + R.charge a) :
    ∃ A, U ⊆ A ∧ R.piPot A + R.charge i + R.charge j ≤ R.H := by
  obtain ⟨A,_,B,b,ab,cl,p⟩ := pairBound R (by rwa [size] : 4 ≤ (univ : Finset R.FVert).card)
    (fun k _ => by rw [uq]; exact hq k) (mem_univ _) (mem_univ _) (mem_univ _) (g.unit _ ha)
    ai aj ne hn (by simpa only [uq])
  rw [total,uq,uq] at p
  refine ⟨A,(g.spread B a ha ab ?_).trans b,p⟩
  intro w _ v mv wb wv
  exact spread R cl wb (by simp [show v ≠ i from fun e => ni (e ▸ mv),
    show v ≠ j from fun e => nj (e ▸ mv)]) (g.unit _ mv) wv

private lemma small_charge {S : Finset R.FVert} (hs : 11 ≤ S.card) (hh : R.piPot S ≤ 13)
    {a b} (ha : a ∈ S) (hb : b ∈ S) (ua : R.IsCUnit a) (ub : R.IsCUnit b)
    (ab : R.F.Adj a b) : q R S a ≤ 2 := by
  by_contra! hd
  have sm : Small R S := by
    refine ⟨by omega,fun i hi => ?_⟩
    have := floor12 R (U := S.erase i) (by rw [card_erase_of_mem hi]; omega)
    rw [erase R _ _ hi] at this
    omega
  have := (heavy_side R (by omega) sm ha hb ua ub ab hd).2.1
  omega

private lemma triple_charge {U : Finset R.FVert} (g : Block R U) (n : U.card = 3)
    (hs : 13 ≤ R.fVerts.card) (hh : R.H ≤ 13) (hq : ∀ i, R.charge i ≤ 7)
    {a b} (ha : a ∈ U) (hb : b ∈ U) (ab : R.F.Adj a b) (pa : 1 ≤ R.charge a) :
    R.charge a = 2 ∧ degIn R.F U a = 2 := by
  classical
  let K := side R univ U a
  have h (i) (hi : i ∈ K) : i ∉ U ∧ R.F.Adj a i ∧ 1 ≤ R.charge i := by
    obtain ⟨m,e⟩ := mem_filter.mp hi
    have ni := (mem_sdiff.mp m).2
    refine ⟨ni,e,?_⟩
    by_contra! bad
    obtain ⟨W,s,_,l⟩ := lower_block R g ha ni e (by omega) (fun j => (hq j).trans (by decide))
    have := floor12 R (n.ge.trans (card_le_card s)); omega
  have cl : R.F.IsClique (↑(insert a K) : Set _) := by
    rw [coe_insert,isClique_insert]
    refine ⟨?_,fun i m _ => (h _ m).2.1⟩
    intro i mi j mj ne
    obtain ⟨ni,ai,pi⟩ := h i mi
    obtain ⟨nj,aj,pj⟩ := h j mj
    by_contra hn
    by_cases small : R.charge i + R.charge j ≤ 10 + R.charge a
    · obtain ⟨W,s,l⟩ := block_pair R g (by omega) hq ha ni nj ai aj ne hn small
      have := floor12 R (n.ge.trans (card_le_card s)); omega
    let S := univ \ ({i,j} : Finset R.FVert)
    have sub := subset_univ ({i,j} : Finset R.FVert)
    have l := delta R sub
    rw [total,sum_pair ne,uq,uq,card_pair ne] at l
    have high : 11 ≤ S.card := by rw [card_sdiff_of_subset sub,size,card_pair ne]; omega
    have us : U ⊆ S := by
      intro w m
      simp [S,show w ≠ i from fun e => ni (e ▸ m),show w ≠ j from fun e => nj (e ▸ m)]
    have ca := small_charge R high (by unfold S; omega) (us ha) (us hb) (g.unit _ ha)
      (g.unit _ hb) ab
    rw [qdiff R sub,uq,twoDeg _ ne,ite_eq_left ai.symm,ite_eq_left aj.symm] at ca
    omega
  have l := clique_size R cl
  rw [card_insert_of_notMem (fun e => (h _ e).1 ha)] at l
  have u := small_charge R (by rw [size]; omega : 11 ≤ (univ : Finset R.FVert).card)
    (by rwa [total]) (mem_univ _) (mem_univ _) (g.unit _ ha) (g.unit _ hb) ab
  have k := sideSize R (subset_univ U) (g.unit _ ha)
  rw [uq] at k u
  have d := card_le_card (show U.filter (R.F.Adj a) ⊆ U.erase a from
    fun _ m => mem_erase.mpr ⟨(mem_filter.mp m).2.ne',(mem_filter.mp m).1⟩)
  rw [← degIn_card,card_erase_of_mem ha,n] at d
  unfold K at l; omega

end Fourteen


namespace Cold
variable {C : TwoLayerCompletion M} {x a b c i j k z y : M.Vert} {K L : Finset M.Vert}
    (h : C.Cold x)

private lemma Trio.adj (g : Trio M x K) (m : i ∈ K) : ∃ j ∈ K, M.Y.Adj i j := by
  obtain ⟨a,b,c,⟨_,_,_,_,_,_,ab,ac,_⟩,rfl⟩ := g
  simp only [mem_insert,mem_singleton] at m
  rcases m with e|e|e <;> subst i
  · exact ⟨b,by simp,ab⟩
  · exact ⟨a,by simp,ab.symm⟩
  exact ⟨a,by simp,ac.symm⟩

private lemma Trio.not_center (g : Trio M x K) (m : z ∈ T M x) : z ∉ K :=
  fun n => disjoint_left.mp xt (xm.mpr (g.near _ n)) m

private lemma Trio.apart (g : Trio M x K) (m : z ∈ T M x) (n : i ∈ K) : z ≠ i :=
  fun e => g.not_center m (e.symm ▸ n)

private lemma Trio.restrict (g : Trio M x K) (R : ProperChargedRestriction M)
    (mem : ∀ i ∈ K, i ∈ R.fVerts)
    (cu : ∀ j : R.FVert, j.val ∈ K → R.IsCUnit j) :
    (R.H ≤ 12 → M.Y.IsClique (K : Set M.Vert)) ∧
    (13 ≤ R.fVerts.card → R.H ≤ 13 → (∀ j, R.charge j ≤ 7) →
      ∀ i : R.FVert, i.val ∈ K → 1 ≤ R.charge i → R.charge i = 2) := by
  classical
  let U := univ.filter fun i : R.FVert => i.val ∈ K
  have m (i : R.FVert) : i ∈ U ↔ i.val ∈ K := by simp [U]
  have n : U.card = 3 := (card_bij (s := U) (t := K) (fun i _ => i.val)
    (fun i u => (m i).mp u) (fun _ _ _ _ e => Subtype.ext e)
    (fun j k => ⟨⟨j,mem j k⟩,(m _).mpr k,rfl⟩)).trans g.card
  obtain ⟨a,b,c,w,rfl⟩ := g
  let A : R.FVert := ⟨a,mem a (by simp)⟩
  let B : R.FVert := ⟨b,mem b (by simp)⟩
  let D : R.FVert := ⟨c,mem c (by simp)⟩
  obtain ⟨_,_,_,_,_,_,ab,ac,bc⟩ := w
  have eq : U = {A,B,D} := by
    ext i; rw [m]; simp only [mem_insert,mem_singleton,Subtype.ext_iff,A,B,D]
  have ua := cu A (by simp [A])
  have ub := cu B (by simp [B])
  have ud := cu D (by simp [D])
  have rab : R.F.Adj A B := ab
  have rad : R.F.Adj A D := ac
  constructor
  · intro low
    have floor := Fourteen.floor12 R (U := univ) (by
      have := card_le_univ U; rw [card_univ]; omega)
    rw [Fourteen.total] at floor
    have e : M.Y.Adj b c := (excess_twelve_unit_cliques_and_double_indep M R (by omega)).1
      B A D ub ua ud (fun e => bc (congrArg Subtype.val e)) rab.symm rad
    simp [isClique_insert,ab,ac,e]
  intro hs hh hq i hi bad
  have f : Fourteen.Block R U := by
    rw [eq]
    exact Fourteen.Block.star ua (by simp [ub,ud]) (by simp [rab,rad])
  have u := (m i).mpr hi
  obtain ⟨j,mj,ij⟩ : ∃ j ∈ U, R.F.Adj i j := by
    rw [eq] at u ⊢
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl|rfl
    · exact ⟨B,by simp,rab⟩
    · exact ⟨A,by simp,rab.symm⟩
    exact ⟨A,by simp,rad.symm⟩
  have := (Fourteen.triple_charge R f n hs hh hq u mj ij (by omega)).1; omega

include h
private lemma anti (g : Trio M x K) (f : Trio M x L) (d : Disjoint K L) (m : i ∈ K)
    (n : j ∈ L) : ¬ M.Y.Adj i j :=
  fun e => disjoint_left.mp d (h.closed g _ m j (f.near _ n).1 (f.near _ n).2 e) n

private lemma not_one (g : Trio M x K) (v r s : M.Vert)
    (u : Near M x v) (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (vr : M.Y.Adj v r) (vs : M.Y.Adj v s) (rs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (nv : v ∉ K) (nr : r ∉ K) (ns : s ∉ K) (big : 17 ≤ M.verts.card)
    (mi : i ∈ K) : 1 ≤ M.load i + degIn M.Y {r,s} i → M.load i + degIn M.Y {r,s} i = 2 := by
  classical
  obtain ⟨R,n,_,hh,mem,hq,hd⟩ := Deletion.common M h.hx.1 u.1 u.2 xr xs vr vs rs hn
  have m (j) (k : j ∈ K) := (mem j).mpr ⟨(g.near _ k).2.ne',
    fun e => nv (e ▸ k),fun e => nr (e ▸ k),fun e => ns (e ▸ k)⟩
  have cu (j : R.FVert) (k : j.val ∈ K) : R.IsCUnit j := by
    have a := g.near _ k
    have b : ¬ M.Y.Adj v j.val := fun e => nv (h.closed g _ k v u.1 u.2 e.symm)
    unfold ProperChargedRestriction.IsCUnit
    rw [hd,Fourteen.twoDeg _ u.2.ne,show M.demand j.val = 2 from a.1]
    simp [a.2,b]
  have q (j) : R.charge j ≤ 7 := by
    rw [hq,Fourteen.twoDeg _ rs]; have := UnitRoot.five M j.val; split_ifs <;> omega
  have := (g.restrict R m cu).2 (by omega) (by omega) q ⟨i,m i mi⟩ mi
  rwa [hq] at this

private lemma complete (g : Trio M x K) (f : Trio M x L) (dis : Disjoint K L)
    (mz : z ∈ T M x) (mi : i ∈ K) (mj : j ∈ L) (zi : M.Y.Adj z i) (zj : M.Y.Adj z j) :
    ∀ v ∈ K, M.Y.Adj z v := by
  classical
  have xz := (tm.mp mz).2
  have ns := f.not_center mz
  have w : ∃ a b c, DoubleWedge M x a b c ∧ K = {a,b,c} := g
  obtain ⟨a,b,c,w,rfl⟩ := w
  obtain ⟨xa,xb,xc,da,db,dc,ab,ac,ne⟩ := w
  have ma : a ∈ ({a,b,c} : Finset M.Vert) := by simp
  have mb : b ∈ ({a,b,c} : Finset M.Vert) := by simp
  have mc : c ∈ ({a,b,c} : Finset M.Vert) := by simp
  have za : M.Y.Adj z a := by
    by_contra miss
    have ni : i ≠ a := fun e => miss (e ▸ zi)
    have ai : M.Y.Adj a i := by simpa [ni] using
      (show i = a ∨ M.Y.Adj a i by simp only [mem_insert,mem_singleton] at mi; grind)
    have bc : ¬ M.Y.Adj b c := by
      intro bc
      have n := g.apart mz mb
      have n' := g.apart mz mc
      simp only [mem_insert,mem_singleton] at mi
      rcases mi with e|e|e <;> subst i
      · exact miss zi
      · exact miss (triangle_contacts h.hx.1 db dc xb xa xc ab.symm bc ac xz zi.symm
          (g.apart mz ma) n')
      exact miss (triangle_contacts h.hx.1 dc db xc xa xb ac.symm bc.symm ab xz zi.symm
        (g.apart mz ma) n)
    have low := (common_bound h.hx.1 da xa xb xc ab ac ne bc).1
    have big : 17 ≤ M.verts.card := by have := h.load_size db xb; omega
    have outside (w) (m : w ∈ ({a,b,c} : Finset M.Vert)) := disjoint_left.mp dis m
    have one := h.not_one f i z a (g.near _ mi) xz xa zi.symm ai.symm (g.apart mz ma)
      miss (outside _ mi) ns (outside _ ma) big mj
    have two := h.not_one f a b c ⟨da,xa⟩ xb xc ab ac ne bc
      (outside _ ma) (outside _ mb) (outside _ mc) big mj
    rw [Fourteen.twoDeg _ (g.apart mz ma)] at one
    rw [Fourteen.twoDeg _ ne] at two
    simp [zj,h.anti g f dis ma mj,h.anti g f dis mb mj,h.anti g f dis mc mj] at one two
    omega
  have zb : M.Y.Adj z b := by
    by_contra hn
    exact ((common_bound h.hx.1 da xa xz xb za.symm ab (g.apart mz mb) hn).2.2
      _ dc xc ac).elim (g.apart mz mc).symm ne.symm
  have zc : M.Y.Adj z c := by
    by_contra hn
    exact ((common_bound h.hx.1 da xa xz xc za.symm ac (g.apart mz mc) hn).2.2
      _ db xb ab).elim (g.apart mz mb).symm ne
  simp [za,zb,zc]



private lemma triangle_side (g : Trio M x K) (f : Trio M x L) (dis : Disjoint K L)
    (mz : z ∈ T M x) (zk : ∀ i ∈ K, M.Y.Adj z i) :
    M.Y.IsClique (K : Set M.Vert) ∨ M.Y.IsClique (L : Set M.Vert) := by
  classical
  apply or_iff_not_imp_left.mpr
  intro bad
  have w := g
  obtain ⟨a,b,c,⟨xa,xb,xc,da,db,dc,ab,ac,ne⟩,rfl⟩ := w
  have bc : ¬ M.Y.Adj b c := fun e => bad (by simp [isClique_insert,ab,ac,e])
  have al := disjoint_left.mp dis (show a ∈ ({a,b,c} : Finset M.Vert) by simp)
  have bl := disjoint_left.mp dis (show b ∈ ({a,b,c} : Finset M.Vert) by simp)
  have cl := disjoint_left.mp dis (show c ∈ ({a,b,c} : Finset M.Vert) by simp)
  have zx := (tm.mp mz).2.ne'
  have za := zk a (by simp)
  have zb := zk b (by simp)
  have zc := zk c (by simp)
  let E : Finset M.Vert := insert z {x,a}
  have m : Cut.Marked M {b,c} E := Cut.special ne bc (by simp [isClique_insert,xa])
    (by simp [xb,xc,ab,ac]) (by simp [zx,za.ne]) zb zc
    (.inl (by simp [isClique_insert,xa,za,(tm.mp mz).2.symm]))
  obtain ⟨R,_,hh,mem,_,dem⟩ := Cut.pair_release m ne h.hx.1 da xa (by simp [xb.ne,xc.ne])
    (by simp [ab.ne,ac.ne]) (by simp [E]) (by simp [E])
  have one : 0 < (E \ ({x,a} ∪ {b,c})).card :=
    card_pos.mpr ⟨z,by simp [E,zx,za.ne,zb.ne,zc.ne]⟩
  have sub (i) (u : i ∈ L) := (mem i).mpr ⟨(f.near _ u).2.ne',
    fun e => al (e ▸ u),fun e => bl (e ▸ u),fun e => cl (e ▸ u)⟩
  refine (f.restrict R sub ?_).1 (by omega)
  intro i il
  have n := f.near _ il
  have e : i.val ∉ E := by
    simp [E,n.2.ne',(f.apart mz il).symm,show i.val ≠ a from fun e => al (e ▸ il)]
  unfold ProperChargedRestriction.IsCUnit
  rw [dem,Fourteen.twoDeg _ xa.ne,show M.demand i.val = 2 from n.1]
  simp [n.2,e,h.anti g f dis (show a ∈ ({a,b,c} : Finset M.Vert) by simp) il]

omit h in
private def High (M : LoadedMinFailure D) (x : M.Vert) :=
  ∀ K L, Trio M x K → Trio M x L → Disjoint K L →
    ∀ z ∈ T M x, (∀ i ∈ K, M.Y.Adj z i) → (∀ i ∈ L, M.Y.Adj z i) →
      4 ≤ M.demand z

private lemma six (high : High M x) (nd : ¬ Deferred M x)
    (g : Trio M x K) (f : Trio M x L) (d : Disjoint K L)
    (n : (T M x).card = 2) (mz : z ∈ T M x) (my : y ∈ T M x) (zy : z ≠ y)
    (lk : ∃ i ∈ K, M.Y.Adj z i) (ll : ∃ j ∈ L, M.Y.Adj z j)
    (ly : ∃ i ∈ K ∪ L, M.Y.Adj y i) : ∃ S, C.Six x z S := by
  classical
  obtain ⟨i,mi,zi⟩ := lk
  obtain ⟨j,mj,zj⟩ := ll
  have zk := h.complete g f d mz mi mj zi zj
  have zl := h.complete f g d.symm mz mj mi zj zi
  have yy {A} (s : Trio M x A) (all : ∀ i ∈ A, M.Y.Adj z i) (v) (m : v ∈ A)
      (yv : M.Y.Adj y v) : M.Y.Adj z y := by
    by_contra hn
    obtain ⟨w,mw,vw⟩ := s.adj m
    have e := s.near _ m
    have e' := s.near _ mw
    exact ((common_bound h.hx.1 e.1 e.2 (tm.mp mz).2 (tm.mp my).2 (all _ m).symm yv.symm
      zy hn).2.2 w e'.1 e'.2 vw).elim (s.apart mz mw).symm (s.apart my mw).symm
  obtain ⟨v,mv,yv⟩ := ly
  have yz := (mem_union.mp mv).elim (fun m => yy g zk v m yv) (fun m => yy f zl v m yv)
  refine ⟨K ∪ L,⟨h.he,?_⟩,nd,⟨y,(mem_filter.mp my).1,yz⟩,?_,h.hx,h.px,n,(tm.mp mz).1,
    high _ _ g f d z mz zk zl,(tm.mp mz).2,?_⟩
  · intro u m w dw xw uw
    exact mem_union.mpr ((mem_union.mp m).imp (fun m => h.closed g _ m _ dw xw uw)
      (fun m => h.closed f _ m _ dw xw uw))
  · intro u m ne
    have hu := (mem_filter.mp m).2
    apply card_le_one.mpr
    intro p mp q mq
    obtain ⟨mp,up⟩ := mem_filter.mp mp
    obtain ⟨mq,uq⟩ := mem_filter.mp mq
    have e := (mem_union.mp mp).elim (g.near _) (f.near _)
    exact (mem_union.mp mq).elim (fun m => h.shared g hu ne q m uq e up)
      (fun m => h.shared f hu ne q m uq e up)
  have good (w) (m : w ∈ K ∪ L) : M.IsDoubleVert w ∧ M.Y.Adj x w ∧ M.Y.Adj z w := by
    have a := (mem_union.mp m).elim (g.near _) (f.near _)
    exact ⟨a.1,a.2,(mem_union.mp m).elim (zk _) (zl _)⟩
  rcases h.triangle_side g f d mz zk with e|e
  · exact ⟨K,L,rfl,d,g.card,f.card,fun _ m _ n => h.anti g f d m n,good,e⟩
  exact ⟨L,K,union_comm _ _,d.symm,f.card,g.card,fun _ m _ n => h.anti f g d.symm m n,
    by rwa [union_comm],e⟩



variable {O : Finset M.Vert}
omit h in
private lemma hit {P : Finset M.Vert} (n : 1 ≤ degIn (C.linksAt x) P z) :
    ∃ i ∈ P, M.Y.Adj z i := by
  rw [Fourteen.degIn_card] at n
  obtain ⟨i,m⟩ := card_pos.mp n
  exact ⟨i,(mem_filter.mp m).1,(C.rim_adj (mem_filter.mp m).2).2.2⟩

private lemma once (p : Piece M x O) (o : cost C x a b O = 0)
    (g : Trio M x K) (_ok : Disjoint K O) (k : cost C x a b K = 2)
    (zy : z ≠ y) (ts : T M x = {z,y}) : degIn (C.linksAt x) K z ≤ 1 := by
  classical
  have mz : z ∈ T M x := by simp [ts]
  have my : y ∈ T M x := by simp [ts]
  by_contra! bad
  rw [cost,ts,sum_pair zy] at k
  have none : degIn (C.linksAt x) K y = 0 := by omega
  have cl : ∀ i j, (C.linksAt x).Adj i j → i ∈ insert z K → j ∈ insert z K := by
    intro i j e m
    apply mem_insert.mpr
    rcases mem_insert.mp m with rfl|m
    · exact .inr (C.rim_full (by omega : degIn (C.linksAt x) K i = 2) j e)
    have part : Part M x K := ⟨fun w n => xm.mpr (g.near _ n),h.closed g⟩
    rcases mem_union.mp (h.edge part _ m _ e) with q|q
    · exact .inr q
    simp only [ts,mem_insert,mem_singleton] at q
    rcases q with r|r
    · exact .inl r
    subst j
    rw [Fourteen.degIn_card] at none
    exact ((card_pos.mpr ⟨i,mem_filter.mpr ⟨m,e.symm⟩⟩).ne' none).elim
  obtain ⟨v,mv⟩ := p.pos
  exact C.rim_two h.he (xm.mp (p.sub mv)).2 (tm.mp mz).2 (tm.mp my).2
    (· ∈ O) (· ∈ insert z K) (h.zero p.toPart o) cl mv (by simp)
    (fun e => disjoint_left.mp xt (p.sub e) mz)
    (fun e => disjoint_left.mp xt (p.sub e) my) (by simp [zy.symm,g.not_center my])

private lemma regular (high : High M x) (nd : ¬ Deferred M x)
    (t : C.Tips x a b) (alt : C.deficit x = 1 ∨ (a = x ∧ b = x ∧ C.deficit x = 2))
    (nt : ¬(a ∈ X M x ∧ b ∈ X M x)) :
    C.deficit x ≤ (univ.filter fun z => ∃ S, C.Six x z S).card := by
  classical
  obtain ⟨O,p,o⟩ := h.base t
  let W := X M x \ O
  have card : W.card = (X M x).card - O.card := card_sdiff_of_subset p.sub
  have r : Room C x a b W := h.room p o disjoint_sdiff_self_left
  have eq := minus (C := C) (x := x) (a := a) (b := b) p.sub
  obtain ⟨n,l,n'⟩ := h.sizes
  have le := C.rim_sum (x := x) (X := X M x) (T := T M x)
  have po := p.le
  have q : cost C x a b W ≤ 5 := by
    change cost C x a b (X M x) = _ + cost C x a b W at eq
    rw [cost] at eq
    split_ifs at eq <;> grind
  obtain ⟨K,L,g,f,d,e,k,u⟩ := h.divide t (K := W) (all.diff p.toPart) r (by omega) q
  have w : W.card = 6 := by rw [e,card_union_of_disjoint d,g.card,f.card]
  have tn : (T M x).card = 2 := by omega
  obtain ⟨z,y,zy,ts⟩ := card_eq_two.mp tn
  have wz : Disjoint W O := disjoint_sdiff_self_left
  rw [e] at wz
  obtain ⟨ok,ol⟩ := disjoint_union_left.mp wz
  have yz : T M x = {y,z} := by rw [ts,pair_comm]
  have az := h.once p o g ok k zy ts
  have ay := h.once p o g ok k zy.symm yz
  have bz := h.once p o f ol u zy ts
  have by' := h.once p o f ol u zy.symm yz
  have mz : z ∈ T M x := by simp [ts]
  have my : y ∈ T M x := by simp [ts]
  let G := univ.filter fun z => ∃ S, C.Six x z S
  have yes {i j} (iT : i ∈ T M x) (jT : j ∈ T M x) (ne : i ≠ j)
      (e₁ : 1 ≤ degIn (C.linksAt x) K i) (e₂ : 1 ≤ degIn (C.linksAt x) L i)
      (e₃ : 1 ≤ degIn (C.linksAt x) K j + degIn (C.linksAt x) L j) : i ∈ G := by
    refine mem_filter.mpr ⟨mem_univ _,h.six high nd g f d tn iT jT ne (hit e₁) (hit e₂) (hit (C := C) (x := x) ?_)⟩
    simpa only [UnitRoot.degIn_sum,sum_union d] using e₃
  have co := plus (C := C) (x := x) (a := a) (b := b) d
  rw [cost,ts,sum_pair zy,show ∀ i, degIn (C.linksAt x) (K ∪ L) i =
    degIn (C.linksAt x) K i + degIn (C.linksAt x) L i from fun i => by
      simp only [UnitRoot.degIn_sum,sum_union d]] at co
  rw [show degIn (C.linksAt x) (K ∪ L) y = degIn (C.linksAt x) K y +
    degIn (C.linksAt x) L y by simp only [UnitRoot.degIn_sum,sum_union d]] at co
  have sub : K ∪ L ⊆ X M x := e ▸ (show W ⊆ X M x from sdiff_subset)
  change _ ≤ G.card
  rcases alt with hh|⟨ha,hb,hh⟩
  · rw [hh]
    have sum : 3 ≤ degIn (C.linksAt x) K z + degIn (C.linksAt x) L z +
        (degIn (C.linksAt x) K y + degIn (C.linksAt x) L y) := by
      have no : ¬ (a ∈ K ∪ L ∧ b ∈ K ∪ L) := fun q => nt ⟨sub q.1,sub q.2⟩
      rw [k,u] at co
      by_cases ak : a ∈ K ∪ L
      · rw [ite_eq_left ak,ite_eq_right (fun b => no ⟨ak,b⟩)] at co; omega
      rw [ite_eq_right ak] at co; split at co <;> omega
    by_cases full : 2 ≤ degIn (C.linksAt x) K z + degIn (C.linksAt x) L z
    · exact card_pos.mpr ⟨z,yes mz my zy (by omega) (by omega) (by omega)⟩
    exact card_pos.mpr ⟨y,yes my mz zy.symm (by omega) (by omega) (by omega)⟩
  have no : x ∉ K ∪ L := fun m => (xm.mp (sub m)).2.ne rfl
  rw [k,u] at co
  simp only [ha,hb,no,ite_false] at co
  rw [hh]
  exact one_lt_card.mpr ⟨z,yes mz my zy (by omega) (by omega) (by omega),
    y,yes my mz zy.symm (by omega) (by omega) (by omega),zy⟩


end Cold


namespace Fourteen
variable (R : ProperChargedRestriction M)

-- Nonedges in the exterior require two large charges. Charge their
-- endpoints in the degree sum before applying the potential identity.
private lemma exterior_cost {K : Finset R.FVert} {a : ℕ}
    (n : K.card + a = 11) (lo : 1 ≤ a) (hi : a ≤ 7)
    (qlo : ∀ i ∈ K, a ≤ R.charge i) (qhi : ∀ i, R.charge i ≤ 7)
    (bad : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ¬ R.F.Adj i j → 11 + a ≤ R.charge i + R.charge j)
    (two : ∃ i ∈ K, ∃ j ∈ K, i ≠ j ∧ R.charge i = a ∧ R.charge j = a)
    (upper : R.H - R.piPot (univ \ K) ≤ 5) :
    a = 3 ∧ 4 ≤ R.H - R.piPot (univ \ K) := by
  classical
  let H := K.filter fun i => ∃ j ∈ K, i ≠ j ∧ ¬ R.F.Adj i j
  let L := K \ H
  let F (i : R.FVert) : ℤ := degIn R.F K i + 2 * (R.charge i : ℤ)
  have sub : H ⊆ K := filter_subset _ _
  have lh := card_sdiff_add_card_eq_card sub
  change L.card + H.card = K.card at lh
  have full (i) (m : i ∈ L) (j) (k : j ∈ K) (e : i ≠ j) : R.F.Adj i j := by
    by_contra b
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,j,k,e,b⟩)
  have lcl : R.F.IsClique (L : Set _) :=
    fun i m j u e => full _ m _ (mem_sdiff.mp u).1 e
  have small := clique_size R lcl
  have lowL : 2 ≤ L.card := by
    obtain ⟨i,m,j,u,e,pi,pj⟩ := two
    have t (v) (k : v ∈ K) (p : R.charge v = a) : v ∈ L := by
      refine mem_sdiff.mpr ⟨k,fun r => ?_⟩
      obtain ⟨w,b,vw,nw⟩ := (mem_filter.mp r).2
      have := bad v k w b vw nw; have := qhi w; omega
    exact one_lt_card.mpr ⟨i,t _ m pi,j,t _ u pj,e⟩
  have bound : ∑ _ ∈ L, ((K.card : ℤ) - 1 + 2 * a) ≤ ∑ i ∈ L, F i := by
    apply sum_le_sum
    intro i m
    have k := (mem_sdiff.mp m).1
    have d := card_le_card (show K.erase i ⊆ K.filter (R.F.Adj i) from fun j u =>
      mem_filter.mpr ⟨(mem_erase.mp u).2,full i m j (mem_erase.mp u).2 (mem_erase.mp u).1.symm⟩)
    rw [← degIn_card,card_erase_of_mem k] at d
    have := qlo i k
    unfold F; omega
  rw [sum_const,nsmul_eq_mul] at bound
  have eq := delta R (subset_univ K)
  simp only [total,uq] at eq
  have sum : ∑ i ∈ L, F i + ∑ i ∈ H, F i =
      2 * (R.H - R.piPot (univ \ K) + 6 * K.card) := by
    rw [sum_sdiff sub,eq]
    unfold F
    rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_degIn]
    push_cast; ring
  by_cases he : H = ∅
  · simp only [he,sum_empty,card_empty] at sum lh
    interval_cases a <;> norm_num at n <;>
      rw [n] at lh sum bound <;> norm_num at lh sum bound upper ⊢ <;> omega
  obtain ⟨r,mr⟩ := ne_empty_iff_nonempty.mp he
  have ll : L.card ≤ 7 := by
    have cl : R.F.IsClique (↑(insert r L) : Set _) := by
      rw [coe_insert,isClique_insert]
      exact ⟨lcl,fun i m e => (full _ m _ (sub mr) e.symm).symm⟩
    have := clique_size R cl
    rw [card_insert_of_notMem (show r ∉ L from fun e => (mem_sdiff.mp e).2 mr)] at this
    omega
  have large (i) (m : i ∈ H) : 4 + a ≤ R.charge i := by
    obtain ⟨j,k,e,b⟩ := (mem_filter.mp m).2
    have := bad _ (sub m) _ k e b; have := qhi j; omega
  have hs : 2 ≤ H.card := by
    obtain ⟨j,k,e,b⟩ := (mem_filter.mp mr).2
    exact one_lt_card.mpr ⟨r,mr,j,mem_filter.mpr ⟨k,r,sub mr,e.symm,mt Adj.symm b⟩,e⟩
  let B := H.filter (fun i => R.charge i = 5)
  have sb : B ⊆ H := filter_subset _ _
  have deg (i) (m : i ∈ H) : L.card + degIn R.F B i ≤ degIn R.F K i := by
    have d := degIn_sdiff R.F sub i
    have v := card_le_card (show L ⊆ L.filter (R.F.Adj i) from fun j u =>
      mem_filter.mpr ⟨u,(full _ u _ (sub m) (fun e => (mem_sdiff.mp u).2 (e.symm ▸ m))).symm⟩)
    rw [← degIn_card] at v
    have z := mono R sb i
    unfold L at *; omega
  have bo : ∑ _ ∈ H, ((L.card : ℤ) + 12) ≤ ∑ i ∈ H, F i := by
    have few (i) (m : i ∈ B) : B.card - 1 ≤ degIn R.F B i := by
      have d := card_le_card (show B.erase i ⊆ B.filter (R.F.Adj i) by
        intro j u
        obtain ⟨ne,k⟩ := mem_erase.mp u
        refine mem_filter.mpr ⟨k,?_⟩
        by_contra hn
        have := bad _ (sub (sb m)) _ (sub (sb k)) ne.symm hn
        have := (mem_filter.mp m).2; have := (mem_filter.mp k).2; omega)
      rwa [← degIn_card,card_erase_of_mem m] at d
    have cu (i) (m : i ∈ B) : (L.card : ℤ) + 10 + (B.card - 1 : ℕ) ≤ F i := by
      have := few _ m; have := deg _ (sb m); have := (mem_filter.mp m).2
      unfold F; omega
    have cv (i) (m : i ∈ H \ B) : (L.card : ℤ) + 12 ≤ F i := by
      obtain ⟨u,v⟩ := mem_sdiff.mp m
      have := large i u; have := deg _ u
      have ne : R.charge i ≠ 5 := fun e => v (mem_filter.mpr ⟨u,e⟩)
      unfold F; omega
    by_cases p : B.Nonempty
    · obtain ⟨i,mi⟩ := p
      obtain ⟨j,k,e,b⟩ := (mem_filter.mp (sb mi)).2
      have nj := bad _ (sub (sb mi)) _ k e b
      have := (mem_filter.mp mi).2
      have mj : j ∈ H := mem_filter.mpr ⟨k,i,sub (sb mi),e.symm,mt Adj.symm b⟩
      have u : j ∈ H \ B := mem_sdiff.mpr ⟨mj,fun h => by have := (mem_filter.mp h).2; omega⟩
      have big : (L.card : ℤ) + 14 ≤ F j := by have := deg _ mj; unfold F; omega
      rw [← sum_sdiff sb,← sum_sdiff sb,← sum_erase_add _ F u]
      have z := sum_le_sum (s := (H \ B).erase j) fun t m => cv t (mem_erase.mp m).2
      have w := sum_le_sum cu
      rw [sum_const,nsmul_eq_mul] at z w
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      rw [card_erase_of_mem u] at z
      have t := card_pos.mpr ⟨j,u⟩
      rw [Nat.cast_sub t] at z
      have v := card_pos.mpr ⟨i,mi⟩
      rw [Nat.cast_sub v] at w
      have nonneg : (0 : ℤ) ≤ (B.card - (1:ℤ)) * (B.card - (2:ℤ)) := by
        rcases (show B.card = 1 ∨ 2 ≤ B.card by omega) with p|p
        · simp [p]
        exact mul_nonneg (by omega) (by omega)
      push_cast at z w
      linarith
    exact sum_le_sum fun i m => cv _ (mem_sdiff.mpr ⟨m,fun e => p ⟨_,e⟩⟩)
  rw [sum_const,nsmul_eq_mul] at bo
  have := large r mr
  have := qhi r
  interval_cases a <;> interval_cases L.card <;>
    norm_num at n lh bound bo <;> omega

end Fourteen


namespace Fourteen
variable {R : ProperChargedRestriction M} {a b c d z : R.FVert}

private lemma wing (hz : R.IsCUnit z) (ha : R.IsCUnit a)
    (hc : R.IsCUnit c) (hd : R.IsCUnit d)
    (za : R.F.Adj z a) (zc : R.F.Adj z c) (zd : R.F.Adj z d)
    (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (nac : ¬ R.F.Adj a c) (nad : ¬ R.F.Adj a d) :
    Block R {a,z,c,d} ∧ ∀ W, ({a,z,c,d} : Finset _) ⊆ W → 16 ≤ R.piPot W := by
  classical
  have g : Block R {z,c,d} := Block.star hz (by simp [hc,hd]) (by simp [zc,zd])
  have m : z ∈ ({z,c,d} : Finset _) := by simp
  refine ⟨g.extend ha m za.symm,fun W s => ?_⟩
  obtain ⟨A,u,l⟩ := g.add_leaf ha m za.symm (by simp [za.ne',ac,ad])
    (by simp [nac,nad]) (insert_subset_iff.mp s).2 (insert_subset_iff.mp s).1
  have := floor12 R (U := A) (by
    have := card_le_card u; simp [zc.ne,zd.ne,cd] at this; omega)
  omega

private lemma wing_le (hz : R.IsCUnit z) (ha : R.IsCUnit a)
    (hc : R.IsCUnit c) (hd : R.IsCUnit d)
    (za : R.F.Adj z a) (zc : R.F.Adj z c) (zd : R.F.Adj z d)
    (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (nac : ¬ R.F.Adj a c) (nad : ¬ R.F.Adj a d)
    (hh : R.H ≤ 17) (hq : ∀ i, R.charge i ≤ 7)
    (ab : R.F.Adj a b) (bz : b ≠ z) : R.charge a ≤ R.charge b := by
  by_contra! l
  obtain ⟨f,u⟩ := wing hz ha hc hd za zc zd ac ad cd nac nad
  obtain ⟨W,s,_,k⟩ := lower_block R f (show a ∈ ({a,z,c,d} : Finset _) by simp)
    (by simp [ab.ne',bz,show b ≠ c from fun e => nac (e ▸ ab),
      show b ≠ d from fun e => nad (e ▸ ab)]) ab l (fun i => (hq i).trans (by decide))
  have := u _ s; omega

private lemma bowtie (hz : R.IsCUnit z) (ha : R.IsCUnit a) (hb : R.IsCUnit b)
    (hc : R.IsCUnit c) (hd : R.IsCUnit d)
    (za : R.F.Adj z a) (zb : R.F.Adj z b) (zc : R.F.Adj z c) (zd : R.F.Adj z d)
    (ab : R.F.Adj a b) (cd : c ≠ d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (nac : ¬ R.F.Adj a c) (nad : ¬ R.F.Adj a d)
    (nbc : ¬ R.F.Adj b c) (nbd : ¬ R.F.Adj b d)
    (hh : R.H ≤ 17) (hq : ∀ i, R.charge i ≤ 7) (pa : 1 ≤ R.charge a)
    (hs : 12 ≤ R.fVerts.card) : False := by
  classical
  let K := insert a (side R univ {a,z} a)
  have m (i) : i ∈ K ↔ i = a ∨ i ≠ z ∧ R.F.Adj a i := by
    simp only [K,side,mem_insert,mem_filter,mem_sdiff,mem_singleton,mem_univ,true_and]
    grind
  have ak := (m a).mpr (.inl rfl)
  have bk := (m b).mpr (.inr ⟨zb.ne',ab⟩)
  have n : K.card + R.charge a = 11 := by
    have e := sideSize R (subset_univ {a,z}) ha
    rw [uq,twoDeg _ za.ne'] at e
    rw [ite_eq_right (show ¬ R.F.Adj a a by simp),ite_eq_left za] at e
    rw [show K = _ from rfl,card_insert_of_notMem (by simp [side])]
    omega
  have out (i) (e : R.F.Adj a i) (iz : i ≠ z) : i ∉ ({a,z,c,d} : Finset _) := by
    simp [e.ne',iz,show i ≠ c from fun k => nac (k ▸ e),
      show i ≠ d from fun k => nad (k ▸ e)]
  have le (i) (u : i ∈ K) : R.charge a ≤ R.charge i := by
    rcases (m _).mp u with rfl|⟨iz,ai⟩
    · exact le_rfl
    exact wing_le hz ha hc hd za zc zd ac ad cd nac nad hh hq ai iz
  have same := wing_le hz hb hc hd zb zc zd bc bd cd nbc nbd hh hq ab.symm za.ne'
  have n' := card_sdiff_add_card_eq_card (subset_univ K)
  rw [size] at n'
  have lim := floor12 R (U := univ \ K) (by
    have s : ({z,c,d} : Finset _) ⊆ univ \ K := by
      rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
      simp [m,za.ne,ac.symm,ad.symm,nac,nad]
    have := card_le_card s; simp only [card_insert_of_notMem (show z ∉ ({c,d} : Finset _) by simp [zc.ne,zd.ne]),card_pair cd] at this; omega)
  have alt (i) (u : i ∈ K) (j) (v : j ∈ K) (ij : i ≠ j) (no : ¬ R.F.Adj i j) :
      11 + R.charge a ≤ R.charge i + R.charge j := by
    obtain ⟨iz,ai⟩ := ((m i).mp u).resolve_left (by
      intro e; subst i; exact ((m j).mp v).elim ij.symm (fun p => no p.2))
    obtain ⟨jz,aj⟩ := ((m j).mp v).resolve_left (fun e => no (e.symm ▸ ai.symm))
    by_contra! bad
    obtain ⟨f,w⟩ := wing hz ha hc hd za zc zd ac ad cd nac nad
    obtain ⟨W,s,e⟩ := block_pair R f (by omega) hq (by simp) (out _ ai iz) (out _ aj jz)
      ai aj ij no (by omega)
    have := w _ s; have := le i u; have := le j v; omega
  obtain ⟨qa,ex⟩ := exterior_cost R n pa (hq a) le hq alt
    ⟨a,ak,b,bk,ab.ne,rfl,le_antisymm same (le b bk)⟩ (by omega)
  let S := univ \ K
  have zs : z ∈ S := by simp [S,m,za.ne]
  have deg : degIn R.F S z ≤ 2 := by
    rw [degIn_card]
    suffices S.filter (R.F.Adj z) ⊆ {c,d} by
      simpa [card_pair cd] using card_le_card this
    intro i e
    obtain ⟨u,zi⟩ := mem_filter.mp e
    have ni := (mem_sdiff.mp u).2
    by_contra bad
    obtain ⟨f,w⟩ := wing hz hb hc hd zb zc zd bc bd cd nbc nbd
    have ib : i ≠ b := fun e => ni (e.symm ▸ bk)
    have out' : i ∉ ({b,z,c,d} : Finset _) := by
      have := zi.ne'; simp only [mem_insert,mem_singleton] at bad ⊢; tauto
    have no : ¬ R.F.Adj a i := fun e => ni ((m _).mpr (.inr ⟨zi.ne',e⟩))
    obtain ⟨W,t,l⟩ := block_pair R f (by omega) hq (by simp)
      (by simp [ab.ne,za.ne',ac,ad]) out' za zi (fun e => ni (e ▸ ak)) no
      (by have := hq i; omega)
    have := w _ t; omega
  have qz := qeq R S z
  rw [show R.cDemand z = 1 from hz] at qz
  have l := floor12 R (U := S.erase z) (by rw [card_erase_of_mem zs]; unfold S; omega)
  rw [erase R _ _ zs] at l
  change 4 ≤ R.H - R.piPot S at ex
  omega

end Fourteen


namespace Cold
variable {C : TwoLayerCompletion M} {x : M.Vert} (h : C.Cold x)
include h

private lemma high : High M x := by
  classical
  intro K L g f dis z mz zk zl
  obtain ⟨hz,xz⟩ := tm.mp mz
  by_contra! bad
  have bz : M.demand z = 3 := by unfold LoadedMinFailure.IsCenterVert at hz; omega
  have big : 15 ≤ M.verts.card := by
    obtain ⟨i,j,di,dj,xi,xj,_,_,ne,hn⟩ := Group.marks C h.he h.hx h.px ∅ (by simp)
    have := h.load_size di xi
    have := h.load_size dj xj
    obtain ⟨R,mem,l,_,_⟩ := Deletion.plain M h.hx xi xj ne hn
    have n := h.size
    have eq : R.fVerts = univ \ {x,i,j} := by ext; simp [mem]
    have u := Fourteen.floor12 R (U := univ) (by
      rw [Fourteen.size,eq,card_sdiff_of_subset (subset_univ _),card_univ,UnitRoot.size_eq]
      simp [xi.ne,xj.ne,ne]; omega)
    rw [Fourteen.total] at u; omega
  have gg := g
  have ff := f
  obtain ⟨r,a,b,⟨xr,xa,xb,dr,da,db,ra,rb,ab⟩,rfl⟩ := gg
  obtain ⟨s,c,d,⟨xs,xc,xd,ds,dc,dd,sc,sd,cd⟩,rfl⟩ := ff
  have zr := zk r (by simp)
  have zs := zl s (by simp)
  have ne : r ≠ s := fun e => disjoint_left.mp dis (show r ∈ ({r,a,b} : Finset M.Vert) by simp) (by simp [e])
  have miss : ¬ M.Y.Adj r s := h.anti g f dis (by simp) (by simp)
  obtain ⟨R,mem,hh,hq,hd⟩ := Deletion.extra M h.hx hz xz xr xs zr zs ne miss
  have eq : R.fVerts = univ \ {x,r,s} := by ext; simp [mem]
  have n : 12 ≤ R.fVerts.card := by
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,UnitRoot.size_eq]
    simp [xr.ne,xs.ne,ne]; omega
  have q (i) : R.charge i ≤ 7 := by
    rw [hq,Fourteen.twoDeg _ ne]; have := UnitRoot.five M i.val; split_ifs <;> omega
  let Z : R.FVert := ⟨z,(mem _).mpr ⟨xz.ne',zr.ne,zs.ne⟩⟩
  have uz : R.IsCUnit Z := by
    unfold ProperChargedRestriction.IsCUnit; rw [hd]; simp [Z,bz,xz.symm]
  have cu (i : R.FVert) (u : M.IsDoubleVert i.val) (e : M.Y.Adj x i.val)
      (v : M.Y.Adj z i.val) : R.IsCUnit i := by
    unfold ProperChargedRestriction.IsCUnit; rw [hd]; simp [show M.demand i.val = 2 from u,e.symm,v.ne']
  let A : R.FVert := ⟨a,(mem _).mpr ⟨xa.ne',ra.ne',fun e => disjoint_left.mp dis
    (show a ∈ ({r,a,b} : Finset M.Vert) by simp) (by simp [e])⟩⟩
  let B : R.FVert := ⟨b,(mem _).mpr ⟨xb.ne',rb.ne',fun e => disjoint_left.mp dis
    (show b ∈ ({r,a,b} : Finset M.Vert) by simp) (by simp [e])⟩⟩
  let I : R.FVert := ⟨c,(mem _).mpr ⟨xc.ne',fun e => disjoint_left.mp dis.symm
    (show c ∈ ({s,c,d} : Finset M.Vert) by simp) (by simp [e]),sc.ne'⟩⟩
  let J : R.FVert := ⟨d,(mem _).mpr ⟨xd.ne',fun e => disjoint_left.mp dis.symm
    (show d ∈ ({s,c,d} : Finset M.Vert) by simp) (by simp [e]),sd.ne'⟩⟩
  have za := zk a (by simp)
  have zb := zk b (by simp)
  have zc := zl c (by simp)
  have zd := zl d (by simp)
  have ua := cu A da xa za
  have ub := cu B db xb zb
  have ui := cu I dc xc zc
  have uj := cu J dd xd zd
  have ab' : A ≠ B := fun e => ab (congrArg Subtype.val e)
  have ij : I ≠ J := fun e => cd (congrArg Subtype.val e)
  have cross (i j : R.FVert) (m : i.val ∈ ({r,a,b} : Finset M.Vert))
      (l : j.val ∈ ({s,c,d} : Finset M.Vert)) : i ≠ j ∧ ¬ R.F.Adj i j :=
    ⟨fun e => disjoint_left.mp dis m (e.symm ▸ l),h.anti g f dis m l⟩
  obtain ⟨ai,nai⟩ := cross A I (by simp [A]) (by simp [I])
  obtain ⟨aj,naj⟩ := cross A J (by simp [A]) (by simp [J])
  obtain ⟨bi,nbi⟩ := cross B I (by simp [B]) (by simp [I])
  obtain ⟨bj,nbj⟩ := cross B J (by simp [B]) (by simp [J])
  by_cases e : R.F.Adj A B
  · have pa : 1 ≤ R.charge A := by
      rw [hq,Fourteen.twoDeg _ ne]; simp [A,ra,za.ne']; omega
    exact Fourteen.bowtie uz ua ub ui uj za zb zc zd e ij ai aj bi bj nai naj nbi nbj
      (by omega) q pa n
  have := Fourteen.fork uz ui uj ua ub zc zd za zb ij ai.symm bi.symm aj.symm bj.symm
    ab' (mt Adj.symm nai) (mt Adj.symm nbi) (mt Adj.symm naj) (mt Adj.symm nbj) e
  omega

end Cold


namespace Fourteen
variable {R : ProperChargedRestriction M} {a b c v d : R.FVert}

-- A connected triple with a leaf already uses at least sixteen units of
-- potential. The edge between the other two vertices is immaterial.
private lemma one_leaf (ua : R.IsCUnit a) (ub : R.IsCUnit b) (uc : R.IsCUnit c)
    (uv : R.IsCUnit v) (ac : R.F.Adj a c) (av : R.F.Adj a v) (bv : R.F.Adj b v)
    (cv : c ≠ v) (ab : a ≠ b) (bc : b ≠ c)
    (nab : ¬ R.F.Adj a b) (nbc : ¬ R.F.Adj b c) :
    Block R {b,a,c,v} ∧ ∀ W, ({b,a,c,v} : Finset _) ⊆ W → 16 ≤ R.piPot W := by
  classical
  have g : Block R {a,c,v} := Block.star ua (by simp [uc,uv]) (by simp [ac,av])
  have m : v ∈ ({a,c,v} : Finset _) := by simp
  refine ⟨g.extend ub m bv,fun W s => ?_⟩
  obtain ⟨A,u,l⟩ := g.add_leaf ub m bv (by simp [ab.symm,bc,bv.ne])
    (by simp [mt Adj.symm nab,nbc]) (insert_subset_iff.mp s).2 (insert_subset_iff.mp s).1
  have := floor12 R (U := A) (by
    have := card_le_card u; simp [ac.ne,av.ne,cv] at this; omega)
  omega

private lemma two_leaves (ua : R.IsCUnit a) (ub : R.IsCUnit b) (uc : R.IsCUnit c)
    (uv : R.IsCUnit v) (ud : R.IsCUnit d) (ac : R.F.Adj a c) (av : R.F.Adj a v)
    (bv : R.F.Adj b v) (bd : R.F.Adj b d)
    (cv : c ≠ v) (ab : a ≠ b) (bc : b ≠ c) (ad : a ≠ d) (cd : c ≠ d) (dv : d ≠ v)
    (nab : ¬ R.F.Adj a b) (nbc : ¬ R.F.Adj b c) (nad : ¬ R.F.Adj a d)
    (ncd : ¬ R.F.Adj c d) (ndv : ¬ R.F.Adj d v) : 20 ≤ R.H := by
  classical
  obtain ⟨g,l⟩ := one_leaf ua ub uc uv ac av bv cv ab bc nab nbc
  obtain ⟨W,s,p⟩ := g.add_leaf ud (mem_insert_self _ _) bd.symm
    (by simp [bd.ne',ad.symm,cd.symm,dv])
    (by simp [mt Adj.symm nad,mt Adj.symm ncd,ndv]) (subset_univ _) (mem_univ _)
  rw [total] at p
  have := l _ s
  omega

end Fourteen

namespace Cold
variable {C : TwoLayerCompletion M} {x a b c d v : M.Vert} {K L O : Finset M.Vert}

private structure Chain (M : LoadedMinFailure D) (x a b c v : M.Vert) : Prop where
  ha : Near M x a
  hb : Near M x b
  hc : Near M x c
  uv : M.IsUnitVert v
  vx : v ≠ x
  ac : M.Y.Adj a c
  av : M.Y.Adj a v
  bv : M.Y.Adj b v
  ab : a ≠ b
  bc : b ≠ c
  nab : ¬ M.Y.Adj a b
  nbc : ¬ M.Y.Adj b c

private lemma Chain.nv (p : Chain M x a b c v) {i} (u : Near M x i) : i ≠ v :=
  fun e => nonunit u.1 (e.symm ▸ p.uv)

variable (h : C.Cold x)
include h

private lemma leaf_pair (p : Chain M x a b c v) (q : Chain M x b a d v)
    (cd : c ≠ d) (ncd : ¬ M.Y.Adj c d) : M.Y.Adj d v := by
  classical
  by_contra ndv
  let S : Finset M.Vert := {a,b,c,d,v}
  obtain ⟨i,j,_,_,xi,xj,ni,nj,ij,miss⟩ := Group.marks C h.he h.hx h.px S (by
    simp [S,p.ab,p.ac.ne,q.bc,p.av.ne,p.bc,q.ac.ne,p.bv.ne,cd,p.nv p.hc,p.nv q.hc])
  obtain ⟨R,mem,hi,_,hd⟩ := Deletion.plain M h.hx xi xj ij miss
  let f (w) (m : w ∈ S) (n : w ≠ x) : R.FVert :=
    ⟨w,(mem w).mpr ⟨n,fun e => ni (e ▸ m),fun e => nj (e ▸ m)⟩⟩
  let A := f a (by simp [S]) p.ha.2.ne'
  let B := f b (by simp [S]) p.hb.2.ne'
  let I := f c (by simp [S]) p.hc.2.ne'
  let J := f d (by simp [S]) q.hc.2.ne'
  let Y := f v (by simp [S]) p.vx
  have unit (u : R.FVert) (n : Near M x u.val) : R.IsCUnit u := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [show M.demand u.val = 2 from n.1,n.2.symm]
  have uy : R.IsCUnit Y := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [Y,f,show M.demand v = 1 from p.uv,mt Adj.symm (h.hx.2 _ p.uv)]
  have := Fourteen.two_leaves (unit A p.ha) (unit B p.hb) (unit I p.hc) uy (unit J q.hc)
    p.ac p.av p.bv q.ac (fun e => p.nv p.hc (congrArg Subtype.val e))
    (fun e => p.ab (congrArg Subtype.val e)) (fun e => p.bc (congrArg Subtype.val e))
    (fun e => q.bc (congrArg Subtype.val e)) (fun e => cd (congrArg Subtype.val e))
    (fun e => p.nv q.hc (congrArg Subtype.val e)) p.nab p.nbc q.nbc ncd ndv
  omega

private lemma two_pairs (p : Chain M x a b c v) (q : Chain M x b a d v)
    (cd : c ≠ d) (ncd : ¬ M.Y.Adj c d) : False := by
  classical
  have dv := h.leaf_pair p q cd ncd
  have cv := h.leaf_pair q p cd.symm (mt Adj.symm ncd)
  have high {a b c} (p : Chain M x a b c v) (cv : M.Y.Adj c v) :
      2 ≤ M.load a ∧ 2 ≤ M.load c :=
    ⟨diamond_high h.hx p.uv p.ha.1 p.hc.1 p.vx.symm p.ha.2 p.hc.2 p.av.symm cv.symm p.ac,
     diamond_high h.hx p.uv p.hc.1 p.ha.1 p.vx.symm p.hc.2 p.ha.2 cv.symm p.av.symm p.ac.symm⟩
  obtain ⟨pa,pc⟩ := high p cv
  have pb := (high q dv).1
  obtain ⟨R,mem,hi,hq,hd⟩ := Deletion.plain M h.hx p.ha.2 p.hb.2 p.ab p.nab
  have n : 11 ≤ (univ : Finset R.FVert).card := by
    rw [Fourteen.size,show R.fVerts = univ \ {x,a,b} by ext; simp [mem],
      card_sdiff_of_subset (subset_univ _),card_univ,UnitRoot.size_eq]
    simp [p.ha.2.ne,p.hb.2.ne,p.ab]
    have := h.size; omega
  let I : R.FVert := ⟨c,(mem _).mpr ⟨p.hc.2.ne',p.ac.ne',p.bc.symm⟩⟩
  let Y : R.FVert := ⟨v,(mem _).mpr ⟨p.vx,p.av.ne',p.bv.ne'⟩⟩
  have ui : R.IsCUnit I := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [I,show M.demand c = 2 from p.hc.1,p.hc.2.symm]
  have uy : R.IsCUnit Y := by
    unfold ProperChargedRestriction.IsCUnit
    rw [hd]; simp [Y,show M.demand v = 1 from p.uv,mt Adj.symm (h.hx.2 _ p.uv)]
  have sm : Fourteen.Small R univ := by
    refine ⟨by rw [Fourteen.total]; omega,fun i _ => ?_⟩
    rw [Fourteen.uq,hq,Fourteen.twoDeg _ p.ab]
    have := UnitRoot.five M i.val; split_ifs <;> omega
  have neg : 3 ≤ Fourteen.q R univ I := by
    rw [Fourteen.uq,hq,Fourteen.twoDeg _ p.ab]
    simp [I,p.ac,p.nbc]; omega
  have := (Fourteen.heavy_side R (by omega) sm (mem_univ _) (mem_univ _) ui uy cv neg).2.1
  omega


omit h in
private def Off (K : Finset M.Vert) (a b c : M.Vert) : Prop :=
  a ∉ K ∧ b ∉ K ∧ c ∉ K

omit h in
private lemma Chain.pressure (p : Chain M x a b c v)
    (R : ProperChargedRestriction M) (m : a ∈ R.fVerts) (n : b ∈ R.fVerts)
    (l : c ∈ R.fVerts) (u : v ∈ R.fVerts)
    (cu : ∀ i : R.FVert, i.val = a ∨ i.val = b ∨ i.val = c ∨ i.val = v → R.IsCUnit i) :
    16 ≤ R.H := by
  let A : R.FVert := ⟨a,m⟩
  let B : R.FVert := ⟨b,n⟩
  let I : R.FVert := ⟨c,l⟩
  let Y : R.FVert := ⟨v,u⟩
  have g := (Fourteen.one_leaf (cu A (by simp [A])) (cu B (by simp [B])) (cu I (by simp [I]))
    (cu Y (by simp [Y])) p.ac p.av p.bv (fun e => p.nv p.hc (congrArg Subtype.val e))
    (fun e => p.ab (congrArg Subtype.val e)) (fun e => p.bc (congrArg Subtype.val e))
    p.nab p.nbc).2 univ (subset_univ _)
  rwa [Fourteen.total] at g

private lemma cluster (p : Chain M x a b c v) (g : Trio M x K) (off : Off K a b c) :
    Group.Cluster M x K := by
  classical
  refine ⟨h.hx.1,g.card.ge,fun i m => (g.near _ m).1,fun i m => (g.near _ m).2,?_⟩
  by_contra bad
  have q := g
  obtain ⟨r,s,t,⟨xr,xs,xt,dr,_,_,rs,rt,st⟩,rfl⟩ := q
  have miss : ¬ M.Y.Adj s t := fun e => bad (by simp [isClique_insert,rs,rt,e])
  obtain ⟨R,_,_,hh,mem,_,dem⟩ := Deletion.common M h.hx.1 dr xr xs xt rs rt st miss
  have m (i) (ix : i ≠ x) (n : i ∉ ({r,s,t} : Finset M.Vert)) : i ∈ R.fVerts := by
    rw [mem]; simp only [mem_insert,mem_singleton,not_or] at n; exact ⟨ix,n⟩
  have vn : v ∉ ({r,s,t} : Finset M.Vert) := fun u => nonunit (g.near _ u).1 p.uv
  have low := p.pressure R (m a p.ha.2.ne' off.1) (m b p.hb.2.ne' off.2.1)
    (m c p.hc.2.ne' off.2.2) (m v p.vx vn) (by
      intro i e
      unfold ProperChargedRestriction.IsCUnit
      rw [dem,Fourteen.twoDeg _ xr.ne]
      have near (j) (u : Near M x j) (o : j ∉ ({r,s,t} : Finset M.Vert)) :
          ¬ M.Y.Adj r j := fun e => o (h.closed g r (by simp) _ u.1 u.2 e)
      have rv : ¬ M.Y.Adj r v := fun e => off.1
        ((h.shared g p.uv p.vx r (by simp) e.symm p.ha p.av.symm).symm ▸
          (show r ∈ ({r,s,t} : Finset M.Vert) by simp))
      rcases e with e|e|e|e <;> rw [e]
      · simp [show M.demand a = 2 from p.ha.1,p.ha.2,near _ p.ha off.1]
      · simp [show M.demand b = 2 from p.hb.1,p.hb.2,near _ p.hb off.2.1]
      · simp [show M.demand c = 2 from p.hc.1,p.hc.2,near _ p.hc off.2.2]
      simp [show M.demand v = 1 from p.uv,h.hx.2 _ p.uv,rv])
  omega

private lemma avoid_unit (p : Chain M x a b c v) (g : Trio M x K) (off : Off K a b c)
    (i) (m : i ∈ K) : ¬ M.Y.Adj i v := by
  intro e
  have eq := h.shared g p.uv p.vx i m e.symm p.ha p.av.symm
  exact off.1 (eq.symm ▸ m)



variable {r s t j : M.Vert}

-- For a partial exterior contact at a light triangle, the three marks
-- leave no room for a fourth vertex in the potential witness.
private lemma small_witness (g : Trio M x K) (k : Group.Cluster M x K)
    (away : Group.Away M x K t) (hr : r ∈ K) (hj : j ∈ K)
    (miss : ¬ M.Y.Adj r s) (hit : M.Y.Adj j s) (ns : s ∉ K) (low : M.load j = 0)
    {U A : Finset M.Vert} (w : Cut.Witness M {r,t,s} {x,j} U A)
    (xu : x ∈ U) (ku : K.erase r ⊆ U) (limit : M.potential A ≤ 17) :
    A.card ≤ 3 := by
  classical
  by_contra! big
  have jr : j ≠ r := fun e => miss (e ▸ hit)
  have rt : r ≠ t := fun e => away.2.1 (e ▸ hr)
  have rs : r ≠ s := fun e => ns (e ▸ hr)
  have rn : r ∉ A := fun m => disjoint_left.mp w.dis m (by simp)
  have tn : t ∉ A := fun m => disjoint_left.mp w.dis m (by simp)
  have sn : s ∉ A := fun m => disjoint_left.mp w.dis m (by simp)
  obtain ⟨i,hi,ir,ij⟩ := Group.third k (i := r) (j := j)
  have ja := w.sub (ku (mem_erase.mpr ⟨jr,hj⟩))
  have ia := w.sub (ku (mem_erase.mpr ⟨ir,hi⟩))
  have ji := k.clique hj hi ij.symm
  have xj := k.spoke _ hj
  have xi := k.spoke _ hi
  obtain ⟨_,unit,cl⟩ := Cut.tight h.hx (k.spoke _ hr) away.1 rt (away.2.2 _ hr)
    rn tn xj xi (k.doubles _ hj) (k.doubles _ hi) ji (w.sub xu) ja ia big limit
    (Nat.le_add_left_of_le (Cut.degree_two (mem_sdiff.mpr ⟨mem_univ _,rn⟩)
      (mem_sdiff.mpr ⟨mem_univ _,sn⟩) rs (k.clique hj hr jr) hit))
    (by rw [g.card]; decide : K.card ≤ 6) hj (fun _ _ => h.closed g _ hj _)
  have extra : ¬ A ⊆ insert x (K.erase r) := by
    intro sub
    have n := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_erase_of_mem hr,g.card] at n
    omega
  obtain ⟨y,ya,yn⟩ := not_subset.mp extra
  have yr : y ≠ r := fun e => rn (e ▸ ya)
  simp only [mem_insert,not_or] at yn
  have yk : y ∉ K := fun e => yn.2 (mem_erase.mpr ⟨yr,e⟩)
  have ym := mem_erase.mpr ⟨yn.1,ya⟩
  have yj := cl ym (mem_erase.mpr ⟨xj.ne',ja⟩) (fun e => yk (e.symm ▸ hj))
  have yi := cl ym (mem_erase.mpr ⟨xi.ne',ia⟩) (fun e => yk (e.symm ▸ hi))
  have d := unit y ya yn.1
  by_cases yx : M.Y.Adj y x
  · rw [ite_eq_left yx] at d
    exact yk (h.closed g _ hj _ (by unfold LoadedMinFailure.IsDoubleVert; omega) yx.symm yj.symm)
  rw [ite_eq_right yx,sub_zero] at d
  have := diamond_high h.hx d (k.doubles _ hj) (k.doubles _ hi) (Ne.symm yn.1) xj xi yj yi ji
  omega

private lemma loaded (p : Chain M x a b c v) (g : Trio M x K) (off : Off K a b c)
    (u : Near M x t) (nt : t ∉ K) (ta : t ≠ a) (tb : t ≠ b) (tc : t ≠ c)
    (j₀) (m₀ : j₀ ∈ K) : 1 ≤ M.load j₀ := by
  classical
  by_contra! bad
  have k := h.cluster p g off
  have away : Group.Away M x K t :=
    ⟨u.2,nt,fun i m e => nt (h.closed g _ m _ u.1 u.2 e)⟩
  have low (i) (m : i ∈ K) : M.load i = 0 := by
    have := Group.uniform k away m₀ (by omega) i m; omega
  refine h.tri (Group.triangle C k h.he (fun i _ => by rw [h.px]; omega) ⟨j₀,m₀,by omega⟩
    (h.closed g) ?_)
  intro j hj s sx ns hit r hr
  by_contra miss
  have xs : ¬ M.Y.Adj x s := fun e => miss (Group.full k hj e ns hit r hr)
  have rt : r ≠ t := fun e => nt (e ▸ hr)
  have rs : r ≠ s := fun e => ns (e ▸ hr)
  have ts : t ≠ s := fun e => xs (e ▸ u.2)
  obtain ⟨U,A,w,xu,ku,lim⟩ := Group.partial_marks k away hr hj (by rw [low _ hr]; omega)
    (by rw [low _ hr]; omega) ns sx miss hit {x,j} (by simp) (by simp)
    (by simp [k.spoke _ hj]) (by simp)
  have bound := h.small_witness g k away hr hj miss hit ns (low _ hj) w xu ku (by omega)
  have sub : insert x (K.erase r) ⊆ U := insert_subset xu ku
  have n : (insert x (K.erase r)).card = 3 := by
    rw [card_insert_of_notMem (fun e => Group.not_mem k (mem_of_mem_erase e)),
      card_erase_of_mem hr,g.card]
  have le := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by have := card_le_card w.sub; omega)
  have floor := (Group.iso_potential h.hx (k.spoke _ hr) away.1 rt (away.2.2 _ hr) xu
    (fun m => disjoint_left.mp w.dis (w.sub m) (by simp))
    (fun m => disjoint_left.mp w.dis (w.sub m) (by simp))).1 (by omega)
  obtain ⟨R,_,mem,hi,_,hd⟩ := w.residual (by simp [rt,rs,ts]) (by simp [rt,rs,ts])
  rw [card_insert_of_notMem (by simp [rt,rs]),card_pair ts,← Nat.cast_sum] at hi
  have inR (i) (ix : i ≠ x) (ik : i ∉ K) (it : i ≠ t) (is' : i ≠ s) : i ∈ R.fVerts := by
    have ir : i ≠ r := fun e => ik (e.symm ▸ hr)
    rw [mem,← eq]; simp [ix,ik,ir,it,is']
  have cu (i : R.FVert) (ix : i.val ≠ x) (ik : i.val ∉ K)
      (anti : ∀ y ∈ K, ¬ M.Y.Adj i.val y)
      (b : M.demand i.val - (if M.Y.Adj i.val x then 1 else 0) = 1) : R.IsCUnit i := by
    have ij : i.val ≠ j := fun e => ik (e.symm ▸ hj)
    unfold ProperChargedRestriction.IsCUnit
    rw [hd,← eq,UnitRoot.degIn_sum,sum_insert (fun e => Group.not_mem k (mem_of_mem_erase e)),
      sum_eq_zero (f := fun y => if M.Y.Adj i.val y then (1:ℕ) else 0)
        (fun y m => ite_eq_right (anti _ (mem_of_mem_erase m)))]
    simpa [ix,ij] using b
  have vn : v ∉ K := fun e => nonunit (k.doubles _ e) p.uv
  have vs : v ≠ s := fun e => h.avoid_unit p g off j hj (e.symm ▸ hit)
  have ar (i) (ni : Near M x i) (ik : i ∉ K) (it : t ≠ i) : i ∈ R.fVerts :=
    inR i ni.2.ne' ik it.symm (fun e => xs (e ▸ ni.2))
  have cut (i : R.FVert) (ni : Near M x i.val) (ik : i.val ∉ K) : R.IsCUnit i :=
    cu i ni.2.ne' ik (fun _ m e => ik (h.closed g _ m _ ni.1 ni.2 e.symm))
      (by simp [show M.demand i.val = 2 from ni.1,ni.2.symm])
  have cost := p.pressure R (ar _ p.ha off.1 ta) (ar _ p.hb off.2.1 tb)
    (ar _ p.hc off.2.2 tc) (inR v p.vx vn (p.nv u).symm vs) (by
      intro i e
      rcases e with e|e|e|e
      · exact cut i (e.symm ▸ p.ha) (e.symm ▸ off.1)
      · exact cut i (e.symm ▸ p.hb) (e.symm ▸ off.2.1)
      · exact cut i (e.symm ▸ p.hc) (e.symm ▸ off.2.2)
      refine cu i (by rw [e]; exact p.vx) (by rwa [e]) ?_ ?_
      · intro y m; rw [e]; exact mt Adj.symm (h.avoid_unit p g off y m)
      simp [e,show M.demand v = 1 from p.uv,mt Adj.symm (h.hx.2 _ p.uv)])
  omega



private lemma last_layout (p : Chain M x a b c v) (tips : C.Tips x a b)
    (g : Trio M x K) (ok : Off K a b c) (f : Trio M x O) (oo : Off O a b c)
    (dis : Disjoint K O) (o : cost C x a b O = 0) (k : cost C x a b K = 2)
    (n : (T M x).card = 2) : False := by
  classical
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < K.card by rw [g.card]; decide)
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < O.card by rw [f.card]; decide)
  have diff {u A} (m : u ∈ A) (q : Off A a b c) : u ≠ a ∧ u ≠ b ∧ u ≠ c :=
    ⟨fun e => q.1 (e ▸ m),fun e => q.2.1 (e ▸ m),fun e => q.2.2 (e ▸ m)⟩
  obtain ⟨ja,jb,jc⟩ := diff mj oo
  obtain ⟨ia,ib,ic⟩ := diff mi ok
  have pos := h.loaded p g ok (f.near j mj) (disjoint_left.mp dis.symm mj) ja jb jc
  have pos' := h.loaded p f oo (g.near i mi) (disjoint_left.mp dis mi) ia ib ic j mj
  have cv : M.Y.Adj c v := by
    by_contra miss
    have ij : i ≠ j := fun e => disjoint_left.mp dis mi (e.symm ▸ mj)
    have := Group.end_cost h.hx p.ha.1 p.hb.1 p.hc.1 p.ha.2 p.hb.2 p.hc.2
      p.uv p.vx p.av p.bv p.ac p.ab p.bc p.nab miss (g.near _ mi).2 (f.near _ mj).2
      ij (h.anti g f dis mi mj) ia.symm ib.symm ic.symm ja.symm jb.symm jc.symm
    have := pos i mi; omega
  have pa := diamond_high h.hx p.uv p.ha.1 p.hc.1 p.vx.symm p.ha.2 p.hc.2
    p.av.symm cv.symm p.ac
  have pc := diamond_high h.hx p.uv p.hc.1 p.ha.1 p.vx.symm p.hc.2 p.ha.2
    cv.symm p.av.symm p.ac.symm
  have deg := tips.degree _ p.hc.2
  simp only [p.ac.ne',p.bc.symm,ite_false,add_zero] at deg
  obtain ⟨z,cz,za⟩ := C.rim_other (b := a) deg.ge
  obtain ⟨_,xz,adj⟩ := C.rim_adj cz
  have hz : M.IsCenterVert z := by
    apply (Group.types h.hx xz).resolve_left
    intro dz
    have w : Trio M x {c,a,z} := ⟨c,a,z,⟨p.hc.2,p.ha.2,xz,p.hc.1,p.ha.1,dz,
      p.ac.symm,adj,za.symm⟩,rfl⟩
    exact p.ab (h.shared w p.uv p.vx a (by simp) p.av.symm p.hb p.bv.symm).symm
  have mz := tm.mpr (And.intro hz xz)
  obtain ⟨y,my,yz⟩ := exists_mem_ne (by omega : 1 < (T M x).card) z
  have ts : T M x = {y,z} := (eq_of_subset_of_card_le
    (insert_subset my (singleton_subset_iff.mpr mz)) (by rw [n,card_pair yz])).symm
  have po : Piece M x O := ⟨⟨fun u m => xm.mpr (f.near _ m),h.closed f⟩,⟨j,mj⟩,.inr f⟩
  have bound := h.once po o g dis k yz ts
  rw [cost,ts,sum_pair yz,ite_eq_right ok.1,ite_eq_right ok.2.1] at k
  obtain ⟨r,mr,zr⟩ := hit (by omega : 1 ≤ degIn (C.linksAt x) K z)
  have r' := g.near _ mr
  obtain ⟨ra,_,rc⟩ := diff mr ok
  have cr : ¬ M.Y.Adj c r := fun e => ok.2.2 (h.closed g r mr c p.hc.1 p.hc.2 e.symm)
  have := pos r mr
  have := Group.extra_edge C h.he h.hx (by rw [h.px]; decide) hz xz p.hc.2 r'.2
    adj.symm zr rc.symm cr (by omega) p.ha.1 p.ha.2 p.ac ra.symm cv.ne' (p.nv r').symm
    p.av (.inr ⟨p.uv,p.vx⟩)
  omega



omit h in
private lemma flip (t : C.Tips x a b) : C.Tips x b a := by
  refine ⟨fun i e => ?_,fun db da => ?_⟩
  · have := t.degree _ e; omega
  obtain ⟨ne,v,u,av,bv,vx⟩ := t.shared da db
  exact ⟨ne.symm,v,u,bv,av,vx⟩

omit h in
private lemma swap (K : Finset M.Vert) : cost C x b a K = cost C x a b K := by
  unfold cost; omega

private lemma endpoint (t : C.Tips x a b)
    (k : Piece M x K) (l : Piece M x L) (ak : a ∈ K) (bl : b ∈ L)
    (dis : Disjoint K L) (nk : K.card = 2) (ck : cost C x a b K = 2)
    (uv : M.IsUnitVert v) (vx : v ≠ x) (av : M.Y.Adj a v) (bv : M.Y.Adj b v) :
    ∃ c ∈ K, Chain M x a b c v := by
  classical
  obtain ⟨c,m,ca⟩ := exists_mem_ne (by omega : 1 < K.card) a
  have eq : ({a,c} : Finset M.Vert) = K :=
    eq_of_subset_of_card_le (insert_subset ak (singleton_subset_iff.mpr m))
      (by rw [nk,card_pair ca.symm])
  have edge : (C.linksAt x).Adj a c := by
    by_contra no
    have s := h.count t k.toPart
    rw [nk,ck,← eq,← UnitRoot.handshake_in] at s
    simp [Fourteen.twoDeg _ ca.symm,ca.symm,no,mt Adj.symm no] at s
  have ha := xm.mp (k.sub ak)
  have hb := xm.mp (l.sub bl)
  have hc := xm.mp (k.sub m)
  have out := disjoint_left.mp dis.symm bl
  exact ⟨c,m,ha,hb,hc,uv,vx,(C.rim_adj edge).2.2,av,bv,fun e => out (e ▸ ak),
    fun e => out (e.symm ▸ m),fun e => out (k.cl _ ak _ hb.1 hb.2 e),
    fun e => out (k.cl _ m _ hb.1 hb.2 e.symm)⟩

private lemma finish_pieces (t : C.Tips x a b)
    (k : Piece M x K) (l : Piece M x L) (ak : a ∈ K) (bl : b ∈ L)
    (dis : Disjoint K L) (nk : K.card = 2) (nl : L.card ≤ 2)
    (ck : cost C x a b K = 2) (cl : cost C x a b L = 2)
    {P : Finset M.Vert} (p : Piece M x P) (f : Piece M x O)
    (pk : Disjoint P K) (pl : Disjoint P L) (ok : Disjoint O K) (ol : Disjoint O L)
    (po : Disjoint P O) (cp : cost C x a b P = 2) (co : cost C x a b O = 0)
    (n : 9 ≤ K.card + L.card + P.card + O.card) (tn : (T M x).card = 2) : False := by
  obtain ⟨_,v,uv,av,bv,vx⟩ := t.shared (xm.mp (k.sub ak)).1 (xm.mp (l.sub bl)).1
  obtain ⟨c,mc,g⟩ := h.endpoint t k l ak bl dis nk ck uv vx av bv
  by_cases two : L.card = 2
  · obtain ⟨d,md,q⟩ := h.endpoint (flip t) l k bl ak dis.symm two
      ((swap _).trans cl) uv vx bv av
    have cd : c ≠ d := fun e => disjoint_left.mp dis mc (e.symm ▸ md)
    exact h.two_pairs g q cd (fun e => disjoint_left.mp dis
      (k.cl _ mc _ q.hc.1 q.hc.2 e) md)
  have := p.le
  have := f.le
  exact h.last_layout g t (p.small.resolve_left (by omega))
    ⟨disjoint_left.mp pk.symm ak,disjoint_left.mp pl.symm bl,disjoint_left.mp pk.symm mc⟩
    (f.small.resolve_left (by omega))
    ⟨disjoint_left.mp ok.symm ak,disjoint_left.mp ol.symm bl,disjoint_left.mp ok.symm mc⟩
    po co cp tn

private lemma double_ends (t : C.Tips x a b) (ma : a ∈ X M x) (mb : b ∈ X M x) : False := by
  classical
  obtain ⟨O,f,o⟩ := h.base t
  have no := f.le
  have na : a ∉ O := by unfold cost at o; intro m; rw [ite_eq_left m] at o; omega
  have nb : b ∉ O := by unfold cost at o; intro m; rw [ite_eq_left m] at o; omega
  let W := X M x \ O
  have w : Part M x W := all.diff f.toPart
  have room : Room C x a b W := h.room f o disjoint_sdiff_self_left
  have nw : W.card = (X M x).card - O.card := card_sdiff_of_subset f.sub
  obtain ⟨nx,nt,_⟩ := h.sizes
  have cw : cost C x a b W ≤ 2 * (T M x).card + 2 := by
    have e := minus (C := C) (x := x) (a := a) (b := b) f.sub
    have r := C.rim_sum (x := x) (X := X M x) (T := T M x)
    rw [cost,ite_eq_left ma,ite_eq_left mb] at e
    unfold W; omega
  obtain ⟨K,k,ak,sk⟩ := h.piece w (mem_sdiff.mpr ⟨ma,na⟩)
  have nk := h.few t ma mb k ak
  have e₁ := minus (C := C) (x := x) (a := a) (b := b) sk
  have n₁ := card_sdiff_of_subset sk
  have ck : 2 ≤ cost C x a b K := by
    have := h.count t k.toPart
    have := room K k sk; omega
  have bk : b ∉ K := by
    intro m
    have en := h.space t (w.diff k.toPart) (fun A p s => room A p (s.trans sdiff_subset))
    have parity := h.count t k.toPart
    have eq : cost C x a b K = 2 := by omega
    have xn : x ∉ K := fun e => (xm.mp (k.sub e)).2.ne rfl
    have zero' : cost C x x x K = 0 := by
      simp only [cost,ak,m,xn,ite_true,ite_false] at eq ⊢
      omega
    obtain ⟨i,mi⟩ := f.pos
    obtain ⟨j,mj⟩ := card_pos.mp (by omega : 0 < (W \ K).card)
    obtain ⟨jw,jk⟩ := mem_sdiff.mp mj
    obtain ⟨jx,jo⟩ := mem_sdiff.mp (show j ∈ X M x \ O from jw)
    exact C.rim_two h.he (xm.mp (f.sub mi)).2 (xm.mp ma).2 (xm.mp jx).2
      (· ∈ O) (· ∈ K) (h.zero f.toPart o) (h.zero k.toPart zero') mi ak na jo jk
  obtain ⟨L,l,bl,sl⟩ := h.piece (w.diff k.toPart) (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mb,nb⟩,bk⟩)
  have nl := h.few (flip t) mb ma l bl
  have e₂ := minus (C := C) (x := x) (a := a) (b := b) sl
  have n₂ := card_sdiff_of_subset sl
  have cl : 2 ≤ cost C x a b L := by
    have := h.count t l.toPart
    have := room L l (sl.trans sdiff_subset); omega
  let Y := (W \ K) \ L
  have y : Part M x Y := (w.diff k.toPart).diff l.toPart
  have sy : Y ⊆ W := sdiff_subset.trans sdiff_subset
  have yr : Room C x a b Y := fun A p s => room A p (s.trans sy)
  have ny : 2 ≤ Y.card := by unfold Y; omega
  have cy : cost C x a b Y ≤ 2 := by unfold Y; omega
  obtain ⟨i,mi⟩ := card_pos.mp (by omega : 0 < Y.card)
  obtain ⟨P,p,_,sp⟩ := h.piece y mi
  have cp : 2 ≤ cost C x a b P := by
    have := h.count t p.toPart
    have := yr P p sp; omega
  have e₃ := minus (C := C) (x := x) (a := a) (b := b) sp
  have rest := h.space t (y.diff p.toPart) (fun A g s => yr A g (s.trans sdiff_subset))
  rw [card_sdiff_of_subset sp] at rest
  have np := p.le
  have ok : Disjoint O K := Disjoint.mono_right sk disjoint_sdiff_self_left.symm
  have ol : Disjoint O L := Disjoint.mono_right (sl.trans sdiff_subset) disjoint_sdiff_self_left.symm
  have pk : Disjoint P K := Disjoint.mono_left (sp.trans sdiff_subset) disjoint_sdiff_self_left
  have pl : Disjoint P L := Disjoint.mono_left sp disjoint_sdiff_self_left
  have po : Disjoint P O := Disjoint.mono_left (sp.trans sy) disjoint_sdiff_self_left
  have kl : Disjoint K L := Disjoint.mono_right sl disjoint_sdiff_self_left.symm
  unfold Y at rest e₃
  by_cases two : K.card = 2
  · exact h.finish_pieces t k l ak bl kl two nl (by omega) (by omega)
      p f pk pl ok ol po (by omega) o (by omega) (by omega)
  exact h.finish_pieces (flip t) l k bl ak kl.symm (by omega) nk
    ((swap _).trans (by omega)) ((swap _).trans (by omega))
    p f pl pk ol ok po ((swap _).trans (by omega)) ((swap _).trans o) (by omega) (by omega)


end Cold

private lemma unloaded : C.UnloadedCases := by
  intro x he hx hp _
  apply or_iff_not_imp_left.mpr
  intro np
  apply or_iff_not_imp_left.mpr
  intro nt nd
  have g : C.Cold x := ⟨he,hx,hp,np,nt⟩
  obtain ⟨a,b,t,alt⟩ := C.tips he hx
  exact g.regular g.high nd t (alt.imp_left fun m => m.2.2)
    (fun ends => g.double_ends t ends.1 ends.2)

private def NoMixedFour : Prop :=
  ∀ z ∈ M.centers, M.demand z = 4 →
    (atCenter C.reservations z).card * (atCenter C.sixes z).card = 0


private lemma mixed_four : C.NoMixedFour := by
  classical
  intro z _ hz
  by_contra hn
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero (left_ne_zero_of_mul hn))
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero (right_ne_zero_of_mul hn))
  obtain ⟨hp,ep⟩ := mem_filter.mp hp
  obtain ⟨hq,eq⟩ := mem_filter.mp hq
  have rp := C.mem_res.mp hp
  have rq := C.mem_six.mp hq
  rw [ep] at rp
  rw [eq] at rq
  obtain ⟨eu,nd,hu,up,_,_,z0,zu,a,b,E,_⟩ := rp
  obtain ⟨S,⟨_,cl⟩,_,_,_,hx,x0,ct,_,_,xz,L,N,rfl,dis,ln,nn,anti,good,_⟩ := rq
  have sr : C.ShortRuns p.1 :=
    (C.lower_case eu hu zu.symm (by omega)).resolve_left fun h => nd h.deferred
  have ux : p.1 ≠ q.1 := fun e => by rw [e] at up; omega
  obtain ⟨r,rl⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨s,sn⟩ := card_pos.mp (show 0 < N.card by omega)
  by_cases hit : ∃ w ∈ L ∪ N, M.Y.Adj a w
  · obtain ⟨w,hw,h⟩ := hit
    rcases mem_union.mp hw with m|m
    · exact Mixed.incompatible C E sr up hx ux hz zu xz ct dis ln nn anti good cl m sn
        (fun _ _ _ => .inl h)
    · exact Mixed.incompatible C E sr up hx ux hz zu xz ct dis ln nn anti good cl rl m
        (fun _ _ _ => .inr h)
  exact Mixed.incompatible C E.flip sr up hx ux hz zu xz ct dis ln nn anti good cl rl sn
    (fun w hw h => (hit ⟨w,hw,h⟩).elim)


private lemma limits (h : C.NoMixedFour) : C.ReservationLimits := by
  intro z hz
  refine ⟨fun he => ⟨C.reservation_four he,h z hz he⟩,?_,?_⟩
  · intro he
    exact Nat.le_of_lt_succ (C.reservation_cap 3 (.inl rfl) (by omega))
  · intro he
    exact Nat.le_of_lt_succ (C.reservation_cap 4 (.inr rfl) (by omega))

private lemma alternatives (h : C.UnloadedCases) : C.LocalAlternatives := by
  intro x he
  have hx : M.IsUnitVert x := (mem_filter.mp he.1).2
  by_cases hl : M.IsIsolatedUnit x ∧ ∃ r, M.Y.Adj x r ∧ M.load r < M.load x
  · obtain ⟨hi,r,hr,hl⟩ := hl
    exact .inr ((C.lower_case he hi hr hl).imp_right Or.inl)
  have hm : M.IsIsolatedUnit x → ∀ r, M.Y.Adj x r → M.load x ≤ M.load r :=
    fun hi r hr => le_of_not_gt (fun h' => hl ⟨hi,r,hr,h'⟩)
  have hp := C.low_load he hm
  have hw := C.wedge he hx hp
  by_cases h0 : M.IsIsolatedUnit x ∧ M.load x = 0
  · rcases h x he h0.1 h0.2 hw with hd|ht|hg
    · exact .inl hd
    · exact .inr (.inl ht)
    · exact .inr (.inr (.inr hg))
  have hk := clique_links hx hm h0
  refine .inr (.inl (C.rigid x he hk ?_ ?_))
  · by_cases hi : M.IsIsolatedUnit x
    · have hn : M.load x ≠ 0 := fun e => h0 ⟨hi,e⟩
      exact .inr ⟨by omega,hi,fun y hy => by have := hm hi y hy; omega⟩
    have hy : ∃ y, M.IsUnitVert y ∧ M.Y.Adj x y := by
      by_contra! h'
      exact hi ⟨hx,h'⟩
    obtain ⟨y,hu,xy⟩ := hy
    exact .inl ⟨C.mate_unloaded he hx hu xy,y,hu,xy⟩
  · obtain ⟨a,b,c,hw⟩ := hw
    refine ⟨a,b,c,hw,?_⟩
    obtain ⟨xa,xb,xc,da,_,_,ab,ac,ne⟩ := hw
    exact hk a b c da xa xb xc ab ac ne

/-- A reservation with an unloaded pair of private common doubles. -/
def PrivateReservation (M : LoadedMinFailure D) (x z : M.Vert) : Prop :=
  M.IsIsolatedUnit x ∧ 2 ≤ M.load x ∧ M.IsHighCenter z ∧
    (∀ v, M.Y.Adj x v → M.load v = 0) ∧ M.Y.Adj x z ∧
    ∃ a b, M.IsDoubleVert a ∧ M.IsDoubleVert b ∧ M.Y.Adj a b ∧
      M.IsPrivateTo a x ∧ M.IsPrivateTo b x ∧ M.Y.Adj z a ∧ M.Y.Adj z b

/-- Retain the witnesses for the private positions when forming the
    classification. The two deferred classes are disjoint and have no
    reservations or six-contact groups. -/
theorem preliminary_witnesses :
    ∃ P : PreliminaryClassification C,
      (∀ p ∈ P.prelimReservations, PrivateReservation M p.1 p.2) ∧
      (∀ x ∈ P.fourPathOwners, x ∈ M.units ∧
        (M.centers.filter (M.Y.Adj x)).card ≤ 2 ∧ PathData M x) ∧
      (∀ x ∈ P.identTriOwners, x ∈ M.units ∧
        (M.centers.filter (M.Y.Adj x)).card ≤ 2 ∧ TriangleData M x) ∧
      Disjoint P.fourPathOwners P.identTriOwners ∧
      (∀ x ∈ P.fourPathOwners ∪ P.identTriOwners, ∀ z, (x,z) ∉ P.prelimReservations ∧
        (x,z) ∉ P.sixContactGroups) := by
  classical
  have cases := C.owner_cases (C.alternatives C.unloaded)
  obtain ⟨A,hr,hg⟩ := C.make_bookings cases C.separated (C.limits C.mixed_four)
  obtain ⟨P,r,g⟩ := A.classification
  have R := r.trans hr
  have G := g.trans hg
  let paths := M.units.filter fun x => C.Eligible x ∧ PathData M x
  let tris := M.units.filter fun x => C.Eligible x ∧ ¬PathData M x ∧ TriangleData M x
  have cover (x) (hx : x ∈ M.units) (he : x ∉ C.setE0) (hj : x ∉ C.setJ)
      (hd : 0 < C.deficit x) (ht : (M.centers.filter (M.Y.Adj x)).card ≤ 2) :
      x ∈ paths ∨ x ∈ tris ∨
      C.deficit x ≤ (P.prelimReservations.filter (fun p => p.1 = x)).card ∨
      C.deficit x ≤ (P.sixContactGroups.filter (fun p => p.1 = x)).card := by
    have e : C.Eligible x := ⟨hx,he,hj,hd,ht⟩
    by_cases h : PathData M x
    · exact .inl (mem_filter.mpr ⟨hx,e,h⟩)
    by_cases k : TriangleData M x
    · exact .inr (.inl (mem_filter.mpr ⟨hx,e,h,k⟩))
    refine .inr (.inr ?_)
    rw [R,G]
    change C.deficit x ≤ (atOwner C.reservations x).card ∨ C.deficit x ≤ (atOwner C.sixes x).card
    rw [owner_card C.Reservation x _ (fun _ => C.mem_res),
        owner_card (fun x z => ∃ W, C.Six x z W) x _ (fun _ => C.mem_six)]
    convert! cases x e (fun d => d.2.2.elim h k) using 4
  refine ⟨{ P with
    fourPathOwners := paths
    identTriOwners := tris
    exhausts_le_two_centers := cover }, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    change p ∈ P.prelimReservations at hp
    rw [R] at hp
    obtain ⟨e,nd,hx,hl,_,hz,z0,zx,a,b,E,_⟩ := C.mem_res.mp hp
    have sr := (C.lower_case e hx zx.symm (by omega)).resolve_left fun h => nd h.deferred
    obtain ⟨da,pa⟩ := E.mem (mem_insert_self a _)
    obtain ⟨db,pb⟩ := E.mem (mem_insert_of_mem (mem_singleton_self b))
    exact ⟨hx,by omega,hz,sr.unloaded,zx.symm,a,b,da,db,E.adj,pa,pb,
      (mem_filter.mp E.left).2.1,(mem_filter.mp E.right).2.1⟩
  · intro x h
    obtain ⟨u,e,d⟩ := mem_filter.mp (show x ∈ paths from h)
    exact ⟨u,e.2.2.2.2,d⟩
  · intro x h
    obtain ⟨u,e,_,d⟩ := mem_filter.mp (show x ∈ tris from h)
    exact ⟨u,e.2.2.2.2,d⟩
  · exact disjoint_left.mpr fun x h k => (mem_filter.mp (show x ∈ tris from k)).2.2.1
      (mem_filter.mp (show x ∈ paths from h)).2.2
  · intro x hx z
    have d : Deferred M x := by
      rcases mem_union.mp hx with h|h
      · exact (mem_filter.mp (show x ∈ paths from h)).2.2.deferred
      · exact (mem_filter.mp (show x ∈ tris from h)).2.2.2.deferred
    change (x,z) ∉ P.prelimReservations ∧ (x,z) ∉ P.sixContactGroups
    rw [R,G]
    exact ⟨fun h => (C.mem_res.mp h).2.1 d,fun h => (C.mem_six.mp h).choose_spec.2.1 d⟩

end TwoLayerCompletion

/-- **Lemma: Empty-Order and $J$
    Insertion Bound, Preliminary Two-Center Owner Classification, and Remaining Deficit Bounds.** -/
theorem preliminary_owner_assignments {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (C : TwoLayerCompletion M) :
    let R3all : Finset M.Vert :=
      M.units.filter fun x => x ∉ C.setE0 ∧ 3 ≤ (M.centers.filter (M.Y.Adj x)).card
    let R3 : Finset M.Vert := R3all \ C.setJ
    let Q8 : Finset M.Vert :=
      M.doubles.filter fun w => 8 ≤ (M.centers.filter (M.Y.Adj w)).card
    (2 * (C.setE0.card : ℤ) + (C.setJ.card : ℤ) ≤ C.insertionBudget) ∧
    Nonempty (PreliminaryClassification C) ∧
    (C.centerBudget + 24 - 2 * M.excess + (C.slack : ℤ) ≤ ∑ x ∈ R3all, (C.deficit x : ℤ)) ∧
    ((∑ z ∈ M.centers, max (2 : ℚ) ((M.demand z : ℚ) - 2)) +
      (24 - 2 * M.excess + (C.slack : ℤ) : ℚ) ≤
      (∑ x ∈ R3, (C.deficit x : ℚ)) + (2 : ℚ) / 3 * (Q8.card : ℚ)) := by
  intro R3all R3 Q8
  refine ⟨C.insertion_bound, ?_⟩
  obtain ⟨A,_,_⟩ := C.make_bookings (C.owner_cases (C.alternatives C.unloaded))
    C.separated (C.limits C.mixed_four)
  exact ⟨⟨A.classification.choose⟩, A.deficit_bounds⟩

end EarthMoon
