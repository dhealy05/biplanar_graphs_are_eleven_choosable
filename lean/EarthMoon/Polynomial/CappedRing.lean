import EarthMoon.Polynomial.Base
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Capped Quotient Semantics, Vandermonde Kernel Division, and Reciprocal Reversal

Main declarations:
- `EarthMoon.capFails_iff_coeff_zero`
- `EarthMoon.vandermonde_kernel_identity`
- `EarthMoon.reciprocal_reversal_and_cut_gluing`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

-- The adjugate argument works even when the Vandermonde determinant is a zero divisor.
open Polynomial in
private lemma vand_rem {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (s : Fin k → R) (p : Polynomial R) (hp : ∀ j, k ≤ j → p.coeff j = 0)
    (he : ∀ i, p.eval (s i) = 0) :
    C (∏ q : {q : Fin k × Fin k // q.1 < q.2}, (s q.1.2 - s q.1.1)) * p = 0 := by
  have hd : (Matrix.vandermonde s).det =
      ∏ q : {q : Fin k × Fin k // q.1 < q.2}, (s q.1.2 - s q.1.1) := by
    rw [Matrix.det_vandermonde, Finset.prod_sigma']
    symm
    refine Finset.prod_bij (fun q _ => ⟨q.1.1, q.1.2⟩) (fun q _ => by simp [q.2]) ?_ ?_
      (fun _ _ => rfl)
    · rintro ⟨⟨a,b⟩,h⟩ _ ⟨⟨c,d⟩,h'⟩ _ e
      simpa using e
    · rintro ⟨a,b⟩ h
      exact ⟨⟨(a,b), by simpa using h⟩, Finset.mem_univ _, rfl⟩
  have hn : p.natDegree < k := by
    by_cases h : p = 0
    · simp [h]; omega
    exact (natDegree_lt_iff_degree_lt h).mpr ((degree_lt_iff_coeff_zero p k).mpr hp)
  let r : Fin k → R := fun j => p.coeff j
  have hmul : (Matrix.vandermonde s).mulVec r = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← he i, eval_eq_sum_range' hn,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [r, mul_comm]
  rw [← hd]
  ext j
  rw [coeff_C_mul, coeff_zero]
  by_cases hj : j < k
  · have h := congrArg (Matrix.vandermonde s).adjugate.mulVec hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact congrFun h ⟨j,hj⟩
  rw [hp j (by omega), mul_zero]

open Polynomial in
private lemma kernel_eval {R : Type*} [CommRing R] (z : R) (L : ℕ) (G : Polynomial R)
    (hG : ∀ m, L < m → G.coeff m = 0) :
    ((∑ j ∈ Finset.range (L+1), C (z ^ (L-j)) * X ^ j) * G).coeff L = G.eval z := by
  have hn : G.natDegree < L+1 := Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr hG)
  rw [eval_eq_sum_range' hn, ← Finset.sum_range_reflect, Finset.sum_mul, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_right_comm, coeff_mul_X_pow', show L+1-1-j = L-j by omega,
    ite_eq_left (Nat.sub_le L j), show L-(L-j) = j by omega, coeff_C_mul, mul_comm]

open Polynomial in
private lemma kernel_div {R : Type*} [CommRing R] {k L : ℕ} (hk : 1 ≤ k)
    (s : Fin k → R) (hs : ∀ i, s i ^ (L+1) = 0) (Q Rem : Polynomial R)
    (h : X ^ (L+1) = (∏ i, (X - C (s i))) * Q + Rem)
    (hr : ∀ j, k ≤ j → Rem.coeff j = 0) :
    let vand := ∏ q : {q : Fin k × Fin k // q.1 < q.2}, (s q.1.2 - s q.1.1)
    C vand * Rem = 0 ∧ ∀ i : Fin k,
      let z := s i
      let D := ∏ j ∈ Finset.univ.erase i, (X - C (s j))
      let K := ∑ j ∈ Finset.range (L+1), C (z ^ (L-j)) * X ^ j
      C vand * K = C vand * (D * Q) ∧
        ∀ G : Polynomial R, (∀ m, L < m → G.coeff m = 0) → (K * G).coeff L = G.eval z := by
  intro vand
  let M := ∏ i, (X - C (s i))
  change X ^ (L+1) = M * Q + Rem at h
  have hrem : Polynomial.C vand * Rem = 0 := by
    apply vand_rem hk s Rem hr
    intro i
    have hm : M.eval (s i) = 0 := by
      unfold M
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have e := congrArg (Polynomial.eval (s i)) h
    simpa only [eval_pow, eval_X, eval_add, eval_mul, hs i, hm, zero_mul, zero_add] using e.symm
  refine ⟨hrem, ?_⟩
  intro i z D K
  refine ⟨?_, kernel_eval z L⟩
  have hm : M = (Polynomial.X - Polynomial.C z) * D :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hk' : K * (Polynomial.X - Polynomial.C z) = Polynomial.X ^ (L+1) := by
    have e := geom_sum₂_mul X (C (s i)) (L+1)
    rw [← map_pow, hs, map_zero, sub_zero] at e
    simpa only [Nat.add_sub_cancel, map_pow, z, K, mul_comm (X ^ _)] using e
  apply (Polynomial.monic_X_sub_C z).isRegular.2
  dsimp only
  rw [mul_assoc, hk', h, mul_add, hrem, add_zero, hm]
  ring

open MvPolynomial

private lemma cap_mem {V : Type*} (a : V → ℕ) (F : MvPolynomial V ℚ) :
    F ∈ cappedIdeal a ↔ CapFails a F := by
  let S := Set.range fun v => Finsupp.single v (a v + 1)
  have h : cappedIdeal a = Ideal.span ((fun s => monomial s (1 : ℚ)) '' S) := by
    simp only [cappedIdeal, S, ← Set.range_comp', X_pow_eq_monomial]
  rw [h, mem_ideal_span_monomial_image]
  constructor
  · intro hf t ht
    by_contra hn
    obtain ⟨_, ⟨v,rfl⟩, hv⟩ := hf t (mem_support_iff.mpr hn)
    exact (Nat.not_succ_le_self _) ((Finsupp.single_le_iff.mp hv).trans (ht v))
  · intro hf t ht
    have he : ¬ ∀ v, t v ≤ a v := fun hb => mem_support_iff.mp ht (hf t hb)
    obtain ⟨v,hv⟩ := not_forall.mp he
    exact ⟨_, ⟨v,rfl⟩, Finsupp.single_le_iff.mpr (Nat.lt_of_not_ge hv)⟩

private lemma cap_shift {V : Type*} (a : V → ℕ) (s : V →₀ ℕ) (F : MvPolynomial V ℚ) :
    CapFails a F ↔ CapFails (fun v => a v + s v) (monomial s 1 * F) := by
  constructor
  · intro h t ht
    rw [coeff_monomial_mul']
    split
    · rw [one_mul]
      apply h
      intro v
      rw [Finsupp.tsub_apply]
      exact Nat.sub_le_iff_le_add.mpr (ht v)
    · rfl
  · intro h t ht
    have he := h (s+t) (fun v => by
      rw [add_apply, add_comm]
      exact Nat.add_le_add_right (ht v) _)
    rwa [coeff_monomial_mul, one_mul] at he

private lemma prod_sign {E R : Type*} [Fintype E] [CommRing R]
    (f g : E → R) (h : ∀ e, f e = g e ∨ f e = -g e) :
    (∏ e, f e) = ∏ e, g e ∨ (∏ e, f e) = -(∏ e, g e) := by
  classical
  induction (Finset.univ : Finset E) using Finset.induction_on with
  | empty => simp
  | @insert e t he ih =>
    rw [Finset.prod_insert he, Finset.prod_insert he]
    rcases h e with h' | h' <;> rcases ih with ih | ih <;> simp [h', ih]

private noncomputable def orient {V : Type*} (G : SimpleGraph V) : EdgeOrientation G := by
  have h (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y),he⟩,rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

private lemma orient_sign {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω ω' : EdgeOrientation G) :
    graphPolynomial G ω' = graphPolynomial G ω ∨
    graphPolynomial G ω' = -graphPolynomial G ω := by
  classical
  unfold graphPolynomial
  apply prod_sign
  intro e
  rcases (dart_edge_eq_iff _ _).mp ((ω'.edge_eq e).trans (ω.edge_eq e).symm) with h | h
  · exact Or.inl (by rw [h])
  · right
    rw [h, neg_sub]
    rfl

-- Each Boolean choice selects one endpoint per edge. Complementing all choices
-- reverses the exponent vector and changes the sign once per edge.
section Rows
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private def endpoint (ω : EdgeOrientation G) (e : G.edgeSet) (b : Bool) : V :=
  if b then (ω.chooseDart e).fst else (ω.chooseDart e).snd

private def signB (b : Bool) : ℚ := if b then 1 else -1

private noncomputable def tally (ω : EdgeOrientation G) (f : G.edgeSet → Bool) : V →₀ ℕ :=
  ∑ e, Finsupp.single (endpoint ω e (f e)) 1

private lemma expand_coeff (ω : EdgeOrientation G) (t : V →₀ ℕ) :
    (graphPolynomial G ω).coeff t =
      ∑ f : G.edgeSet → Bool, if t = tally ω f then ∏ e, signB (f e) else 0 := by
  classical
  let m (e : G.edgeSet) (b : Bool) : MvPolynomial V ℚ :=
    monomial (Finsupp.single (endpoint ω e b) 1) (signB b)
  have h : graphPolynomial G ω = ∏ e, ∑ b, m e b := by
    unfold graphPolynomial
    apply Finset.prod_congr rfl
    intro e _
    simp [m, endpoint, signB, sub_eq_add_neg, X]
  rw [h, Fintype.prod_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro f _
  unfold m
  rw [← monomial_sum_prod, coeff_monomial]
  rfl

private lemma tally_compl (ω : EdgeOrientation G) (f : G.edgeSet → Bool) (v : V) :
    tally ω f v + tally ω (fun e => !(f e)) v = deg G v := by
  classical
  let E : {e : G.edgeSet // v ∈ e.val} ≃ G.incidenceSet v :=
    ⟨fun e => ⟨e.val.val, e.val.property,e.property⟩,
     fun e => ⟨⟨e.val,e.property.1⟩,e.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [deg, ← Nat.card_congr (E.trans (G.incidenceSetEquivNeighborSet v)),
    Nat.card_eq_fintype_card, Fintype.card_subtype, ← Nat.cast_id (Finset.univ.filter (fun e : G.edgeSet => v ∈ e.val)).card, ← Finset.sum_boole]
  unfold tally
  rw [sum_apply, sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h : v ∈ e.val ↔ v = (ω.chooseDart e).fst ∨ v = (ω.chooseDart e).snd := by
    rw [← ω.edge_eq e]
    exact Sym2.mem_iff
  have hn := (ω.chooseDart e).adj.ne
  by_cases h₁ : v = (ω.chooseDart e).fst
  · subst v
    cases hf : f e <;> simp [endpoint, h, hn, hf]
  · by_cases h₂ : v = (ω.chooseDart e).snd <;>
      cases hf : f e <;> simp [endpoint, h, h₁, h₂, hf] <;>
      grind

private lemma row_info (ω : EdgeOrientation G) {t : V →₀ ℕ}
    (h : (graphPolynomial G ω).coeff t ≠ 0) :
    (∀ v, t v ≤ deg G v) ∧ (∑ v, t v) = numEdges G := by
  classical
  rw [expand_coeff] at h
  obtain ⟨f,_,hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hf
  · next ht =>
      subst t
      refine ⟨fun v => Nat.le.intro (tally_compl ω f v), ?_⟩
      simp only [tally, sum_apply, Finsupp.single_apply]
      rw [Finset.sum_comm]
      simp [numEdges, Nat.card_eq_fintype_card]
  · contradiction

private lemma reverse_coeff (ω : EdgeOrientation G) (a b : V →₀ ℕ)
    (h : ∀ v, a v + b v = deg G v) :
    (graphPolynomial G ω).coeff b =
      (-1 : ℚ) ^ numEdges G * (graphPolynomial G ω).coeff a := by
  classical
  let E : Equiv.Perm (G.edgeSet → Bool) :=
    ⟨fun f e => !(f e), fun f e => !(f e), by intro f; funext e; simp, by intro f; funext e; simp⟩
  rw [expand_coeff, expand_coeff, Finset.mul_sum]
  apply Fintype.sum_equiv E
  intro f
  have he : b = tally ω f ↔ a = tally ω (E f) := by
    constructor <;> intro ht <;> ext v <;>
      have hh : tally ω f v + tally ω (E f) v = deg G v := tally_compl ω f v
    · rw [← ht] at hh
      have := h v
      omega
    · rw [← ht] at hh
      have := h v
      omega
  simp only [he]
  split
  · rw [numEdges, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    change signB (f e) = -1 * signB (!(f e))
    cases f e <;> simp [signB]
  · simp

end Rows

-- Enumerate the edges by the two induced edge sets and the cut, oriented from A to R.
section Split
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A R : Set V}

private abbrev Crossing (G : SimpleGraph V) (A R : Set V) :=
  Σ a : A, {w : V // w ∈ R ∧ G.Adj a.val w}

private abbrev Pieces (G : SimpleGraph V) (A R : Set V) :=
  (G.induce A).edgeSet ⊕ (G.induce R).edgeSet ⊕ Crossing G A R

private def inside (G : SimpleGraph V) (A : Set V) (e : (G.induce A).edgeSet) : G.edgeSet :=
  ⟨Sym2.map Subtype.val e.val, by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y => exact he⟩

omit [Fintype V] in
private lemma in_inside {e : (G.induce A).edgeSet} {v : V}
    (h : v ∈ (inside G A e).val) : v ∈ A := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change v ∈ s(x.val,y.val) at h
    rcases Sym2.mem_iff.mp h with rfl | rfl
    · exact x.property
    · exact y.property

private def joinEdge (G : SimpleGraph V) (A R : Set V) : Pieces G A R → G.edgeSet
  | .inl e => inside G A e
  | .inr (.inl e) => inside G R e
  | .inr (.inr e) => ⟨s(e.1.val,e.2.val), e.2.property.2⟩

omit [Fintype V] in
private lemma join_bij (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A) :
    Function.Bijective (joinEdge G A R) := by
  have dis {v : V} (ha : v ∈ A) (hr : v ∈ R) : False := (hR v).mp hr ha
  have inj (S : Set V) : Function.Injective (inside G S) :=
    fun _ _ h => Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  have noAR (x : (G.induce A).edgeSet) (y : (G.induce R).edgeSet)
      (he : inside G A x = inside G R y) : False := by
    rcases x with ⟨e,he'⟩
    induction e using Sym2.ind with
    | _ a b =>
      apply dis a.property
      apply in_inside (e := y)
      rw [← he]
      exact Sym2.mem_mk_left _ _
  have noAC (x : (G.induce A).edgeSet) (y : Crossing G A R)
      (he : (inside G A x).val = s(y.1.val,y.2.val)) : False :=
    dis (in_inside (e := x) (by rw [he]; exact Sym2.mem_mk_right _ _)) y.2.property.1
  have noRC (x : (G.induce R).edgeSet) (y : Crossing G A R)
      (he : (inside G R x).val = s(y.1.val,y.2.val)) : False :=
    dis y.1.property (in_inside (e := x) (by rw [he]; exact Sym2.mem_mk_left _ _))
  constructor
  · rintro (x | x | x) (y | y | y) h
    · exact congrArg Sum.inl (inj A h)
    · exact (noAR x y h).elim
    · exact (noAC x y (congrArg Subtype.val h)).elim
    · exact (noAR y x h.symm).elim
    · exact congrArg Sum.inr (congrArg Sum.inl (inj R h))
    · exact (noRC x y (congrArg Subtype.val h)).elim
    · exact (noAC y x (congrArg Subtype.val h.symm)).elim
    · exact (noRC y x (congrArg Subtype.val h.symm)).elim
    · have he : s(x.1.val,x.2.val) = s(y.1.val,y.2.val) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
      · rcases x with ⟨a,b⟩
        rcases y with ⟨c,d⟩
        have : a = c := Subtype.ext h₁
        subst c
        have : b = d := Subtype.ext h₂
        subst d
        rfl
      · exact (dis (h₁ ▸ x.1.property : y.2.val ∈ A) y.2.property.1).elim
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ a b =>
      change G.Adj a b at he
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
      · exact ⟨.inl ⟨s(⟨a,ha⟩,⟨b,hb⟩),he⟩,rfl⟩
      · exact ⟨.inr (.inr ⟨⟨a,ha⟩,⟨b,(hR b).mpr hb,he⟩⟩),rfl⟩
      · exact ⟨.inr (.inr ⟨⟨b,hb⟩,⟨a,(hR a).mpr ha,he.symm⟩⟩),Subtype.ext (Sym2.eq_swap)⟩
      · exact ⟨.inr (.inl ⟨s(⟨a,(hR a).mpr ha⟩,⟨b,(hR b).mpr hb⟩),he⟩),rfl⟩

private noncomputable def crossPoly (G : SimpleGraph V) (A R : Set V) : MvPolynomial V ℚ :=
  ∏ e : Crossing G A R, (X e.1.val - X e.2.val)

private noncomputable def block (G : SimpleGraph V) (S : Set V) : MvPolynomial V ℚ :=
  rename Subtype.val (graphPolynomial (G.induce S) (orient _))

private lemma split_poly (hR : ∀ v, v ∈ R ↔ v ∉ A) (ω : EdgeOrientation G) (t : V →₀ ℕ) :
    (graphPolynomial G ω).coeff t ≠ 0 ↔
    (crossPoly G A R * (block G A * block G R)).coeff t ≠ 0 := by
  classical
  let f (e : G.edgeSet) : MvPolynomial V ℚ :=
    X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  let g (S : Set V) (e : (G.induce S).edgeSet) : MvPolynomial V ℚ :=
    X ((orient _).chooseDart e).fst.val - X ((orient _).chooseDart e).snd.val
  let c (e : Crossing G A R) : MvPolynomial V ℚ := X e.1.val - X e.2.val
  let p : Pieces G A R → MvPolynomial V ℚ := Sum.elim (g A) (Sum.elim (g R) c)
  have cmp (x y : V) (e : G.edgeSet) (he : e.val = s(x,y)) :
      f e = X x - X y ∨ f e = -(X x - X y) := by
    rcases Sym2.eq_iff.mp ((ω.edge_eq e).trans he) with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl (by unfold f; rw [h,k])
    · exact Or.inr (by unfold f; rw [h,k,neg_sub])
  have ins (S : Set V) (e : (G.induce S).edgeSet) :
      f (inside G S e) = g S e ∨ f (inside G S e) = -g S e := by
    apply cmp
    exact congrArg (Sym2.map Subtype.val) ((orient _).edge_eq e).symm
  have hp : (∏ e, p e) = crossPoly G A R * (block G A * block G R) := by
    have bg (S : Set V) : block G S = ∏ e, g S e := by
      simp only [block, graphPolynomial, map_prod, map_sub, rename_X, g]
      rfl
    rw [bg, bg, Fintype.prod_sum_type, Fintype.prod_sum_type]
    change (∏ e, g A e) * ((∏ e, g R e) * crossPoly G A R) = _
    ac_rfl
  have hf : graphPolynomial G ω = ∏ e : Pieces G A R, f (joinEdge G A R e) :=
    (Fintype.prod_equiv (Equiv.ofBijective _ (join_bij G hR)) _ f (fun _ => rfl)).symm
  rw [hf, ← hp]
  have hs := prod_sign (fun e => f (joinEdge G A R e)) p (by
    rintro (e | e | e)
    · exact ins A e
    · exact ins R e
    · exact cmp e.1.val e.2.val _ rfl)
  rcases hs with h | h <;> simp [h]

end Split

section Cut
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A R : Set V}

private noncomputable def liftRow {S : Set V} (a : S →₀ ℕ) : V →₀ ℕ :=
  Finsupp.mapDomain Subtype.val a

omit [Fintype V] in
private lemma lift_in {S : Set V} (a : S →₀ ℕ) (x : S) : liftRow a x.val = a x :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective a x

omit [Fintype V] in
private lemma lift_out {S : Set V} (a : S →₀ ℕ) {x : V} (h : x ∉ S) : liftRow a x = 0 :=
  Finsupp.mapDomain_of_notMem_range a x (by rintro ⟨y,rfl⟩; exact h y.property)

private noncomputable def restrictRow (S : Set V) (t : V →₀ ℕ) : S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun x : S => t x.val)

private lemma restrict_eq (S : Set V) (t : V →₀ ℕ) (x : S) :
    restrictRow S t x = t x.val := by simp [restrictRow]

-- The two renamed polynomials use disjoint variables, so just one pair of
-- exponents can contribute to the convolution at t.
private lemma block_coeff (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (t : V →₀ ℕ) (a : A →₀ ℕ) (b : R →₀ ℕ) (ha : ∀ x : A, t x.val = a x)
    (hb : ∀ y : R, t y.val = b y) :
    (block G A * block G R).coeff t =
    (graphPolynomial (G.induce A) (orient _)).coeff a *
      (graphPolynomial (G.induce R) (orient _)).coeff b := by
  classical
  have out (x : A) : x.val ∉ R := fun h => (hR _).mp h x.property
  have he : liftRow a + liftRow b = t := by
    ext v
    rw [add_apply]
    by_cases h : v ∈ A
    · let x : A := ⟨v,h⟩
      exact (congrArg₂ (· + ·) (lift_in a x) (lift_out b (out x))).trans
        ((add_zero _).trans (ha x).symm)
    · let y : R := ⟨v,(hR v).mpr h⟩
      exact (congrArg₂ (· + ·) (lift_out a h) (lift_in b y)).trans
        ((zero_add _).trans (hb y).symm)
  rw [coeff_mul, Finset.sum_eq_single_of_mem (liftRow a,liftRow b)
    (Finset.mem_antidiagonal.mpr he)]
  · unfold block liftRow
    rw [coeff_rename_mapDomain _ Subtype.val_injective,
      coeff_rename_mapDomain _ Subtype.val_injective]
  · rintro ⟨c,d⟩ hcd hn
    by_contra h
    obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp h
    obtain ⟨u,hu,_⟩ := coeff_rename_ne_zero _ _ _ hc
    obtain ⟨w,hw,_⟩ := coeff_rename_ne_zero _ _ _ hd
    change liftRow u = c at hu
    change liftRow w = d at hw
    subst c d
    have he' : liftRow u + liftRow w = t := Finset.mem_antidiagonal.mp hcd
    have ua : u = a := by
      ext x
      have hx := DFunLike.congr_fun he' x.val
      rwa [add_apply, lift_in, lift_out w (out x), add_zero, ha] at hx
    have wb : w = b := by
      ext y
      have hy := DFunLike.congr_fun he' y.val
      rwa [add_apply, lift_in, lift_out u ((hR _).mp y.property), zero_add, hb] at hy
    exact hn (by rw [ua,wb])

private noncomputable def weight (R : Set V) (t : V →₀ ℕ) : ℕ := ∑ x : R, t x.val

private lemma weight_add (R : Set V) (a b : V →₀ ℕ) :
    weight R (a+b) = weight R a + weight R b := by
  simp only [weight, add_apply, Finset.sum_add_distrib]

private lemma wt_block (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (t : V →₀ ℕ) (ht : (block G A * block G R).coeff t ≠ 0) :
    weight R t = numEdges (G.induce R) := by
  rw [block_coeff G hR t (restrictRow A t) (restrictRow R t)
    (fun x => (restrict_eq _ _ x).symm) (fun x => (restrict_eq _ _ x).symm)] at ht
  simpa only [weight, restrict_eq] using (row_info _ (mul_ne_zero_iff.mp ht).2).2

private noncomputable def shift (G : SimpleGraph V) (A R : Set V) : V →₀ ℕ :=
  ∑ e : Crossing G A R, Finsupp.single e.1.val 1

private lemma shift_in (G : SimpleGraph V) (R : Set V) (x : A) :
    shift G A R x.val = Nat.card {w : V // w ∈ R ∧ G.Adj x.val w} := by
  classical
  unfold shift
  rw [Fintype.sum_sigma, sum_apply, Finset.sum_eq_single x]
  · simp [Nat.card_eq_fintype_card]
  · intro y _ hy
    have hn : y.val ≠ x.val := fun h => hy (Subtype.ext h)
    simp [hn]
  · simp

private lemma shift_out (G : SimpleGraph V) (R : Set V) {v : V} (hv : v ∉ A) :
    shift G A R v = 0 := by
  classical
  rw [shift, sum_apply]
  apply Finset.sum_eq_zero
  intro e _
  have h : e.1.val ≠ v := fun h => hv (h ▸ e.1.property)
  simp [h]

private lemma wt_sub (R : Set V) (t : V →₀ ℕ) {v : V} (hv : v ∈ t.support) :
    weight R (t - Finsupp.single v 1) + weight R (Finsupp.single v 1) = weight R t := by
  rw [← weight_add, tsub_add_cancel_of_le]
  exact Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))

-- In the lowest possible degree on R, every crossing factor selects its A endpoint.
private lemma forced_cut (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (t : V →₀ ℕ) (ht : weight R t ≤ numEdges (G.induce R)) :
    (crossPoly G A R * (block G A * block G R)).coeff t =
    (monomial (shift G A R) 1 * (block G A * block G R)).coeff t := by
  classical
  let P := block G A * block G R
  let n := numEdges (G.induce R)
  have low (u s : V →₀ ℕ) (hu : weight R u < n) : (monomial s 1 * P).coeff u = 0 := by
    rw [coeff_monomial_mul']
    split
    · next hs =>
      rw [one_mul]
      by_contra h
      have he := weight_add R (u-s) s
      rw [tsub_add_cancel_of_le hs, wt_block G hR _ h] at he
      unfold n at hu
      omega
    · rfl
  unfold crossPoly shift
  induction (Finset.univ : Finset (Crossing G A R)) using Finset.induction_on
      generalizing t with
  | empty => simp
  | @insert e S he ih =>
    rw [Finset.prod_insert he, Finset.sum_insert he, add_comm (Finsupp.single _ _),
      monomial_add_single, pow_one, mul_comm _ (X _), mul_assoc, mul_assoc, sub_mul,
      show ∀ p q : MvPolynomial V ℚ, (p-q).coeff t = p.coeff t - q.coeff t from
        fun _ _ => by simp, coeff_X_mul', coeff_X_mul', coeff_X_mul']
    have hz : weight R (Finsupp.single e.2.val 1) ≠ 0 := by
      intro h
      have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
        (show (∑ x : R, (Finsupp.single e.2.val (1 : ℕ)) x.val) = 0 from h)
        ⟨e.2.val,e.2.property.1⟩ (Finset.mem_univ _)
      simp at h'
    split_ifs with ha hb hc
    · have h₁ := wt_sub R t ha
      have h₂ := wt_sub R t hb
      rw [ih _ (by omega), ih _ (by omega), low (t - Finsupp.single e.2.val 1) _ (by unfold n; omega), sub_zero]
    · rw [ih _ (by have := wt_sub R t ha; omega), sub_zero]
    · have h₂ := wt_sub R t hc
      rw [ih _ (by omega), low (t - Finsupp.single e.2.val 1) _ (by unfold n; omega), sub_zero]
    · simp

private lemma cut_iff (hR : ∀ v, v ∈ R ↔ v ∉ A) (ω : EdgeOrientation G)
    (t : V →₀ ℕ) (ht : weight R t ≤ numEdges (G.induce R)) :
    (graphPolynomial G ω).coeff t ≠ 0 ↔
    ∃ u : V →₀ ℕ, t = shift G A R + u ∧ (block G A * block G R).coeff u ≠ 0 := by
  rw [split_poly hR, forced_cut G hR _ ht]
  constructor
  · rw [coeff_monomial_mul']
    split
    · next hs =>
      rw [one_mul]
      exact fun h => ⟨_, (add_tsub_cancel_of_le hs).symm, h⟩
    · simp
  · rintro ⟨u,rfl,hu⟩
    rwa [coeff_monomial_mul, one_mul]

end Cut

section Survival
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A R : Set V}

private lemma survives_of_row {a : V → ℤ} (ω : EdgeOrientation G) (t : V →₀ ℕ)
    (ht : ∀ v, (t v : ℤ) ≤ a v) (hn : (graphPolynomial G ω).coeff t ≠ 0) :
    GraphCapSurvivesInt G a := by
  refine ⟨fun v => le_trans (Int.natCast_nonneg _) (ht v), fun ω' => ⟨t,ht,?_⟩⟩
  rcases orient_sign G ω ω' with h | h <;> simp [h,hn]

private lemma glue_rows (hR : ∀ v, v ∈ R ↔ v ∉ A) (a : V → ℤ)
    (hs : GraphCapSurvivesInt (G.induce R) (fun w => a w.val))
    (ha : GraphCapSurvivesInt (G.induce A)
      (fun x => a x.val - (Nat.card {w : V // w ∈ R ∧ G.Adj x.val w} : ℤ))) :
    GraphCapSurvivesInt G a := by
  obtain ⟨u,hu,hnu⟩ := ha.2 (orient _)
  obtain ⟨v,hv,hnv⟩ := hs.2 (orient _)
  let b := liftRow u + liftRow v
  let t := shift G A R + b
  have bu (x : A) : b x.val = u x := by
    have hx : x.val ∉ R := fun h => (hR _).mp h x.property
    rw [show b = liftRow u + liftRow v from rfl, add_apply, lift_in, lift_out v hx, add_zero]
  have bv (y : R) : b y.val = v y := by
    unfold b
    rw [add_apply, lift_in, lift_out u ((hR _).mp y.property), zero_add]
  have tv (y : R) : t y.val = v y := by
    unfold t
    rw [add_apply, shift_out G R ((hR _).mp y.property), zero_add, bv]
  have ht : weight R t = numEdges (G.induce R) := by
    unfold weight
    simp_rw [tv]
    exact (row_info _ hnv).2
  apply survives_of_row (orient _) t
  · intro w
    by_cases hw : w ∈ A
    · let x : A := ⟨w,hw⟩
      change (t x.val : ℤ) ≤ a x.val
      unfold t
      rw [add_apply, shift_in, bu]
      have hx := hu x
      dsimp only at hx
      omega
    · let y : R := ⟨w,(hR w).mpr hw⟩
      exact (congrArg Nat.cast (tv y)).le.trans (hv y)
  · apply (cut_iff hR _ _ ht.le).mpr
    refine ⟨b,rfl,?_⟩
    rw [block_coeff G hR b u v bu bv]
    exact mul_ne_zero hnu hnv

private lemma unglue_rows (hR : ∀ v, v ∈ R ↔ v ∉ A) (a : V → ℤ)
    (ω : EdgeOrientation G) (t : V →₀ ℕ) (ht : ∀ v, (t v : ℤ) ≤ a v)
    (hn : (graphPolynomial G ω).coeff t ≠ 0) (hw : weight R t ≤ numEdges (G.induce R)) :
    GraphCapSurvivesInt (G.induce A)
      (fun x => a x.val - (Nat.card {w : V // w ∈ R ∧ G.Adj x.val w} : ℤ)) := by
  obtain ⟨u,rfl,hu⟩ := (cut_iff hR _ _ hw).mp hn
  rw [block_coeff G hR u (restrictRow A u) (restrictRow R u)
    (fun x => (restrict_eq _ _ x).symm) (fun x => (restrict_eq _ _ x).symm)] at hu
  apply survives_of_row (orient _) _ _ (mul_ne_zero_iff.mp hu).1
  intro x
  rw [restrict_eq]
  have h := ht x.val
  rw [add_apply, shift_in] at h
  omega

private lemma empty_product (h : ∀ x y, ¬ G.Adj x y) (ω : EdgeOrientation G) :
    graphPolynomial G ω = 1 := by
  classical
  unfold graphPolynomial
  apply Finset.prod_eq_one
  exact fun e _ => (h _ _ (ω.chooseDart e).adj).elim

end Survival

section Payment
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma reverse_row (ω : EdgeOrientation G) (t : V →₀ ℕ)
    (hn : (graphPolynomial G ω).coeff t ≠ 0) :
    ∃ u : V →₀ ℕ, (graphPolynomial G ω).coeff u ≠ 0 ∧
      ∀ x, t x + u x = deg G x := by
  let u := Finsupp.equivFunOnFinite.symm (fun x => deg G x - t x)
  have he : ∀ x, t x + u x = deg G x := by
    intro x
    simpa [u] using Nat.add_sub_of_le ((row_info ω hn).1 x)
  refine ⟨u, ?_, he⟩
  rw [reverse_coeff ω t u he]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hn

private lemma degree_partition (G : SimpleGraph V) (A : Finset V) (x : (A : Set V)) :
    deg (G.induce (A : Set V)) x + Nat.card {w : V // w ∉ A ∧ G.Adj x.val w} =
      deg G x.val := by
  classical
  let E : (G.induce (A : Set V)).neighborSet x ⊕ {w : V // w ∉ A ∧ G.Adj x.val w} ≃
      G.neighborSet x.val :=
    { toFun := Sum.elim (fun y => ⟨y.val.val,y.property⟩) (fun y => ⟨y.val,y.property.2⟩)
      invFun := fun y => if h : y.val ∈ A then .inl ⟨⟨y.val,h⟩,y.property⟩
        else .inr ⟨y.val,h,y.property⟩
      left_inv := by
        rintro (y|y)
        · simp [show y.val.val ∈ A from y.val.property]
        · simp [y.property.1]
      right_inv := by intro y; dsimp only; split <;> rfl }
  unfold deg
  rw [← Nat.card_congr E, Nat.card_sum]

-- Reversing a payment on A leaves room for every crossing edge at its A endpoint.
private lemma pay_iff (G : SimpleGraph V) (a : V → ℤ) (A : Finset V) (hA : A.Nonempty) :
    PaysDemands G A (fun v => (deg G v : ℤ) - a v) ↔
    GraphCapSurvivesInt (G.induce (A : Set V))
      (fun x => a x.val - (Nat.card {w : V // w ∉ A ∧ G.Adj x.val w} : ℤ)) := by
  constructor
  · intro hp
    obtain ⟨t,hn,ht⟩ := hp.2 (orient _)
    obtain ⟨u,hu,he⟩ := reverse_row _ _ hn
    apply survives_of_row _ _ _ hu
    intro x
    have hd := degree_partition G A x
    have h := ht x
    have h' := he x
    dsimp only at h ⊢
    omega
  · intro hs
    refine ⟨hA, fun ω => ?_⟩
    obtain ⟨t,ht,hn⟩ := hs.2 ω
    obtain ⟨u,hu,he⟩ := reverse_row _ _ hn
    refine ⟨u,hu,?_⟩
    intro x
    have hd := degree_partition G A x
    have h := ht x
    have h' := he x
    dsimp only at h ⊢
    omega

private lemma glue_payment (G : SimpleGraph V) (a : V → ℤ) (A : Finset V)
    (hs : GraphCapSurvivesInt (G.induce (A : Set V)ᶜ) (fun w => a w.val))
    (hp : GraphCapSurvivesInt (G.induce (A : Set V))
        (fun x => a x.val - (Nat.card {w : V // w ∉ A ∧ G.Adj x.val w} : ℤ)) ∨
      PaysDemands G A (fun v => (deg G v : ℤ) - a v)) :
    GraphCapSurvivesInt G a := by
  have ha := hp.elim id (fun h => (pay_iff G a A h.1).mp h)
  apply glue_rows (A := (A : Set V)) (R := (A : Set V)ᶜ) (fun _ => Iff.rfl)
  · convert! hs using 1
  · convert! ha using 1

end Payment

/-- **Proposition: Orientation Sign Rule, Truncation,
    Exponent-Shift Isomorphism, and Independent-Set Zero Specialization.** -/
theorem capFails_iff_coeff_zero {V : Type*} [Fintype V] :
    (∀ (G : SimpleGraph V) (ω₁ ω₂ : EdgeOrientation G),
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        graphPolynomial G ω₂ = (ε : ℚ) • graphPolynomial G ω₁) ∧
    (∀ (a : V → ℕ) (F : MvPolynomial V ℚ),
      F ∈ cappedIdeal a ↔ CapFails a F) ∧
    (∀ (a : V → ℕ) (s : V →₀ ℕ) (F : MvPolynomial V ℚ),
      CapFails a F ↔ CapFails (fun v => a v + s v) (MvPolynomial.monomial s 1 * F)) ∧
    (∀ (G : SimpleGraph V) (a : V → ℕ) (B : Finset V),
      G.IsIndepSet (B : Set V) →
      let R' : Set V := (B : Set V)ᶜ
      (∃ ω : EdgeOrientation G,
        ∃ α : V →₀ ℕ, (∀ v : V, α v ≤ a v) ∧ (∀ v ∈ B, α v = 0) ∧
          (graphPolynomial G ω).coeff α ≠ 0) ↔
      GraphCapSurvivesInt (G.induce R')
        (fun w => (a w.1 : ℤ) - (degIn G B w.1 : ℤ))) := by
  refine ⟨?_, cap_mem, cap_shift, ?_⟩
  · intro G ω ω'
    rcases orient_sign G ω ω' with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  · intro G a B hB S
    have hpart : ∀ v, v ∈ (B : Set V) ↔ v ∉ S := by simp [S]
    constructor
    · rintro ⟨ω,t,ht,hz,hn⟩
      have hw : weight (B : Set V) t = 0 :=
        Finset.sum_eq_zero (fun x _ => hz x.val x.property)
      convert! unglue_rows hpart (fun x => (a x : ℤ)) ω t
        (fun x => Int.ofNat_le.mpr (ht x)) hn (hw ▸ Nat.zero_le _) using 1
    · intro hs
      let c (x : V) : ℤ := if x ∈ B then 0 else a x
      have he : ∀ x y, ¬ (G.induce (B : Set V)).Adj x y := by
        intro x y h
        exact hB x.property y.property (show G.Adj x.val y.val from h).ne h
      have hb : GraphCapSurvivesInt (G.induce (B : Set V)) (fun x => c x.val) := by
        apply survives_of_row (orient _) 0
        · intro x
          simp [c, show x.val ∈ B from x.property]
        · rw [empty_product he]
          simp
      have hc : ∀ x : S, c x.val = (a x.val : ℤ) := by
        intro x
        simp [c, show x.val ∉ B from x.property]
      have hg := glue_rows (G := G) hpart c (by convert! hb using 1) (by
        simp_rw [hc]
        convert! hs using 1)
      obtain ⟨t,ht,hn⟩ := hg.2 (orient _)
      refine ⟨orient _,t,?_,?_,hn⟩
      · intro x
        have h := ht x
        change (t x : ℤ) ≤ c x at h
        unfold c at h
        split at h <;> omega
      · intro x hx
        have h := ht x
        simpa [c,hx] using h

/-- **Lemma: Vandermonde Remainder Annihilation and Kernel Division.**
    In `R = R₀[s₁, ..., s_k] / ⟨s_i^(L + 1)⟩`, dividing `t^(L + 1) = M(t) Q(t) + Rem(t)` in `R[t]`
    by `M(t) = ∏_i (t - s_i)` annihilates `Vand(S) * Rem(t) = 0`, yields the kernel identity
    `Vand(z, Y) K_L(t, z) = Vand(z, Y) D(t) Q(t)`, and extracts `[x^L](K_L(x, z) G(x)) = G(z)`. -/
theorem vandermonde_kernel_identity
    {R₀ : Type*} [CommRing R₀] [Algebra ℚ R₀] (k L : ℕ) (hk : 1 ≤ k) :
    let I : Ideal (MvPolynomial (Fin k) R₀) :=
      Ideal.span (Set.range fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) R₀) ^ (L + 1))
    let s : Fin k → (MvPolynomial (Fin k) R₀ ⧸ I) :=
      fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
    let vand : MvPolynomial (Fin k) R₀ ⧸ I :=
      ∏ p : { q : Fin k × Fin k // q.1 < q.2 }, (s p.1.2 - s p.1.1)
    let Mpoly : Polynomial (MvPolynomial (Fin k) R₀ ⧸ I) :=
      ∏ i : Fin k, (Polynomial.X - Polynomial.C (s i))
    ∀ (Q Rem : Polynomial (MvPolynomial (Fin k) R₀ ⧸ I)),
      (Polynomial.X : Polynomial (MvPolynomial (Fin k) R₀ ⧸ I)) ^ (L + 1) = Mpoly * Q + Rem →
      (∀ j : ℕ, k ≤ j → Rem.coeff j = 0) →
      Polynomial.C vand * Rem = 0 ∧
      ∀ (i₀ : Fin k),
        let z := s i₀
        let Dpoly : Polynomial (MvPolynomial (Fin k) R₀ ⧸ I) :=
          ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (s i))
        let Kpoly : Polynomial (MvPolynomial (Fin k) R₀ ⧸ I) :=
          ∑ j ∈ Finset.range (L + 1), Polynomial.C (z ^ (L - j)) * Polynomial.X ^ j
        Polynomial.C vand * Kpoly = Polynomial.C vand * (Dpoly * Q) ∧
        ∀ (G : Polynomial (MvPolynomial (Fin k) R₀ ⧸ I)),
          (∀ m : ℕ, L < m → G.coeff m = 0) →
          (Kpoly * G).coeff L = G.eval z := by
  intro I s vand M Q Rem h hr
  have hs (i : Fin k) : s i ^ (L+1) = 0 := by
    unfold s
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i,rfl⟩
  exact kernel_div hk s hs Q Rem h hr

/-- **Lemma: Reciprocal Variable Reversal and Forced-Cut Gluing.** -/
theorem reciprocal_reversal_and_cut_gluing {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∀ (ω : EdgeOrientation G) (α β : V →₀ ℕ),
      (∀ v : V, α v + β v = deg G v) →
      (graphPolynomial G ω).coeff β =
        (-1 : ℚ) ^ (numEdges G) * (graphPolynomial G ω).coeff α) ∧
    (∀ (a : V → ℤ) (A : Finset V),
      let R : Set V := (A : Set V)ᶜ
      GraphCapSurvivesInt (G.induce R) (fun w => a w.1) →
      (GraphCapSurvivesInt (G.induce (A : Set V))
        (fun u => a u.1 - (Nat.card { w : V // w ∉ A ∧ G.Adj u.1 w } : ℤ)) ∨
        PaysDemands G A (fun v => (deg G v : ℤ) - a v)) →
      GraphCapSurvivesInt G a) ∧
    (∀ (a : V → ℕ),
      (GraphCapFails G a ∧
        ∀ (Z : Finset V), Z.card < Fintype.card V →
          GraphCapSurvivesInt (G.induce (Z : Set V)) (fun u => (a u.1 : ℤ))) →
      (∀ v : V, 1 ≤ (deg G v : ℤ) - (a v : ℤ)) ∧
        ∀ U : Finset V, ¬ PaysDemands G U (fun v => (deg G v : ℤ) - (a v : ℤ))) ∧
    (Nonempty V → ∀ (a : V → ℕ),
      (∀ U : Finset V, ¬ PaysDemands G U (fun v => (deg G v : ℤ) - (a v : ℤ))) →
      GraphCapFails G a) := by
  classical
  refine ⟨reverse_coeff, glue_payment G, ?_, ?_⟩
  · rintro a ⟨hf,hs⟩
    have hnp (A : Finset V) : ¬ PaysDemands G A (fun v => (deg G v : ℤ) - (a v : ℤ)) := by
      intro hp
      obtain ⟨v,hv⟩ := hp.1
      have hlt : Aᶜ.card < Fintype.card V :=
        Finset.card_lt_univ_of_notMem (x := v) (by simp [hv])
      have hr : GraphCapSurvivesInt (G.induce (A : Set V)ᶜ) (fun w => (a w.val : ℤ)) := by
        have aux (S : Set V) [Fintype S] (he : S = (Aᶜ : Finset V)) :
            GraphCapSurvivesInt (G.induce S) (fun w => (a w.val : ℤ)) := by
          subst S
          convert! hs Aᶜ hlt using 1
        exact aux _ (Finset.coe_compl A).symm
      have hg := glue_payment G (fun v => a v) A hr (Or.inr hp)
      obtain ⟨t,ht,hn⟩ := hg.2 (orient _)
      exact hn (hf _ t (fun x => Int.ofNat_le.mp (ht x)))
    refine ⟨?_, hnp⟩
    intro v
    by_contra h
    apply hnp {v}
    refine ⟨Finset.singleton_nonempty v, fun ω => ⟨0,?_,?_⟩⟩
    · have he : ∀ x y, ¬ (G.induce (↑({v} : Finset V) : Set V)).Adj x y := by
        intro x y hxy
        have hx : x.val = v := Finset.mem_singleton.mp x.property
        have hy : y.val = v := Finset.mem_singleton.mp y.property
        exact hxy.ne (Subtype.ext (hx.trans hy.symm))
      rw [empty_product he]
      simp
    · intro x
      have hx : x.val = v := Finset.mem_singleton.mp x.property
      simp only [hx, zero_apply, Nat.cast_zero]
      omega
  · intro hV a hnp ω t ht
    by_contra hn
    let A : Finset V := Finset.univ
    let R : Set V := (A : Set V)ᶜ
    have hw : weight R t ≤ numEdges (G.induce R) := by
      have h : weight R t = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        exact (x.property (Finset.mem_univ _)).elim
      rw [h]
      exact Nat.zero_le _
    have hs := unglue_rows (A := (A : Set V)) (R := R) (fun _ => Iff.rfl)
      (fun v => (a v : ℤ)) ω t (fun v => Int.ofNat_le.mpr (ht v)) hn hw
    apply hnp A
    apply (pay_iff G (fun v => a v) A Finset.univ_nonempty).mpr
    convert! hs using 1

end EarthMoon
