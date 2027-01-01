import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Polynomial.RingDivision
import EarthMoon.Polynomial.CappedRing
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Clique Merging, Spoke Omissions, and One-Short Patch Identities

Main declarations:
- `EarthMoon.clique_merge_and_cyclic_omissions`
- `EarthMoon.short_patch_annihilation_and_shifts`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

noncomputable section
open MvPolynomial
private abbrev MP (V : Type*) := MvPolynomial V ℚ

section
variable {V : Type*}

private def spokes (Y : Finset V) (t : MP V) := ∏ y ∈ Y, (t - X y)

-- This records a Vandermonde factor without choosing an order on the vertices.
-- Each insertion accounts for the differences between the new vertex and Y.
private inductive CliqueFactor : Finset V → MP V → Prop
| nil (P) : CliqueFactor ∅ P
| step {Y P} {x : V} [DecidableEq V] (hx : x ∉ Y) (h : CliqueFactor Y P) :
    CliqueFactor (insert x Y) (spokes Y (X x) * P)

private lemma CliqueFactor.mul {Y : Finset V} {P : MP V} (h : CliqueFactor Y P) (Q : MP V) :
    CliqueFactor Y (P * Q) := by
  induction h with
  | nil => exact .nil _
  | step hx _ ih => rw [mul_assoc]; exact .step hx ih

private lemma CliqueFactor.of_dvd {Y : Finset V} {P Q : MP V} (h : CliqueFactor Y P) (hd : P ∣ Q) :
    CliqueFactor Y Q := by
  obtain ⟨K,rfl⟩ := hd
  exact h.mul K

private lemma clique_prod {E : Type*} (f : E → MP V) (key : E → Sym2 V)
    (Y : Finset V) (S : Finset E)
    (h : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v →
      ∃ e ∈ S, key e = s(u,v) ∧ X u - X v ∣ f e) :
    CliqueFactor Y (∏ e ∈ S, f e) := by
  classical
  induction Y using Finset.induction_on generalizing S with
  | empty => exact .nil _
  | @insert x Y hx ih =>
    have hh (v : Y) := h x (by simp) v (by simp) (by
      intro he; exact hx (he.symm ▸ v.property))
    choose g hg hk hd using hh
    let T := Finset.univ.image g
    have hin : Function.Injective g := by
      intro u v he
      have eq := (hk u).symm.trans ((congrArg key he).trans (hk v))
      apply Subtype.ext
      rcases Sym2.eq_iff.mp eq with ⟨_,e⟩|⟨e,e'⟩
      · exact e
      · exact e'.trans e
    have hs : T ⊆ S := by
      intro e he
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
      exact hg v
    have hy : CliqueFactor Y (∏ e ∈ S \ T, f e) := by
      apply ih
      intro u hu v hv huv
      obtain ⟨e,he,heq,he'⟩ := h u (by simp [hu]) v (by simp [hv]) huv
      refine ⟨e,Finset.mem_sdiff.mpr ⟨he,?_⟩,heq,he'⟩
      intro ht
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ht
      rcases Sym2.eq_iff.mp ((hk w).symm.trans heq) with ⟨rfl,_⟩|⟨rfl,_⟩ <;> contradiction
    apply (CliqueFactor.step hx hy).of_dvd
    rw [← Finset.prod_sdiff hs, mul_comm (∏ e ∈ S \ T, f e)]
    apply mul_dvd_mul _ dvd_rfl
    unfold spokes T
    rw [Finset.prod_image hin.injOn, ← Finset.prod_attach]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => hd i)

-- Removing a linear factor at x may lose the other roots over a ring with
-- zero divisors. Multiplying the quotient by the spokes at x restores them.
open Polynomial in
private lemma clique_roots {R : Type*} [CommRing R] (q : MP V →+* R)
    {Y : Finset V} {P : MP V} (h : CliqueFactor Y P) (p : Polynomial R)
    (hp : ∀ y ∈ Y, p.eval (q (MvPolynomial.X y)) = 0) :
    (∏ y ∈ Y, (Polynomial.X - Polynomial.C (q (MvPolynomial.X y)))) ∣
      Polynomial.C (q P) * p := by
  induction h generalizing p with
  | nil => simp
  | @step Y P x _ hx _ ih =>
    obtain ⟨r,hr⟩ := Polynomial.dvd_iff_isRoot.mpr (hp x (by simp))
    have he : ∀ y ∈ Y, (Polynomial.C (q (spokes Y (MvPolynomial.X x))) * r).eval
        (q (MvPolynomial.X y)) = 0 := by
      intro y hy
      have hh := hp y (by simp [hy])
      rw [hr, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hh
      rw [Polynomial.eval_mul, Polynomial.eval_C, spokes, map_prod, ← Finset.mul_prod_erase _ _ hy,
        map_sub, mul_right_comm, ← neg_sub, neg_mul, hh, neg_zero, zero_mul]
    rw [Finset.prod_insert hx, hr, map_mul, map_mul]
    convert mul_dvd_mul (dvd_refl (Polynomial.X - Polynomial.C (q (MvPolynomial.X x))))
      (ih _ he) using 1
    ring

private def kerSum {R : Type*} [CommRing R] (L : ℕ) (x z : R) :=
  ∑ j ∈ Finset.range (L+1), x^j * z^(L-j)

private lemma map_kerSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (L : ℕ) (x z : R) : f (kerSum L x z) = kerSum L (f x) (f z) := by
  simp only [kerSum, map_sum, map_mul, map_pow]

private lemma ker_zero {R : Type*} [CommRing R] (L : ℕ) (x : R) :
    kerSum L x 0 = x^L := by
  unfold kerSum
  rw [Finset.sum_eq_single_of_mem L (by simp)]
  · simp
  intro i hi hi'
  rw [zero_pow (by have := Finset.mem_range.mp hi; omega), mul_zero]

private lemma cap_pow (a : V → ℕ) (v : V) {n : ℕ} (h : a v < n) :
    (X v : MP V)^n ∈ cappedIdeal a :=
  Ideal.mem_of_dvd _ (pow_dvd_pow _ h) (Ideal.subset_span ⟨v,rfl⟩)

private lemma replace_spokes (a : V → ℕ) (x : V) (L : ℕ) (Y : Finset V)
    (z P F : MP V) (hw : CliqueFactor Y P)
    (hz : z^(L+1) ∈ cappedIdeal a)
    (hs : (z = 0 ∧ ∀ y ∈ Y, a y < L) ∨
      ((∀ y ∈ Y, a y ≤ L) ∧ spokes Y z ∣ F))
    (hf : spokes Y (X x) * (P * F) ∈ cappedIdeal a) :
    kerSum L (X x) z * (P * F) ∈ cappedIdeal a := by
  let q := Ideal.Quotient.mk (cappedIdeal a)
  let p := kerSum L Polynomial.X (Polynomial.C (q z))
  have hr : ∀ y ∈ Y, (Polynomial.C (q F) * p).eval (q (X y)) = 0 := by
    intro y hy
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    have hp : p.eval (q (X y)) = kerSum L (q (X y)) (q z) := by
      simp [p, kerSum, Polynomial.eval_finsetSum]
    rw [hp]
    rcases hs with ⟨rfl,ht⟩|⟨ht,hd⟩
    · rw [map_zero, ker_zero, ← map_pow, show q (X y ^ L) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (cap_pow a y (ht y hy)), mul_zero]
    obtain ⟨b,hb⟩ := (Finset.dvd_prod_of_mem (fun v => z - X v) hy).trans hd
    have hg := geom_sum₂_mul (q (X y)) (q z) (L+1)
    rw [← map_pow, ← map_pow, show q (X y ^ (L+1)) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (cap_pow a y (Nat.lt_succ_of_le (ht y hy))),
        show q (z ^ (L+1)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz, sub_zero] at hg
    rw [hb, map_mul, map_sub, mul_comm, ← mul_assoc, ← neg_sub (q (X y))]
    simp only [Nat.add_sub_cancel] at hg
    change kerSum L (q (X y)) (q z) * _ = 0 at hg
    rw [show kerSum L (q (X y)) (q z) * -(q (X y) - q z) = 0 by
      rw [mul_neg (kerSum L (q (X y)) (q z)) (q (X y) - q z), hg, neg_zero], zero_mul]
  -- Monic division commutes with scalar multiplication. Thus we can divide
  -- the kernel itself and keep both P and F as factors after evaluation.
  let M := ∏ y ∈ Y, (Polynomial.X - Polynomial.C (q (X y)))
  have hm : M.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hd := clique_roots q hw _ hr
  rw [← mul_assoc, ← map_mul, ← Polynomial.smul_eq_C_mul] at hd
  have hb := (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hd
  rw [Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul] at hb
  have he := congrArg (Polynomial.eval (q (X x))) hb
  have hp : p.eval (q (X x)) = kerSum L (q (X x)) (q z) := by
    simp [p, kerSum, Polynomial.eval_finsetSum]
  rw [Polynomial.modByMonic_eq_sub_mul_div, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_mul, hp, Polynomial.eval_zero, mul_sub, sub_eq_zero] at he
  have hh : q (spokes Y (X x) * (P * F)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have hm' : M.eval (q (X x)) = q (spokes Y (X x)) := by
    simp [M, Polynomial.eval_prod, spokes]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = 0
  rw [map_mul, map_kerSum, mul_comm, map_mul, he, hm', ← mul_assoc,
    mul_comm (q P * q F), ← map_mul, ← map_mul, hh, zero_mul]

open Polynomial in
private lemma extract_kernel {R : Type*} [CommRing R] (n L : ℕ) (hn : n ≤ L)
    (z : R) (hz : z^(L+1) = 0) (p : Polynomial R)
    (hd : Polynomial.X^(n+1) ∣ kerSum L Polynomial.X (Polynomial.C z) * p) :
    z^(L-n) * p.eval z = 0 := by
  let K := kerSum L Polynomial.X (Polynomial.C z)
  have hg : K * (Polynomial.X - Polynomial.C z) = Polynomial.X^(L+1) := by
    have hh := geom_sum₂_mul Polynomial.X (Polynomial.C z) (L+1)
    rw [← map_pow, hz, map_zero, sub_zero] at hh
    simpa only [K,kerSum,Nat.add_sub_cancel] using hh
  have hd' : Polynomial.X^(n+1) ∣ K * Polynomial.C (p.eval z) := by
    have h : Polynomial.X^(n+1) ∣ K * (p - Polynomial.C (p.eval z)) := by
      obtain ⟨b,hb⟩ := Polynomial.dvd_iff_isRoot.mpr
        (show (p - Polynomial.C (p.eval z)).eval z = 0 by simp)
      rw [hb, ← mul_assoc, hg]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    rw [mul_sub] at h
    exact (dvd_sub_right hd).mp h
  have h := Polynomial.X_pow_dvd_iff.mp hd' n (by omega)
  rw [Polynomial.coeff_mul_C] at h
  have hc : K.coeff n = z^(L-n) := by
    unfold K kerSum
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem n
      (Finset.mem_range.mpr (by omega))]
    · rw [← map_pow, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_left rfl, one_mul]
    intro j _ hj
    rw [← map_pow, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]; simp [Ne.symm hj]
  rwa [hc] at h

private lemma cap_map {R : Type*} [CommRing R] (a : V → ℕ) (I : Ideal R)
    [Algebra ℚ R] (φ : MP V →ₐ[ℚ] R)
    (h : ∀ v, φ (X v) ^ (a v+1) ∈ I)
    {P : MP V} (hp : P ∈ cappedIdeal a) : φ P ∈ I := by
  suffices cappedIdeal a ≤ Ideal.comap φ I from this hp
  apply Ideal.span_le.mpr
  rintro _ ⟨v,rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, map_pow]
  exact h v

variable [DecidableEq V]
private def put (x : V) (z : MP V) := aeval (R := ℚ) (fun v => if v = x then z else X v)

-- Extract the coefficient at the actual cap a x. The unused part of L
-- becomes a power of z, which accounts for the cap lost during merging.
private lemma eliminate (a : V → ℕ) (x : V) (L : ℕ) (hn : a x ≤ L)
    (z F : MP V) (hz : z^(L+1) ∈ cappedIdeal a) (hs : put x (0 : MP V) z = z)
    (hf : kerSum L (X x) z * F ∈ cappedIdeal a) :
    z^(L-a x) * put x z F ∈ cappedIdeal a := by
  let q := Ideal.Quotient.mkₐ ℚ (cappedIdeal a)
  let φ : MP V →ₐ[ℚ] Polynomial (MP V ⧸ cappedIdeal a) :=
    aeval (fun v => if v = x then Polynomial.X else Polynomial.C (q (X v)))
  have hφ (v : V) : φ (X v) = if v = x then Polynomial.X else Polynomial.C (q (X v)) :=
    aeval_X _ _
  have hc (P : MP V) : φ (put x 0 P) = Polynomial.C (q (put x 0 P)) := by
    induction P using MvPolynomial.induction_on with
    | C r => simp [put, Polynomial.algebraMap_apply]
    | add p b ih ik => simp only [map_add, ih, ik]
    | mul_X p v ih =>
      simp only [map_mul, ih]
      by_cases h : v = x <;> simp [put, h, hφ]
  have he (P : MP V) : (φ P).eval (q z) = q (put x z P) := by
    induction P using MvPolynomial.induction_on with
    | C r => simp [put, φ, Polynomial.algebraMap_apply]
    | add p b ih ik => simp [ih, ik]
    | mul_X p v ih =>
      by_cases h : v = x <;> simp [ih, hφ, put, h]
  have hd : Polynomial.X^(a x+1) ∣ φ (kerSum L (X x) z * F) := by
    refine (Ideal.mem_span_singleton (α := Polynomial (MP V ⧸ cappedIdeal a))).mp ?_
    refine cap_map (R := Polynomial (MP V ⧸ cappedIdeal a)) a _ φ ?_ hf
    intro v
    rw [hφ]
    split
    · subst v; exact Ideal.mem_span_singleton_self _
    · have h : q (X v ^ (a v + 1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (cap_pow a v (by omega))
      rw [← map_pow, ← map_pow, h, map_zero]
      exact zero_mem _
  have hez := hc z
  rw [hs] at hez
  rw [map_mul, show φ (kerSum L (X x) z) = kerSum L (φ (X x)) (φ z) by simp [kerSum]] at hd
  rw [hφ, ite_eq_left rfl, hez] at hd
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = 0
  rw [map_mul, map_pow, ← he]
  exact extract_kernel _ _ hn _ (by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hz) _ hd

private lemma omit_hub (a : V → ℕ) (x : V) (Y : Finset V) (P F : MP V)
    (hw : CliqueFactor Y P)
    (hs : (∀ y ∈ Y, a y < a x) ∨ ((∀ y ∈ Y, a y ≤ a x) ∧ spokes Y (X x) ∣ F))
    (hf : spokes Y (X x) * (P * F) ∈ cappedIdeal a) :
    put x 0 (P * F) ∈ cappedIdeal a := by
  have h : kerSum (a x) (X x) 0 * (P * F) ∈ cappedIdeal a := by
    rcases hs with h|h
    · exact replace_spokes a x _ Y 0 P F hw (by simp) (.inl ⟨rfl,h⟩) hf
    have hh := replace_spokes a x (a x) Y (X x) P F hw (cap_pow a x (by omega)) (.inr h) hf
    have he : kerSum (a x) (X x) (X x) =
        C ((a x + 1 : ℕ) : ℚ) * (X x : MP V)^(a x) := by
      unfold kerSum
      rw [Finset.sum_congr rfl (g := fun _ => (X x : MP V)^(a x)) (by
        intro j hj
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))])]
      simp [nsmul_eq_mul]
    rw [he, mul_assoc] at hh
    have hu : IsUnit (C ((a x + 1 : ℕ) : ℚ) : MP V) :=
      (isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero (a x) : ((a x + 1 : ℕ) : ℚ) ≠ 0)).map C
    rw [ker_zero]
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp hh
  simpa using eliminate a x _ le_rfl 0 _ (by simp) (by simp) h

variable [Fintype V]

omit [DecidableEq V] in
private lemma mem_cap {a : V → ℕ} {P : MP V} :
    P ∈ cappedIdeal a ↔ CapFails a P := capFails_iff_coeff_zero.2.1 _ _

private lemma reduced_cap (a d : V → ℕ) (P : MP V)
    (h : (∏ v, (-X v)^d v) * P ∈ cappedIdeal a) :
    CapFailsInt (fun v => (a v : ℤ) - d v) P := by
  let t := Finsupp.equivFunOnFinite.symm d
  have ht : (∏ v, (-X v : MP V)^d v) = C ((-1 : ℚ)^(∑ v, d v)) * monomial t 1 := by
    simp only [show ∀ v, (-X v : MP V)^d v = (-1)^d v * X v ^ d v from fun v => neg_pow _ _, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_pow,
      map_neg, map_one]
    congr 1
    simp_rw [X_pow_eq_monomial]
    rw [← monomial_sum_prod]
    simp [show ∑ v, Finsupp.single v (d v) = t by ext; simp [sum_apply,
      Finsupp.single_apply, t]]
  rw [ht, mul_assoc] at h
  have hu : IsUnit (C ((-1 : ℚ)^(∑ v, d v)) : MP V) :=
    ((isUnit_one.neg).pow _).map C
  have hh := mem_cap.mp ((Ideal.unit_mul_mem_iff_mem _ hu).mp h)
  right
  intro e he
  have h' := hh (t+e) (by
    intro v
    have := he v
    dsimp at this
    simp [t]
    omega)
  simpa [coeff_monomial_mul] using h'

omit [DecidableEq V] [Fintype V] in
private lemma project_cap {W : Type*} (a : V → ℕ) (f : W → V) (g : V → MP W)
    (h : ∀ v, g v = 0 ∨ ∃ w, f w = v ∧ g v = X w) {P : MP V}
    (hp : P ∈ cappedIdeal a) : aeval g P ∈ cappedIdeal (fun w => a (f w)) := by
  refine cap_map (R := MP W) a _ (aeval g) ?_ hp
  intro v
  rw [aeval_X]
  rcases h v with h | ⟨w,rfl,h⟩
  · simp [h]
  rw [h]
  exact cap_pow _ w (by simp)

private abbrev Pairs {W : Type*} (r : W → W → Prop) :=
  {p : W × W // p.1 ≠ p.2 ∧ r p.1 p.2}

private def tour {W : Type*} (r : W → W → Prop) :=
  ∀ u v, u ≠ v → (r u v ↔ ¬r v u)

private def pairProd {W : Type*} [Fintype W] [DecidableEq W] (r : W → W → Prop)
    (m : W → W → ℕ) (f : W → MP V) :=
  ∏ p : Pairs r, (f p.1.1 - f p.1.2)^m p.1.1 p.1.2

private def bump {W : Type*} [DecidableEq W] (z : W) (d : W → ℕ) (u w : W) :=
  if u = z then d w else if w = z then d u else 0

omit [DecidableEq V] [Fintype V] in
private lemma pair_star {W : Type*} [Fintype W] [DecidableEq W]
    (r : W → W → Prop) (hr : tour r) (m : W → W → ℕ) (f : W → MP V)
    (z : W) (d : W → ℕ) (hz : d z = 0) :
    Associated (pairProd r (fun u v => m u v + bump z d u v) f)
      (pairProd r m f * ∏ v, (f z - f v)^d v) := by
  let g (p : Pairs r) (v : W) : MP V :=
    if p.val = (z,v) ∨ p.val = (v,z) then (f z - f v)^d v else 1
  have he (v : W) : (∏ p, g p v) = (f z - f v)^d v := by
    by_cases hv : z = v
    · subst v; simp [g,hz]
    obtain ⟨p,hp⟩ : ∃ p : Pairs r, p.val = (z,v) ∨ p.val = (v,z) := by
      by_cases h : r z v
      · exact ⟨⟨(z,v),hv,h⟩,.inl rfl⟩
      · exact ⟨⟨(v,z),(Ne.symm hv),(hr v z (Ne.symm hv)).mpr h⟩,.inr rfl⟩
    rw [Finset.prod_eq_single_of_mem p (Finset.mem_univ _)]
    · simp [g,hp]
    intro b _ hb
    unfold g
    split
    · next hh =>
      exfalso
      rcases p with ⟨p,hp'⟩
      rcases b with ⟨b,hb'⟩
      change p = _ ∨ p = _ at hp
      change b = _ ∨ b = _ at hh
      rcases hp with rfl|rfl <;> rcases hh with rfl|rfl
      · exact hb rfl
      · exact (hr z v hv).mp hp'.2 hb'.2
      · exact (hr z v hv).mp hb'.2 hp'.2
      · exact hb rfl
    · rfl
  simp only [pairProd, pow_add, Finset.prod_mul_distrib]
  simp_rw [← he]
  rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun v p => g p v)]
  apply Associated.mul_left
  refine Associated.prod (M := MP V) (Finset.univ : Finset (Pairs r)) _ _ ?_
  rintro ⟨⟨u,w⟩,hu,_⟩ _
  change Associated ((f u - f w)^bump z d u w) _
  by_cases h : u = z
  · subst u
    simp [g, bump, hu.symm]
  by_cases k : w = z
  · subst w
    simp [g, bump, h]
    apply associated_of_dvd_dvd <;> apply pow_dvd_pow_of_dvd <;> rw [← neg_sub (f z) (f u)]
    · exact neg_dvd.mpr dvd_rfl
    · exact dvd_neg.mpr dvd_rfl
  simp [g, bump, h, k]

private abbrev Away (x : V) := {v : V // v ≠ x}

private def remDeg (G : MultiGraph V) (x : V) (Y : Finset V) (v : Away x) :=
  if v.val ∈ Y then G.mult x v.val - 1 else G.mult x v.val

private def liftX (x : V) (v : Away x) : MP V := X v.val

private lemma spoke_prod (x : V) (Y : Finset V) (hx : x ∉ Y) (t : MP V) :
    spokes Y t = ∏ v : Away x, (t - liftX x v)^(if v.val ∈ Y then 1 else 0 : ℕ) := by
  unfold spokes liftX
  have aux (b : MP V) (p : Prop) [Decidable p] : b^(if p then 1 else 0 : ℕ) = if p then b else 1 := by split <;> simp
  simp only [aux, ← Finset.prod_filter]
  symm
  apply Finset.prod_bij (fun v _ => v.val)
  · simp
  · exact fun _ _ _ _ => Subtype.ext
  · intro v hv
    exact ⟨⟨v,by aesop⟩,by simp [hv],rfl⟩
  · intros; rfl

private lemma multi_mem (G : MultiGraph V) (a : V → ℕ)
    (hf : multiGraphCapFails G (fun v => (a v : ℤ))) (r : V → V → Prop) (hr : tour r) :
    pairProd r G.mult X ∈ cappedIdeal a := by
  apply mem_cap.mpr
  have hh : CapFailsInt (fun v => (a v : ℤ)) (pairProd r G.mult X) := by
    unfold pairProd Pairs
    convert! hf r hr using 3
  rcases hh with ⟨v,hv⟩|h
  · dsimp at hv; omega
  exact fun t ht => h t (fun v => Int.ofNat_le.mpr (ht v))

private lemma multi_goal (G : MultiGraph V) (a : V → ℤ)
    (hf : ∀ r, tour r → CapFailsInt a (pairProd r G.mult X)) : multiGraphCapFails G a := by
  intro r hr
  have h := hf r hr
  unfold pairProd Pairs at h
  convert! h using 3

private lemma multi_split (G : MultiGraph V) (a : V → ℕ)
    (hf : multiGraphCapFails G (fun v => (a v : ℤ)))
    (x : V) (Y : Finset V) (hx : x ∉ Y)
    (r : Away x → Away x → Prop) (hr : tour r) (m : Away x → Away x → ℕ)
    (hm : ∀ u w, u ≠ w → G.mult u.val w.val ≤ m u w) :
    spokes Y (X x) * (pairProd r m (liftX x) *
      ∏ v : Away x, (X x - liftX x v)^remDeg G x Y v) ∈ cappedIdeal a := by
  let R : V → V → Prop := fun u w =>
    if h : u = x then True else if k : w = x then False else r ⟨u,h⟩ ⟨w,k⟩
  have hR : tour R := by
    intro u w h
    by_cases hu : u = x <;> by_cases hw : w = x
    · exact (h (hu.trans hw.symm)).elim
    · simp [R,hu,hw]
    · simp [R,hu,hw]
    · simpa [R,hu,hw] using hr ⟨u,hu⟩ ⟨w,hw⟩ (fun e => h (congrArg Subtype.val e))
  let j : Pairs r ⊕ Away x → Pairs R := Sum.elim
    (fun p => ⟨(p.val.1.val,p.val.2.val),fun h => p.property.1 (Subtype.ext h),
      by simp [R,p.val.1.property,p.val.2.property,p.property.2]⟩)
    (fun v => ⟨(x,v.val),Ne.symm v.property,by simp [R]⟩)
  have bj : Function.Bijective j := by
    constructor
    · rintro (p|v) (q|w) h
      all_goals have he := congrArg Subtype.val h
      all_goals simp only [j,Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq] at he
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext (Subtype.ext he.1) (Subtype.ext he.2)))
      · exact (p.val.1.property he.1).elim
      · exact (q.val.1.property he.1.symm).elim
      · exact congrArg Sum.inr (Subtype.ext he.2)
    · rintro ⟨⟨u,v⟩,huv,h⟩
      change R u v at h
      by_cases hu : u = x
      · subst u; exact ⟨.inr ⟨v,Ne.symm huv⟩,rfl⟩
      by_cases hv : v = x
      · simp [R,hu,hv] at h
      exact ⟨.inl ⟨(⟨u,hu⟩,⟨v,hv⟩),fun e => huv (congrArg Subtype.val e),
        by simpa [R,hu,hv] using h⟩,rfl⟩
  let f (p : Pairs R) : MP V := (X p.val.1 - X p.val.2)^G.mult p.val.1 p.val.2
  have he : (∏ p, f p) = ∏ p, f (j p) :=
    (Fintype.prod_equiv (Equiv.ofBijective _ bj) _ f (fun _ => rfl)).symm
  apply Ideal.mem_of_dvd _ _ (multi_mem G a hf R hR)
  have he' : pairProd R G.mult (X : V → MP V) = ∏ p, f (j p) := by
    unfold pairProd; convert! he using 2; ext; simp
  rw [he', Fintype.prod_sum_type, mul_left_comm, spoke_prod x Y hx, ← Finset.prod_mul_distrib]
  apply mul_dvd_mul
  · exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow _ (hm _ _ p.property.1))
  apply Finset.prod_dvd_prod_of_dvd
  intro v _
  rw [← pow_add]
  apply pow_dvd_pow
  change G.mult x v.val ≤ _
  unfold remDeg
  split <;> omega

private lemma pair_clique (x : V) (Y : Finset V) (hx : x ∉ Y)
    (r : Away x → Away x → Prop) (hr : tour r) (m : Away x → Away x → ℕ)
    (hm : ∀ u w, u.val ∈ Y → w.val ∈ Y → u ≠ w → 1 ≤ m u w) :
    CliqueFactor Y (pairProd r m (liftX x)) := by
  apply clique_prod _ (fun p => s(p.val.1.val,p.val.2.val))
  intro u hu v hv huv
  let b : Away x := ⟨u,by aesop⟩
  let c : Away x := ⟨v,by aesop⟩
  have hn : b ≠ c := fun he => huv (congrArg Subtype.val he)
  by_cases h : r b c
  · exact ⟨⟨(b,c),hn,h⟩,Finset.mem_univ _,rfl,dvd_pow_self _ (Nat.ne_of_gt (hm b c hu hv hn))⟩
  refine ⟨⟨(c,b),Ne.symm hn,(hr c b (Ne.symm hn)).mpr h⟩,Finset.mem_univ _,Sym2.eq_swap,?_⟩
  change X u - X v ∣ (X v - X u : MP V)^m c b
  rw [← neg_sub (X v : MP V) (X u), neg_dvd]
  exact dvd_pow_self _ (Nat.ne_of_gt (hm c b hv hu (Ne.symm hn)))

private def dropX (x : V) (v : V) : MP (Away x) :=
  if h : v = x then 0 else X (⟨v,h⟩ : Away x)

omit [Fintype V] in
private lemma drop_mem (a : V → ℕ) (x : V) {P : MP V} (h : P ∈ cappedIdeal a) :
    aeval (dropX x) P ∈ cappedIdeal (fun v => a v.val) := by
  refine project_cap a Subtype.val (dropX x) ?_ h
  intro v
  unfold dropX
  split
  · exact .inl rfl
  · next h => exact .inr ⟨⟨v,h⟩,rfl,rfl⟩

omit [Fintype V] in
@[simp] private lemma drop_lift (x : V) (v : Away x) :
    dropX x v.val = X v := by simp [dropX,v.property]

private lemma merge_mem (G : MultiGraph V) (a : V → ℕ) (x z : V) (Y : Finset V)
    (hf : multiGraphCapFails G (fun v => (a v : ℤ))) (hxz : x ≠ z)
    (h0 : G.mult x z = 0) (hx : x ∉ Y) (hz : z ∉ Y)
    (hn : ∀ y ∈ Y, 1 ≤ G.mult x y ∧ 1 ≤ G.mult z y)
    (L : ℕ) (hl : a x ≤ L) (hb : a z ≤ L) (hy : ∀ y ∈ Y, a y ≤ L)
    (r : Away x → Away x → Prop) (hr : tour r) :
    let z' : Away x := ⟨z,Ne.symm hxz⟩
    let m' := fun u w : Away x => if u.val ∈ Y ∧ w.val ∈ Y then
      max (G.mult u.val w.val) 1 else G.mult u.val w.val
    X z' ^ (L - a x) * pairProd r (fun u v => m' u v + bump z' (remDeg G x Y) u v) X
      ∈ cappedIdeal (fun v => a v.val) := by
  intro z' m'
  let d (v : Away x) : ℕ := if v.val ∈ Y then 1 else 0
  let m (u v : Away x) := m' u v - bump z' d u v
  have he (u v : Away x) : m' u v = m u v + bump z' d u v := by
    symm
    apply Nat.sub_add_cancel
    unfold bump
    split
    · subst u
      by_cases hv : v.val ∈ Y
      · simpa [m',z',d,hz,hv] using (hn v hv).2
      simp [d,hv]
    split
    · subst v
      by_cases hu : u.val ∈ Y
      · simpa [m',z',d,hz,hu,G.symm u.val z] using (hn u hu).2
      simp [d,hu]
    exact Nat.zero_le _
  have hw := pair_clique x Y hx r hr m (by
    intro u v hu hv _
    have hu' : u ≠ z' := by rintro rfl; exact hz hu
    have hv' : v ≠ z' := by rintro rfl; exact hz hv
    simp [m,m',bump,hu',hv',hu,hv])
  have hs := pair_star r hr m (liftX x) z' d (by simp [d,z',hz])
  rw [← show m' = _ from funext fun u => funext (he u), ← spoke_prod x Y hx] at hs
  let S := ∏ v : Away x, (X x - liftX x v)^remDeg G x Y v
  let P := pairProd r m (liftX x)
  have h : spokes Y (X x) * (P * (spokes Y (X z) * S)) ∈ cappedIdeal a := by
    rw [← mul_assoc P]
    exact Ideal.mem_of_dvd _ (mul_dvd_mul dvd_rfl (mul_dvd_mul hs.dvd dvd_rfl))
      (multi_split G a hf x Y hx r hr m'
        (by intro u v _; unfold m'; split <;> simp))
  have hq := cap_pow a z (n := L+1) (by omega)
  have hk := replace_spokes a x L Y (X z) P _ hw hq
    (.inr ⟨hy,dvd_mul_right _ _⟩) h
  have hp := drop_mem a x (eliminate a x L hl _ _ hq (by simp [put,Ne.symm hxz]) hk)
  have hfix (v : Away x) : put x (X z) (liftX x v) = liftX x v := by
    simp [put,liftX,v.property]
  have hd (v : Away x) : aeval (dropX x) (liftX x v) = X v := by simp [liftX]
  have hd' : dropX x z = X z' := drop_lift x z'
  have hsp : P * spokes Y (X z) ∣ pairProd r m' (liftX x) := hs.symm.dvd
  have hdv := map_dvd (aeval (dropX x)) (map_dvd (put x (X z)) hsp)
  change _ ∣ aeval (dropX x) (put x (X z) (pairProd r m' (liftX x))) at hdv
  have hfix' : aeval (dropX x) (put x (X z) (pairProd r m' (liftX x))) =
      pairProd r m' X := by simp only [pairProd,map_prod,map_pow,map_sub,hfix,hd]
  rw [hfix'] at hdv
  have hf' : aeval (dropX x) (put x (X z) S) =
      ∏ v : Away x, (X z' - X v : MP (Away x))^remDeg G x Y v := by
    have hxx : put x (X z) (X x) = X z := by simp [put]
    simp only [S,map_prod,map_pow,map_sub,hxx,hfix,hd,aeval_X,hd']
  rw [← mul_assoc P, map_mul, map_pow, aeval_X, hd', map_mul, map_mul, hf'] at hp
  have ht := pair_star r hr m' (X : Away x → MP (Away x)) z' (remDeg G x Y)
    (by simp [remDeg,z',h0])
  exact Ideal.mem_of_dvd _ (mul_dvd_mul dvd_rfl ((mul_dvd_mul hdv dvd_rfl).trans ht.symm.dvd)) hp

end
end

open MvPolynomial
section
variable {V : Type*} [DecidableEq V]

-- After eliminating a hub, its image (another hub or zero) still supplies
-- all of its retained spokes. A witness that becomes the hub itself uses
-- the doubled-spoke identity.
private def Source (T : Finset V) (z : MP V) :=
  z = 0 ∨ ∃ j ∈ T, z = X j

private lemma cyclic_aux {W : Type*} (a : V → ℕ) (L : ℕ) (O : V → Finset V)
    (g : V → MP W) (P : MP V) (T : Finset V)
    (ha : ∀ i ∈ T, a i = L) (hg : ∀ i ∈ T, g i = 0)
    (ho : ∀ i ∈ T, ∀ y ∈ O i, y ∉ T ∧ a y ≤ L)
    (hw : ∀ i ∈ T, CliqueFactor (O i) P)
    (hp : ∀ i ∈ T, ∀ z, put i z P = P)
    (F : MP V)
    (hs : ∀ i ∈ T, (∀ y ∈ O i, a y < L) ∨ ∃ z, Source T z ∧ spokes (O i) z ∣ F)
    (hf : (∏ i ∈ T, spokes (O i) (X i)) * (P * F) ∈ cappedIdeal a) :
    ∃ U ∈ cappedIdeal a, aeval g U = aeval g (P * F) := by
  induction T using Finset.induction_on generalizing F with
  | empty => exact ⟨P * F,by simpa using hf,rfl⟩
  | @insert x T hx ih =>
    have hxt : x ∈ insert x T := Finset.mem_insert_self _ _
    have hi {i} (h : i ∈ T) : i ∈ insert x T := Finset.mem_insert.mpr (.inr h)
    let D := ∏ i ∈ T, spokes (O i) (X i)
    have he : spokes (O x) (X x) * (P * (D * F)) ∈ cappedIdeal a := by
      rw [Finset.prod_insert hx, mul_assoc, mul_left_comm D] at hf
      exact hf
    have hl := ha x hxt
    have hy (y) (h : y ∈ O x) : a y ≤ L := (ho x hxt y h).2
    obtain ⟨z,hz,hf'⟩ : ∃ z, Source T z ∧ put x z (P * (D * F)) ∈ cappedIdeal a := by
      rcases hs x hxt with h|⟨z,hz,hd⟩
      · exact ⟨0,.inl rfl,omit_hub a x _ _ _ (hw x hxt) (.inl (hl.symm ▸ h)) he⟩
      have hdd : spokes (O x) z ∣ D * F := dvd_mul_of_dvd_right hd _
      by_cases eq : z = X x
      · subst z
        exact ⟨0,.inl rfl,omit_hub a x _ _ _ (hw x hxt) (.inr ⟨by rw [hl]; exact hy,hdd⟩) he⟩
      have hz' : Source T z ∧ z^(L+1) ∈ cappedIdeal a ∧ put x 0 z = z := by
        rcases hz with rfl|⟨j,hj,rfl⟩
        · exact ⟨.inl rfl,by simp,by simp⟩
        have hjx : j ≠ x := fun e => eq (by rw [e])
        exact ⟨.inr ⟨j,(Finset.mem_insert.mp hj).resolve_left hjx,rfl⟩,
          cap_pow a j (by rw [ha j hj]; omega),by simp [put,hjx]⟩
      have hk := replace_spokes a x L _ z _ _ (hw x hxt) hz'.2.1 (.inr ⟨hy,hdd⟩) he
      exact ⟨z,hz'.1,by simpa [hl] using eliminate a x L hl.le z _ hz'.2.1 hz'.2.2 hk⟩
    have hsp (i) (h : i ∈ T) (b : MP V) : put x z (spokes (O i) b) =
        spokes (O i) (put x z b) := by
      rw [spokes,map_prod,spokes]
      apply Finset.prod_congr rfl
      intro y hy
      have hne : y ≠ x := fun e => (ho i (hi h) y hy).1 (e.symm ▸ hxt)
      simp [put,hne]
    have hD : put x z D = D := by
      unfold D
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i h
      have hne : i ≠ x := fun e => hx (e ▸ h)
      rw [hsp i h]
      simp [put,hne]
    rw [map_mul,hp x hxt,map_mul,hD,mul_left_comm P] at hf'
    have hs' (i) (h : i ∈ T) : (∀ y ∈ O i, a y < L) ∨
        ∃ b, Source T b ∧ spokes (O i) b ∣ put x z F := by
      rcases hs i (hi h) with h'|⟨b,hb,hd⟩
      · exact .inl h'
      refine .inr ⟨put x z b,?_,by rw [← hsp i h]; exact map_dvd _ hd⟩
      rcases hb with rfl|⟨j,hj,rfl⟩
      · exact .inl (map_zero _)
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa [put] using hz
      exact .inr ⟨j,hj,by simp [put,show j ≠ x by aesop]⟩
    obtain ⟨U,hU,e⟩ := ih (fun i h => ha i (hi h)) (fun i h => hg i (hi h))
      (fun i h y hy => ⟨fun k => (ho i (hi h) y hy).1 (hi k),(ho i (hi h) y hy).2⟩)
      (fun i h => hw i (hi h)) (fun i h => hp i (hi h)) _ hs' hf'
    have hgz : aeval g z = 0 := by
      rcases hz with rfl|⟨j,hj,rfl⟩
      · simp
      · rw [aeval_X,hg j (hi hj)]
    have hφ : (aeval g).comp (put x z) = aeval g := by
      ext i
      by_cases h : i = x <;> simp [put,h,hgz,hg x hxt]
    exact ⟨U,hU,e.trans (by rw [map_mul,map_mul,← AlgHom.comp_apply,hφ])⟩
end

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

private lemma split_fail (hR : ∀ v, v ∈ R ↔ v ∉ A) (a : V → ℕ)
    (hf : GraphCapFails G a) (wa : EdgeOrientation (G.induce A))
    (wr : EdgeOrientation (G.induce R)) :
    crossPoly G A R * (rename Subtype.val (graphPolynomial _ wa) *
      rename Subtype.val (graphPolynomial _ wr)) ∈ cappedIdeal a := by
  let ω := orient G
  classical
  let f (e : G.edgeSet) : MvPolynomial V ℚ :=
    X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  let g (S : Set V) (w : EdgeOrientation (G.induce S)) (e : (G.induce S).edgeSet) : MvPolynomial V ℚ :=
    X (w.chooseDart e).fst.val - X (w.chooseDart e).snd.val
  let c (e : Crossing G A R) : MvPolynomial V ℚ := X e.1.val - X e.2.val
  let p : Pieces G A R → MvPolynomial V ℚ := Sum.elim (g A wa) (Sum.elim (g R wr) c)
  have cmp (x y : V) (e : G.edgeSet) (he : e.val = s(x,y)) :
      f e = X x - X y ∨ f e = -(X x - X y) := by
    rcases Sym2.eq_iff.mp ((ω.edge_eq e).trans he) with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl (by unfold f; rw [h,k])
    · exact Or.inr (by unfold f; rw [h,k,neg_sub])
  have ins (S : Set V) (w : EdgeOrientation (G.induce S)) (e : (G.induce S).edgeSet) :
      f (inside G S e) = g S w e ∨ f (inside G S e) = -g S w e := by
    apply cmp
    exact congrArg (Sym2.map Subtype.val) (w.edge_eq e).symm
  have hp : (∏ e, p e) = crossPoly G A R * (rename Subtype.val (graphPolynomial _ wa) * rename Subtype.val (graphPolynomial _ wr)) := by
    have bg (S : Set V) (w : EdgeOrientation (G.induce S)) : rename Subtype.val (graphPolynomial _ w) = ∏ e, g S w e := by
      simp only [graphPolynomial, map_prod, map_sub, rename_X, g]
      rfl
    rw [bg, bg, Fintype.prod_sum_type, Fintype.prod_sum_type]
    change (∏ e, g A wa e) * ((∏ e, g R wr e) * crossPoly G A R) = _
    ac_rfl
  have hf' : graphPolynomial G ω = ∏ e : Pieces G A R, f (joinEdge G A R e) :=
    (Fintype.prod_equiv (Equiv.ofBijective _ (join_bij G hR)) _ f (fun _ => rfl)).symm
  rw [← hp]
  have hs := prod_sign (fun e => f (joinEdge G A R e)) p (by
    rintro (e | e | e)
    · exact ins A wa e
    · exact ins R wr e
    · exact cmp e.1.val e.2.val _ rfl)
  have hh := mem_cap.mpr (hf ω)
  rw [hf'] at hh
  rcases hs with h | h <;> simpa [h] using hh

end Split

section
variable {V : Type*} [Fintype V]

private lemma mono_fail {G H : SimpleGraph V} {a : V → ℕ}
    (hf : GraphCapFails G a) (hle : G ≤ H) : GraphCapFails H a := by
  intro w
  let j : G.edgeSet → H.edgeSet := fun e => ⟨e.val, edgeSet_mono hle e.property⟩
  have hin : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun e : H.edgeSet => e.val) h)
  let u : EdgeOrientation G :=
    { chooseDart := fun e => ⟨(w.chooseDart (j e)).toProd,by
        change (w.chooseDart (j e)).edge ∈ G.edgeSet
        rw [w.edge_eq]; exact e.property⟩
      edge_eq := fun e => w.edge_eq (j e) }
  apply mem_cap.mp
  apply Ideal.mem_of_dvd _ _ (mem_cap.mpr (hf u))
  let f (e : H.edgeSet) : MP V := X (w.chooseDart e).fst - X (w.chooseDart e).snd
  have h := Finset.prod_dvd_prod_of_subset _ Finset.univ f
    (Finset.subset_univ (Finset.univ.image j))
  rw [Finset.prod_image hin.injOn] at h
  exact h

private lemma cross_row (G : SimpleGraph V) (B : Set V) (i : V) :
    (∏ v : {v : V // v ∈ B ∧ G.Adj i v}, (X i - X v.val : MP V)) =
      ∏ v : B, if G.Adj i v.val then (X i - X v.val : MP V) else 1 := by
  rw [← Finset.prod_filter]
  apply Finset.prod_bij (fun v _ => (⟨v.val,v.property.1⟩ : B))
  · exact fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.property.2⟩
  · exact fun _ _ _ _ h => Subtype.ext (congrArg (fun v : B => v.val) h)
  · exact fun v h => ⟨⟨v.val,v.property,(Finset.mem_filter.mp h).2⟩,Finset.mem_univ _,rfl⟩
  · intros; rfl

private lemma graph_clique (H : SimpleGraph V) (B : Set V)
    (w : EdgeOrientation (H.induce B)) (Y : Finset V) (hy : ∀ y ∈ Y, y ∈ B)
    (hc : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → H.Adj u v) :
    CliqueFactor Y (rename Subtype.val (graphPolynomial _ w)) := by
  simp only [graphPolynomial,map_prod,map_sub,rename_X]
  apply clique_prod _ (fun e => Sym2.map Subtype.val e.val)
  intro u hu v hv huv
  let e : (H.induce B).edgeSet :=
    ⟨s((⟨u,hy u hu⟩ : B),(⟨v,hy v hv⟩ : B)),hc _ hu _ hv huv⟩
  refine ⟨e,Finset.mem_univ _,rfl,?_⟩
  have h : s((w.chooseDart e).fst.val,(w.chooseDart e).snd.val) = s(u,v) :=
    congrArg (Sym2.map Subtype.val) (w.edge_eq e)
  rcases Sym2.eq_iff.mp h with ⟨h,k⟩ | ⟨h,k⟩
  · rw [h,k]
  · rw [h,k,← neg_sub (X u : MP V) (X v),dvd_neg]

variable [DecidableEq V]

private lemma spokes_sub (Y : Finset V) (B : Set V) (hy : ∀ y ∈ Y, y ∈ B) (x : V) :
    spokes Y (X x) = ∏ v : B, if v.val ∈ Y then (X x - X v.val : MP V) else 1 := by
  rw [← Finset.prod_filter]
  symm
  apply Finset.prod_bij (fun v _ => v.val)
  · simp
  · exact fun _ _ _ _ => Subtype.ext
  · exact fun v hv => ⟨⟨v,hy v hv⟩,by simp [hv],rfl⟩
  · intros; rfl

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]
private lemma cyclic_graph (G H : SimpleGraph V) (a : V → ℕ) (L : ℕ) (Z : Finset V)
    (O : V → Finset V) (hf : GraphCapFails H a) (hi : G.IsIndepSet (Z : Set V))
    (ha : ∀ i ∈ Z, a i = L) (hb : ∀ v ∉ Z, a v ≤ L)
    (ho : ∀ i ∈ Z, ∀ y ∈ O i, G.Adj i y ∧ y ∉ Z)
    (hs : ∀ i ∈ Z, (O i).Nonempty → (∀ y ∈ O i, a y < L) ∨
      ∃ j ∈ Z.erase i, (∀ y ∈ O i, G.Adj j y) ∧ Disjoint (O i) (O j))
    (he : ∀ i ∈ Z, ∀ v, H.Adj i v ↔ G.Adj i v)
    (hc : ∀ i ∈ Z, ∀ u ∈ O i, ∀ v ∈ O i, u ≠ v → H.Adj u v)
    (A B : Set V) (hA : ∀ v, v ∈ A ↔ v ∈ Z) (hB : ∀ v, v ∈ B ↔ v ∉ Z) :
    GraphCapFailsInt (H.induce B)
      (fun v => (a v.1 : ℤ) - ((Z.filter fun i => G.Adj i v.1 ∧ v.1 ∉ O i).card : ℤ)) := by
  intro w
  let P := rename Subtype.val (graphPolynomial _ w)
  let D (i : V) : MP V :=
    ∏ v : B, if G.Adj i v.val ∧ v.val ∉ O i then X i - X v.val else 1
  let F := ∏ i ∈ Z, D i
  have yo (i) (h : i ∈ Z) (y) (hy : y ∈ O i) : y ∈ B := (hB _).mpr (ho i h y hy).2
  have hh : (∏ i ∈ Z, spokes (O i) (X i)) * (P * F) ∈ cappedIdeal a := by
    let u := orient (H.induce A)
    have hf' := split_fail (A := A) (R := B) (fun v => by rw [hB,hA]) a hf u w
    have hu : graphPolynomial _ u = 1 := by
      unfold graphPolynomial
      apply Finset.prod_eq_one
      intro e _
      let d := u.chooseDart e
      have h := (he _ ((hA _).mp d.fst.property) _).mp d.adj
      exact ((G.isIndepSet_iff.mp hi) ((hA _).mp d.fst.property) ((hA _).mp d.snd.property) h.ne h).elim
    have hp : crossPoly H A B = (∏ i ∈ Z, spokes (O i) (X i)) * F := by
      unfold crossPoly Crossing F
      rw [Fintype.prod_sigma, ← Finset.prod_mul_distrib,
        Finset.prod_subtype Z (p := fun i => i ∈ A) (fun v => (hA v).symm)]
      apply Finset.prod_congr rfl
      intro i _
      rw [cross_row,spokes_sub _ B (yo i ((hA _).mp i.property))]; unfold D; rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v _
      by_cases h : v.val ∈ O i.val
      · simp [he _ ((hA _).mp i.property),h,(ho i ((hA _).mp i.property) _ h).1]
      simp [he _ ((hA _).mp i.property),h]
    rw [hu,map_one,one_mul,hp,mul_assoc,mul_comm F] at hf'
    exact hf'
  let g (v : V) : MP B := if h : v ∈ B then X (⟨v,h⟩ : B) else 0
  have gz (i) (h : i ∈ Z) : g i = 0 := dite_eq_right (show i ∉ B from fun k => (hB i).mp k h)
  have gb (v : B) : g v.val = X v := by simp [g,v.property]
  have hP (i) (h : i ∈ Z) (z : MP V) : put i z P = P := by
    unfold P put
    rw [aeval_rename]
    have e : (fun v => if v = i then z else X v) ∘ (Subtype.val : B → V) =
        fun v => X v.val := by
      ext1 v
      simp [show v.val ≠ i from fun he => ((hB _).mp v.property) (he.symm ▸ h)]
    rw [e]
    rw [rename_eq_aeval]; rfl
  have hS (i) (h : i ∈ Z) : (∀ y ∈ O i, a y < L) ∨
      ∃ z, Source Z z ∧ spokes (O i) z ∣ F := by
    by_cases hn : (O i).Nonempty
    · rcases hs i h hn with h'|⟨j,hj,h',hd⟩
      · exact .inl h'
      refine .inr ⟨X j,.inr ⟨j,(Finset.mem_erase.mp hj).2,rfl⟩,?_⟩
      apply dvd_trans _ (Finset.dvd_prod_of_mem D (Finset.mem_erase.mp hj).2)
      rw [spokes_sub _ B (yo _ h)]
      apply Finset.prod_dvd_prod_of_dvd
      intro v _
      by_cases hv : v.val ∈ O i
      · simp [hv,h' _ hv,Finset.disjoint_left.mp hd hv]
      simp [hv]
    exact .inl fun y hy => (hn ⟨y,hy⟩).elim
  obtain ⟨U,hU,hEq⟩ := cyclic_aux a L O g P Z ha gz
    (fun i hi y hy => ⟨(ho i hi y hy).2,hb _ (ho i hi y hy).2⟩)
    (fun i hi => graph_clique H B w _ (yo i hi) (hc i hi)) hP F hS hh
  have hm := project_cap a (Subtype.val : B → V) g (by
    intro v; unfold g; split
    · next h => exact .inr ⟨⟨v,h⟩,rfl,rfl⟩
    · exact .inl rfl) hU
  let d (v : B) := (Z.filter fun i => G.Adj i v.val ∧ v.val ∉ O i).card
  have hF : aeval g F = ∏ v : B, (-X v : MP B)^d v := by
    simp only [F,D,map_prod]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro v _
    unfold d
    rw [← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    split <;> simp [gz i hi,gb]
  have hP' : aeval g P = graphPolynomial _ w := by
    unfold P; rw [aeval_rename,show g ∘ Subtype.val = X from funext gb]
    exact DFunLike.congr_fun (aeval_X_left (R := ℚ) (σ := B)) _
  rw [hEq,map_mul,hF,hP',mul_comm] at hm
  exact reduced_cap (V := B) (fun v => a v.val) d _ hm
end

set_option maxHeartbeats 350000 in
/-- **Theorem: Clique Merging, Hub Spoke Omission,
    and Cyclic Independent-Set Omissions.** -/
theorem clique_merge_and_cyclic_omissions {V : Type*} [Fintype V] [DecidableEq V] :
    -- (1) Nonadjacent pair identification reusing occupied common-neighbor clique edges:
    (∀ (G : MultiGraph V) (a : V → ℕ) (x z : V) (Y : Finset V),
      multiGraphCapFails G (fun v => (a v : ℤ)) →
      x ≠ z → G.mult x z = 0 → x ∉ Y → z ∉ Y →
      (∀ y ∈ Y, 1 ≤ G.mult x y ∧ 1 ≤ G.mult z y) →
      let L : ℕ := max (max (a x) (a z)) (Y.sup a)
      L ≤ a x + a z →
      let V' := { v : V // v ≠ x }
      let G' : MultiGraph V' :=
        { mult := fun u w =>
            if u = w then 0
            else if u.1 = z then
              if w.1 ∈ Y then G.mult x w.1 + G.mult z w.1 - 1
              else G.mult x w.1 + G.mult z w.1
            else if w.1 = z then
              if u.1 ∈ Y then G.mult x u.1 + G.mult z u.1 - 1
              else G.mult x u.1 + G.mult z u.1
            else if u.1 ∈ Y ∧ w.1 ∈ Y then max (G.mult u.1 w.1) 1
            else G.mult u.1 w.1
          symm := by
            intro u w
            by_cases huw : u = w
            · subst huw; simp
            · have hwu : w ≠ u := Ne.symm huw
              simp only [huw, hwu, ↓reduceIte]
              by_cases huz : u.1 = z <;> by_cases hwz : w.1 = z
              · exfalso; exact huw (Subtype.ext (huz.trans hwz.symm))
              · simp [huz, hwz]
              · simp [huz, hwz]
              · simp [huz, hwz, G.symm u.1 w.1, and_comm]
          loopless := by intro v; simp }
      multiGraphCapFails G' (fun v => if v.1 = z then ((a x + a z - L : ℕ) : ℤ) else (a v.1 : ℤ))) ∧
    -- (2) Single-hub doubled-spoke and strict-cap clique omission:
    (∀ (G : MultiGraph V) (a : V → ℕ) (z : V) (Y : Finset V),
      multiGraphCapFails G (fun v => (a v : ℤ)) →
      z ∉ Y →
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ G.mult y₁ y₂) →
      ((∀ y ∈ Y, a y ≤ a z ∧ 2 ≤ G.mult z y) ∨ (∀ y ∈ Y, a y < a z ∧ 1 ≤ G.mult z y)) →
      let V' := { v : V // v ≠ z }
      let G_ind : MultiGraph V' :=
        { mult := fun u w => G.mult u.1 w.1
          symm := fun u w => G.symm u.1 w.1
          loopless := fun u => G.loopless u.1 }
      multiGraphCapFails G_ind
        (fun v => (a v.1 : ℤ) -
          if v.1 ∈ Y then ((G.mult z v.1 - 1 : ℕ) : ℤ) else (G.mult z v.1 : ℤ))) ∧
    -- (3) Cyclic clique omissions on an independent set of a simple graph:
    (∀ (G : SimpleGraph V) (a : V → ℕ) (L : ℕ) (Z : Finset V) (O : V → Finset V),
      GraphCapFails G a →
      G.IsIndepSet (Z : Set V) →
      (∀ i ∈ Z, a i = L) →
      (∀ v : V, v ∉ Z → a v ≤ L) →
      (∀ i ∈ Z, ∀ y ∈ O i, G.Adj i y ∧ y ∉ Z) →
      (∀ i ∈ Z, (O i).Nonempty →
        (∀ y ∈ O i, a y < L) ∨
        (∃ j ∈ Z.erase i, (∀ y ∈ O i, G.Adj j y) ∧ Disjoint (O i) (O j))) →
      let G_comp : SimpleGraph V :=
        G ⊔ SimpleGraph.fromRel (fun u w => ∃ i ∈ Z, u ∈ O i ∧ w ∈ O i)
      GraphCapFailsInt (G_comp.induce ((Z : Set V)ᶜ))
        (fun v => (a v.1 : ℤ) -
          ((Z.filter fun i => G.Adj i v.1 ∧ v.1 ∉ O i).card : ℤ))) := by
  refine ⟨?_,?_,?_⟩
  · intro G a x z Y hf hxz h0 hx hz hn L hm V' G'
    apply multi_goal
    intro r hr
    let z' : Away x := ⟨z,Ne.symm hxz⟩
    let m' := fun u w : Away x => if u.val ∈ Y ∧ w.val ∈ Y then
      max (G.mult u.val w.val) 1 else G.mult u.val w.val
    have hl : a x ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb : a z ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
    have hy (y) (h : y ∈ Y) : a y ≤ L :=
      le_trans (Finset.le_sup (f := a) h) (le_max_right _ _)
    have hp := merge_mem G a x z Y hf hxz h0 hx hz hn L hl hb hy r hr
    have he : pairProd r G'.mult X =
        pairProd r (fun u v => m' u v + bump z' (remDeg G x Y) u v) (X : V' → MP V') := by
      apply Finset.prod_congr rfl
      rintro ⟨⟨u,v⟩,huv,_⟩ _
      change (X u - X v : MP V')^G'.mult u v = _ ^ (m' u v + bump z' (remDeg G x Y) u v)
      congr 1
      change u ≠ v at huv
      have uz : u = z' ↔ u.val = z := Subtype.ext_iff
      have vz : v = z' ↔ v.val = z := Subtype.ext_iff
      simp only [G',huv,↓reduceIte,m',bump,uz,vz,remDeg]
      by_cases hu : u.val = z
      · simp only [hu,hz,false_and,↓reduceIte]
        split <;> [have := (hn v (by assumption)).1; skip] <;> omega
      by_cases hv : v.val = z
      · simp only [hu,hv,hz,and_false,↓reduceIte,G.symm u.val z]
        split <;> [have := (hn u (by assumption)).1; skip] <;> omega
      simp [hu,hv]
    rw [he]
    right
    intro t ht
    let s := Finsupp.single z' (L - a x)
    have hh := mem_cap.mp hp (s+t) (by
      intro v
      have hv := ht v
      by_cases h : v.val = z
      · have h' : v = z' := Subtype.ext h
        subst v
        simp [s,z'] at hv ⊢
        omega
      · have h' : z' ≠ v := fun e => h (congrArg Subtype.val e.symm)
        simp [s,h',h] at hv ⊢
        exact hv)
    rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul] at hh
    exact hh
  · intro G a x Y hf hx hy hs V' G'
    apply multi_goal
    intro r hr
    let m (u v : Away x) := G.mult u.val v.val
    let S := ∏ v : Away x, (X x - liftX x v)^remDeg G x Y v
    have hw := pair_clique x Y hx r hr m (fun u w hu hw ne =>
      hy _ hu _ hw (fun e => ne (Subtype.ext e)))
    have hh : (∀ y ∈ Y, a y < a x) ∨ ((∀ y ∈ Y, a y ≤ a x) ∧ spokes Y (X x) ∣ S) := by
      rcases hs with h | h
      · refine .inr ⟨fun y hy => (h y hy).1,?_⟩
        rw [spoke_prod x Y hx]
        apply Finset.prod_dvd_prod_of_dvd
        intro v _
        apply pow_dvd_pow
        unfold remDeg
        split
        · next hv => have := (h _ hv).2; omega
        · simp
      · exact .inl fun y hy => (h y hy).1
    have hp := drop_mem a x (omit_hub a x Y _ S hw hh
      (multi_split G a hf x Y hx r hr m (fun _ _ _ => le_rfl)))
    have hp' : (∏ v : Away x, (-X v)^remDeg G x Y v) * pairProd r G'.mult X ∈
        cappedIdeal (fun v => a v.val) := by
      rw [mul_comm]
      have hi (v : Away x) : put x 0 (liftX x v) = liftX x v := by
        simp [put,liftX,v.property]
      have hi' (v : Away x) : aeval (dropX x) (liftX x v) = X v := by simp [liftX]
      have hxx : put x 0 (X x) = 0 := by simp [put]
      simp only [pairProd,S,map_mul,map_prod,map_pow,map_sub,hi,hi',hxx,map_neg,zero_sub] at hp
      exact hp
    have hrp := reduced_cap (V := Away x) (fun v => a v.val) (remDeg G x Y) (pairProd r G'.mult X) hp'
    convert! hrp using 1
    funext v; simp [remDeg]
  · intro G a L Z O hf hi ha hb ho hs H
    have hh : GraphCapFails H a := mono_fail hf le_sup_left
    have he (i) (h : i ∈ Z) (v) : H.Adj i v ↔ G.Adj i v := by
      refine ⟨?_,Or.inl⟩
      rintro (e|e)
      · exact e
      rcases (fromRel_adj _ _ _).mp e with ⟨_,⟨j,hj,h',_⟩|⟨j,hj,_,h'⟩⟩ <;>
        exact ((ho j hj i h').2 h).elim
    have hc (i) (h : i ∈ Z) (u) (hu : u ∈ O i) (v) (hv : v ∈ O i) (hn : u ≠ v) :
        H.Adj u v := Or.inr ((fromRel_adj _ _ _).mpr ⟨hn,.inl ⟨i,h,hu,hv⟩⟩)
    convert! cyclic_graph G H a L Z O hh hi ha hb ho hs he hc (Z : Set V) (Z : Set V)ᶜ
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) using 1

noncomputable section
section Recurrence
variable {B E : Type*} [DecidableEq E]

private structure Patch (a : B → ℕ) (k : ℕ) (Q : MP B) (N : Finset E) (v : E → B) where
  f : Finset E → ℕ → MP B
  top : ∀ S ⊆ N, f S 0 = Q
  base : ∀ j, f ∅ (j+1) ∈ cappedIdeal a
  step : ∀ e ∈ N, ∀ S ⊆ N, e ∉ S → ∀ j,
    f (insert e S) (j+1) = f S (j+1) + X (v e) * f (insert e S) j
  stop : ∀ S ⊆ N, ∀ j, k < S.card + j → f S j = 0

variable {a : B → ℕ} {k : ℕ} {Q : MP B} {N : Finset E} {v : E → B}

private lemma Patch.single (p : Patch a k Q N v) (e : E) (he : e ∈ N) (j : ℕ) :
    let q := Ideal.Quotient.mk (cappedIdeal a)
    q (p.f {e} j) = q (X (v e)) ^ j * q Q := by
  intro q
  induction j with
  | zero => rw [p.top _ (by simpa), pow_zero, one_mul]
  | succ j ih =>
    rw [show ({e} : Finset E) = insert e ∅ from rfl, p.step e he _ (by simp) (by simp),
      map_add, map_mul, show q (p.f ∅ (j+1)) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (p.base j), zero_add, show insert e (∅ : Finset E) = {e} from rfl, ih, pow_succ',mul_assoc]

private lemma Patch.one (p : Patch a k Q N v) (e : E) (he : e ∈ N) :
    X (v e)^k * Q ∈ cappedIdeal a := by
  have h := p.single e he k
  dsimp only at h
  rw [p.stop _ (by simpa) _ (by simp),map_zero] at h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul,map_pow]
  exact h.symm

private lemma Patch.two (p : Patch a (k+1) Q N v) (e d : E)
    (he : e ∈ N) (hd : d ∈ N) (hne : e ≠ d) :
    kerSum k (X (v e)) (X (v d)) * Q ∈ cappedIdeal a := by
  let q := Ideal.Quotient.mk (cappedIdeal a)
  have hs : insert d {e} ⊆ N := Finset.insert_subset hd (Finset.singleton_subset_iff.mpr he)
  have h (j : ℕ) : q (p.f (insert d {e}) j) =
      kerSum j (q (X (v e))) (q (X (v d))) * q Q := by
    induction j with
    | zero => simp [p.top _ hs,kerSum]
    | succ j ih =>
      rw [p.step d hd _ (by simpa) (by simp [Ne.symm hne]), map_add,map_mul,ih]
      have hh : q (p.f {e} (j+1)) = _ := p.single e he (j+1)
      rw [hh]
      have hrec (x y : MP B ⧸ cappedIdeal a) :
          kerSum (j+1) x y = x^(j+1) + y * kerSum j x y := by
        unfold kerSum
        rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,add_comm,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro m hm
        rw [show j+1-m = j-m+1 by have := Finset.mem_range.mp hm; omega,pow_succ]
        ring
      rw [hrec,add_mul,mul_assoc]
  have hh := h k
  rw [p.stop _ hs _ (by simp [Ne.symm hne]; omega), map_zero] at hh
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul,map_kerSum]
  exact hh.symm

-- Under a common translation of the outside variables the graph polynomial
-- is constant. The recurrence gives a positive multiple of it at degree j
-- for nonempty S, while all higher coefficients through degree r vanish.
private lemma Patch.translate {R : Type*} [CommRing R] [Algebra ℚ R]
    (p : Patch a k Q N v) (r : ℕ) (φ : MP B →ₐ[ℚ] Polynomial R) (b : B → R)
    (hX : ∀ i, φ (X i) = Polynomial.C (b i) + Polynomial.X)
    {bQ : R} (hQ : φ Q = Polynomial.C bQ)
    (hI : ∀ P ∈ cappedIdeal a, ∀ j ≤ r, (φ P).coeff j = 0)
    (j : ℕ) (hj : j ≤ r) (S : Finset E) (hs : S ⊆ N) :
    (∀ m, j < m → m ≤ r → (φ (p.f S j)).coeff m = 0) ∧
    ∃ c : ℕ, (S.Nonempty → 0 < c) ∧ (φ (p.f S j)).coeff j = c • bQ := by
  induction j generalizing S with
  | zero =>
    rw [p.top S hs,hQ]
    exact ⟨fun m hm _ => by simp [Polynomial.coeff_C, Nat.ne_of_gt hm],
      1,fun _ => by simp, by simp⟩
  | succ j ih =>
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun m _ => hI _ (p.base j) m,0,fun h => by simp at h,
        by rw [hI _ (p.base j) _ hj, zero_smul]⟩
    | @insert e S he ihS =>
      obtain ⟨ha,hb⟩ := Finset.insert_subset_iff.mp hs
      obtain ⟨hz,c,_,hc⟩ := ihS hb
      obtain ⟨hy,d,hd,hd'⟩ := ih (by omega) _ hs
      have hpos := hd (Finset.insert_nonempty _ _)
      rw [p.step e ha S hb he,map_add,map_mul,hX,add_mul]
      refine ⟨?_,c+d,fun _ => by omega,?_⟩
      · rintro (_|m) hm hr
        · omega
        rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul,hz _ hm hr,hy _ (by omega) hr,hy m (by omega) (by omega)]
        simp
      rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul,hc,hy _ (by omega) hj,hd',add_smul,mul_zero,zero_add]

private lemma Patch.slack [Fintype B] {G : SimpleGraph B} (w : EdgeOrientation G)
    (p : Patch a k (graphPolynomial _ w) N v) (r : ℕ)
    (hn : N.Nonempty) (hk : k ≤ N.card + r) (η : B →₀ ℕ)
    (he : ∀ u, η u + r ≤ a u) (hc : (graphPolynomial _ w).coeff η ≠ 0) :
    ∃ u, η u + r = a u := by
  by_contra! h
  let I := cappedIdeal (fun u => η u)
  let q := Ideal.Quotient.mkₐ ℚ I
  let b (u : B) := q (X u)
  let φ : MP B →ₐ[ℚ] Polynomial (MP B ⧸ I) :=
    aeval (fun u => Polynomial.C (b u) + Polynomial.X)
  have hx (u : B) : φ (X u) = Polynomial.C (b u) + Polynomial.X := aeval_X _ _
  have hQ : φ (graphPolynomial _ w) = Polynomial.C (q (graphPolynomial _ w)) := by
    simp only [graphPolynomial,map_prod,map_sub,hx,add_sub_add_right_eq_sub,b]
  have hI (P : MP B) (hP : P ∈ cappedIdeal a) (j : ℕ) (hj : j ≤ r+1) :
      (φ P).coeff j = 0 := by
    suffices Polynomial.X^(r+2) ∣ φ P from
      Polynomial.X_pow_dvd_iff.mp this j (by omega)
    refine (Ideal.mem_span_singleton (α := Polynomial (MP B ⧸ I))).mp ?_
    refine cap_map (R := Polynomial (MP B ⧸ I)) a _ φ ?_ hP
    intro u
    rw [hx,add_pow (Polynomial.C (b u)) Polynomial.X]
    apply Ideal.sum_mem
    intro m _
    by_cases hm : η u < m
    · have hz : b u ^ m = 0 := by
        unfold b
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (cap_pow _ u hm)
      rw [← map_pow,hz,map_zero,zero_mul,zero_mul]
      exact zero_mem _
    · apply Ideal.mem_span_singleton.mpr
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right (α := Polynomial (MP B ⧸ I))
      have := h u
      have := he u
      exact pow_dvd_pow _ (by omega)
  obtain ⟨_,c,hpos,hh⟩ := p.translate (r+1) φ b hx hQ hI _ le_rfl N (by simp)
  rw [p.stop _ (by simp) _ (by omega),map_zero,Polynomial.coeff_zero,nsmul_eq_mul] at hh
  have hu : IsUnit (c : MP B ⧸ I) := by
    have h' : IsUnit (c : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast (hpos hn).ne')
    simpa using h'.map (algebraMap ℚ (MP B ⧸ I))
  have h0 : q (graphPolynomial _ w) = 0 := hu.mul_right_eq_zero.mp hh.symm
  exact hc (mem_cap.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) η (fun _ => le_rfl))

end Recurrence
end

noncomputable section
section Extract
variable {V A B E : Type*} [DecidableEq A]

omit [DecidableEq A] in
private lemma coeff_large {R : Type*} [CommRing R] (t : A →₀ ℕ) (i : A)
    (n : ℕ) (h : t i < n) (P : MvPolynomial A R) :
    (X i ^ n * P).coeff t = 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right (fun hh => (not_le.mpr h) (Finsupp.single_le_iff.mp hh))]

omit [DecidableEq A] in
private lemma coeff_fail (a : V → ℕ) (b : B → ℕ) (i : A) (t : A →₀ ℕ)
    (φ : MP V →ₐ[ℚ] MvPolynomial A (MP B))
    (hv : ∀ v, (∃ w, φ (X v) = X w ∧ (t w ≤ a v ∨ w = i ∧ t w = a v + 1)) ∨
      ∃ u, φ (X v) = C (X u) ∧ b u = a v)
    {P : MP V} (hp : P ∈ cappedIdeal a) (M : MvPolynomial A (MP B)) :
    (X i * (M * φ P)).coeff t ∈ cappedIdeal b := by
  unfold cappedIdeal Ideal.span at hp
  induction hp using Submodule.span_induction generalizing M with
  | mem _ h =>
    obtain ⟨v,rfl⟩ := h
    rw [map_pow]
    rcases hv v with ⟨w,h,h'⟩|⟨u,h,h'⟩
    · rw [h]
      rcases h' with h'|⟨rfl,h'⟩
      · rw [← mul_assoc,mul_comm,coeff_large _ _ _ (by omega)]
        exact zero_mem _
      · rw [mul_comm M,← mul_assoc,← pow_succ',coeff_large _ _ _ (by omega)]
        exact zero_mem _
    · rw [h,← map_pow,← mul_assoc,mul_comm,coeff_C_mul]
      exact Ideal.mul_mem_right _ _ (cap_pow b u (by omega))
  | zero => simp
  | add x y _ _ ih ih' =>
    rw [map_add,mul_add,mul_add,show ∀ x y : MvPolynomial A (MP B), (x+y).coeff t = x.coeff t + y.coeff t from fun _ _ => by simp]
    exact add_mem (ih M) (ih' M)
  | smul c x _ ih =>
    rw [smul_eq_mul,map_mul,← mul_assoc M]
    exact ih _

private lemma cut_top [Fintype A] {R : Type*} [CommRing R]
    (P : MvPolynomial A R) (n : ℕ)
    (hp : ∀ t : A →₀ ℕ, n < ∑ w, t w → P.coeff t = 0)
    (u : A →₀ ℕ) (hu : (∑ w, u w) = n)
    (w : E → A) (b : E → R) (S : Finset E) :
    let F := (∏ e ∈ S, (X (w e) - C (b e))) * P
    (∀ t : A →₀ ℕ, n + S.card < ∑ x, t x → F.coeff t = 0) ∧
    F.coeff ((∑ e ∈ S, Finsupp.single (w e) 1) + u) = P.coeff u := by
  classical
  have hw (t : A →₀ ℕ) (x : A) :
      (∑ y, (Finsupp.single x 1 + t : A →₀ ℕ) y) = 1 + ∑ y, t y := by
    simp [add_apply,Finset.sum_add_distrib,Finsupp.single_apply]
  induction S using Finset.induction_on with
  | empty => simpa using hp
  | @insert e S he ih =>
    obtain ⟨hz,ht⟩ := ih
    dsimp only
    rw [Finset.prod_insert he,mul_assoc,sub_mul,Finset.card_insert_of_notMem he]
    constructor
    · intro t ht'
      rw [AddMonoidAlgebra.coeff_sub,sub_apply,coeff_C_mul,hz _ (by omega),mul_zero,sub_zero,coeff_X_mul']
      split
      · next h =>
          apply hz
          have heq := hw (t - Finsupp.single (w e) 1) (w e)
          rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)))] at heq
          omega
      · rfl
    · rw [Finset.sum_insert he,add_assoc,AddMonoidAlgebra.coeff_sub,sub_apply,coeff_X_mul,ht,coeff_C_mul,hz,
        mul_zero,sub_zero]
      rw [hw]
      simp only [add_apply,Finset.sum_add_distrib,hu,sum_apply]
      rw [Finset.sum_comm]
      simp [Finsupp.single_apply]
      omega

end Extract
end

section
variable {A B E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

-- S indexes the crossing factors at i in which the outside endpoint is set
-- to zero. Multiplying by X i ^ j lets every extraction use the same row.
private lemma build_patch (a : B → ℕ) (i : A) (w : E → A) (v : E → B)
    (P : MvPolynomial A (MP B)) (u : A →₀ ℕ) (Q : MP B)
    (htop : P.coeff u = Q)
    (hhigh : ∀ t : A →₀ ℕ, (∑ x, u x) < ∑ x, t x → P.coeff t = 0)
    (t : A →₀ ℕ) (ht : t = (∑ e, Finsupp.single (w e) 1) + u)
    (hbase : ∀ j : ℕ, (X i ^ (j+1) *
      ((∏ e, (X (w e) - C (X (v e)))) * P)).coeff t ∈ cappedIdeal a) :
    Nonempty (Patch a (t i) Q (Finset.univ.filter fun e => w e = i) v) := by
  let b (S : Finset E) (e : E) : MP B := if e ∈ S then 0 else X (v e)
  let D (S : Finset E) (e : E) : MvPolynomial A (MP B) := X (w e) - C (b S e)
  let F (S : Finset E) := (∏ e, D S e) * P
  refine ⟨⟨fun S j => (X i ^ j * F S).coeff t,?_,?_,?_,?_⟩⟩
  · intro S _
    simp only [pow_zero,one_mul,ht]
    exact (cut_top P _ hhigh u rfl w (b S) Finset.univ).2.trans htop
  · intro j
    simpa [F,D,b] using hbase j
  · intro e he S _ h j
    have he' := (Finset.mem_filter.mp he).2
    let M := (∏ d ∈ Finset.univ.erase e, D S d) * P
    have hf : F S = (X i - C (X (v e))) * M := by
      unfold F
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),mul_assoc]
      simp only [D,b,h,↓reduceIte,he',M]
    have hf' : F (insert e S) = X i * M := by
      have heq : (∏ d ∈ Finset.univ.erase e, D (insert e S) d) =
          ∏ d ∈ Finset.univ.erase e, D S d := by
        apply Finset.prod_congr rfl
        intro d hd
        simp [D,b,(Finset.mem_erase.mp hd).1]
      unfold F M
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),mul_assoc,heq]
      simp [D,b,he']
    have eq : X i^(j+1) * F S = X i^(j+1) * F (insert e S) -
        C (X (v e)) * (X i^j * F (insert e S)) := by
      rw [hf,hf',pow_succ]
      ring
    rw [eq,AddMonoidAlgebra.coeff_sub,sub_apply,coeff_C_mul,sub_add_cancel]
  · intro S hs j hj
    have hd : (∏ e ∈ S, D S e) = X i ^ S.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun e he => by simp [D,b,he,(Finset.mem_filter.mp (hs he)).2]
    have he : F S = X i ^ S.card * ((∏ e ∈ Finset.univ \ S, D S e) * P) := by
      unfold F
      rw [← Finset.prod_sdiff (Finset.subset_univ S),hd,mul_comm _ (X i ^ _),mul_assoc]
    rw [he,← mul_assoc,← pow_add,coeff_large _ _ _ (by omega)]

end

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

private lemma degree_partition (G : SimpleGraph V) (A B : Set V) (hB : ∀ v, v ∈ B ↔ v ∉ A) (x : (A : Set V)) :
    deg (G.induce (A : Set V)) x + Nat.card {w : V // w ∈ B ∧ G.Adj x.val w} =
      deg G x.val := by
  classical
  let E : (G.induce (A : Set V)).neighborSet x ⊕ {w : V // w ∈ B ∧ G.Adj x.val w} ≃
      G.neighborSet x.val :=
    { toFun := Sum.elim (fun y => ⟨y.val.val,y.property⟩) (fun y => ⟨y.val,y.property.2⟩)
      invFun := fun y => if h : y.val ∈ A then .inl ⟨⟨y.val,h⟩,y.property⟩
        else .inr ⟨y.val,(hB _).mpr h,y.property⟩
      left_inv := by
        rintro (y|y)
        · simp [show y.val.val ∈ A from y.val.property]
        · simp [(hB _).mp y.property.1]
      right_inv := by intro y; dsimp only; split <;> rfl }
  unfold deg
  rw [← Nat.card_congr E, Nat.card_sum]

end Rows

noncomputable section
section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def cutShift (H : SimpleGraph V) (A B : Set V) : A →₀ ℕ :=
  ∑ e : Crossing H A B, Finsupp.single e.1 1

omit [DecidableEq V] in
private lemma cutShift_apply (H : SimpleGraph V) (A B : Set V) (x : A) :
    cutShift H A B x = Nat.card {u : V // u ∈ B ∧ H.Adj x.val u} := by
  unfold cutShift Crossing
  rw [Fintype.sum_sigma,sum_apply,Finset.sum_eq_single x]
  · simp [Nat.card_eq_fintype_card]
  · intro y _ hy
    simp [hy]
  · simp

private def cutAt (H : SimpleGraph V) (A B : Set V) (i : A) :=
  Finset.univ.filter (fun e : Crossing H A B => e.1 = i)

private lemma cutAt_card (H : SimpleGraph V) (A B : Set V) (i : A) :
    (cutAt H A B i).card = cutShift H A B i := by
  simp [cutAt,cutShift,sum_apply,Finsupp.single_apply,Finset.sum_boole,eq_comm]

private def far (H : SimpleGraph V) (A B : Set V) (e : Crossing H A B) : B :=
  ⟨e.2.val,e.2.property.1⟩

set_option maxHeartbeats 450000 in
private lemma make_patch (H : SimpleGraph V) (a : V → ℕ) (hf : GraphCapFails H a)
    (A B : Set V) (hB : ∀ v, v ∈ B ↔ v ∉ A)
    (i : A) (wa : EdgeOrientation (H.induce A)) (u : A →₀ ℕ)
    (hu : (graphPolynomial _ wa).coeff u ≠ 0)
    (hi : (cutShift H A B + u) i = a i.val + 1)
    (ha : ∀ w : A, w ≠ i → (cutShift H A B + u) w ≤ a w.val)
    (wb : EdgeOrientation (H.induce B)) :
    Nonempty (Patch (fun w : B => a w.val) (a i.val + 1)
      (graphPolynomial _ wb) (cutAt H A B i) (far H A B)) := by
  let t := cutShift H A B + u
  let Q := graphPolynomial _ wb
  let U := graphPolynomial _ wa
  let c := U.coeff u
  let G := MvPolynomial.map (C : ℚ →+* MP B) U
  let P : MvPolynomial A (MP B) := C (C c⁻¹) * (G * C Q)
  have hcoeff (s : A →₀ ℕ) : P.coeff s = C c⁻¹ * (C (U.coeff s) * Q) := by
    unfold P G
    rw [coeff_C_mul,mul_comm _ (C Q),coeff_C_mul,coeff_map,mul_comm Q]
  rw [← hi]
  apply build_patch _ i (fun e : Crossing H A B => e.1) (far H A B) P u
  · rw [hcoeff,← mul_assoc,← map_mul,inv_mul_cancel₀ hu,map_one,one_mul]
  · intro s hs
    have hz : U.coeff s = 0 := by
      by_contra hn
      rw [(row_info wa hu).2,(row_info wa hn).2] at hs
      exact lt_irrefl _ hs
    rw [hcoeff,hz,map_zero,zero_mul,mul_zero]
  · rfl
  intro j
  let φ : MP V →ₐ[ℚ] MvPolynomial A (MP B) :=
    aeval (fun x => if h : x ∈ A then X (⟨x,h⟩ : A)
      else C (X (⟨x,(hB x).mpr h⟩ : B)))
  have hA (w : A) : φ (X w.val) = X w := by simp [φ,w.property]
  have hB' (w : B) : φ (X w.val) = C (X w) := by simp [φ,(hB _).mp w.property]
  have hv (x : V) : (∃ w, φ (X x) = X w ∧ (t w ≤ a x ∨ w = i ∧ t w = a x + 1)) ∨
      ∃ y : B, φ (X x) = C (X y) ∧ a y.val = a x := by
    by_cases h : x ∈ A
    · let w : A := ⟨x,h⟩
      refine .inl ⟨w,hA w,?_⟩
      by_cases e : w = i
      · exact .inr ⟨e,show t w = a w.val + 1 by rw [e]; exact hi⟩
      exact .inl (ha w e)
    · exact .inr ⟨⟨x,(hB x).mpr h⟩,hB' ⟨x,(hB x).mpr h⟩,rfl⟩
  have hh := coeff_fail a (fun w : B => a w.val) i t φ hv (split_fail hB a hf wa wb)
    (X i ^ j * C (C c⁻¹))
  have h1 : φ (rename Subtype.val U) = G := by
    simp only [G,U,graphPolynomial,map_prod,map_sub,rename_X,hA,map_X]
  have h2 : φ (rename Subtype.val Q) = C Q := by
    simp only [Q,graphPolynomial,map_prod,map_sub,rename_X,hB']
  have h3 : φ (crossPoly H A B) =
      ∏ e : Crossing H A B, (X e.1 - C (X (far H A B e))) := by
    rw [crossPoly,map_prod]
    apply Finset.prod_congr rfl
    intro e _
    rw [map_sub,hA]; exact congrArg (fun r => X e.1 - r) (hB' (far H A B e))
  rw [map_mul,map_mul,h3,h1,h2] at hh
  have assoc (D : MvPolynomial A (MP B)) : X i^(j+1) * (D * P) =
      X i * (X i^j * C (C c⁻¹) * (D * (G * C Q))) := by
    unfold P; rw [pow_succ']; ac_rfl
  rw [assoc]
  exact hh
end
end

set_option maxHeartbeats 400000 in
private lemma patch_conclusions {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (a : V → ℕ) (hf : GraphCapFails H a)
    (hp : ∀ v, 1 ≤ (deg H v : ℤ) - a v)
    (A B : Set V) (hB : ∀ v, v ∈ B ↔ v ∉ A) (i : A)
    (wa : EdgeOrientation (H.induce A)) (θ : A →₀ ℕ)
    (hn : (graphPolynomial _ wa).coeff θ ≠ 0)
    (hi : (θ i : ℤ) = (deg H i.val : ℤ) - a i.val - 1)
    (hj : ∀ j : A, j ≠ i → (deg H j.val : ℤ) - a j.val ≤ θ j) :
    let r := deg (H.induce A) i - (deg H i.val - a i.val) + 1
    r ≤ a i.val + 1 ∧
    ∀ wb : EdgeOrientation (H.induce B),
      let Q := graphPolynomial _ wb
      let b := fun u : B => a u.val
      (∀ u : B, H.Adj i.val u.val → X u ^ (a i.val + 1) * Q ∈ cappedIdeal b) ∧
      (∀ u w : B, u ≠ w → H.Adj i.val u.val → H.Adj i.val w.val →
        kerSum (a i.val) (X u) (X w) * Q ∈ cappedIdeal b) ∧
      (r < a i.val + 1 → ∀ η : B →₀ ℕ, (∀ u, η u + r ≤ b u) →
        Q.coeff η ≠ 0 → ∃ u, η u + r = b u) := by
  intro r
  let u := Finsupp.equivFunOnFinite.symm (fun x => deg (H.induce A) x - θ x)
  have hu (x : A) : θ x + u x = deg (H.induce A) x := by
    simpa [u] using Nat.add_sub_of_le ((row_info wa hn).1 x)
  have hnu : (graphPolynomial _ wa).coeff u ≠ 0 := by
    rw [(reciprocal_reversal_and_cut_gluing (H.induce A)).1 wa θ u hu]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hn
  have hd (x : A) : deg (H.induce A) x + cutShift H A B x = deg H x.val := by
    rw [cutShift_apply]
    exact degree_partition H A B hB x
  -- The statement subtracts in ℕ before adding one. Thus r can exceed
  -- the true residual degree when θ i equals the whole internal degree.
  -- Only the inequality k ≤ card N + r is needed for the translation.
  have hdi := hd i
  have hpi := hp i.val
  have hti : (cutShift H A B + u) i = a i.val + 1 := by
    rw [add_apply]; have := hu i; omega
  have htj (x : A) (hx : x ≠ i) : (cutShift H A B + u) x ≤ a x.val := by
    rw [add_apply]; have := hu x; have := hd x; have := hj x hx; omega
  refine ⟨by unfold r; omega,?_⟩
  intro wb Q b
  obtain ⟨p⟩ := make_patch H a hf A B hB i wa u hnu hti htj wb
  let edge (x : B) (h : H.Adj i.val x.val) : Crossing H A B :=
    ⟨i,⟨x.val,x.property,h⟩⟩
  have mem (x : B) (h : H.Adj i.val x.val) : edge x h ∈ cutAt H A B i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  refine ⟨fun x h => p.one (edge x h) (mem x h),?_,?_⟩
  · intro x y hxy hx hy
    exact p.two (edge x hx) (edge y hy) (mem x hx) (mem y hy) (fun he => hxy (congrArg (far H A B) he))
  intro hr η he hc
  apply Patch.slack wb p r _ _ η he hc
  · rw [← Finset.ne_empty_iff_nonempty]
    intro he'
    have h := cutAt_card H A B i
    rw [he', Finset.card_empty] at h
    unfold r at hr
    omega
  · rw [cutAt_card]
    unfold r
    omega

private lemma transfer_row {V : Type*} {f g : Fintype V} {H : SimpleGraph V}
    {w : EdgeOrientation H} {t : V →₀ ℕ}
    (h : (@graphPolynomial V f H w).coeff t ≠ 0) :
    (@graphPolynomial V g H w).coeff t ≠ 0 := by
  rwa [Subsingleton.elim g f]

private lemma transfer_mul {V : Type*} {f g : Fintype V} {H : SimpleGraph V}
    {w : EdgeOrientation H} {P : MP V} {a : V → ℕ}
    (h : P * @graphPolynomial V f H w ∈ cappedIdeal a) :
    P * @graphPolynomial V g H w ∈ cappedIdeal a := by
  rwa [Subsingleton.elim g f]

/-- **Theorem: Inverse-Series Annihilation and Uncapped
    Shift Identity for a One-Short Patch.** -/
theorem short_patch_annihilation_and_shifts
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (a : V → ℕ)
    (hFail : GraphCapFails H a)
    (hPos : ∀ v : V, 1 ≤ (deg H v : ℤ) - (a v : ℤ))
    (W : Finset V) (i : { w : V // w ∈ W })
    (hShort : HasShortRow H W i 1 (fun v => (deg H v : ℤ) - (a v : ℤ))) :
    let B : Set V := (W : Set V)ᶜ
    let aB : { u : V // u ∈ B } → ℕ := fun u => a u.1
    let r : ℕ := deg (H.induce (W : Set V)) i - (deg H i.1 - a i.1) + 1
    r ≤ a i.1 + 1 ∧
    (∀ (ωB : EdgeOrientation (H.induce B)) (u : { u : V // u ∈ B }),
      H.Adj i.1 u.1 →
      (MvPolynomial.X u) ^ (a i.1 + 1) * graphPolynomial (H.induce B) ωB ∈ cappedIdeal aB) ∧
    (∀ (ωB : EdgeOrientation (H.induce B)) (u w : { u : V // u ∈ B }),
      u ≠ w → H.Adj i.1 u.1 → H.Adj i.1 w.1 →
      (∑ m ∈ Finset.range (a i.1 + 1),
        (MvPolynomial.X u) ^ m * (MvPolynomial.X w) ^ (a i.1 - m)) *
        graphPolynomial (H.induce B) ωB ∈ cappedIdeal aB) ∧
    (r < a i.1 + 1 →
      ∀ (ω : EdgeOrientation H) (η : { u : V // u ∈ B } →₀ ℕ),
        (∀ u : { u : V // u ∈ B }, η u + r ≤ a u.1) →
        (graphPolynomial (H.induce B) (induceOrientation H ω B)).coeff η ≠ 0 →
        ∃ u₀ : { u : V // u ∈ B }, η u₀ + r = a u₀.1) := by
  intro B aB r
  let wa := orient (H.induce (W : Set V))
  obtain ⟨θ,hn,hi,hj⟩ := hShort wa
  have h := patch_conclusions H a hFail hPos (W : Set V) B (fun _ => Iff.rfl)
    i wa θ (transfer_row hn) (by simpa using hi) hj
  refine ⟨h.1,?_,?_,?_⟩
  · intro w u hu
    exact transfer_mul ((h.2 w).1 u hu)
  · intro w u v hne hu hv
    exact transfer_mul ((h.2 w).2.1 u v hne hu hv)
  · intro hr w η he hc
    exact (h.2 (induceOrientation H w B)).2.2 hr η he (transfer_row hc)

end EarthMoon
