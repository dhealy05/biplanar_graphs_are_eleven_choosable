import EarthMoon.GraphHelpers
import Mathlib.Order.Setoid.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Combinatorial Planar Heredity and Euler Edge Bounds

Main declarations:
- `EarthMoon.isPlanar_induce_and_deleteEdges`
- `EarthMoon.biplanar_edge_bound`
-/

namespace EarthMoon

open SimpleGraph

/-- A graph `M` on `U` is a connected branch-set minor of `H` on `V` when there are pairwise
    disjoint nonempty branch sets `B u ⊆ V` each inducing a connected subgraph of `H`, with an
    `H`-edge between `B u₁` and `B u₂` for every `M`-edge `u₁ u₂`. -/
def IsBranchSetMinor {U V : Type*} (M : SimpleGraph U) (H : SimpleGraph V) : Prop :=
  ∃ B : U → Set V,
    (∀ u : U, (B u).Nonempty) ∧
    (∀ u₁ u₂ : U, u₁ ≠ u₂ → Disjoint (B u₁) (B u₂)) ∧
    (∀ u : U, (H.induce (B u)).Connected) ∧
    (∀ ⦃u₁ u₂ : U⦄, M.Adj u₁ u₂ → ∃ x ∈ B u₁, ∃ y ∈ B u₂, H.Adj x y)

section
open Equiv Equiv.Perm
variable {D : Type*} [Finite D]

private abbrev cyc (p : Perm D) := SameCycle.setoid p
private noncomputable def cnt (R : Setoid D) := Nat.card (Quotient R)

private lemma cycle_le {p : Perm D} {R : Setoid D} :
    cyc p ≤ R ↔ ∀ x, R x (p x) := by
  refine ⟨fun h x => h (SameCycle.rfl.apply_right), ?_⟩
  intro h x y hxy
  obtain ⟨n, rfl⟩ := SameCycle.exists_nat_pow_eq hxy
  clear hxy
  induction n with
  | zero => exact R.refl' x
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact R.trans' ih (h _)

private lemma stepC (p : Perm D) (x : D) : (cyc p) x (p x) :=
  cycle_le.mp le_rfl x

private lemma cnt_mono {R S : Setoid D} (h : R ≤ S) : cnt S ≤ cnt R := by
  let f : Quotient R → Quotient S := Quotient.lift (Quotient.mk S)
    (fun _ _ hxy => Quotient.sound (h hxy))
  apply Nat.card_le_card_of_surjective f
  intro q
  exact Quotient.inductionOn q fun x => ⟨Quotient.mk R x, rfl⟩

variable [DecidableEq D]

private lemma swap_le {a b : D} {R : Setoid D} :
    cyc (swap a b) ≤ R ↔ R a b := by
  rw [cycle_le]
  refine ⟨fun h => by simpa using h a, fun h x => ?_⟩
  by_cases ha : x = a
  · simpa [ha]
  by_cases hb : x = b
  · simpa [hb] using R.symm' h
  rw [swap_apply_of_ne_of_ne ha hb]

private lemma cnt_merge {R : Setoid D} {a b : D} (h : ¬ R a b) :
    cnt (R ⊔ cyc (swap a b)) + 1 = cnt R := by
  classical
  let q := Quotient.mk R
  have hab : q a ≠ q b := fun e => h (Quotient.exact e)
  let f : D → {z : Quotient R // z ≠ q b} := fun x =>
    if hx : q x = q b then ⟨q a, hab⟩ else ⟨q x, hx⟩
  have sur : Function.Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    exact ⟨x, Subtype.ext (by simp [f, hz, q] at *)⟩
  let S := R ⊔ cyc (swap a b)
  have he : S = Setoid.ker f := by
    apply le_antisymm
    · refine sup_le (fun x y e => ?_) (swap_le.mpr ?_)
      · change f x = f y
        have : q x = q y := Quotient.sound e
        simp [f, this]
      · change f a = f b
        simp [f, hab]
    · have sub : R ≤ S := le_sup_left
      have ab : S a b := swap_le.mp le_sup_right
      have aux (x : D) : S x (f x).val.out := by
        have rel (z : D) : S z (q z).out :=
          sub (Quotient.exact (Quotient.out_eq (q z)).symm)
        dsimp [f]
        split
        · next hx => exact S.trans' (sub (Quotient.exact hx)) (S.trans' (S.symm' ab) (rel a))
        · exact rel x
      intro x y e
      change f x = f y at e
      exact S.trans' (aux x) (S.symm' (e.symm ▸ aux y : S y (f x).val.out))
  change cnt S + 1 = _
  rw [he, cnt, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f sur)]
  let := Fintype.ofFinite (Quotient R)
  unfold cnt
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun z => z = q b), Fintype.card_subtype_eq]
  have : 0 < Fintype.card (Quotient R) := Fintype.card_pos_iff.mpr ⟨q a⟩
  omega

private lemma swap_bound (R : Setoid D) (a b : D) :
    cnt R ≤ cnt (R ⊔ cyc (swap a b)) + 1 := by
  by_cases h : R a b
  · rw [sup_eq_left.mpr (swap_le.mpr h)]; omega
  · exact (cnt_merge h).ge

omit [DecidableEq D] in
private lemma cyc_mul_le (p q : Perm D) : cyc (p * q) ≤ cyc p ⊔ cyc q := by
  apply cycle_le.mpr
  intro x
  exact (cyc p ⊔ cyc q).trans' ((le_sup_right : cyc q ≤ cyc p ⊔ cyc q) (stepC q x)) ((le_sup_left : cyc p ≤ cyc p ⊔ cyc q) (stepC p (q x)))

private lemma swap_merge {p : Perm D} {a b : D} (h : ¬ (cyc p) a b) :
    cyc (p * swap a b) = cyc p ⊔ cyc (swap a b) := by
  let R := cyc (p * swap a b)
  have back (x : D) (hx : (cyc p) a x) : R x a := by
    obtain ⟨n, hn⟩ := SameCycle.exists_nat_pow_eq ((cyc p).symm' hx)
    induction n generalizing x with
    | zero =>
      change x = a at hn
      exact hn ▸ R.refl' x
    | succ n ih =>
      by_cases e : x = a
      · exact e ▸ R.refl' x
      have ne : x ≠ b := fun eq => h (eq ▸ hx)
      have st := stepC (p * swap a b) x
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne e ne] at st
      rw [pow_succ, Perm.mul_apply] at hn
      exact R.trans' st (ih _ ((cyc p).trans' hx (stepC p x)) hn)
  have ab : R a b := by
    have st := stepC (p * swap a b) b
    rw [Perm.mul_apply, swap_apply_right] at st
    exact R.symm' (R.trans' st (back _ (stepC p a)))
  have sub : cyc (swap a b) ≤ R := swap_le.mpr ab
  refine le_antisymm (cyc_mul_le ..) (sup_le ?_ sub)
  have e : p * swap a b * swap a b = p := by simp [mul_assoc]
  have hh : cyc (p * swap a b * swap a b) ≤ R := (cyc_mul_le ..).trans (sup_le le_rfl sub)
  rw [e] at hh
  exact hh

private noncomputable def mov (s : Perm D) := Nat.card {x // s x ≠ x}

omit [Finite D] in
private lemma mov_eq [Fintype D] (s : Perm D) :
    mov s = (Finset.univ.filter fun x => s x ≠ x).card := by
  rw [mov, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [Finite D] in
private lemma undo (p : Perm D) (a b : D) : p * swap a b * swap a b = p := by
  simp [mul_assoc]

private lemma unpair {s : Perm D} (hs : Function.Involutive s)
    {a b : D} (hab : a ≠ b) (e : s a = b) :
    let t := s * swap a b
    Function.Involutive t ∧ t a = a ∧ t b = b ∧ mov t + 2 = mov s ∧
    cyc s = cyc t ⊔ cyc (swap a b) := by
  let t := s * swap a b
  have eb : s b = a := e ▸ hs a
  have ta : t a = a := by simp [t, eb]
  have tb : t b = b := by simp [t, e]
  have other (x : D) (ha : x ≠ a) (hb : x ≠ b) : t x = s x := by
    simp [t, swap_apply_of_ne_of_ne ha hb]
  refine ⟨?_,ta,tb,?_,?_⟩
  · intro x
    by_cases ha : x = a
    · simp [ha, eb]
    by_cases hb : x = b
    · simp [hb, e]
    change t (t x) = _
    rw [other x ha hb, other _ (fun z => hb (s.injective (z.trans eb.symm)))
      (fun z => ha (s.injective (z.trans e.symm))), hs x]
  · let _ := Fintype.ofFinite D
    let A := Finset.univ.filter fun x => t x ≠ x
    have he : (Finset.univ.filter fun x => s x ≠ x) = insert a (insert b A) := by
      ext x
      by_cases ha : x = a
      · simp [ha, e, hab.symm]
      by_cases hb : x = b
      · simp [hb, eb, hab]
      simp [A, ha, hb, other x ha hb]
    rw [mov_eq, mov_eq, he, Finset.card_insert_of_notMem (by simp [A,hab,ta]),
      Finset.card_insert_of_notMem (by simp [A,tb])]
  · have h : ¬ (cyc t) a b := fun z => hab (SameCycle.eq_of_left z ta)
    exact (congrArg cyc (undo s a b)).symm.trans (swap_merge h)

private lemma cnt_mul_bound (p : Perm D) (a b : D) :
    cnt (cyc (p * swap a b)) ≤ cnt (cyc p) + 1 := by
  have h := cyc_mul_le (p * swap a b) (swap a b)
  rw [undo] at h
  exact (swap_bound _ a b).trans (Nat.add_le_add_right (cnt_mono h) _)

/-- Twice the Euler deficit on a fixed dart set. The cycles of `r` are vertices,
the two-element orbits of `s` are edges, and the cycles of `r * s` are faces.
The join counts components. A fixed point of `s` records an unused dart. -/
private noncomputable def defect (r s : Perm D) : ℤ :=
  mov s + 4 * (cnt (cyc r ⊔ cyc s) : ℤ) - 2 * cnt (cyc r) - 2 * cnt (cyc (r * s))

-- Unpairing an edge either preserves the component count or splits one component.
-- In the latter case restoring the edge merges two different face cycles.
private lemma delete_mono (r : Perm D) {s : Perm D} (hs : Function.Involutive s)
    {a b : D} (hab : a ≠ b) (e : s a = b) :
    defect r (s * swap a b) ≤ defect r s := by
  let t := s * swap a b
  obtain ⟨_,_,_,hm,hc⟩ := unpair hs hab e
  have ht : r * s = r * t * swap a b := by rw [mul_assoc, show t * swap a b = s from undo ..]
  unfold defect
  rw [hc, ← sup_assoc, ht]
  by_cases h : (cyc r ⊔ cyc t) a b
  · rw [sup_eq_left.mpr (swap_le.mpr h)]
    have := cnt_mul_bound (r * t) a b
    change mov t + 2 = _ at hm
    dsimp only [t] at *
    omega
  · have ne : ¬(cyc (r * t)) a b := fun z => h (cyc_mul_le r t z)
    rw [swap_merge ne]
    have := cnt_merge ne
    have := cnt_merge h
    dsimp only [t] at *
    omega

omit [DecidableEq D] in
private lemma nonneg (r s : Perm D) (hs : Function.Involutive s) : 0 ≤ defect r s := by
  classical
  by_cases he : ∀ x, s x = x
  · have eq : s = 1 := Equiv.ext he
    have sub : cyc s ≤ cyc r := cycle_le.mpr fun x => by rw [he]
    have hm : mov s = 0 := by
      let _ := Fintype.ofFinite D
      simp [mov_eq, he]
    rw [defect, hm, sup_eq_left.mpr sub, eq, mul_one]
    omega
  · obtain ⟨a,ha⟩ := not_forall.mp he
    obtain ⟨hi,_,_,hm,_⟩ := unpair hs (Ne.symm ha) rfl
    exact (nonneg r _ hi).trans (delete_mono r hs (Ne.symm ha) rfl)
termination_by mov s
decreasing_by omega

-- Move a transposition from the edge involution to the rotation. This joins
-- two vertices and preserves both the components and the face permutation.
private lemma contract_zero {r s : Perm D} (hs : Function.Involutive s)
    (hz : defect r s = 0) {a b : D} (e : s a = b) (hne : ¬ (cyc r) a b) :
    defect (r * swap a b) (s * swap a b) = 0 := by
  have hab : a ≠ b := by rintro rfl; exact hne ((cyc r).refl' _)
  obtain ⟨_,ta,tb,hm,hc⟩ := unpair hs hab e
  let t := s * swap a b
  have comm : swap a b * t = s := by
    ext x
    by_cases ha : x = a
    · rw [ha, Perm.mul_apply, ta, swap_apply_left, e]
    by_cases hb : x = b
    · rw [hb, Perm.mul_apply, tb, swap_apply_right, show s b = a from e ▸ hs a]
    have ht : t x = s x := by simp [t, swap_apply_of_ne_of_ne ha hb]
    rw [Perm.mul_apply, ht, swap_apply_of_ne_of_ne _ _]
    · exact fun z => hb ((hs x).symm.trans ((congrArg s z).trans e))
    · exact fun z => ha (s.injective (z.trans e.symm))
  unfold defect at hz ⊢
  rw [hc, ← sup_assoc, sup_right_comm] at hz
  rw [mul_assoc, comm, swap_merge hne]
  have := cnt_merge hne
  omega

omit [DecidableEq D] in
private lemma thin {r s : Perm D} (hs : Function.Involutive s) (hz : defect r s = 0)
    (P : D → Prop) (hp : ∀ x, P (s x) ↔ P x) :
    ∃ t : Perm D, Function.Involutive t ∧ defect r t = 0 ∧
      (∀ x, P x → t x = s x) ∧ (∀ x, ¬ P x → t x = x) := by
  classical
  by_cases he : ∀ x, ¬ P x → s x = x
  · exact ⟨s,hs,hz,fun _ _ => rfl,he⟩
  push Not at he
  obtain ⟨a,ha,hn⟩ := he
  let t := s * swap a (s a)
  obtain ⟨hi,ta,tb,hm,_⟩ := unpair hs (Ne.symm hn) rfl
  have ht : defect r t = 0 :=
    le_antisymm ((delete_mono r hs (Ne.symm hn) rfl).trans hz.le) (nonneg r _ hi)
  have hb : ¬ P (s a) := mt (hp a).mp ha
  have other (x) (hx : P x) : t x = s x := by
    have h1 : x ≠ a := by rintro rfl; contradiction
    have h2 : x ≠ s a := by rintro rfl; contradiction
    simp [t, swap_apply_of_ne_of_ne h1 h2]
  have hp' (x) : P (t x) ↔ P x := by
    by_cases h : P x
    · rw [other _ h, hp]
    by_cases ea : x = a
    · rw [ea, ta]
    by_cases eb : x = s a
    · rw [eb, tb]
    simp only [t, Perm.mul_apply, swap_apply_of_ne_of_ne ea eb, hp]
  obtain ⟨u,hu,zu,h1,h2⟩ := thin hi ht P hp'
  exact ⟨u,hu,zu,fun x hx => (h1 x hx).trans (other x hx), h2⟩
termination_by mov s
decreasing_by omega

-- Splice x out of a cycle while retaining it as a singleton.
private lemma isolate {p : Perm D} {x y : D} (hne : x ≠ y) (hy : p y = x) :
    let q := p * swap x y
    q x = x ∧ cyc p = cyc q ⊔ cyc (swap x y) ∧ cnt (cyc q) = cnt (cyc p) + 1 ∧
    ∀ a b, a ≠ x → b ≠ x → ((cyc q) a b ↔ (cyc p) a b) := by
  let q := p * swap x y
  have fix : q x = x := by simp [q,hy]
  have ne : ¬ (cyc q) x y := fun h => hne (SameCycle.eq_of_left h fix)
  have he : cyc p = cyc q ⊔ cyc (swap x y) :=
    (congrArg cyc (undo p x y)).symm.trans (swap_merge ne)
  refine ⟨fix,he,by rw [he, cnt_merge ne],?_⟩
  let f := fun z => if z = x then y else z
  have sub : cyc p ≤ Setoid.ker (fun z => Quotient.mk (cyc q) (f z)) := by
    rw [he]
    refine sup_le ?_ (swap_le.mpr (by simp [Setoid.ker_def, f]))
    intro a b h
    apply Quotient.sound
    by_cases ha : a = x
    · subst a
      rw [← SameCycle.eq_of_left h fix]
    have hb : b ≠ x := by rintro rfl; exact ha (SameCycle.eq_of_right h fix)
    simpa [f,ha,hb] using h
  intro a b ha hb
  refine ⟨fun h => (show cyc q ≤ cyc p by rw [he]; exact le_sup_left) h, fun h => ?_⟩
  have hh : (cyc q) (f a) (f b) := Quotient.exact (sub h)
  simpa [f,ha,hb] using hh

omit [DecidableEq D] in
private lemma clean {r s : Perm D} (hs : Function.Involutive s) (hz : defect r s = 0) :
    ∃ q : Perm D, defect q s = 0 ∧ (∀ x, s x = x → q x = x) ∧
      ∀ a b, s a ≠ a → s b ≠ b → ((cyc q) a b ↔ (cyc r) a b) := by
  classical
  by_cases he : ∀ x, s x = x → r x = x
  · exact ⟨r,hz,he,fun _ _ _ _ => Iff.rfl⟩
  push Not at he
  obtain ⟨x,hx,hne⟩ := he
  let y := r.symm x
  have hy : r y = x := r.apply_symm_apply x
  have ne : x ≠ y := fun e => hne ((congrArg r e).trans hy)
  let q := r * swap x y
  obtain ⟨_,hr,hc,hrel⟩ := isolate ne hy
  have ne' : x ≠ s y := fun e => ne (s.injective (hx.trans e))
  have hf : (r * s) (s y) = x := by rw [Perm.mul_apply, hs y, hy]
  have eq : q * s = r * s * swap x (s y) := by
    ext z
    by_cases ha : z = x
    · simp [q,ha,hx,hs y]
    by_cases hb : z = s y
    · simp [q,hb,hx,hs y]
    have h1 : s z ≠ x := fun e => ha (s.injective (e.trans hx.symm))
    have h2 : s z ≠ y := fun e => hb ((hs z).symm.trans (congrArg s e))
    simp [q, swap_apply_of_ne_of_ne ha hb, swap_apply_of_ne_of_ne h1 h2]
  have hfc := (isolate ne' hf).2.2.1
  have hj := swap_bound (cyc q ⊔ cyc s) x y
  have hq : defect q s = 0 := by
    refine le_antisymm ?_ (nonneg _ _ hs)
    unfold defect at *
    rw [eq]
    have hjj : cyc r ⊔ cyc s = cyc q ⊔ cyc s ⊔ cyc (swap x y) := by rw [hr, sup_right_comm]
    rw [hjj] at hz
    dsimp only [q] at *
    omega
  have bound : cnt (cyc q) ≤ Nat.card D :=
    Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := cyc q))
  obtain ⟨p,hp,hfix,ht⟩ := clean hs hq
  refine ⟨p,hp,hfix,fun a b ha hb => (ht _ _ ha hb).trans (hrel _ _ ?_ ?_)⟩
  · rintro rfl; contradiction
  · rintro rfl; contradiction
termination_by Nat.card D - cnt (cyc r)
decreasing_by dsimp only [q,y] at *; omega

variable {A : Type*} [Finite A]
omit [DecidableEq D] in
private lemma cnt_image (R : Setoid A) (S : Setoid D) (f : A → D)
    (hr : ∀ x y, R x y ↔ S (f x) (f y))
    (hi : ∀ x, x ∉ Set.range f → ∀ y, S x y → x = y) :
    cnt S = cnt R + Nat.card {x // x ∉ Set.range f} := by
  let g : Quotient R → Quotient S := Quotient.lift (fun x => Quotient.mk S (f x))
    fun x y h => Quotient.sound ((hr x y).mp h)
  let k : {x // x ∉ Set.range f} → Quotient S := fun x => Quotient.mk S x.val
  have dis (a : Quotient R) (b : {x // x ∉ Set.range f}) : k b ≠ g a := by
    induction a using Quotient.inductionOn with
    | _ x => exact fun e => b.property ⟨x,(hi _ b.property _ (Quotient.exact e)).symm⟩
  have bij : Function.Bijective (Sum.elim g k) := by
    constructor
    · rintro (a|a) (b|b) e
      · induction a using Quotient.inductionOn with
        | _ x =>
          induction b using Quotient.inductionOn with
          | _ y => exact congrArg Sum.inl (Quotient.sound ((hr x y).mpr (Quotient.exact e)))
      · exact (dis a b e.symm).elim
      · exact (dis b a e).elim
      · exact congrArg Sum.inr (Subtype.ext (hi _ a.property _ (Quotient.exact e)))
    · intro z
      induction z using Quotient.inductionOn with
      | _ x =>
        by_cases h : x ∈ Set.range f
        · obtain ⟨y,rfl⟩ := h
          exact ⟨Sum.inl (Quotient.mk R y),rfl⟩
        · exact ⟨Sum.inr ⟨x,h⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ bij)).symm.trans Nat.card_sum

omit [DecidableEq D] in
private lemma restrict_count (f : A → D) (hf : Function.Injective f)
    (p q : Perm A) (r s : Perm D) (hp : ∀ a, r (f a) = f (p a))
    (hq : ∀ a, s (f a) = f (q a))
    (hi : ∀ x, x ∉ Set.range f → r x = x ∧ s x = x) :
    (∀ a b, (cyc p ⊔ cyc q) a b ↔ (cyc r ⊔ cyc s) (f a) (f b)) ∧
    cnt (cyc r ⊔ cyc s) = cnt (cyc p ⊔ cyc q) + Nat.card {x // x ∉ Set.range f} := by
  classical
  let R := cyc p ⊔ cyc q
  let S := cyc r ⊔ cyc s
  let g : D → Quotient R ⊕ D := fun x =>
    if hx : x ∈ Set.range f then Sum.inl (Quotient.mk R hx.choose) else Sum.inr x
  have gf (a) : g (f a) = Sum.inl (Quotient.mk R a) := by
    have h : f a ∈ Set.range f := ⟨a,rfl⟩
    simp [g,hf h.choose_spec]
  have forward : R ≤ Setoid.comap f S := by
    have l : cyc r ≤ S := le_sup_left
    have u : cyc s ≤ S := le_sup_right
    refine sup_le (cycle_le.mpr fun a => ?_) (cycle_le.mpr fun a => ?_)
    · rw [Setoid.comap_rel, ← hp]; exact l (stepC ..)
    · rw [Setoid.comap_rel, ← hq]; exact u (stepC ..)
  have back : S ≤ Setoid.ker g := by
    have l : cyc p ≤ R := le_sup_left
    have u : cyc q ≤ R := le_sup_right
    refine sup_le (cycle_le.mpr fun x => ?_) (cycle_le.mpr fun x => ?_)
    · by_cases h : x ∈ Set.range f
      · obtain ⟨a,rfl⟩ := h
        rw [Setoid.ker_def,hp,gf,gf]
        exact congrArg Sum.inl (Quotient.sound (l (stepC ..)))
      · rw [(hi x h).1]
    · by_cases h : x ∈ Set.range f
      · obtain ⟨a,rfl⟩ := h
        rw [Setoid.ker_def,hq,gf,gf]
        exact congrArg Sum.inl (Quotient.sound (u (stepC ..)))
      · rw [(hi x h).2]
  have rel (a b) : R a b ↔ S (f a) (f b) := by
    refine ⟨fun h => forward h, fun h => ?_⟩
    have e : g (f a) = g (f b) := back h
    rw [gf,gf] at e
    exact Quotient.exact (Sum.inl.inj e)
  refine ⟨rel,cnt_image R S f rel ?_⟩
  intro x hx y h
  have e : g x = g y := back h
  by_cases hy : y ∈ Set.range f
  · obtain ⟨a,rfl⟩ := hy
    rw [gf] at e
    simp only [g,dite_eq_right hx] at e
    contradiction
  · simp only [g,dite_eq_right hx,dite_eq_right hy] at e
    exact Sum.inr.inj e

-- Keep just the dart pairs in the image of f. After splicing, each unused dart
-- contributes one vertex, one component and one face, so these terms cancel.
omit [DecidableEq D] in
private lemma pull_rotation (f : A → D) (hf : Function.Injective f)
    (u : Perm A) (hu : ∀ a, u a ≠ a) {r s : Perm D}
    (hs : Function.Involutive s) (hz : defect r s = 0)
    (he : ∀ a, s (f a) = f (u a)) :
    ∃ p : Perm A, defect p u = 0 ∧ ∀ a b, (cyc p) a b ↔ (cyc r) (f a) (f b) := by
  have hp (x) : s x ∈ Set.range f ↔ x ∈ Set.range f := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨u a, (he a).symm.trans ((congrArg s ha).trans (hs x))⟩
    · rintro ⟨a,rfl⟩; exact ⟨u a,(he a).symm⟩
  obtain ⟨t,ht,zt,te,tf⟩ := thin hs hz (· ∈ Set.range f) hp
  have tu (a) : t (f a) = f (u a) := (te _ ⟨a,rfl⟩).trans (he a)
  have tn (a) : t (f a) ≠ f a := fun e => hu a (hf ((tu a).symm.trans e))
  obtain ⟨q,zq,qf,rel⟩ := clean ht zt
  have qout (x) (hx : x ∉ Set.range f) := qf x (tf x hx)
  have exists_pre (a) : ∃ b, f b = q (f a) := by
    by_contra h
    exact h ⟨a,(q.injective (qout _ h)).symm⟩
  choose v hv using exists_pre
  have vi : Function.Injective v := fun a b h =>
    hf (q.injective ((hv a).symm.trans ((congrArg f h).trans (hv b))))
  let p := Equiv.ofBijective v ⟨vi,Finite.surjective_of_injective vi⟩
  have pq (a) : q (f a) = f (p a) := (hv a).symm
  have rc := restrict_count f hf p p q q pq pq (fun x h => ⟨qout x h,qout x h⟩)
  have jc := restrict_count f hf p u q t pq tu (fun x h => ⟨qout x h,tf x h⟩)
  have fc (a) : (q * t) (f a) = f ((p * u) a) := by simp [tu,pq]
  have fo (x) (h : x ∉ Set.range f) : (q * t) x = x := by simp [tf x h,qout x h]
  have cc := (restrict_count f hf _ _ _ _ fc fc (fun x h => ⟨fo x h,fo x h⟩)).2
  rw [sup_idem,sup_idem] at rc
  rw [sup_idem,sup_idem] at cc
  refine ⟨p,?_,fun a b => (rc.1 a b).trans (rel _ _ (tn a) (tn b))⟩
  have mt : mov t = Nat.card A := by
    let g : A → {x // t x ≠ x} := fun a => ⟨f a,tn a⟩
    refine (Nat.card_congr (Equiv.ofBijective g ⟨fun _ _ e => hf (congrArg Subtype.val e),?_⟩)).symm
    rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := show x ∈ Set.range f from Classical.byContradiction fun h => hx (tf x h)
    exact ⟨a,Subtype.ext ha⟩
  have mu : mov u = Nat.card A := Nat.card_congr (Equiv.subtypeUnivEquiv hu)
  unfold defect at *
  rw [mt,rc.2,jc.2,cc] at zq
  omega

variable {V : Type*} [Fintype V] {H : SimpleGraph V}

private lemma dart_card (G : SimpleGraph V) :
    Nat.card G.Dart = 2 * numEdges G := by
  classical
  rw [numEdges, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    dart_card_eq_twice_card_edges,edgeFinset_card]

private lemma join_rel {r : Perm H.Dart} (hr : ∀ x y, (cyc r) x y ↔ x.fst = y.fst)
    (x y : H.Dart) : (cyc r ⊔ cyc (dartSymmEquiv H)) x y ↔ H.Reachable x.fst y.fst := by
  let R := cyc r ⊔ cyc (dartSymmEquiv H)
  have l : cyc r ≤ R := le_sup_left
  have u : cyc (dartSymmEquiv H) ≤ R := le_sup_right
  constructor
  · have sub : R ≤ Setoid.comap (fun d : H.Dart => d.fst) H.reachableSetoid := by
      refine sup_le (fun a b h => ?_) (cycle_le.mpr fun a => ?_)
      · change H.Reachable a.fst b.fst
        rw [(hr a b).mp h]
      · exact a.adj.reachable
    exact fun h => sub h
  · rintro ⟨w⟩
    suffices ∀ {a b} (_ : H.Walk a b) (d e : H.Dart), d.fst = a → e.fst = b → R d e from
      this w x y rfl rfl
    intro a b p
    induction p with
    | nil =>
      intro d e hd he
      exact l ((hr _ _).mpr (hd.trans he.symm))
    | @cons a b c hab w ih =>
      intro d e hd he
      let z : H.Dart := ⟨(a,b),hab⟩
      exact R.trans' (l ((hr d z).mpr hd))
        (R.trans' (u (stepC _ z)) (ih z.symm e rfl he))

private noncomputable def isoCount (G : SimpleGraph V) :=
  Nat.card {v : V // ∀ w, ¬ G.Adj v w}

-- The source map misses precisely the isolated vertices. Each of them also
-- forms a singleton component missing from the join of the dart relations.
private lemma graph_counts {r : Perm H.Dart} (hr : ∀ x y, (cyc r) x y ↔ x.fst = y.fst) :
    Nat.card V = cnt (cyc r) + isoCount H ∧
    Nat.card H.ConnectedComponent = cnt (cyc r ⊔ cyc (dartSymmEquiv H)) + isoCount H := by
  have h (v : V) : v ∉ Set.range ((fun d : H.Dart => d.fst) : H.Dart → V) ↔ ∀ w, ¬ H.Adj v w := by
    constructor
    · exact fun hn w hw => hn ⟨⟨(v,w),hw⟩,rfl⟩
    · rintro hn ⟨x,rfl⟩; exact hn _ x.adj
  have he : Nat.card {v // v ∉ Set.range ((fun d : H.Dart => d.fst) : H.Dart → V)} = isoCount H :=
    Nat.card_congr (Equiv.subtypeEquivRight h)
  constructor
  · have e := cnt_image (cyc r) (⊥ : Setoid V) (fun d : H.Dart => d.fst) hr (fun _ _ _ hy => hy)
    rw [he] at e
    exact (Nat.card_congr Setoid.quotientBotEquiv).symm.trans e
  · have e := cnt_image _ H.reachableSetoid (fun d : H.Dart => d.fst) (join_rel hr) (by
      intro x hx y hxy
      by_contra ne
      obtain ⟨w,hw⟩ := Reachable.nonempty_neighborSet_left ne hxy
      exact (h x).mp hx w hw)
    rw [he] at e
    exact e

private lemma euler_iff {r : Perm H.Dart} (hr : ∀ x y, (cyc r) x y ↔ x.fst = y.fst) :
    defect r (dartSymmEquiv H) = 0 ↔
    Nat.card V + cnt (cyc (r * dartSymmEquiv H)) =
      numEdges H + 2 * (Nat.card H.ConnectedComponent - isoCount H) + isoCount H := by
  obtain ⟨hv,hc⟩ := graph_counts hr
  have hm : mov (dartSymmEquiv H) = Nat.card H.Dart :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun d => d.symm_ne)
  rw [defect, hm, dart_card]
  omega

private lemma rotation_rel (m : PlanarMap H) (x y : H.Dart) :
    (cyc m.rot) x y ↔ x.fst = y.fst := by
  have sub : cyc m.rot ≤ Setoid.ker (fun d : H.Dart => d.fst) :=
    cycle_le.mpr fun d => (m.rot_fst d).symm
  exact ⟨fun h => sub h,m.rot_single_cycle x y⟩

private lemma planar_of_rot (r : Perm H.Dart) (hr : ∀ x y, (cyc r) x y ↔ x.fst = y.fst)
    (hz : defect r (dartSymmEquiv H) = 0) : IsPlanar H :=
  ⟨⟨r,fun d => ((hr _ _).mp (stepC r d)).symm,fun x y => (hr x y).mpr,
    (euler_iff hr).mp hz⟩⟩

-- Contract edges allowed by L, stopping when their endpoints already share a rotation.
omit [DecidableEq D] in
private lemma collapse (L : Setoid D) (u : Perm D) {r s : Perm D}
    (hs : Function.Involutive s) (hz : defect r s = 0) (hl : cyc r ≤ L)
    (active : ∀ x, s x = u x ∨ (cyc r) x (u x)) :
    ∃ p t : Perm D, Function.Involutive t ∧ defect p t = 0 ∧ cyc r ≤ cyc p ∧
      cyc p ≤ L ∧ (∀ x, L x (u x) → (cyc p) x (u x)) ∧
      (∀ x, ¬ L x (u x) → t x = u x) := by
  classical
  by_cases done : ∀ x, L x (u x) → (cyc r) x (u x)
  · exact ⟨r,s,hs,hz,le_rfl,hl,done,fun x h => (active x).resolve_right (mt (@hl x _) h)⟩
  push Not at done
  obtain ⟨a,ha,ne⟩ := done
  have e := (active a).resolve_right ne
  have na : a ≠ u a := fun eq => ne (Eq.sameCycle eq r)
  let p := r * swap a (u a)
  let t := s * swap a (u a)
  obtain ⟨ht,_,_,hm,_⟩ := unpair hs na e
  have hp : defect p t = 0 := contract_zero hs hz e ne
  have sub : cyc r ≤ cyc p := by rw [show cyc p = _ from swap_merge ne]; exact le_sup_left
  have pl : cyc p ≤ L := by rw [show cyc p = _ from swap_merge ne]; exact sup_le hl (swap_le.mpr ha)
  have ab : (cyc p) a (u a) := by
    rw [show cyc p = _ from swap_merge ne]
    exact swap_le.mp le_sup_right
  have act (x) : t x = u x ∨ (cyc p) x (u x) := by
    rcases active x with h|h
    · by_cases ea : x = a
      · subst x; exact Or.inr ab
      by_cases eb : x = u a
      · right
        rw [← h,eb,← e,hs a,e]
        exact (cyc p).symm' ab
      left
      simp [t,swap_apply_of_ne_of_ne ea eb,h]
    · exact Or.inr (sub h)
  obtain ⟨v,w,h1,h2,h3,h4,h5,h6⟩ := collapse L u ht hp pl act
  exact ⟨v,w,h1,h2,sub.trans h3,h4,h5,h6⟩
termination_by mov s
decreasing_by omega

variable {U : Type*} [Fintype U] {M : SimpleGraph U}

omit [Fintype V] in
private lemma branch_darts (B : U → Set V)
    (cross : ∀ ⦃a b⦄, M.Adj a b → ∃ x ∈ B a, ∃ y ∈ B b, H.Adj x y) :
    ∃ f : M.Dart → H.Dart, (∀ d, (f d).fst ∈ B d.fst) ∧ ∀ d, (f d).symm = f d.symm := by
  classical
  have pick (d : M.Dart) : ∃ e : H.Dart, e.fst ∈ B d.fst ∧ e.snd ∈ B d.snd := by
    obtain ⟨x,hx,y,hy,hxy⟩ := cross d.adj
    exact ⟨⟨(x,y),hxy⟩,hx,hy⟩
  choose g hg using pick
  let i := Fintype.equivFin U
  let f := fun d : M.Dart => if i d.fst < i d.snd then g d else (g d.symm).symm
  refine ⟨f,fun d => ?_,fun d => ?_⟩
  · dsimp [f]
    split
    · exact (hg d).1
    · exact (hg d.symm).2
  · rcases lt_or_gt_of_ne (show i d.fst ≠ i d.snd from fun h => d.fst_ne_snd (i.injective h))
      with h|h <;> simp [f,h,not_lt.mpr h.le]

omit [Fintype V] in
private lemma branch_walk (B : Set V) (hc : (H.induce B).Connected)
    (R : Setoid H.Dart) (src : ∀ d e, d.fst = e.fst → R d e)
    (edge : ∀ d, d.fst ∈ B → d.snd ∈ B → R d d.symm)
    (x y : H.Dart) (hx : x.fst ∈ B) (hy : y.fst ∈ B) : R x y := by
  obtain ⟨w⟩ := hc.preconnected ⟨_,hx⟩ ⟨_,hy⟩
  suffices ∀ {a b : B} (_ : (H.induce B).Walk a b) (d e : H.Dart),
      d.fst = a.val → e.fst = b.val → R d e from this w x y rfl rfl
  intro a b p
  induction p with
  | nil =>
    intro d e hd he
    exact src d e (hd.trans he.symm)
  | @cons a b c hab w ih =>
    intro d e hd he
    let z : H.Dart := ⟨(a.val,b.val),hab⟩
    exact R.trans' (src d z hd) (R.trans' (edge z a.property b.property) (ih z.symm e rfl he))

private lemma minor_planar (hm : IsBranchSetMinor M H) (hh : IsPlanar H) : IsPlanar M := by
  obtain ⟨B,_,hd,hc,he⟩ := hm
  obtain ⟨m⟩ := hh
  obtain ⟨f,hf,hsym⟩ := branch_darts B he
  -- Members of one branch have the same singleton label. Edges between
  -- different labels survive contraction, including every chosen dart pair.
  let label := fun x : V => {i | x ∈ B i}
  let L : Setoid H.Dart := Setoid.ker (fun d => label d.fst)
  have unique {x i j} (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
    by_contra h
    exact Set.disjoint_left.mp (hd i j h) hi hj
  have lab {x i} (hx : x ∈ B i) : label x = {i} := by
    ext j
    exact ⟨fun h => unique h hx,fun h => (show j = i from h).symm ▸ hx⟩
  have labels (d e) : L (f d) (f e) ↔ d.fst = e.fst := by
    change label _ = label _ ↔ _
    rw [lab (hf d),lab (hf e),Set.singleton_eq_singleton_iff]
  have fst {d e} (h : f d = f e) : d.fst = e.fst :=
    (labels d e).mp (by rw [h])
  have inj : Function.Injective f := by
    intro d e h
    exact Dart.ext _ _ (Prod.ext (fst h) (fst ((hsym d).symm.trans
      ((congrArg Dart.symm h).trans (hsym e)))))
  have hz := (euler_iff (rotation_rel m)).mpr m.euler_genus_zero
  have hl : cyc m.rot ≤ L := fun x y h => congrArg label ((rotation_rel m x y).mp h)
  obtain ⟨p,t,ht,hz',sub,pl,joined,active⟩ := collapse L (dartSymmEquiv H)
    Dart.symm_involutive hz hl (fun _ => Or.inl rfl)
  have tf (d) : t (f d) = f (dartSymmEquiv M d) := by
    have h : ¬ L (f d) (f d).symm := by
      rw [hsym,labels]
      exact d.fst_ne_snd
    exact (active _ h).trans (hsym d)
  obtain ⟨q,zq,rel⟩ := pull_rotation f inj (dartSymmEquiv M) Dart.symm_ne ht hz' tf
  refine planar_of_rot q (fun d e => ?_) zq
  rw [rel]
  refine ⟨fun h => (labels d e).mp (pl h),fun h => ?_⟩
  refine branch_walk (B d.fst) (hc _) (cyc p)
    (fun x y hxy => sub ((rotation_rel m x y).mpr hxy)) ?_ _ _ (hf d) (h.symm ▸ hf e)
  intro x hx hy
  exact joined x ((lab hx).trans (lab hy).symm)

private lemma planar_sub {G : SimpleGraph V} (h : G ≤ H) (hh : IsPlanar H) : IsPlanar G := by
  apply minor_planar (H := H) _ hh
  refine ⟨fun x => {x},fun x => Set.singleton_nonempty x,fun x y hn => ?_,fun x => ?_,?_⟩
  · exact Set.disjoint_singleton.mpr hn
  · exact (connected_iff_exists_forall_reachable _).mpr ⟨⟨x,rfl⟩,fun _ => Reachable.of_subsingleton⟩
  · exact fun a b hab => ⟨a,rfl,b,rfl,h hab⟩

private lemma planar_ind (G : SimpleGraph V) (W : Set V) [Fintype W] (h : IsPlanar G) :
    IsPlanar (G.induce W) := by
  apply minor_planar (H := G) _ h
  refine ⟨fun x => {x.val},fun x => Set.singleton_nonempty _,fun x y hn => ?_,fun x => ?_,?_⟩
  · exact Set.disjoint_singleton.mpr (fun e => hn (Subtype.ext e))
  · exact (connected_iff_exists_forall_reachable _).mpr ⟨⟨x.val,rfl⟩,fun _ => Reachable.of_subsingleton⟩
  · exact fun a b hab => ⟨a.val,rfl,b.val,rfl,hab⟩

private lemma cover (G : SimpleGraph V) :
    IsBiplanar G ↔ ∃ A B : SimpleGraph V, IsPlanar A ∧ IsPlanar B ∧ G ≤ A ⊔ B := by
  constructor
  · rintro ⟨A,B,hA,hB,_,rfl⟩
    exact ⟨A,B,hA,hB,le_rfl⟩
  · rintro ⟨A,B,hA,hB,h⟩
    have sub : G \ (G ⊓ A) ≤ B := by
      intro x y hxy
      exact (show A.Adj x y ∨ B.Adj x y from h hxy.1).resolve_left
        (fun ha => hxy.2 ⟨hxy.1,ha⟩)
    exact ⟨_,_,planar_sub (inf_le_right (a := G)) hA,planar_sub sub hB,
      disjoint_sdiff_self_right,sup_sdiff_cancel_right inf_le_left⟩

private lemma bi_sub {G : SimpleGraph V} (h : G ≤ H) (hh : IsBiplanar H) : IsBiplanar G := by
  obtain ⟨A,B,hA,hB,hc⟩ := (cover H).mp hh
  exact (cover G).mpr ⟨A,B,hA,hB,h.trans hc⟩

private lemma bi_ind (G : SimpleGraph V) (W : Set V) [Fintype W] (h : IsBiplanar G) :
    IsBiplanar (G.induce W) := by
  obtain ⟨A,B,hA,hB,hc⟩ := (cover G).mp h
  exact (cover _).mpr ⟨_,_,planar_ind A W hA,planar_ind B W hB,fun _ _ hxy => hc hxy⟩

end

/-- **Lemma: Planar and Biplanar Subgraph and Minor Heredity.**
    `IsPlanar` is closed under arbitrary subgraphs, edge deletions, induced subgraphs, and
    connected branch-set minors; consequently `IsBiplanar` is closed under arbitrary subgraphs,
    edge deletions, and induced subgraphs, and coincides with two-planar-layer edge covering. -/
theorem isPlanar_induce_and_deleteEdges {V : Type*} [Fintype V] :
    (∀ {H H' : SimpleGraph V}, H' ≤ H → IsPlanar H → IsPlanar H') ∧
    (∀ (H : SimpleGraph V) (E' : Set (Sym2 V)), IsPlanar H → IsPlanar (H.deleteEdges E')) ∧
    (∀ (H : SimpleGraph V) (W : Set V) [Fintype W], IsPlanar H → IsPlanar (H.induce W)) ∧
    (∀ {U : Type*} [Fintype U] (M : SimpleGraph U) (H : SimpleGraph V),
      IsBranchSetMinor M H → IsPlanar H → IsPlanar M) ∧
    (∀ {G G' : SimpleGraph V}, G' ≤ G → IsBiplanar G → IsBiplanar G') ∧
    (∀ (G : SimpleGraph V) (E' : Set (Sym2 V)), IsBiplanar G → IsBiplanar (G.deleteEdges E')) ∧
    (∀ (G : SimpleGraph V) (W : Set V) [Fintype W], IsBiplanar G → IsBiplanar (G.induce W)) ∧
    (∀ (G : SimpleGraph V),
      IsBiplanar G ↔ ∃ G₁ G₂ : SimpleGraph V, IsPlanar G₁ ∧ IsPlanar G₂ ∧ G ≤ G₁ ⊔ G₂) := by
  exact ⟨fun h => planar_sub h, fun G E => planar_sub (G.deleteEdges_le E), planar_ind,
    fun _ _ h => minor_planar h, fun h => bi_sub h, fun G E => bi_sub (G.deleteEdges_le E),
    bi_ind, cover⟩

section
open Equiv Equiv.Perm

-- Count the first n distinct iterates of one representative from each face.
private lemma orbit_bound {D : Type*} [Finite D] (p : Perm D) (n : ℕ)
    (h : ∀ x k, 0 < k → k < n → (p ^ k) x ≠ x) :
    n * cnt (cyc p) ≤ Nat.card D := by
  let f : Fin n × Quotient (cyc p) → D := fun z => (p ^ z.1.val) z.2.out
  have class_eq (i : Fin n) (q : Quotient (cyc p)) :
      Quotient.mk (cyc p) (f (i,q)) = q :=
    (Quotient.sound (show (cyc p) (f (i,q)) q.out from
      SameCycle.rfl.pow_left)).trans (Quotient.out_eq q)
  have ne (x : D) (i j : Fin n) (hij : i.val < j.val) :
      (p ^ i.val) x ≠ (p ^ j.val) x := by
    intro e
    have eq : j.val = i.val + (j.val - i.val) := by omega
    rw [eq,pow_add,Perm.mul_apply] at e
    exact h x (j.val - i.val) (by omega) (by omega) ((p ^ i.val).injective e.symm)
  have inj : Function.Injective f := by
    rintro ⟨i,q⟩ ⟨j,r⟩ e
    have qr := (class_eq i q).symm.trans ((congrArg (Quotient.mk (cyc p)) e).trans (class_eq j r))
    subst r
    rcases lt_trichotomy i.val j.val with hlt|he|hgt
    · exact (ne q.out i j hlt e).elim
    · rw [Fin.ext he]
    · exact (ne q.out j i hgt e.symm).elim
  simpa only [Nat.card_prod,Nat.card_fin,cnt] using Nat.card_le_card_of_injective f inj

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma edge_count (H : SimpleGraph V) [Fintype H.edgeSet] :
    numEdges H = H.edgeFinset.card := by
  rw [numEdges,edgeFinset_card,Nat.card_eq_fintype_card]

private lemma degree_count (H : SimpleGraph V) (x : V) [Fintype (H.neighborSet x)] :
    deg H x = H.degree x := by
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]

private lemma face_bounds (m : PlanarMap G) (hd : ∀ v, 1 < deg G v) :
    let p := m.rot * dartSymmEquiv G
    3 * cnt (cyc p) ≤ 2 * numEdges G ∧
      (G.Colorable 2 → 4 * cnt (cyc p) ≤ 2 * numEdges G) := by
  classical
  let p := m.rot * dartSymmEquiv G
  have src (d : G.Dart) : (p d).fst = d.snd := m.rot_fst d.symm
  have one (d : G.Dart) : p d ≠ d :=
    fun e => d.snd_ne_fst ((src d).symm.trans (congrArg (fun z : G.Dart => z.fst) e))
  have two (d : G.Dart) : p (p d) ≠ d := by
    intro e
    have eq : p d = d.symm := Dart.ext _ _ (Prod.ext (src d)
      ((src (p d)).symm.trans (congrArg (fun z : G.Dart => z.fst) e)))
    have fix : m.rot d.symm = d.symm := eq
    have sub : Subsingleton (G.neighborSet d.snd) := by
      have uniq (w : G.neighborSet d.snd) : d.fst = w.val := by
        let z : G.Dart := ⟨(d.snd,w.val),w.property⟩
        have dz : d.symm = z := (m.rot_single_cycle d.symm z rfl).eq_of_left fix
        exact congrArg (fun a : G.Dart => a.snd) dz
      exact ⟨fun w v => Subtype.ext ((uniq w).symm.trans (uniq v))⟩
    have hh := hd d.snd
    rw [deg,Nat.card_eq_fintype_card] at hh
    exact (not_lt_of_ge (Fintype.card_le_one_iff_subsingleton.mpr sub)) hh
  have three (hc : G.Colorable 2) (d : G.Dart) : p (p (p d)) ≠ d := by
    obtain ⟨c⟩ := hc
    have diff (z : G.Dart) : c z.fst ≠ c (p z).fst := by
      rw [src]; exact c.valid z.adj
    intro e
    have h1 := diff d
    have h2 := diff (p d)
    have h3 := diff (p (p d))
    rw [e] at h3
    omega
  rw [← dart_card]
  constructor
  · apply orbit_bound
    intro x k hk hl
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · simpa [p] using one x
    · simpa [p,pow_two] using two x
  · intro hc
    apply orbit_bound
    intro x k hk hl
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
    · simpa [p] using one x
    · simpa [p,pow_two] using two x
    · simpa [p,pow_succ] using three hc x

private lemma min_two_bounds (m : PlanarMap G) (hn : 3 ≤ Fintype.card V) (hd : ∀ v, 1 < deg G v) :
    numEdges G + 6 ≤ 3 * Fintype.card V ∧
      (G.Colorable 2 → numEdges G + 4 ≤ 2 * Fintype.card V) := by
  classical
  have e : Nat.card V + cnt (cyc (m.rot * dartSymmEquiv G)) =
      numEdges G + 2 * (Nat.card G.ConnectedComponent - isoCount G) + isoCount G :=
    m.euler_genus_zero
  obtain ⟨_,hj⟩ := graph_counts (rotation_rel m)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hx := hd x
  rw [degree_count] at hx
  obtain ⟨y,hy⟩ := (G.degree_pos_iff_nonempty (v := x)).mp (by omega)
  let R := cyc m.rot ⊔ cyc (dartSymmEquiv G)
  have hp : 0 < cnt R := Nat.card_pos_iff.mpr ⟨⟨Quotient.mk R ⟨(x,y),hy⟩⟩,inferInstance⟩
  dsimp only [R] at hp
  rw [Nat.card_eq_fintype_card] at e
  obtain ⟨a,b⟩ := face_bounds m hd
  exact ⟨by omega, fun c => by have := b c; omega⟩

private lemma simple_bound (G : SimpleGraph V) :
    numEdges G ≤ (Fintype.card V).choose 2 := by
  classical
  rw [edge_count]
  exact G.card_edgeFinset_le_card_choose_two

-- Remove vertices of degree at most one until the face length estimates apply.
-- When removal leaves two vertices, simplicity bounds the remaining edge count.
private lemma planar_bounds {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hn : 3 ≤ Fintype.card W) (hp : IsPlanar H) :
    numEdges H + 6 ≤ 3 * Fintype.card W ∧
      (H.Colorable 2 → numEdges H + 4 ≤ 2 * Fintype.card W) := by
  classical
  by_cases hd : ∀ v, 1 < deg H v
  · exact min_two_bounds hp.some hn hd
  push Not at hd
  obtain ⟨x,hx⟩ := hd
  let S : Set W := {x}ᶜ
  have hS : Fintype.card S = Fintype.card W - 1 := by
    dsimp only [S]
    rw [Fintype.card_compl_set,@Fintype.card_unique ({x} : Set W)]
  have he : numEdges (H.induce S) = numEdges H - deg H x := by
    rw [edge_count,edge_count,degree_count,card_edgeFinset_induce_compl_singleton,
      card_edgeFinset_deleteIncidenceSet]
  by_cases ht : 3 ≤ Fintype.card S
  · obtain ⟨a,b⟩ := planar_bounds (H.induce S) ht (planar_ind H S hp)
    refine ⟨by omega,?_⟩
    rintro ⟨c⟩
    have := b ⟨Coloring.mk (fun v : S => c v.val) (fun h => c.valid h)⟩
    omega
  · have h := simple_bound (H.induce S)
    rw [show Fintype.card S = 2 by omega,show Nat.choose 2 2 = 1 by decide] at h
    exact ⟨by omega,fun _ => by omega⟩
termination_by Fintype.card W
decreasing_by dsimp only [S] at hS; omega

end

private lemma two_layer_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (hg : IsBiplanar G) :
    numEdges G + 12 ≤ 6 * Fintype.card V := by
  classical
  obtain ⟨A,B,ha,hb,_,rfl⟩ := hg
  have ea := (planar_bounds A hn ha).1
  have eb := (planar_bounds B hn hb).1
  have e : numEdges (A ⊔ B) ≤ numEdges A + numEdges B := by
    rw [edge_count,edge_count,edge_count,edgeFinset_sup]
    exact Finset.card_union_le _ _
  omega

/-- **Lemma: Euler Planar and Biplanar Edge Bounds.**
    1. Every simple planar graph on `|V| ≥ 3` satisfies `e(H) ≤ 3|V| - 6`, and every bipartite
       simple planar graph on `|V| ≥ 3` satisfies `e(H) ≤ 2|V| - 4` (excluding `K₅` and `K₃,₃`).
    2. Every simple biplanar graph on `|V| ≥ 3` satisfies `e(G) ≤ 6|V| - 12`, and every subset
       `Z ⊆ V` satisfies `e_G(Z) ≤ 6|Z| + min(4|Z|, 11)`.
    3. Every nonempty simple biplanar graph has a vertex of degree at most `11` (`11`-degeneracy). -/
theorem biplanar_edge_bound {V : Type*} [Fintype V] :
    (∀ (H : SimpleGraph V), 3 ≤ Fintype.card V → IsPlanar H →
      numEdges H + 6 ≤ 3 * Fintype.card V) ∧
    (∀ (H : SimpleGraph V), 3 ≤ Fintype.card V → IsPlanar H → H.Colorable 2 →
      numEdges H + 4 ≤ 2 * Fintype.card V) ∧
    ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) ∧
    (∀ (G : SimpleGraph V), 3 ≤ Fintype.card V → IsBiplanar G →
      numEdges G + 12 ≤ 6 * Fintype.card V) ∧
    (∀ (G : SimpleGraph V), IsBiplanar G → ∀ Z : Finset V,
      inducedEdges G Z ≤ 6 * Z.card + excessCapK Z.card) ∧
    (∀ (G : SimpleGraph V), IsBiplanar G → Nonempty V → ∃ v : V, deg G v ≤ 11) := by
  classical
  refine ⟨fun H hn hp => (planar_bounds H hn hp).1, fun H hn hp => (planar_bounds H hn hp).2,
    ?_,two_layer_bound,?_,?_⟩
  · intro hp
    have h := (planar_bounds _ (by simp) hp).1
    rw [edge_count,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin] at h
    exact (by decide : ¬ (Nat.choose 5 2 + 6 ≤ 3 * 5)) h
  · intro G hg Z
    let S := (Z : Set V)
    have hs : Fintype.card S = Z.card := Fintype.card_coe Z
    change numEdges (G.induce S) ≤ _
    by_cases h : 3 ≤ Fintype.card S
    · have := two_layer_bound _ h (bi_ind G S hg)
      omega
    · have b := simple_bound (G.induce S)
      have c : (Fintype.card S).choose 2 ≤ Fintype.card S := by
        rcases (show Fintype.card S = 0 ∨ Fintype.card S = 1 ∨ Fintype.card S = 2 by omega)
          with e|e|e <;> rw [e] <;> decide
      omega
  · intro G hg hv
    obtain ⟨x⟩ := hv
    by_cases h : 3 ≤ Fintype.card V
    · by_contra! bad
      have low : ∑ _ : V, 12 ≤ ∑ v, G.degree v := by
        apply Finset.sum_le_sum
        intro v _
        have := bad v
        rw [degree_count] at this
        omega
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,G.sum_degrees_eq_twice_card_edges,
        ← edge_count] at low
      have := two_layer_bound G h hg
      omega
    · refine ⟨x,?_⟩
      rw [degree_count]
      have := G.degree_lt_card_verts x
      omega

end EarthMoon
