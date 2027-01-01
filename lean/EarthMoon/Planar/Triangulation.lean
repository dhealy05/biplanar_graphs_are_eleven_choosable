import EarthMoon.Planar.Heredity

/-!
# Combinatorial Cycle Separation and Sphere Triangulation Completion

Main declarations:
- `EarthMoon.planarMap_cycle_separation`
- `EarthMoon.exists_sphereTriangulation_completion`
-/

namespace EarthMoon

open SimpleGraph

-- The permutation counting lemmas of Heredity are file-private. We use the
-- same calculus here, with fixed points of the involution for unused darts.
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
  exact (cyc p ⊔ cyc q).trans' ((le_sup_right : cyc q ≤ cyc p ⊔ cyc q) (stepC q x))
    ((le_sup_left : cyc p ≤ cyc p ⊔ cyc q) (stepC p (q x)))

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

omit [DecidableEq D] [Finite D] in
private lemma cyc_inv (p : Perm D) : cyc p⁻¹ = cyc p :=
  Setoid.ext fun _ _ => sameCycle_inv

private lemma left_merge {p : Perm D} {a b : D} (h : ¬ (cyc p) a b) :
    cyc (swap a b * p) = cyc p ⊔ cyc (swap a b) := by
  have h' : ¬ (cyc p⁻¹) a b := by rwa [cyc_inv]
  rw [← cyc_inv (swap a b * p), mul_inv_rev, swap_inv, swap_merge h', cyc_inv]

-- The arc from a up to (but excluding) b is closed after switching the
-- two entrances. Thus the reverse switch merges different cycles.
private lemma left_split {p : Perm D} {a b : D} (hne : a ≠ b) (h : (cyc p) a b) :
    cnt (cyc (swap a b * p)) = cnt (cyc p) + 1 := by
  classical
  have ex := SameCycle.exists_nat_pow_eq h
  let n := Nat.find ex
  have hn : (p ^ n) a = b := Nat.find_spec ex
  have early (k) (hk : k < n) : (p ^ k) a ≠ b := Nat.find_min ex hk
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => hne (by simpa [e] using hn)
  let q := swap a b * p
  have sep : ¬ (cyc q) a b := by
    intro hab
    obtain ⟨m,hm⟩ := SameCycle.exists_nat_pow_eq hab
    have within (i : ℕ) : ∃ k < n, (q ^ i) a = (p ^ k) a := by
      induction i with
      | zero => exact ⟨0,pos,rfl⟩
      | succ i ih =>
        obtain ⟨k,hk,e⟩ := ih
        rw [pow_succ', Perm.mul_apply, e, show q = swap a b * p from rfl, Perm.mul_apply,
          ← Perm.mul_apply p, ← pow_succ']
        by_cases eq : k + 1 = n
        · exact ⟨0,pos,by rw [eq,hn,swap_apply_right]; rfl⟩
        have lt : k + 1 < n := by omega
        have ne : (p ^ (k + 1)) a ≠ a := by
          intro he
          apply early (n - (k + 1)) (by omega)
          calc
            _ = (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) := congrArg _ he.symm
            _ = b := by rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel lt.le, hn]
        exact ⟨k+1,lt,swap_apply_of_ne_of_ne ne (early _ lt)⟩
    obtain ⟨k,hk,e⟩ := within m
    exact early k hk (e.symm.trans hm)
  have he : swap a b * q = p := by simp [q, ← mul_assoc]
  exact (cnt_merge sep).symm.trans (by rw [← left_merge sep, he])

private lemma right_split {p : Perm D} {a b : D} (hne : a ≠ b) (h : (cyc p) a b) :
    cnt (cyc (p * swap a b)) = cnt (cyc p) + 1 := by
  rw [← cyc_inv (p * swap a b), mul_inv_rev, swap_inv, left_split hne (SameCycle.inv h), cyc_inv]

-- Splitting both a vertex and a face adds two cycles. Euler nonnegativity
-- forces a component split, so the two corners can no longer communicate.
private lemma split_separates {r s : Perm D} (hs : Function.Involutive s)
    (hz : defect r s = 0) {a c : D} (hne : a ≠ c)
    (hr : (cyc r) a c) (hp : (cyc (r * s)) a c) :
    ∃ R : Setoid D, ¬ R a c ∧ cyc (swap a c * (r * s)) ≤ R ∧
      cyc (swap a c * r) ≤ R ∧ cyc s ≤ R := by
  let R := cyc (swap a c * r) ⊔ cyc s
  refine ⟨R,?_,by rw [← mul_assoc]; exact cyc_mul_le ..,le_sup_left,le_sup_right⟩
  intro hac
  have sub : cyc r ≤ R := by
    have h := (cyc_mul_le (swap a c) (swap a c * r)).trans
      (sup_le (swap_le.mpr hac) (show cyc (swap a c * r) ≤ R from le_sup_left))
    simpa [← mul_assoc] using h
  have bound := cnt_mono (show cyc r ⊔ cyc s ≤ R from sup_le sub le_sup_right)
  have nn := nonneg (swap a c * r) s hs
  unfold defect at hz nn
  rw [mul_assoc, left_split hne hp, left_split hne hr] at nn
  unfold R at bound
  omega

private lemma map_zero (M : PlanarMap H) : defect M.rot (dartSymmEquiv H) = 0 :=
  (euler_iff (rotation_rel M)).mpr M.euler_genus_zero

-- Contract a diagonal, retaining its two darts as unpaired positions.
-- This also handles two distinct occurrences of the same vertex.
private lemma identify (M : PlanarMap H) (a c : H.Dart) (h : a.fst = c.fst ∨ H.Adj a.fst c.fst) :
    ∃ r s : Perm H.Dart, Function.Involutive s ∧ defect r s = 0 ∧
      (cyc r) a c ∧ r * s = M.rot * dartSymmEquiv H ∧
      ∀ x : H.Dart, x.fst ≠ a.fst → x.fst ≠ c.fst → r x = M.rot x ∧ s x = x.symm := by
  classical
  have hi : Function.Involutive (dartSymmEquiv H) := fun x => x.symm_symm
  rcases h with h|h
  · exact ⟨_,_,hi,map_zero M,M.rot_single_cycle _ _ h,rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩
  let e : H.Dart := ⟨(a.fst,c.fst),h⟩
  have ne : ¬ (cyc M.rot) e e.symm := fun hc => h.ne ((rotation_rel M e e.symm).mp hc)
  let t := swap e e.symm
  have hcomm : t * (dartSymmEquiv H * t) = dartSymmEquiv H := by
    have he : dartSymmEquiv H * t = t * dartSymmEquiv H := by
      unfold t
      rw [mul_swap_eq_swap_mul, show dartSymmEquiv H e = e.symm from rfl,
        show dartSymmEquiv H e.symm = e from e.symm_symm, swap_comm]
    rw [he, ← mul_assoc]
    simp [t]
  refine ⟨M.rot * t,dartSymmEquiv H * t,(unpair hi e.symm_ne.symm rfl).1,
    contract_zero hi (map_zero M) rfl ne,?_,by rw [mul_assoc,hcomm],?_⟩
  · rw [swap_merge ne]
    let S := cyc M.rot ⊔ cyc (swap e e.symm)
    have l : cyc M.rot ≤ S := le_sup_left
    exact S.trans' (l (M.rot_single_cycle a e rfl))
      (S.trans' (swap_le.mp le_sup_right) (l (M.rot_single_cycle e.symm c rfl)))
  · intro x hx hy
    have h1 : x ≠ e := fun eq => hx (by rw [eq])
    have h2 : x ≠ e.symm := fun eq => hy (by rw [eq]; rfl)
    simp only [Perm.mul_apply,t,swap_apply_of_ne_of_ne h1 h2]
    exact ⟨trivial,rfl⟩

-- Travel along a rotation as long as every step on that vertex is allowed.
omit [DecidableEq D] in
private lemma travel {p : Perm D} {x y : D} (h : (cyc p) x y)
    (R : Setoid D) (step : ∀ z, (cyc p) x z → R z (p z)) : R x y := by
  obtain ⟨n,rfl⟩ := SameCycle.exists_nat_pow_eq h
  clear h
  induction n with
  | zero => exact R.refl' _
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact R.trans' ih (step _ SameCycle.rfl.pow_right)

private abbrev faceP (M : PlanarMap H) := M.rot * dartSymmEquiv H

private lemma crossing (M : PlanarMap H) (a b c d : H.Dart)
    (hac : a ≠ c) (hp : (cyc (faceP M)) a c)
    (ba : b.fst ≠ a.fst) (bc : b.fst ≠ c.fst)
    (da : d.fst ≠ a.fst) (dc : d.fst ≠ c.fst)
    (arcs : ∀ R : Setoid H.Dart,
      (∀ x, faceP M x ≠ a → faceP M x ≠ c → R x (faceP M x)) → R a b ∧ R c d)
    (h : a.fst = c.fst ∨ H.Adj a.fst c.fst)
    (k : b.fst = d.fst ∨ H.Adj b.fst d.fst) : False := by
  classical
  obtain ⟨r,s,hs,hz,hr,he,ho⟩ := identify M a c h
  obtain ⟨R,sep,lf,lr,ls⟩ := split_separates hs hz hac hr (by rw [he]; exact hp)
  rw [he] at lf
  obtain ⟨hab,hcd⟩ := arcs R (by
    intro x ha hc
    have := lf (stepC _ x)
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne ha hc] at this
    exact this)
  have vertex (x y : H.Dart) (ha : x.fst ≠ a.fst) (hc : x.fst ≠ c.fst)
      (eq : x.fst = y.fst) : R x y := by
    refine travel (M.rot_single_cycle x y eq) R ?_
    intro z hz
    have ez := (rotation_rel M x z).mp hz
    have e := (ho z (ez ▸ ha) (ez ▸ hc)).1
    have ea : M.rot z ≠ a := fun h => ha (ez.trans ((M.rot_fst z).symm.trans
      (congrArg (fun t : H.Dart => t.fst) h)))
    have ec : M.rot z ≠ c := fun h => hc (ez.trans ((M.rot_fst z).symm.trans
      (congrArg (fun t : H.Dart => t.fst) h)))
    have := lr (stepC _ z)
    rwa [Perm.mul_apply,e,swap_apply_of_ne_of_ne ea ec] at this
  apply sep
  refine R.trans' hab (R.trans' ?_ (R.symm' hcd))
  rcases k with k|k
  · exact vertex b d ba bc k
  let e : H.Dart := ⟨(b.fst,d.fst),k⟩
  have pair := ls (stepC _ e)
  rw [(ho e ba bc).2] at pair
  exact R.trans' (vertex b e ba bc rfl) (R.trans' pair (R.symm' (vertex d e.symm da dc rfl)))

omit [DecidableEq D] [Finite D] in
private lemma arc {p : Perm D} {x a c : D} {i j : ℕ} (hij : i ≤ j)
    (h : ∀ k, i < k → k ≤ j → (p^[k]) x ≠ a ∧ (p^[k]) x ≠ c)
    (R : Setoid D) (step : ∀ y, p y ≠ a → p y ≠ c → R y (p y)) :
    R ((p^[i]) x) ((p^[j]) x) := by
  induction j, hij using Nat.le_induction with
  | base => exact R.refl' _
  | succ j hj ih =>
    have hs := h _ (by omega : i < j+1) le_rfl
    rw [Function.iterate_succ_apply'] at hs ⊢
    exact R.trans' (ih (fun k hk he => h k hk (by omega))) (step _ hs.1 hs.2)

omit [DecidableEq D] [Finite D] in
private lemma ordered {p : Perm D} {x : D} {m : ℕ}
    (h : ∀ k : ℕ, 0 < k → k < m → (p^[k]) x ≠ x)
    {i j : ℕ} (hi : i < j) (hj : j < m) : (p^[i]) x ≠ (p^[j]) x := by
  intro eq
  rw [show j = i + (j-i) by omega, Function.iterate_add_apply] at eq
  exact h (j-i) (by omega) (by omega) ((p.injective.iterate i) eq.symm)

omit [DecidableEq D] [Finite D] in
private lemma on_face (p : Perm D) (x : D) (i j : ℕ) : (cyc p) ((p^[i]) x) ((p^[j]) x) := by
  rw [← Perm.coe_pow,← Perm.coe_pow]
  exact SameCycle.rfl.pow_left.pow_right

-- Attach an unpaired singleton to the chosen corner. In case the
-- endpoint was isolated we choose the singleton itself.
private lemma splice {r s : Perm D} (hz : defect r s = 0) {x : D}
    (hr : r x = x) (hs : s x = x) (a : D) :
    defect (swap x a * r) s = 0 ∧
    cyc (swap x a * r) = cyc r ⊔ cyc (swap x a) ∧
    cyc (swap x a * r * s) = cyc (r * s) ⊔ cyc (swap x a) := by
  by_cases ha : x = a
  · subst a
    have sub (p : Perm D) : cyc (swap x x) ≤ cyc p := swap_le.mpr ((cyc p).refl' _)
    rw [sup_eq_left.mpr (sub r),sup_eq_left.mpr (sub (r*s))]
    rw [show swap x x = (1 : Perm D) from swap_self _,one_mul]
    exact ⟨hz,rfl,rfl⟩
  have fix (p : Perm D) (h : p x = x) : cyc p ≤ Setoid.ker (fun y => y = x) := by
    apply cycle_le.mpr
    intro y
    change (y = x) = (p y = x)
    exact propext ⟨fun e => e ▸ h,fun e => p.injective (e.trans h.symm)⟩
  have nj : ¬ (cyc r ⊔ cyc s) x a := by
    intro e
    have eq : (x = x) = (a = x) := sup_le (fix r hr) (fix s hs) e
    exact ha (Eq.mp eq rfl).symm
  have nr : ¬ (cyc r) x a := fun h => ha (SameCycle.eq_of_left h hr)
  have nf : ¬ (cyc (r*s)) x a := fun h => nj (cyc_mul_le r s h)
  rw [mul_assoc, left_merge nr, left_merge nf]
  refine ⟨?_,rfl,rfl⟩
  unfold defect at hz ⊢
  rw [left_merge nr, mul_assoc,left_merge nf, sup_right_comm]
  have := cnt_merge nj
  have := cnt_merge nr
  have := cnt_merge nf
  omega

-- Pair the new darts. The switch either joins components and faces
-- together, or bisects a face in one component.
private lemma pair_zero {r s : Perm D} (hs : Function.Involutive s)
    {x y : D} (hn : x ≠ y) (he : s x = y)
    (hz : defect r (s * swap x y) = 0)
    (hc : ¬ (cyc r ⊔ cyc (s * swap x y)) x y ∨ (cyc (r * (s * swap x y))) x y) :
    defect r s = 0 := by
  obtain ⟨_,_,_,hm,hj⟩ := unpair hs hn he
  let t := s * swap x y
  have h : r * s = r * t * swap x y := by rw [mul_assoc,show t * swap x y = s from undo ..]
  unfold defect at hz ⊢
  rw [hj,← sup_assoc,h]
  rcases hc with hc|hc
  · have nf : ¬ (cyc (r*t)) x y := fun e => hc (cyc_mul_le r t e)
    rw [swap_merge nf]
    have := cnt_merge hc
    have := cnt_merge nf
    dsimp only [t] at *
    omega
  · have e : (cyc r ⊔ cyc t) x y := cyc_mul_le r t hc
    rw [sup_eq_left.mpr (swap_le.mpr e),right_split hn hc]
    dsimp only [t] at *
    omega

-- Lift the old map to a larger dart set, with all extra darts unused.
omit [DecidableEq D] in
private lemma pad {p q : Perm A} (hq : ∀ a, q a ≠ a) (hz : defect p q = 0)
    (f : A ↪ D) {r s : Perm D} (hr : ∀ a, r (f a) = f (p a))
    (hs : ∀ a, s (f a) = f (q a))
    (ho : ∀ x, x ∉ Set.range f → r x = x ∧ s x = x) :
    defect r s = 0 ∧ (∀ a b, (cyc p) a b ↔ (cyc r) (f a) (f b)) ∧
      (∀ a b, (cyc (p*q)) a b ↔ (cyc (r*s)) (f a) (f b)) := by
  have rc := restrict_count f f.injective p p r r hr hr (fun x h => ⟨(ho x h).1,(ho x h).1⟩)
  have jc := restrict_count f f.injective p q r s hr hs ho
  have fc (a) : (r * s) (f a) = f ((p * q) a) := by rw [Perm.mul_apply,hs,hr]; rfl
  have fo (x) (h : x ∉ Set.range f) : (r * s) x = x := by rw [Perm.mul_apply,(ho x h).2,(ho x h).1]
  have cc := restrict_count f f.injective _ _ _ _ fc fc (fun x h => ⟨fo x h,fo x h⟩)
  rw [sup_idem,sup_idem] at rc cc
  refine ⟨?_,rc.1,cc.1⟩
  have mt : mov s = Nat.card A := by
    let g : A → {x // s x ≠ x} := fun a =>
      ⟨f a,fun e => hq a (f.injective ((hs a).symm.trans e))⟩
    refine (Nat.card_congr (Equiv.ofBijective g ⟨fun _ _ e => f.injective (congrArg Subtype.val e),?_⟩)).symm
    rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := show x ∈ Set.range f from Classical.byContradiction fun h => hx (ho x h).2
    exact ⟨a,Subtype.ext ha⟩
  have mq : mov q = Nat.card A := Nat.card_congr (Equiv.subtypeUnivEquiv hq)
  unfold defect at *
  rw [mt,rc.2,jc.2,cc.2]
  omega

-- After splicing at both endpoints, the rotation classes are exactly the
-- source fibers. Pairing the two darts then gives the enlarged planar map.
private lemma sealEdge {G : SimpleGraph V} {x y : G.Dart} (hy : x.symm = y)
    (r : Perm G.Dart) (hr : ∀ d, (r d).fst = d.fst)
    (rx : r x = x) (ry : r y = y)
    (old : ∀ z w : G.Dart, z ≠ x → z ≠ y → w ≠ x → w ≠ y → z.fst = w.fst → (cyc r) z w)
    (a b : G.Dart) (ha : x.fst = a.fst) (hb : y.fst = b.fst)
    (ax : ∀ z : G.Dart, z ≠ x → z.fst = x.fst → (cyc r) a z)
    (by' : ∀ z : G.Dart, z ≠ y → z.fst = y.fst → (cyc r) b z)
    (t : Perm G.Dart) (tx : t x = x) (ty : t y = y)
    (pair : ∀ z, z ≠ x → z ≠ y → t z = z.symm)
    (hz : defect r t = 0)
    (hc : (∃ K : SimpleGraph V, ¬ K.Reachable x.fst y.fst ∧
      ∀ z : G.Dart, K.Reachable z.fst (t z).fst) ∨ (cyc (r*t)) a b) : IsPlanar G := by
  classical
  have ne : x.fst ≠ y.fst := hy ▸ x.fst_ne_snd
  have hn : x ≠ y := fun h => ne (congrArg (fun z : G.Dart => z.fst) h)
  have eq : t = dartSymmEquiv G * swap x y := by
    apply Equiv.ext
    intro z
    rw [Perm.mul_apply]
    by_cases hx : z = x
    · rw [hx,tx,swap_apply_left,← hy]; exact x.symm_symm.symm
    by_cases h : z = y
    · rw [h,ty,swap_apply_right]; exact hy.symm
    rw [pair z hx h,swap_apply_of_ne_of_ne hx h]; rfl
  let p := swap x a * r
  let q := swap y b * p
  have nya : y ≠ a := fun e => ne (ha.trans (congrArg (fun z : G.Dart => z.fst) e.symm))
  have py : p y = y := by rw [show p = swap x a * r from rfl,Perm.mul_apply,ry,swap_apply_of_ne_of_ne hn.symm nya]
  obtain ⟨zp,rp,fp⟩ := splice hz rx tx a
  obtain ⟨zq,rq,fq⟩ := splice zp py ty b
  have rel : cyc q = cyc r ⊔ cyc (swap x a) ⊔ cyc (swap y b) := by
    change cyc (swap y b * p) = _
    rw [rq,rp]
  have sub : cyc q ≤ Setoid.ker (fun d : G.Dart => d.fst) := by
    rw [rel]
    exact sup_le (sup_le (cycle_le.mpr fun d => (hr d).symm) (swap_le.mpr ha)) (swap_le.mpr hb)
  have l : cyc r ≤ cyc q := by rw [rel]; exact le_sup_left.trans le_sup_left
  have all (u v : G.Dart) (hu : (cyc q) u v)
      (hv : ∀ z : G.Dart, z ≠ u → z.fst = u.fst → (cyc r) v z)
      (d : G.Dart) (hd : d.fst = u.fst) : (cyc q) u d := by
    by_cases h : d = u
    · rw [h]
    exact (cyc q).trans' hu (l (hv d h hd))
  have xa := all x a (swap_le.mp (by rw [rel]; exact le_sup_right.trans le_sup_left)) ax
  have yb := all y b (swap_le.mp (by rw [rel]; exact le_sup_right)) by'
  have rot (z w : G.Dart) : (cyc q) z w ↔ z.fst = w.fst := by
    refine ⟨fun h => sub h,fun e => ?_⟩
    by_cases hx : z.fst = x.fst
    · exact (cyc q).trans' ((cyc q).symm' (xa z hx)) (xa w (e.symm.trans hx))
    by_cases h : z.fst = y.fst
    · exact (cyc q).trans' ((cyc q).symm' (yb z h)) (yb w (e.symm.trans h))
    exact l (old z w (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) (by rintro rfl; contradiction) e)
  apply planar_of_rot q rot
  refine pair_zero (fun d => d.symm_symm : Function.Involutive (dartSymmEquiv G)) hn hy ?_ ?_
  · rw [← eq]; exact zq
  rw [← eq]
  rcases hc with ⟨K,hk,hstep⟩|hc
  · left
    have le : cyc q ⊔ cyc t ≤ Setoid.comap (fun z : G.Dart => z.fst) K.reachableSetoid := by
      refine sup_le (fun z w h => ?_) (cycle_le.mpr hstep)
      change K.Reachable z.fst w.fst
      rw [(rot z w).mp h]
    exact fun h => hk (le h)
  · right
    have ff : cyc (q * t) = cyc (r*t) ⊔ cyc (swap x a) ⊔ cyc (swap y b) := by
      unfold q
      rw [fq,fp]
    rw [ff]
    let S := cyc (r*t) ⊔ cyc (swap x a) ⊔ cyc (swap y b)
    exact S.trans' (swap_le.mp (le_sup_right.trans le_sup_left))
      (S.trans' ((show cyc (r*t) ≤ S from le_sup_left.trans le_sup_left) hc)
        (S.symm' (swap_le.mp le_sup_right)))

private lemma insertEdge (M : PlanarMap H) {u v : V} (huv : u ≠ v) (hn : ¬ H.Adj u v)
    (hc : ¬ H.Reachable u v ∨
      ∃ a b : H.Dart, a.fst = u ∧ b.fst = v ∧ (cyc (faceP M)) a b) :
    IsPlanar (H ⊔ SimpleGraph.fromEdgeSet {s(u,v)}) := by
  classical
  let G := H ⊔ SimpleGraph.fromEdgeSet {s(u,v)}
  have he : G.Adj u v := Or.inr ((fromEdgeSet_adj _).mpr ⟨rfl,huv⟩)
  let x : G.Dart := ⟨(u,v),he⟩
  let y := x.symm
  let f : H.Dart ↪ G.Dart :=
    ⟨fun d => ⟨d.toProd,Or.inl d.adj⟩,fun d e h => Dart.ext d e (congrArg (fun z : G.Dart => z.toProd) h)⟩
  have img (z : G.Dart) (hz : z ≠ x) (hw : z ≠ y) : z ∈ Set.range f := by
    rcases (show H.Adj z.fst z.snd ∨ _ from z.adj) with h|h
    · exact ⟨⟨z.toProd,h⟩,rfl⟩
    rcases Sym2.eq_iff.mp (show s(z.fst,z.snd) = s(u,v) from ((fromEdgeSet_adj _).mp h).1) with
      ⟨h1,h2⟩|⟨h1,h2⟩
    · exact (hz (Dart.ext _ _ (Prod.ext h1 h2))).elim
    · exact (hw (Dart.ext _ _ (Prod.ext h1 h2))).elim
  have source (z : G.Dart) (h : z ∈ Set.range f) : H.Adj z.fst z.snd := by
    obtain ⟨d,rfl⟩ := h
    exact d.adj
  have hx : x ∉ Set.range f := fun h => hn (source x h)
  have hy : y ∉ Set.range f := fun h => hn (source y h).symm
  let r := M.rot.viaFintypeEmbedding f
  let t := (dartSymmEquiv H).viaFintypeEmbedding f
  have hr (d) : r (f d) = f (M.rot d) := viaFintypeEmbedding_apply_image ..
  have ht (d) : t (f d) = f (dartSymmEquiv H d) := viaFintypeEmbedding_apply_image ..
  have out (z) (h : z ∉ Set.range f) : r z = z ∧ t z = z :=
    ⟨viaFintypeEmbedding_apply_notMem_range _ _ h,viaFintypeEmbedding_apply_notMem_range _ _ h⟩
  obtain ⟨hz,rr,ff⟩ := pad (fun d : H.Dart => d.symm_ne) (map_zero M) f hr ht out
  have old (z w : G.Dart) (h : z ∈ Set.range f) (k : w ∈ Set.range f)
      (e : z.fst = w.fst) : (cyc r) z w := by
    obtain ⟨d,rfl⟩ := h
    obtain ⟨g,rfl⟩ := k
    exact (rr _ _).mp (M.rot_single_cycle _ _ e)
  let C := fun (z a : G.Dart) => z.fst = a.fst ∧
    ∀ w : G.Dart, w ≠ z → w.fst = z.fst → (cyc r) a w
  have corner (z w : G.Dart) (ne : z.fst ≠ w.fst)
      (cov : ∀ d, d ≠ z → d ≠ w → d ∈ Set.range f)
      (a : G.Dart) (e : z.fst = a.fst) (ha : a ∈ Set.range f) : C z a := by
    refine ⟨e,fun d dz ed => old a d ha (cov d dz ?_) (e.symm.trans ed.symm)⟩
    intro h
    subst d
    exact ne ed.symm
  have chooseC (z w : G.Dart) (ne : z.fst ≠ w.fst)
      (cov : ∀ d, d ≠ z → d ≠ w → d ∈ Set.range f) : ∃ a, C z a := by
    by_cases h : ∃ a : G.Dart, z.fst = a.fst ∧ a ∈ Set.range f
    · obtain ⟨a,e,ha⟩ := h
      exact ⟨a,corner z w ne cov a e ha⟩
    refine ⟨z,rfl,fun d dz ed => False.elim (h ⟨d,ed.symm,cov d dz ?_⟩)⟩
    rintro rfl
    exact ne ed.symm
  have rev (d) (dy : d ≠ y) (dx : d ≠ x) := img d dx dy
  obtain ⟨a,b,ca,cb,ok⟩ : ∃ a b, C x a ∧ C y b ∧
      (¬ H.Reachable u v ∨ (cyc (r*t)) a b) := by
    rcases hc with h|⟨d,g,hd,hg,cf⟩
    · obtain ⟨a,ca⟩ := chooseC x y huv img
      obtain ⟨b,cb⟩ := chooseC y x huv.symm rev
      exact ⟨a,b,ca,cb,Or.inl h⟩
    exact ⟨f d,f g,corner x y huv img _ hd.symm ⟨d,rfl⟩,
      corner y x huv.symm rev _ hg.symm ⟨g,rfl⟩,Or.inr ((ff d g).mp cf)⟩
  refine sealEdge (G := G) (x := x) (y := y) rfl r ?_ (out _ hx).1 (out _ hy).1
    (fun z w h1 h2 h3 h4 => old z w (img z h1 h2) (img w h3 h4))
    a b ca.1 cb.1 ca.2 cb.2 t (out _ hx).2 (out _ hy).2 ?_ hz ?_
  · intro z
    by_cases h : z ∈ Set.range f
    · obtain ⟨d,rfl⟩ := h
      rw [hr]; exact M.rot_fst d
    rw [(out z h).1]
  · intro z zx zy
    obtain ⟨d,rfl⟩ := img z zx zy
    exact ht d
  · refine ok.imp (fun h => ⟨H,h,?_⟩) id
    intro z
    by_cases k : z ∈ Set.range f
    · obtain ⟨d,rfl⟩ := k
      rw [ht]; exact d.adj.reachable
    rw [(out z k).2]

end

/-- **Lemma: Facial Chord Splitting and Four-Corner Obstruction.**
    In any genus-$0$ planar map `M : PlanarMap H` with face permutation
    `φ = (dartSymmEquiv H).trans M.rot`:
    1. Distinct connected components can be joined by an added edge while preserving `IsPlanar`,
       and any nonadjacent pair of distinct corners along a single `φ`-orbit can be joined by an
       added chord splitting that facial orbit in two while preserving `IsPlanar`.
    2. Four corners `0 ≤ i₁ < i₂ < i₃ < i₄ < m` along a single `φ`-orbit of period `m` at four
       pairwise distinct source vertices `x₁, x₂, x₃, x₄` cannot carry both crossing diagonals
       `x₁ x₃` and `x₂ x₄` in `H`. -/
theorem planarMap_cycle_separation {V : Type*} [Fintype V] (H : SimpleGraph V) (M : PlanarMap H) :
    let φ := (dartSymmEquiv H).trans M.rot
    (∀ ⦃u v : V⦄, ¬ H.Reachable u v → IsPlanar (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)})) ∧
    (∀ (d : H.Dart) (i j m : ℕ),
      0 < m → (φ^[m]) d = d →
      (∀ k : ℕ, 0 < k → k < m → (φ^[k]) d ≠ d) →
      i < j → j < m →
      let u := ((φ^[i]) d).fst
      let v := ((φ^[j]) d).fst
      u ≠ v → ¬ H.Adj u v →
      IsPlanar (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)})) ∧
    (∀ (d : H.Dart) (i₁ i₂ i₃ i₄ m : ℕ),
      0 < m → (φ^[m]) d = d →
      (∀ k : ℕ, 0 < k → k < m → (φ^[k]) d ≠ d) →
      i₁ < i₂ → i₂ < i₃ → i₃ < i₄ → i₄ < m →
      let x₁ := ((φ^[i₁]) d).fst
      let x₂ := ((φ^[i₂]) d).fst
      let x₃ := ((φ^[i₃]) d).fst
      let x₄ := ((φ^[i₄]) d).fst
      ([x₁, x₂, x₃, x₄] : List V).Nodup →
      ¬ (H.Adj x₁ x₃ ∧ H.Adj x₂ x₄)) := by
  intro φ
  refine ⟨?_,?_,?_⟩
  · intro u v h
    exact insertEdge M (fun e => h (e ▸ Reachable.refl _)) (fun e => h e.reachable) (Or.inl h)
  · intro d i j m _ _ _ _ _ u v ne hn
    exact insertEdge M ne hn (Or.inr ⟨_,_,rfl,rfl,on_face φ d i j⟩)
  · intro d i j k l m _ _ hm ij jk kl lm a b c e nd edges
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true] at nd
    refine crossing M ((φ^[i]) d) ((φ^[j]) d) ((φ^[k]) d) ((φ^[l]) d)
      (ordered hm (by omega) (by omega)) (on_face φ d i k)
      (Ne.symm nd.1.1) nd.2.1.1 (Ne.symm nd.1.2.2) (Ne.symm nd.2.2.1) ?_ (Or.inr edges.1) (Or.inr edges.2)
    intro R step
    constructor
    · refine arc ij.le ?_ R step
      intro n ni nj
      exact ⟨(ordered hm ni (by omega)).symm,ordered hm (by omega) (by omega)⟩
    · refine arc kl.le ?_ R step
      intro n nk nl
      exact ⟨(ordered hm (by omega) (by omega)).symm,(ordered hm nk (by omega)).symm⟩

section
open Equiv Equiv.Perm
variable {V : Type*} [Fintype V] {H : SimpleGraph V}

private lemma face_src (M : PlanarMap H) (d : H.Dart) : (faceP M d).fst = d.snd :=
  M.rot_fst d.symm

private lemma successive (M : PlanarMap H) (d : H.Dart) : d.fst ≠ (faceP M d).fst := by
  rw [face_src]
  exact d.fst_ne_snd

private lemma three_cases {D : Type*} [Finite D] {p : Perm D} {x y : D}
    (h : p (p (p x)) = x) (hc : (cyc p) x y) : y = x ∨ y = p x ∨ y = p (p x) := by
  obtain ⟨n,rfl⟩ := SameCycle.exists_nat_pow_eq hc
  clear hc
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    rcases ih with e|e|e
    · exact Or.inr (Or.inl (congrArg p e))
    · exact Or.inr (Or.inr (congrArg p e))
    · exact Or.inl ((congrArg p e).trans h)

private lemma three_bound {D : Type*} [Finite D] (p : Perm D) (h : ∀ x, p (p (p x)) = x) :
    Nat.card D ≤ 3 * cnt (cyc p) := by
  let f : Fin 3 × Quotient (cyc p) → D := fun z => (p^[z.1.val]) z.2.out
  have sur : Function.Surjective f := by
    intro y
    let q := Quotient.mk (cyc p) y
    have hc : (cyc p) q.out y := Quotient.exact (Quotient.out_eq q)
    rcases three_cases (h _) hc with e|e|e
    · exact ⟨(0,q),e.symm⟩
    · exact ⟨(1,q),e.symm⟩
    · exact ⟨(2,q),e.symm⟩
  simpa only [Nat.card_prod,Nat.card_fin,cnt] using Nat.card_le_card_of_surjective f sur

-- The cubic period gives an upper bound on darts per face. Euler and
-- the planar edge bound force equality, without a separate orbit count.
private lemma triangle_counts (T : SphereTriangulation V) :
    numEdges T.graph + 6 = 3 * Fintype.card V ∧
      cnt (cyc (faceP T.map)) + 4 = 2 * Fintype.card V := by
  have hn := T.card_ge_four
  have hc : Nat.card T.graph.ConnectedComponent ≤ 1 := by
    let _ := Fintype.ofFinite T.graph.ConnectedComponent
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr ⟨ConnectedComponent.ind₂
      (fun x y => ConnectedComponent.eq.mpr (T.connected.preconnected x y))⟩
  have e := (euler_iff (rotation_rel T.map)).mp (map_zero T.map)
  rw [Nat.card_eq_fintype_card] at e
  have ub := biplanar_edge_bound.1 T.graph (by omega) ⟨T.map⟩
  have lb := three_bound (faceP T.map) T.facePerm_cubed
  rw [dart_card] at lb
  unfold faceP at lb ⊢
  have iso := (graph_counts (rotation_rel T.map)).2
  omega

private lemma triangle_degree (T : SphereTriangulation V)
    (he : numEdges T.graph + 6 = 3 * Fintype.card V) (x : V) : 3 ≤ deg T.graph x := by
  classical
  let S : Set V := {x}ᶜ
  have hS : Fintype.card S = Fintype.card V - 1 := by
    dsimp only [S]
    rw [Fintype.card_compl_set,@Fintype.card_unique ({x} : Set V)]
  have edges (G : SimpleGraph V) [Fintype G.edgeSet] : numEdges G = G.edgeFinset.card := by
    rw [numEdges,edgeFinset_card,Nat.card_eq_fintype_card]
  have sub : numEdges (T.graph.induce S) = T.graph.edgeFinset.card - T.graph.degree x := by
    rw [numEdges,Nat.card_eq_fintype_card,← edgeFinset_card,
      card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet]
  have hn := T.card_ge_four
  have hp := isPlanar_induce_and_deleteEdges.{_,0}.2.2.1 T.graph S ⟨T.map⟩
  have hb := biplanar_edge_bound.1 _ (by omega : 3 ≤ Fintype.card S) hp
  rw [edges] at he
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  omega

private lemma triangle_darts (T : SphereTriangulation V) (d : T.graph.Dart) :
    let p := faceP T.map
    (d.fst ≠ (p d).fst ∧ (p d).fst ≠ (p (p d)).fst ∧ d.fst ≠ (p (p d)).fst) ∧
    ¬ (cyc p) d d.symm := by
  intro p
  have eq : p (p (p d)) = d := T.facePerm_cubed d
  have h := successive T.map (p (p d))
  change (p (p d)).fst ≠ (p (p (p d))).fst at h
  rw [eq] at h
  refine ⟨⟨successive _ _,successive _ _,h.symm⟩,fun hc => ?_⟩
  rcases three_cases eq hc with e|e|e
  · exact d.symm_ne e
  · apply h
    rw [show p (p d) = _ from congrArg p e.symm,face_src]; rfl
  · apply successive T.map (p d)
    change (p d).fst = (p (p d)).fst
    rw [← e,face_src]; rfl

-- A two-dart face would fix each end of the edge in its rotation.
-- Then the whole connected graph consists of these two vertices.
private lemma no_two (M : PlanarMap H) (hc : H.Connected) (hn : 4 ≤ Fintype.card V)
    (d : H.Dart) : faceP M (faceP M d) ≠ d := by
  classical
  intro h
  have e : faceP M d = d.symm := Dart.ext _ _ (Prod.ext (face_src M d)
    ((face_src M (faceP M d)).symm.trans (congrArg (fun z : H.Dart => z.fst) h)))
  rw [e] at h
  have fix : M.rot d = d := by
    change M.rot d.symm.symm = d at h
    rwa [d.symm_symm] at h
  have only (z : H.Dart) (hz : M.rot z = z) (v : V) (hv : H.Adj z.fst v) : z.snd = v := by
    let w : H.Dart := ⟨(z.fst,v),hv⟩
    have eq := (M.rot_single_cycle z w rfl).eq_of_left hz
    exact congrArg (fun t : H.Dart => t.snd) eq
  let S : Finset V := {d.fst,d.snd}
  have step {a b : V} (ab : H.Adj a b) (ha : a ∈ S) : b ∈ S := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
    rcases ha with rfl|rfl
    · exact Or.inr (only d fix b ab).symm
    · exact Or.inl (only d.symm e b ab).symm
  have walk {a b : V} (w : H.Walk a b) : a ∈ S → b ∈ S := by
    induction w with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (step hab ha)
  have all : Finset.univ ⊆ S := by
    intro v _
    exact walk (hc.preconnected d.fst v).some (by simp [S])
  have count := Finset.card_le_card all
  rw [Finset.card_univ,show S.card = 2 by simp [S,d.fst_ne_snd]] at count
  omega

-- In a maximal planar graph both candidate diagonals are present (or
-- their endpoints coincide). Apply separation to consecutive corners.
private lemma third_source (M : PlanarMap H) (hc : H.Connected) (hn : 4 ≤ Fintype.card V)
    (cl : ∀ x y : H.Dart, (cyc (faceP M)) x y → x.fst = y.fst ∨ H.Adj x.fst y.fst)
    (a : H.Dart) : (faceP M (faceP M (faceP M a))).fst = a.fst := by
  let p := faceP M
  let b := p a
  let c := p b
  let d := p c
  have ac : (cyc p) a c := (cyc p).trans' (stepC p a) (stepC p b)
  have bd : (cyc p) b d := (cyc p).trans' (stepC p b) (stepC p c)
  have ba : b.fst ≠ a.fst := (successive M a).symm
  have bc : b.fst ≠ c.fst := successive M b
  have dc : d.fst ≠ c.fst := (successive M c).symm
  by_contra da
  refine crossing M a b c d (no_two M hc hn a).symm ac ba bc da dc ?_ (cl _ _ ac) (cl _ _ bd)
  intro R st
  have diff (x y : H.Dart) (h : x.fst ≠ y.fst) : x ≠ y :=
    fun e => h (congrArg (fun z : H.Dart => z.fst) e)
  exact ⟨st a (diff b a ba) (diff b c bc),st c (diff d a da) (diff d c dc)⟩

private lemma complete_map (H : SimpleGraph V) (hn : 4 ≤ Fintype.card V) (hp : IsPlanar H) :
    ∃ T : SphereTriangulation V, H ≤ T.graph := by
  classical
  obtain ⟨G,hg,mg⟩ := (Set.toFinite {G : SimpleGraph V | IsPlanar G}).exists_le_maximal
    (show H ∈ {G : SimpleGraph V | IsPlanar G} from hp)
  obtain ⟨M⟩ := (show IsPlanar G from mg.1)
  have add (u v : V) (ne : u ≠ v) (h : IsPlanar (G ⊔ fromEdgeSet {s(u,v)})) : G.Adj u v :=
    mg.2 h le_sup_left (show (G ⊔ fromEdgeSet {s(u,v)}).Adj u v from
      Or.inr ((fromEdgeSet_adj _).mpr ⟨rfl,ne⟩))
  have hc : G.Connected := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    constructor
    intro u v
    by_contra h
    have ne : u ≠ v := by rintro rfl; exact h (Reachable.refl _)
    exact h (add u v ne ((planarMap_cycle_separation G M).1 h)).reachable
  have cl (x y : G.Dart) (h : (cyc (faceP M)) x y) : x.fst = y.fst ∨ G.Adj x.fst y.fst := by
    refine or_iff_not_imp_left.mpr fun ne => ?_
    by_contra ha
    exact ha (add _ _ ne (insertEdge M ne ha (Or.inr ⟨x,y,rfl,rfl,h⟩)))
  have src := third_source M hc hn cl
  refine ⟨⟨hn,G,hc,M,?_⟩,hg⟩
  intro d
  let p := faceP M
  change p (p (p d)) = d
  apply Dart.ext
  apply Prod.ext (src d)
  exact (face_src M (p (p (p d)))).symm.trans ((src (p d)).trans (face_src M d))

end

/-- **Lemma: Sphere Triangulation Invariants and Completion.**
    1. Every `SphereTriangulation V` (`|V| ≥ 4`) has `3|V| - 6` edges, `2|V| - 4` faces, minimum
       degree at least `3`, three distinct vertices per facial triangle, and distinct facial orbits
       on the two darts of every edge.
    2. Every finite simple planar graph `H` on `|V| ≥ 4` extends on the same vertex set `V` to a
       `SphereTriangulation V` with `H ≤ T.graph`. -/
theorem exists_sphereTriangulation_completion {V : Type*} [Fintype V] :
    (∀ T : SphereTriangulation V,
      let φ : Equiv.Perm T.graph.Dart := (dartSymmEquiv T.graph).trans T.map.rot
      numEdges T.graph + 6 = 3 * Fintype.card V ∧
      Nat.card (Quotient (FaceSetoid T.graph φ)) + 4 = 2 * Fintype.card V ∧
      (∀ v : V, 3 ≤ deg T.graph v) ∧
      (∀ d : T.graph.Dart, d.fst ≠ (φ d).fst ∧ (φ d).fst ≠ (φ (φ d)).fst ∧ d.fst ≠ (φ (φ d)).fst) ∧
      (∀ d : T.graph.Dart, ¬ φ.SameCycle d d.symm)) ∧
    (∀ (H : SimpleGraph V), 4 ≤ Fintype.card V → IsPlanar H →
      ∃ T : SphereTriangulation V, H ≤ T.graph) := by
  refine ⟨?_,complete_map⟩
  intro T φ
  obtain ⟨he,hf⟩ := triangle_counts T
  exact ⟨he,hf,triangle_degree T he,fun d => (triangle_darts T d).1,
    fun d => (triangle_darts T d).2⟩

end EarthMoon
