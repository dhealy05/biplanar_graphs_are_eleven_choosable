import EarthMoon.Local.UnitConnections
import EarthMoon.Local.LowerNeighbor
import EarthMoon.Polynomial.LoadedMin
import EarthMoon.Polynomial.Master
import EarthMoon.Polynomial.CappedRing
import EarthMoon.Polynomial.Merging
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Double-Neighborhood Links, Clique Bounds, and Local Load-Two Matchings

Main declarations:
- `EarthMoon.double_neighborhood_link_bounds`
- `EarthMoon.matched_unit_pair_path_endpoints_zero`
- `EarthMoon.unit_double_neighbors_clique_le_three`
- `EarthMoon.charged_edge_estimate_and_side_rigidity`
- `EarthMoon.local_min_load_two_double_matching`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable


section
open MvPolynomial
variable {A B : Type*} [Fintype A] [Fintype B]

private noncomputable def orientation (G : SimpleGraph A) : EdgeOrientation G := by
  have h (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y),he⟩,rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

private lemma signProd {E R : Type*} [Fintype E] [CommRing R]
    (f g : E → R) (h : ∀ e, f e = g e ∨ f e = -g e) :
    (∏ e, f e) = ∏ e, g e ∨ (∏ e, f e) = -(∏ e, g e) := by
  classical
  induction (Finset.univ : Finset E) using Finset.induction_on with
  | empty => simp
  | @insert e t he ih =>
    rw [Finset.prod_insert he, Finset.prod_insert he]
    rcases h e with h' | h' <;> rcases ih with ih | ih <;> simp [h', ih]

-- Adding a vertex at exponent zero shifts each neighboring exponent by one.
private lemma extendRow {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ↪g H) (x : B) (hx : x ∉ Set.range f)
    (full : ∀ y, y ≠ x → y ∈ Set.range f)
    (ω : EdgeOrientation G) (η : EdgeOrientation H)
    (t : A →₀ ℕ) (ht : (graphPolynomial G ω).coeff t ≠ 0) :
    ∃ u : B →₀ ℕ, (graphPolynomial H η).coeff u ≠ 0 ∧ u x = 0 ∧
      ∀ a, u (f a) = t a + if H.Adj x (f a) then 1 else 0 := by
  classical
  let S := {a : A // H.Adj x (f a)}
  let j : S → H.edgeSet := fun a => ⟨s(f a.val, x), a.property.symm⟩
  let e : G.edgeSet ⊕ S → H.edgeSet := Sum.elim f.mapEdgeSet j
  have en (a : G.edgeSet) : x ∉ (f.mapEdgeSet a).val := by
    rcases a with ⟨a,h⟩
    induction a using Sym2.ind with
    | _ y z =>
      change x ∉ s(f y,f z)
      rintro h'
      rcases Sym2.mem_iff.mp h' with h'|h'
      · exact hx ⟨y,h'.symm⟩
      · exact hx ⟨z,h'.symm⟩
  have ej (a : S) : x ∈ (j a).val := Sym2.mem_mk_right _ _
  have bij : Function.Bijective e := by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (f.mapEdgeSet.injective h)
      · exact (en a ((show f.mapEdgeSet a = j b from h).symm ▸ ej b)).elim
      · exact (en b ((show j a = f.mapEdgeSet b from h) ▸ ej a)).elim
      · have eq : s(f a.val,x) = s(f b.val,x) := congrArg Subtype.val h
        exact congrArg Sum.inr (Subtype.ext (f.injective (by rcases Sym2.eq_iff.mp eq with h|h; exact h.1; exact h.1.trans h.2)))
    · rintro ⟨p,h⟩
      induction p using Sym2.ind with
      | _ y z =>
        change H.Adj y z at h
        by_cases hy : y = x
        · subst y
          obtain ⟨a,rfl⟩ := full z h.ne'
          exact ⟨.inr ⟨a,h⟩,Subtype.ext Sym2.eq_swap⟩
        obtain ⟨a,rfl⟩ := full y hy
        by_cases hz : z = x
        · subst z
          exact ⟨.inr ⟨a,h.symm⟩,rfl⟩
        obtain ⟨b,rfl⟩ := full z hz
        exact ⟨.inl ⟨s(a,b),f.map_rel_iff.mp h⟩,rfl⟩
  let k : MvPolynomial B ℚ →ₐ[ℚ] MvPolynomial A ℚ := killCompl f.injective
  have kf (a : A) : k (X (f a)) = X a := by
    rw [← rename_X f a, killCompl_rename_app]
  have kx : k (X x) = 0 := by simp only [k, killCompl, aeval_X, dite_eq_right hx]
  let p (d : H.edgeSet) := k (X (η.chooseDart d).fst - X (η.chooseDart d).snd)
  let q : G.edgeSet ⊕ S → MvPolynomial A ℚ :=
    Sum.elim (fun a => X (ω.chooseDart a).fst - X (ω.chooseDart a).snd) (fun a => X a.val)
  have cmp (d : H.edgeSet) (a b : B) (hd : d.val = s(a,b)) :
      p d = k (X a) - k (X b) ∨ p d = -(k (X a) - k (X b)) := by
    rcases Sym2.eq_iff.mp ((η.edge_eq d).trans hd) with ⟨h,l⟩|⟨h,l⟩ <;>
      simp [p,h,l,neg_sub]
  have signs := signProd (fun a => p (e a)) q (by
    rintro (d | d)
    · have eq := cmp (f.mapEdgeSet d) (f (ω.chooseDart d).fst) (f (ω.chooseDart d).snd)
        (congrArg (Sym2.map f) (ω.edge_eq d).symm)
      rw [kf,kf] at eq
      exact eq
    · have eq := cmp (j d) (f d.val) x rfl
      rw [kf,kx,sub_zero] at eq
      exact eq)
  let l : A →₀ ℕ := ∑ a : S, Finsupp.single a.val 1
  have prod : (∏ a, q a) = monomial l 1 * graphPolynomial G ω := by
    rw [Fintype.prod_sum_type, mul_comm]
    congr 1
    change (∏ a : S, (X a.val : MvPolynomial A ℚ)) = _
    unfold l
    induction (Finset.univ : Finset S) using Finset.induction_on with
    | empty => simp
    | @insert a s h ih =>
      rw [Finset.prod_insert h, Finset.sum_insert h, ih, X, monomial_mul_monomial, one_mul]
  have kp : (∏ a, p (e a)) = k (graphPolynomial H η) := by
    rw [Fintype.prod_equiv (Equiv.ofBijective e bij) (fun a => p (e a)) p (fun _ => rfl)]
    simp only [graphPolynomial, map_prod, p]
  rw [prod, kp] at signs
  refine ⟨(l + t).mapDomain f, ?_, Finsupp.mapDomain_of_notMem_range _ _ hx, ?_⟩
  · rw [← coeff_killCompl f.injective]
    rcases signs with h|h <;> simp [k] at h <;> simp [h,coeff_monomial_mul,ht]
  · intro a
    rw [Finsupp.mapDomain_apply_of_injective f.injective, add_apply, add_comm]
    congr 1
    unfold l
    rw [sum_apply]
    split
    next h =>
      rw [Finset.sum_eq_single (⟨a,h⟩ : S)]
      · simp
      · intro b _ hb
        exact Finsupp.single_eq_of_ne (fun he => hb (Subtype.ext he.symm))
      · simp
    next h =>
      apply Finset.sum_eq_zero
      intro b _
      exact Finsupp.single_eq_of_ne (fun he => h (he.symm ▸ b.property))

end


section
variable {V : Type*} [Fintype V] {D : SimpleGraph V}

private lemma cardN (G : SimpleGraph V) (s : Finset V) (x : V) :
    (s.filter (G.Adj x)).card = degIn G s x := by
  classical
  let e : {u : V // u ∈ s.filter (G.Adj x)} ≃ {u : V // u ∈ s ∧ G.Adj x u} :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_filter)
  rw [degIn, ← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

private lemma degAll (G : SimpleGraph V) (x : V) :
    (Finset.univ.filter (G.Adj x)).card = deg G x := by
  classical
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

omit [Fintype V] in
private lemma degSet (G : SimpleGraph V) (s : Finset V) (x : {v // v ∈ s}) :
    deg (G.induce (s : Set V)) x = (s.filter (G.Adj x.val)).card := by
  classical
  let e : (G.induce (s : Set V)).neighborSet x ≃ {u : V // u ∈ s.filter (G.Adj x.val)} :=
    { toFun := fun y => ⟨y.val.val,Finset.mem_filter.mpr ⟨y.val.property,y.property⟩⟩
      invFun := fun y => ⟨⟨y.val,(Finset.mem_filter.mp y.property).1⟩,
          (Finset.mem_filter.mp y.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [deg, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma hand (G : SimpleGraph V) :
    ∑ u, deg G u = 2 * numEdges G := by
  classical
  simp only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    ← edgeFinset_card, sum_degrees_eq_twice_card_edges]

private lemma doubleEdges (G : SimpleGraph V) (s : Finset V) :
    2 * inducedEdges G s = ∑ v ∈ s, (s.filter (G.Adj v)).card := by
  classical
  change 2 * numEdges (G.induce (s : Set V)) = _
  rw [← hand,
    Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl (fun x _ => degSet G s x)

private lemma addEdges [DecidableEq V] (G : SimpleGraph V) (s : Finset V) (x : V) (hx : x ∉ s) :
    inducedEdges G (insert x s) = inducedEdges G s + (s.filter (G.Adj x)).card := by
  classical
  have e := doubleEdges G (insert x s)
  rw [Finset.sum_insert hx, Finset.filter_insert, ite_eq_right (G.loopless.irrefl x)] at e
  have hs : ∑ v ∈ s, ((insert x s).filter (G.Adj v)).card =
      2 * inducedEdges G s + (s.filter (G.Adj x)).card := by
    rw [doubleEdges, Finset.card_filter (G.Adj x), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.filter_insert]
    by_cases h : G.Adj v x
    · rw [ite_eq_left h, ite_eq_left h.symm, Finset.card_insert_of_notMem (by simp [hx])]
    · rw [ite_eq_right h, ite_eq_right (mt Adj.symm h),add_zero]
  omega

private lemma hPot {M : LoadedMinFailure D} (R : ProperChargedRestriction M) :
    R.H = R.piPot Finset.univ := by
  classical
  have hn : Fintype.card R.FVert = R.fVerts.card := Fintype.card_coe _
  have h := hand R.F
  have he := doubleEdges R.F Finset.univ
  simp_rw [degAll] at he
  have hi : inducedEdges R.F Finset.univ = numEdges R.F := by omega
  have hh : ∑ u, (deg R.F u : ℤ) = 2 * (numEdges R.F : ℤ) := by exact_mod_cast h
  simp only [ProperChargedRestriction.piPot, ProperChargedRestriction.H,
    ProperChargedRestriction.cDemand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, hi, hh]
  omega

private lemma bounds (M : LoadedMinFailure D) :
    9 ≤ M.verts.card ∧ M.excess ≤ 11 ∧
    ∀ v : M.Vert, 1 ≤ M.demand v ∧ M.load v ≤ 5 := by
  obtain ⟨h,_,k,l,_⟩ := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  exact ⟨h,k,fun v => ⟨(l v).1,(l v).2.2⟩⟩
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma singletonNoPay (G : SimpleGraph V) (c : V → ℤ)
    (hc : ∀ v, 1 ≤ c v) (U : Finset V) (hp : PaysDemands G U c) : 2 ≤ U.card := by
  classical
  by_contra! h
  have : Subsingleton {a // a ∈ U} :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_coe]; omega)
  let H := G.induce (U : Set V)
  have : IsEmpty H.edgeSet := ⟨fun e => (orientation H |>.chooseDart e).adj.ne
    (Subsingleton.elim _ _)⟩
  obtain ⟨u,hu⟩ := hp.1
  obtain ⟨t,ht,he⟩ := hp.2 (orientation H)
  have hpol : graphPolynomial H (orientation H) = 1 := by
    unfold graphPolynomial
    exact Fintype.prod_empty _
  change (graphPolynomial H (orientation H)).coeff t ≠ 0 at ht
  rw [hpol, MvPolynomial.coeff_one] at ht
  split at ht
  · subst t
    have := he ⟨u,hu⟩
    simp at this
    have := hc u
    omega
  · contradiction

private lemma noPayLarge (x r s : M.Vert) (hx : M.IsUnitVert x)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hr : M.Y.Adj x r) (hs : M.Y.Adj x s)
    (F : Finset M.Vert) (off : ∀ v ∈ F, v ≠ x ∧ v ≠ r ∧ v ≠ s)
    (c : {v // v ∈ F} → ℤ)
    (he : ∀ v, c v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0)) :
    ∀ U, 2 ≤ U.card → ¬ PaysDemands (M.Y.induce (F : Set M.Vert)) U c := by
  classical
  intro U hsiz hp
  let g : {v // v ∈ F} ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
  let T := insert x (U.map g)
  have hout (a) (h : a ∈ U.map g) : a ≠ x ∧ a ≠ r ∧ a ≠ s := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp h
    exact off _ v.property
  have hT : 3 ≤ T.card := by
    rw [show T = insert x (U.map g) from rfl, Finset.card_insert_of_notMem
      (fun h => (hout _ h).1 rfl), Finset.card_map]
    omega
  let i : {v // v ∈ T} := ⟨x,Finset.mem_insert_self ..⟩
  have row : HasShortRow M.Y T i 1 M.demand := by
    intro η
    let G := (M.Y.induce (F : Set M.Vert)).induce (U : Set _)
    let f : G ↪g M.Y.induce (T : Set M.Vert) :=
      { toFun := fun v => ⟨v.val.val,Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨v.val,v.property,rfl⟩)⟩
        inj' := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : {v // v ∈ T} => a.val) h))
        map_rel_iff' := Iff.rfl }
    have om : i ∉ Set.range f := by
      rintro ⟨v,h⟩
      exact (off _ v.val.property).1 (congrArg Subtype.val h)
    have full (v) (h : v ≠ i) : v ∈ Set.range f := by
      have h' := (Finset.mem_insert.mp v.property).resolve_left (fun e => h (Subtype.ext e))
      obtain ⟨w,hw,e⟩ := Finset.mem_map.mp h'
      exact ⟨⟨w,hw⟩,Subtype.ext e⟩
    obtain ⟨t,ht,hle⟩ := hp.2 (orientation G)
    obtain ⟨u,hu,hz,hl⟩ := extendRow f i om full _ η t ht
    refine ⟨u,hu,?_,?_⟩
    · change (u i : ℤ) = M.demand x - _
      rw [hz, show M.demand x = 1 from hx]
      simp
    · intro v hv
      obtain ⟨w,rfl⟩ := full v hv
      rw [hl]
      have hh := hle w
      rw [he] at hh
      change M.demand w.val.val ≤ ((t w + if M.Y.Adj x w.val.val then 1 else 0 : ℕ) : ℤ)
      split <;> split at hh <;> first | contradiction | omega
  have cl := (short_clique_boundary M).1 T i (by omega) row |>.2.1 hT
  apply hn
  apply cl (x := r) (y := s) _ _ hrs
  · exact ⟨fun h => (hout r ((Finset.mem_insert.mp h).resolve_left hr.ne')).2.1 rfl,hr⟩
  · exact ⟨fun h => (hout s ((Finset.mem_insert.mp h).resolve_left hs.ne')).2.2 rfl,hs⟩
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma potInsert (x : M.Vert) (F : Finset M.Vert) (hx : x ∉ F) :
    M.potential (insert x F) = M.potential F + 4 + M.demand x -
      (F.filter (M.Y.Adj x)).card := by
  classical
  unfold LoadedMinFailure.potential
  rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx, addEdges M.Y F x hx]
  omega

private lemma potRestriction (R : ProperChargedRestriction M) (x : M.Vert)
    (he : ∀ v : R.FVert, R.cDemand v = M.demand v.val -
      (if M.Y.Adj x v.val then 1 else 0)) :
    R.H = M.potential R.fVerts - (R.fVerts.filter (M.Y.Adj x)).card := by
  classical
  have hh : ∑ v : R.FVert, (deg R.F v : ℤ) = 2 * (numEdges R.F : ℤ) := by
    exact_mod_cast hand R.F
  have hn : Fintype.card R.FVert = R.fVerts.card := Fintype.card_coe _
  have heq : (∑ v : R.FVert, R.cDemand v) =
      (∑ w ∈ R.fVerts, M.demand w) - ((R.fVerts.filter (M.Y.Adj x)).card : ℤ) := by
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr 1 <;> symm <;> apply Finset.sum_subtype <;> exact fun _ => Iff.rfl
  simp only [ProperChargedRestriction.cDemand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, hh] at heq
  unfold ProperChargedRestriction.H LoadedMinFailure.potential
  change _ = 4 * _ + _ - (numEdges R.F : ℤ) - _
  omega

private lemma outsideDegree (F B : Finset M.Vert) (hc : ∀ w, w ∈ F ↔ w ∉ B)
    (v : {v // v ∈ F}) :
    deg (M.Y.induce (F : Set M.Vert)) v + (B.filter (M.Y.Adj v.val)).card = deg M.Y v.val := by
  classical
  rw [degSet, ← degAll]
  have hu : F ∪ B = Finset.univ := by ext; simp [hc]; tauto
  have hd : Disjoint F B := Finset.disjoint_left.mpr (fun a h => (hc a).mp h)
  rw [← hu, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]

private lemma deletePair (x r s : M.Vert) (hx : M.IsIsolatedUnit x)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) :
    ∃ R : ProperChargedRestriction M,
      (∀ v, v ∈ R.fVerts ↔ v ≠ x ∧ v ≠ r ∧ v ≠ s) ∧
      (∀ v : R.FVert, R.charge v = M.load v.val +
         (if M.Y.Adj r v.val then 1 else 0) + (if M.Y.Adj s v.val then 1 else 0)) ∧
      (∀ v : R.FVert, R.cDemand v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0)) ∧
      R.H = M.excess + 7 - (M.load r : ℤ) - (M.load s : ℤ) ∧
      12 ≤ R.H ∧ 6 ≤ R.fVerts.card ∧ (∀ v : R.FVert, R.charge v ≤ 7) := by
  classical
  let B : Finset M.Vert := {r,s}
  let F : Finset M.Vert := Finset.univ \ insert x B
  have mem (v) : v ∈ F ↔ v ≠ x ∧ v ≠ r ∧ v ≠ s := by simp [F,B,not_or]
  have hB : B.card = 2 := by simp [B,hrs]
  have hxb : x ∉ B := by simp [B,hr.ne,hs.ne]
  have cf : F.card + 3 = M.verts.card := by
    have eq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert x B))
    rwa [Finset.card_insert_of_notMem hxb, hB, Finset.card_univ, Fintype.card_coe] at eq
  let q (v : {w // w ∈ F}) := M.load v.val +
         (if M.Y.Adj r v.val then 1 else 0) + (if M.Y.Adj s v.val then 1 else 0)
  let G := M.Y.induce (F : Set M.Vert)
  let c (v : {w // w ∈ F}) := (deg G v : ℤ) + q v - 10
  have hq (v) : q v ≤ 7 := by
    have := ((bounds M).2.2 v.val).2
    unfold q
    split <;> split <;> omega
  have eq (v : {w // w ∈ F}) :
      deg G v + q v + (if M.Y.Adj x v.val then 1 else 0) =
        deg M.Y v.val + M.load v.val := by
    have h := outsideDegree M F (insert x B) (by simp [F]) v
    rw [Finset.card_filter, Finset.sum_insert hxb, show B = {r,s} from rfl,
      Finset.sum_pair hrs, adj_comm (u := v.val) (v := x),
      adj_comm (u := v.val) (v := r), adj_comm (u := v.val) (v := s)] at h
    unfold G q
    omega
  have he (v) : c v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0) := by
    have h := eq v
    unfold c LoadedMinFailure.demand
    split <;> split at h <;> first | contradiction | omega
  have pos (v) : 1 ≤ c v := by
    rw [he]
    have hp := ((bounds M).2.2 v.val).1
    split
    next h =>
      have : M.demand v.val ≠ 1 := fun hv => hx.2 _ hv h
      omega
    next => omega
  let R : ProperChargedRestriction M :=
    { fVerts := F
      proper := by omega
      charge := q
      charge_le_ten := fun v => le_trans (hq v) (by decide)
      charge_le_deg_loss := by
        intro v
        have := M.load_le_deg_loss v.val
        change M.load v.val + deg M.Y v.val ≤ _ at this
        change q v + deg G v ≤ _
        have := eq v
        omega
      pos_demands := pos
      nonpaying := fun U hp => noPayLarge M x r s hx.1 hrs hn hr hs F (fun v h => (mem v).mp h)
        c he U (singletonNoPay _ c pos _ hp) hp }
  refine ⟨R,mem,fun _ => rfl,he,?_,?_,?_,hq⟩
  · have hp := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
    have h := hp.2.2.2.2.2.2.2 B
    have hb : inducedEdges M.Y B = 0 := by
      have := doubleEdges M.Y B
      unfold B at *
      simp [Finset.card_filter,-Finset.sum_boole,hrs,hn,mt Adj.symm hn] at this
      omega
    have hF : Finset.univ \ B = insert x F := by
      ext v
      by_cases h : v = x
      · simp [h,hxb]
      · simp [F,h]
    rw [hb,hB,hF,potInsert _ _ _ (by simp [F]),show M.demand x = 1 from hx.1,
      show B = {r,s} from rfl,Finset.sum_pair hrs] at h
    rw [potRestriction M R x he]
    change M.potential F - ((F.filter (M.Y.Adj x)).card : ℤ) = _
    omega
  · rw [hPot]
    apply ((master_charged_restriction_floor M).2 R).2.1 _ |>.2.2.1
    rw [Finset.card_univ, Fintype.card_coe]
    change 3 ≤ F.card
    have := (bounds M).1
    omega
  · change 6 ≤ F.card
    have := (bounds M).1
    omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma smallClique (K : Finset M.Vert) (h : M.Y.IsClique (K : Set M.Vert)) :
    K.card ≤ 8 := by
  classical
  let f : M.Vert ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map (f := f)]
  apply not_isBiplanar_completeGraph_nine.2.2 D M.isBiplanar_D
  intro a ha b hb ne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
  exact h hu hv (fun e => ne (congrArg f e))

private lemma closedNotClique (x : M.Vert) (hx : M.IsUnitVert x)
    (hmin : ∀ v : M.Vert, M.Y.Adj x v → M.load x ≤ M.load v)
    (K : Finset M.Vert) (hk : ∀ v, v ∈ K ↔ v = x ∨ M.Y.Adj x v)
    (hc : M.Y.IsClique (K : Set M.Vert)) : False := by
  classical
  have ha : K = insert x (Finset.univ.filter (M.Y.Adj x)) := by ext; simp [hk]
  have hs : K.card + M.load x = 12 := by
    rw [ha,Finset.card_insert_of_notMem (by simp),degAll]
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hx
    omega
  have h8 := smallClique M K hc
  have h7 := ((bounds M).2.2 x).2
  have hl : K.card * M.load x ≤ ∑ v ∈ K, M.load v := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro v hv
    rcases (hk v).mp hv with h|h
    · rw [h]
    · exact hmin _ h
  have eq : 2 * inducedEdges M.Y K = K.card * (K.card - 1) := by
    rw [doubleEdges, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl ?_
    intro v hv
    have he : K.filter (M.Y.Adj v) = K.erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.2.ne',h.1⟩,fun h => ⟨h.2,hc hv h.2 h.1.symm⟩⟩
    rw [he,Finset.card_erase_of_mem hv]
  have hb := M.subset_budget K
  change inducedEdges M.Y K + (∑ v ∈ K, M.load v) ≤ 6 * K.card + excessCapK K.card at hb
  unfold excessCapK at hb
  rcases (show K.card = 7 ∨ K.card = 8 by omega) with e|e <;>
    rw [e] at eq hl <;> omega

private lemma commonComplete (x j r k : M.Vert) (hx : M.IsUnitVert x)
    (hj : M.IsDoubleVert j) (hr : M.IsDoubleVert r) (hk : M.IsDoubleVert k)
    (hxj : M.Y.Adj x j) (hxr : M.Y.Adj x r) (hxk : M.Y.Adj x k)
    (hjr : M.Y.Adj j r) (hjk : M.Y.Adj j k) (hrk : M.Y.Adj r k)
    (a b : M.Vert) (ha : M.Y.Adj x a) (hb : M.Y.Adj x b)
    (hja : M.Y.Adj j a) (hjb : M.Y.Adj j b) (hne : a ≠ b) : M.Y.Adj a b := by
  by_contra hn
  have h := (master_nonedge_merger_suppression M x j a b ∅ hx hj hxj hne hn
    ha hb hja hjb (by simp) (by simp)).2.2.1
  have e : r = a ∨ r = b := by
    by_contra! h'
    exact h _ h'.1 h'.2 hr ⟨hxr,hjr⟩
  have e' : k = a ∨ k = b := by
    by_contra! h'
    exact h _ h'.1 h'.2 hk ⟨hxk,hjk⟩
  rcases e with rfl|rfl <;> rcases e' with e'|e' <;> subst_vars <;>
    first | exact hn hrk | exact hn hrk.symm | exact hrk.ne rfl


private lemma triangleHigh (x j r k : M.Vert) (hx : M.IsIsolatedUnit x)
    (hg : 2 ≤ M.load x) (hmin : ∀ v : M.Vert, M.Y.Adj x v → M.load x ≤ M.load v)
    (hj : M.IsDoubleVert j) (hr : M.IsDoubleVert r) (hk : M.IsDoubleVert k)
    (hxj : M.Y.Adj x j) (hxr : M.Y.Adj x r) (hxk : M.Y.Adj x k)
    (hjr : M.Y.Adj j r) (hjk : M.Y.Adj j k) (hrk : M.Y.Adj r k) : False := by
  classical
  let N := Finset.univ.filter (M.Y.Adj x)
  let p (v : M.Vert) := v = j ∨ M.Y.Adj j v
  let A := N.filter p
  let B := N.filter (fun v => ¬ p v)
  have mem (v) : v ∈ A ↔ M.Y.Adj x v ∧ p v := by simp [A,N]
  have miss (v) : v ∈ B ↔ M.Y.Adj x v ∧ v ≠ j ∧ ¬ M.Y.Adj j v := by simp [B,N,p,not_or]
  have cl : M.Y.IsClique (A : Set M.Vert) := by
    intro a ha b hb hne
    obtain ⟨ha,rfl|hja⟩ := (mem _).mp ha
    · exact ((mem _).mp hb).2.resolve_left hne.symm
    obtain ⟨hb,rfl|hjb⟩ := (mem _).mp hb
    · exact hja.symm
    exact commonComplete M x j r k hx.1 hj hr hk hxj hxr hxk hjr hjk hrk a b ha hb hja hjb hne
  have cl' : M.Y.IsClique (↑(insert x A : Finset M.Vert) : Set M.Vert) := by
    rw [Finset.coe_insert]
    exact cl.insert fun v hv _ => ((mem _).mp hv).1
  have ha := smallClique M _ cl'
  rw [Finset.card_insert_of_notMem (by simp [mem])] at ha
  have n : N.card + M.load x = 11 := by
    have e := hx.1
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at e
    unfold N
    rw [degAll]
    omega
  have ab : A.card + B.card = N.card := Finset.card_filter_add_card_filter_not p
  have bn : B.Nonempty := by
    by_contra h
    have hn : N = A := by
      ext v
      simp only [A,Finset.mem_filter]
      exact ⟨fun hv => ⟨hv,by
        by_contra neg
        exact h ⟨v,Finset.mem_filter.mpr ⟨hv,neg⟩⟩⟩,And.left⟩
    apply closedNotClique M x hx.1 hmin _ _ cl'
    intro v
    rw [← hn]
    simp [N]
  have sep (t) (ht : t ∈ B) (a) (hxa : M.Y.Adj x a) (ha : M.IsDoubleVert a)
      (hja : M.Y.Adj j a) : ¬ M.Y.Adj a t := by
    obtain ⟨htx,htj,hnt⟩ := (miss t).mp ht
    intro hat
    have h := (master_nonedge_merger_suppression M x a j t ∅ hx.1 ha hxa htj.symm hnt
      hxj htx hja.symm hat (by simp) (by simp)).2.1
    have := hmin _ hxj
    have := (bounds M).2.1
    omega
  obtain ⟨t,ht⟩ := bn
  obtain ⟨hxt,htj,hjt⟩ := (miss t).mp ht
  have hrt := sep t ht r hxr hr hjr
  have hkt := sep t ht k hxk hk hjk
  have htr : t ≠ r := by rintro rfl; contradiction
  have htk : t ≠ k := by rintro rfl; contradiction
  obtain ⟨R,hm,hq,hd,he,hl,hs,h7⟩ := deletePair M x r t hx htr.symm hrt hxr hxt
  let u : R.FVert := ⟨j,(hm _).mpr ⟨hxj.ne',hjr.ne,htj.symm⟩⟩
  let v : R.FVert := ⟨k,(hm _).mpr ⟨hxk.ne',hrk.ne',htk.symm⟩⟩
  have hu : R.IsCUnit u := by
    rw [ProperChargedRestriction.IsCUnit,hd]
    change M.demand j - (if M.Y.Adj x j then 1 else 0) = 1
    rw [ite_eq_left hxj,show M.demand j = 2 from hj]
    decide
  have hv : R.IsCUnit v := by
    rw [ProperChargedRestriction.IsCUnit,hd]
    change M.demand k - (if M.Y.Adj x k then 1 else 0) = 1
    rw [ite_eq_left hxk,show M.demand k = 2 from hk]
    decide
  have hqu : 3 ≤ R.charge u := by
    rw [hq]
    have := hmin _ hxj
    simp only [u, hjr.symm, ↓reduceIte]
    omega
  have hqv : 3 ≤ R.charge v := by
    rw [hq]
    have := hmin _ hxk
    simp only [v, hrk, ↓reduceIte]
    omega
  have hpr := hmin _ hxr
  have hpt := hmin _ hxt
  have hh := (bounds M).2.1
  have hhi : R.H ≤ 14 := by omega
  have bb : B.card ≤ 1 := by
    have un (w) (hw : w ∈ B) : w = t := by
      by_contra hne
      obtain ⟨hxw,hwj,hjw⟩ := (miss w).mp hw
      have hwr : w ≠ r := by rintro rfl; contradiction
      have hwk : w ≠ k := by rintro rfl; contradiction
      let z : R.FVert := ⟨w,(hm _).mpr ⟨hxw.ne',hwr,hne⟩⟩
      have h := ((master_short_token_and_clique_release M).2.2.2 R hhi h7 u v hu hv hjk).2
        ⟨z,fun e => hwj (congrArg Subtype.val e), fun e => hwk (congrArg Subtype.val e),
          hjw,sep w hw k hxk hk hjk⟩
      omega
    exact Finset.card_le_one.mpr fun a ha b hb => (un a ha).trans (un b hb).symm
  have high : 3 ≤ M.load x := by omega
  have tight : R.H = 12 := by omega
  have special : R.fVerts.card = 8 ∧ R.F.IsClique (Set.univ : Set R.FVert) ∧
      ∀ w : R.FVert, R.IsCUnit w := by
    by_contra h
    have := ((master_short_token_and_clique_release M).2.2.1 R (by omega) tight).1
      h u v hu hv hjk
    omega
  let T := R.fVerts.filter (fun w => ¬ M.Y.Adj x w)
  have tl : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hne
    obtain ⟨ha,hxa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hxb⟩ := Finset.mem_filter.mp hb
    have old (w : M.Vert) (hw : w ∈ R.fVerts) (hn : ¬ M.Y.Adj x w) : M.IsUnitVert w := by
      have eq := special.2.2 ⟨w,hw⟩
      rw [ProperChargedRestriction.IsCUnit,hd] at eq
      simpa [LoadedMinFailure.IsUnitVert,hn] using eq
    have all (w : M.Vert) (hw : w ∈ R.fVerts) (hn : ¬ M.Y.Adj x w) : M.Y.Adj w j := by
      have e : w ≠ j := fun e => hn (e.symm ▸ hxj)
      exact special.2.1 (x := ⟨w,hw⟩) (y := u) (Set.mem_univ _) (Set.mem_univ _)
        (fun h => e (congrArg Subtype.val h))
    have ab' : M.Y.Adj a b := special.2.1 (x := ⟨a,ha⟩) (y := ⟨b,hb⟩)
      (Set.mem_univ _) (Set.mem_univ _) (fun h => hne (congrArg Subtype.val h))
    exact (short_clique_boundary M).2 a b (old _ ha hxa) (old _ hb hxb) ab' |>.1 j hj
      ⟨all _ ha hxa,all _ hb hxb⟩
  have sum : (R.fVerts.filter (M.Y.Adj x)).card + T.card = R.fVerts.card :=
    Finset.card_filter_add_card_filter_not _
  have sub : insert r (insert t (R.fVerts.filter (M.Y.Adj x))) ⊆ N := by
    intro w hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hxr
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hxt
    exact (Finset.mem_filter.mp hw).2
  have le := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [hm,htr.symm]),
    Finset.card_insert_of_notMem (by simp [hm])] at le
  omega
end

section
open MvPolynomial
variable {A B : Type*} [Fintype A] [Fintype B]

private lemma isoRow {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H)
    (ω : EdgeOrientation G) (η : EdgeOrientation H) (t : A →₀ ℕ) :
    (graphPolynomial G ω).coeff t ≠ 0 ↔ (graphPolynomial H η).coeff (t.mapDomain f) ≠ 0 := by
  classical
  let p (e : G.edgeSet) : MvPolynomial B ℚ :=
    X (f (ω.chooseDart e).fst) - X (f (ω.chooseDart e).snd)
  let q (e : H.edgeSet) : MvPolynomial B ℚ :=
    X (η.chooseDart e).fst - X (η.chooseDart e).snd
  have eq := signProd (fun e => q (f.mapEdgeSet e)) p (by
    intro e
    have he : s((η.chooseDart (f.mapEdgeSet e)).fst,(η.chooseDart (f.mapEdgeSet e)).snd) =
        s(f (ω.chooseDart e).fst,f (ω.chooseDart e).snd) :=
      (η.edge_eq _).trans (congrArg (Sym2.map f) (ω.edge_eq e).symm)
    rcases Sym2.eq_iff.mp he with ⟨u,v⟩|⟨u,v⟩ <;> simp only [p,q,u,v,neg_sub,or_true,true_or])
  have hp : (∏ e, p e) = rename f (graphPolynomial G ω) := by
    simp [p,graphPolynomial]
  rw [Fintype.prod_equiv f.mapEdgeSet _ q (fun _ => rfl),hp] at eq
  change _ ↔ (∏ e, q e).coeff (t.mapDomain f) ≠ 0
  rcases eq with eq|eq <;> rw [eq] <;> simp [coeff_rename_mapDomain f f.injective]

private lemma failIso {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H)
    {a : A → ℕ} {b : B → ℕ} (h : GraphCapFails H b) (ha : ∀ i, a i = b (f i)) :
    GraphCapFails G a := by
  classical
  intro ω t ht
  let η := orientation H
  have hh := h η (t.mapDomain f) (by
    intro v
    obtain ⟨i,rfl⟩ := f.surjective v
    rw [Finsupp.mapDomain_apply_of_injective f.injective,← ha]
    exact ht i)
  by_contra hn
  exact ((isoRow f ω η t).mp hn) hh

private lemma survived {G : SimpleGraph A} {a : A → ℕ} (h : ¬ GraphCapFails G a) :
    GraphCapSurvivesInt G (fun v => (a v : ℤ)) := by
  classical
  unfold GraphCapFails CapFails at h
  push Not at h
  obtain ⟨ω,t,ht,hn⟩ := h
  refine ⟨fun _ => by simp,fun η => ⟨t,fun v => Int.ofNat_le.mpr (ht _),?_⟩⟩
  obtain ⟨ε,hε,e⟩ := capFails_iff_coeff_zero.1 G ω η
  rw [e]
  rcases hε with rfl|rfl <;> simp [hn]
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private def failed (F : Finset M.Vert) (q : M.Vert → ℕ) :=
  GraphCapFails (M.Y.induce (F : Set M.Vert)) (fun v => 10 - q v.val)

private lemma initial : failed M Finset.univ M.load := by
  classical
  let f : M.Y.induce (↑(Finset.univ : Finset M.Vert) : Set M.Vert) ≃g M.Y :=
    { toFun := Subtype.val
      invFun := fun a => ⟨a,Finset.mem_univ a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact failIso f M.fails_loaded_caps (fun _ => rfl)

private noncomputable def bump (q : M.Vert → ℕ) (v : M.Vert) (E : Finset M.Vert) (u : M.Vert) :=
  q u + if M.Y.Adj v u ∧ u ∉ E then 1 else 0

private lemma cutFail (F : Finset M.Vert) (q : M.Vert → ℕ)
    (v : M.Vert) (E : Finset M.Vert) (hf : failed M F q) (hv : v ∈ F)
    (hq : ∀ w, q w ≤ 9) (hc : M.Y.IsClique (E : Set M.Vert))
    (he : ∀ w ∈ E, M.Y.Adj v w ∧ q v < q w) :
    failed M (F.erase v) (bump M q v E) := by
  classical
  let G := M.Y.induce (F : Set M.Vert)
  let i : {w // w ∈ F} := ⟨v,hv⟩
  let S : Finset {w // w ∈ F} := Finset.univ.filter (fun w => w.val ∈ E)
  have hm (w) : w ∈ S ↔ w.val ∈ E := by simp [S]
  have hvS : i ∉ S := fun h => (he _ ((hm i).mp h)).1.ne rfl
  have cl : G.IsClique (S : Set _) := by
    intro a ha b hb hn
    exact hc ((hm a).mp ha) ((hm b).mp hb) (fun e => hn (Subtype.ext e))
  have h := (master_short_token_and_clique_release M).1 F (fun w => 10 - q w.val)
    i S hf hvS cl (by
      intro w hw
      obtain ⟨ha,hl⟩ := he _ ((hm w).mp hw)
      exact ⟨ha,by change 10 - q w.val < 10 - q v; have := hq v; omega⟩)
  let T : Set {w // w ∈ F} := {w | w ≠ i}
  let f : M.Y.induce (↑(F.erase v) : Set M.Vert) ≃g G.induce T :=
    { toFun := fun a => ⟨⟨a.val,(Finset.mem_erase.mp a.property).2⟩,
        fun e => (Finset.mem_erase.mp a.property).1 (congrArg Subtype.val e)⟩
      invFun := fun b => ⟨b.val.val,Finset.mem_erase.mpr
        ⟨fun e => b.property (Subtype.ext e),b.val.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  apply failIso f (b := fun w => 10 - bump M q v E w.val.val) _ (fun _ => rfl)
  intro ω t ht
  have calcq (w : T) :
      ((10 - bump M q v E w.val.val : ℕ) : ℤ) =
      ((10 - q w.val.val : ℕ) : ℤ) - if G.Adj i w.val ∧ w.val ∉ S then 1 else 0 := by
    have := hq w.val.val
    simp only [bump,hm]
    change ((10 - (q w.val.val + if M.Y.Adj v w.val.val ∧ w.val.val ∉ E then 1 else 0) : ℕ) : ℤ) =
      _ - if M.Y.Adj v w.val.val ∧ w.val.val ∉ E then 1 else 0
    split <;> omega
  rcases h ω with ⟨w,hw⟩ | h
  · have hh := calcq w
    exact False.elim ((not_lt_of_ge ((Int.natCast_nonneg _).trans_eq hh)) hw)
  · exact h _ (fun w => (Int.ofNat_le.mpr (ht w)).trans_eq (calcq w))


private lemma minimalFailed (F : Finset M.Vert) (q : M.Vert → ℕ) (hf : failed M F q)
    (hlt : F.card < M.verts.card) (l : ℕ) (hl : l ≤ 9) (hq : ∀ v, q v ≤ l)
    (hdeg : ∀ v ∈ F, q v + (F.filter (M.Y.Adj v)).card ≤ deg D v.val) :
    ∃ R : ProperChargedRestriction M, R.fVerts ⊆ F ∧ (∀ v : R.FVert, R.charge v = q v.val) ∧
      12 ≤ R.H ∧ 12 - l ≤ R.fVerts.card := by
  classical
  let L := F.powerset.filter (fun s => failed M s q)
  have hm (s) : s ∈ L ↔ s ⊆ F ∧ failed M s q := by simp [L]
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image L Finset.card ⟨F,(hm _).mpr ⟨by rfl,hf⟩⟩
  obtain ⟨hs,hf'⟩ := (hm S).mp hS
  let G := M.Y.induce (S : Set M.Vert)
  let a (v : {v // v ∈ S}) := 10 - q v.val
  have proper (U : Finset {v // v ∈ S}) (hu : U.card < Fintype.card {v // v ∈ S}) :
      GraphCapSurvivesInt (G.induce (U : Set _)) (fun u => (a u.val : ℤ)) := by
    apply survived
    intro h
    let g : {v // v ∈ S} ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
    let T := U.map g
    have ts (v) (hv : v ∈ T) : v ∈ S := by
      obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
      exact w.property
    let f : M.Y.induce (T : Set M.Vert) ≃g G.induce (U : Set _) :=
      { toFun := fun v => ⟨⟨v.val,ts _ v.property⟩,by
          obtain ⟨w,hw,e⟩ := Finset.mem_map.mp v.property
          exact (show w = ⟨v.val,ts _ v.property⟩ from Subtype.ext e) ▸ hw⟩
        invFun := fun w => ⟨w.val.val,Finset.mem_map.mpr ⟨w.val,w.property,rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have ht : failed M T q := failIso f h (fun _ => rfl)
    have le := hmin T ((hm T).mpr ⟨fun v hv => hs (ts v hv),ht⟩)
    rw [Fintype.card_coe] at hu
    unfold T at le
    rw [Finset.card_map] at le
    omega
  obtain ⟨hp,hn⟩ := (reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hf',proper⟩
  have eq : (fun v => (deg G v : ℤ) - (a v : ℤ)) =
      (fun v => (deg G v : ℤ) + q v.val - 10) := by
    funext v
    have := hq v.val
    unfold a
    omega
  rw [eq] at hn
  have hpos (v) : 1 ≤ (deg G v : ℤ) + q v.val - 10 := by
    have := hp v
    have := hq v.val
    unfold a at *
    omega
  let R : ProperChargedRestriction M :=
    { fVerts := S
      proper := lt_of_le_of_lt (Finset.card_le_card hs) hlt
      charge := fun v => q v.val
      charge_le_ten := fun v => (hq _).trans (by omega)
      charge_le_deg_loss := fun v => by
        rw [degSet]
        exact le_trans (Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset_filter _ hs)) _)
          (hdeg _ (hs v.property))
      pos_demands := hpos
      nonpaying := hn }
  have ne : S.Nonempty := by
    by_contra h
    have : IsEmpty {v // v ∈ S} := ⟨fun v => h ⟨_,v.property⟩⟩
    have : IsEmpty G.edgeSet := ⟨fun e => isEmptyElim ((orientation G).chooseDart e).fst⟩
    have hh := hf' (orientation G) 0 (by simp)
    have he : graphPolynomial G (orientation G) = 1 := by
      unfold graphPolynomial
      exact Fintype.prod_empty _
    change (graphPolynomial G (orientation G)).coeff 0 = 0 at hh
    simp [he] at hh
  obtain ⟨w,hw⟩ := ne
  have hc : 12 - l ≤ S.card := by
    have h := hpos ⟨w,hw⟩
    unfold G at h
    rw [degSet] at h
    have lt : (S.filter (M.Y.Adj w)).card < S.card :=
      lt_of_le_of_lt (Finset.card_le_card (show S.filter (M.Y.Adj w) ⊆ S.erase w from
        fun a ha => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2.ne',(Finset.mem_filter.mp ha).1⟩))
        (Finset.card_erase_lt_of_mem hw)
    have := hq w
    dsimp only at h
    omega
  refine ⟨R,hs,fun _ => rfl,?_,hc⟩
  rw [hPot]
  apply ((master_charged_restriction_floor M).2 R).2.1 _ |>.2.2.1
  rw [Finset.card_univ,Fintype.card_coe]
  change 3 ≤ S.card
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma unionEdges [DecidableEq V] (S B : Finset V) (hd : Disjoint S B) :
    inducedEdges D (S ∪ B) = inducedEdges D S + inducedEdges D B +
       ∑ w ∈ S, (B.filter (D.Adj w)).card := by
  classical
  have eq := doubleEdges D (S ∪ B)
  have h (w : V) : ((S ∪ B).filter (D.Adj w)).card =
      (S.filter (D.Adj w)).card + (B.filter (D.Adj w)).card := by
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
  simp_rw [h] at eq
  rw [Finset.sum_union hd,Finset.sum_add_distrib, Finset.sum_add_distrib,← doubleEdges,
    ← doubleEdges] at eq
  have cross : ∑ w ∈ S, (B.filter (D.Adj w)).card = ∑ w ∈ B, (S.filter (D.Adj w)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [adj_comm]
  omega

private noncomputable def markedQ (B E : Finset M.Vert) (v : M.Vert) :=
  M.load v + (B.filter (M.Y.Adj v)).card - (if v ∈ E then 1 else 0)

private lemma markedCore (B E : Finset M.Vert) (hb : B.Nonempty) (hb3 : B.card ≤ 3)
    (hf : failed M (Finset.univ \ B) (markedQ M B E))
    (he : ∀ v ∈ E, ∃ w ∈ B, M.Y.Adj v w) :
    ∃ (R : ProperChargedRestriction M) (A : Finset M.Vert),
      (∀ v, v ∈ R.fVerts ↔ v ∉ B ∧ v ∉ A) ∧ (∀ v ∈ A, v ∉ B) ∧
      (∀ v : R.FVert, R.charge v = markedQ M B E v.val) ∧
      (∀ v : R.FVert, R.charge v ≤ 8) ∧
      (∀ v : R.FVert, R.cDemand v = M.demand v.val -
        (A.filter (M.Y.Adj v.val)).card - if v.val ∈ E then 1 else 0) ∧
      12 ≤ R.H ∧ 4 ≤ R.fVerts.card ∧
      R.H ≤ 11 + 6 * (B.card : ℤ) - (∑ b ∈ B, (M.load b : ℤ)) -
        M.potential A - ((R.fVerts.filter (· ∈ E)).card : ℤ) := by
  classical
  let F := Finset.univ \ B
  have mem (v) : v ∈ F ↔ v ∉ B := by simp [F]
  have lt : F.card < M.verts.card := by
    obtain ⟨v,hv⟩ := hb
    simpa only [Fintype.card_coe] using Finset.card_lt_univ_of_notMem
      (show v ∉ F from fun h => (mem v).mp h hv)
  have bound (v) : markedQ M B E v ≤ 8 := by
    have := ((bounds M).2.2 v).2
    have := Finset.card_filter_le B (M.Y.Adj v)
    unfold markedQ
    omega
  have hdeg (v) (hv : v ∈ F) :
      markedQ M B E v + (F.filter (M.Y.Adj v)).card ≤ deg D v.val := by
    have h := outsideDegree M F B mem ⟨v,hv⟩
    rw [degSet] at h
    have h' : M.load v + deg M.Y v ≤ deg D v.val := M.load_le_deg_loss v
    dsimp only at h
    unfold markedQ
    omega
  obtain ⟨R,sub,q,hl,hs⟩ := minimalFailed M F _ hf lt 8 (by decide) bound hdeg
  let S := R.fVerts
  let A := Finset.univ \ (S ∪ B)
  have hb' (v) (h : v ∈ S) := (mem v).mp (sub h)
  have ma (v) : v ∈ A ↔ v ∉ S ∧ v ∉ B := by simp [A,not_or]
  have ms (v) : v ∈ S ↔ v ∉ B ∧ v ∉ A := by
    rw [ma]
    exact ⟨fun h => ⟨hb' _ h,fun a => a.1 h⟩, fun h => by_contra fun hn => h.2 ⟨hn,h.1⟩⟩
  have hd : Disjoint S B := Finset.disjoint_left.mpr hb'
  have heq (v : R.FVert) : (R.charge v : ℤ) = (M.load v.val : ℤ) +
      (B.filter (M.Y.Adj v.val)).card - (if v.val ∈ E then 1 else 0) := by
    rw [q,markedQ]
    split
    next h =>
      obtain ⟨w,hw,ha⟩ := he _ h
      have := Finset.card_pos.mpr (show (B.filter (M.Y.Adj v.val)).Nonempty from
        ⟨w,Finset.mem_filter.mpr ⟨hw,ha⟩⟩)
      omega
    next => omega
  refine ⟨R,A,ms,fun _ h => ((ma _).mp h).2,q,fun v => (q v).trans_le (bound _),?_,hl,hs,?_⟩
  · intro v
    have h := outsideDegree M S (A ∪ B) (by intro w; simp [ms w,not_or,and_comm]) v
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun w hw => ((ma w).mp hw).2
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (dis.mono (Finset.filter_subset ..) (Finset.filter_subset ..))] at h
    change deg R.F v + _ = _ at h
    have := heq v
    unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
    omega
  · have ht := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2 (S ∪ B)
    rw [unionEdges S B hd,Finset.card_union_of_disjoint hd,Finset.sum_union hd] at ht
    have sum : ∑ v : R.FVert, (R.charge v : ℤ) =
        (∑ v ∈ S, (M.load v : ℤ)) + ((∑ v ∈ S, (B.filter (M.Y.Adj v)).card : ℕ) : ℤ) -
        ((S.filter (· ∈ E)).card : ℤ) := by
      simp_rw [heq]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.card_filter (· ∈ E),
        Nat.cast_sum,Nat.cast_sum]
      simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      congr 1
      · congr 1 <;> symm <;> apply Finset.sum_subtype <;> exact fun _ => Iff.rfl
      · symm; apply Finset.sum_subtype; exact fun _ => Iff.rfl
    unfold ProperChargedRestriction.H
    rw [sum]
    change (inducedEdges M.Y S : ℤ) + _ - 6 * (S.card : ℤ) ≤ _ - _ - M.potential A - _
    have := (bounds M).2.1
    unfold A S at *
    omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma markStep (B E : Finset M.Vert) (r : M.Vert) (hr : r ∉ B)
    (hc : B.card ≤ 2)
    (hf : failed M (Finset.univ \ B) (markedQ M B ∅))
    (cl : M.Y.IsClique (E : Set M.Vert))
    (he : ∀ v ∈ E, M.Y.Adj r v ∧ markedQ M B ∅ r < markedQ M B ∅ v) :
    failed M (Finset.univ \ insert r B) (markedQ M (insert r B) E) := by
  classical
  have h := cutFail M _ _ r E hf (by simp [hr]) (by
    intro w
    have := ((bounds M).2.2 w).2
    have := Finset.card_filter_le B (M.Y.Adj w)
    simp only [markedQ,Finset.notMem_empty,↓reduceIte]
    omega) cl he
  have eq : Finset.univ \ insert r B = (Finset.univ \ B).erase r := by ext; simp [not_or]
  have qe : markedQ M (insert r B) E = bump M (markedQ M B ∅) r E := by
    funext w
    rw [markedQ,Finset.filter_insert,bump,markedQ]
    by_cases hw : w ∈ E
    · have ha := (he _ hw).1.symm
      simp [ha,hw,Finset.card_insert_of_notMem (show r ∉ B.filter (M.Y.Adj w) by simp [hr])]
    by_cases ha : M.Y.Adj r w
    · simp [ha,ha.symm,hw,Finset.card_insert_of_notMem (show r ∉ B.filter (M.Y.Adj w) by simp [hr]),
        Nat.add_assoc]
    · simp [ha,mt Adj.symm ha,hw]
  rw [eq,qe]
  exact h

private lemma firstMark (t : M.Vert) :
    failed M (Finset.univ \ {t}) (markedQ M {t} ∅) := by
  classical
  apply markStep M ∅ ∅ t (by simp) (by simp) _ (by simp) (by simp)
  simpa [show markedQ M ∅ ∅ = M.load from by ext; simp [markedQ]] using initial M

private lemma ordinaryFloor (A : Finset M.Vert) (t : M.Vert) (ht : t ∉ A) (hc : 2 ≤ A.card) :
    9 ≤ M.potential A ∧ (3 ≤ A.card → 12 ≤ M.potential A) := by
  have hl : A.card < M.verts.card := by
    simpa only [Fintype.card_coe] using Finset.card_lt_univ_of_notMem ht
  have hp := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
    A (Finset.card_pos.mp (by omega)) hl
  unfold excessCapK at hp
  omega

private lemma isolatedFloor (x r t : M.Vert) (hx : M.IsIsolatedUnit x)
    (hrt : r ≠ t) (hn : ¬ M.Y.Adj r t) (hr : M.Y.Adj x r) (ht : M.Y.Adj x t)
    (A : Finset M.Vert) (hxa : x ∈ A) (hra : r ∉ A) (hta : t ∉ A)
    (h4 : 4 ≤ A.card) : 17 ≤ M.potential A := by
  classical
  obtain ⟨R,hm,_,hd,_⟩ := deletePair M x r t hx hrt hn hr ht
  let S := A.erase x
  have sub : S ⊆ R.fVerts := by
    intro v hv
    obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
    exact (hm v).mpr ⟨hne,fun h => hra (h ▸ hv),fun h => hta (h ▸ hv)⟩
  let U := Finset.univ.filter (fun v : R.FVert => v.val ∈ S)
  let g : R.FVert ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
  have m : U.map g = S := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
      exact (Finset.mem_filter.mp hv).2
    · intro hw
      exact Finset.mem_map.mpr ⟨⟨w,sub hw⟩,by simp [U,hw],rfl⟩
  have cu : U.card = S.card := by rw [← m,Finset.card_map]
  have h := ((master_charged_restriction_floor M).2 R).2.1 U |>.2.2.1 (by
    rw [cu,show S = A.erase x from rfl,Finset.card_erase_of_mem hxa]
    omega)
  have edge : inducedEdges R.F U = inducedEdges M.Y S := by
    have e := doubleEdges M.Y S
    rw [← m,Finset.sum_map] at e
    have hh (w : R.FVert) : ((U.map g).filter (M.Y.Adj (g w))).card =
        (U.filter (R.F.Adj w)).card := by
      rw [Finset.filter_map,Finset.card_map]
      rfl
    simp_rw [hh] at e
    rw [m,← doubleEdges] at e
    omega
  have eq : ∑ v ∈ U, R.cDemand v = (∑ v ∈ S, M.demand v) - ((S.filter (M.Y.Adj x)).card : ℤ) := by
    simp_rw [hd]
    rw [← m,Finset.sum_map, Finset.card_filter, Finset.sum_map,Nat.cast_sum,
      Finset.sum_sub_distrib]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rfl
  rw [ProperChargedRestriction.piPot,cu,edge,eq] at h
  have hp := potInsert M x S (by simp [S])
  rw [show insert x S = A from Finset.insert_erase hxa, show M.demand x = 1 from hx.1,
    LoadedMinFailure.potential] at hp
  unfold LoadedMinFailure.potential at hp ⊢
  omega


private lemma highEdge (R : ProperChargedRestriction M) (j k o : M.Vert)
    (hj : j ∈ R.fVerts) (hk : k ∈ R.fVerts) (ho : o ∈ R.fVerts)
    (hjk : M.Y.Adj j k) (hoj : ¬ M.Y.Adj o j) (hok : ¬ M.Y.Adj o k)
    (uj : R.IsCUnit ⟨j,hj⟩) (uk : R.IsCUnit ⟨k,hk⟩)
    (qj : 3 ≤ R.charge ⟨j,hj⟩) (qk : 3 ≤ R.charge ⟨k,hk⟩)
    (hh : R.H ≤ 14) (hq : ∀ v, R.charge v ≤ 7) : False := by
  have h := ((master_short_token_and_clique_release M).2.2.2 R hh hq _ _ uj uk hjk).2
    ⟨⟨o,ho⟩,fun e => hok ((show j = o from (congrArg Subtype.val e).symm) ▸ hjk),
      fun e => hoj ((show k = o from (congrArg Subtype.val e).symm) ▸ hjk.symm),
      mt Adj.symm hoj,mt Adj.symm hok⟩
  omega

private lemma noHeavyTriple (u z r j k t o : M.Vert)
    (hu : M.IsIsolatedUnit u) (gu : M.load u = 1)
    (minu : ∀ w, M.Y.Adj u w → M.load u ≤ M.load w)
    (hz : M.IsCenterVert z) (huz : M.Y.Adj u z)
    (hjr : M.Y.Adj j r) (hkr : M.Y.Adj k r) (hjk : M.Y.Adj j k)
    (hj : M.IsDoubleVert j) (hk : M.IsDoubleVert k)
    (huj : M.Y.Adj u j) (huk : M.Y.Adj u k) (hur : M.Y.Adj u r)
    (hut : M.Y.Adj u t) (huo : M.Y.Adj u o) (hzr : M.Y.Adj z r) (hzt : M.Y.Adj z t)
    (hrt : r ≠ t) (hnt : ¬ M.Y.Adj r t)
    (hjt : j ≠ t) (hkt : k ≠ t) (hor : o ≠ r) (hot : o ≠ t)
    (hoj : ¬ M.Y.Adj o j) (hok : ¬ M.Y.Adj o k)
    (pr : 2 ≤ M.load r) (pj : 2 ≤ M.load j) (pk : 2 ≤ M.load k) : False := by
  classical
  have pt := minu _ hut
  have pz := minu _ huz
  by_cases h : 4 ≤ M.load r + M.load t
  · obtain ⟨R,hm,hq,hd,he,_ ,_,h7⟩ := deletePair M u r t hu hrt hnt hur hut
    have hh := (bounds M).2.1
    apply highEdge M R j k o ((hm _).mpr ⟨huj.ne',hjr.ne,hjt⟩)
      ((hm _).mpr ⟨huk.ne',hkr.ne,hkt⟩) ((hm _).mpr ⟨huo.ne',hor,hot⟩)
      hjk hoj hok _ _ _ _ (by omega) h7
    · simp [ProperChargedRestriction.IsCUnit,hd,huj,show M.demand j = 2 from hj]
    · simp [ProperChargedRestriction.IsCUnit,hd,huk,show M.demand k = 2 from hk]
    · rw [hq]; simp only [hjr.symm,↓reduceIte]; omega
    · rw [hq]; simp only [hkr.symm,↓reduceIte]; omega
  let B : Finset M.Vert := {t,r}
  let E : Finset M.Vert := {u,z}
  have cl : M.Y.IsClique (E : Set M.Vert) := by
    simp [E,huz]
  have hf : failed M (Finset.univ \ B) (markedQ M B E) := by
    apply markStep M {r} E t (by simp [hrt.symm]) (by simp) (firstMark M r) cl
    intro w hw
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨hut.symm,by simp [markedQ,Finset.card_filter,-Finset.sum_boole,mt Adj.symm hnt,hur]; omega⟩
    · exact ⟨hzt.symm,by simp [markedQ,Finset.card_filter,-Finset.sum_boole,mt Adj.symm hnt,hzr]; omega⟩
  obtain ⟨R,A,hm,ha,hq,_,hd,hl,_,he⟩ := markedCore M B E (by simp [B])
    (by simp [B,hrt.symm]) hf (by
      intro w hw
      refine ⟨t,by simp [B],?_⟩
      simp [E] at hw
      rcases hw with rfl|rfl <;> assumption)
  have au : u ∈ A := by
    by_contra hn
    let v : R.FVert := ⟨u,(hm u).mpr ⟨by simp [B,hut.ne,hur.ne],hn⟩⟩
    have pos : 1 ≤ R.cDemand v := R.pos_demands v
    rw [hd] at pos
    simp only [v,E,Finset.mem_insert_self,↓reduceIte,show M.demand u = 1 from hu.1] at pos
    omega
  have at' : t ∉ A := fun h => ha _ h (by simp [B])
  simp only [B,Finset.card_insert_of_notMem (show t ∉ ({r} : Finset _) by simp [hrt.symm]),
    Finset.card_singleton, Finset.sum_pair hrt.symm] at he
  have eq : A = {u} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr au)
    rw [Finset.card_singleton]
    by_contra! h2
    have := (ordinaryFloor M A t at' h2).1
    omega
  subst A
  have pot : M.potential {u} = 5 := by
    have ee := doubleEdges M.Y {u}
    simp only [Finset.sum_singleton,Finset.card_filter, M.Y.loopless.irrefl,↓reduceIte] at ee
    simp [LoadedMinFailure.potential,show M.demand u = 1 from hu.1,
      show inducedEdges M.Y {u} = 0 by omega]
  have cost : 1 ≤ (R.fVerts.filter (· ∈ E)).card := Finset.card_pos.mpr
    ⟨z,Finset.mem_filter.mpr ⟨(hm _).mpr ⟨by simp [B,hzt.ne,hzr.ne],by simp [huz.ne']⟩,by simp [E]⟩⟩
  have jz : j ≠ z := by
    intro e
    rw [← e] at hz
    unfold LoadedMinFailure.IsCenterVert at hz
    unfold LoadedMinFailure.IsDoubleVert at hj
    omega
  have kz : k ≠ z := by
    intro e
    rw [← e] at hz
    unfold LoadedMinFailure.IsCenterVert at hz
    unfold LoadedMinFailure.IsDoubleVert at hk
    omega
  apply highEdge M R j k o ((hm _).mpr ⟨by simp [B,hjr.ne,hjt],by simp [huj.ne']⟩)
    ((hm _).mpr ⟨by simp [B,hkr.ne,hkt],by simp [huk.ne']⟩)
    ((hm _).mpr ⟨by simp [B,hor,hot],by simp [huo.ne']⟩) hjk hoj hok _ _ _ _ (by omega)
  · intro v
    rw [hq,markedQ]
    have := ((bounds M).2.2 v.val).2
    have := Finset.card_filter_le B (M.Y.Adj v.val)
    have : B.card = 2 := by simp [B,hrt.symm]
    omega
  · simp [ProperChargedRestriction.IsCUnit,hd,Finset.card_filter,-Finset.sum_boole,E,huj.symm,huj.ne',jz,show M.demand j = 2 from hj]
  · simp [ProperChargedRestriction.IsCUnit,hd,Finset.card_filter,-Finset.sum_boole,E,huk.symm,huk.ne',kz,show M.demand k = 2 from hk]
  · rw [hq]
    simp [markedQ,E,B,huj.ne',jz,Finset.card_filter,-Finset.sum_boole,hrt.symm,hjr]
    omega
  · rw [hq]
    simp [markedQ,E,B,huk.ne',kz,Finset.card_filter,-Finset.sum_boole,hrt.symm,hkr]
    omega

private lemma releaseThree (u j k : M.Vert) (hu : M.IsUnitVert u)
    (hj : M.IsDoubleVert j) (hk : M.IsDoubleVert k)
    (huj : M.Y.Adj u j) (huk : M.Y.Adj u k) (hjk : M.Y.Adj j k)
    (R : ProperChargedRestriction M) (A B E : Finset M.Vert)
    (hm : ∀ v, v ∈ R.fVerts ↔ v ∉ B ∧ v ∉ A)
    (hd : ∀ v : R.FVert, R.cDemand v = M.demand v.val -
        (A.filter (M.Y.Adj v.val)).card - if v.val ∈ E then 1 else 0)
    (ub : u ∉ B) (jb : j ∉ B) (kb : k ∉ B) (ue : u ∈ E) (je : j ∈ E) :
    u ∈ A ∧ j ∈ A ∧ k ∈ A ∧ 3 ≤ A.card := by
  classical
  have h (v) (hb : v ∉ B) (hn : v ∉ A) :
      1 ≤ M.demand v - (A.filter (M.Y.Adj v)).card - if v ∈ E then 1 else 0 := by
    let w : R.FVert := ⟨v,(hm v).mpr ⟨hb,hn⟩⟩
    exact le_trans (R.pos_demands w) (le_of_eq (hd w))
  have au : u ∈ A := by
    by_contra hn
    have := h u ub hn
    rw [show M.demand u = 1 from hu,ite_eq_left ue] at this
    omega
  have aj : j ∈ A := by
    by_contra hn
    have hh := h j jb hn
    rw [show M.demand j = 2 from hj,ite_eq_left je] at hh
    have := Finset.card_pos.mpr (show (A.filter (M.Y.Adj j)).Nonempty from
      ⟨u,Finset.mem_filter.mpr ⟨au,huj.symm⟩⟩)
    omega
  have ak : k ∈ A := by
    by_contra hn
    have hh := h k kb hn
    rw [show M.demand k = 2 from hk] at hh
    have := Finset.one_lt_card.mpr (show ∃ a ∈ A.filter (M.Y.Adj k),
        ∃ b ∈ A.filter (M.Y.Adj k), a ≠ b from
      ⟨u,Finset.mem_filter.mpr ⟨au,huk.symm⟩,j,Finset.mem_filter.mpr ⟨aj,hjk.symm⟩,huj.ne⟩)
    split at hh <;> omega
  have h3 : ({u,j,k} : Finset M.Vert) ⊆ A := by intro v hv; simp at hv; rcases hv with rfl|rfl|rfl <;> assumption
  exact ⟨au,aj,ak,by simpa [huj.ne,huk.ne,hjk.ne] using Finset.card_le_card h3⟩

private lemma noMixed (u r j k t : M.Vert) (hu : M.IsUnitVert u)
    (gu : M.load u = M.load r) (pj : M.load r < M.load j)
    (hj : M.IsDoubleVert j) (hk : M.IsDoubleVert k)
    (huj : M.Y.Adj u j) (huk : M.Y.Adj u k) (hur : M.Y.Adj u r)
    (hut : M.Y.Adj u t) (hjr : M.Y.Adj j r) (hkr : M.Y.Adj k r) (hjk : M.Y.Adj j k)
    (hrt : r ≠ t) (hnt : ¬ M.Y.Adj r t) (hjt : j ≠ t) (hkt : k ≠ t) : False := by
  classical
  let B : Finset M.Vert := {r,t}
  let E : Finset M.Vert := {u,j}
  have hf : failed M (Finset.univ \ B) (markedQ M B E) := by
    apply markStep M {t} E r (by simp [hrt]) (by simp) (firstMark M t) (by simp [E,huj])
    intro w hw
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨hur.symm,by simp [markedQ,Finset.card_filter,-Finset.sum_boole,hnt,hut,gu]⟩
    · exact ⟨hjr.symm,by simp [markedQ,Finset.card_filter,-Finset.sum_boole,hnt]; omega⟩
  obtain ⟨R,A,hm,ha,_,_,hd,hl,_,he⟩ := markedCore M B E (by simp [B])
    (by simp [B,hrt]) hf (by
      intro w hw
      refine ⟨r,by simp [B],?_⟩
      simp [E] at hw
      rcases hw with rfl|rfl <;> assumption)
  have h3 := (releaseThree M u j k hu hj hk huj huk hjk R A B E hm hd
    (by simp [B,hur.ne,hut.ne]) (by simp [B,hjr.ne,hjt]) (by simp [B,hkr.ne,hkt])
    (by simp [E]) (by simp [E])).2.2.2
  have hp := (ordinaryFloor M A r (fun h => ha _ h (by simp [B])) (by omega)).2 h3
  have : B.card = 2 := by simp [B,hrt]
  rw [this,show B = {r,t} from rfl,Finset.sum_pair hrt] at he
  omega

private lemma noSplit (u z r j k t a b s o : M.Vert) (hu : M.IsIsolatedUnit u)
    (gu : M.load u = 1) (pr : M.load r = 1) (pj : M.load j = 1)
    (minu : ∀ w, M.Y.Adj u w → M.load u ≤ M.load w)
    (huz : M.Y.Adj u z) (hzj : M.Y.Adj z j) (hzr : M.Y.Adj z r) (hzt : M.Y.Adj z t)
    (hj : M.IsDoubleVert j) (hk : M.IsDoubleVert k) (hr : M.IsDoubleVert r)
    (huj : M.Y.Adj u j) (huk : M.Y.Adj u k) (hur : M.Y.Adj u r)
    (hut : M.Y.Adj u t) (hjr : M.Y.Adj j r) (hkr : M.Y.Adj k r) (hjk : M.Y.Adj j k)
    (hrt : r ≠ t) (hnt : ¬ M.Y.Adj r t) (hjt : j ≠ t) (hkt : k ≠ t)
    (ha : M.IsDoubleVert a) (hb : M.IsDoubleVert b)
    (hua : M.Y.Adj u a) (hub : M.Y.Adj u b) (hab : M.Y.Adj a b)
    (hat : M.Y.Adj a t) (hbt : M.Y.Adj b t)
    (har : a ≠ r) (hbr : b ≠ r) (haz : a ≠ z) (hbz : b ≠ z)
    (haj : ¬ M.Y.Adj a j) (hbj : ¬ M.Y.Adj b j)
    (hak : ¬ M.Y.Adj a k) (hbk : ¬ M.Y.Adj b k)
    (hzk : M.Y.Adj z k) (huo : M.Y.Adj u o) (hor : o ≠ r) (hot : o ≠ t)
    (hoj : o ≠ j) (hok : o ≠ k) (hoa : o ≠ a) (hna : ¬ M.Y.Adj o a)
    (hsj : M.Y.Adj j s) (hsr : ¬ M.Y.Adj r s) (hrs : r ≠ s) : False := by
  classical
  have hus : ¬ M.Y.Adj u s := fun h =>
    hsr (commonComplete M u j r k hu.1 hj hr hk huj hur huk hjr hjk hkr.symm r s
      hur h hjr hsj hrs)
  have ks : k ≠ s := fun e => hsr (e ▸ hkr.symm)
  have ts : t ≠ s := fun e => hus (e ▸ hut)
  have pt := minu _ hut
  have pz := minu _ huz
  let B : Finset M.Vert := {r,s,t}
  let E : Finset M.Vert := {u,j,z}
  have hf : failed M (Finset.univ \ B) (markedQ M B E) := by
    have h0 := markStep M {t} ∅ s (by simp [ts.symm]) (by simp) (firstMark M t)
      (by simp) (by simp)
    have cl : M.Y.IsClique (E : Set M.Vert) := by simp [E,huj,huz,hzj.symm]
    apply markStep M {s,t} E r (by simp [hrt,hrs]) (by simp [ts.symm]) h0 cl
    intro w hw
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨hur.symm,by
        simp [markedQ,Finset.card_filter,-Finset.sum_boole,hnt,hsr,ts.symm,hut,pr,gu]⟩
    · exact ⟨hjr.symm,by
        simp [markedQ,Finset.card_filter,-Finset.sum_boole,hnt,hsr,ts.symm,hsj,pr,pj]⟩
    · exact ⟨hzr.symm,by
        simp [markedQ,Finset.card_filter,-Finset.sum_boole,hnt,hsr,ts.symm,hzt,pr]; omega⟩
  obtain ⟨R,A,hm,hoff,hq,_,hd,hl,hs,he⟩ := markedCore M B E (by simp [B])
    (by simp [B,hrt,hrs,ts.symm]) hf (by
      intro w hw
      refine ⟨r,by simp [B],?_⟩
      simp [E] at hw
      rcases hw with rfl|rfl|rfl <;> assumption)
  have us : u ≠ s := fun e => hsr (e ▸ hur.symm)
  obtain ⟨au,aj,ak,h3⟩ := releaseThree M u j k hu.1 hj hk huj huk hjk R A B E hm hd
    (by simp [B,hur.ne,hut.ne,us]) (by simp [B,hjr.ne,hjt,hsj.ne]) (by simp [B,hkr.ne,hkt,ks])
    (by simp [E]) (by simp [E])
  have hsum : (∑ w ∈ B, (M.load w : ℤ)) = M.load r + (M.load s : ℤ) + M.load t := by
    simp [B,hrs,hrt,ts.symm,add_assoc]
  rw [hsum,show B.card = 3 by simp [B,hrs,hrt,ts.symm]] at he
  have eq : A = {u,j,k} := by
    symm
    apply Finset.eq_of_subset_of_card_le (by intro v hv; simp at hv; rcases hv with rfl|rfl|rfl <;> assumption)
    rw [show ({u,j,k} : Finset M.Vert).card = 3 by simp [huj.ne,huk.ne,hjk.ne]]
    by_contra! h4
    have := isolatedFloor M u r t hu hrt hnt hur hut A au
      (fun h => hoff _ h (by simp [B])) (fun h => hoff _ h (by simp [B])) h4
    omega
  subst A
  have zp : z ≠ s := fun e => hus (e ▸ huz)
  have zk := hzk.ne
  have cost : 1 ≤ (R.fVerts.filter (· ∈ E)).card := Finset.card_pos.mpr
    ⟨z,Finset.mem_filter.mpr ⟨(hm _).mpr ⟨by simp [B,hzt.ne,hzr.ne,zp],
      by simp [huz.ne',hzj.ne,zk]⟩,by simp [E]⟩⟩
  have pot : M.potential {u,j,k} = 14 := by
    have ee := doubleEdges M.Y {u,j,k}
    simp [Finset.card_filter,-Finset.sum_boole,huj.ne,huk.ne,hjk.ne,huj,huk,hjk,
      huj.symm,huk.symm,hjk.symm] at ee
    simp [LoadedMinFailure.potential,huj.ne,huk.ne,hjk.ne,show M.demand u = 1 from hu.1,
      show M.demand j = 2 from hj,show M.demand k = 2 from hk,
      show inducedEdges M.Y {u,j,k} = 3 by omega]
  have hh : R.H = 12 := by omega
  have aj' : a ≠ j := fun e => hak (e.symm ▸ hjk)
  have ak' : a ≠ k := fun e => haj (e.symm ▸ hjk.symm)
  have bj' : b ≠ j := fun e => hbk (e.symm ▸ hjk)
  have bk' : b ≠ k := fun e => hbj (e.symm ▸ hjk.symm)
  have as' : a ≠ s := fun e => hus (e ▸ hua)
  have bs' : b ≠ s := fun e => hus (e ▸ hub)
  let i : R.FVert := ⟨a,(hm _).mpr ⟨by simp [B,har,hat.ne,as'],by simp [hua.ne',aj',ak']⟩⟩
  let l : R.FVert := ⟨b,(hm _).mpr ⟨by simp [B,hbr,hbt.ne,bs'],by simp [hub.ne',bj',bk']⟩⟩
  have hi : R.IsCUnit i := by
    simp [ProperChargedRestriction.IsCUnit,hd,i,E,hua.ne',aj',haz,Finset.card_filter,
      -Finset.sum_boole,huj.ne,huk.ne,hjk.ne,hua.symm,haj,hak,show M.demand a = 2 from ha]
  have hl' : R.IsCUnit l := by
    simp [ProperChargedRestriction.IsCUnit,hd,l,E,hub.ne',bj',hbz,Finset.card_filter,
      -Finset.sum_boole,huj.ne,huk.ne,hjk.ne,hub.symm,hbj,hbk,show M.demand b = 2 from hb]
  have qi : 2 ≤ R.charge i := by
    rw [hq,markedQ]
    have := minu _ hua
    simp [i,B,E,hua.ne',aj',haz,Finset.card_filter,-Finset.sum_boole,hrs,hrt,ts.symm,hat]
    omega
  have no : ¬ (R.fVerts.card = 8 ∧ R.F.IsClique (Set.univ : Set R.FVert) ∧
      ∀ v : R.FVert, R.IsCUnit v) := by
    intro h
    have os : o ≠ s := fun e => hus (e ▸ huo)
    let v : R.FVert := ⟨o,(hm _).mpr ⟨by simp [B,hor,os,hot],by simp [huo.ne',hoj,hok]⟩⟩
    exact hna (h.2.1 (x := v) (y := i) (Set.mem_univ _) (Set.mem_univ _)
      (fun e => hoa (congrArg Subtype.val e)))
  have := ((master_short_token_and_clique_release M).2.2.1 R hs hh).1 no i l hi hl' hab
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

omit [Fintype V] in
private lemma pick3 (C : Finset V) (h : C.card = 3) (r : V) (hr : r ∈ C) :
    ∃ j ∈ C, ∃ k ∈ C, j ≠ r ∧ k ≠ r ∧ j ≠ k := by
  classical
  obtain ⟨j,hj,k,hk,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (C.erase r).card by rw [Finset.card_erase_of_mem hr,h]; decide)
  exact ⟨j,(Finset.mem_erase.mp hj).2,k,(Finset.mem_erase.mp hk).2,
    (Finset.mem_erase.mp hj).1,(Finset.mem_erase.mp hk).1,ne⟩

omit [Fintype V] in
private lemma antiNe {G : SimpleGraph V} {A B : Finset V} (h : A.card = 3)
    (cl : G.IsClique (A : Set V)) (anti : IsAnticomplete G A B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b := by
  intro e
  subst b
  obtain ⟨j,hj,ne⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) a
  exact anti hj hb (cl hj ha ne)

private lemma side (u z : M.Vert) (C W O : Finset M.Vert) (hu : M.IsIsolatedUnit u)
    (gu : M.load u = 1) (minu : ∀ w, M.Y.Adj u w → M.load u ≤ M.load w)
    (hz : M.IsCenterVert z) (huz : M.Y.Adj u z) (cc : C.card = 3) (cw : W.card = 3)
    (co : O.card = 3)
    (hc : ∀ w ∈ C, M.IsDoubleVert w ∧ M.Y.Adj u w ∧ M.Y.Adj z w)
    (hw : ∀ w ∈ W, M.IsDoubleVert w ∧ M.Y.Adj u w ∧ M.Y.Adj z w)
    (ho : ∀ w ∈ O, M.IsDoubleVert w ∧ M.Y.Adj u w)
    (cl : M.Y.IsClique (C : Set M.Vert)) (wl : M.Y.IsClique (W : Set M.Vert))
    (ol : M.Y.IsClique (O : Set M.Vert))
    (ca : IsAnticomplete M.Y C W) (oc : IsAnticomplete M.Y O C) (ow : IsAnticomplete M.Y O W) :
    (∀ w ∈ C, M.load w = 1) ∧
    ∀ j ∈ C, ∀ r ∈ C, ∀ s : M.Vert, s ∉ C → (M.Y.Adj j s ↔ M.Y.Adj r s) := by
  classical
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨o,ho'⟩ := Finset.card_pos.mp (show 0 < O.card by omega)
  have hut := (hw t ht).2.1
  have hzt := (hw t ht).2.2
  have huo := (ho o ho').2
  have ct {w} (h : w ∈ C) := antiNe cc cl ca h ht
  have op {w} (h : w ∈ C) := antiNe co ol oc ho' h
  have ot := antiNe co ol ow ho' ht
  have third {r j} (hr : r ∈ C) (hj : j ∈ C) (ne : j ≠ r) :
      ∃ k ∈ C, k ≠ r ∧ j ≠ k := by
    obtain ⟨a,ha,b,hb,ar,br,ab⟩ := pick3 C cc r hr
    by_cases h : j = a
    · exact ⟨b,hb,br,h.symm ▸ ab⟩
    · exact ⟨a,ha,ar,h⟩
  have one : ∃ r ∈ C, M.load r = 1 := by
    by_contra! h
    have heavy (w) (hw : w ∈ C) : 2 ≤ M.load w := by
      have := minu _ (hc w hw).2.1
      have := h w hw
      omega
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    obtain ⟨j,hj,k,hk,jr,kr,jk⟩ := pick3 C cc r hr
    exact noHeavyTriple M u z r j k t o hu gu minu hz huz (cl hj hr jr) (cl hk hr kr)
      (cl hj hk jk) (hc j hj).1 (hc k hk).1 (hc j hj).2.1 (hc k hk).2.1
      (hc r hr).2.1 hut huo (hc r hr).2.2 hzt (ct hr) (ca hr ht) (ct hj) (ct hk)
      (op hr) ot (oc ho' hj) (oc ho' hk) (heavy r hr) (heavy j hj) (heavy k hk)
  have all (j) (hj : j ∈ C) : M.load j = 1 := by
    obtain ⟨r,hr,pr⟩ := one
    by_contra bad
    have jr : j ≠ r := fun e => bad (e.symm ▸ pr)
    obtain ⟨k,hk,kr,jk⟩ := third hr hj jr
    have := minu _ (hc j hj).2.1
    exact noMixed M u r j k t hu.1 (gu.trans pr.symm) (by omega) (hc j hj).1 (hc k hk).1
      (hc j hj).2.1 (hc k hk).2.1 (hc r hr).2.1 hut (cl hj hr jr) (cl hk hr kr)
      (cl hj hk jk) (ct hr) (ca hr ht) (ct hj) (ct hk)
  have same (j) (hj : j ∈ C) (r) (hr : r ∈ C) (s : M.Vert) (hs : s ∉ C)
      (hjs : M.Y.Adj j s) : M.Y.Adj r s := by
    by_contra hn
    have jr : j ≠ r := fun e => hn (e ▸ hjs)
    obtain ⟨k,hk,kr,jk⟩ := third hr hj jr
    obtain ⟨a,ha,b,hb,at',bt,ab⟩ := pick3 W cw t ht
    exact noSplit M u z r j k t a b s o hu gu (all _ hr) (all _ hj) minu huz
      (hc _ hj).2.2 (hc _ hr).2.2 hzt (hc _ hj).1 (hc _ hk).1 (hc _ hr).1
      (hc _ hj).2.1 (hc _ hk).2.1 (hc _ hr).2.1 hut (cl hj hr jr) (cl hk hr kr)
      (cl hj hk jk) (ct hr) (ca hr ht) (ct hj) (ct hk) (hw _ ha).1 (hw _ hb).1
      (hw _ ha).2.1 (hw _ hb).2.1 (wl ha hb ab) (wl ha ht at') (wl hb ht bt)
      (antiNe cc cl ca hr ha).symm (antiNe cc cl ca hr hb).symm
      (hw _ ha).2.2.ne' (hw _ hb).2.2.ne' (mt Adj.symm (ca hj ha)) (mt Adj.symm (ca hj hb))
      (mt Adj.symm (ca hk ha)) (mt Adj.symm (ca hk hb)) (hc _ hk).2.2 huo
      (op hr) ot (op hj) (op hk) (antiNe co ol ow ho' ha) (ow ho' ha)
      hjs hn (fun h => hs (h ▸ hr))
  exact ⟨all,fun j hj r hr s hs => ⟨same j hj r hr s hs,same r hr j hj s hs⟩⟩
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma notPaidMate (x y r s : M.Vert) (hx : M.IsUnitVert x) (hy : M.IsUnitVert y)
    (hxy : M.Y.Adj x y) (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) (hyr : y ≠ r) (hys : y ≠ s)
    (F : Finset M.Vert) (off : ∀ v ∈ F, v ≠ x ∧ v ≠ y ∧ v ≠ r ∧ v ≠ s)
    (c : {v // v ∈ F} → ℤ)
    (he : ∀ v, c v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0) -
      (if M.Y.Adj y v.val then 1 else 0)) :
    ∀ U, ¬ PaysDemands (M.Y.induce (F : Set M.Vert)) U c := by
  classical
  intro U hp
  let T := insert y F
  let i : {v // v ∈ T} := ⟨y,Finset.mem_insert_self ..⟩
  let g : {v // v ∈ F} ↪ {v // v ∈ T} :=
    ⟨fun w => ⟨w.val,Finset.mem_insert_of_mem w.property⟩,
      fun a b e => Subtype.ext (congrArg (fun v : {v // v ∈ T} => v.val) e)⟩
  let S := insert i (U.map g)
  have ht (v) (hv : v ∈ T) : v ≠ x ∧ v ≠ r ∧ v ≠ s := by
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact ⟨hxy.ne',hyr,hys⟩
    exact ⟨(off _ h).1,(off _ h).2.2⟩
  have ig (w) : g w ≠ i := fun e => (off _ w.property).2.1 (congrArg Subtype.val e)
  have hS : 2 ≤ S.card := by
    have h : i ∉ U.map g := by
      intro h
      obtain ⟨w,_,hw⟩ := Finset.mem_map.mp h
      exact ig _ hw
    unfold S
    rw [Finset.card_insert_of_notMem h, Finset.card_map]
    have := Finset.card_pos.mpr hp.1
    omega
  apply noPayLarge M x r s hx hrs hn hr hs T ht
    (fun v => M.demand v.val - if M.Y.Adj x v.val then 1 else 0) (fun _ => rfl) S hS
  refine ⟨Finset.insert_nonempty ..,fun η => ?_⟩
  let G := (M.Y.induce (F : Set M.Vert)).induce (U : Set _)
  let H := (M.Y.induce (T : Set M.Vert)).induce (S : Set _)
  let j : {v // v ∈ S} := ⟨i,Finset.mem_insert_self ..⟩
  let f : G ↪g H :=
    { toFun := fun v => ⟨g v.val,Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨v.val,v.property,rfl⟩)⟩
      inj' := fun _ _ h => Subtype.ext (g.injective (congrArg (fun v : {v // v ∈ S} => v.val) h))
      map_rel_iff' := Iff.rfl }
  have om : j ∉ Set.range f := by
    rintro ⟨v,h⟩
    exact ig _ (congrArg Subtype.val h)
  have full (v) (h : v ≠ j) : v ∈ Set.range f := by
    have h' := (Finset.mem_insert.mp v.property).resolve_left (fun e => h (Subtype.ext e))
    obtain ⟨w,hw,e⟩ := Finset.mem_map.mp h'
    exact ⟨⟨w,hw⟩,Subtype.ext e⟩
  obtain ⟨t,ht,hle⟩ := hp.2 (orientation G)
  obtain ⟨u,hu,hz,hl⟩ := extendRow f j om full _ η t ht
  refine ⟨u,hu,?_⟩
  intro v
  by_cases h : v = j
  · subst v
    change M.demand y - (if M.Y.Adj x y then 1 else 0) ≤ (u j : ℤ)
    simp [hz,hxy,show M.demand y = 1 from hy]
  obtain ⟨w,rfl⟩ := full v h
  rw [hl]
  have hh := hle w
  rw [he] at hh
  change M.demand w.val.val - (if M.Y.Adj x w.val.val then 1 else 0) ≤
    ((t w + if M.Y.Adj y w.val.val then 1 else 0 : ℕ) : ℤ)
  by_cases e : M.Y.Adj y w.val.val <;> simp only [e,↓reduceIte] at hh ⊢ <;> omega

private lemma positiveMate (x y v : M.Vert) (hx : M.IsUnitVert x) (hy : M.IsUnitVert y)
    (hxy : M.Y.Adj x y) (hvx : v ≠ x) (hvy : v ≠ y) :
    1 ≤ M.demand v - (if M.Y.Adj x v then 1 else 0) - (if M.Y.Adj y v then 1 else 0) := by
  classical
  have unique (a b) (ha : M.IsUnitVert a) (hb : M.IsUnitVert b)
      (hab : M.Y.Adj a b) (hne : v ≠ b) (h : M.Y.Adj a v) : M.demand v ≠ 1 := by
    intro h1
    have hcard := (unit_sites_matching M).1 a ha
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at hcard
    exact hne (congrArg Subtype.val (hcard.elim ⟨v,h1,h⟩ ⟨b,hb,hab⟩))
  have hd := ((bounds M).2.2 v).1
  split
  next h =>
    have := unique x y hx hy hxy hvy h
    split
    next h' =>
      have h2 : M.demand v ≠ 2 := fun e =>
        ((short_clique_boundary M).2 x y hx hy hxy).1 v e ⟨h,h'⟩
      omega
    next => omega
  next =>
    split
    next h =>
      have := unique y x hy hx hxy.symm hvx h
      omega
    next => omega

private lemma potMate (R : ProperChargedRestriction M) (x y : M.Vert)
    (he : ∀ v : R.FVert, R.cDemand v = M.demand v.val -
      (if M.Y.Adj x v.val then 1 else 0) - (if M.Y.Adj y v.val then 1 else 0)) :
    R.H = M.potential R.fVerts - (R.fVerts.filter (M.Y.Adj x)).card - (R.fVerts.filter (M.Y.Adj y)).card := by
  classical
  have hh : ∑ v : R.FVert, (deg R.F v : ℤ) = 2 * (numEdges R.F : ℤ) := by
    exact_mod_cast hand R.F
  have hn : Fintype.card R.FVert = R.fVerts.card := Fintype.card_coe _
  have heq : (∑ v : R.FVert, R.cDemand v) =
      (∑ w ∈ R.fVerts, M.demand w) - ((R.fVerts.filter (M.Y.Adj x)).card : ℤ) -
       ((R.fVerts.filter (M.Y.Adj y)).card : ℤ) := by
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.card_filter, Finset.card_filter,
      Nat.cast_sum, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr 1
    · congr 1 <;> symm <;> apply Finset.sum_subtype <;> exact fun _ => Iff.rfl
    · symm; apply Finset.sum_subtype; exact fun _ => Iff.rfl
  simp only [ProperChargedRestriction.cDemand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, hh] at heq
  unfold ProperChargedRestriction.H LoadedMinFailure.potential
  change _ = 4 * _ + _ - (numEdges R.F : ℤ) - _ - _
  omega

private lemma deleteMatched (x y r s : M.Vert) (hx : M.IsUnitVert x) (hy : M.IsUnitVert y)
    (hxy : M.Y.Adj x y) (hyr : y ≠ r) (hys : y ≠ s)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) :
    ∃ R : ProperChargedRestriction M,
      (∀ v, v ∈ R.fVerts ↔ v ≠ x ∧ v ≠ y ∧ v ≠ r ∧ v ≠ s) ∧
      (∀ v : R.FVert, R.charge v = M.load v.val +
         (if M.Y.Adj r v.val then 1 else 0) + (if M.Y.Adj s v.val then 1 else 0)) ∧
      (∀ v : R.FVert, R.cDemand v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0) -
        (if M.Y.Adj y v.val then 1 else 0)) ∧
      R.H = M.excess + 3 - (M.load r : ℤ) - (M.load s : ℤ) ∧
      12 ≤ R.H ∧ 5 ≤ R.fVerts.card ∧ (∀ v : R.FVert, R.charge v ≤ 7) := by
  classical
  let B : Finset M.Vert := {r,s}
  let F : Finset M.Vert := Finset.univ \ insert x (insert y B)
  have mem (v) : v ∈ F ↔ v ≠ x ∧ v ≠ y ∧ v ≠ r ∧ v ≠ s := by simp [F,B,not_or]
  have hB : B.card = 2 := by simp [B,hrs]
  have hxb : x ∉ B := by simp [B,hr.ne,hs.ne]
  have hyb : y ∉ B := by simp [B,hyr,hys]
  have hxb' : x ∉ insert y B := by simp [hxy.ne,hxb]
  have cf : F.card + 4 = M.verts.card := by
    have eq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert x (insert y B)))
    rwa [Finset.card_insert_of_notMem hxb', Finset.card_insert_of_notMem hyb, hB, Finset.card_univ, Fintype.card_coe] at eq
  let q (v : {w // w ∈ F}) := M.load v.val +
         (if M.Y.Adj r v.val then 1 else 0) + (if M.Y.Adj s v.val then 1 else 0)
  let G := M.Y.induce (F : Set M.Vert)
  let c (v : {w // w ∈ F}) := (deg G v : ℤ) + q v - 10
  have hq (v) : q v ≤ 7 := by
    have := ((bounds M).2.2 v.val).2
    unfold q
    split <;> split <;> omega
  have eq (v : {w // w ∈ F}) :
      deg G v + q v + (if M.Y.Adj y v.val then 1 else 0) + (if M.Y.Adj x v.val then 1 else 0) =
        deg M.Y v.val + M.load v.val := by
    have h := outsideDegree M F (insert x (insert y B)) (by simp [F]) v
    rw [Finset.card_filter, Finset.sum_insert hxb', Finset.sum_insert hyb,adj_comm (u := v.val) (v := y), show B = {r,s} from rfl,
      Finset.sum_pair hrs, adj_comm (u := v.val) (v := x),
      adj_comm (u := v.val) (v := r), adj_comm (u := v.val) (v := s)] at h
    unfold G q
    omega
  have he (v) : c v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0) -
      (if M.Y.Adj y v.val then 1 else 0) := by
    have h := eq v
    unfold c LoadedMinFailure.demand
    by_cases h1 : M.Y.Adj x v.val <;> by_cases h2 : M.Y.Adj y v.val <;>
      simp only [h1,h2,↓reduceIte] at h ⊢ <;> omega
  have pos (v) : 1 ≤ c v := by
    rw [he]
    exact positiveMate M x y _ hx hy hxy ((mem _).mp v.property).1 ((mem _).mp v.property).2.1
  let R : ProperChargedRestriction M :=
    { fVerts := F
      proper := by omega
      charge := q
      charge_le_ten := fun v => le_trans (hq v) (by decide)
      charge_le_deg_loss := by
        intro v
        have := M.load_le_deg_loss v.val
        change M.load v.val + deg M.Y v.val ≤ _ at this
        change q v + deg G v ≤ _
        have := eq v
        omega
      pos_demands := pos
      nonpaying := notPaidMate M x y r s hx hy hxy hrs hn hr hs hyr hys F
        (fun v h => (mem v).mp h) c he }
  refine ⟨R,mem,fun _ => rfl,he,?_,?_,?_,hq⟩
  · have hp := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
    have h := hp.2.2.2.2.2.2.2 B
    have hb : inducedEdges M.Y B = 0 := by
      have := doubleEdges M.Y B
      unfold B at *
      simp [Finset.card_filter,-Finset.sum_boole,hrs,hn,mt Adj.symm hn] at this
      omega
    have hF : Finset.univ \ B = insert x (insert y F) := by
      ext v
      by_cases h : v = x
      · simp [h,hxb]
      · by_cases e : v = y
        · simp [e,hyb]
        · simp [F,h,e]
    rw [hb,hB,hF,potInsert M x _ (by simp [F,hxy.ne]),potInsert M y _ (by simp [F]),
      Finset.filter_insert, ite_eq_left hxy,Finset.card_insert_of_notMem (by simp [F]),
      show M.demand x = 1 from hx,show M.demand y = 1 from hy,
      show B = {r,s} from rfl,Finset.sum_pair hrs] at h
    rw [potMate M R x y he]
    change M.potential F - ((F.filter (M.Y.Adj x)).card : ℤ) -
      ((F.filter (M.Y.Adj y)).card : ℤ) = _
    omega
  · rw [hPot]
    apply ((master_charged_restriction_floor M).2 R).2.1 _ |>.2.2.1
    rw [Finset.card_univ, Fintype.card_coe]
    change 3 ≤ F.card
    have := (bounds M).1
    omega
  · change 5 ≤ F.card
    have := (bounds M).1
    omega
end

section
variable {V A B : Type*} [Fintype V] [Fintype A] [Fintype B] {D : SimpleGraph V}

private lemma isoNP {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H)
    (c : A → ℤ) (d : B → ℤ) (he : ∀ v, c v = d (f v))
    (hn : ∀ U, ¬ PaysDemands G U c) : ∀ U, ¬ PaysDemands H U d := by
  classical
  intro U hp
  let S := U.map f.symm.toEquiv.toEmbedding
  have m (v) : v ∈ S ↔ f v ∈ U := by simp [S]; rfl
  let g : H.induce (U : Set B) ≃g G.induce (S : Set A) :=
    { toFun := fun w => ⟨f.symm w.val,(m _).mpr (by simp)⟩
      invFun := fun v => ⟨f v.val,(m _).mp v.property⟩
      left_inv := fun _ => Subtype.ext (f.apply_symm_apply _)
      right_inv := fun _ => Subtype.ext (f.symm_apply_apply _)
      map_rel_iff' := f.symm.map_rel_iff }
  apply hn S
  refine ⟨hp.1.map,fun η => ?_⟩
  obtain ⟨t,ht,hl⟩ := hp.2 (orientation _)
  refine ⟨_,(isoRow g _ η t).mp ht,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := g.surjective v
  rw [he,Finsupp.mapDomain_apply_of_injective g.injective]
  change d (f (f.symm w.val)) ≤ _
  rw [f.apply_symm_apply]
  exact hl w

private lemma degIso {G : SimpleGraph A} {H : SimpleGraph B} (f : G ≃g H) (x : A) :
    deg H (f x) = deg G x := by
  unfold deg
  exact Nat.card_congr (f.mapNeighborSet x).symm

private lemma bundle (M : LoadedMinFailure D) (G : SimpleGraph A) (f : G ↪g M.Y)
    (q : A → ℕ) (c : A → ℤ) (hc : ∀ v, c v = (deg G v : ℤ) + q v - 10)
    (hl : Fintype.card A < M.verts.card) (hq : ∀ v, q v ≤ 10)
    (hd : ∀ v, q v + deg G v ≤ deg D (f v).val)
    (hp : ∀ v, 1 ≤ c v) (hn : ∀ U, ¬ PaysDemands G U c) :
    ∃ (R : ProperChargedRestriction M) (e : G ≃g R.F),
      (∀ v, R.charge (e v) = q v) ∧ (∀ v, R.cDemand (e v) = c v) ∧
      R.fVerts.card = Fintype.card A ∧
      R.H = (numEdges G : ℤ) + (∑ v, (q v : ℤ)) - 6 * (Fintype.card A : ℤ) := by
  classical
  let S := Finset.univ.map f.toEmbedding
  have card : S.card = Fintype.card A := by simp [S]
  let e : G ≃g M.Y.induce (S : Set M.Vert) :=
    { toEquiv := Equiv.ofBijective (fun v => (⟨f v,by simp [S]⟩ : {v // v ∈ S})) (by
        constructor
        · exact fun _ _ h => f.injective (congrArg Subtype.val h)
        · intro v
          obtain ⟨w,_,hw⟩ := Finset.mem_map.mp v.property
          exact ⟨w,Subtype.ext hw⟩)
      map_rel_iff' := f.map_rel_iff }
  let q' (v : {v // v ∈ S}) := q (e.symm v)
  have he (v) : c v = (deg (M.Y.induce (S : Set M.Vert)) (e v) : ℤ) + q' (e v) - 10 := by
    rw [degIso]
    simp [q',hc]
  let R : ProperChargedRestriction M :=
    { fVerts := S
      proper := card.trans_lt hl
      charge := q'
      charge_le_ten := fun _ => hq _
      charge_le_deg_loss := by
        intro v
        obtain ⟨w,rfl⟩ := e.surjective v
        rw [degIso,show q' (e w) = q w by simp [q']]
        exact hd w
      pos_demands := by
        intro v
        obtain ⟨w,rfl⟩ := e.surjective v
        rw [← he]
        exact hp w
      nonpaying := isoNP e c _ he hn }
  have hq' (v) : R.charge (e v) = q v := by change q' _ = _; simp [q']
  refine ⟨R,e,hq',fun v => (he v).symm,card,?_⟩
  have ee : numEdges R.F = numEdges G := Nat.card_congr e.mapEdgeSet.symm
  have hsum : (∑ v : R.FVert, (R.charge v : ℤ)) = ∑ v, (q v : ℤ) :=
    (Fintype.sum_equiv e.toEquiv _ _ fun v => by rw [← hq']; rfl).symm
  rw [ProperChargedRestriction.H,ee,hsum,show R.fVerts.card = _ from card]


private lemma npInside {G : SimpleGraph A} {c : A → ℤ} (hn : ∀ U, ¬ PaysDemands G U c)
    (S : Finset A) : ∀ U, ¬ PaysDemands (G.induce (S : Set A)) U (fun v => c v.val) := by
  classical
  intro U hp
  let g : {v // v ∈ S} ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
  let T := U.map g
  have ts (v) (hv : v ∈ T) : v ∈ S := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
    exact w.property
  let f : G.induce (T : Set A) ≃g (G.induce (S : Set A)).induce (U : Set _) :=
    { toFun := fun v => ⟨⟨v.val,ts _ v.property⟩,by
        obtain ⟨w,hw,e⟩ := Finset.mem_map.mp v.property
        exact (show w = ⟨v.val,ts _ v.property⟩ from Subtype.ext e) ▸ hw⟩
      invFun := fun w => ⟨w.val.val,Finset.mem_map.mpr ⟨w.val,w.property,rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  apply hn T
  refine ⟨hp.1.map,fun η => ?_⟩
  obtain ⟨t,ht,hl⟩ := hp.2 (orientation _)
  refine ⟨_,(isoRow f.symm _ η t).mp ht,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := f.symm.surjective v
  rw [Finsupp.mapDomain_apply_of_injective f.symm.injective]
  exact hl w

private lemma piInsert {M : LoadedMinFailure D} (R : ProperChargedRestriction M)
    (x : R.FVert) (F : Finset R.FVert) (hx : x ∉ F) :
    R.piPot (insert x F) = R.piPot F + 4 + R.cDemand x -
      (F.filter (R.F.Adj x)).card := by
  classical
  unfold ProperChargedRestriction.piPot
  rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx, addEdges R.F F x hx]
  omega

private lemma restrictR {M : LoadedMinFailure D} (R : ProperChargedRestriction M)
    (S : Finset R.FVert) (hs : 4 ≤ S.card) (hh : R.piPot S ≤ 14) :
    ∃ (T : ProperChargedRestriction M) (e : R.F.induce (S : Set R.FVert) ≃g T.F),
      (∀ v, R.charge v.val ≤ T.charge (e v)) ∧ (∀ v, T.cDemand (e v) = R.cDemand v.val) ∧
      T.fVerts.card = S.card ∧ T.H = R.piPot S := by
  classical
  let G := R.F.induce (S : Set R.FVert)
  let f : G ↪g M.Y :=
    { toFun := fun v => v.val.val
      inj' := fun _ _ h => Subtype.ext (Subtype.ext h)
      map_rel_iff' := Iff.rfl }
  let q (v : {v // v ∈ S}) := R.charge v.val + deg R.F v.val - deg G v
  have sub (v) : deg G v ≤ deg R.F v.val := by
    unfold G
    rw [degSet,← degAll]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have eq (v) : R.cDemand v.val = (deg G v : ℤ) + q v - 10 := by
    have := sub v
    unfold q ProperChargedRestriction.cDemand
    omega
  have qle (v) : q v ≤ 10 := by
    have hl := ((master_charged_restriction_floor M).2 R).2.1 (S.erase v.val) |>.2.2.1
      (by rw [Finset.card_erase_of_mem v.property]; omega)
    have step := piInsert R v.val (S.erase v.val) (by simp)
    rw [Finset.insert_erase v.property] at step
    have ed : ((S.erase v.val).filter (R.F.Adj v.val)).card = deg G v := by
      unfold G
      rw [degSet]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne',h.1⟩,h.2⟩⟩
    rw [ed,eq] at step
    omega
  have hdeg (v) : q v + deg G v ≤ deg D (f v).val := by
    have h : R.charge v.val + deg R.F v.val ≤ deg D (f v).val := R.charge_le_deg_loss _
    have := sub v
    unfold q
    omega
  have hc : Fintype.card {v // v ∈ S} < M.verts.card := by
    rw [Fintype.card_coe]
    have := Finset.card_le_univ S
    rw [Fintype.card_coe] at this
    exact lt_of_le_of_lt this R.proper
  obtain ⟨T,e,hq,hd,ht,he⟩ := bundle M G f q (fun v => R.cDemand v.val) eq hc qle hdeg
    (fun v => R.pos_demands v.val) (npInside R.nonpaying S)
  rw [show Fintype.card (S : Set R.FVert) = S.card from Fintype.card_coe _] at ht he
  refine ⟨T,e,fun v => le_trans ?_ (le_of_eq (hq v).symm),hd,ht,?_⟩
  · have := sub v
    unfold q
    omega
  · have hsum : ∑ v ∈ S, R.cDemand v =
        2 * (numEdges G : ℤ) + (∑ v, (q v : ℤ)) - S.card * 10 := by
      rw [Finset.sum_subtype S (p := fun v => v ∈ S) (fun _ => Iff.rfl)]
      simp_rw [eq]
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      have hi : ∑ v, (deg G v : ℤ) = 2 * (numEdges G : ℤ) := by exact_mod_cast hand G
      exact congrArg (fun n : ℤ => n + (∑ v, (q v : ℤ)) - S.card * 10) hi
    rw [ProperChargedRestriction.piPot,hsum,show inducedEdges R.F S = numEdges G from rfl,he]
    ring_nf
    rw [add_sub_right_comm]
    rfl
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
    (R : ProperChargedRestriction M)

private lemma residualExcess (Z : Finset R.FVert) :
    (inducedEdges R.F Z : ℤ) + (∑ v ∈ Z, (R.charge v : ℤ)) - 6 * Z.card =
      R.H - R.piPot (Finset.univ \ Z) := by
  classical
  let A := Finset.univ \ Z
  have hd : Disjoint A Z := Finset.sdiff_disjoint
  have hu : A ∪ Z = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have ee := unionEdges (D := R.F) A Z hd
  have eu : inducedEdges R.F Finset.univ = numEdges R.F := by
    have h := doubleEdges R.F Finset.univ
    simp_rw [degAll] at h
    rw [hand] at h
    omega
  rw [hu,eu] at ee
  have degs : (∑ v ∈ A, deg R.F v) =
      2 * inducedEdges R.F A + (∑ v ∈ A, (Z.filter (R.F.Adj v)).card) := by
    rw [doubleEdges, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [← degAll,← hu, Finset.filter_union,Finset.card_union_of_disjoint
      (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]
  have sum := Finset.sum_union hd (f := fun v => (R.charge v : ℤ))
  have card := Finset.card_union_of_disjoint hd
  rw [hu,Finset.card_univ,Fintype.card_coe] at card
  rw [hu] at sum
  change _ = R.H - R.piPot A
  unfold ProperChargedRestriction.H ProperChargedRestriction.piPot
  simp only [ProperChargedRestriction.cDemand, Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum]
  have su : (∑ x, R.charge x) = (∑ x ∈ A, R.charge x) + ∑ x ∈ Z, R.charge x := by
    exact (hu ▸ Finset.sum_union hd (f := R.charge))
  rw [su]
  omega

private lemma witness (S : Finset R.FVert) (q : R.FVert → ℕ)
    (h : GraphCapFails (R.F.induce (S : Set R.FVert)) (fun v => 10 - q v.val))
    (hq : ∀ w ∈ S, q w ≤ 9)
    (hd : ∀ w ∈ S, q w + (S.filter (R.F.Adj w)).card ≤ deg D w.val.val) :
    ∃ Z ⊆ S, 12 ≤ (inducedEdges R.F Z : ℤ) + (∑ v ∈ Z, (q v : ℤ)) - 6 * Z.card := by
  classical
  let g : R.FVert ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
  let F := S.map g
  let Q (v : M.Vert) := if h : v ∈ R.fVerts then if w : (⟨v,h⟩ : R.FVert) ∈ S then
    q ⟨v,h⟩ else 0 else 0
  have eq (w : R.FVert) (hw : w ∈ S) : Q (g w) = q w := by simp [Q,g,w.property,hw]
  have sub (v) (hv : v ∈ F) : v ∈ R.fVerts := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
    exact w.property
  let f : M.Y.induce (F : Set M.Vert) ≃g R.F.induce (S : Set R.FVert) :=
    { toFun := fun v => ⟨⟨v.val,sub _ v.property⟩,by
        obtain ⟨w,hw,e⟩ := Finset.mem_map.mp v.property
        exact (show w = ⟨v.val,sub _ v.property⟩ from Subtype.ext e) ▸ hw⟩
      invFun := fun w => ⟨w.val.val,Finset.mem_map.mpr ⟨w.val,w.property,rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hf : failed M F Q := failIso f h (fun v => by rw [← eq _ (f v).property]; rfl)
  have hq' (v) : Q v ≤ 9 := by unfold Q; split <;> [split;skip] <;> first | exact hq _ ‹_› | decide
  have hdeg (v) (hv : v ∈ F) : Q v + (F.filter (M.Y.Adj v)).card ≤ deg D v.val := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
    unfold F
    rw [eq _ hw, Finset.filter_map, Finset.card_map]
    exact hd _ hw
  have lt := lt_of_le_of_lt (Finset.card_le_card (show F ⊆ R.fVerts from fun _ => sub _)) R.proper
  obtain ⟨T,sub',q',hl,_⟩ := minimalFailed M F Q hf lt 9 (by decide) hq' hdeg
  let Z := S.filter (fun w => g w ∈ T.fVerts)
  have ze : Z.map g = T.fVerts := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hw).2
    · intro hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp (sub' hv)
      exact Finset.mem_map.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,hv⟩,rfl⟩
  have edge : numEdges T.F = inducedEdges R.F Z := by
    change inducedEdges M.Y T.fVerts = _
    have he := doubleEdges M.Y T.fVerts
    rw [← ze,Finset.sum_map] at he
    simp only [Finset.filter_map,Finset.card_map] at he
    rw [← ze]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [he,doubleEdges]
    rfl
  have charge : ∑ v : T.FVert, (T.charge v : ℤ) = ∑ v ∈ Z, (q v : ℤ) := by
    simp_rw [q']
    rw [← Finset.sum_subtype T.fVerts (fun _ => Iff.rfl) (fun v => (Q v : ℤ)),← ze,
      Finset.sum_map]
    exact Finset.sum_congr rfl fun w hw => by rw [eq _ (Finset.mem_filter.mp hw).1]
  rw [ProperChargedRestriction.H,edge,charge,← ze,Finset.card_map] at hl
  exact ⟨Z,Finset.filter_subset ..,hl⟩
end



section
open MvPolynomial
variable {V : Type*} [Fintype V]

private lemma twoPowers (a : V → ℕ) (u w : V) (h : u ≠ w) (n : ℕ) (hn : n ≤ a u + a w)
    (P : MvPolynomial V ℚ) (t : V →₀ ℕ) (ht : ∀ v, t v ≤ a v) (hu : t u = 0) (hw : t w = 0)
    (hp : (∑ m ∈ Finset.range (n+1), X u ^ m * X w ^ (n-m)) * P ∈ cappedIdeal a) :
    P.coeff t = 0 := by
  classical
  let i := min n (a u)
  let d (m : ℕ) : V →₀ ℕ := Finsupp.single u m + Finsupp.single w (n-m)
  have hi : i ≤ n := min_le_left _ _
  have le (v) : (d i + t) v ≤ a v := by
    by_cases hv : v = u
    · subst v; simp [d,h,hu,i]
    by_cases hv' : v = w
    · subst v; simp [d,h.symm,hw,i]; omega
    simpa [d,hv,hv',Ne.symm hv,Ne.symm hv'] using ht v
  have eq := (capFails_iff_coeff_zero.2.1 _ _).mp hp _ le
  rw [Finset.sum_mul,coeff_sum] at eq
  have mon (m) : (X u ^ m * X w ^ (n-m) : MvPolynomial V ℚ) = monomial (d m) 1 := by
    simp [X_pow_eq_monomial,monomial_mul_monomial,d]
  rw [Finset.sum_eq_single i,mon,coeff_monomial_mul,one_mul] at eq
  · exact eq
  · intro m hm ne
    rw [mon]
    rw [coeff_monomial_mul']
    apply ite_eq_right
    intro he
    have e1 := he u
    have e2 := he w
    simp [d,h,h.symm,hu,hw] at e1 e2
    omega
  · simp [Finset.mem_range,hi]

private lemma singlePower (a : V → ℕ) (u : V) (n : ℕ) (hn : n ≤ a u)
    (P : MvPolynomial V ℚ) (t : V →₀ ℕ) (ht : ∀ v, t v ≤ a v) (hu : t u = 0)
    (hp : X u ^ n * P ∈ cappedIdeal a) : P.coeff t = 0 := by
  classical
  have le (v) : (Finsupp.single u n + t) v ≤ a v := by
    by_cases e : v = u
    · subst v; simpa [hu] using hn
    simpa [e,Ne.symm e] using ht v
  have eq := (capFails_iff_coeff_zero.2.1 _ _).mp hp _ le
  rwa [X_pow_eq_monomial, coeff_monomial_mul, one_mul] at eq


end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
    (R : ProperChargedRestriction M)

set_option maxHeartbeats 500000 in
private lemma token (W : Finset R.FVert) (i : {v // v ∈ W})
    (row : HasShortRow R.F W i 1 R.cDemand)
    (u w : R.FVert) (hu : u ∉ W) (hw : w ∉ W) (hn : ¬ R.F.Adj u w)
    (hiu : R.F.Adj i.val u) (hiw : R.F.Adj i.val w)
    (hq : ∀ v, v ∉ W → R.charge v ≤ 7)
    (sum : u ≠ w → R.charge u + R.charge w ≤ 10 + R.charge i.val) (hb : u = w → R.charge u < R.charge i.val) :
    ∃ A : Finset R.FVert, W ⊆ A ∧ u ∉ A ∧ w ∉ A ∧
      R.piPot A + 12 ≤ R.H + 6 * (({u,w} : Finset R.FVert).card : ℤ) -
        (∑ v ∈ ({u,w} : Finset R.FVert), (R.charge v : ℤ)) := by
  classical
  let B : Finset R.FVert := {u,w}
  let S := Finset.univ \ (W ∪ B)
  let a (v : R.FVert) := 10 - R.charge v
  let q (v : R.FVert) := R.charge v + (B.filter (R.F.Adj v)).card
  have ms (v) : v ∈ S ↔ v ∉ W ∧ v ∉ B := by simp [S,not_or]
  have cb : B.card ≤ 2 := by unfold B; by_cases h : u = w <;> simp [h]
  have cq (v) (hv : v ∈ S) : q v ≤ 9 := by
    have := hq _ ((ms _).mp hv).1
    have := Finset.card_filter_le B (R.F.Adj v)
    unfold q
    omega
  have cd (v) (_ : v ∈ S) : q v + (S.filter (R.F.Adj v)).card ≤ deg D v.val.val := by
    have dis : Disjoint B S := Finset.disjoint_left.mpr fun y hy h => ((ms y).mp h).2 hy
    have h := Finset.card_le_card (Finset.filter_subset_filter (R.F.Adj v)
      (Finset.subset_univ (B ∪ S)))
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (dis.mono (Finset.filter_subset ..) (Finset.filter_subset ..)),degAll] at h
    have : R.charge v + deg R.F v ≤ deg D v.val.val := R.charge_le_deg_loss v
    unfold q
    omega
  have hf : GraphCapFails (R.F.induce (S : Set R.FVert)) (fun v => 10 - q v.val) := by
    have eq : (fun v => (deg R.F v : ℤ) - (a v : ℤ)) = R.cDemand := by
      funext v
      have := R.charge_le_ten v
      unfold a ProperChargedRestriction.cDemand
      omega
    have h := short_patch_annihilation_and_shifts R.F a
      (((master_charged_restriction_floor M).2 R).1 ⟨i.val.val, i.val.property⟩)
      (by intro v; rw [show (deg R.F v : ℤ) - a v = _ from congrFun eq v]; exact R.pos_demands v)
      W i (by rw [eq]; exact row)
    let T : Set R.FVert := (W : Set R.FVert)ᶜ
    let j : T := ⟨u,hu⟩
    let k : T := ⟨w,hw⟩
    let P : Finset T := {j,k}
    have ind : (R.F.induce T).IsIndepSet (P : Set T) := by
      intro x hx y hy ne
      simp [P] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
        first | exact (ne rfl).elim | exact hn | exact mt Adj.symm hn
    let H := (R.F.induce T).induce (P : Set T)ᶜ
    let b (v : T) := a v.val
    let f : R.F.induce (S : Set R.FVert) ≃g H :=
      { toFun := fun v => ⟨⟨v.val,((ms _).mp v.property).1⟩,by
          have hv := ((ms _).mp v.property).2
          simp [B] at hv
          change _ ∉ P
          rw [show P = {j,k} from rfl,Finset.mem_insert,Finset.mem_singleton]
          exact fun e => e.elim (fun h => hv.1 (congrArg Subtype.val h)) (fun h => hv.2 (congrArg Subtype.val h))⟩
        invFun := fun v => ⟨v.val.val,(ms _).mpr ⟨v.val.property,by
          have hv : v.val ∉ P := v.property
          simp only [P,Finset.mem_insert,Finset.mem_singleton] at hv
          simp only [B,Finset.mem_insert,Finset.mem_singleton]
          exact fun e => hv (e.imp Subtype.ext Subtype.ext)⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    apply failIso f (b := fun v => 10 - q v.val.val) _ (fun _ => rfl)
    by_contra bad
    have sv := survived bad
    have cap (v : ↥((P : Set T)ᶜ)) :
        (b v.val : ℤ) - degIn (R.F.induce T) P v.val = ((10 - q v.val.val : ℕ) : ℤ) := by
      have e : P.map (⟨Subtype.val,Subtype.val_injective⟩ : T ↪ R.FVert) = B := by
        simp [P,B,j,k]
      have he : degIn (R.F.induce T) P v.val = (B.filter (R.F.Adj v.val.val)).card := by
        rw [← cardN,← e,Finset.filter_map,Finset.card_map]
        rfl
      have cv : q v.val.val ≤ 9 := cq _ (f.symm v).property
      rw [he]
      unfold b a q
      unfold q at cv
      omega
    have hit := (capFails_iff_coeff_zero.2.2.2 _ b P ind).mpr (by
      simp_rw [cap]
      convert! sv using 1)
    obtain ⟨ω,t,ht,hz,hne⟩ := hit
    have hj := hz j (by simp [P])
    by_cases ue : u = w
    · have := hb ue
      have := R.charge_le_ten i.val
      exact hne (singlePower b j (a i.val + 1) (by unfold b a j; dsimp; omega)
        _ t ht hj (h.2.1 ω j hiu))
    · have e : j ≠ k := fun e => ue (congrArg Subtype.val e)
      have := hq u hu
      have := hq w hw
      have := sum ue
      exact hne (twoPowers b j k e (a i.val) (by simp only [b,a,j,k]; omega)
        _ t ht hj (hz k (by simp [P])) (h.2.2.1 ω j k e hiu hiw))
  obtain ⟨Z,hz,he⟩ := witness R S q hf cq cd
  have dis : Disjoint Z B := Finset.disjoint_left.mpr fun v hv => ((ms v).mp (hz hv)).2
  let A := Finset.univ \ (Z ∪ B)
  refine ⟨A,?_,by simp [A,B],by simp [A,B],?_⟩
  · intro v hv
    have nz : v ∉ Z := fun h => ((ms v).mp (hz h)).1 hv
    have b : v ∉ B := by
      simp [B]
      exact ⟨fun e => hu (e ▸ hv),fun e => hw (e ▸ hv)⟩
    simp [A,nz,b]
  have ht := residualExcess R (Z ∪ B)
  rw [unionEdges (D := R.F) Z B dis, Finset.card_union_of_disjoint dis,Finset.sum_union dis] at ht
  simp only [q,Nat.cast_add,Finset.sum_add_distrib,← Nat.cast_sum] at he
  simp only [← Nat.cast_sum] at ht ⊢
  unfold A B at *
  omega
end

section
open MvPolynomial
variable {V : Type*} [Fintype V]

-- List each edge once, in an arbitrary direction.
private lemma rowFromEdges (G : SimpleGraph V) (P : Finset (V × V))
    (hed : ∀ p ∈ P, G.Adj p.1 p.2) (hd : ∀ p ∈ P, (p.2,p.1) ∉ P)
    (cov : ∀ x y, G.Adj x y → (x,y) ∈ P ∨ (y,x) ∈ P)
    (ω : EdgeOrientation G) (t : V →₀ ℕ)
    (h : (∏ p ∈ P, (X p.1 - X p.2 : MvPolynomial V ℚ)).coeff t ≠ 0) :
    (graphPolynomial G ω).coeff t ≠ 0 := by
  classical
  let f (p : {p // p ∈ P}) : G.edgeSet := ⟨s(p.val.1,p.val.2),hed _ p.property⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hb⟩ h
      have e : s(a,b) = s(c,d) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact (hd _ ha hb).elim
    · rintro ⟨e,he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases cov a b he with h|h
        · exact ⟨⟨(a,b),h⟩,rfl⟩
        · exact ⟨⟨(b,a),h⟩,Subtype.ext Sym2.eq_swap⟩
  let p (e : G.edgeSet) : MvPolynomial V ℚ := X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  let q (e : V × V) : MvPolynomial V ℚ := X e.1 - X e.2
  have eq := signProd (fun a => p (f a)) (fun a => q a.val) (by
    intro a
    have e : s((ω.chooseDart (f a)).fst,(ω.chooseDart (f a)).snd) = s(a.val.1,a.val.2) :=
      ω.edge_eq _
    rcases Sym2.eq_iff.mp e with ⟨r,l⟩|⟨r,l⟩ <;> simp [p,q,r,l,neg_sub])
  rw [Fintype.prod_equiv (Equiv.ofBijective f bij) (fun a => p (f a)) p (fun _ => rfl),
    ← Finset.prod_subtype P (fun _ => Iff.rfl) q] at eq
  change (∏ e, p e).coeff t ≠ 0
  change (∏ e ∈ P, q e).coeff t ≠ 0 at h
  rcases eq with eq|eq <;> simp [eq,h]

omit [Fintype V] in
private lemma squarePoly (a b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    let P := ((X a - X b) * ((X b - X c) * ((X c - X d) * (X d - X a))) : MvPolynomial V ℚ)
    let t := Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 + Finsupp.single d 1
    P.coeff t ≠ 0 ∧ ((X b - X d) * P).coeff (Finsupp.single d 1 + t) ≠ 0 := by
  classical
  intro P t
  have e : P = (X a - X b) * ((X b - X c) * ((X c - X d) * ((X d - X a) * 1))) := by
    simp [P]
  rw [e]
  simp only [sub_mul,AddMonoidAlgebra.coeff_sub_apply,coeff_X_mul',Finsupp.mem_support_iff,
    Finsupp.tsub_apply,add_apply,t,Finsupp.single_apply,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,
    bc.symm,bd.symm,cd.symm,↓reduceIte,coeff_one]
  norm_num [tsub_tsub,add_assoc,add_left_comm,add_comm]

set_option maxHeartbeats 600000 in
private lemma squarePay (G : SimpleGraph V) (q : V → ℤ) (a b c d : V)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) (hn : ¬ G.Adj a c)
    (qa : q a = 1) (qb : q b = 1) (qc : q c = 1)
    (qd : q d ≤ 2) (h1 : ¬ G.Adj b d → q d ≤ 1) :
    PaysDemands G {a,b,c,d} q := by
  classical
  let S : Finset V := {a,b,c,d}
  let H := G.induce (S : Set V)
  let i : {v // v ∈ S} := ⟨a,by simp [S]⟩
  let j : {v // v ∈ S} := ⟨b,by simp [S]⟩
  let k : {v // v ∈ S} := ⟨c,by simp [S]⟩
  let l : {v // v ∈ S} := ⟨d,by simp [S]⟩
  have all (v : {v // v ∈ S}) : v = i ∨ v = j ∨ v = k ∨ v = l := by
    simpa only [S,i,j,k,l,Subtype.ext_iff,Finset.mem_insert,Finset.mem_singleton] using v.property
  have ij : H.Adj i j := ab
  have jk : H.Adj j k := bc
  have kl : H.Adj k l := cd
  have li : H.Adj l i := da
  have ik : i ≠ k := fun e => ac (congrArg Subtype.val e)
  have jl : j ≠ l := fun e => bd (congrArg Subtype.val e)
  have nik : ¬ H.Adj i k := hn
  have nki := mt Adj.symm nik
  let P : Finset (↥S × ↥S) := {(i,j),(j,k),(k,l),(l,i)}
  let t := Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 + Finsupp.single l 1
  have poly := squarePoly i j k l ij.ne ik li.ne' jk.ne jl kl.ne
  have pe : ∀ p ∈ P, H.Adj p.1 p.2 := by simp [P,ij,jk,kl,li]
  have neq := ij.ne
  have neq' := jk.ne
  have neq'' := kl.ne
  have ne := li.ne
  have pd : ∀ p ∈ P, (p.2,p.1) ∉ P := by
    simp [P,ij.ne,jk.ne,kl.ne,li.ne,ik,jl,ij.ne',jk.ne',kl.ne',li.ne',ik.symm,jl.symm]
  have cov (x y) (h : H.Adj x y) :
      (x,y) ∈ P ∨ (y,x) ∈ P ∨ (x = j ∧ y = l) ∨ (x = l ∧ y = j) := by
    have hx := all x
    have hy := all y
    have := h.ne
    simp only [P,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    grind
  refine ⟨Finset.insert_nonempty ..,fun ω => ?_⟩
  by_cases h : H.Adj j l
  · refine ⟨Finsupp.single l 1 + t,rowFromEdges H (insert (j,l) P) ?_ ?_ ?_ ω _ ?_,?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact h
      exact pe _ hp
    · simp [P,ij.ne,jk.ne,kl.ne,li.ne,ik,jl,ij.ne',jk.ne',kl.ne',li.ne',ik.symm,jl.symm]
    · intro x y h
      have := cov x y h
      simp only [Finset.mem_insert,Prod.mk.injEq]
      tauto
    · simpa [P,t,Finset.prod_insert,ij.ne,jk.ne,kl.ne,li.ne,ik,jl,ij.ne',jk.ne',kl.ne',
        li.ne',ik.symm,jl.symm] using poly.2
    · intro v
      rcases all v with rfl|rfl|rfl|rfl <;>
        simp [t,i,j,k,l,qa,qb,qc,ab.ne,ac,da.ne',bc.ne,bd,cd.ne,ab.ne',ac.symm,da.ne,
          bc.ne',bd.symm,cd.ne']
      omega
  · have h' : ¬ H.Adj l j := mt Adj.symm h
    refine ⟨t,rowFromEdges H P pe pd ?_ ω _ ?_,?_⟩
    · intro x y he
      rcases cov x y he with e|e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl e
      · exact Or.inr e
      · exact (h he).elim
      · exact (h' he).elim
    · simpa [P,t,Finset.prod_insert,ij.ne,jk.ne,kl.ne,li.ne,ik,jl,ij.ne',jk.ne',kl.ne',
        li.ne',ik.symm,jl.symm] using poly.1
    · intro v
      have := h1 h
      rcases all v with rfl|rfl|rfl|rfl <;>
        simp [t,i,j,k,l,qa,qb,qc,ab.ne,ac,da.ne',bc.ne,bd,cd.ne,ab.ne',ac.symm,da.ne,
          bc.ne',bd.symm,cd.ne']
      omega

private lemma pathRow [DecidableEq V] (G : SimpleGraph V) (q : V → ℤ) (a b c : V)
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c) (hn : ¬ G.Adj a c)
    (qa : q a = 1) (qb : q b = 1) (qc : q c = 1) :
    HasShortRow G {a,b,c} ⟨a,by simp⟩ 1 q := by
  classical
  let S : Finset V := {a,b,c}
  let H := G.induce (S : Set V)
  let i : {v // v ∈ S} := ⟨a,by simp [S]⟩
  let j : {v // v ∈ S} := ⟨b,by simp [S]⟩
  let k : {v // v ∈ S} := ⟨c,by simp [S]⟩
  have all (v : {v // v ∈ S}) : v = i ∨ v = j ∨ v = k := by
    simpa only [S,i,j,k,Subtype.ext_iff,Finset.mem_insert,Finset.mem_singleton] using v.property
  have ij : H.Adj i j := ab
  have jk : H.Adj j k := bc
  have ik : i ≠ k := fun e => ac (congrArg Subtype.val e)
  have nik : ¬ H.Adj i k := hn
  have nki := mt Adj.symm nik
  let P : Finset (↥S × ↥S) := {(i,j),(j,k)}
  let t := Finsupp.single j 1 + Finsupp.single k 1
  intro ω
  refine ⟨t,rowFromEdges H P ?_ ?_ ?_ ω _ ?_,?_,?_⟩
  · simp [P,ij,jk]
  · simp [P,ij.ne,jk.ne,ik,ij.ne',jk.ne',ik.symm]
  · intro x y h
    have hx := all x
    have hy := all y
    have := h.ne
    simp only [P,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    grind only
  · simp [P,t,sub_mul,mul_sub,coeff_X_mul',Finsupp.mem_support_iff,
      ij.ne',jk.ne',ij.ne,jk.ne,ik.symm,coeff_X,Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  · change (t i : ℤ) = q a - _
    simp [t,i,j,k,qa,ab.ne,ac]
  · intro v hv
    rcases (all v).resolve_left hv with rfl|rfl <;> simp [t,j,k,qb,qc,bc.ne,bc.ne']
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
    (R : ProperChargedRestriction M)

private lemma edgeCountClique (G : SimpleGraph V) (K : Finset V) (hc : G.IsClique K) :
    2 * inducedEdges G K = K.card * (K.card - 1) := by
  classical
  rw [doubleEdges, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl ?_
  intro v hv
  have he : K.filter (G.Adj v) = K.erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.ne',h.1⟩,fun h => ⟨h.2,hc hv h.2 h.1.symm⟩⟩
  rw [he,Finset.card_erase_of_mem hv]

private lemma cliquePathEnd (a b c : R.FVert)
    (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hc : R.IsCUnit c)
    (ab : R.F.Adj a b) (bc : R.F.Adj b c) (ac : a ≠ c) (nac : ¬ R.F.Adj a c)
    (hs : 4 ≤ R.fVerts.card) (hh : R.H ≤ 14)
    (cl : ∀ u w, R.F.Adj a u → u ≠ b → R.F.Adj a w → w ≠ b → u ≠ w → R.F.Adj u w)
    (lo : ∀ u, R.F.Adj a u → u ≠ b → R.charge a ≤ R.charge u) : False := by
  classical
  let N := Finset.univ.filter (R.F.Adj a)
  let K := insert a (N.erase b)
  let L := Finset.univ \ K
  have m (u) : u ∈ K ↔ u = a ∨ u ≠ b ∧ R.F.Adj a u := by simp [K,N]
  have ml (u) : u ∈ L ↔ u ∉ K := by simp [L]
  have ka : a ∈ K := (m _).mpr (Or.inl rfl)
  have lb : b ∈ L := (ml _).mpr (by simp [m,ab.ne'])
  have lc : c ∈ L := (ml _).mpr (by simp [m,ac.symm,nac])
  have clique : R.F.IsClique (K : Set R.FVert) := by
    intro x hx y hy ne
    rcases (m x).mp hx with rfl|⟨xb,ax⟩
    · exact (((m y).mp hy).resolve_left ne.symm).2
    rcases (m y).mp hy with rfl|⟨yb,ay⟩
    · exact ax.symm
    exact cl _ _ ax xb ay yb ne
  have k8 : K.card ≤ 8 := by
    let f : R.FVert ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
    rw [← Finset.card_map f]
    apply smallClique M
    intro u hu v hv ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
    exact clique hx hy (fun e => ne (congrArg f e))
  have kq : K.card + R.charge a = 11 := by
    have hd : N.card = deg R.F a := degAll _ _
    have bn : b ∈ N := by simp [N,ab]
    have := Finset.card_pos.mpr (show N.Nonempty from ⟨b,bn⟩)
    unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand at ha
    unfold K
    rw [Finset.card_insert_of_notMem (by simp [N]),Finset.card_erase_of_mem bn]
    omega
  have hl : 2 ≤ L.card := Finset.one_lt_card.mpr ⟨b,lb,c,lc,bc.ne⟩
  have hq (w) (hw : w ∈ K) : (R.charge a : ℤ) ≤ R.charge w := by
    rcases (m _).mp hw with rfl|⟨ne,h⟩
    · exact le_rfl
    exact Int.ofNat_le.mpr (lo w h ne)
  have g := residualExcess R K
  change _ = R.H - R.piPot L at g
  have fl := ((master_charged_restriction_floor M).2 R).2.1 L
  have low : 9 ≤ R.piPot L := by
    by_cases h : L.card = 2
    · exact fl.2.1 h
    · have := fl.2.2.1 (by omega)
      omega
  have charge (w) : R.charge w ≤ 8 := by
    have := (((master_charged_restriction_floor M).2 R).2.2 hs w).2
    omega
  have bound := charge a
  have ee := edgeCountClique R.F K clique
  have sum := Finset.sum_le_sum hq
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  have kmin : 3 ≤ K.card := by omega
  have spec : K.card = 8 ∧ R.charge a = 3 ∧ L.card = 2 ∧
      (∑ w ∈ K, (R.charge w : ℤ)) ≤ 25 := by
    have h3 := fl.2.2.1
    have hL : L.card = 2 ∨ 12 ≤ R.piPot L := by by_cases h : L.card = 2 <;> [exact Or.inl h;exact Or.inr (h3 (by omega))]
    rcases (show K.card = 3 ∨ K.card = 4 ∨ K.card = 5 ∨ K.card = 6 ∨ K.card = 7 ∨ K.card = 8
      by omega) with e|e|e|e|e|e <;> rw [e] at ee sum <;> omega
  have el : L = {b,c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl <;> assumption
    · simp [spec.2.2.1,bc.ne]
  have all (v) : v ∈ K ∨ v = b ∨ v = c := by
    by_cases h : v ∈ K
    · exact Or.inl h
    have := (ml v).mpr h
    simpa [h,el] using this
  have cn : Fintype.card R.FVert = 10 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
    rw [Finset.card_univ] at h
    change L.card + K.card = _ at h
    omega
  have pay (d) (hd : d ∈ K) (hcd : R.F.Adj c d) : 4 ≤ R.charge d := by
    by_contra! bad
    have hda : d ≠ a := fun e => nac (e ▸ hcd.symm)
    obtain ⟨db,ad⟩ := ((m d).mp hd).resolve_left hda
    have max : deg R.F d ≤ 9 := by
      rw [← degAll]
      have := Finset.card_lt_univ_of_notMem (show d ∉ Finset.univ.filter (R.F.Adj d) by simp)
      omega
    refine R.nonpaying _ (squarePay R.F R.cDemand a b c d ab bc hcd ad.symm ac db.symm nac ha hb hc ?_ ?_)
    · unfold ProperChargedRestriction.cDemand; omega
    · intro hn
      have hsub : Finset.univ.filter (R.F.Adj d) ⊆ (Finset.univ.erase d).erase b := by
        intro v hv
        have h := (Finset.mem_filter.mp hv).2
        exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ h.symm),
          Finset.mem_erase.mpr ⟨h.ne',Finset.mem_univ _⟩⟩
      have h := Finset.card_le_card hsub
      rw [degAll,Finset.card_erase_of_mem (by simp [db.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at h
      unfold ProperChargedRestriction.cDemand
      omega
  have extra (w) (hw : w ∈ K) :
      (3 : ℤ) + (if R.F.Adj c w then 1 else 0) ≤ R.charge w := by
    have := hq w hw
    split
    next h => have := pay _ hw h; omega
    next => omega
  have ex := Finset.sum_le_sum extra
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at ex
  have ub : (K.filter (R.F.Adj c)).card ≤ 1 := by
    rw [Finset.card_filter]
    have e : ((∑ v ∈ K, if R.F.Adj c v then 1 else 0 : ℕ) : ℤ) =
        ∑ v ∈ K, if R.F.Adj c v then 1 else 0 := by simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    omega
  have le : Finset.univ.filter (R.F.Adj c) ⊆ insert b (K.filter (R.F.Adj c)) := by
    intro w hw
    have h := (Finset.mem_filter.mp hw).2
    rcases all w with e|e|e
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨e,h⟩)
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact (h.ne' e).elim
  have h := Finset.card_le_card le
  rw [degAll] at h
  have := Finset.card_insert_le b (K.filter (R.F.Adj c))
  have := charge c
  unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand at hc
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}

-- Minimize the restriction with the path retained. Every proper superset of
-- the path with at least four vertices then has potential greater than 14.
private lemma pathZero (R : ProperChargedRestriction M) (hs : 4 ≤ R.fVerts.card)
    (hh : R.H ≤ 14) (a b c : R.FVert) (ha : R.IsCUnit a) (hb : R.IsCUnit b)
    (hc : R.IsCUnit c) (ab : R.F.Adj a b) (bc : R.F.Adj b c) (ac : a ≠ c)
    (nac : ¬ R.F.Adj a c) : R.charge a = 0 := by
  classical
  induction hn : R.fVerts.card using Nat.strong_induction_on generalizing R with
  | ind n ih =>
  by_contra bad
  let W : Finset R.FVert := {a,b,c}
  have cw : W.card = 3 := by simp [W,ab.ne,bc.ne,ac]
  have pw : R.piPot W = 13 := by
    have he := doubleEdges R.F W
    simp [W,Finset.card_filter,-Finset.sum_boole,ab.ne,bc.ne,ac,ab,bc,nac,
      mt Adj.symm nac,ab.symm,bc.symm] at he
    have ed : inducedEdges R.F W = 2 := by unfold W; omega
    rw [ProperChargedRestriction.piPot,ed,cw]
    simp [W,ab.ne,bc.ne,ac,show R.cDemand a = 1 from ha,show R.cDemand b = 1 from hb,
      show R.cDemand c = 1 from hc]
  have minimal (A : Finset R.FVert) (sub : W ⊆ A) (lt : A.card < n) (h4 : 4 ≤ A.card) :
      14 < R.piPot A := by
    by_contra! h
    obtain ⟨T,e,q,d,card,H⟩ := restrictR R A h4 h
    let i : ↥(A : Set R.FVert) := ⟨a,sub (by simp [W])⟩
    let j : ↥(A : Set R.FVert) := ⟨b,sub (by simp [W])⟩
    let k : ↥(A : Set R.FVert) := ⟨c,sub (by simp [W])⟩
    have h0 := ih A.card lt T (by omega) (by omega) (e i) (e j) (e k)
      ((d i).trans ha) ((d j).trans hb) ((d k).trans hc)
      (e.map_rel_iff.mpr ab) (e.map_rel_iff.mpr bc)
      (fun he => ac (congrArg Subtype.val (e.injective he)))
      (fun he => nac (e.map_rel_iff.mp he)) card
    have hj : R.charge a ≤ T.charge (e i) := q i
    omega
  have n5 : 5 ≤ n := by
    by_contra! h
    have eq : (Finset.univ : Finset R.FVert).card = 4 := by
      rw [Finset.card_univ,Fintype.card_coe]; omega
    obtain ⟨v,hv⟩ : ∃ v, v ∉ W := by
      by_contra! h
      have := Finset.card_le_card (show Finset.univ ⊆ W from fun v _ => h v)
      omega
    have un : insert v W = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_insert_of_notMem hv]; omega)
    have p := piInsert R v W hv
    rw [un,← hPot] at p
    have hp : 1 ≤ R.cDemand v := R.pos_demands v
    have := Finset.card_filter_le W (R.F.Adj v)
    omega
  have low (A : Finset R.FVert) (sub : W ⊆ A) (v) (hv : v ∉ A) : 13 ≤ R.piPot A := by
    have lt := Finset.card_lt_univ_of_notMem hv
    rw [Fintype.card_coe] at lt
    by_cases h : A.card ≤ 3
    · rw [← Finset.eq_of_subset_of_card_le sub (by omega),pw]
    · have := minimal A sub (by omega) (by omega)
      omega
  have hq (v : R.FVert) (hv : v ∉ W) : R.charge v ≤ 5 := by
    have sub : W ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨fun e => hv (e ▸ hw),Finset.mem_univ _⟩
    have e : (Finset.univ.erase v).card = n-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_coe,hn]
    have h := minimal _ sub (by omega) (by omega)
    have := (((master_charged_restriction_floor M).2 R).2.2 hs v).1
    omega
  have row : HasShortRow R.F W ⟨a,by simp [W]⟩ 1 R.cDemand :=
    pathRow _ _ _ _ _ ab bc ac nac ha hb hc
  have out (v) (av : R.F.Adj a v) (ne : v ≠ b) : v ∉ W := by
    have vc : v ≠ c := fun e => nac (e ▸ av)
    simp [W,av.ne',ne,vc]
  have lo (v) (av : R.F.Adj a v) (ne : v ≠ b) : R.charge a ≤ R.charge v := by
    by_contra! h
    obtain ⟨A,hA,hv,_,he⟩ := token R W _ row v v (out v av ne) (out v av ne)
      (R.F.loopless.irrefl v) av av (fun i hi => le_trans (hq i hi) (by decide)) (by simp) (fun _ => h)
    simp at he
    have := low A hA v hv
    omega
  apply cliquePathEnd R a b c ha hb hc ab bc ac nac hs hh _ lo
  intro u w hu hbu hw hbw ne
  by_contra h
  obtain ⟨A,hA,hv,_,he⟩ := token R W _ row u w (out u hu hbu) (out w hw hbw)
    h hu hw (fun i hi => le_trans (hq i hi) (by decide))
      (by have := hq u (out u hu hbu); have := hq w (out w hw hbw); omega) (fun e => (ne e).elim)
  simp [ne] at he
  have := low A hA u hv
  have := lo u hu hbu
  have := lo w hw hbw
  omega
end

section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private lemma escape (C : G.ConnectedComponent)
    (big : 5 < Nat.card {u // G.connectedComponentMk u = C})
    (S : Finset V) (hs : S.card ≤ 5) (a : V) (ha : a ∈ S) (hc : G.connectedComponentMk a = C) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  classical
  by_contra! h
  have sub (v) (hv : G.connectedComponentMk v = C) : v ∈ S := by
    have hr := ConnectedComponent.exact (hc.trans hv.symm)
    rw [reachable_iff_reflTransGen] at hr
    clear hv
    induction hr with
    | refl => exact ha
    | tail _ e ih => exact by_contra fun hn => h _ ih _ hn e
  let f : {u // G.connectedComponentMk u = C} → ↥S := fun v => ⟨v.val,sub _ v.property⟩
  have le := Nat.card_le_card_of_injective f (fun _ _ e => Subtype.ext (congrArg (fun v : ↥S => v.val) e))
  rw [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at le
  omega

private def wedge (a b c : V) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c

omit [Fintype V] in
private lemma reverseW {a b c : V} (h : wedge G a b c) : wedge G c b a :=
  ⟨h.2.1.symm,h.1.symm,h.2.2.1.symm,mt Adj.symm h.2.2.2⟩

private lemma longChain (C : G.ConnectedComponent)
    (big : 5 < Nat.card {u // G.connectedComponentMk u = C})
    (rule : ∀ a b c, wedge G a b c → ∀ v, G.Adj b v → v = a ∨ v = c)
    (no6 : ∀ a b c d e f, wedge G a b c → G.Adj c d → wedge G d e f →
       d ≠ a → d ≠ b → e ≠ a → e ≠ b → e ≠ c → f ≠ a → f ≠ b → f ≠ c → False) :
    G.IsClique {v | G.connectedComponentMk v = C} := by
  classical
  have block {a b c v} (h : wedge G a b c) (va : v ≠ a) (vc : v ≠ c) :
      ¬ G.Adj b v := fun hv => (rule _ _ _ h _ hv).elim va vc
  have five (a b c d e : V) (ha : G.connectedComponentMk a = C)
      (h : wedge G a b c) (i : wedge G b c d) (j : wedge G c d e)
      (da : d ≠ a) (ea : e ≠ a) (eb : e ≠ b) : False := by
    obtain ⟨u,hu,v,hv,he⟩ := escape G C big {a,b,c,d,e} (by
      have := Finset.card_insert_le a {b,c,d,e}
      have := Finset.card_insert_le b {c,d,e}
      have := Finset.card_insert_le c {d,e}
      have := Finset.card_insert_le d {e}
      simp only [Finset.card_singleton] at *
      omega) a (by simp) ha
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu hv
    obtain ⟨va,vb,vc,vd,ve⟩ := hv
    rcases hu with rfl|rfl|rfl|rfl|rfl
    · exact no6 _ _ _ _ _ _ (reverseW G j) h.2.1.symm
        ⟨h.1.symm,he,(Ne.symm vb),block h va vc⟩ eb.symm i.2.2.1 ea.symm da.symm h.2.2.1 ve vd vc
    · exact block h va vc he
    · exact block i vb vd he
    · exact block j vc ve he
    · exact no6 _ _ _ _ _ _ h i.2.1 ⟨j.2.1,he,(Ne.symm vd),block j vc ve⟩
        da i.2.2.1.symm ea eb j.2.2.1.symm va vb vc
  have four (a b c d : V) (ha : G.connectedComponentMk a = C)
      (h : wedge G a b c) (i : wedge G b c d) (da : d ≠ a) : False := by
    obtain ⟨u,hu,v,hv,he⟩ := escape G C big {a,b,c,d} (by
      simp [da.symm,h.1.ne,h.2.2.1,i.2.2.1,i.1.ne,i.2.1.ne]) a (by simp) ha
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu hv
    obtain ⟨va,vb,vc,vd⟩ := hv
    rcases hu with rfl|rfl|rfl|rfl
    · exact five _ _ _ _ _ ((ConnectedComponent.sound he.symm.reachable).trans ha)
        ⟨he.symm,h.1,vb,mt Adj.symm (block h va vc)⟩ h i (Ne.symm vc) (Ne.symm vd) da
    · exact block h va vc he
    · exact block i vb vd he
    · exact five _ _ _ _ _ ha h i ⟨i.2.1,he,(Ne.symm vc),block i vb vd⟩ da va vb
  have three (a b c) (ha : G.connectedComponentMk a = C) (h : wedge G a b c) : False := by
    obtain ⟨u,hu,v,hv,he⟩ := escape G C big {a,b,c} (by
      simp [h.1.ne,h.2.2.1,h.2.1.ne]) a (by simp) ha
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu hv
    obtain ⟨va,vb,vc⟩ := hv
    rcases hu with rfl|rfl|rfl
    · exact four _ _ _ _ ((ConnectedComponent.sound he.symm.reachable).trans ha)
        ⟨he.symm,h.1,vb,mt Adj.symm (block h va vc)⟩ h (Ne.symm vc)
    · exact block h va vc he
    · exact four _ _ _ _ ha h ⟨h.2.1,he,(Ne.symm vb),block h va vc⟩ va
  intro a ha b hb ne
  change G.connectedComponentMk a = C at ha
  change G.connectedComponentMk b = C at hb
  have hr := ConnectedComponent.exact (ha.trans hb.symm)
  rw [reachable_iff_reflTransGen] at hr
  clear hb
  induction hr with
  | refl => exact (ne rfl).elim
  | @tail b c _ h ih =>
    by_cases he : a = b
    · exact he.symm ▸ h
    by_contra hn
    exact three _ _ _ ha ⟨ih he,h,ne,hn⟩
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma sixImpossible (x : M.Vert) (hx : M.IsUnitVert x)
    (X : Set M.Vert) (sub : ∀ u : X, M.IsDoubleVert u.val ∧ M.Y.Adj x u.val)
    (a b c d e f : X) (h : wedge (M.Y.induce X) a b c)
    (cd : (M.Y.induce X).Adj c d) (i : wedge (M.Y.induce X) d e f)
    (da : d ≠ a) (db : d ≠ b) (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c)
    (fa : f ≠ a) (fb : f ≠ b) (fc : f ≠ c) : False := by
  classical
  obtain ⟨_,_,block,R,_,hi,_,hm,hq,_⟩ :=
    master_nonedge_merger_suppression M x b.val a.val c.val ∅ hx (sub b).1 (sub b).2
      (fun he => h.2.2.1 (Subtype.ext he)) h.2.2.2 (sub a).2 (sub c).2
      h.1.symm h.2.1 (by simp) (by simp)
  have mem (u : X) (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) : u.val ∈ R.fVerts :=
    (hm _).mpr ⟨(sub u).2.ne',fun e => ub (Subtype.ext e),fun e => ua (Subtype.ext e),
      fun e => uc (Subtype.ext e)⟩
  have cu (u : X) (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) :
      R.IsCUnit ⟨u.val,mem u ua ub uc⟩ := by
    have nb : ¬ M.Y.Adj b.val u.val := fun he =>
      block u.val (fun e => ua (Subtype.ext e)) (fun e => uc (Subtype.ext e)) (sub u).1
        ⟨(sub u).2,he⟩
    let B : Finset M.Vert := {x,b.val,a.val,c.val}
    have hf (v) : v ∈ R.fVerts ↔ v ∉ B := by simp [B,hm,not_or]
    let w : R.FVert := ⟨u.val,mem u ua ub uc⟩
    have deg := outsideDegree M R.fVerts B hf w
    change EarthMoon.deg R.F w + (B.filter (M.Y.Adj u.val)).card = _ at deg
    have ne : a.val ≠ c.val := fun e => h.2.2.1 (Subtype.ext e)
    have ab : M.Y.Adj a.val b.val := h.1
    have bc : M.Y.Adj b.val c.val := h.2.1
    simp [B,Finset.card_filter,-Finset.sum_boole,(sub a).2.ne,(sub b).2.ne,(sub c).2.ne,
      ne,ab.ne',bc.ne,(sub u).2.symm,mt Adj.symm nb,adj_comm (u := u.val) (v := a.val),
      adj_comm (u := u.val) (v := c.val),w] at deg
    have hd := (sub u).1
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at hd
    change R.cDemand w = 1
    rw [ProperChargedRestriction.cDemand,hq]
    simp only [w,Finset.notMem_empty,↓reduceIte,Nat.sub_zero]
    omega
  have ac : a.val ≠ c.val := fun e => h.2.2.1 (Subtype.ext e)
  have ab : M.Y.Adj a.val b.val := h.1
  have bc : M.Y.Adj b.val c.val := h.2.1
  have card : 4 ≤ R.fVerts.card := by
    let B : Finset M.Vert := {x,b.val,a.val,c.val}
    have ce : R.fVerts = Finset.univ \ B := by ext; simp [B,hm,not_or]
    have cb : B.card = 4 := by
      simp [B,ac,ab.ne',bc.ne,(sub a).2.ne,(sub b).2.ne,(sub c).2.ne]
    have h' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    rw [← ce,cb,Finset.card_univ,Fintype.card_coe] at h'
    have := (bounds M).1
    omega
  have zero := pathZero R card (by omega) _ _ _ (cu d da db cd.ne') (cu e ea eb ec)
    (cu f fa fb fc) i.1 i.2.1
    (fun he => i.2.2.1 (Subtype.ext (congrArg (fun z : R.FVert => z.val) he))) i.2.2.2
  rw [hq] at zero
  have cdx : M.Y.Adj c.val d.val := cd
  simp [cdx] at zero
end


section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
  (x : M.Vert) (C : Finset M.Vert)

private structure Block : Prop where
  unit : M.IsUnitVert x
  size : 4 ≤ C.card
  sub : ∀ w ∈ C, M.IsDoubleVert w ∧ M.Y.Adj x w
  cl : M.Y.IsClique (C : Set M.Vert)

private lemma otherThree (u : M.Vert) (h : 4 ≤ C.card) :
    ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, a ≠ u ∧ b ≠ u ∧ c ≠ u ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨S,hS,cs⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (C.erase u).card by have := Finset.pred_card_le_card_erase (a := u) (s := C); omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb,c,hc',ba,ca,bc⟩ := pick3 S cs a ha
  have m := fun v hv => Finset.mem_erase.mp (hS (x := v) hv)
  exact ⟨a,(m _ ha).2,b,(m _ hb).2,c,(m _ hc').2,(m _ ha).1,(m _ hb).1,(m _ hc').1,
    ba.symm,ca.symm,bc⟩

private lemma blockMin (h : Block M x C) (t : M.Vert) (ht : M.Y.Adj x t)
    (nt : ¬ M.IsUnitVert t) : M.load x ≤ M.load t := by
  classical
  by_contra! lt
  have iso : M.IsIsolatedUnit x := by
    refine ⟨h.unit,?_⟩
    intro y hy xy
    have := ((matched_unit_load_le_one M).1 x ⟨h.unit,y,hy,xy⟩).1
    have := (short_clique_boundary M).2 x y h.unit hy xy |>.2 (by omega) t
      (fun e => nt (e ▸ hy)) ht
    omega
  obtain ⟨_,_,_,R,_,mem,q,_,_⟩ := lower_neighbor_release M x t iso ht lt
  obtain ⟨a,ha,b,hb,c,hc,at',bt,ct,ab,ac,bc⟩ := otherThree M C t h.size
  let f (v) (hv : v ∈ C) (ne : v ≠ t) : R.FVert :=
    ⟨v,(mem v).mpr ⟨(h.sub _ hv).2.ne',ne⟩⟩
  have cu (v) (hv : v ∈ C) (ne : v ≠ t) : R.IsCUnit (f v hv ne) := by
    have d := outsideDegree M R.fVerts {x,t} (by simp [mem,not_or]) (f v hv ne)
    change deg R.F _ + _ = _ at d
    have p := q (f v hv ne)
    have e := (h.sub v hv).1
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at e
    unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand
    simp only [show (f v hv ne).val = v from rfl,Finset.card_filter,Finset.sum_pair ht.ne,
      (h.sub _ hv).2.symm,↓reduceIte,adj_comm (u := v) (v := t)] at d p
    omega
  let U := ({f a ha at', f b hb bt, f c hc ct} : Finset R.FVert)
  have ab' : R.F.Adj (f a ha at') (f b hb bt) := h.cl ha hb ab
  have ac' : R.F.Adj (f a ha at') (f c hc ct) := h.cl ha hc ac
  have bc' : R.F.Adj (f b hb bt) (f c hc ct) := h.cl hb hc bc
  obtain ⟨_,_,_,_,A,_,_,_,miss,ext,_⟩ :=
    lower_neighbor_triangle_nine_centers M x t iso ht lt R mem q U
      (by simp [U,ab'.ne,ac'.ne,bc'.ne])
      (by simp [U,cu])
      (by simp [U,ab',ac',bc'])
  let J : Finset M.Vert := {a,b,c}
  obtain ⟨w,hw,hj⟩ := Finset.not_subset.mp (show ¬ C ⊆ J by
    intro sub
    have := Finset.card_le_card sub
    have := h.size
    simp [J,ab,ac,bc] at *
    omega)
  simp [J,← ne_eq] at hj
  have eq := (ext (f a ha at') (by simp [U])).2.2 w (by simp [U,f,hj])
  rcases eq.mp (h.cl ha hw hj.1.symm) with rfl|e
  · exact (h.sub _ hw).2.ne rfl
  · exact miss w e (h.sub _ hw).2


private lemma twoOthers (h : Block M x C) (j r : M.Vert) :
    ∃ k ∈ C, k ≠ j ∧ k ≠ r := by
  obtain ⟨a,ha,b,hb,_,_,aj,bj,_,ab,_⟩ := otherThree M C j h.size
  by_cases e : a = r
  · exact ⟨b,hb,bj,e ▸ ab.symm⟩
  exact ⟨a,ha,aj,e⟩

private lemma blockCommon (h : Block M x C) (j : M.Vert) (hj : j ∈ C)
    (a b : M.Vert) (ha : M.Y.Adj x a) (hb : M.Y.Adj x b)
    (hja : M.Y.Adj j a) (hjb : M.Y.Adj j b) (hne : a ≠ b) : M.Y.Adj a b := by
  obtain ⟨r,hr,k,hk,_,_,rj,kj,_,rk,_⟩ := otherThree M C j h.size
  exact commonComplete M x j r k h.unit (h.sub _ hj).1 (h.sub _ hr).1 (h.sub _ hk).1
    (h.sub _ hj).2 (h.sub _ hr).2 (h.sub _ hk).2 (h.cl hj hr rj.symm)
    (h.cl hj hk kj.symm) (h.cl hr hk rk) a b ha hb hja hjb hne

private lemma blockLow (h : Block M x C) : M.load x ≤ 1 := by
  by_contra! hg
  have iso : M.IsIsolatedUnit x := by
    refine ⟨h.unit,?_⟩
    intro y hy xy
    have := ((matched_unit_load_le_one M).1 x ⟨h.unit,y,hy,xy⟩).1
    omega
  obtain ⟨j,hj,r,hr,k,hk,_,_,_,jr,jk,rk⟩ := otherThree M C x h.size
  exact triangleHigh M x j r k iso hg
    (fun v hv => blockMin M x C h v hv (fun e => iso.2 _ e hv))
    (h.sub _ hj).1 (h.sub _ hr).1 (h.sub _ hk).1 (h.sub _ hj).2 (h.sub _ hr).2
    (h.sub _ hk).2 (h.cl hj hr jr) (h.cl hj hk jk) (h.cl hr hk rk)

private lemma blockPrivate (h : Block M x C) :
    ∃ t, M.Y.Adj x t ∧ ¬ M.IsUnitVert t ∧ t ∉ C ∧ ∀ v ∈ C, ¬ M.Y.Adj v t := by
  classical
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) h.size)
  let N := Finset.univ.filter (M.Y.Adj x)
  let p (v : M.Vert) := v = j ∨ M.Y.Adj j v
  let A := N.filter p
  let B := N.filter (fun v => ¬ p v)
  have mem (v) : v ∈ A ↔ M.Y.Adj x v ∧ p v := by simp [A,N]
  have miss (v) : v ∈ B ↔ M.Y.Adj x v ∧ v ≠ j ∧ ¬ M.Y.Adj j v := by simp [B,N,p,not_or]
  have cl : M.Y.IsClique (A : Set M.Vert) := by
    intro a ha b hb hne
    obtain ⟨ha,rfl|hja⟩ := (mem _).mp ha
    · exact ((mem _).mp hb).2.resolve_left hne.symm
    obtain ⟨hb,rfl|hjb⟩ := (mem _).mp hb
    · exact hja.symm
    exact blockCommon M x C h j hj a b ha hb hja hjb hne
  have ha := smallClique M A cl
  have n : N.card + M.load x = 11 := by
    have e := h.unit
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at e
    unfold N
    rw [degAll]
    omega
  have ab : A.card + B.card = N.card := Finset.card_filter_add_card_filter_not p
  have := blockLow M x C h
  have aux : ∃ t ∈ B, ¬ M.IsUnitVert t := by
    by_contra! hn
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
    have z := (unit_sites_matching M).1 x h.unit
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at z
    exact ne (congrArg Subtype.val (@Subsingleton.elim _ z
      ⟨a,hn a ha,((miss a).mp ha).1⟩ ⟨b,hn b hb,((miss b).mp hb).1⟩))
  obtain ⟨t,ht,nt⟩ := aux
  obtain ⟨xt,tj,jt⟩ := (miss t).mp ht
  refine ⟨t,xt,nt,fun e => jt (h.cl hj e tj.symm),?_⟩
  intro v hv vt
  by_cases e : v = j
  · exact jt (e ▸ vt)
  exact jt (blockCommon M x C h v hv j t (h.sub _ hj).2 xt (h.cl hv hj e) vt tj.symm)
end

section
open MvPolynomial
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
    (R : ProperChargedRestriction M)

private lemma triRow [DecidableEq V] (G : SimpleGraph V) (q : V → ℤ) (a b c : V)
    (ab : G.Adj a b) (bc : G.Adj b c) (e : G.Adj a c)
    (qa : q a = 1) (qb : q b = 1) (qc : q c = 1) :
    HasShortRow G {a,b,c} ⟨a,by simp⟩ 1 q := by
  classical
  have ac := e.ne
  let S : Finset V := {a,b,c}
  let H := G.induce (S : Set V)
  let i : {v // v ∈ S} := ⟨a,by simp [S]⟩
  let j : {v // v ∈ S} := ⟨b,by simp [S]⟩
  let k : {v // v ∈ S} := ⟨c,by simp [S]⟩
  have all (v : {v // v ∈ S}) : v = i ∨ v = j ∨ v = k := by
    simpa only [S,i,j,k,Subtype.ext_iff,Finset.mem_insert,Finset.mem_singleton] using v.property
  have ij : H.Adj i j := ab
  have jk : H.Adj j k := bc
  have ik : i ≠ k := fun e => ac (congrArg Subtype.val e)
  have eik : H.Adj i k := e
  let P : Finset (↥S × ↥S) := {(i,j),(j,k),(i,k)}
  let t := Finsupp.single j 1 + Finsupp.single k 2
  intro ω
  refine ⟨t,rowFromEdges H P ?_ ?_ ?_ ω _ ?_,?_,?_⟩
  · simp [P,ij,jk,eik]
  · simp [P,ij.ne,jk.ne,ik,ij.ne',jk.ne',ik.symm]
  · intro x y h
    have hx := all x
    have hy := all y
    have := h.ne
    simp only [P,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    grind only
  · simp [P,t,sub_mul,mul_sub,coeff_X_mul',Finsupp.mem_support_iff,
      ij.ne',ij.ne,jk.ne,ik,coeff_X,show Finsupp.single k 2 - Finsupp.single k 1 =
        Finsupp.single k (1 : ℕ) by rw [← Finsupp.single_tsub],ik.symm,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  · change (t i : ℤ) = q a - _
    simp [t,i,j,k,qa,ab.ne,ac]
  · intro v hv
    rcases (all v).resolve_left hv with rfl|rfl <;> simp [t,j,k,qb,qc,bc.ne,bc.ne']

private lemma triCompare (hh : R.H ≤ 13) (hs : 4 ≤ R.fVerts.card) (a b c : R.FVert)
    (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hc : R.IsCUnit c)
    (ab : R.F.Adj a b) (bc : R.F.Adj b c) (ac : R.F.Adj a c) :
    (∀ u, R.F.Adj a u → u ≠ b → u ≠ c → R.charge a ≤ R.charge u) ∧
    (∀ u v, R.F.Adj a u → u ≠ b → u ≠ c → R.F.Adj a v → v ≠ b → v ≠ c →
      u ≠ v → R.charge u + R.charge v ≤ 10 + R.charge a →
      2 ≤ R.charge u + R.charge v → R.F.Adj u v) := by
  classical
  let W : Finset R.FVert := {a,b,c}
  have cw : W.card = 3 := by simp [W,ab.ne,bc.ne,ac.ne]
  have q (v) (_ : v ∉ W) : R.charge v ≤ 7 := by
    have := (((master_charged_restriction_floor M).2 R).2.2 hs v).2
    omega
  have fl (A) (sub : W ⊆ A) : 12 ≤ R.piPot A :=
    (((master_charged_restriction_floor M).2 R).2.1 A).2.2.1 (cw ▸ Finset.card_le_card sub)
  have row : HasShortRow R.F W ⟨a,by simp [W]⟩ 1 R.cDemand :=
    triRow R.F _ _ _ _ ab bc ac ha hb hc
  constructor
  · intro u au ub uc
    have nu : u ∉ W := by simp [W,au.ne',ub,uc]
    by_contra! h
    obtain ⟨A,sub,_,_,le⟩ := token R W _ row u u nu nu (R.F.loopless.irrefl _) au au q
      (by simp) (fun _ => h)
    simp at le
    have := fl A sub
    omega
  · intro u v au ub uc av vb vc ne hsum h2
    by_contra hn
    obtain ⟨A,sub,_,_,le⟩ := token R W _ row u v (by simp [W,au.ne',ub,uc])
      (by simp [W,av.ne',vb,vc]) hn au av q (fun _ => hsum) (fun e => (ne e).elim)
    simp [ne] at le
    have := fl A sub
    omega

private lemma fourUnit (hh : R.H ≤ 13)
    (no7 : ∀ K : Finset R.FVert, R.F.IsClique K → (∀ v ∈ K, R.IsCUnit v) → K.card ≤ 6)
    (a b c d : R.FVert)
    (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hc : R.IsCUnit c) (hd : R.IsCUnit d)
    (ab : R.F.Adj a b) (ac : R.F.Adj a c) (ad : R.F.Adj a d)
    (bc : R.F.Adj b c) (bd : R.F.Adj b d) (cd : R.F.Adj c d)
    (qa : 2 ≤ R.charge a) : False := by
  classical
  induction hn : R.fVerts.card using Nat.strong_induction_on generalizing R with
  | ind n ih =>
  let W : Finset R.FVert := {a,b,c,d}
  have cw : W.card = 4 := by simp [W,ab.ne,ac.ne,ad.ne,bc.ne,bd.ne,cd.ne]
  have hs : 4 ≤ R.fVerts.card := by
    have := Finset.card_le_univ W
    rw [Fintype.card_coe] at this
    omega
  have low (u) (hu : u ∉ W) : R.charge u ≤ 5 := by
    by_contra! hg
    let S := Finset.univ.erase u
    have sub : W ⊆ S := by
      intro v hv
      exact Finset.mem_erase.mpr ⟨fun e => hu (e ▸ hv),Finset.mem_univ _⟩
    have le := Finset.card_le_card sub
    have lt := Finset.card_lt_univ_of_notMem (show u ∉ S by simp [S])
    rw [Fintype.card_coe] at lt
    have he : R.piPot S ≤ 13 := by
      have e := (((master_charged_restriction_floor M).2 R).2.2 hs u).1
      change _ = _ - R.piPot S at e
      omega
    obtain ⟨T,e,q,dem,sz,eq⟩ := restrictR R S (by omega) (by omega)
    let i : ↥(S : Set R.FVert) := ⟨a,sub (by simp [W])⟩
    let j : ↥(S : Set R.FVert) := ⟨b,sub (by simp [W])⟩
    let k : ↥(S : Set R.FVert) := ⟨c,sub (by simp [W])⟩
    let l : ↥(S : Set R.FVert) := ⟨d,sub (by simp [W])⟩
    refine ih S.card (by omega) T (by omega) ?_ (e i) (e j) (e k) (e l)
      ((dem i).trans ha) ((dem j).trans hb) ((dem k).trans hc) ((dem l).trans hd)
      (e.map_rel_iff.mpr ab) (e.map_rel_iff.mpr ac) (e.map_rel_iff.mpr ad)
      (e.map_rel_iff.mpr bc) (e.map_rel_iff.mpr bd) (e.map_rel_iff.mpr cd)
      (le_trans qa (q i)) sz
    intro K cl cu
    let f : T.FVert ↪ R.FVert := ⟨fun v => (e.symm v).val,fun _ _ h =>
      e.symm.injective (Subtype.ext h)⟩
    rw [← Finset.card_map f]
    apply no7
    · intro v hv w hw ne
      obtain ⟨v,hv',rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨w,hw',rfl⟩ := Finset.mem_map.mp hw
      exact e.symm.map_rel_iff.mpr (cl hv' hw' (fun z => ne (congrArg f z)))
    · intro v hv
      obtain ⟨v,hv',rfl⟩ := Finset.mem_map.mp hv
      have h := dem (e.symm v)
      rw [e.apply_symm_apply] at h
      exact h.symm.trans (cu v hv')
  have tab := triCompare R hh hs a b c ha hb hc ab bc ac
  have tac := triCompare R hh hs a c d ha hc hd ac cd ad
  have tad := triCompare R hh hs a b d ha hb hd ab bd ad
  have lo (v) (av : R.F.Adj a v) : R.charge a ≤ R.charge v := by
    by_cases h : v = b
    · subst v; exact tac.1 _ av bc.ne bd.ne
    by_cases g : v = c
    · subst v; exact tad.1 _ av h cd.ne
    exact tab.1 _ av h g
  have ext (u v) (au : R.F.Adj a u) (av : R.F.Adj a v) (ne : u ≠ v)
      (hv : v ∉ W) : R.F.Adj u v := by
    have := low _ hv
    have := lo _ au
    have := lo _ av
    simp only [W,Finset.mem_insert,Finset.mem_singleton,not_or] at hv
    have ub := hv.2.1
    have uc := hv.2.2.1
    have ud := hv.2.2.2
    by_cases e : u = b
    · subst u
      have := (triCompare R hh hs b c d hb hc hd bc cd bd).1 a ab.symm ac.ne ad.ne
      exact tac.2 _ _ au bc.ne bd.ne av uc ud ne (by omega) (by omega)
    by_cases g : u = c
    · subst u
      have := (triCompare R hh hs c b d hc hb hd bc.symm bd cd).1 a ac.symm ab.ne ad.ne
      exact tad.2 _ _ au e cd.ne av ub ud ne (by omega) (by omega)
    by_cases z : u = d
    · subst u
      have := (triCompare R hh hs d b c hd hb hc bd.symm bc cd.symm).1 a ad.symm ab.ne ac.ne
      exact tab.2 _ _ au e g av ub uc ne (by omega) (by omega)
    have := low u (by simp [W,e,g,z,au.ne'])
    exact tab.2 _ _ au e g av ub uc ne (by omega) (by omega)

  let N := Finset.univ.filter (R.F.Adj a)
  let K := insert a N
  let L := Finset.univ \ K
  have m (u) : u ∈ K ↔ u = a ∨ R.F.Adj a u := by simp [K,N]
  have clW : R.F.IsClique W := by simp [W,ab,ac,ad,bc,bd,cd]
  have clique : R.F.IsClique (K : Set R.FVert) := by
    intro u hu v hv ne
    rcases (m _).mp hu with rfl|au
    · exact ((m _).mp hv).resolve_left ne.symm
    rcases (m _).mp hv with rfl|av
    · exact au.symm
    by_cases e : v ∈ W
    · by_cases g : u ∈ W
      · exact clW g e ne
      · exact (ext _ _ av au ne.symm g).symm
    exact ext _ _ au av ne e
  have k8 : K.card ≤ 8 := by
    let f : R.FVert ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
    rw [← Finset.card_map f]
    apply smallClique M
    intro u hu v hv ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
    exact clique hx hy (fun e => ne (congrArg f e))
  have kq : K.card + R.charge a = 12 := by
    have hd : N.card = deg R.F a := degAll _ _
    unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand at ha
    unfold K
    rw [Finset.card_insert_of_notMem (by simp [N])]
    omega
  have hq (w) (hw : w ∈ K) : (R.charge a : ℤ) ≤ R.charge w := by
    rcases (m w).mp hw with rfl|aw
    · exact le_rfl
    exact Int.ofNat_le.mpr (lo w aw)
  have g := residualExcess R K
  change _ = R.H - R.piPot L at g
  have fl := ((master_charged_restriction_floor M).2 R).2.1 L
  have alt : (L = ∅ ∧ R.piPot L = 0) ∨ 5 ≤ R.piPot L := by
    by_cases z : L = ∅
    · left
      refine ⟨z,?_⟩
      have e := doubleEdges R.F ∅
      simp at e
      simp [z,ProperChargedRestriction.piPot,e]
    have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp z)
    right
    rcases fl with ⟨e,f,i,_⟩
    omega
  have := (((master_charged_restriction_floor M).2 R).2.2 hs a).2
  have ee := edgeCountClique R.F K clique
  have sum := Finset.sum_le_sum hq
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  have spec : K.card = 8 ∧ R.charge a = 4 ∧ L = ∅ ∧
      (∑ w ∈ K, (R.charge w : ℤ)) ≤ 33 := by
    rcases (show K.card = 5 ∨ K.card = 6 ∨ K.card = 7 ∨ K.card = 8
      by omega) with e|e|e|e <;> rw [e] at ee sum <;> rcases alt with ⟨lz,le⟩|alt <;>
      first | omega | exact ⟨e,by omega,lz,by omega⟩
  obtain ⟨k,eq,l,s⟩ := spec
  have un : K = Finset.univ := Finset.eq_univ_of_forall fun v => by
    by_contra ne
    have : v ∈ L := by simp [L,ne]
    simp [l] at this
  have dem (v : R.FVert) : R.cDemand v = (R.charge v : ℤ) - 3 := by
    have ed : K.filter (R.F.Adj v) = K.erase v := by
      ext u
      simp [un,show R.F.Adj v u ↔ u ≠ v from
        ⟨fun h => h.ne',fun h => clique (by simp [un]) (by simp [un]) h.symm⟩]
    have he := congrArg Finset.card ed
    rw [Finset.card_erase_of_mem (by simp [un]),k] at he
    rw [un,degAll] at he
    unfold ProperChargedRestriction.cDemand
    omega
  let J := K.filter R.IsCUnit
  have := no7 J (fun _ hv _ hw => clique (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1) (fun _ h => (Finset.mem_filter.mp h).2)
  have h := Finset.sum_le_sum (s := K) (f := fun v => (5 : ℤ) - if R.IsCUnit v then 1 else 0)
    (g := fun v => (R.charge v : ℤ)) (by
      intro v hv
      have := hq v hv
      split
      · omega
      next hn => unfold ProperChargedRestriction.IsCUnit at hn; rw [dem] at hn; omega)
  rw [Finset.sum_sub_distrib,Finset.sum_const,k,nsmul_eq_mul,Finset.sum_boole] at h
  have eqJ : K.filter (fun v => R.IsCUnit v) = J := by ext; simp [J]
  rw [eqJ] at h
  omega

private lemma noSeven (C : Finset M.Vert) (sz : C.card = 4)
    (dem : ∀ v : R.FVert, R.cDemand v = M.demand v.val - if v.val ∈ C then 1 else 0)
    (K : Finset R.FVert) (cl : R.F.IsClique K) (cu : ∀ v ∈ K, R.IsCUnit v) :
    K.card ≤ 6 := by
  classical
  let g : R.FVert ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
  let L := K.map g
  have data (v) (hv : v ∈ L \ C) : M.IsUnitVert v := by
    obtain ⟨h,nc⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    change w.val ∉ C at nc
    have he := dem w
    simp [nc] at he
    exact he.symm.trans (cu w hw)
  have adj : M.Y.IsClique (↑(L \ C) : Set M.Vert) := by
    intro a ha b hb ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp ha).1
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hb).1
    exact cl hu hv (fun e => ne (congrArg g e))
  by_contra! h
  have lt : 3 ≤ (L \ C).card := by
    have := Finset.le_card_sdiff C L
    unfold L at *
    rw [Finset.card_map] at *
    omega
  obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq lt
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨a,ha,b,hb,au,bu,ne⟩ := pick3 U card u hu
  have z := (unit_sites_matching M).1 u (data _ (sub hu))
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at z
  exact ne (congrArg Subtype.val (@Subsingleton.elim _ z
    ⟨a,data _ (sub ha),adj (sub hu) (sub ha) au.symm⟩
    ⟨b,data _ (sub hb),adj (sub hu) (sub hb) bu.symm⟩))

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
  (x : M.Vert) (C : Finset M.Vert)

private lemma blockBound (h : Block M x C) (sz : C.card = 4)
    (R : ProperChargedRestriction M) (sub : C ⊆ R.fVerts)
    (dem : ∀ v : R.FVert, R.cDemand v = M.demand v.val - if v.val ∈ C then 1 else 0)
    (hh : R.H ≤ 13) (a : R.FVert) (ha : a.val ∈ C) : R.charge a ≤ 1 := by
  by_contra! qa
  obtain ⟨b,hb,c,hc,d,hd,ba,ca,da,bc,bd,cd⟩ := otherThree M C a.val h.size
  have cu (v : R.FVert) (hv : v.val ∈ C) : R.IsCUnit v := by
    rw [ProperChargedRestriction.IsCUnit,dem,show M.demand v.val = 2 from (h.sub _ hv).1,ite_eq_left hv]
    rfl
  exact fourUnit R hh (noSeven R C sz dem) a ⟨b,sub hb⟩ ⟨c,sub hc⟩ ⟨d,sub hd⟩
    (cu _ ha) (cu _ hb) (cu _ hc) (cu _ hd)
    (h.cl ha hb ba.symm) (h.cl ha hc ca.symm) (h.cl ha hd da.symm)
    (h.cl hb hc bc) (h.cl hb hd bd) (h.cl hc hd cd) qa

private lemma notUnit (v : M.Vert) (h : M.IsDoubleVert v) : ¬ M.IsUnitVert v := by
  unfold LoadedMinFailure.IsDoubleVert at h
  simp [LoadedMinFailure.IsUnitVert,h]

private lemma uniformOrHigh (h : Block M x C) :
    (∀ v ∈ C, M.load v = M.load x) ∨ (∀ v ∈ C, M.load x < M.load v) := by
  classical
  by_cases ex : ∃ r ∈ C, M.load x = M.load r
  · left
    obtain ⟨r,hr,eq⟩ := ex
    obtain ⟨t,xt,_,nt,miss⟩ := blockPrivate M x C h
    intro j hj
    have le := blockMin M x C h j (h.sub _ hj).2 (notUnit M _ (h.sub _ hj).1)
    by_contra hn
    have jr : j ≠ r := fun e => hn (e.symm ▸ eq.symm)
    obtain ⟨k,hk,kj,kr⟩ := twoOthers M x C h j r
    exact noMixed M x r j k t h.unit eq (by omega) (h.sub _ hj).1 (h.sub _ hk).1
      (h.sub _ hj).2 (h.sub _ hk).2 (h.sub _ hr).2 xt (h.cl hj hr jr)
      (h.cl hk hr kr) (h.cl hj hk kj.symm) (fun e => nt (e ▸ hr)) (miss _ hr)
      (fun e => nt (e ▸ hj)) (fun e => nt (e ▸ hk))
  · right
    intro v hv
    exact lt_of_le_of_ne (blockMin M x C h v (h.sub _ hv).2 (notUnit M _ (h.sub _ hv).1))
      (fun e => ex ⟨_,hv,e⟩)

private lemma noHigher (h : Block M x C) (sz : C.card = 4)
    (gt : ∀ v ∈ C, M.load x < M.load v) : False := by
  classical
  let B : Finset M.Vert := {x}
  have hf : failed M (Finset.univ \ B) (markedQ M B C) := by
    apply markStep M ∅ C x (by simp) (by simp) _ h.cl
    · exact fun v hv => ⟨(h.sub _ hv).2,by simpa [markedQ] using gt _ hv⟩
    · simpa [show markedQ M ∅ ∅ = M.load from by ext; simp [markedQ]] using initial M
  obtain ⟨R,A,hm,hoff,q,_,dem,hl,hs,le⟩ := markedCore M B C (by simp [B]) (by simp [B]) hf
    (fun v hv => ⟨x,by simp [B],(h.sub _ hv).2.symm⟩)
  have nx : x ∉ A := fun e => hoff x e (by simp [B])
  have cr : R.fVerts.filter (· ∈ C) = C \ A := by
    ext v
    have ne (hv : v ∈ C) := (h.sub _ hv).2.ne'
    simp only [Finset.mem_filter,hm,B,Finset.mem_singleton,Finset.mem_sdiff]
    grind
  rw [cr] at le
  simp only [B,Finset.card_singleton,Finset.sum_singleton] at le
  have empty : A = ∅ := by
    by_contra hn
    have hp := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
      A (Finset.ne_empty_iff_nonempty.mp hn)
      (by simpa only [Fintype.card_coe] using Finset.card_lt_univ_of_notMem nx)
    have := Finset.le_card_sdiff A C
    have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hn)
    unfold excessCapK at hp
    omega
  subst A
  simp only [B,Finset.mem_singleton,Finset.notMem_empty,not_false_eq_true,and_true] at hm
  simp only [Finset.filter_empty,Finset.card_empty,Nat.cast_zero,sub_zero] at dem
  have hp : M.potential ∅ = 0 := by
    have e := doubleEdges M.Y ∅
    simp at e
    simp [LoadedMinFailure.potential,e]
  rw [hp,Finset.sdiff_empty,sz] at le
  have hh : R.H ≤ 13 := by omega
  have sub : C ⊆ R.fVerts := fun v hv => (hm _).mpr (h.sub _ hv).2.ne'
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  let a : R.FVert := ⟨y,sub hy⟩
  have cu (v : R.FVert) (hv : v.val ∈ C) : R.IsCUnit v := by
    rw [ProperChargedRestriction.IsCUnit,dem,show M.demand v.val = 2 from (h.sub _ hv).1,ite_eq_left hv]
    rfl
  have pq (v : R.FVert) (hv : v.val ∈ C) : R.charge v = M.load v.val := by
    rw [q]
    simp [markedQ,B,Finset.card_filter,-Finset.sum_boole,(h.sub _ hv).2.symm,hv]
  have qa : R.charge a = 1 := by
    have bb := blockBound M x C h sz R sub dem hh a hy
    have := gt y hy
    rw [pq _ hy] at bb ⊢
    change M.load y ≤ 1 at bb
    change M.load y = 1
    omega
  let N := Finset.univ.filter (R.F.Adj a)
  have cl : R.F.IsClique N := by
    intro u hu v hv ne
    have au := (Finset.mem_filter.mp hu).2
    have av := (Finset.mem_filter.mp hv).2
    by_cases e : M.Y.Adj x u.val ∧ M.Y.Adj x v.val
    · exact blockCommon M x C h y hy _ _ e.1 e.2 au av (fun he => ne (Subtype.ext he))
    have bound : R.charge u + R.charge v ≤ 11 := by
      have := ((bounds M).2.2 u.val).2
      have := ((bounds M).2.2 v.val).2
      rw [q,q]
      simp only [markedQ,B,Finset.card_filter,Finset.sum_singleton,adj_comm (v := x)]
      split_ifs <;> first | omega | tauto
    have sub' : 2 ≤ ((C.erase y).erase u.val |>.erase v.val).card := by
      by_cases both : u.val ∈ C ∧ v.val ∈ C
      · exact (e ⟨(h.sub _ both.1).2,(h.sub _ both.2).2⟩).elim
      have := Finset.pred_card_le_card_erase (s := C) (a := y)
      have := Finset.pred_card_le_card_erase (s := C.erase y) (a := u.val)
      have := Finset.pred_card_le_card_erase (s := (C.erase y).erase u.val) (a := v.val)
      by_cases uu : u.val ∈ C
      · have vv : v.val ∉ C := fun hv => both ⟨uu,hv⟩
        rw [Finset.erase_eq_of_notMem (by simp [vv])]
        omega
      · rw [Finset.erase_eq_of_notMem (show u.val ∉ C.erase y by simp [uu])]
        have := Finset.pred_card_le_card_erase (s := C.erase y) (a := v.val)
        omega
    obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp sub'
    simp only [Finset.mem_erase] at hb hc
    let i : R.FVert := ⟨b,sub hb.2.2.2⟩
    let j : R.FVert := ⟨c,sub hc.2.2.2⟩
    have tc := triCompare R hh hs a i j (cu _ hy) (cu _ hb.2.2.2) (cu _ hc.2.2.2)
      (h.cl hy hb.2.2.2 hb.2.2.1.symm) (h.cl hb.2.2.2 hc.2.2.2 bc)
      (h.cl hy hc.2.2.2 hc.2.2.1.symm)
    have ub : u ≠ i := fun z => hb.2.1 (congrArg Subtype.val z.symm)
    have uc : u ≠ j := fun z => hc.2.1 (congrArg Subtype.val z.symm)
    have vb : v ≠ i := fun z => hb.1 (congrArg Subtype.val z.symm)
    have vc : v ≠ j := fun z => hc.1 (congrArg Subtype.val z.symm)
    have := tc.1 _ au ub uc
    have := tc.1 _ av vb vc
    exact tc.2 _ _ au ub uc av vb vc ne (by omega) (by omega)
  let g : R.FVert ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
  have card := smallClique M (N.map g) (by
    intro u hu v hv ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
    exact cl hi hj (fun e => ne (congrArg g e)))
  rw [Finset.card_map,show N.card = deg R.F a from degAll _ _] at card
  have := cu a hy
  unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand at this
  omega

private lemma liftPot (R : ProperChargedRestriction M) (F : Finset M.Vert) (sub : F ⊆ R.fVerts)
    (c : M.Vert → ℤ) (hc : ∀ v : R.FVert, R.cDemand v = c v.val) :
    let U := Finset.univ.filter (fun v : R.FVert => v.val ∈ F)
    U.card = F.card ∧ R.piPot U =
      4 * (F.card : ℤ) + (∑ v ∈ F, c v) - (inducedEdges M.Y F : ℤ) := by
  classical
  intro U
  let g : R.FVert ↪ M.Vert := ⟨Subtype.val,Subtype.val_injective⟩
  have m : U.map g = F := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
      exact (Finset.mem_filter.mp hv).2
    · intro hw
      exact Finset.mem_map.mpr ⟨⟨w,sub hw⟩,by simp [U,hw],rfl⟩
  have cu : U.card = F.card := by rw [← m,Finset.card_map]
  have edge : inducedEdges R.F U = inducedEdges M.Y F := by
    have e := doubleEdges M.Y F
    rw [← m,Finset.sum_map] at e
    have hh (w : R.FVert) : ((U.map g).filter (M.Y.Adj (g w))).card =
        (U.filter (R.F.Adj w)).card := by
      rw [Finset.filter_map,Finset.card_map]
      rfl
    simp_rw [hh] at e
    rw [m,← doubleEdges] at e
    omega
  refine ⟨cu,?_⟩
  rw [ProperChargedRestriction.piPot,cu,edge]
  simp_rw [hc]
  rw [← m, Finset.sum_map]
  rfl

private lemma singleFloor (r t : M.Vert) (hx : M.IsUnitVert x)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) (xr : M.Y.Adj x r) (xt : M.Y.Adj x t)
    (nr : ¬ M.IsUnitVert r) (nt : ¬ M.IsUnitVert t)
    (A : Finset M.Vert) (xa : x ∈ A) (ra : r ∉ A) (ta : t ∉ A) (sz : 4 ≤ A.card) :
    17 ≤ M.potential A ∧ (M.potential A ≤ 17 → ∀ v ∈ A, M.IsUnitVert v → ¬ M.Y.Adj x v) := by
  classical
  by_cases iso : M.IsIsolatedUnit x
  · exact ⟨isolatedFloor M x r t iso rt nrt xr xt A xa ra ta sz,fun _ v _ => iso.2 v⟩
  obtain ⟨y,hy,xy⟩ : ∃ y, M.IsUnitVert y ∧ M.Y.Adj x y := by
    by_contra! h; exact iso ⟨hx,h⟩
  obtain ⟨R,m,_,d,_⟩ := deleteMatched M x y r t hx hy xy
    (fun e => nr (e ▸ hy)) (fun e => nt (e ▸ hy)) rt nrt xr xt
  let S := A.erase x
  let F := S.erase y
  have sub : F ⊆ R.fVerts := by
    intro v hv
    simp only [F,S,Finset.mem_erase] at hv
    exact (m v).mpr ⟨hv.2.1,hv.1,fun e => ra (e ▸ hv.2.2),fun e => ta (e ▸ hv.2.2)⟩
  let U := Finset.univ.filter (fun v : R.FVert => v.val ∈ F)
  obtain ⟨cs,he⟩ := liftPot M R F sub (fun v => M.demand v -
    (if M.Y.Adj x v then 1 else 0) - if M.Y.Adj y v then 1 else 0) d
  change U.card = _ at cs
  change R.piPot U = _ at he
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at he
  have eq (z : M.Vert) : (∑ v ∈ F, (if M.Y.Adj z v then (1 : ℤ) else 0)) =
      (F.filter (M.Y.Adj z)).card := by rw [Finset.sum_boole]
  rw [eq,eq] at he
  have fl := ((master_charged_restriction_floor M).2 R).2.1 U
  have step := potInsert M x S (by simp [S])
  rw [show insert x S = A from Finset.insert_erase xa,show M.demand x = 1 from hx] at step
  have ss : S.card = A.card - 1 := Finset.card_erase_of_mem xa
  have ny : y ∉ F := by simp [F]
  by_cases ya : y ∈ A
  · have ys : y ∈ S := Finset.mem_erase.mpr ⟨xy.ne',ya⟩
    have fs : insert y F = S := Finset.insert_erase ys
    have cf : F.card = S.card - 1 := Finset.card_erase_of_mem ys
    have p := potInsert M y F ny
    rw [fs,show M.demand y = 1 from hy] at p
    have q : (S.filter (M.Y.Adj x)).card = (F.filter (M.Y.Adj x)).card + 1 := by
      rw [← fs,Finset.filter_insert,ite_eq_left xy,Finset.card_insert_of_notMem (by simp [ny])]
    unfold LoadedMinFailure.potential at p step ⊢
    have := fl.2.1
    have := fl.2.2.1
    omega
  · have fs : F = S := Finset.erase_eq_of_notMem (by simp [S,ya])
    rw [fs] at cs he
    have := fl.2.2.1 (by omega)
    unfold LoadedMinFailure.potential at step ⊢
    refine ⟨by omega,?_⟩
    intro _ v hv uv xv
    have match1 := (unit_sites_matching M).1 x hx
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at match1
    have ve : v = y := congrArg Subtype.val (match1.elim ⟨v,uv,xv⟩ ⟨y,hy,xy⟩)
    exact ya (ve ▸ hv)
end

section
open Polynomial
variable {R : Type*} [CommRing R]

-- The vanishing coefficients of (X − Y) F(X) G(Y) z identify consecutive entries
-- on each diagonal. Its endpoints compare the two monic products.
private lemma diagProd (F G : R[X]) (a b : ℕ) (lt : b < a)
    (fd : F.natDegree ≤ a) (gd : G.natDegree ≤ b)
    (fa : F.coeff a = 1) (gb : G.coeff b = 1)
    (z : R)
    (zero : ∀ i ≤ a, ∀ j ≤ b,
      (((X - C X) * ((F.map (C : R →+* R[X])) * C (G * C z))).coeff i).coeff j = 0) :
    F * C z = X ^ (a-b) * (G * C z) := by
  have e (i j) (hi : i < a) (hj : j < b) :
      F.coeff i * (G * C z).coeff (j+1) = F.coeff (i+1) * (G * C z).coeff j := by
    have h := zero (i+1) hi (j+1) hj
    simpa [-map_mul,sub_mul,coeff_X_mul,coeff_C_mul,coeff_mul_C,coeff_map,sub_eq_zero] using h
  have e0 (i) (hi : i < a) : F.coeff i * (G * C z).coeff 0 = 0 := by
    have h := zero (i+1) hi 0 (Nat.zero_le _)
    simpa [-map_mul,sub_mul,coeff_X_mul,coeff_C_mul,coeff_mul_C,coeff_map] using h
  have step (i j) (hi : i ≤ a) (hj : j ≤ b) :
      F.coeff i * (G * C z).coeff j =
        if a ≤ i+j then (G * C z).coeff (i+j-a) else 0 := by
    induction j generalizing i with
    | zero =>
      by_cases h : i = a
      · simp [h,fa]
      · simpa [show ¬a ≤ i by omega] using e0 i (by omega)
    | succ j ih =>
      by_cases h : i = a
      · simp [h,fa]
      rw [e _ _ (by omega) (by omega),ih _ (by omega) (by omega),show i+1+j = i+(j+1) by omega]
  ext i
  rw [coeff_mul_C,coeff_X_pow_mul']
  by_cases hi : i ≤ a
  · have h := step i b hi le_rfl
    simp only [coeff_mul_C,gb,one_mul,show a ≤ i+b ↔ a-b ≤ i by omega,show i+b-a=i-(a-b) by omega] at h
    simpa only [coeff_mul_C] using h
  · rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree < i by omega),
      ite_eq_left (by omega),coeff_mul_C,coeff_eq_zero_of_natDegree_lt (show G.natDegree < i-(a-b) by omega)]
end

section
open Polynomial
variable {A R : Type*} [CommRing R] [Algebra ℚ R]

private lemma vanishEval [Fintype A] (a : A → ℕ) (x y : A) (v : A → R[X][X])
    (hx : v x = X) (hy : v y = C X)
    (hz : ∀ w, w ≠ x → w ≠ y → v w ^ (a w + 1) = 0)
    (P : MvPolynomial A ℚ) (hf : CapFails a P) :
    ∀ i ≤ a x, ∀ j ≤ a y, (((MvPolynomial.aeval v) P).coeff i).coeff j = 0 := by
  have hp := (capFails_iff_coeff_zero.2.1 a P).mpr hf
  clear hf
  unfold cappedIdeal at hp
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => intro i hi j hj; simp [h i hi j hj,k i hi j hj]
  | mem u hu =>
    obtain ⟨w,rfl⟩ := hu
    intro i hi j hj
    rw [map_pow,MvPolynomial.aeval_X]
    by_cases e : w = x
    · subst w; simp [hx,coeff_X_pow,show i ≠ a x + 1 by omega]
    by_cases d : w = y
    · subst w; rw [hy,← map_pow,coeff_C]; split <;> simp [coeff_X_pow,show j ≠ a y + 1 by omega]
    simp [hz w e d]
  | smul r p _ h =>
    intro i hi j hj
    rw [smul_eq_mul,map_mul,coeff_mul,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro n hn
    have := Finset.mem_antidiagonal.mp hm
    have := Finset.mem_antidiagonal.mp hn
    rw [h m.2 (by omega) n.2 (by omega),mul_zero]

end

section
variable {A B : Type*} [Fintype A] [Fintype B]
-- Split off all edges incident to the one missing vertex, up to orientation sign.
private lemma evalStar {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ↪g H) (x : B) (hx : x ∉ Set.range f)
    (full : ∀ y, y ≠ x → y ∈ Set.range f)
    (ω : EdgeOrientation G) (η : EdgeOrientation H)
    {R : Type*} [CommRing R] [Algebra ℚ R] (v : B → R) :
    let p := (MvPolynomial.aeval v) (graphPolynomial H η)
    let q := (∏ a : {a : A // H.Adj x (f a)}, (v x - v (f a.val))) *
        (MvPolynomial.aeval (v ∘ f)) (graphPolynomial G ω)
    p = q ∨ p = -q := by
  classical
  let S := {a : A // H.Adj x (f a)}
  let j : S → H.edgeSet := fun a => ⟨s(f a.val, x), a.property.symm⟩
  let e : G.edgeSet ⊕ S → H.edgeSet := Sum.elim f.mapEdgeSet j
  have en (a : G.edgeSet) : x ∉ (f.mapEdgeSet a).val := by
    rcases a with ⟨a,h⟩
    induction a using Sym2.ind with
    | _ y z =>
      change x ∉ s(f y,f z)
      rintro h'
      rcases Sym2.mem_iff.mp h' with h'|h'
      · exact hx ⟨y,h'.symm⟩
      · exact hx ⟨z,h'.symm⟩
  have ej (a : S) : x ∈ (j a).val := Sym2.mem_mk_right _ _
  have bij : Function.Bijective e := by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (f.mapEdgeSet.injective h)
      · exact (en a ((show f.mapEdgeSet a = j b from h).symm ▸ ej b)).elim
      · exact (en b ((show j a = f.mapEdgeSet b from h) ▸ ej a)).elim
      · have eq : s(f a.val,x) = s(f b.val,x) := congrArg Subtype.val h
        exact congrArg Sum.inr (Subtype.ext (f.injective (by rcases Sym2.eq_iff.mp eq with h|h; exact h.1; exact h.1.trans h.2)))
    · rintro ⟨p,h⟩
      induction p using Sym2.ind with
      | _ y z =>
        change H.Adj y z at h
        by_cases hy : y = x
        · subst y
          obtain ⟨a,rfl⟩ := full z h.ne'
          exact ⟨.inr ⟨a,h⟩,Subtype.ext Sym2.eq_swap⟩
        obtain ⟨a,rfl⟩ := full y hy
        by_cases hz : z = x
        · subst z
          exact ⟨.inr ⟨a,h.symm⟩,rfl⟩
        obtain ⟨b,rfl⟩ := full z hz
        exact ⟨.inl ⟨s(a,b),f.map_rel_iff.mp h⟩,rfl⟩
  let p (d : H.edgeSet) := v (η.chooseDart d).fst - v (η.chooseDart d).snd
  let q : G.edgeSet ⊕ S → R :=
    Sum.elim (fun a => v (f (ω.chooseDart a).fst) - v (f (ω.chooseDart a).snd)) (fun a => v x - v (f a.val))
  have cmp (d : H.edgeSet) (a b : B) (hd : d.val = s(a,b)) :
      p d = v a - v b ∨ p d = -(v a - v b) := by
    rcases Sym2.eq_iff.mp ((η.edge_eq d).trans hd) with ⟨h,l⟩|⟨h,l⟩ <;>
      simp [p,h,l,neg_sub]
  have signs := signProd (fun a => p (e a)) q (by
    rintro (d | d)
    · exact cmp (f.mapEdgeSet d) (f (ω.chooseDart d).fst) (f (ω.chooseDart d).snd)
        (congrArg (Sym2.map f) (ω.edge_eq d).symm)
    · exact cmp (j d) x (f d.val) Sym2.eq_swap)
  rw [Fintype.prod_equiv (Equiv.ofBijective e bij) (fun a => p (e a)) p (fun _ => rfl),
    Fintype.prod_sum_type,mul_comm] at signs
  simp only [graphPolynomial,map_prod,map_sub,MvPolynomial.aeval_X]
  exact signs
end

section
open Polynomial
variable {A : Type*} [Fintype A]

private lemma signMul {R : Type*} [CommRing R] {a b c d : R}
    (h : a = b * c ∨ a = -(b * c)) (k : c = d ∨ c = -d) :
    a = b * d ∨ a = -(b * d) := by
  rcases h with h|h <;> rcases k with k|k <;> simp [h,k]

-- Work over the capped exterior algebra. Cancel the common monic factors
-- before evaluating the positive degree difference at zero.
set_option maxHeartbeats 600000 in
private lemma contactAux (G : SimpleGraph A) (a : A → ℕ) (x y : A) (xy : G.Adj x y)
    (hf : GraphCapFails G a) (px : deg G x = a x + 1) (py : deg G y = a y + 1)
    (lt : a y < a x)
    (E : Finset A) (em : ∀ i, i ∈ E ↔ i ≠ x ∧ i ≠ y)
    (K : Finset ↥E) (ck : ∀ i ∈ K, G.Adj x i.val ∧ G.Adj y i.val)
    {R : Type*} [CommRing R] [Algebra ℚ R] (z : ↥E → R)
    (nil : ∀ i, z i ^ (a i.val + 1) = 0)
    (ω : EdgeOrientation (G.induce (E : Set A))) :
    (∏ w ∈ (Finset.univ.filter (fun w : ↥E => G.Adj x w.val)) \ K, z w) *
      MvPolynomial.aeval z (graphPolynomial (G.induce (E : Set A)) ω) = 0 := by
  classical
  let H := G.induce (E : Set A)
  let T := {v : A // v ≠ x}
  let J := G.induce {v | v ≠ x}
  let j : T := ⟨y,xy.ne'⟩
  let f : J ↪g G := { toFun := Subtype.val, inj' := Subtype.val_injective, map_rel_iff' := Iff.rfl }
  let g : H ↪g J :=
    { toFun := fun w => ⟨w.val,((em _).mp w.property).1⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun w : T => w.val) h)
      map_rel_iff' := Iff.rfl }
  let v (i : A) : R[X][X] :=
    if hi : i ∈ E then C (C (z ⟨i,hi⟩)) else if i = x then X else C X
  have vx : v x = X := by simp [v,em]
  have vy : v y = C X := by simp [v,em,xy.ne']
  have ve (w : ↥E) : v w.val = C (C (z w)) := by simp [v,w.property]
  have hz (w) (wx : w ≠ x) (wy : w ≠ y) : v w ^ (a w + 1) = 0 := by
    let u : ↥E := ⟨w,(em _).mpr ⟨wx,wy⟩⟩
    rw [show v w = _ from ve u,← map_pow,← map_pow,show z u ^ (a w + 1) = 0 from ?_,map_zero,map_zero]
    exact nil u
  let N (u : A) := Finset.univ.filter (fun w : ↥E => G.Adj u w.val)
  let L (S : Finset ↥E) : R[X] := ∏ i ∈ S, (X - C (z i))
  have mono (S) : (L S).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have card (u w) (e : u = x ∧ w = y ∨ u = y ∧ w = x) (uw : G.Adj u w)
      (d : deg G u = a u + 1) : (N u).card = a u := by
    let h : ↥E ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
    have eq : Finset.univ.filter (G.Adj u) = insert w ((N u).map h) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_map]
      constructor
      · intro hi
        by_cases iw : i = w
        · exact Or.inl iw
        have ie : i ∈ E := (em _).mpr (by have := hi.ne'; grind)
        exact Or.inr ⟨⟨i,ie⟩,by simp [N,hi],rfl⟩
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact uw
        exact (Finset.mem_filter.mp hi).2
    have wn : w ∉ (N u).map h := by
      intro hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
      have := (em _).mp i.property
      change u = x ∧ i.val = y ∨ u = y ∧ i.val = x at e
      tauto
    have := congrArg Finset.card eq
    rw [degAll,Finset.card_insert_of_notMem wn,Finset.card_map] at this
    omega
  have nx := card x y (Or.inl ⟨rfl,rfl⟩) xy px
  have ny := card y x (Or.inr ⟨rfl,rfl⟩) xy.symm py
  let P := graphPolynomial H ω
  let p := MvPolynomial.aeval z P
  have vanish : L (N x) * C p = X ^ (a x-a y) * (L (N y) * C p) := by
    by_cases nt : Nontrivial R
    case neg =>
      have := not_nontrivial_iff_subsingleton.mp nt
      exact Subsingleton.elim _ _
    have dn (S) : (L S).natDegree = S.card := by
      unfold L
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp
    have dx := (dn _).trans nx
    have dy := (dn _).trans ny
    apply diagProd _ _ _ _ lt dx.le dy.le (dx ▸ (mono _).coeff_natDegree) (dy ▸ (mono _).coeff_natDegree)
    have es := evalStar f x (by rintro ⟨u,h⟩; exact u.property h)
      (fun w hw => ⟨⟨w,hw⟩,rfl⟩) (orientation J) (orientation G) v
    have et := evalStar g j (by
      rintro ⟨u,h⟩; exact ((em _).mp u.property).2 (congrArg Subtype.val h)) (by
      intro w hw
      exact ⟨⟨w.val,(em _).mpr ⟨w.property,fun e => hw (Subtype.ext e)⟩⟩,rfl⟩) ω (orientation J) (v ∘ f)
    have first : (∏ w : {i : T // G.Adj x (f i)}, (v x - v (f w.val))) =
        (X - C X) * (L (N x)).map C := by
      unfold L
      rw [vx,Polynomial.map_prod]
      symm
      let U := {i : T // G.Adj x (f i)}
      let u : U := ⟨j,xy⟩
      rw [← Finset.mul_prod_erase _ (fun w : U => X - v (f w.val)) (Finset.mem_univ u)]
      congr 1
      · rw [show f u.val = y from rfl,vy]
      refine Finset.prod_bij (fun w hw => (⟨g w,(Finset.mem_filter.mp hw).2⟩ : U)) ?_ ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_erase.mpr ⟨fun e => ((em _).mp w.property).2
          (congrArg (fun i : U => i.val.val) e),Finset.mem_univ _⟩
      · exact fun _ _ _ _ e => Subtype.ext (congrArg (fun i : U => i.val.val) e)
      · intro w hw
        have wy : w.val.val ≠ y := fun e => (Finset.mem_erase.mp hw).1 (Subtype.ext (Subtype.ext e))
        exact ⟨⟨w.val.val,(em _).mpr ⟨w.val.property,wy⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.property⟩,rfl⟩
      · intro w _
        simp [show f (g w) = w.val from rfl,ve]
    have second : (∏ w : {i : ↥E // J.Adj j (g i)}, ((v ∘ f) j - (v ∘ f) (g w.val))) =
        C (L (N y)) := by
      unfold L
      erw [map_prod,Finset.prod_subtype (N y) (p := fun i => J.Adj j (g i))
        (by intro i; simp [N]; rfl)]
      exact Finset.prod_congr rfl fun w _ => by
        change v y - v w.val.val = _
        rw [vy,ve,map_sub]
    have final : MvPolynomial.aeval ((v ∘ f) ∘ g) P = C (C p) := by
      simp only [P,graphPolynomial,map_prod,map_sub,MvPolynomial.aeval_X,Function.comp_apply,
        show ∀ w, f (g w) = w.val from fun _ => rfl,ve,p]
    have h := vanishEval a x y v vx vy hz _ (hf (orientation G))
    dsimp only at es et
    erw [first] at es
    erw [second,show MvPolynomial.aeval ((v ∘ f) ∘ g) (graphPolynomial H ω) = _ from final] at et
    intro i hi k hk
    specialize h i hi k hk
    have es' : MvPolynomial.aeval v (graphPolynomial G (orientation G)) =
        (X - C X) * ((L (N x)).map C * C (L (N y) * C p)) ∨
        MvPolynomial.aeval v (graphPolynomial G (orientation G)) =
        -((X - C X) * ((L (N x)).map C * C (L (N y) * C p))) := by
      rw [map_mul C (L (N y)) (C p)]
      rw [← mul_assoc (X - C X)]
      exact signMul es et
    rcases es' with e|e
    · rw [e] at h; exact h
    · rw [e,coeff_neg,coeff_neg,neg_eq_zero] at h; exact h
  let S := N x \ K
  have factor (U : Finset ↥E) (h : K ⊆ U) : L U = L K * L (U \ K) := by
    unfold L
    erw [mul_comm,Finset.prod_sdiff h]
  rw [factor (N x) (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ck _ hw).1⟩),
    factor (N y) (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ck _ hw).2⟩),
    mul_assoc,mul_assoc (L K),mul_left_comm _ (L K)] at vanish
  have h := (mono K).isRegular.1 vanish
  have r := congrArg (Polynomial.eval 0) h
  have hh : (∏ w ∈ S, -z w) * p = 0 := by
    simpa [L,S,eval_prod,zero_pow (show a x - a y ≠ 0 by omega)] using r
  have h0 : (∏ w ∈ S, z w) * p = 0 := by
    erw [Finset.prod_neg,mul_assoc] at hh
    exact (IsUnit.mul_right_eq_zero (isUnit_one.neg.pow _)).mp hh
  exact h0

-- Transfer the product identity to a failure with one extra charge at
-- each exterior neighbor of x outside K.
private lemma contact (G : SimpleGraph A) (a : A → ℕ) (x y : A) (xy : G.Adj x y)
    (hf : GraphCapFails G a) (px : deg G x = a x + 1) (py : deg G y = a y + 1)
    (lt : a y < a x) (pos : ∀ i, 1 ≤ a i)
    (E : Finset A) (em : ∀ i, i ∈ E ↔ i ≠ x ∧ i ≠ y)
    (K : Finset ↥E) (ck : ∀ i ∈ K, G.Adj x i.val ∧ G.Adj y i.val) :
    GraphCapFails (G.induce (E : Set A)) (fun w =>
      a w.val - if G.Adj x w.val ∧ w ∉ K then 1 else 0) := by
  classical
  let H := G.induce (E : Set A)
  let b (w : ↥E) := a w.val
  let I := cappedIdeal b
  let R := MvPolynomial ↥E ℚ ⧸ I
  let m := Ideal.Quotient.mkₐ ℚ I
  let z (i : ↥E) : R := m (MvPolynomial.X i)
  let N (u : A) := Finset.univ.filter (fun w : ↥E => G.Adj u w.val)
  intro ω t ht
  let P := graphPolynomial H ω
  let p := m P
  let S := N x \ K
  have h0 : (∏ w ∈ S, z w) * p = 0 := by
    have h := contactAux G a x y xy hf px py lt E em K ck z (by
      intro u
      unfold z
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨u,rfl⟩)) ω
    have he : MvPolynomial.aeval z = m := by ext; simp [z]
    rw [he] at h
    exact h
  let l := ∑ w ∈ S, Finsupp.single w (1 : ℕ)
  have mon : (∏ w ∈ S, (MvPolynomial.X w : MvPolynomial ↥E ℚ)) = MvPolynomial.monomial l 1 := by
    unfold l
    induction S using Finset.induction_on with
    | empty => simp
    | @insert w s hw ih =>
      rw [Finset.prod_insert hw,Finset.sum_insert hw,ih,MvPolynomial.X,MvPolynomial.monomial_mul_monomial,one_mul]
  have mem : MvPolynomial.monomial l 1 * P ∈ I := by
    rw [← mon]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul,map_prod]
    exact h0
  have he := (capFails_iff_coeff_zero.2.1 b _).mp mem (l+t) (by
    intro w
    have eq : l w = if w ∈ S then 1 else 0 := by
      simp [l,Finsupp.single_apply]
    rw [add_apply,eq]
    have := pos w.val
    have hw := ht w
    simp only [S,N,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,b]
    dsimp only at hw
    split <;> split at hw <;> first | contradiction | omega)
  rw [MvPolynomial.coeff_monomial_mul,one_mul] at he
  exact he
end

section
open MvPolynomial Finset
variable {A : Type*} [Fintype A]
-- Use the simple-to-multigraph translation from LowerNeighbor, allowing
-- suppression at an arbitrary common clique.
private noncomputable def simpleMulti (G : SimpleGraph A) : MultiGraph A where
  mult u v := if G.Adj u v then 1 else 0
  symm u v := by rw [adj_comm]
  loopless v := by simp

private lemma multiPoly (G : SimpleGraph A) (r : A → A → Prop)
    (hr : ∀ u v : A, u ≠ v → (r u v ↔ ¬ r v u)) :
    ∃ ω : EdgeOrientation G, graphPolynomial G ω =
      ∏ p : {z : A × A // z.1 ≠ z.2 ∧ r z.1 z.2},
        (X p.1.1 - X p.1.2) ^ (simpleMulti G).mult p.1.1 p.1.2 := by
  classical
  let P := {z : A × A // z.1 ≠ z.2 ∧ r z.1 z.2}
  let R := {p : P // G.Adj p.1.1 p.1.2}
  let f : R → G.edgeSet := fun p => ⟨s(p.1.1.1,p.1.1.2),p.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨⟨u,v⟩,hn,hu⟩,h⟩ ⟨⟨⟨w,z⟩,hm,hw⟩,g⟩ he
      have he' : s(u,v) = s(w,z) := congrArg Subtype.val he
      rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact ((hr _ _ hn).mp hu hw).elim
    · rintro ⟨e,he⟩
      induction e using Sym2.ind with
      | _ u v =>
        change G.Adj u v at he
        by_cases h : r u v
        · exact ⟨⟨⟨(u,v),he.ne,h⟩,he⟩,rfl⟩
        · exact ⟨⟨⟨(v,u),he.ne.symm,(hr _ _ he.ne.symm).mpr h⟩,he.symm⟩,
            Subtype.ext (Sym2.eq_swap ..)⟩
  let e := Equiv.ofBijective f hf
  let ω : EdgeOrientation G := {
    chooseDart := fun a => ⟨(e.symm a).1.1,(e.symm a).2⟩
    edge_eq := fun a => congrArg Subtype.val (e.apply_symm_apply a) }
  refine ⟨ω,?_⟩
  rw [graphPolynomial,← Equiv.prod_comp e]
  simp only [ω,Equiv.symm_apply_apply,simpleMulti]
  rw [← prod_subtype (univ.filter fun p : P => G.Adj p.1.1 p.1.2)
    (p := fun p : P => G.Adj p.1.1 p.1.2) (by simp)
    (fun p => (X p.1.1 - X p.1.2 : MvPolynomial A ℚ)),prod_filter]
  refine prod_congr rfl fun p _ => ?_
  split_ifs <;> simp_all only [pow_one,pow_zero]

private lemma toMulti (G : SimpleGraph A) (a : A → ℕ) (h : GraphCapFails G a) :
    multiGraphCapFails (simpleMulti G) (fun u => (a u : ℤ)) := by
  intro r hr
  obtain ⟨o,ho⟩ := multiPoly G r hr
  rw [← ho]
  exact Or.inr fun t ht => h o t (fun v => Int.ofNat_le.mp (ht v))

private lemma fromMulti (G : SimpleGraph A) (a : A → ℕ)
    (h : multiGraphCapFails (simpleMulti G) (fun u => (a u : ℤ))) : GraphCapFails G a := by
  classical
  let _ := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have hr (u v : A) (hn : u ≠ v) : u < v ↔ ¬ v < u := by
    rw [not_lt,lt_iff_le_and_ne]; simp [hn]
  obtain ⟨o,ho⟩ := multiPoly G (· < ·) hr
  have hh := h (· < ·) hr
  rw [← ho] at hh
  intro ω t ht
  obtain ⟨ε,he,hw⟩ := capFails_iff_coeff_zero.1 G o ω
  rcases hh with ⟨v,hv⟩|hh
  · change (a v : ℤ) < 0 at hv; omega
  · have hz := hh t (fun v => Int.ofNat_le.mpr (ht v))
    rw [hw]
    rcases he with rfl|rfl <;> simp [hz]

private lemma extractHub (G : MultiGraph A) (a : A → ℕ)
    (h : multiGraphCapFails G (fun u => (a u : ℤ))) (z : A)
    (J : SimpleGraph {v : A // v ≠ z}) (b : {v : A // v ≠ z} → ℕ)
    (he : ∀ u v : {v : A // v ≠ z}, G.mult u.val v.val = (simpleMulti J).mult u v)
    (hc : ∀ v : {v : A // v ≠ z}, b v + G.mult z v.val = a v.val) :
    GraphCapFails J b := by
  classical
  have h' := clique_merge_and_cyclic_omissions.2.1 G a z ∅ h (notMem_empty _)
    (by simp) (Or.inl (by simp))
  let g : MultiGraph {v : A // v ≠ z} := {
    mult := fun u v => G.mult u.1 v.1
    symm := fun u v => G.symm _ _
    loopless := fun u => G.loopless _ }
  have eg : g = simpleMulti J := by
    cases hh : simpleMulti J with
    | mk m s l =>
      have em := funext fun u => funext (he u)
      rw [hh] at em
      change (fun u v : {v : A // v ≠ z} => G.mult u.val v.val) = m at em
      subst m
      rfl
  apply fromMulti
  rw [← eg]
  change multiGraphCapFails g (fun v => (a v.1 : ℤ) - if v.1 ∈ (∅ : Finset A)
    then ((G.mult z v.1 - 1 : ℕ) : ℤ) else (G.mult z v.1 : ℤ)) at h'
  convert h' using 1
  funext v
  simp only [notMem_empty,↓reduceIte]
  have := hc v
  omega

private lemma mergedSimple (G : SimpleGraph A) (a : A → ℕ) (h : GraphCapFails G a)
    (r s : A) (U : Finset A) (hrs : r ≠ s) (hn : ¬ G.Adj r s) (hu : ∀ u ∈ U, G.Adj r u ∧ G.Adj s u) (cl : G.IsClique U)
    (hl : ∀ u ∈ U, a u ≤ a r + a s) :
    let B := {v : A // v ≠ r}
    let z : B := ⟨s,hrs.symm⟩
    let C := {v : B // v ≠ z}
    ∀ b : C → ℕ, (∀ v, b v +
      ((if G.Adj r v.val.val then 1 else 0) + (if G.Adj s v.val.val then 1 else 0) -
        (if v.val.val ∈ U then 1 else 0)) = a v.val.val) →
    GraphCapFails ((G.induce {v | v ≠ r}).induce {v | v ≠ z}) b := by
  classical
  intro B z C b hb
  let L := max (max (a r) (a s)) (U.sup a)
  have hL : L ≤ a r + a s := by simp [L,Finset.sup_le_iff]; exact hl
  have h' := clique_merge_and_cyclic_omissions.1 (simpleMulti G) a r s U
    (toMulti G a h) hrs (by simp [simpleMulti,hn]) (fun h => (hu _ h).1.ne rfl) (fun h => (hu _ h).2.ne rfl)
    (fun w hw => by simp [simpleMulti,(hu _ hw).1,(hu _ hw).2]) hL
  let a' : B → ℕ := fun v => if v.1 = s then a r + a s - L else a v.1
  have ea : (fun v : B => if v.val = s then ((a r + a s - L : ℕ) : ℤ) else (a v.val : ℤ)) =
      (fun v => (a' v : ℤ)) := by
    funext v
    unfold a'
    split <;> rfl
  dsimp only at h'
  erw [ea] at h'
  have hub := extractHub (A := B) _ a' h' z
  convert! hub ((G.induce {v | v ≠ r}).induce {v | v ≠ z}) b ?_ ?_ using 1
  · intro v w
    have hv : v.1.1 ≠ s := fun h => v.property (Subtype.ext h)
    have hw : w.1.1 ≠ s := fun h => w.property (Subtype.ext h)
    by_cases e : v.val = w.val
    · have ev : v = w := Subtype.ext e
      subst w
      simp [simpleMulti]
    by_cases huv : v.1.1 ∈ U ∧ w.1.1 ∈ U
    · have edge := cl huv.1 huv.2 (fun h => e (Subtype.ext h))
      simp [e,hv,hw,huv,simpleMulti,edge]
    simp [e,hv,hw,huv,simpleMulti]
  · intro v
    have hv : v.1.1 ≠ s := fun h => v.property (Subtype.ext h)
    have he : z ≠ v.val := v.property.symm
    have hz : z.val = s := rfl
    have hh := hb v
    by_cases h : v.val.val ∈ U <;> simp [he,hz,hv,a',simpleMulti,h] at hh ⊢ <;> exact hh

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma mergeCharge (r s : M.Vert) (E : Finset M.Vert) (rs : r ≠ s)
    (he : ∀ v ∈ E, M.Y.Adj r v ∧ M.Y.Adj s v) (v : M.Vert) :
    10 - markedQ M {r,s} E v +
      ((if M.Y.Adj r v then 1 else 0) + (if M.Y.Adj s v then 1 else 0) -
        (if v ∈ E then 1 else 0)) = M.cap v := by
  have := ((bounds M).2.2 v).2
  simp only [markedQ,Finset.card_filter,Finset.sum_pair rs,
    adj_comm (u := v) (v := r),adj_comm (u := v) (v := s),LoadedMinFailure.cap]
  by_cases h : v ∈ E
  · simp only [h,(he _ h).1,(he _ h).2,↓reduceIte]; omega
  simp only [h,↓reduceIte]
  split <;> split <;> omega

private lemma mergedFlat {A : Type*} [Fintype A]
    (J : SimpleGraph A) (a Q : A → ℕ) (hf : GraphCapFails J a)
    (r s : A) (E : Finset A) (rs : r ≠ s) (hn : ¬ J.Adj r s)
    (he : ∀ v ∈ E, J.Adj r v ∧ J.Adj s v) (cl : J.IsClique E)
    (hl : ∀ v ∈ E, a v ≤ a r + a s)
    (hc : ∀ v, 10 - Q v + ((if J.Adj r v then 1 else 0) + (if J.Adj s v then 1 else 0) -
        (if v ∈ E then 1 else 0)) = a v) :
    ∀ F : Finset A, (∀ w, w ∈ F ↔ w ≠ r ∧ w ≠ s) →
      GraphCapFails (J.induce (F : Set A)) (fun w => 10 - Q w.val) := by
  classical
  intro F mem
  let T := {v : A // v ≠ r}
  let i : T := ⟨s,rs.symm⟩
  let G := (J.induce {v | v ≠ r}).induce {v | v ≠ i}
  let e : J.induce (F : Set A) ≃g G :=
    { toFun := fun w => ⟨⟨w.val,((mem _).mp w.property).1⟩,
        fun h => ((mem _).mp w.property).2 (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨v.val.val,(mem _).mpr ⟨v.val.property,fun h => v.property (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine failIso e (b := fun w => 10 - Q w.val.val) ?_ (fun _ => rfl)
  refine mergedSimple J a hf r s E rs hn he cl hl (fun w => 10 - Q w.val.val) ?_
  exact fun w => hc w.val.val

set_option maxHeartbeats 500000 in
private lemma mergeFail (r s : M.Vert) (E : Finset M.Vert)
    (rs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (he : ∀ v ∈ E, M.Y.Adj r v ∧ M.Y.Adj s v) (cl : M.Y.IsClique E) :
    failed M (Finset.univ \ {r,s}) (markedQ M {r,s} E) := by
  classical
  have hc := mergeCharge M r s E rs he
  have hl : ∀ v ∈ E, M.cap v ≤ M.cap r + M.cap s := by
    intro v _
    have := ((bounds M).2.2 r).2
    have := ((bounds M).2.2 s).2
    unfold LoadedMinFailure.cap
    omega
  have hf := mergedFlat M.Y M.cap (markedQ M {r,s} E) M.fails_loaded_caps r s E rs hn he cl hl (by
    intro v
    specialize hc v
    by_cases g : v ∈ E <;> simpa only [g,↓reduceIte] using hc)
  exact hf _ (by simp [not_or])
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- Allow an initial restriction F smaller than the unmarked set. The
-- excluded vertices must then belong to the complement A of the core.
private lemma markedCoreOn (B E F : Finset M.Vert) (hb : B.Nonempty) (hb3 : B.card ≤ 3)
    (subF : F ⊆ Finset.univ \ B) (hf : failed M F (markedQ M B E))
    (he : ∀ v ∈ E, ∃ w ∈ B, M.Y.Adj v w) :
    ∃ (R : ProperChargedRestriction M) (A : Finset M.Vert), R.fVerts ⊆ F ∧
      (∀ v, v ∈ R.fVerts ↔ v ∉ B ∧ v ∉ A) ∧ (∀ v ∈ A, v ∉ B) ∧
      (∀ v : R.FVert, R.charge v = markedQ M B E v.val) ∧
      (∀ v : R.FVert, R.charge v ≤ 8) ∧
      (∀ v : R.FVert, R.cDemand v = M.demand v.val -
        (A.filter (M.Y.Adj v.val)).card - if v.val ∈ E then 1 else 0) ∧
      12 ≤ R.H ∧ 4 ≤ R.fVerts.card ∧
      R.H ≤ 11 + 6 * (B.card : ℤ) - (∑ b ∈ B, (M.load b : ℤ)) -
        (inducedEdges M.Y B : ℤ) - M.potential A - ((R.fVerts.filter (· ∈ E)).card : ℤ) := by
  classical
  let F₀ := Finset.univ \ B
  have mem (v) : v ∈ F₀ ↔ v ∉ B := by simp [F₀]
  have lt : F₀.card < M.verts.card := by
    obtain ⟨v,hv⟩ := hb
    simpa only [Fintype.card_coe] using Finset.card_lt_univ_of_notMem
      (show v ∉ F₀ from fun h => (mem v).mp h hv)
  have bound (v) : markedQ M B E v ≤ 8 := by
    have := ((bounds M).2.2 v).2
    have := Finset.card_filter_le B (M.Y.Adj v)
    unfold markedQ
    omega
  have hdeg (v) (hv : v ∈ F) :
      markedQ M B E v + (F.filter (M.Y.Adj v)).card ≤ deg D v.val := by
    have h := outsideDegree M F₀ B mem ⟨v,subF hv⟩
    have := Finset.card_le_card (Finset.filter_subset_filter (M.Y.Adj v) (show F ⊆ F₀ from subF))
    rw [degSet] at h
    have h' : M.load v + deg M.Y v ≤ deg D v.val := M.load_le_deg_loss v
    dsimp only at h
    unfold markedQ
    omega
  obtain ⟨R,sub,q,hl,hs⟩ := minimalFailed M F _ hf (lt_of_le_of_lt (Finset.card_le_card subF) lt) 8 (by decide) bound hdeg
  let S := R.fVerts
  let A := Finset.univ \ (S ∪ B)
  have hb' (v) (h : v ∈ S) := (mem v).mp (subF (sub h))
  have ma (v) : v ∈ A ↔ v ∉ S ∧ v ∉ B := by simp [A,not_or]
  have ms (v) : v ∈ S ↔ v ∉ B ∧ v ∉ A := by
    rw [ma]
    exact ⟨fun h => ⟨hb' _ h,fun a => a.1 h⟩, fun h => by_contra fun hn => h.2 ⟨hn,h.1⟩⟩
  have hd : Disjoint S B := Finset.disjoint_left.mpr hb'
  have heq (v : R.FVert) : (R.charge v : ℤ) = (M.load v.val : ℤ) +
      (B.filter (M.Y.Adj v.val)).card - (if v.val ∈ E then 1 else 0) := by
    rw [q,markedQ]
    split
    next h =>
      obtain ⟨w,hw,ha⟩ := he _ h
      have := Finset.card_pos.mpr (show (B.filter (M.Y.Adj v.val)).Nonempty from
        ⟨w,Finset.mem_filter.mpr ⟨hw,ha⟩⟩)
      omega
    next => omega
  refine ⟨R,A,sub,ms,fun _ h => ((ma _).mp h).2,q,fun v => (q v).trans_le (bound _),?_,hl,hs,?_⟩
  · intro v
    have h := outsideDegree M S (A ∪ B) (by intro w; simp [ms w,not_or,and_comm]) v
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun w hw => ((ma w).mp hw).2
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (dis.mono (Finset.filter_subset ..) (Finset.filter_subset ..))] at h
    change deg R.F v + _ = _ at h
    have := heq v
    unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
    omega
  · have ht := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2 (S ∪ B)
    rw [unionEdges S B hd,Finset.card_union_of_disjoint hd,Finset.sum_union hd] at ht
    have sum : ∑ v : R.FVert, (R.charge v : ℤ) =
        (∑ v ∈ S, (M.load v : ℤ)) + ((∑ v ∈ S, (B.filter (M.Y.Adj v)).card : ℕ) : ℤ) -
        ((S.filter (· ∈ E)).card : ℤ) := by
      simp_rw [heq]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.card_filter (· ∈ E),
        Nat.cast_sum,Nat.cast_sum]
      simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      congr 1
      · congr 1 <;> symm <;> apply Finset.sum_subtype <;> exact fun _ => Iff.rfl
      · symm; apply Finset.sum_subtype; exact fun _ => Iff.rfl
    unfold ProperChargedRestriction.H
    rw [sum]
    change (inducedEdges M.Y S : ℤ) + _ - 6 * (S.card : ℤ) ≤ _ - _ - M.potential A - _
    have := (bounds M).2.1
    unfold A S at *
    omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
  (x : M.Vert) (C : Finset M.Vert)

-- Merge a nonedge at y and cancel the other three clique vertices in
-- the contact identity. The resulting core omits the entire clique.
private lemma smallPotential (h : Block M x C)
    (eq : ∀ v ∈ C, M.load v = M.load x)
    (y r s : M.Vert) (hy : y ∈ C) (rs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (yr : M.Y.Adj y r) (ys : M.Y.Adj y s)
    (rx : r ≠ x) (sx : s ≠ x) (xr : ¬ M.Y.Adj x r) (xs : ¬ M.Y.Adj x s) :
    ∃ A : Finset M.Vert, C ⊆ A ∧ x ∉ A ∧ r ∉ A ∧ s ∉ A ∧ M.potential A ≤ 17 := by
  classical
  let B : Finset M.Vert := {r,s}
  let F := Finset.univ \ B
  let G := M.Y.induce (F : Set M.Vert)
  let Q := markedQ M B {y}
  let a (w : ↥F) := 10 - Q w.val
  have mem (w) : w ∈ F ↔ w ≠ r ∧ w ≠ s := by simp [F,B,not_or]
  have sub : C ⊆ F := fun w hw => (mem w).mpr
    ⟨fun e => xr (e ▸ (h.sub w hw).2),fun e => xs (e ▸ (h.sub w hw).2)⟩
  have xy := (h.sub _ hy).2
  have xm : x ∈ F := (mem x).mpr ⟨rx.symm,sx.symm⟩
  let i : ↥F := ⟨x,xm⟩
  let j : ↥F := ⟨y,sub hy⟩
  have hf : GraphCapFails G a := mergeFail M r s {y} rs hn (by simp [yr.symm,ys.symm]) (by simp)
  have pos (w : ↥F) : 1 ≤ a w := by
    have := ((bounds M).2.2 w.val).2
    have := Finset.card_filter_le B (M.Y.Adj w.val)
    have : B.card = 2 := by simp [B,rs]
    unfold a Q markedQ
    omega
  have px : deg G i = a i + 1 ∧ deg G j = a j + 1 ∧ a j < a i := by
    have l := outsideDegree M F B (by simp [F]) i
    have d := outsideDegree M F B (by simp [F]) j
    have u := h.unit
    have v := (h.sub _ hy).1
    have := eq y hy
    have := ((bounds M).2.2 x).2
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at u
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at v
    simp only [a,Q,markedQ,B,Finset.card_filter,Finset.sum_pair rs,i,j,Finset.mem_singleton,
      yr,ys,xr,xs,xy.ne,↓reduceIte,G] at l d ⊢
    omega
  let E := Finset.univ.filter (fun w : ↥F => w ≠ i ∧ w ≠ j)
  have me (w) : w ∈ E ↔ w.val ≠ x ∧ w.val ≠ y := by
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,Subtype.ext_iff,i,j]
  let K := Finset.univ.filter (fun w : ↥E => w.val.val ∈ C)
  have hk : ∀ w ∈ K, G.Adj i w.val ∧ G.Adj j w.val := by
    intro w hw
    have := (Finset.mem_filter.mp hw).2
    exact ⟨(h.sub _ this).2,h.cl hy this ((me _).mp w.property).2.symm⟩
  have hc := contact G a i j xy hf px.1 px.2.1 px.2.2 pos E (by simp [E]) K hk
  let L := insert x B
  let S := (Finset.univ \ L).erase y
  have ms (w) : w ∈ S ↔ w ≠ y ∧ w ≠ x ∧ w ∈ F := by simp [F,S,L,not_or]
  let f : M.Y.induce (S : Set M.Vert) ≃g G.induce (E : Set ↥F) :=
    { toFun := fun w => ⟨⟨w.val,((ms _).mp w.property).2.2⟩,(me _).mpr
        ⟨((ms _).mp w.property).2.1,((ms _).mp w.property).1⟩⟩
      invFun := fun v => ⟨v.val.val,(ms _).mpr ⟨((me _).mp v.property).2,((me _).mp v.property).1,v.val.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have fail : failed M S (markedQ M L C) := by
    apply failIso f hc
    intro v
    have ne := ((ms _).mp v.property).1
    have nb := (Finset.mem_sdiff.mp xm).2
    have km : f v ∈ K ↔ v.val ∈ C := by simp [K]; rfl
    simp only [a,Q,markedQ,L,Finset.card_filter,Finset.sum_insert nb,km,Finset.mem_singleton]
    change 10 - (M.load v.val + ((if M.Y.Adj v.val x then 1 else 0) + _) - _) =
      10 - (M.load v.val + _ - (if v.val = y then 1 else 0)) -
        (if M.Y.Adj x v.val ∧ v.val ∉ C then 1 else 0)
    simp only [show (f v).val.val = v.val from rfl,ite_eq_right ne,adj_comm (u := v.val) (v := x)]
    by_cases hv : v.val ∈ C
    · simp only [hv,(h.sub _ hv).2,↓reduceIte,not_true_eq_false,and_false]; omega
    simp only [hv,not_false_eq_true,and_true,↓reduceIte]; omega
  have cb : L.card = 3 := by
    rw [show L = insert x B from rfl,Finset.card_insert_of_notMem (Finset.mem_sdiff.mp xm).2]
    simp [B,rs]
  obtain ⟨R,A,sub',hm,off,_,_,hd,hl,_,le⟩ := markedCoreOn M L C S (by simp [L]) (by omega)
    (Finset.erase_subset ..) fail (fun v hv => ⟨x,by simp [L],(h.sub _ hv).2.symm⟩)
  have ca (w) (hw : w ∈ C) : w ∉ L := by
    simp [L,(h.sub _ hw).2.ne',(Finset.mem_sdiff.mp (sub hw)).2]
  have ya : y ∈ A := by
    by_contra ny
    exact ((ms _).mp (sub' ((hm _).mpr ⟨ca _ hy,ny⟩))).1 rfl
  have : 0 ≤ ∑ b ∈ L, (M.load b : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  refine ⟨A,?_,fun ha => off _ ha (by simp [L]),fun ha => off _ ha (by simp [L,B]),
    fun ha => off _ ha (by simp [L,B]),by omega⟩
  intro w hw
  by_contra nw
  let u : R.FVert := ⟨w,(hm _).mpr ⟨ca _ hw,nw⟩⟩
  have hp : 1 ≤ R.cDemand u := R.pos_demands u
  rw [hd,ite_eq_left (show u.val ∈ C from hw),show M.demand u.val = 2 from (h.sub _ hw).1] at hp
  have := Finset.card_pos.mpr (show (A.filter (M.Y.Adj u.val)).Nonempty from
    ⟨y,Finset.mem_filter.mpr ⟨ya,h.cl hw hy (fun e => nw (e.symm ▸ ya))⟩⟩)
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
    (x : M.Vert) (C : Finset M.Vert)

-- Raising demands preserves nonpayment. Recompute the charges on the same vertices.
private lemma restore (R : ProperChargedRestriction M) (c : M.Vert → ℤ)
    (up : ∀ v : R.FVert, R.cDemand v ≤ c v.val)
    (le : ∀ v : R.FVert, c v.val ≤ M.demand v.val)
    (lim : ∀ v : R.FVert, c v.val ≤ deg R.F v) :
    ∃ T : ProperChargedRestriction M, T.fVerts = R.fVerts ∧
      ∀ v : T.FVert, T.cDemand v = c v.val := by
  classical
  let q (v : R.FVert) := (c v.val + 10 - deg R.F v).toNat
  have eq (v) : (deg R.F v : ℤ) + q v - 10 = c v.val := by
    have h := up v
    unfold ProperChargedRestriction.cDemand at h
    unfold q
    omega
  let T : ProperChargedRestriction M :=
    { fVerts := R.fVerts
      proper := R.proper
      charge := q
      charge_le_ten := fun v => by have := lim v; unfold q; omega
      charge_le_deg_loss := by
        intro v
        have h := le v
        have h' : M.load v.val + deg M.Y v.val ≤ deg D v.val.val := M.load_le_deg_loss _
        unfold LoadedMinFailure.demand at h
        change q v + deg R.F v ≤ _
        have := eq v
        omega
      pos_demands := fun v => (eq v).symm ▸ (show (1 : ℤ) ≤ c v.val from le_trans (R.pos_demands v) (up v))
      nonpaying := by
        intro U hp
        apply R.nonpaying U
        refine ⟨hp.1,fun ω => ?_⟩
        obtain ⟨t,ht,hl⟩ := hp.2 ω
        exact ⟨t,ht,fun v => (up v.val).trans ((eq v.val).symm.trans_le (hl v))⟩ }
  exact ⟨T,rfl,eq⟩

private lemma restrictOn (R : ProperChargedRestriction M) (S : Finset M.Vert) (sub : S ⊆ R.fVerts)
    (c : M.Vert → ℤ) (hc : ∀ v : R.FVert, R.cDemand v = c v.val)
    (hs : 4 ≤ S.card)
    (hh : 4 * (S.card : ℤ) + (∑ v ∈ S, c v) - (inducedEdges M.Y S : ℤ) ≤ 13) :
    ∃ T : ProperChargedRestriction M, T.fVerts = S ∧ (∀ v : T.FVert, T.cDemand v = c v.val) ∧
      T.H ≤ 13 ∧ T.H = 4 * (S.card : ℤ) + (∑ v ∈ S, c v) - (inducedEdges M.Y S : ℤ) := by
  classical
  let U := Finset.univ.filter (fun v : R.FVert => v.val ∈ S)
  obtain ⟨sz,pe⟩ := liftPot M R S sub c hc
  change U.card = _ at sz
  change R.piPot U = _ at pe
  let G := R.F.induce (U : Set R.FVert)
  obtain ⟨T,e,q,d,n,he⟩ := restrictR R U (by omega) (by omega)
  let F := M.Y.induce (S : Set M.Vert)
  let f : F ≃g G :=
    { toFun := fun v => ⟨⟨v.val,sub v.property⟩,by simp [U]⟩
      invFun := fun w => ⟨w.val.val,(Finset.mem_filter.mp w.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let g : F ≃g T.F := f.trans e
  have ed (v) : (deg F v : ℤ) + T.charge (g v) - 10 = c v.val := by
    rw [← degIso g]
    exact (d (f v)).trans (hc _)
  have l : S.card < M.verts.card := lt_of_le_of_lt (Finset.card_le_card sub) R.proper
  let P : ProperChargedRestriction M :=
    { fVerts := S
      proper := l
      charge := fun v => T.charge (g v)
      charge_le_ten := fun v => T.charge_le_ten _
      charge_le_deg_loss := by
        intro v
        have h := R.charge_le_deg_loss ⟨v.val,sub v.property⟩
        change R.charge _ + deg R.F _ ≤ deg D v.val.val at h
        have k := hc ⟨v.val,sub v.property⟩
        unfold ProperChargedRestriction.cDemand at k
        dsimp only at k
        change T.charge (g v) + deg F v ≤ _
        have := ed v
        omega
      pos_demands := fun v => (ed v).symm ▸ (show (1 : ℤ) ≤ c v.val from
        (hc ⟨v.val,sub v.property⟩) ▸ R.pos_demands ⟨v.val,sub v.property⟩)
      nonpaying := by
        have h := isoNP f.symm _ (fun v => c v.val) (fun v => hc v.val) (npInside R.nonpaying U)
        have eq := funext ed
        rw [← eq] at h
        exact h }
  have hP : P.H = T.H := by
    have he : numEdges P.F = numEdges T.F := Nat.card_congr g.mapEdgeSet
    have sum : ∑ v : P.FVert, (P.charge v : ℤ) = ∑ w : T.FVert, (T.charge w : ℤ) :=
      Fintype.sum_equiv g.toEquiv _ _ (fun _ => rfl)
    rw [ProperChargedRestriction.H,ProperChargedRestriction.H,he,sum,n,sz]
  exact ⟨P,rfl,ed,by omega,by omega⟩
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
    (x : M.Vert) (C : Finset M.Vert)

private lemma outsideCharge (R : ProperChargedRestriction M) (v : R.FVert)
    (d : M.IsDoubleVert v.val) (u : R.IsCUnit v) (a b c : M.Vert)
    (na : a ∉ R.fVerts) (nb : b ∉ R.fVerts) (nc : c ∉ R.fVerts)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : M.Y.Adj v.val a) (hb : M.Y.Adj v.val b) (hc : M.Y.Adj v.val c) :
    2 ≤ R.charge v := by
  classical
  let B := Finset.univ \ R.fVerts
  have h := outsideDegree M R.fVerts B (by simp [B]) v
  change deg R.F v + _ = _ at h
  have sub : ({a,b,c} : Finset M.Vert) ⊆ B.filter (M.Y.Adj v.val) := by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl <;> simp [B] <;> constructor <;> assumption
  have le := Finset.card_le_card sub
  simp [ab,ac,bc] at le
  unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at d
  unfold ProperChargedRestriction.IsCUnit ProperChargedRestriction.cDemand at u
  omega

-- A nonedge common to all four doubles would give a charged four-clique
-- of excess at most 13 with a charge of at least two.
private lemma commonBig (h : Block M x C) (sz : C.card = 4)
    (r s : M.Vert) (rs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (he : ∀ v ∈ C, M.Y.Adj r v ∧ M.Y.Adj s v)
    (A : Finset M.Vert) (sub : C ⊆ A) (nx : x ∉ A) (nr : r ∉ A) (ns : s ∉ A)
    (rx : r ≠ x) (sx : s ≠ x) (pa : M.potential A ≤ 17) : False := by
  classical
  let B : Finset M.Vert := {r,s}
  obtain ⟨R,L,m,off,q,_,d,hl,_,le⟩ := markedCore M B C (by simp [B]) (by simp [B,rs])
    (mergeFail M r s C rs hn he h.cl) (fun v hv => ⟨r,by simp [B],(he _ hv).1.symm⟩)
  simp only [B,Finset.card_insert_of_notMem (show r ∉ ({s} : Finset _) by simp [rs]),
    Finset.card_singleton,Finset.sum_pair rs] at le
  have rL : r ∉ L := fun e => off r e (by simp [B])
  have small : L.card ≤ 2 := by
    by_contra! big
    have := (ordinaryFloor M L r rL (by omega)).2 big
    omega
  have keep : C ⊆ R.fVerts := by
    have ex : ∃ w ∈ C, w ∉ L := Finset.not_subset.mp (fun e => by
      have := Finset.card_le_card e; omega)
    obtain ⟨w,hw,nw⟩ := ex
    have mem (v) (hv : v ∈ C) (nv : v ∉ L) := (m v).mpr
      ⟨by simp [B,(he v hv).1.ne',(he v hv).2.ne'],nv⟩
    let i : R.FVert := ⟨w,mem w hw nw⟩
    have p : 1 ≤ R.cDemand i := R.pos_demands i
    rw [d,ite_eq_left (show i.val ∈ C from hw),show M.demand i.val = 2 from (h.sub _ hw).1] at p
    intro v hv
    apply mem v hv
    intro lv
    have := Finset.card_pos.mpr (show (L.filter (M.Y.Adj i.val)).Nonempty from
      ⟨v,Finset.mem_filter.mpr ⟨lv,h.cl hw hv (fun e => nw (e.symm ▸ lv))⟩⟩)
    omega
  have lc : L.card ≤ 1 := by
    have eq : R.fVerts.filter (· ∈ C) = C := by ext; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun h => keep h)
    rw [eq,sz] at le
    by_contra! z
    have := (ordinaryFloor M L r rL z).1
    omega
  let c (w : M.Vert) := M.demand w - if w ∈ C then 1 else 0
  have aset : A ⊆ R.fVerts := by
    intro w hw
    apply (m _).mpr
    refine ⟨by simp [B,show w ≠ r from fun e => nr (e ▸ hw),show w ≠ s from fun e => ns (e ▸ hw)],?_⟩
    intro wl
    have el : L = {w} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr wl) (by simp [lc])).symm
    subst L
    let S := A.erase w
    have ss : S ⊆ R.fVerts := by
      intro v hv
      obtain ⟨ne,hv⟩ := Finset.mem_erase.mp hv
      exact (m _).mpr ⟨by simp [B,show v ≠ r from fun e => nr (e ▸ hv),show v ≠ s from fun e => ns (e ▸ hv)],by simp [ne]⟩
    have cs : C ⊆ S := fun v hv => Finset.mem_erase.mpr
      ⟨fun e => ((m _).mp (keep hv)).2 (by simp [e]),sub hv⟩
    have dm (v : R.FVert) : R.cDemand v = c v.val - if M.Y.Adj w v.val then 1 else 0 := by
      rw [d,Finset.card_filter,Finset.sum_singleton,adj_comm]
      unfold c
      split_ifs <;> omega
    obtain ⟨n,p⟩ := liftPot M R S ss (fun v => c v - if M.Y.Adj w v then 1 else 0) dm
    have sz' := Finset.card_le_card cs
    have fl := ((master_charged_restriction_floor M).2 R).2.1 _ |>.2.2.1
      (show 3 ≤ (Finset.univ.filter (fun v : R.FVert => v.val ∈ S)).card by omega)
    have ee : S.filter (· ∈ C) = C := by ext; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun h => cs h)
    simp only [c,Finset.sum_sub_distrib,Finset.sum_boole,ee,sz] at p
    have step := potInsert M w S (by simp [S])
    rw [show insert w S = A from Finset.insert_erase hw] at step
    have := ((bounds M).2.2 w).1
    unfold LoadedMinFailure.potential at step pa
    rw [show S.filter (M.Y.Adj w) = S.filter (fun z => M.Y.Adj w z) by ext; simp] at step
    omega
  have q7 (v) : R.charge v ≤ 7 := by
    have := ((bounds M).2.2 v.val).2
    have := Finset.card_filter_le B (M.Y.Adj v.val)
    have : B.card = 2 := by simp [B,rs]
    rw [q,markedQ]
    omega
  obtain ⟨P,ep,dp⟩ := restore M R c (by intro v; rw [d]; unfold c; omega)
    (by intro v; unfold c; split <;> omega) (by
      intro v
      have e := d v
      have := Finset.card_filter_le L (M.Y.Adj v.val)
      have := q7 v
      unfold ProperChargedRestriction.cDemand at e
      unfold c
      omega)
  have ca := Finset.card_le_card sub
  have ee : A.filter (· ∈ C) = C := by ext; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun h => sub h)
  obtain ⟨T,et,dt,ht,_⟩ := restrictOn M P A (ep.symm ▸ aset) c dp (by omega) (by
    simp only [c,Finset.sum_sub_distrib,Finset.sum_boole,ee,sz]
    unfold LoadedMinFailure.potential at pa
    omega)
  subst A
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  let i : T.FVert := ⟨w,sub hw⟩
  have cu : T.IsCUnit i := by
    rw [ProperChargedRestriction.IsCUnit,dt]
    simp [c,i,hw,show M.demand w = 2 from (h.sub _ hw).1]
  have := blockBound M x C h sz T sub dt ht i hw
  have := outsideCharge M T i (h.sub _ hw).1 cu r s x nr ns nx rs rx sx
    (he _ hw).1.symm (he _ hw).2.symm (h.sub _ hw).2.symm
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
  (x : M.Vert) (C : Finset M.Vert)

-- At potential 17 the residual triangle cannot extend to a larger set.
private lemma tightShape (h : Block M x C) (r t s y : M.Vert)
    (xr : M.Y.Adj x r) (nr : ¬ M.IsUnitVert r) (hy : y ∈ C) (yr : M.Y.Adj y r) (xt : M.Y.Adj x t)
    (nt : ¬ M.IsUnitVert t) (ne : r ≠ t) (rt : ¬ M.Y.Adj r t)
    (ys : M.Y.Adj y s) (xs : ¬ M.Y.Adj x s)
    (A : Finset M.Vert) (xa : x ∈ A) (ca : C.erase r ⊆ A)
    (ra : r ∉ A) (ta : t ∉ A) (sa : s ∉ A)
    (pa : M.potential A ≤ 17) : A.card ≤ 4 := by
  classical
  by_contra! large
  have fl := singleFloor M x r t h.unit ne rt xr xt nr
    nt A xa ra ta (by omega)
  let S := A.erase x
  let c (v : M.Vert) := M.demand v - if M.Y.Adj x v then 1 else 0
  have data : ∃ R : ProperChargedRestriction M, S ⊆ R.fVerts ∧
      ∀ v : R.FVert, R.cDemand v = c v.val := by
    by_cases iso : M.IsIsolatedUnit x
    · obtain ⟨R,m,_,d,_⟩ := deletePair M x r t iso ne rt xr xt
      refine ⟨R,?_,d⟩
      intro w hw
      obtain ⟨nw,wa⟩ := Finset.mem_erase.mp hw
      exact (m _).mpr ⟨nw,fun e => ra (e ▸ wa),fun e => ta (e ▸ wa)⟩
    obtain ⟨z,uz,xz⟩ : ∃ z, M.IsUnitVert z ∧ M.Y.Adj x z := by
      by_contra! no; exact iso ⟨h.unit,no⟩
    have za : z ∉ A := fun v => fl.2 pa z v uz xz
    obtain ⟨R,m,_,d,_,_,_,q⟩ := deleteMatched M x z r t h.unit uz xz
      (fun e => nr (e ▸ uz)) (fun e => nt (e ▸ uz)) ne rt xr xt
    obtain ⟨T,e,k⟩ := restore M R c
      (by intro v; rw [d]; unfold c; split_ifs <;> omega)
      (by intro v; unfold c; split <;> omega) (by
        intro v
        have hh := d v
        have := q v
        unfold ProperChargedRestriction.cDemand at hh
        unfold c
        split_ifs at hh ⊢ <;> omega)
    refine ⟨T,?_,k⟩
    rw [e]
    intro w hw
    obtain ⟨nw,wa⟩ := Finset.mem_erase.mp hw
    exact (m _).mpr ⟨nw,fun a => za (a ▸ wa),fun a => ra (a ▸ wa),fun a => ta (a ▸ wa)⟩
  obtain ⟨R,sub,d⟩ := data
  have sz : 4 ≤ S.card := by unfold S; rw [Finset.card_erase_of_mem xa]; omega
  have ep : 4 * (S.card : ℤ) + (∑ v ∈ S, c v) - (inducedEdges M.Y S : ℤ) = 12 := by
    have st := potInsert M x S (by simp [S])
    rw [show insert x S = A from Finset.insert_erase xa,show M.demand x = 1 from h.unit] at st
    have eq : (∑ v ∈ S, (if M.Y.Adj x v then (1 : ℤ) else 0)) =
        (S.filter (M.Y.Adj x)).card := by rw [Finset.sum_boole]
    unfold c
    rw [Finset.sum_sub_distrib,eq]
    unfold LoadedMinFailure.potential at st
    have := fl.1
    unfold LoadedMinFailure.potential at this pa
    omega
  obtain ⟨T,e,dm,_,ht⟩ := restrictOn M R S sub c d sz (by omega)
  rw [ep] at ht
  have sub' : C.erase r ⊆ T.fVerts := by
    rw [e]
    exact fun w hw => Finset.mem_erase.mpr ⟨(h.sub _ (Finset.mem_erase.mp hw).2).2.ne',ca hw⟩
  have cu (v : T.FVert) (hv : v.val ∈ C) : T.IsCUnit v := by
    rw [ProperChargedRestriction.IsCUnit,dm]
    simp [c,(h.sub _ hv).2,show M.demand v.val = 2 from (h.sub _ hv).1]
  let i : T.FVert := ⟨y,sub' (Finset.mem_erase.mpr ⟨yr.ne,hy⟩)⟩
  have rs : r ≠ s := fun a => xs (a ▸ xr)
  have sx : s ≠ x := fun a => sa (a.symm ▸ xa)
  have qi := outsideCharge M T i (h.sub _ hy).1 (cu _ hy) r s x (by simp [e,S,ra])
    (by simp [e,S,sa]) (by simp [e,S]) rs xr.ne' sx yr ys (h.sub _ hy).2.symm
  obtain ⟨k,hk,ky,kr⟩ := twoOthers M x C h y r
  let j : T.FVert := ⟨k,sub' (Finset.mem_erase.mpr ⟨kr,hk⟩)⟩
  have full : T.fVerts.card = 8 ∧ T.F.IsClique (Set.univ : Set T.FVert) ∧
      ∀ v : T.FVert, T.IsCUnit v := by
    by_contra no
    have := ((master_short_token_and_clique_release M).2.2.1 T (by rw [e]; exact sz) ht).1 no i j
      (cu _ hy) (cu _ hk) (h.cl hy hk ky.symm)
    omega
  have cl : M.Y.IsClique T.fVerts := fun a ha b hb ne =>
    full.2.1 (x := ⟨a,ha⟩) (y := ⟨b,hb⟩) (Set.mem_univ _) (Set.mem_univ _)
      (fun e => ne (congrArg Subtype.val e))
  have nx : x ∉ T.fVerts := by simp [e,S]
  have all (v) (hv : v ∈ T.fVerts) : M.Y.Adj x v := by
    by_contra nn
    have u := full.2.2 ⟨v,hv⟩
    rw [ProperChargedRestriction.IsCUnit,dm] at u
    simp [c,nn] at u
    have low := common_double_clique_lt_demand_sum M x v (fun e => nx (e.symm ▸ hv)) nn
      (C.erase r) (by
        intro w hw
        have k := h.sub _ (Finset.mem_erase.mp hw).2
        exact ⟨k.1,k.2,cl hv (sub' hw) (fun e => nn (e.symm ▸ k.2))⟩)
      (fun _ ha _ hb => h.cl (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2)
    rw [show M.demand x = 1 from h.unit,u] at low
    have := Finset.pred_card_le_card_erase (s := C) (a := r)
    have := h.size
    omega
  have l := smallClique M (insert x T.fVerts) (by
    rw [Finset.coe_insert]; exact cl.insert fun v hv _ => all v hv)
  rw [Finset.card_insert_of_notMem nx] at l
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
  (x : M.Vert) (C : Finset M.Vert)

-- Delete t and s, then r with clique exemptions Z. Positivity forces
-- x and every unmarked member of C out of the surviving core.
private lemma releaseBlock (h : Block M x C)
    (y r s t : M.Vert) (hy : y ∈ C)
    (ys : M.Y.Adj y s) (xr : M.Y.Adj x r) (yr : M.Y.Adj y r) (xt : M.Y.Adj x t)
    (xs : ¬ M.Y.Adj x s) (sx : s ≠ x) (tc : t ∉ C)
    (rs : ¬ M.Y.Adj r s) (rt : ¬ M.Y.Adj r t) (ne : r ≠ t)
    (px : M.load r = M.load x) (py : M.load y = M.load x)
    (Z : Finset M.Vert) (cl : M.Y.IsClique Z) (xz : x ∈ Z) (yz : y ∈ Z)
    (ez : ∀ w ∈ Z, w ≠ x → w ≠ y → M.Y.Adj w r ∧
      (M.load r < M.load w ∨ (M.load r = M.load w ∧ (M.Y.Adj w s ∨ M.Y.Adj w t)))) :
    ∃ (R : ProperChargedRestriction M) (A : Finset M.Vert),
      x ∈ A ∧ C.erase r ⊆ A ∧ r ∉ A ∧ s ∉ A ∧ t ∉ A ∧
      M.potential A + M.load r + M.load t + ((R.fVerts.filter (· ∈ Z)).card : ℤ) ≤ 17 ∧
      (∀ v, v ∈ R.fVerts ↔ v ≠ r ∧ v ≠ s ∧ v ≠ t ∧ v ∉ A) ∧
      ((∀ v : R.FVert, v.val ∉ Z) → ∀ v : R.FVert, R.cDemand v = M.demand v.val - (A.filter (M.Y.Adj v.val)).card) := by
  classical
  let B : Finset M.Vert := {r,s,t}
  let E := Z
  have rn : r ≠ s := fun e => xs (e ▸ xr)
  have sn : s ≠ t := fun e => xs (e.symm ▸ xt)
  have xy := (h.sub _ hy).2
  have ny : y ≠ t := fun e => tc (e ▸ hy)
  have hf : failed M (Finset.univ \ B) (markedQ M B E) := by
    have f := markStep M {t} ∅ s (by simp [sn]) (by simp) (firstMark M t) (by simp) (by simp)
    apply markStep M {s,t} E r (by simp [rn,ne]) (by simp [sn]) f cl
    intro w hw
    by_cases e : w = x
    · subst w
      exact ⟨xr.symm,by simp [markedQ,Finset.card_filter,-Finset.sum_boole,rs,rt,sn,xt,px]⟩
    by_cases e' : w = y
    · subst w; exact ⟨yr.symm,by simp [markedQ,Finset.card_filter,-Finset.sum_boole,rs,rt,sn,ys,px,py]⟩
    obtain ⟨wr,alt⟩ := ez w hw e e'
    refine ⟨wr.symm,?_⟩
    simp only [markedQ,Finset.card_filter,Finset.sum_pair sn,rs,rt,Finset.notMem_empty,↓reduceIte]
    split_ifs <;> first | omega | grind
  obtain ⟨R,A,m,off,_,_,d,hl,_,le⟩ := markedCore M B E (by simp [B])
    (by simp [B,rn,ne,sn]) hf (by
      intro w hw
      refine ⟨r,by simp [B],?_⟩
      by_cases a : w = x
      · exact a.symm ▸ xr
      by_cases b : w = y
      · exact b.symm ▸ yr
      exact (ez w hw a b).1)
  have pos (w) (wb : w ∉ B) (wa : w ∉ A) :
      1 ≤ M.demand w - (A.filter (M.Y.Adj w)).card - if w ∈ E then 1 else 0 :=
    (show 1 ≤ R.cDemand ⟨w,(m w).mpr ⟨wb,wa⟩⟩ from R.pos_demands _).trans_eq (d _)
  have xa : x ∈ A := by
    by_contra a
    have p := pos x (by simp [B,xr.ne,xt.ne,sx.symm]) a
    simp [E,xz,show M.demand x = 1 from h.unit] at p
    omega
  have ya : y ∈ A := by
    by_contra a
    have p := pos y (by simp [B,yr.ne,ys.ne,ny]) a
    rw [show M.demand y = 2 from (h.sub _ hy).1,ite_eq_left (show y ∈ E from yz)] at p
    have := Finset.card_pos.mpr (show (A.filter (M.Y.Adj y)).Nonempty from
      ⟨x,Finset.mem_filter.mpr ⟨xa,xy.symm⟩⟩)
    omega
  refine ⟨R,A,xa,?_,fun e => off _ e (by simp [B]),fun e => off _ e (by simp [B]),
    fun e => off _ e (by simp [B]),?_,by simp [m,B,not_or,and_assoc],?_⟩
  · intro w hw
    obtain ⟨wr,hw⟩ := Finset.mem_erase.mp hw
    by_contra a
    have wx := (h.sub _ hw).2
    have p := pos w (by simp [B,wr,show w ≠ s from fun e => xs (e ▸ wx),
      show w ≠ t from fun e => tc (e ▸ hw)]) a
    rw [show M.demand w = 2 from (h.sub _ hw).1] at p
    have := Finset.one_lt_card.mpr (show ∃ i ∈ A.filter (M.Y.Adj w),
        ∃ j ∈ A.filter (M.Y.Adj w), i ≠ j from
      ⟨x,Finset.mem_filter.mpr ⟨xa,wx.symm⟩,y,Finset.mem_filter.mpr
        ⟨ya,h.cl hw hy (fun e => a (e.symm ▸ ya))⟩,xy.ne⟩)
    split at p <;> omega
  · simp [B,rn,ne,sn,E] at le
    omega
  · intro n v
    rw [d,ite_eq_right (show v.val ∉ E from n v),sub_zero]

private lemma potUnion (A B : Finset M.Vert) (hd : Disjoint A B) :
    M.potential (A ∪ B) = M.potential A + M.potential B -
      ∑ v ∈ B, ((A.filter (M.Y.Adj v)).card : ℤ) := by
  classical
  rw [Finset.union_comm]
  unfold LoadedMinFailure.potential
  rw [Finset.card_union_of_disjoint hd.symm,Finset.sum_union hd.symm,
    unionEdges B A hd.symm,← Nat.cast_sum]
  omega

private lemma cPot (h : Block M x C) (sz : C.card = 4) : M.potential C = 18 := by
  have ed := edgeCountClique M.Y C h.cl
  rw [sz] at ed
  have sum := Finset.sum_congr (s₁ := C) (f := M.demand) (g := fun _ => (2 : ℤ)) rfl
    (fun v hv => (h.sub _ hv).1)
  rw [Finset.sum_const,sz,nsmul_eq_mul] at sum
  unfold LoadedMinFailure.potential
  rw [sum,sz]
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
  (x : M.Vert) (C : Finset M.Vert)

private lemma manyPrivate (h : Block M x C) (p : M.load x = 0)
    (T : Finset M.Vert) (mt : ∀ t, t ∈ T ↔ M.Y.Adj x t ∧ ¬ M.IsUnitVert t ∧
      t ∉ C ∧ ∀ v ∈ C, ¬ M.Y.Adj v t) : 3 ≤ T.card := by
  classical
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) h.size)
  let N := Finset.univ.filter (M.Y.Adj x)
  let U := N.filter M.IsUnitVert
  let L := N.filter (fun v => v = y ∨ M.Y.Adj y v)
  have ml (w) : w ∈ L ↔ M.Y.Adj x w ∧ (w = y ∨ M.Y.Adj y w) := by simp [L,N]
  have cl : M.Y.IsClique L := by
    intro a ha b hb ne
    obtain ⟨ha,rfl|ya⟩ := (ml _).mp ha
    · exact ((ml _).mp hb).2.resolve_left ne.symm
    obtain ⟨hb,rfl|yb⟩ := (ml _).mp hb
    · exact ya.symm
    exact blockCommon M x C h y hy _ _ ha hb ya yb ne
  have l := smallClique M (insert x L) (by
    rw [Finset.coe_insert]; exact cl.insert fun w hw _ => ((ml _).mp hw).1)
  rw [Finset.card_insert_of_notMem (by simp [ml])] at l
  have u : U.card ≤ 1 := by
    have z := (unit_sites_matching M).1 x h.unit
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at z
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp [U,N] at ha hb
    exact congrArg Subtype.val (z.elim ⟨a,ha.2,ha.1⟩ ⟨b,hb.2,hb.1⟩)
  have sub : N ⊆ L ∪ U ∪ T := by
    intro w hw
    have xw := (Finset.mem_filter.mp hw).2
    by_cases e : w ∈ L ∪ U
    · exact Finset.mem_union_left _ e
    have nw := (Finset.notMem_union.mp e)
    have wy : w ≠ y := fun z => nw.1 ((ml _).mpr ⟨xw,Or.inl z⟩)
    have yn : ¬ M.Y.Adj y w := fun z => nw.1 ((ml _).mpr ⟨xw,Or.inr z⟩)
    refine Finset.mem_union_right _ ((mt _).mpr ⟨xw,fun z => nw.2 (Finset.mem_filter.mpr ⟨hw,z⟩),
      fun z => yn (h.cl hy z wy.symm),?_⟩)
    intro v hv vw
    by_cases z : v = y
    · exact yn (z ▸ vw)
    exact yn (blockCommon M x C h v hv _ _ (h.sub _ hy).2 xw (h.cl hv hy z) vw wy.symm)
  have q := Finset.card_le_card sub
  have := Finset.card_union_le L U
  have := Finset.card_union_le (L ∪ U) T
  have b := h.unit
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at b
  have : N.card = deg M.Y x := degAll _ _
  omega

-- Compare the potential off C with the charged restriction left by the three marks.
private lemma splitEstimate (h : Block M x C) (sz : C.card = 4)
    (r t s : M.Vert) (hr : r ∈ C) (_tc : t ∉ C)
    (R : ProperChargedRestriction M)
    (m : ∀ v, v ∈ R.fVerts ↔ v ≠ r ∧ v ≠ s ∧ v ≠ t ∧ v ∉ insert x (C.erase r))
    (d : ∀ v : R.FVert, R.cDemand v = M.demand v.val -
      ((insert x (C.erase r)).filter (M.Y.Adj v.val)).card)
    (A : Finset M.Vert) (sub : C ⊆ A) (xa : x ∉ A) (sa : s ∉ A) (ta : t ∉ A) :
    18 ≤ M.potential A ∧
      (2 ≤ (A.filter (M.Y.Adj x)).card - 4 → 24 ≤ M.potential A) := by
  classical
  let Z := A \ C
  let U := insert x (C.erase r)
  have subZ : Z ⊆ R.fVerts := by
    intro v hv
    obtain ⟨va,vc⟩ := Finset.mem_sdiff.mp hv
    have nx : v ≠ x := fun e => xa (e ▸ va)
    exact (m v).mpr ⟨fun e => vc (e.symm ▸ hr),fun e => sa (e ▸ va),fun e => ta (e ▸ va),
      by simp [vc,nx]⟩
  have dis : Disjoint C Z := Finset.disjoint_sdiff
  have un : C ∪ Z = A := Finset.union_sdiff_of_subset sub
  have p := potUnion M C Z dis
  rw [un,cPot M x C h sz] at p
  let V' := Finset.univ.filter (fun v : R.FVert => v.val ∈ Z)
  obtain ⟨cv,hp⟩ := liftPot M R Z subZ
    (fun v => M.demand v - (U.filter (M.Y.Adj v)).card) d
  change V'.card = _ at cv
  change R.piPot V' = _ at hp
  have eq (v) : ((U.filter (M.Y.Adj v)).card : ℤ) = ((C.filter (M.Y.Adj v)).card : ℤ) +
      (if M.Y.Adj x v then 1 else 0) - if M.Y.Adj r v then 1 else 0 := by
    have nx : x ∉ C := fun e => xa (sub e)
    have e := Finset.sum_insert (Finset.notMem_erase r C) (f := fun w => if M.Y.Adj v w then (1 : ℕ) else 0)
    rw [Finset.insert_erase hr] at e
    unfold U
    rw [Finset.card_filter,Finset.sum_insert (by simp [nx]),Finset.card_filter,e,
      adj_comm (u := v) (v := x),adj_comm (u := v) (v := r)]
    split <;> split <;> omega
  simp_rw [eq] at hp
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole] at hp
  have qx : (A.filter (M.Y.Adj x)).card = 4 + (Z.filter (M.Y.Adj x)).card := by
    rw [← un,Finset.filter_union,Finset.card_union_of_disjoint
      (dis.mono (Finset.filter_subset ..) (Finset.filter_subset ..)),
      Finset.filter_true_of_mem (fun v hv => (h.sub _ hv).2),sz]
  have qr : (Z.filter (M.Y.Adj r)).card ≤ 8 := by
    let B := insert x C
    have b : Disjoint B Z := Finset.disjoint_left.mpr (by
      intro w hw hz
      rcases Finset.mem_insert.mp hw with rfl|e
      · exact xa (Finset.mem_sdiff.mp hz).1
      · exact (Finset.mem_sdiff.mp hz).2 e)
    have le := Finset.card_le_card (Finset.filter_subset_filter (M.Y.Adj r) (Finset.subset_univ (B ∪ Z)))
    have rc : C.filter (M.Y.Adj r) = C.erase r := by
      ext v; simp only [Finset.mem_filter,Finset.mem_erase]
      exact ⟨fun h => ⟨h.2.ne',h.1⟩,fun k => ⟨k.2,h.cl hr k.2 k.1.symm⟩⟩
    have xr := (h.sub _ hr).2
    rw [degAll,Finset.filter_union,Finset.card_union_of_disjoint
       (b.mono (Finset.filter_subset ..) (Finset.filter_subset ..)),
       show B = insert x C from rfl,Finset.filter_insert,ite_eq_left xr.symm,rc,
       Finset.card_insert_of_notMem (by simp [show x ∉ C from fun e => xa (sub e)]),
       Finset.card_erase_of_mem hr,sz] at le
    have hd := (h.sub _ hr).1
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at hd
    omega
  have := Finset.card_filter_le Z (M.Y.Adj r)
  have := Finset.card_filter_le Z (M.Y.Adj x)
  rcases ((master_charged_restriction_floor M).2 R).2.1 V' with ⟨f,g,l,_⟩
  rw [show M.potential Z = 4 * (Z.card : ℤ) + (∑ v ∈ Z, M.demand v) -
    (inducedEdges M.Y Z : ℤ) from rfl] at p
  have fx : (Z.filter (fun v => M.Y.Adj x v)) = Z.filter (M.Y.Adj x) := by ext; simp
  have fr : (Z.filter (fun v => M.Y.Adj r v)) = Z.filter (M.Y.Adj r) := by ext; simp
  rw [fx,fr] at hp
  by_cases z : Z = ∅
  · rw [z,Finset.union_empty] at un
    rw [← un,cPot M x C h sz]
    have := Finset.card_filter_le C (M.Y.Adj x)
    omega
  have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp z)
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
  (x : M.Vert) (C : Finset M.Vert)

private lemma splitBig (h : Block M x C) (sz : C.card = 4)
    (eq : ∀ v ∈ C, M.load v = M.load x)
    (y r s : M.Vert) (hy : y ∈ C) (hr : r ∈ C)
    (ys : M.Y.Adj y s) (xs : ¬ M.Y.Adj x s) (rs : ¬ M.Y.Adj r s)
    (A : Finset M.Vert) (sub : C ⊆ A) (xa : x ∉ A) (sa : s ∉ A)
    (pa : M.potential A ≤ 17) : False := by
  classical
  let T := Finset.univ.filter (fun t => M.Y.Adj x t ∧ ¬ M.IsUnitVert t ∧
      t ∉ C ∧ ∀ v ∈ C, ¬ M.Y.Adj v t)
  have mt (t) : t ∈ T ↔ M.Y.Adj x t ∧ ¬ M.IsUnitVert t ∧
      t ∉ C ∧ ∀ v ∈ C, ¬ M.Y.Adj v t := by simp [T]
  have ex : T.Nonempty := by
    obtain ⟨t,ht⟩ := blockPrivate M x C h
    exact ⟨t,(mt _).mpr ht⟩
  obtain ⟨t,ht,choice⟩ : ∃ t ∈ T, t ∈ A → T ⊆ A := by
    by_cases z : T ⊆ A
    · exact ⟨ex.choose,ex.choose_spec,fun _ => z⟩
    obtain ⟨t,ht,nt⟩ := Finset.not_subset.mp z
    exact ⟨t,ht,fun h => (nt h).elim⟩
  obtain ⟨xt,nt,tc,miss⟩ := (mt t).mp ht
  have yr : y ≠ r := fun e => rs (e ▸ ys)
  have xr := (h.sub _ hr).2
  have sx : s ≠ x := fun e => rs (e.symm ▸ xr.symm)
  have ne : r ≠ t := fun e => tc (e ▸ hr)
  obtain ⟨R,L,xl,cl,rl,sl,tl,pl,m,d⟩ := releaseBlock M x C h y r s t hy ys xr
    (h.cl hy hr yr) xt xs sx tc rs (miss r hr) ne (eq r hr) (eq y hy)
    {x,y} (by simp [(h.sub _ hy).2]) (by simp) (by simp) (by simp)
  specialize d (by
    intro v
    have n := ((m _).mp v.property).2.2.2
    have yl := cl (Finset.mem_erase.mpr ⟨yr,hy⟩)
    simp [show v.val ≠ x from fun e => n (e.symm ▸ xl),show v.val ≠ y from fun e => n (e.symm ▸ yl)])
  have le := tightShape M x C h r t s y xr (notUnit M _ (h.sub _ hr).1) hy (h.cl hy hr yr) xt nt ne (miss r hr) ys xs L xl cl rl tl sl (by omega)
  have nx : x ∉ C := fun e => xa (sub e)
  have eL : L = insert x (C.erase r) := by
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.insert_subset xl cl)
      (by rw [Finset.card_insert_of_notMem (by simp [nx]),Finset.card_erase_of_mem hr,sz]; omega)
  have low := singleFloor M x r t h.unit ne (miss _ hr) xr xt (notUnit M _ (h.sub _ hr).1)
    nt L xl rl tl (by rw [eL,Finset.card_insert_of_notMem (by simp [nx]),Finset.card_erase_of_mem hr,sz])
  have p : M.load x = 0 := by have := eq r hr; omega
  subst L
  by_cases ta : t ∈ A
  · let S := A.erase t
    have cs : C ⊆ S := fun v hv => Finset.mem_erase.mpr ⟨fun e => tc (e ▸ hv),sub hv⟩
    have le := splitEstimate M x C h sz r t s hr tc R m d S cs (by simp [S,xa])
      (by simp [S,sa]) (by simp [S])
    have big := manyPrivate M x C h p T mt
    have dis : Disjoint C (T.erase t) := Finset.disjoint_left.mpr fun v hv a =>
      ((mt _).mp (Finset.mem_erase.mp a).2).2.2.1 hv
    have ge : C ∪ T.erase t ⊆ S.filter (M.Y.Adj x) := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw|hw
      · exact Finset.mem_filter.mpr ⟨cs hw,(h.sub _ hw).2⟩
      obtain ⟨nw,hw⟩ := Finset.mem_erase.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨nw,choice ta hw⟩,((mt _).mp hw).1⟩
    have card := Finset.card_le_card ge
    rw [Finset.card_union_of_disjoint dis,sz,Finset.card_erase_of_mem ht] at card
    have := le.2 (by omega)
    have hstep := potInsert M t S (by simp [S])
    rw [show insert t S = A from Finset.insert_erase ta] at hstep
    have ub := Finset.card_le_card (Finset.filter_subset_filter (M.Y.Adj t) (Finset.subset_univ S))
    rw [degAll] at ub
    unfold LoadedMinFailure.demand at hstep
    omega
  exact (by have := (splitEstimate M x C h sz r t s hr tc R m d A sub xa sa ta).1; omega)

private lemma privateClique (h : Block M x C) (sz : C.card = 4)
    (eq : ∀ v ∈ C, M.load v = M.load x) (y : M.Vert) (hy : y ∈ C)
    (r s : M.Vert) (rs : r ≠ s) (yr : M.Y.Adj y r) (ys : M.Y.Adj y s)
    (rx : r ≠ x) (sx : s ≠ x) (xr : ¬ M.Y.Adj x r) (xs : ¬ M.Y.Adj x s) :
    M.Y.Adj r s := by
  by_contra hn
  obtain ⟨A,sub,xa,ra,sa,pa⟩ := smallPotential M x C h eq y r s hy rs hn yr ys rx sx xr xs
  apply commonBig M x C h sz r s rs hn _ A sub xa ra sa rx sx pa
  intro v hv
  constructor
  · by_contra nv
    exact splitBig M x C h sz eq y v r hy hv yr xr (mt Adj.symm nv) A sub xa ra pa
  · by_contra nv
    exact splitBig M x C h sz eq y v s hy hv ys xs (mt Adj.symm nv) A sub xa sa pa
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
  (x : M.Vert) (C : Finset M.Vert)

private lemma noFree (h : Block M x C) (sz : C.card = 4) (eq : ∀ v ∈ C, M.load v = M.load x)
    (y s v t : M.Vert) (hy : y ∈ C) (ys : M.Y.Adj y s)
    (xs : ¬ M.Y.Adj x s) (sx : s ≠ x) (xv : M.Y.Adj x v) (yv : M.Y.Adj y v) (vc : v ∉ C)
    (xt : M.Y.Adj x t) (nt : ¬ M.IsUnitVert t) (tc : t ∉ C) (yt : ¬ M.Y.Adj y t)
    (vs : ¬ M.Y.Adj v s) (vt : ¬ M.Y.Adj v t) (pv : M.load v = M.load x) : False := by
  classical
  have nv : ¬ M.IsUnitVert v := fun uv =>
    ((short_clique_boundary M).2 x v h.unit uv xv).1 y (h.sub _ hy).1 ⟨(h.sub _ hy).2,yv.symm⟩
  have ne : v ≠ t := fun e => yt (e ▸ yv)
  obtain ⟨R,A,xa,ca,va,sa,ta,pa,_⟩ := releaseBlock M x C h y v s t hy ys xv yv xt xs sx tc
    vs vt ne pv (eq _ hy) {x,y} (by simp [(h.sub _ hy).2]) (by simp) (by simp) (by simp)
  have l := tightShape M x C h v t s y xv nv hy yv xt nt ne vt ys xs A xa ca va ta sa (by omega)
  rw [Finset.erase_eq_of_notMem vc] at ca
  have le := Finset.card_le_card (Finset.insert_subset xa ca)
  rw [Finset.card_insert_of_notMem (fun e => (h.sub _ e).2.ne rfl)] at le
  omega

private lemma completeBlock (h : Block M x C) (sz : C.card = 4) (eq : ∀ w ∈ C, M.load w = M.load x)
    (y s v : M.Vert) (hy : y ∈ C) (ys : M.Y.Adj y s) (sx : s ≠ x)
    (xs : ¬ M.Y.Adj x s) (xv : M.Y.Adj x v) (yv : M.Y.Adj y v) (vc : v ∉ C) :
    (∀ r ∈ C, M.Y.Adj r s) ∧
    (∀ r ∈ C, M.Y.Adj r v) := by
  classical
  have all (r) (hr : r ∈ C) : M.Y.Adj r v := by
    by_cases e : r = y
    · exact e.symm ▸ yv
    exact blockCommon M x C h y hy _ _ (h.sub _ hr).2 xv (h.cl hy hr (Ne.symm e)) yv
      (fun a => vc (a ▸ hr))
  refine ⟨?_,all⟩
  intro r hr
  by_contra rs
  obtain ⟨t,xt,nt,tc,miss⟩ := blockPrivate M x C h
  have yr : M.Y.Adj y r := h.cl hy hr (fun e => rs (e ▸ ys))
  have xr := (h.sub _ hr).2
  have ne : r ≠ t := fun e => tc (e ▸ hr)
  have nv : ¬ M.IsUnitVert v := fun uv =>
    ((short_clique_boundary M).2 x v h.unit uv xv).1 y (h.sub _ hy).1 ⟨(h.sub _ hy).2,yv.symm⟩
  have pv := blockMin M x C h v xv nv
  have legal : M.load r < M.load v ∨ (M.load r = M.load v ∧ (M.Y.Adj v s ∨ M.Y.Adj v t)) := by
    have := eq r hr
    by_cases e : M.load r < M.load v
    · exact Or.inl e
    refine Or.inr ⟨by omega,?_⟩
    by_contra! n
    exact noFree M x C h sz eq y s v t hy ys xs sx xv yv vc xt nt tc (miss y hy) n.1 n.2 (by omega)
  let Z : Finset M.Vert := {x,y,v}
  obtain ⟨R,A,xa,ca,ra,sa,ta,pa,m,_⟩ := releaseBlock M x C h y r s t hy ys xr yr xt xs sx tc
    rs (miss _ hr) ne (eq r hr) (eq y hy) Z (by simp [Z,(h.sub _ hy).2,xv,yv])
      (by simp [Z]) (by simp [Z]) (by
        intro w hw wx wy
        have wv : w = v := by simpa [Z,wx,wy] using hw
        subst w
        exact ⟨(all r hr).symm,legal⟩)
  have l := tightShape M x C h r t s y xr (notUnit M _ (h.sub _ hr).1) hy yr xt nt ne
    (miss _ hr) ys xs A xa ca ra ta sa (by omega)
  have nx : x ∉ C := fun e => (h.sub _ e).2.ne rfl
  have aeq : insert x (C.erase r) = A := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset xa ca) (by
      rw [Finset.card_insert_of_notMem (by simp [nx]),Finset.card_erase_of_mem hr,sz]; omega)
  have fl := singleFloor M x r t h.unit ne (miss r hr) xr xt (notUnit M _ (h.sub _ hr).1)
    nt A xa ra ta (by rw [← aeq,Finset.card_insert_of_notMem (by simp [nx]),Finset.card_erase_of_mem hr,sz])
  have vs : v ≠ s := fun e => xs (e ▸ xv)
  have vt : v ≠ t := fun e => miss y hy (e ▸ yv)
  have cost := Finset.card_pos.mpr (show (R.fVerts.filter (· ∈ Z)).Nonempty from
    ⟨v,Finset.mem_filter.mpr ⟨(m _).mpr ⟨(all _ hr).ne',vs,vt,by simp [← aeq,xv.ne',vc]⟩,by simp [Z]⟩⟩)
  omega

private lemma threeSets (h : Block M x C) (sz : C.card = 4) (eq : ∀ w ∈ C, M.load w = M.load x) :
    ∃ S P : Finset M.Vert, M.load x = 1 ∧ S.card = 3 ∧ P.card = 4 ∧
      M.Y.IsClique S ∧ M.Y.IsClique P ∧
      (∀ v ∈ S, v ∉ C ∧ M.Y.Adj x v ∧ ∀ r ∈ C, M.Y.Adj r v) ∧
      (∀ w ∈ P, w ∉ C ∧ w ≠ x ∧ ¬ M.Y.Adj x w ∧ ∀ r ∈ C, M.Y.Adj r w) := by
  classical
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  let J := Finset.univ.filter (fun v => M.Y.Adj y v ∧ v ≠ x ∧ v ∉ C)
  let S := J.filter (M.Y.Adj x)
  let P := J.filter (fun w => ¬ M.Y.Adj x w)
  have ms (v) : v ∈ S ↔ (M.Y.Adj y v ∧ v ≠ x ∧ v ∉ C) ∧ M.Y.Adj x v := by simp [S,J]
  have mp (v) : v ∈ P ↔ (M.Y.Adj y v ∧ v ≠ x ∧ v ∉ C) ∧ ¬ M.Y.Adj x v := by simp [P,J]
  have n : S.card + P.card + M.load x = 8 := by
    have xy := (h.sub _ hy).2
    have nx : x ∉ C := fun e => (h.sub _ e).2.ne rfl
    have nxy : x ∉ J := by simp [J]
    have dis : Disjoint (C.erase y) J := Finset.disjoint_left.mpr fun v hv h' =>
      (Finset.mem_filter.mp h').2.2.2 (Finset.mem_erase.mp hv).2
    have en : Finset.univ.filter (M.Y.Adj y) = insert x (C.erase y ∪ J) := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_union,
        Finset.mem_erase,J]
      have := xy.symm
      have h1 (hv : v ∈ C) (ne : v ≠ y) := h.cl hy hv ne.symm
      have h2 (hv : M.Y.Adj y v) := hv.ne'
      grind
    have e := congrArg Finset.card en
    rw [degAll,Finset.card_insert_of_notMem (by simp [nx,nxy]),
      Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem hy,sz] at e
    have d := (h.sub _ hy).1
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at d
    have : S.card + P.card = J.card := Finset.card_filter_add_card_filter_not _
    have := eq _ hy
    omega
  have clp : M.Y.IsClique P := by
    intro a ha b hb ne
    obtain ⟨⟨ya,ax,_⟩,xa⟩ := (mp a).mp ha
    obtain ⟨⟨yb,bx,_⟩,xb⟩ := (mp b).mp hb
    exact privateClique M x C h sz eq y hy a b ne ya yb ax bx xa xb
  have cls : M.Y.IsClique S := by
    intro a ha b hb ne
    exact blockCommon M x C h y hy a b ((ms _).mp ha).2 ((ms _).mp hb).2
      ((ms _).mp ha).1.1 ((ms _).mp hb).1.1 ne
  have sc (v) (hv : v ∈ S) : v ∉ C ∧ M.Y.Adj x v ∧ ∀ r ∈ C, M.Y.Adj r v := by
    obtain ⟨⟨yv,_,vc⟩,xv⟩ := (ms _).mp hv
    refine ⟨vc,xv,?_⟩
    intro r hr
    by_cases e : r = y
    · exact e.symm ▸ yv
    exact blockCommon M x C h y hy _ _ (h.sub _ hr).2 xv (h.cl hy hr (Ne.symm e)) yv
      (fun a => vc (a ▸ hr))
  have nS : S.card ≤ 3 := by
    have cl : M.Y.IsClique (↑(C ∪ S) : Set M.Vert) := by
      intro a ha b hb ne
      rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
      · exact h.cl ha hb ne
      · exact (sc _ hb).2.2 _ ha
      · exact ((sc _ ha).2.2 _ hb).symm
      · exact cls ha hb ne
    have all (v) (hv : v ∈ C ∪ S) : M.Y.Adj x v :=
      (Finset.mem_union.mp hv).elim (fun a => (h.sub _ a).2) (fun b => (sc _ b).2.1)
    have le := smallClique M (insert x (C ∪ S)) (by
      rw [Finset.coe_insert]; exact cl.insert fun v hv _ => all _ hv)
    rw [Finset.card_insert_of_notMem (fun e => (all _ e).ne rfl),
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv a => (sc _ a).1 hv),sz] at le
    omega
  have lo := blockLow M x C h
  have nP : P.card ≤ 7 := by
    have le := smallClique M (insert y P) (by
      rw [Finset.coe_insert]; exact clp.insert fun v hv _ => ((mp _).mp hv).1.1)
    rw [Finset.card_insert_of_notMem (by simp [mp])] at le
    omega
  have pc (w) (hw : w ∈ P) : w ∉ C ∧ w ≠ x ∧ ¬ M.Y.Adj x w ∧ ∀ r ∈ C, M.Y.Adj r w := by
    obtain ⟨⟨yw,wx,wc⟩,xw⟩ := (mp _).mp hw
    refine ⟨wc,wx,xw,?_⟩
    intro r hr
    by_contra nr
    obtain ⟨t,xt,nt,tc,miss⟩ := blockPrivate M x C h
    have ne : r ≠ t := fun e => tc (e ▸ hr)
    obtain ⟨R,A,xa,ca,ra,sa,ta,pa,_⟩ := releaseBlock M x C h y r w t hy yw (h.sub _ hr).2
      (h.cl hy hr (fun e => nr (e ▸ yw))) xt xw wx tc nr (miss r hr) ne (eq _ hr) (eq _ hy)
      {x,y} (by simp [(h.sub _ hy).2]) (by simp) (by simp) (by simp)
    have fl := singleFloor M x r t h.unit ne (miss r hr) (h.sub _ hr).2 xt
      (notUnit M _ (h.sub _ hr).1) nt A xa ra ta (by
        have le := Finset.card_le_card (Finset.insert_subset xa ca)
        rw [Finset.card_insert_of_notMem (by simp [show x ∉ C from fun e => (h.sub _ e).2.ne rfl]),
          Finset.card_erase_of_mem hr,sz] at le
        omega)
    have := eq r hr
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact nr ((completeBlock M x C h sz eq y w v hy yw wx xw (sc _ hv).2.1
      ((ms _).mp hv).1.1 (sc _ hv).1).1 r hr)
  have pcl : M.Y.IsClique (↑(C ∪ P) : Set M.Vert) := by
    intro a ha b hb ne
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact h.cl ha hb ne
    · exact (pc _ hb).2.2.2 _ ha
    · exact ((pc _ ha).2.2.2 _ hb).symm
    · exact clp ha hb ne
  have le := smallClique M _ pcl
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv a => (pc _ a).1 hv),sz] at le
  exact ⟨S,P,by omega,by omega,by omega,cls,clp,sc,pc⟩
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
  (x : M.Vert) (C : Finset M.Vert)

-- The triangle token test bounds the charge sum on an exterior nonedge.
private lemma highPair (R : ProperChargedRestriction M)
    (hh : R.H ≤ 16) (h7 : ∀ v, R.charge v ≤ 7)
    (a b c i j : R.FVert) (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hc : R.IsCUnit c)
    (ab : R.F.Adj a b) (ac : R.F.Adj a c) (bc : R.F.Adj b c)
    (ai : R.F.Adj a i) (aj : R.F.Adj a j) (bi : R.F.Adj b i) (bj : R.F.Adj b j)
    (ci : R.F.Adj c i) (cj : R.F.Adj c j)
    (ij : i ≠ j) (hn : ¬ R.F.Adj i j)
    (qa : R.charge a = 2) (qi : 3 ≤ R.charge i) :
    13 ≤ R.charge i + R.charge j := by
  classical
  let W : Finset R.FVert := {a,b,c}
  have cw : W.card = 3 := by simp [W,ab.ne,ac.ne,bc.ne]
  have ni : i ∉ W := by simp [W,ai.ne',bi.ne',ci.ne']
  have nj : j ∉ W := by simp [W,aj.ne',bj.ne',cj.ne']
  have fl (A) (sub : W ⊆ A) : 12 ≤ R.piPot A :=
    (((master_charged_restriction_floor M).2 R).2.1 A).2.2.1 (cw ▸ Finset.card_le_card sub)
  have row : HasShortRow R.F W ⟨a,by simp [W]⟩ 1 R.cDemand :=
    triRow _ _ _ _ _ ab bc ac ha hb hc
  have qj : 2 ≤ R.charge j := by
    by_contra! bad
    obtain ⟨A,sub,_,_,le⟩ := token R W _ row j j nj nj (R.F.loopless.irrefl _) aj aj
      (fun v _ => h7 v) (by simp) (fun _ => lt_of_lt_of_eq bad qa.symm)
    have := fl _ sub
    simp at le
    omega
  by_contra! bad
  obtain ⟨A,sub,_,_,le⟩ := token R W _ row i j ni nj hn ai aj
    (fun v _ => h7 v) (fun _ => by dsimp; omega) (fun e => (ij e).elim)
  have := fl _ sub
  simp [ij] at le
  omega

private lemma crossLoad (h : Block M x C) (sz : C.card = 4) (eq : ∀ w ∈ C, M.load w = M.load x)
    (p : M.load x = 1)
    (v w : M.Vert) (vc : v ∉ C) (xv : M.Y.Adj x v) (cv : ∀ r ∈ C, M.Y.Adj r v)
    (_wc : w ∉ C) (wx : w ≠ x) (xw : ¬ M.Y.Adj x w) (cw : ∀ r ∈ C, M.Y.Adj r w)
    (vw : ¬ M.Y.Adj v w) : 4 ≤ M.load v ∧ 4 ≤ M.load w := by
  classical
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  obtain ⟨a,ha,b,hb,c,hc,ar,br,cr,ab,ac,bc⟩ := otherThree M C r h.size
  obtain ⟨t,xt,nt,tc,miss⟩ := blockPrivate M x C h
  have xr := (h.sub _ hr).2
  have rt := miss r hr
  have ne : r ≠ t := fun e => tc (e ▸ hr)
  have pt := blockMin M x C h t xt nt
  have pr := eq r hr
  have nv : ¬ M.IsUnitVert v := fun uv =>
    ((short_clique_boundary M).2 x v h.unit uv xv).1 r (h.sub _ hr).1 ⟨xr,(cv _ hr).symm⟩
  have pv := blockMin M x C h v xv nv
  have big : M.load x < M.load v ∨ M.Y.Adj v t := by
    by_contra! bad
    exact noFree M x C h sz eq r w v t hr (cw _ hr) xw wx xv (cv _ hr) vc xt nt tc rt vw
      bad.2 (by omega)
  have iso : M.IsIsolatedUnit x := by
    refine ⟨h.unit,?_⟩
    intro z uz xz
    obtain ⟨R,m,q,d,e,_,n,_⟩ := deleteMatched M x z r t h.unit uz xz
      (fun e => notUnit M _ (h.sub _ hr).1 (e ▸ uz)) (fun e => nt (e ▸ uz)) ne rt xr xt
    have f (u) (hu : u ∈ C) (ur : u ≠ r) :
        ∃ i : R.FVert, i.val = u ∧ R.IsCUnit i ∧ R.charge i = 2 := by
      have xu := (h.sub _ hu).2
      have du := (h.sub _ hu).1
      have zu : ¬ M.Y.Adj z u := fun a =>
        ((short_clique_boundary M).2 x z h.unit uz xz).1 u du ⟨xu,a⟩
      have un : u ≠ z := fun e => notUnit M _ du (e.symm ▸ uz)
      let i : R.FVert := ⟨u,(m _).mpr ⟨xu.ne',un,ur,fun e => tc (e ▸ hu)⟩⟩
      refine ⟨i,rfl,?_,?_⟩
      · simp [ProperChargedRestriction.IsCUnit,d,i,xu,zu,show M.demand u = 2 from du]
      · simp [q,i,h.cl hr hu ur.symm,mt Adj.symm (miss u hu),eq _ hu,p]
    obtain ⟨i,ei,ui,qi⟩ := f a ha ar
    obtain ⟨j,ej,uj,_⟩ := f b hb br
    obtain ⟨k,ek,uk,_⟩ := f c hc cr
    have := (bounds M).2.1
    have hh : R.H = 12 := by
      have := (((master_charged_restriction_floor M).2 R).2.1 Finset.univ).2.2.1
        (by rw [Finset.card_univ,Fintype.card_coe]; omega)
      rw [← hPot] at this
      omega
    subst a b c
    have := ((master_short_token_and_clique_release M).2.2.1 R (by omega) hh).2 i j k
      ui uj uk (h.cl ha hb ab) (h.cl hb hc bc) (h.cl ha hc ac) (by omega)
    have := (this.2 i).2
    omega
  obtain ⟨R,m,q,d,e,_,_,h7⟩ := deletePair M x r t iso ne rt xr xt
  have f (u) (hu : u ∈ C) (ur : u ≠ r) :
      ∃ i : R.FVert, i.val = u ∧ R.IsCUnit i ∧ R.charge i = 2 := by
    have xu := (h.sub _ hu).2
    let i : R.FVert := ⟨u,(m _).mpr ⟨xu.ne',ur,fun e => tc (e ▸ hu)⟩⟩
    refine ⟨i,rfl,?_,?_⟩
    · simp [ProperChargedRestriction.IsCUnit,d,i,xu,show M.demand u = 2 from (h.sub _ hu).1]
    · simp [q,i,h.cl hr hu ur.symm,mt Adj.symm (miss u hu),eq _ hu,p]
  obtain ⟨i,ei,ui,qi⟩ := f a ha ar
  obtain ⟨j,ej,uj,_⟩ := f b hb br
  obtain ⟨k,ek,uk,_⟩ := f c hc cr
  subst a b c
  let l : R.FVert := ⟨v,(m _).mpr ⟨xv.ne',(cv _ hr).ne',fun e => rt (e ▸ cv _ hr)⟩⟩
  let o : R.FVert := ⟨w,(m _).mpr ⟨wx,(cw _ hr).ne',fun e => xw (e.symm ▸ xt)⟩⟩
  have ql : 3 ≤ R.charge l := by
    rw [q]
    simp only [l,cv _ hr,↓reduceIte,adj_comm (u := t) (v := v)]
    split <;> first | omega | grind
  have := (bounds M).2.1
  have le := highPair M R (by omega) h7 i j k l o ui uj uk (h.cl ha hb ab)
    (h.cl ha hc ac) (h.cl hb hc bc) (cv _ ha) (cw _ ha) (cv _ hb) (cw _ hb)
    (cv _ hc) (cw _ hc) (fun e => xw ((show v = w from congrArg Subtype.val e) ▸ xv)) vw qi ql
  rw [q,q] at le
  simp only [l,o,cv _ hr,cw _ hr,↓reduceIte] at le
  have := ((bounds M).2.2 v).2
  have := ((bounds M).2.2 w).2
  split_ifs at le <;> omega
end

-- A four-clique forces common exterior cliques of orders three and four.
-- Counting their cross edges and loads violates the potential floor.
private lemma linkClique {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x : M.Vert) (hx : M.IsUnitVert x)
    (K : Finset M.Vert)
    (hSub : ∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w)
    (hClique : M.Y.IsClique (K : Set M.Vert)) :
    K.card ≤ 3 := by
  classical
  by_contra! bad
  obtain ⟨C,sub,sz⟩ := Finset.exists_subset_card_eq (show 4 ≤ K.card by omega)
  have h : Block M x C := ⟨hx,by omega,fun v hv => hSub _ (sub hv),
    fun _ ha _ hb => hClique (sub ha) (sub hb)⟩
  have eq := (uniformOrHigh M x C h).resolve_right (noHigher M x C h sz)
  obtain ⟨S,P,p,sc,pc,cls,clp,hs,hp⟩ := threeSets M x C h sz eq
  have dc : Disjoint C S := Finset.disjoint_left.mpr (fun v hv a => (hs _ a).1 hv)
  have dp : Disjoint C P := Finset.disjoint_left.mpr (fun v hv a => (hp _ a).1 hv)
  have sp : Disjoint S P := Finset.disjoint_left.mpr fun v hv a =>
    (hp _ a).2.2.1 (hs _ hv).2.1
  have nx : x ∉ C := fun e => (h.sub _ e).2.ne rfl
  have ns : x ∉ S := fun e => (hs _ e).2.1.ne rfl
  let L := insert x (C ∪ S)
  have xl : x ∉ C ∪ S := by simp [nx,ns]
  have lc : L.card = 8 := by
    unfold L
    rw [Finset.card_insert_of_notMem xl,Finset.card_union_of_disjoint dc,sz,sc]
  have cl : M.Y.IsClique L := by
    have cu : M.Y.IsClique (↑(C ∪ S) : Set M.Vert) := by
      intro a ha b hb ne
      rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
      · exact h.cl ha hb ne
      · exact (hs _ hb).2.2 _ ha
      · exact ((hs _ ha).2.2 _ hb).symm
      · exact cls ha hb ne
    unfold L
    rw [Finset.coe_insert]
    exact cu.insert fun v hv _ => (Finset.mem_union.mp hv).elim (fun e => (h.sub _ e).2)
      (fun e => (hs _ e).2.1)
  have lp : Disjoint P L := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    rcases Finset.mem_insert.mp hv' with e|e
    · exact (hp _ hv).2.1 e
    exact (Finset.mem_union.mp e).elim (hp _ hv).1 (fun a => Finset.disjoint_left.mp sp a hv)
  have cross (v) (hv : v ∈ S) (w) (hw : w ∈ P) (hn : ¬ M.Y.Adj v w) :=
    crossLoad M x C h sz eq p v w (hs _ hv).1 (hs _ hv).2.1 (hs _ hv).2.2
      (hp _ hw).1 (hp _ hw).2.1 (hp _ hw).2.2.1 (hp _ hw).2.2.2 hn
  have heavy (v) (hv : v ∈ S) : 4 ≤ M.load v := by
    by_contra! lo
    have all (w) (hw : w ∈ P) : M.Y.Adj v w := by
      by_contra hn
      have := (cross _ hv _ hw hn).1
      omega
    have cp : M.Y.IsClique (↑(C ∪ P) : Set M.Vert) := by
      intro a ha b hb ne
      rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
      · exact h.cl ha hb ne
      · exact (hp _ hb).2.2.2 _ ha
      · exact ((hp _ ha).2.2.2 _ hb).symm
      · exact clp ha hb ne
    have l := smallClique M (insert v (C ∪ P)) (by
      rw [Finset.coe_insert]
      exact cp.insert fun w hw _ => (Finset.mem_union.mp hw).elim
        (fun e => ((hs _ hv).2.2 _ e).symm) (all _))
    have n : v ∉ C ∪ P := fun e => (Finset.mem_union.mp e).elim (hs _ hv).1
      (Finset.disjoint_left.mp sp hv)
    rw [Finset.card_insert_of_notMem n,Finset.card_union_of_disjoint dp,sz,pc] at l
    omega
  have sumL : 17 ≤ ∑ v ∈ L, (M.load v : ℤ) := by
    have le := Finset.sum_le_sum (s := S) (f := fun _ => (4 : ℤ)) (g := fun v => (M.load v : ℤ))
      (fun v hv => by have := heavy v hv; omega)
    rw [Finset.sum_const,sc,nsmul_eq_mul] at le
    have ce := Finset.sum_congr (s₁ := C) (f := fun v => (M.load v : ℤ)) (g := fun _ => (1 : ℤ))
      rfl (fun v hv => by rw [eq _ hv,p]; rfl)
    rw [Finset.sum_const,sz,nsmul_eq_mul] at ce
    unfold L
    rw [Finset.sum_insert xl,Finset.sum_union dc,p,ce]
    exact le_trans (by decide : (17 : ℤ) ≤ 1 + (4 * 1 + 3 * 4))
      (add_le_add le_rfl (add_le_add le_rfl le))
  have sumP : 28 ≤ (∑ v ∈ P, (M.load v : ℤ)) +
      ((∑ v ∈ P, (L.filter (M.Y.Adj v)).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum,← Finset.sum_add_distrib]
    have le := Finset.sum_le_sum (s := P) (f := fun _ => (7 : ℤ))
      (g := fun v => (M.load v : ℤ) + (L.filter (M.Y.Adj v)).card) (by
        intro w hw
        have c : C ⊆ L.filter (M.Y.Adj w) := fun v hv => Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hv),((hp _ hw).2.2.2 _ hv).symm⟩
        by_cases hi : 4 ≤ M.load w
        · have := Finset.card_le_card c
          omega
        have s : S ⊆ L.filter (M.Y.Adj w) := by
          intro v hv
          refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hv),?_⟩
          by_contra n
          exact hi (cross _ hv _ hw (mt Adj.symm n)).2
        have e := Finset.card_le_card (Finset.union_subset c s)
        rw [Finset.card_union_of_disjoint dc] at e
        omega)
    rw [Finset.sum_const,pc,nsmul_eq_mul] at le
    exact le
  let B := Finset.univ \ (P ∪ L)
  obtain ⟨t,xt,_,tc,miss⟩ := blockPrivate M x C h
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have tb : t ∈ B := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro a
    rcases Finset.mem_union.mp a with tp|tl
    · exact (hp _ tp).2.2.1 xt
    rcases Finset.mem_insert.mp tl with e|e
    · exact xt.ne' e
    exact (Finset.mem_union.mp e).elim tc (fun ts => miss r hr ((hs _ ts).2.2 _ hr))
  have l := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have f := l.2.2.2.2.2.2.1 B ⟨t,tb⟩ (by
    simpa only [Fintype.card_coe] using Finset.card_lt_univ_of_notMem
      (show x ∉ B by simp [B,L]))
  have := Finset.card_pos.mpr (show B.Nonempty from ⟨t,tb⟩)
  unfold excessCapK at f
  have e := l.2.2.2.2.2.2.2 (P ∪ L)
  rw [unionEdges P L lp,Finset.sum_union lp,Finset.card_union_of_disjoint lp] at e
  have el := edgeCountClique M.Y L cl
  have ep := edgeCountClique M.Y P clp
  rw [lc] at el
  rw [pc] at ep
  have := (bounds M).2.1
  change _ = M.excess - M.potential B at e
  omega

/-- **Lemma: Components and Cliques of
    `Y[N_Y(x) ∩ W]` at Arbitrary Maximum Degree.** -/
theorem double_neighborhood_link_bounds {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x : M.Vert) (hx : M.IsUnitVert x) :
    let X : Set M.Vert := { w | M.IsDoubleVert w ∧ M.Y.Adj x w }
    (∀ K : Finset M.Vert, (∀ w ∈ K, w ∈ X) → M.Y.IsClique (K : Set M.Vert) → K.card ≤ 4) ∧
    (∀ C : (M.Y.induce X).ConnectedComponent,
      Nat.card { u : X // (M.Y.induce X).connectedComponentMk u = C } ≤ 5) ∧
    ((M.IsMatedUnit x ∨ ∀ w ∈ X, 0 < M.load w) →
      ∀ u v w : M.Vert, u ∈ X → v ∈ X → w ∈ X → v ≠ w →
        M.Y.Adj u v → M.Y.Adj v w → M.Y.Adj u w ∨ u = w) := by
  classical
  intro X
  have sub (u : X) : M.IsDoubleVert u.val ∧ M.Y.Adj x u.val := u.property
  refine ⟨fun K h c => (linkClique M x hx K h c).trans (by decide),?_,?_⟩
  · intro C
    by_contra! big
    have cl := longChain (M.Y.induce X) C big (by
      intro a b c h v hv
      have block := (master_nonedge_merger_suppression M x b.val a.val c.val ∅ hx
        (sub b).1 (sub b).2 (fun e => h.2.2.1 (Subtype.ext e)) h.2.2.2 (sub a).2
        (sub c).2 h.1.symm h.2.1 (by simp) (by simp)).2.2.1
      by_contra! hn
      exact block v.val (fun e => hn.1 (Subtype.ext e)) (fun e => hn.2 (Subtype.ext e))
        (sub v).1 ⟨(sub v).2,hv⟩) (sixImpossible M x hx X sub)
    let g : {u : X // (M.Y.induce X).connectedComponentMk u = C} ↪ M.Vert :=
      ⟨fun u => u.val.val,fun _ _ e => Subtype.ext (Subtype.ext e)⟩
    have h := linkClique M x hx (Finset.univ.map g) (by
      intro w hw
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
      exact sub v.val) (by
      intro a ha b hb ne
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hb
      exact cl u.property v.property (fun e => ne (congrArg g (Subtype.ext e))))
    rw [Finset.card_map, Finset.card_univ,← Nat.card_eq_fintype_card] at h
    omega
  · intro cond u v w hu hv hw _ huv hvw
    by_contra! h
    obtain ⟨iso,le,_⟩ := master_nonedge_merger_suppression M x v u w ∅ hx hv.1 hv.2
      h.2 h.1 hu.2 hw.2 huv.symm hvw (by simp) (by simp)
    rcases cond with ⟨_,y,hy,hxy⟩|pos
    · exact iso.2 y hy hxy
    · have := pos u hu
      have := pos w hw
      have := (bounds M).2.1
      omega

/-- **Lemma: Matched Unit-Pair Nonedge Deletion and Three-Unit-Path
    Endpoint Zero-Charge Rule.** -/
theorem matched_unit_pair_path_endpoints_zero {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x y r s : M.Vert)
    (hx : M.IsUnitVert x) (hy : M.IsUnitVert y) (hxy : M.Y.Adj x y)
    (hr : ¬ M.IsUnitVert r) (hs : ¬ M.IsUnitVert s)
    (hrs : r ≠ s) (hNonAdj : ¬ M.Y.Adj r s)
    (hxr : M.Y.Adj x r) (hxs : M.Y.Adj x s) :
    ∃ R : ProperChargedRestriction M,
      R.H = M.excess + 3 - ((M.load r : ℤ) + (M.load s : ℤ)) ∧
      12 ≤ R.H ∧ R.H ≤ 14 ∧
      (∀ u : M.Vert, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ y ∧ u ≠ r ∧ u ≠ s) ∧
      (∀ u : R.FVert,
        R.charge u = M.load u.1 +
          (by classical exact (if M.Y.Adj r u.1 then 1 else 0) + (if M.Y.Adj s u.1 then 1 else 0))) ∧
      (∀ a b c : R.FVert,
        R.IsCUnit a → R.IsCUnit b → R.IsCUnit c →
        IsInducedPath R.F [a, b, c] →
        R.charge a = 0 ∧ R.charge c = 0) := by
  obtain ⟨R,hm,hq,_,he,hl,hsize,_⟩ := deleteMatched M x y r s hx hy hxy
    (fun h => hr (h ▸ hy)) (fun h => hs (h ▸ hy)) hrs hNonAdj hxr hxs
  have := (bounds M).2.1
  refine ⟨R,by omega,hl,by omega,hm,?_,?_⟩
  · intro v
    rw [hq,Nat.add_assoc]
  · intro a b c ha hb hc hp
    have ab : R.F.Adj a b := (hp.2 ⟨0,by simp⟩ ⟨1,by simp⟩).mpr (Or.inl rfl)
    have bc : R.F.Adj b c := (hp.2 ⟨1,by simp⟩ ⟨2,by simp⟩).mpr (Or.inl rfl)
    have ac : a ≠ c := fun e => (List.nodup_cons.mp hp.1).1 (by simp [e])
    have hn : ¬ R.F.Adj a c := fun h => (by decide :
      ¬ ((0 : ℕ) + 1 = 2 ∨ (2 : ℕ) + 1 = 0)) ((hp.2 ⟨0,by simp⟩ ⟨2,by simp⟩).mp h)
    exact ⟨pathZero R (by omega) (by omega) a b c ha hb hc ab bc ac hn,
      pathZero R (by omega) (by omega) c b a hc hb ha bc.symm ab.symm ac.symm (mt Adj.symm hn)⟩

/-- **Lemma: Clique Number at Most Three in `Y[N_Y(x) ∩ W]`.** -/
theorem unit_double_neighbors_clique_le_three {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x : M.Vert) (hx : M.IsUnitVert x)
    (K : Finset M.Vert)
    (hSub : ∀ w ∈ K, M.IsDoubleVert w ∧ M.Y.Adj x w)
    (hClique : M.Y.IsClique (K : Set M.Vert)) :
    K.card ≤ 3 := by
  exact linkClique M x hx K hSub hClique

/-- **Lemma: Charged Edge Estimate and Positive-Load Side Rigidity.** -/
theorem charged_edge_estimate_and_side_rigidity {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    (∀ (R : ProperChargedRestriction M), R.H ≤ 14 → (∀ v : R.FVert, R.charge v ≤ 7) →
      ∀ j k : R.FVert, R.IsCUnit j → R.IsCUnit k → R.F.Adj j k →
        (2 ≤ Nat.card { w : R.FVert // w ≠ j ∧ ¬ R.F.Adj j w } → R.charge j ≤ 2) ∧
        ((∃ w : R.FVert, w ≠ j ∧ w ≠ k ∧ ¬ R.F.Adj j w ∧ ¬ R.F.Adj k w) →
          min (R.charge j) (R.charge k) ≤ 2)) ∧
    (∀ (u z : M.Vert) (C W₀ O : Finset M.Vert),
      M.IsIsolatedUnit u → (M.load u = 1 ∨ M.load u = 2) →
      (∀ v : M.Vert, M.Y.Adj u v → M.load u ≤ M.load v) →
      M.IsCenterVert z → M.Y.Adj u z →
      C.card = 3 → W₀.card = 4 - M.load u → O.card = 3 →
      (∀ w ∈ C, M.IsDoubleVert w ∧ M.Y.Adj u w ∧ M.Y.Adj z w) →
      (∀ w ∈ W₀, M.IsDoubleVert w ∧ M.Y.Adj u w ∧ M.Y.Adj z w) →
      (∀ w ∈ O, M.IsDoubleVert w ∧ M.Y.Adj u w) →
      M.Y.IsClique (C : Set M.Vert) → M.Y.IsClique (W₀ : Set M.Vert) → M.Y.IsClique (O : Set M.Vert) →
      IsAnticomplete M.Y (C : Set M.Vert) (W₀ : Set M.Vert) →
      IsAnticomplete M.Y (O : Set M.Vert) (C : Set M.Vert) →
      IsAnticomplete M.Y (O : Set M.Vert) (W₀ : Set M.Vert) →
      M.load u = 1 ∧ (∀ w ∈ C, M.load w = 1) ∧ (∀ w ∈ W₀, M.load w = 1) ∧
      (∀ w₁ ∈ C, ∀ w₂ ∈ C, ∀ s : M.Vert, s ∉ C → (M.Y.Adj w₁ s ↔ M.Y.Adj w₂ s)) ∧
      (∀ w₁ ∈ W₀, ∀ w₂ ∈ W₀, ∀ s : M.Vert, s ∉ W₀ → (M.Y.Adj w₁ s ↔ M.Y.Adj w₂ s))) := by
  refine ⟨(master_short_token_and_clique_release M).2.2.2,?_⟩
  intro u z C W O hu hg hmin hz huz cc cw co hc hw ho cl wl ol ca oc ow
  have gu : M.load u = 1 := by
    rcases hg with h|h
    · exact h
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
    obtain ⟨j,hj,k,hk,jr,kr,jk⟩ := pick3 C cc r hr
    exact (triangleHigh M u j r k hu (by omega) hmin (hc _ hj).1 (hc _ hr).1
      (hc _ hk).1 (hc _ hj).2.1 (hc _ hr).2.1 (hc _ hk).2.1
      (cl hj hr jr) (cl hj hk jk) (cl hr hk kr.symm)).elim
  have cw' : W.card = 3 := by omega
  obtain ⟨pc,ec⟩ := side M u z C W O hu gu hmin hz huz cc cw' co hc hw ho cl wl ol ca oc ow
  have wc : IsAnticomplete M.Y W C := fun _ ha _ hb => mt Adj.symm (ca hb ha)
  obtain ⟨pw,ew⟩ := side M u z W C O hu gu hmin hz huz cw' cc co hw hc ho wl cl ol wc ow oc
  exact ⟨gu,pc,pw,ec,ew⟩

/-- **Lemma: Matching and Isolates in
    `Y[N_Y(x) ∩ W]` at Locally Minimal Load $\ge 2$.** -/
theorem local_min_load_two_double_matching {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x : M.Vert)
    (hx : M.IsIsolatedUnit x) (hLoad : 2 ≤ M.load x)
    (hMin : ∀ s : M.Vert, M.Y.Adj x s → M.load x ≤ M.load s) :
    ∀ w : M.Vert, M.IsDoubleVert w → M.Y.Adj x w →
      Nat.card { w' : M.Vert // M.IsDoubleVert w' ∧ M.Y.Adj x w' ∧ M.Y.Adj w w' } ≤ 1 := by
  classical
  intro w hw hxw
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton]
  constructor
  rintro ⟨j,hj,hxj,hwj⟩ ⟨k,hk,hxk,hwk⟩
  apply Subtype.ext
  change j = k
  by_contra hne
  by_cases he : M.Y.Adj j k
  · exact triangleHigh M x w j k hx hLoad hMin hw hj hk hxw hxj hxk hwj hwk he
  have h := (master_nonedge_merger_suppression M x w j k ∅ hx.1 hw hxw hne he
    hxj hxk hwj hwk (by simp) (by simp)).2.1
  have := hMin _ hxj
  have := (bounds M).2.1
  omega

end EarthMoon
