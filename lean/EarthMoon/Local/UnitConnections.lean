import EarthMoon.Polynomial.Base
import EarthMoon.Polynomial.LoadedMin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Matched Unit Loads, Short-Row Residual Degrees, and Double-Pair Connections

Main declarations:
- `EarthMoon.matched_unit_load_le_one`
- `EarthMoon.short_power_residual_degree_ge_two`
- `EarthMoon.double_pair_unit_connections_le_two`
- `EarthMoon.common_double_clique_lt_demand_sum`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

open Finset

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V}

omit [Fintype V] in
private theorem orientation_exists (G : SimpleGraph V) : Nonempty (EdgeOrientation G) := by
  have h : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨⟨(u,v), he⟩, rfl⟩
  exact ⟨⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩⟩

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

private theorem bip_ind (D : SimpleGraph V) (h : IsBiplanar D)
    (S : Set V) [Fintype S] : IsBiplanar (D.induce S) :=
  isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.1 D S h


variable (M : LoadedMinFailure D)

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

end

private abbrev Pairs4 := { q : Fin 4 × Fin 4 // q.1 < q.2 }

private lemma six (g : Fin 4 → Fin 4 → ℤ) :
    (∑ p : Pairs4, g p.1.1 p.1.2) =
      g 0 1 + g 0 2 + g 0 3 + g 1 2 + g 1 3 + g 2 3 := by
  have h : (univ : Finset Pairs4) = {⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩,
      ⟨(0,3), by decide⟩, ⟨(1,2), by decide⟩, ⟨(1,3), by decide⟩, ⟨(2,3), by decide⟩} := by
    decide
  rw [h]
  simp [add_assoc]

private def bonus (a b : ℤ) := max 0 (max (a - 1) (b - 1))

private lemma bonus_bound (a b c d p r : ℤ)
    (ht : a + b + c + d + p + r = 11) (hp : 0 ≤ p) (hp' : p ≤ 5)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : r = 1 → p ≤ 1) :
    let C := bonus a b + bonus a c + bonus a d + bonus b c + bonus b d + bonus c d
    18 ≤ 2 * (C + p) + r ∧ (p ≤ 2 → 21 ≤ 2 * (C + p) + r) := by
  have hb (x y : ℤ) : x - 1 ≤ bonus x y ∧ y - 1 ≤ bonus x y :=
    ⟨le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
  suffices ∀ t : ℤ, a+b+c+d + 2*a - 6 ≤ t → a+b+c+d + 2*b - 6 ≤ t →
      a+b+c+d + 2*c - 6 ≤ t → a+b+c+d + 2*d - 6 ≤ t →
      18 ≤ 2 * (t + p) + r ∧ (p ≤ 2 → 21 ≤ 2 * (t + p) + r) by
    dsimp only
    apply this
    all_goals linarith only [hb a b, hb a c, hb a d, hb b c, hb b d, hb c d]
  intro t ha hb' hc hd
  let s := a+b+c+d
  have h2 : s + 4 - 6 ≤ t := by
    by_contra! h
    have : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 := by omega
    omega
  have h3 : 9 ≤ s → s + 6 - 6 ≤ t := by
    intro h
    by_contra! h'
    have : a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2 := by omega
    omega
  omega

section
variable {V : Type*} [Fintype V]

private lemma four_parts (G : SimpleGraph V) [DecidableEq V] (T : Finset V)
    (U : Fin 4 → Finset V) (hu : U 0 ∪ U 1 ∪ (U 2 ∪ U 3) = T)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (b : V → ℤ) :
    (∑ p : Pairs4, ((inducedEdges G (U p.1.1 ∪ U p.1.2) : ℤ) -
      ∑ v ∈ U p.1.1 ∪ U p.1.2, b v)) =
      2 * (∑ i, (inducedEdges G (U i) : ℤ)) + inducedEdges G T - 3 * ∑ v ∈ T, b v := by
  have h01 := hd 0 1 (by decide)
  have h23 := hd 2 3 (by decide)
  have h : Disjoint (U 0 ∪ U 1) (U 2 ∪ U 3) := by
    simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨hd _ _ (by decide), hd _ _ (by decide)⟩, hd _ _ (by decide), hd _ _ (by decide)⟩
  rw [six (fun i j => (inducedEdges G (U i ∪ U j) : ℤ) - ∑ v ∈ U i ∪ U j, b v),
    Fin.sum_univ_four, ← hu, edge_add G _ _ h]
  have split (v : V) : degIn G (U 2 ∪ U 3) v = degIn G (U 2) v + degIn G (U 3) v := by
    simp only [degIn_sum, sum_union h23]
  simp only [edge_add G _ _ h01, edge_add G _ _ h23, edge_add G _ _ (hd 0 2 (by decide)),
    edge_add G _ _ (hd 0 3 (by decide)), edge_add G _ _ (hd 1 2 (by decide)),
    edge_add G _ _ (hd 1 3 (by decide)), sum_union h, sum_union h01, sum_union h23,
    sum_union (hd 0 2 (by decide)), sum_union (hd 0 3 (by decide)),
    sum_union (hd 1 2 (by decide)), sum_union (hd 1 3 (by decide)), split, sum_add_distrib,
    Nat.cast_add]
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma unit_bonus (U : Fin 4 → Finset M.Vert)
    (hs : ∀ x, (∑ i, degIn M.Y (U i) x) + degIn M.Y M.units x = deg M.Y x)
    (x : M.Vert) (hx : x ∈ M.units) :
    let C := ∑ q : Pairs4, bonus (degIn M.Y (U q.1.1) x) (degIn M.Y (U q.1.2) x)
    let B := 2 * (C + M.load x) + (degIn M.Y M.units x : ℤ)
    18 ≤ B ∧ (M.load x ≤ 2 → 21 ≤ B) := by
  have hux := (mem_filter.mp hx).2
  have he : degIn M.Y M.units x = Nat.card {y // M.IsUnitVert y ∧ M.Y.Adj x y} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp [LoadedMinFailure.units])
  have hr := (unit_sites_matching M).1 x hux
  have hm : (degIn M.Y M.units x : ℤ) = 1 → (M.load x : ℤ) ≤ 1 := by
    intro h
    obtain ⟨y, hy, hxy⟩ := Nat.card_pos_iff.mp
      (by omega : 0 < Nat.card {y // M.IsUnitVert y ∧ M.Y.Adj x y}) |>.1
    exact_mod_cast ((unit_edge_loads_le_one M).1 x y hux hy hxy).1
  have hp := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 x
  have ht := hs x
  rw [Fin.sum_univ_four] at ht
  change (deg M.Y x : ℤ) + M.load x - 10 = 1 at hux
  dsimp only
  rw [six (fun i j => bonus (degIn M.Y (U i) x) (degIn M.Y (U j) x))]
  have h := bonus_bound (degIn M.Y (U 0) x) (degIn M.Y (U 1) x) (degIn M.Y (U 2) x) (degIn M.Y (U 3) x) _ _ (by omega) (by omega) (by omega) (by omega) (by omega) hm
  exact ⟨h.1, fun hle => h.2 (by omega)⟩

private lemma aggregate_bonus (C : M.Vert → ℤ)
    (hC : ∀ x ∈ M.units, let B := 2 * (C x + M.load x) + (degIn M.Y M.units x : ℤ);
                          18 ≤ B ∧ (M.load x ≤ 2 → 21 ≤ B))
    (hL : 8 ≤ M.units.card) :
    let T := univ \ M.units
    0 < (inducedEdges M.Y T : ℤ) - 3 * (∑ v ∈ T, M.demand v) + ∑ x ∈ M.units, C x := by
  classical
  intro T
  obtain ⟨hn, _, hh, _, _, _, _, ht⟩ :=
    (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have size : Fintype.card M.Vert = M.verts.card := Fintype.card_coe _
  have he := biplanar_edge_bound.2.2.2.1 M.Y (by omega) (bip_ind D M.isBiplanar_D _)
  have htcard : T.card + M.units.card = M.verts.card := by
    rw [← size, ← card_univ, ← card_sdiff_add_card_eq_card (subset_univ M.units)]
  have hLsum : ∑ x ∈ M.units, M.demand x = (M.units.card : ℤ) := by
    rw [sum_congr (g := fun _ => (1 : ℤ)) rfl (fun x (hx : x ∈ M.units) => show M.demand x = 1 from (mem_filter.mp hx).2)]
    simp
  have hb : (∑ v ∈ T, M.demand v) + M.units.card =
      2 * (numEdges M.Y : ℤ) + (∑ v, (M.load v : ℤ)) - 10 * M.verts.card := by
    rw [← hLsum, sum_sdiff (subset_univ M.units)]
    simp only [LoadedMinFailure.demand, sum_sub_distrib, sum_add_distrib, sum_const,
      nsmul_eq_mul, card_univ, size, ← Nat.cast_sum, handshake, Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_comm (M.verts.card : ℤ)]
  have htel := ht M.units
  unfold LoadedMinFailure.potential at htel
  unfold LoadedMinFailure.excess at hh htel
  let B (x : M.Vert) := 2 * (C x + M.load x) + (degIn M.Y M.units x : ℤ)
  have hB : (∑ x ∈ M.units, B x) = 2 * ((∑ x ∈ M.units, C x) +
      ∑ x ∈ M.units, (M.load x : ℤ)) + 2 * (inducedEdges M.Y M.units : ℤ) := by
    simp only [B, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, handshake_in, Nat.cast_mul,
      Nat.cast_ofNat]
  have hl : 18 * (M.units.card : ℤ) ≤ ∑ x ∈ M.units, B x := by
    simpa [mul_comm] using (sum_le_sum (s := M.units) (f := fun _ => (18 : ℤ))
      (g := B) fun x hx => (hC x hx).1)
  by_contra! h
  have hbnd : (∑ x ∈ M.units, B x) ≤ 16 * (M.units.card : ℤ) + 18 := by
    linarith! only [hh, he, size, htcard, hb, htel, hB, h]
  have pl : ∀ x ∈ M.units, (3 : ℤ) ≤ M.load x := by
    intro x hx
    by_contra! hhx
    have hi : 21 ≤ B x := (hC x hx).2 (by omega)
    have hr : 18 * ((M.units.erase x).card : ℤ) ≤ ∑ y ∈ M.units.erase x, B y := by
      simpa [mul_comm] using (sum_le_sum (s := M.units.erase x) (f := fun _ => (18 : ℤ))
        (g := B) fun y hy => (hC y (mem_of_mem_erase hy)).1)
    rw [card_erase_of_mem hx, Nat.cast_sub (by omega : 1 ≤ M.units.card)] at hr
    have := sum_erase_add _ B hx
    omega
  have hp : 3 * (M.units.card : ℤ) ≤ ∑ x ∈ M.units, (M.load x : ℤ) := by
    simpa [mul_comm] using sum_le_sum (s := M.units) (f := fun _ => (3 : ℤ))
      (g := fun x => (M.load x : ℤ)) pl
  have := sum_le_sum_of_subset_of_nonneg (f := fun x => (M.load x : ℤ))
    (subset_univ M.units) (by intros; omega)
  linarith!

end

/-- **Lemma: Matched Unit Load Bound and Four-Part
    Strict Excess Inequality.** -/
theorem matched_unit_load_le_one {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    (∀ x : M.Vert, M.IsMatedUnit x →
      M.load x ≤ 1 ∧ 9 ≤ Nat.card { w : M.Vert // ¬ M.IsUnitVert w ∧ M.Y.Adj x w }) ∧
    (8 ≤ M.units.card →
      ∀ part : M.Vert → Fin 4,
        let U : Fin 4 → Finset M.Vert := fun i =>
          by classical exact (Finset.univ \ M.units).filter (fun v => part v = i)
        let f : ℤ := ∑ i : Fin 4, (inducedEdges M.Y (U i) : ℤ)
        let S : Fin 4 → Fin 4 → ℤ := fun i j =>
          let Uij := by classical exact U i ∪ U j
          (inducedEdges M.Y Uij : ℤ) - (∑ v ∈ Uij, M.demand v) +
            ∑ x ∈ M.units,
              max (0 : ℤ) (max ((degIn M.Y (U i) x : ℤ) - 1) ((degIn M.Y (U j) x : ℤ) - 1))
        2 * f < ∑ p : { q : Fin 4 × Fin 4 // q.1 < q.2 }, S p.1.1 p.1.2) := by
  classical
  constructor
  · intro x hx
    refine ⟨?_, (unit_edge_loads_le_one M).2.1 x hx⟩
    obtain ⟨hu, y, hy, hxy⟩ := hx
    exact ((unit_edge_loads_le_one M).1 x y hu hy hxy).1
  intro hL part U f S
  let T := univ \ M.units
  have hd (i j : Fin 4) (hne : i ≠ j) : Disjoint (U i) (U j) := by
    exact disjoint_left.mpr fun x hi hj =>
      hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hu : U 0 ∪ U 1 ∪ (U 2 ∪ U 3) = T := by
    ext v
    simp only [U, T, mem_union, mem_filter]
    generalize part v = j; fin_cases j <;> simp
  have hs (x : M.Vert) : (∑ i, degIn M.Y (U i) x) + degIn M.Y M.units x = deg M.Y x := by
    have h : Disjoint (U 0 ∪ U 1) (U 2 ∪ U 3) := by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hd _ _ (by decide), hd _ _ (by decide)⟩, hd _ _ (by decide), hd _ _ (by decide)⟩
    have he : degIn M.Y T x + degIn M.Y M.units x = deg M.Y x := by
      rw [← deg_univ]
      simp only [T, degIn_sum, sum_sdiff (subset_univ _)]
    rw [← hu] at he
    simp only [Fin.sum_univ_four, degIn_sum, sum_union h, sum_union (hd 0 1 (by decide)),
      sum_union (hd 2 3 (by decide))] at he ⊢
    omega
  have H := aggregate_bonus M _ (unit_bonus M U hs) hL
  unfold S f
  dsimp only
  rw [sum_add_distrib, four_parts M.Y T U hu hd M.demand, sum_comm (s := univ) (t := M.units)]
  dsimp only [bonus] at H
  linarith! only [H]

section
open MvPolynomial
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


private lemma row_le_deg (ω : EdgeOrientation G) {t : V →₀ ℕ}
    (h : (graphPolynomial G ω).coeff t ≠ 0) (v : V) : t v ≤ deg G v := by
  classical
  rw [expand_coeff] at h
  obtain ⟨f,_,hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hf
  · next ht => subst t; exact Nat.le.intro (tally_compl ω f v)
  · contradiction

private lemma row_total (ω : EdgeOrientation G) {t : V →₀ ℕ}
    (h : (graphPolynomial G ω).coeff t ≠ 0) : (∑ v, t v) = numEdges G := by
  classical
  rw [expand_coeff] at h
  obtain ⟨f,_,hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hf
  · next ht =>
      subst t
      simp only [tally, sum_apply, Finsupp.single_apply]
      rw [Finset.sum_comm]
      simp [numEdges, Nat.card_eq_fintype_card]
  · contradiction

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma exclude_three (U : Finset M.Vert) (i : ↥U)
    (hs : HasShortRow M.Y U i 1 M.demand) (hp : 2 ≤ M.load i.1)
    (he : (deg (M.Y.induce (U : Set M.Vert)) i : ℤ) - M.demand i.1 + 1 = 2)
    (h3 : U.card = 3) : False := by
  classical
  let G := M.Y.induce (U : Set M.Vert)
  have hpos := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1
  have hn : Fintype.card ↥U = 3 := (Fintype.card_coe U).trans h3
  have hl : deg G i = G.degree i := by
    rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hd : G.degree i < Fintype.card ↥U := G.degree_lt_card_verts i
  change (deg G i : ℤ) - M.demand i.1 + 1 = 2 at he
  have hi := (hpos i.1).1
  have hu : M.IsUnitVert i.1 := by unfold LoadedMinFailure.IsUnitVert; omega
  have hn' : Fintype.card (↑U : Set M.Vert) = 3 := hn
  have hall := (G.degree_eq_card_sub_one i).mp (by omega)
  obtain ⟨ω⟩ := orientation_exists G
  obtain ⟨t, ht, _, hpaid⟩ := hs ω
  have hlow (j : ↥U) (hj : j ∈ univ.erase i) : 2 ≤ t j := by
    have hji := (mem_erase.mp hj).1
    have ha : M.Y.Adj i.1 j.1 := hall hji.symm
    have hj' : M.demand j.1 ≠ 1 := fun hu' => by
      have := ((unit_edge_loads_le_one M).1 _ _ hu hu' ha).1
      omega
    have := (hpos j.1).1
    have := hpaid j hji
    omega
  have hsum := sum_le_sum (f := fun _ => 2) (g := fun j => t j) hlow
  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, hn] at hsum
  have htotal : (∑ j, t j) = inducedEdges M.Y U := row_total ω ht
  have hmax := edge_le M.Y U
  rw [h3, show Nat.choose 3 2 = 3 by decide] at hmax
  have := sum_erase_add _ (fun j => t j) (mem_univ i)
  omega

private lemma clique_excess (C : Finset M.Vert) (hc : M.Y.IsClique (C : Set M.Vert))
    (hne : C.Nonempty) (k : ℕ) (hk : k ≤ (univ \ C).card) (hk2 : 2 ≤ k) :
    C.card.choose 2 + (∑ v ∈ C, M.load v) ≤ 6 * C.card + 2 ∧
    (3 ≤ k → C.card.choose 2 + (∑ v ∈ C, M.load v) < 6 * C.card) := by
  obtain ⟨_, _, hmax, _, _, _, hf, ht⟩ :=
    (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have hcard : (univ \ C).card = M.verts.card - C.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_coe]
  have := card_pos.mpr hne
  have hf' := hf _ (card_pos.mp (by omega : 0 < (univ \ C).card)) (by omega)
  have ht' := ht C
  rw [clique_edges _ _ hc, ← Nat.cast_sum] at ht'
  unfold excessCapK at hf'
  omega

private lemma clique_arith (s p q : ℕ) (r : ℤ) (hs : s ≤ 8) (hp : p ≤ 5)
    (he : (s : ℤ) + p + r = 12) (hsum : s * p ≤ q)
    (hb : s.choose 2 + q ≤ 6 * s + 2) :
    2 ≤ r ∧ (r = 2 → 2 ≤ p ∧ (s.choose 2 + q < 6 * s → p = 2 ∧ s = 8 ∧ q ≤ 19)) := by
  by_cases hr : r ≤ 2
  · have : 5 ≤ s := by omega
    interval_cases s <;> norm_num [Nat.choose] at * <;> omega
  · omega

end

/-- **Lemma: Residual Internal Degree Floor at a One-Short Site.** -/
theorem short_power_residual_degree_ge_two {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (U : Finset M.Vert) (i : { u : M.Vert // u ∈ U })
    (hCard : 3 ≤ U.card) (hShort : HasShortRow M.Y U i 1 M.demand) :
    let r_i : ℤ := (deg (M.Y.induce (U : Set M.Vert)) i : ℤ) - M.demand i.1 + 1
    2 ≤ r_i ∧
    (r_i = 2 →
      4 ≤ U.card ∧ M.load i.1 = 2 ∧
      let Ci : Finset M.Vert := by
        classical exact insert i.1 ((Finset.univ \ U).filter (M.Y.Adj i.1))
      Ci.card = 8 ∧ M.Y.IsClique (Ci : Set M.Vert) ∧
      (∀ v ∈ Ci, 2 ≤ M.load v) ∧ (∑ v ∈ Ci, M.load v) ≤ 19 ∧
      (by classical exact (Ci ∩ M.units).card) ≤ 1) := by
  classical
  intro r
  let S := (univ \ U).filter (M.Y.Adj i.1)
  let C := insert i.1 S
  have hm (x : M.Vert) : x ∈ S ↔ x ∉ U ∧ M.Y.Adj i.1 x := by simp [S]
  obtain ⟨hl, hc, _⟩ := (short_clique_boundary M).1 U i (by omega) hShort
  have hcl : M.Y.IsClique (C : Set M.Vert) := by
    unfold C
    rw [coe_insert, isClique_insert]
    exact ⟨fun _ hx _ hy hne => hc hCard ((hm _).mp hx) ((hm _).mp hy) hne,
      fun x hx _ => ((hm x).mp hx).2⟩
  have hload (v : M.Vert) (hv : v ∈ C) : M.load i.1 ≤ M.load v := by
    rcases mem_insert.mp hv with rfl | h
    · exact le_rfl
    · exact hl v ((hm v).mp h).1 ((hm v).mp h).2
  have hsum : C.card * M.load i.1 ≤ ∑ v ∈ C, M.load v := by
    simpa using sum_le_sum (f := fun _ => M.load i.1) (g := M.load) hload
  have hsub : U.erase i.1 ⊆ univ \ C := by
    intro v hv
    obtain ⟨hn, hv⟩ := mem_erase.mp hv
    simp [C, hn, hm, hv]
  have hco := card_le_card hsub
  rw [card_erase_of_mem i.2] at hco
  have hbound := clique_excess M C hcl ⟨i.1, mem_insert_self ..⟩ _ hco (by omega)
  have hsize : (C.card : ℤ) + M.load i.1 + r = 12 := by
    have he : S.card = Nat.card {w // w ∉ U ∧ M.Y.Adj i.1 w} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight hm)
    unfold C r LoadedMinFailure.demand
    rw [card_insert_of_notMem (by simp [hm]), he, deg_ind]
    have := deg_partition M.Y U i.1
    omega
  have hp := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i.1).2.2
  obtain ⟨hr, he⟩ := clique_arith _ _ _ _ (clique_bound M C hcl) hp hsize hsum hbound.1
  refine ⟨hr, fun h => ?_⟩
  obtain ⟨hp2, hs⟩ := he h
  have h4 : 4 ≤ U.card := by
    by_contra! h'
    exact exclude_three M U i hShort hp2 h (by omega)
  obtain ⟨hpi, h8, h19⟩ := hs (hbound.2 (by omega))
  refine ⟨h4, hpi, h8, hcl, fun v hv => hp2.trans (hload v hv), h19, ?_⟩
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, ux⟩ := mem_inter.mp hx
  obtain ⟨hy, uy⟩ := mem_inter.mp hy
  by_contra hne
  have := ((unit_edge_loads_le_one M).1 x y (mem_filter.mp ux).2 (mem_filter.mp uy).2
    (hcl hx hy hne)).1
  have := hload x hx
  omega

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma unit_component (x y : ↥M.units)
    (h : (M.Y.induce (M.units : Set M.Vert)).connectedComponentMk x =
      (M.Y.induce (M.units : Set M.Vert)).connectedComponentMk y) :
    x = y ∨ M.Y.Adj x.1 y.1 := by
  rw [ConnectedComponent.eq, reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl rfl
  | @tail u v _ huv ih =>
    rcases ih with rfl | ha
    · exact Or.inr huv
    have hn := (unit_sites_matching M).1 u.1 (mem_filter.mp u.2).2
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hn
    have he := hn.elim ⟨x.1, (mem_filter.mp x.2).2, ha.symm⟩ ⟨v.1, (mem_filter.mp v.2).2, huv⟩
    exact Or.inl (Subtype.ext (Subtype.mk.inj he))

-- Each non-direct path uses either one unit twice or both ends of a unit edge.
private structure UnitPaths (v w : M.Vert) (n : ℕ) where
  l : Fin n → M.Vert
  r : Fin n → M.Vert
  ul : ∀ i, M.IsUnitVert (l i)
  ur : ∀ i, M.IsUnitVert (r i)
  left : ∀ i, M.Y.Adj v (l i)
  right : ∀ i, M.Y.Adj w (r i)
  step : ∀ i, l i = r i ∨ M.Y.Adj (l i) (r i)
  induced : ∀ i, l i ≠ r i → ¬M.Y.Adj w (l i) ∧ ¬M.Y.Adj v (r i)
  separate : ∀ i j, i ≠ j → ∀ x ∈ ({l i, r i} : Finset M.Vert),
    ∀ y ∈ ({l j, r j} : Finset M.Vert), x ≠ y ∧ ¬M.Y.Adj x y

private lemma extract_paths (v w : M.Vert) (hv : M.IsDoubleVert v) (hw : M.IsDoubleVert w)
    (n : ℕ) :
    let G := M.Y.induce (M.units : Set M.Vert)
    let B : Set G.ConnectedComponent :=
      { C | (∃ x : ↥M.units, G.connectedComponentMk x = C ∧ M.Y.Adj v x.1) ∧
            (∃ y : ↥M.units, G.connectedComponentMk y = C ∧ M.Y.Adj w y.1) }
    n ≤ Nat.card B → Nonempty (UnitPaths M v w n) := by
  classical
  intro G B hn
  let := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card] at hn
  obtain ⟨f⟩ : Nonempty (Fin n ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  choose l hl hvl using fun i => (f i).2.1
  choose r hr hwr using fun i => (f i).2.2
  have step (i : Fin n) := unit_component M (l i) (r i) ((hl i).trans (hr i).symm)
  have ul (i : Fin n) : M.IsUnitVert (l i).1 := (mem_filter.mp (l i).2).2
  have ur (i : Fin n) : M.IsUnitVert (r i).1 := (mem_filter.mp (r i).2).2
  refine ⟨⟨fun i => (l i).1, fun i => (r i).1, ul, ur, hvl, hwr,
    fun i => (step i).imp_left (congrArg Subtype.val), ?_, ?_⟩⟩
  · intro i hne
    have ha := (step i).resolve_left (fun e => hne (congrArg Subtype.val e))
    have hp := ((short_clique_boundary M).2 _ _ (ul i) (ur i) ha).1
    exact ⟨fun h => hp w hw ⟨h.symm, (hwr i).symm⟩,
      fun h => hp v hv ⟨(hvl i).symm, h.symm⟩⟩
  · intro i j hij x hx y hy
    have member (i : Fin n) (x : M.Vert)
        (h : x ∈ ({(l i).1, (r i).1} : Finset M.Vert)) :
        ∃ u : ↥M.units, u.1 = x ∧ G.connectedComponentMk u = (f i).1 := by
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact ⟨_, rfl, hl i⟩
      · exact ⟨_, rfl, hr i⟩
    obtain ⟨a, rfl, ha⟩ := member i x hx
    obtain ⟨b, rfl, hb⟩ := member j y hy
    have hne : G.connectedComponentMk a ≠ G.connectedComponentMk b :=
      fun e => hij (f.injective (Subtype.ext (ha.symm.trans (e.trans hb))))
    exact ⟨fun e => hne (congrArg _ (Subtype.ext e)),
      fun h => hne (ConnectedComponent.connectedComponentMk_eq_of_adj h)⟩

end

section
open MvPolynomial

private lemma prod_sign {E R : Type*} [Fintype E] [CommRing R]
    (f g : E → R) (h : ∀ e, f e = g e ∨ f e = -g e) :
    (∏ e, f e) = ∏ e, g e ∨ (∏ e, f e) = -(∏ e, g e) := by
  classical
  induction (Finset.univ : Finset E) using Finset.induction_on with
  | empty => simp
  | @insert e t he ih =>
    rw [Finset.prod_insert he, Finset.prod_insert he]
    rcases h e with h' | h' <;> rcases ih with ih | ih <;> simp [h', ih]

variable {W : Type*} [Fintype W] {n : ℕ}

private lemma complete_sign (G : SimpleGraph W) (ω : EdgeOrientation G)
    (x y : W) (hne : x ≠ y) (hn : ¬G.Adj x y)
    (hall : ∀ u v, u ≠ v → G.Adj u v ∨ s(u,v) = s(x,y))
    (e : Fin n ≃ W) :
    let p := (X y - X x) * graphPolynomial G ω
    let q := (Matrix.vandermonde (fun i => X (e i) : Fin n → MvPolynomial W ℚ)).det
    p = q ∨ p = -q := by
  dsimp only
  classical
  let P := {q : Fin n × Fin n // q.1 < q.2}
  let l : Option G.edgeSet → W := fun o => o.elim x fun a => (ω.chooseDart a).fst
  let r : Option G.edgeSet → W := fun o => o.elim y fun a => (ω.chooseDart a).snd
  let m : P → Sym2 W := fun p => s(e p.1.1,e p.1.2)
  have hm : Function.Injective m := by
    rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨a,b⟩,hab⟩ h
    change i < j at hij
    change a < b at hab
    change s(e i,e j) = s(e a,e b) at h
    simp only [Sym2.eq_iff, Equiv.apply_eq_iff_eq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (not_lt_of_ge hij.le hab).elim
  have hex (o : Option G.edgeSet) : ∃ p, m p = s(l o,r o) := by
    have h : l o ≠ r o := by
      cases o with
      | none => exact hne
      | some a => exact (ω.chooseDart a).adj.ne
    rcases lt_or_gt_of_ne (e.symm.injective.ne h) with h | h
    · exact ⟨⟨(_, _), h⟩, by simp [m]⟩
    · exact ⟨⟨(_, _), h⟩, by simp [m,Sym2.eq_swap]⟩
  choose f hf using hex
  have he (a : G.edgeSet) : s(l (some a), r (some a)) = a.1 := ω.edge_eq a
  have hb : Function.Bijective f := by
    constructor
    · intro a b h
      have H := congrArg m h
      rw [hf,hf] at H
      cases a <;> cases b
      · rfl
      · rw [he] at H
        rename_i z; exact (hn (show s(x,y) ∈ G.edgeSet from H.symm ▸ z.property)).elim
      · rw [he] at H
        rename_i z; exact (hn (show s(x,y) ∈ G.edgeSet from H ▸ z.property)).elim
      · rw [he,he] at H
        exact congrArg some (Subtype.ext H)
    · intro p
      rcases hall _ _ (e.injective.ne p.2.ne) with hp | hp
      · refine ⟨some ⟨m p,hp⟩, hm ?_⟩
        rw [hf,he]
      · exact ⟨none, hm ((hf none).trans hp.symm)⟩
  let a : Option G.edgeSet → MvPolynomial W ℚ := fun o => X (r o) - X (l o)
  let b : P → MvPolynomial W ℚ := fun p => X (e p.1.2) - X (e p.1.1)
  have hdet : (Matrix.vandermonde (fun i => X (e i) : Fin n → MvPolynomial W ℚ)).det =
      ∏ p, b p := by
    rw [Matrix.det_vandermonde, Finset.prod_sigma']
    symm
    refine Finset.prod_bij (fun q _ => ⟨q.1.1,q.1.2⟩) (fun q _ => by simp [q.2]) ?_ ?_
      (fun _ _ => rfl)
    · rintro ⟨⟨_,_⟩,_⟩ _ ⟨⟨_,_⟩,_⟩ _ h
      apply Subtype.ext; simpa using h
    · rintro ⟨i,j⟩ h
      exact ⟨⟨(i,j), by simpa using h⟩, mem_univ _, rfl⟩
  let a' : Option G.edgeSet → MvPolynomial W ℚ :=
    fun o => o.elim (X y - X x) fun w => X (ω.chooseDart w).fst - X (ω.chooseDart w).snd
  have hleft : (X y - X x) * graphPolynomial G ω = ∏ o, a' o := by
    rw [Fintype.prod_option]; rfl
  have heq := prod_sign a' (fun o => b (f o)) (by
    intro o
    have h : a o = b (f o) ∨ a o = -b (f o) := by
      rcases Sym2.eq_iff.mp (hf o) with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [a,b,h,k,neg_sub]
    cases o with
    | none => exact h
    | some z =>
      rw [show a' (some z) = -a (some z) from (neg_sub ..).symm]
      rcases h with h | h <;> simp [h])
  rw [hleft, hdet, ← (Equiv.ofBijective f hb).prod_comp b]
  exact heq

private lemma complete_factor (G : SimpleGraph W) (ω : EdgeOrientation G)
    (x y : W) (hne : x ≠ y) (hn : ¬G.Adj x y)
    (hall : ∀ u v, u ≠ v → G.Adj u v ∨ s(u,v) = s(x,y))
    (e : Fin n ≃ W) (t : W →₀ ℕ) :
    ((X y - X x) * graphPolynomial G ω).coeff t ≠ 0 ↔
      (Matrix.vandermonde (fun i => X (e i) : Fin n → MvPolynomial W ℚ)).det.coeff t ≠ 0 := by
  rcases complete_sign G ω x y hne hn hall e with h | h <;> rw [h]; simp

private lemma missing_swap [DecidableEq W] (G : SimpleGraph W) (ω : EdgeOrientation G)
    (x y a b : W) (hne : x ≠ y) (hn : ¬G.Adj x y)
    (hall : ∀ u v, u ≠ v → G.Adj u v ∨ s(u,v) = s(x,y))
    (hab : a ≠ b) (hxa : x ≠ a) (hya : y ≠ a) (hxb : x ≠ b) (hyb : y ≠ b) :
    rename (Equiv.swap a b) (graphPolynomial G ω) = -graphPolynomial G ω := by
  let e := (Fintype.equivFin W).symm
  let f := Equiv.swap a b
  let g := Equiv.swap (e.symm a) (e.symm b)
  let D := Matrix.vandermonde (fun i => X (e i) : Fin (Fintype.card W) → MvPolynomial W ℚ)
  have hd : rename f D.det = -D.det := by
    have hsub : D.map (rename f) = D.submatrix g id := by
      ext i j : 1
      have he : f (e i) = e (g i) := by
        by_cases hi : i = e.symm a
        · subst i; simp [g,f]
        by_cases hj : i = e.symm b
        · subst i; simp [g,f]
        have hia : e i ≠ a := fun h => hi (e.eq_symm_apply.mpr h)
        have hib : e i ≠ b := fun h => hj (e.eq_symm_apply.mpr h)
        rw [show g i = i from Equiv.swap_apply_of_ne_of_ne hi hj,
          show f (e i) = e i from Equiv.swap_apply_of_ne_of_ne hia hib]
      simp [D,he]
    rw [AlgHom.map_det]
    change (D.map (rename f)).det = _
    rw [hsub, Matrix.det_permute]
    simp [g, Equiv.Perm.sign_swap (e.symm.injective.ne hab)]
  have H : rename f ((X y - X x) * graphPolynomial G ω) =
      -((X y - X x) * graphPolynomial G ω) := by
    rcases complete_sign G ω x y hne hn hall e with h | h
    · rw [h]; exact hd
    · rw [h,map_neg]; exact congrArg Neg.neg hd
  rw [map_mul, map_sub, rename_X, rename_X,
    show f x = x from Equiv.swap_apply_of_ne_of_ne hxa hxb,
    show f y = y from Equiv.swap_apply_of_ne_of_ne hya hyb, ← mul_neg] at H
  exact mul_left_cancel₀ (sub_ne_zero.mpr (X_injective.ne hne.symm)) H

end

section
open MvPolynomial
variable {W : Type*} {n : ℕ}

private lemma det_row (e : Fin n ≃ W) (t : W →₀ ℕ) :
    let P := (Matrix.vandermonde (fun i => X (e i) : Fin n → MvPolynomial W ℚ)).det
    ((∀ i, t (e i) = i.val) → P.coeff t ≠ 0) ∧
    (0 < n → (∀ u, 0 < t u) → P.coeff t = 0) := by
  classical
  let m (σ : Equiv.Perm (Fin n)) := ∑ i, Finsupp.single (e (σ i)) i.val
  have hval (σ : Equiv.Perm (Fin n)) (i : Fin n) : m σ (e (σ i)) = i.val := by
    simp [m, sum_apply, Finsupp.single_apply]
  have prod (σ : Equiv.Perm (Fin n)) :
      (∏ i : Fin n, (X (e (σ i)) : MvPolynomial W ℚ) ^ i.val) = monomial (m σ) 1 := by
    simp only [X_pow_eq_monomial, ← monomial_sum_prod, prod_const_one, m]
  dsimp only
  rw [Matrix.det_apply, coeff_sum]
  simp only [Matrix.vandermonde_apply, prod, AddMonoidAlgebra.coeff_smul]
  constructor
  · intro h
    have hid : m 1 = t := by
      ext v
      obtain ⟨i,rfl⟩ := e.surjective v
      exact (hval 1 i).trans (h i).symm
    rw [sum_eq_single_of_mem 1 (mem_univ _)]
    · simp [hid]
    · intro σ _ hn
      have hne : m σ ≠ t := by
        intro he
        apply hn
        ext i
        have hv := hval σ i
        rw [he,h] at hv
        exact hv
      simp [Ne.symm hne]
  · intro hn h
    apply sum_eq_zero
    intro σ _
    have hne : m σ ≠ t := by
      intro he
      have hv := hval σ ⟨0,hn⟩
      rw [he] at hv
      exact (h _).ne' hv
    simp [Ne.symm hne]

end

section
open MvPolynomial
variable {W : Type*} [Fintype W]

private lemma order_three (x y a : W) (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a)
    (k : ℕ) (hk : 1 ≤ k) (hn : Fintype.card W = k + 2) :
    ∃ e : W ≃ Fin (k+2), (e x).val = 0 ∧ (e y).val = k+1 ∧ (e a).val = 1 := by
  classical
  let f := Fintype.equivFinOfCardEq hn
  let g := f.trans (Equiv.swap (f x) ⟨0, by omega⟩)
  have hg : (g x).val = 0 := by simp [g]
  let h := g.trans (Equiv.swap (g y) ⟨k+1,by omega⟩)
  have hh : (h y).val = k+1 := by simp [h]
  have hx : (h x).val = 0 := by
    have h₁ : g x ≠ g y := g.injective.ne hxy
    have h₂ : g x ≠ (⟨k+1,by omega⟩ : Fin (k+2)) := fun h => by have := congrArg Fin.val h; simp only [hg] at this; omega
    simpa only [Equiv.trans_apply, h, Equiv.swap_apply_of_ne_of_ne h₁ h₂] using hg
  let e := h.trans (Equiv.swap (h a) ⟨1,by omega⟩)
  have h₁ : h x ≠ (⟨1,by omega⟩ : Fin (k+2)) := fun he => by have hval := congrArg Fin.val he; simp only [hx] at hval; omega
  have h₂ : h y ≠ (⟨1,by omega⟩ : Fin (k+2)) := fun he => by have hval := congrArg Fin.val he; simp only [hh] at hval; omega
  exact ⟨e, by simpa only [Equiv.trans_apply, e, Equiv.swap_apply_of_ne_of_ne (h.injective.ne hxa) h₁] using hx,
    by simpa only [Equiv.trans_apply, e, Equiv.swap_apply_of_ne_of_ne (h.injective.ne hya) h₂] using hh,
    by simp [e]⟩

private lemma missing_row (G : SimpleGraph W) (ω : EdgeOrientation G)
    (x y a w : W) (hne : x ≠ y) (hn : ¬G.Adj x y)
    (hall : ∀ u v, u ≠ v → G.Adj u v ∨ s(u,v) = s(x,y))
    (hxa : x ≠ a) (hya : y ≠ a)
    (hxw : x ≠ w) (hyw : y ≠ w) (haw : a ≠ w)
    (k : ℕ) (hk : 2 ≤ k) (hcard : Fintype.card W = k+2) (r s : ℕ) (hrs : r+s = k) :
    ∃ t : W →₀ ℕ, (graphPolynomial G ω).coeff t ≠ 0 ∧ t a = 1 ∧ t w = 2 ∧ t x = r ∧ t y = s ∧
      ∀ u, u ≠ x → u ≠ y → u ≠ a → 2 ≤ t u := by
  classical
  obtain ⟨f, fx, fy, fa⟩ := order_three x y a hne hxa hya k (by omega) hcard
  let two : Fin (k+2) := ⟨2,by omega⟩
  let e := f.trans (Equiv.swap (f w) two)
  have fixed (i : W) (hi : i ≠ w) (hval : (f i).val ≠ 2) : e i = f i :=
    Equiv.swap_apply_of_ne_of_ne (f.injective.ne hi) (fun h => hval (congrArg Fin.val h))
  have hx : (e x).val = 0 := by rw [fixed x hxw (by omega),fx]
  have hy : (e y).val = k+1 := by rw [fixed y hyw (by omega),fy]
  have ha : (e a).val = 1 := by rw [fixed a haw (by omega),fa]
  have hw : (e w).val = 2 := by simp [e,two]
  let b : W →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u => if u = y then 0 else (e u).val
  let t (r s : ℕ) := Finsupp.single x r + (Finsupp.single y s + b)
  have tx (r s : ℕ) : t r s x = r := by simp [t,b,hx,hne]
  have ty (r s : ℕ) : t r s y = s := by simp [t,b,hne.symm]
  have tu (r s : ℕ) (u : W) (ux : u ≠ x) (uy : u ≠ y) : t r s u = (e u).val := by
    simp [t,b,ux,uy]
  have hu (u : W) (ux : u ≠ x) : (e u).val ≠ 0 := by
    have := e.injective.ne ux
    omega
  have hc (r s : ℕ) (hrs : r+s = k) : (graphPolynomial G ω).coeff (t r s) ≠ 0 := by
    induction r generalizing s with
    | zero =>
      have hd := (det_row e.symm (Finsupp.single y 1 + t 0 s)).1 (by
        intro i
        obtain ⟨u,rfl⟩ := e.surjective i
        rw [Equiv.symm_apply_apply]
        by_cases ux : u = x
        · subst u; simp [tx,hx,hne.symm]
        by_cases uy : u = y
        · subst u; simp [ty,hy]; omega
        simp [tu _ _ _ ux uy,Ne.symm uy])
      have H := (complete_factor G ω x y hne hn hall e.symm _).mpr hd
      have hz : (X x * graphPolynomial G ω).coeff (Finsupp.single y 1 + t 0 s) = 0 := by
        rw [coeff_X_mul']
        simp [Finsupp.mem_support_iff,tx,hne.symm]
      rwa [sub_mul, AddMonoidAlgebra.coeff_sub_apply, hz, sub_zero, coeff_X_mul] at H
    | succ r ih =>
      have hz := (det_row e.symm (Finsupp.single y 1 + t (r+1) s)).2 (by omega) (by
        intro u
        by_cases ux : u = x
        · subst u; simp [tx]
        by_cases uy : u = y
        · subst u; simp [ty]
        simp [tu _ _ _ ux uy,Ne.symm uy, Nat.pos_of_ne_zero (hu u ux)])
      have H := not_not.mp (mt (complete_factor G ω x y hne hn hall e.symm _).mp
        (not_not.mpr hz))
      have he : Finsupp.single y 1 + t (r+1) s = Finsupp.single x 1 + t r (s+1) := by
        ext z
        simp only [t, Finsupp.single_add, add_apply]
        omega
      rw [sub_mul, AddMonoidAlgebra.coeff_sub_apply, coeff_X_mul, he, coeff_X_mul,
        sub_eq_zero] at H
      rw [H]
      exact ih _ (by omega)
  refine ⟨_, hc r s hrs, (tu _ _ a hxa.symm hya.symm).trans ha,
    (tu _ _ w hxw.symm hyw.symm).trans hw, tx .., ty .., ?_⟩
  intro u ux uy ua
  rw [tu _ _ _ ux uy]
  have := e.injective.ne ua
  have := hu u ux
  omega

end

section
open MvPolynomial
variable {W : Type*}

private noncomputable def quad (W : Type*) :=
  mkDerivation ℚ (fun x : W => (X x : MvPolynomial W ℚ)^2)

private lemma quad_X (x : W) : quad W (X x) = X x ^ 2 := mkDerivation_X ..

private lemma quad_ideal (a : W → ℕ) {p : MvPolynomial W ℚ} (hp : p ∈ cappedIdeal a) :
    quad W p ∈ cappedIdeal a := by
  unfold cappedIdeal at *
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [Derivation.leibniz_pow, quad_X, smul_eq_mul, Nat.add_sub_cancel, ← pow_add]
    exact nsmul_mem (show (X i : MvPolynomial W ℚ) ^ (a i + 2) ∈ cappedIdeal a by
      rw [show a i + 2 = a i + 1 + 1 from rfl, pow_succ]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩)) _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ _ ih) (by
      rw [smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hx)

private lemma quad_graph [Fintype W] {G : SimpleGraph W} (ω : EdgeOrientation G) :
    graphPolynomial G ω ∣ quad W (graphPolynomial G ω) := by
  classical
  unfold graphPolynomial
  induction (univ : Finset G.edgeSet) using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    obtain ⟨p,hp⟩ := ih
    rw [prod_insert he, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, map_sub, quad_X, quad_X]
    refine ⟨p + X (ω.chooseDart e).fst + X (ω.chooseDart e).snd, ?_⟩
    ring

variable {I : Type*}

private noncomputable def descent (f : I → W) (S : Finset I) : ℕ → MvPolynomial W ℚ
  | 0 => 1
  | k+1 => (∑ i ∈ S, X (f i)) * descent f S k - quad W (descent f S k)

private lemma descent_step (f : I → W) [DecidableEq I] (S : Finset I) (k : ℕ) :
    descent f S (k+1) = ∑ i ∈ S, X (f i) * descent f (S.erase i) k := by
  induction k with
  | zero => simp [descent]
  | succ k ih =>
    rw [descent, ih, mul_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [descent, Derivation.leibniz, quad_X, smul_eq_mul, smul_eq_mul,
      ← sum_erase_add S (fun j => X (f j) : I → MvPolynomial W ℚ) hi]
    ring

private lemma descent_top (f : I → W) (S : Finset I) (k : ℕ) :
    (k = S.card → descent f S k = k.factorial • ∏ i ∈ S, X (f i)) ∧
    (S.card < k → descent f S k = 0) := by
  classical
  induction k generalizing S with
  | zero =>
    constructor
    · intro h
      simp [card_eq_zero.mp h.symm, descent]
    · omega
  | succ k ih =>
    rw [descent_step]
    constructor
    · intro h
      calc
        _ = ∑ _ ∈ S, k.factorial • (∏ i ∈ S, X (f i) : MvPolynomial W ℚ) := by
          refine sum_congr rfl fun i hi => ?_
          rw [(ih _).1 (by rw [card_erase_of_mem hi]; omega), mul_smul_comm, mul_prod_erase S (fun i => X (f i) : I → MvPolynomial W ℚ) hi]
        _ = _ := by rw [sum_const, ← h, smul_smul, Nat.factorial_succ]
    · intro h
      refine sum_eq_zero fun i hi => ?_
      rw [(ih _).2 (by rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨i,hi⟩; omega), mul_zero]

private lemma contact_descend (f : I → W) [Fintype W] {G : SimpleGraph W} (ω : EdgeOrientation G)
    (a : W → ℕ) (S T : Finset I)
    (h : ((∑ i ∈ S, X (f i)) - ∑ i ∈ T, X (f i)) * graphPolynomial G ω ∈ cappedIdeal a) (k : ℕ) :
    (descent f S k - descent f T k) * graphPolynomial G ω ∈ cappedIdeal a := by
  induction k with
  | zero => simp [descent]
  | succ k ih =>
    obtain ⟨p,hp⟩ := quad_graph ω
    have hd := quad_ideal a ih
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, map_sub] at hd
    rw [descent, descent]
    convert add_mem (Ideal.mul_mem_left _ (descent f T k) h)
      (sub_mem (Ideal.mul_mem_left _ ((∑ i ∈ S, X (f i)) + p) ih) hd) using 1
    ring

end

section
open MvPolynomial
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


private lemma five (v : M.Vert) : M.load v ≤ 5 :=
  (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).2.2

private lemma order_lower : 9 ≤ M.verts.card :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1

-- After deleting B, charge its incident edges to the surviving vertices.
-- For large Z, the complement of Z ∪ B contains U, giving the potential bound.
private theorem charged_budget (U B Z : Finset M.Vert) (hu : 2 ≤ U.card)
    (hb : B.card ≤ 2)
    (hs : 3 ≤ U.card ∨ B.card ≤ 1 ∨ M.excess - 8 ≤ ∑ v ∈ B, (M.load v : ℤ))
    (hd : Disjoint Z B) (hx : Disjoint U (Z ∪ B)) :
    inducedEdges M.Y Z + ∑ v ∈ Z, (M.load v + degIn M.Y B v) ≤
      6 * Z.card + excessCapK Z.card := by
  obtain ⟨_, _, hupp, _, _, _, strict_floor, complement_eq⟩ :=
    (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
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
  have hp := strict_floor _ (card_pos.mp (by omega : 0 < (univ \ (Z ∪ B)).card)) (by omega)
  have ht := complement_eq (Z ∪ B)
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


private theorem marked_row (U : Finset M.Vert) (hu : 4 ≤ U.card)
    (a : M.Vert) (ha : a ∈ U)
    (B : Finset ↥((U : Set M.Vert)ᶜ)) (hb : B.card ≤ 1) :
    ∃ ω : EdgeOrientation (M.Y.induce ((U : Set M.Vert)ᶜ)),
    ∃ α : ↥((U : Set M.Vert)ᶜ) →₀ ℕ,
      (∀ v, α v + (if M.Y.Adj a v.1 then 1 else 0) ≤ M.cap v.1) ∧
      (∀ v ∈ B, α v = 0) ∧ (graphPolynomial _ ω).coeff α ≠ 0 := by
  classical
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

  have hnot : a ∉ T := by
    intro h
    obtain ⟨w, _, rfl⟩ := mem_image.mp h
    exact w.2 ha
  let P := insert a T
  have hp (v : R) : degIn M.Y P v.1 =
      (if M.Y.Adj a v.1 then 1 else 0) + degIn G B v := by
    rw [← hq]
    simp only [P, degIn_sum, sum_insert hnot]
    rw [adj_comm]
  have hU (v : M.Vert) (hv : v ∈ T) : v ∉ U := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact w.2
  have hsmall : Fintype.card ↥((B : Set R)ᶜ) < M.verts.card := by
    have hlt := Fintype.card_le_of_injective (fun x : ↥((B : Set R)ᶜ) =>
      (⟨x.1.1, mem_sdiff.mpr ⟨mem_univ _, x.1.2⟩⟩ : ↥(univ \ U))) (by
        intro x y h
        exact Subtype.ext (Subtype.ext (congrArg (fun u : ↥(univ \ U) => u.val) h)))
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ U), card_univ, size_eq] at hlt
    have := order_lower M
    omega

  let q := fun v => M.load v + degIn M.Y P v
  have hr := restriction M (H := H) f (fun _ _ => Iff.rfl) hsmall q (by
    intro v
    change M.load v.1.1 + degIn M.Y P v.1.1 + deg H v ≤ deg D v.1.1.1
    have hdeg := deg_out M.Y U v.1
    have hdeg' := deg_out G B v
    have hlow : (if M.Y.Adj a v.1.1 then 1 else 0) ≤ degIn M.Y U v.1.1 := by
      rw [degIn_sum, ← card_filter]
      split
      · next hv => exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha,hv.symm⟩⟩
      · omega
    rw [hp]
    have hd : M.load v.1.1 + deg M.Y v.1.1 ≤ deg D v.1.1.1 := M.load_le_deg_loss _
    change _ + deg G v.1 = _ at hdeg
    change _ + deg H v = _ at hdeg'
    omega) (by
    intro Z hz
    have hU3 : 3 ≤ (U.erase a).card := by rw [card_erase_of_mem ha]; omega
    apply charged_budget M (U.erase a) P Z (by omega) (by
      rw [show P = insert a T from rfl,card_insert_of_notMem hnot]; omega) (Or.inl hU3)
    · apply Finset.disjoint_left.mpr
      intro v hv hvt
      obtain ⟨w, rfl⟩ := hz v hv
      rcases mem_insert.mp hvt with he | hvt
      · change w.1.1 = a at he; exact w.1.2 (he.symm ▸ ha)
      obtain ⟨x,hx,he⟩ := mem_image.mp hvt
      exact w.2 ((show x = w.1 from Subtype.ext he) ▸ hx)
    · apply Finset.disjoint_left.mpr
      intro v hv hvt
      obtain ⟨hn,hv⟩ := mem_erase.mp hv
      rcases mem_union.mp hvt with hz' | ht'
      · obtain ⟨w, rfl⟩ := hz v hz'
        exact w.1.2 hv
      · exact hU v ((mem_insert.mp ht').resolve_left hn) hv)
  let c (v : R) := M.cap v.1 - if M.Y.Adj a v.1 then 1 else 0
  have hi : G.IsIndepSet (B : Set R) := by
    rw [isIndepSet_iff]
    exact fun _ hx _ hy hne => (hne (card_le_one.mp hb _ hx _ hy)).elim
  have eq : (fun v : ↥((B : Set R)ᶜ) => (c v.1 : ℤ) - degIn G B v.1) =
      fun v => ((10 - q (f v) : ℕ) : ℤ) := by
    funext v
    have hl : M.load v.1.1 + degIn M.Y P v.1.1 ≤ 10 := hr.1 v
    change (c v.1 : ℤ) - degIn G B v.1 =
      ((10 - (M.load v.1.1 + degIn M.Y P v.1.1) : ℕ) : ℤ)
    rw [hp] at hl ⊢
    unfold c LoadedMinFailure.cap
    omega
  obtain ⟨ω,α,hα,hz,hc⟩ := specialize G c B inferInstance hi (by rw [eq]; exact hr.2)
  refine ⟨ω,α,fun v => ?_,hz,hc⟩
  have hv := hα v
  have := five M v.1
  unfold c LoadedMinFailure.cap at hv
  unfold LoadedMinFailure.cap
  by_cases h : M.Y.Adj a v.1 <;> simp only [h, ↓reduceIte] at hv ⊢ <;> omega

end

section
open MvPolynomial
variable {W : Type*} [Fintype W] {G : SimpleGraph W}

private lemma contact_inject [DecidableEq W] (c : W → ℕ) (S T : Finset W) (hst : T.card ≤ S.card)
    (hrow : ∀ B : Finset W, B.card ≤ 1 → ∃ ω : EdgeOrientation G, ∃ α : W →₀ ℕ,
      (∀ v, α v + (if v ∈ S then 1 else 0) ≤ c v) ∧
      (∀ v ∈ B, α v = 0) ∧ (graphPolynomial G ω).coeff α ≠ 0)
    (h : ∀ ω : EdgeOrientation G,
      ((∑ i ∈ S, X i) - ∑ i ∈ T, X i) * graphPolynomial G ω ∈ cappedIdeal c) :
    S = T := by
  classical
  by_contra hne
  obtain ⟨B, hb, hB⟩ : ∃ B : Finset W, B.card ≤ 1 ∧
      (T.card = S.card → ∃ z ∈ B, z ∈ T ∧ z ∉ S) := by
    by_cases he : T.card = S.card
    · have hn : ¬T ⊆ S := fun h => hne (eq_of_subset_of_card_le h he.ge).symm
      obtain ⟨z, hz, hz'⟩ := not_subset.mp hn
      exact ⟨{z}, by simp, fun _ => ⟨z,by simp,hz,hz'⟩⟩
    · exact ⟨∅, by simp, fun e => (he e).elim⟩
  obtain ⟨ω, α, hα, hzero, hc⟩ := hrow B hb
  let P := graphPolynomial G ω
  let b (A : Finset W) : W →₀ ℕ := ∑ i ∈ A, Finsupp.single i 1
  have hb' (A : Finset W) (v : W) : b A v = if v ∈ A then 1 else 0 := by
    simp [b, sum_apply, Finsupp.single_apply]
  have hm (A : Finset W) : (∏ i ∈ A, X i : MvPolynomial W ℚ) = monomial (b A) 1 := by
    simp only [X, ← monomial_sum_prod, prod_const_one, b]
  have hlim (v : W) : (b S + α) v ≤ c v := by
    rw [add_apply, hb', add_comm]
    exact hα v
  have H := (capFails_iff_coeff_zero.2.1 c _).mp
    (contact_descend id ω c S T (h ω) S.card) (b S + α) hlim
  have ht : (descent id T S.card * P).coeff (b S + α) = 0 := by
    rcases hst.eq_or_lt with he | he
    · obtain ⟨z,hz,hzt,hzs⟩ := hB he
      have hl : ¬b T ≤ b S + α := by
        intro hh
        have := hh z
        simp [hb', hzt, hzs, hzero z hz] at this
      rw [(descent_top id _ _).1 he.symm, show (∏ i ∈ T, X (id i) : MvPolynomial W ℚ) = _ from hm T, smul_mul_assoc, AddMonoidAlgebra.coeff_smul, smul_apply, coeff_monomial_mul']
      simp [hl]
    · simp [(descent_top id _ _).2 he]
  rw [sub_mul, AddMonoidAlgebra.coeff_sub_apply, ht, sub_zero, (descent_top id _ _).1 rfl, show (∏ i ∈ S, X (id i) : MvPolynomial W ℚ) = _ from hm S,
    smul_mul_assoc, AddMonoidAlgebra.coeff_smul, smul_apply, coeff_monomial_mul,
    one_mul, nsmul_eq_mul] at H
  exact (mul_ne_zero (by positivity) hc) H

end

section
open MvPolynomial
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
  simpa only [weight, restrict_eq] using row_total _ (mul_ne_zero_iff.mp ht).2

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
private lemma forced_cut (G : SimpleGraph V) (S₀ : Finset (Crossing G A R)) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (t : V →₀ ℕ) (ht : weight R t ≤ numEdges (G.induce R)) :
    ((∏ e ∈ S₀, (X e.1.val - X e.2.val)) * (block G A * block G R)).coeff t =
    (monomial (∑ e ∈ S₀, Finsupp.single e.1.val 1) 1 * (block G A * block G R)).coeff t := by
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
  induction S₀ using Finset.induction_on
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


end Cut
end

section
open MvPolynomial
variable {V : Type*} [Fintype V] {A R : Set V}

private def remote (G : SimpleGraph V) (e : Crossing G A R) : R :=
  ⟨e.2.val,e.2.property.1⟩

private lemma first_cut (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (θ : A →₀ ℕ) (hθ : (graphPolynomial (G.induce A) (orient _)).coeff θ = 0)
    (α : R →₀ ℕ) (hα : ∑ i, α i = numEdges (G.induce R) + 1)
    (S : Finset (Crossing G A R)) :
    ((∏ e ∈ S, (X e.1.val - X e.2.val)) * (block G A * block G R)).coeff
      ((∑ e ∈ S, Finsupp.single e.1.val 1) + (liftRow θ + liftRow α)) =
    -∑ e ∈ S, (graphPolynomial (G.induce A) (orient _)).coeff
        (Finsupp.single e.1 1 + θ) *
      (X (remote G e) * graphPolynomial (G.induce R) (orient _)).coeff α := by
  classical
  let P := block G A * block G R
  let t := liftRow θ + liftRow α
  have ht (i : A) : t i.val = θ i := by
    rw [show t = _ from rfl, add_apply, lift_in, lift_out α (fun h => (hR _).mp h i.2),add_zero]
  have hr (i : R) : t i.val = α i := by
    unfold t
    rw [add_apply, lift_out θ ((hR _).mp i.2), zero_add,lift_in]
  have hw : weight R t = numEdges (G.induce R) + 1 :=
    (sum_congr rfl fun i _ => hr i).trans hα
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, one_mul, sum_empty, zero_add, neg_zero]
    rw [block_coeff G hR _ θ α ht hr, hθ, zero_mul]
  | @insert e S he ih =>
    let s := ∑ d ∈ S, Finsupp.single d.1.val (1 : ℕ)
    have hs (i : R) : s i.val = 0 := by
      unfold s
      rw [sum_apply]
      apply sum_eq_zero
      intro d _
      have hn : d.1.val ≠ i.val := fun h => (hR _).mp i.2 (h ▸ d.1.2)
      simp [hn]
    let m := Finsupp.single e.1.val (1 : ℕ)
    let z := remote G e
    have hm (i : R) : m i.val = 0 := by
      have hn : e.1.val ≠ i.val := fun h => (hR _).mp i.2 (h ▸ e.1.2)
      simp [m,hn]
    rw [prod_insert he, sum_insert he, add_assoc, mul_assoc, sub_mul,
      AddMonoidAlgebra.coeff_sub_apply, coeff_X_mul, ih, sum_insert he, neg_add]
    rw [sub_eq_add_neg, add_comm]
    congr 1
    suffices ((X z.val * ((∏ d ∈ S, (X d.1.val - X d.2.val)) * P)).coeff
        (m + (s+t))) = (graphPolynomial (G.induce A) (orient _)).coeff
        (Finsupp.single e.1 1 + θ) * (X z * graphPolynomial (G.induce R) (orient _)).coeff α by
      exact congrArg Neg.neg this
    rw [coeff_X_mul', coeff_X_mul']
    have hzero : (m + (s+t)) z.val = α z := by rw [add_apply, add_apply, hm, hs, hr]; simp
    simp only [Finsupp.mem_support_iff, hzero]
    split
    · next hz =>
      let d := m + (t - Finsupp.single z.val 1)
      have heq : m + (s+t) - Finsupp.single z.val 1 = s + d := by
        ext i
        unfold d
        simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split
        · next hi => subst i; rw [hm,hs]; omega
        · omega
      have wt : weight R (s+d) ≤ numEdges (G.induce R) := by
        rw [← heq]
        have h := wt_sub R (m + (s+t)) (Finsupp.mem_support_iff.mpr (hzero ▸ hz) :
          z.val ∈ (m + (s+t)).support)
        have h1 : weight R (Finsupp.single z.val 1) = 1 := by
          simp [weight, Finsupp.single_apply, ← Subtype.ext_iff]
        have h2 : weight R (m + (s+t)) = weight R t := by
          refine sum_congr rfl fun i _ => ?_
          rw [add_apply, add_apply, hm, hs]; simp
        omega
      unfold P
      rw [heq, forced_cut G S hR _ wt, coeff_monomial_mul, one_mul]
      apply block_coeff G hR
      · intro i
        have hn : z.val ≠ i.val := fun h => (hR _).mp z.2 (h.symm ▸ i.2)
        simp [d, m, ht, Finsupp.single_apply, Subtype.ext_iff, hn]
      · intro i
        simp [d, hm, hr, Finsupp.single_apply, Subtype.ext_iff]
    · simp

end

section
open MvPolynomial
variable {V : Type*} [Fintype V] {A R : Set V}

private noncomputable def outside (G : SimpleGraph V) (R : Set V) (a : V) : Finset R :=
  univ.filter (fun z => G.Adj a z.1)

private lemma first_relation (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (c : V → ℕ) (hf : GraphCapFails G c) (θ : A →₀ ℕ)
    (hθ : (graphPolynomial (G.induce A) (orient _)).coeff θ = 0)
    (hle : ∀ v : A, Nat.card {w : V // w ∈ R ∧ G.Adj v.val w} + θ v ≤ c v.val)
    (α : R →₀ ℕ) (ha : ∀ i, α i ≤ c i.val) :
    let P := graphPolynomial (G.induce A) (orient _)
    let Q := graphPolynomial (G.induce R) (orient _)
    ∑ i : A, P.coeff (Finsupp.single i 1 + θ) *
      ((∑ z ∈ outside G R i.val, X z) * Q).coeff α = 0 := by
  classical
  intro P Q
  by_cases hw : ∑ i, α i = numEdges (G.induce R) + 1
  case neg =>
    refine sum_eq_zero fun i _ => ?_
    rw [sum_mul, coeff_sum, sum_eq_zero, mul_zero]
    intro z _
    rw [coeff_X_mul']
    split
    · next hz =>
      by_contra h
      have hv : Finsupp.single z 1 ≤ α :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hz))
      have he := row_total _ h
      apply hw
      conv_lhs => arg 2; ext j; rw [← tsub_add_cancel_of_le hv]
      simp only [add_apply, sum_add_distrib, he]
      simp [Finsupp.single_apply]
    · rfl
  let t := shift G A R + (liftRow θ + liftRow α)
  have hzero : (crossPoly G A R * (block G A * block G R)).coeff t = 0 := by
    apply not_not.mp
    intro h
    exact ((split_poly hR (orient G) t).mpr h) (hf _ t (by
      intro v
      unfold t
      rw [add_apply, add_apply]
      by_cases hv : v ∈ A
      · let x : A := ⟨v,hv⟩
        rw [lift_out α (fun hh => (hR _).mp hh hv),add_zero]
        exact (show shift G A R x.val + liftRow θ x.val ≤ c x.val by
          rw [shift_in, lift_in]; exact hle x)
      · let x : R := ⟨v,(hR _).mpr hv⟩
        rw [shift_out G R hv, lift_out θ hv, zero_add, zero_add]
        exact (show liftRow α x.val ≤ c x.val by rw [lift_in]; exact ha x)))
  unfold t shift crossPoly at hzero
  rw [first_cut G hR θ hθ α hw, neg_eq_zero, Fintype.sum_sigma] at hzero
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hzero
  rw [sum_mul, coeff_sum, mul_sum]
  refine sum_bij (fun z hz => ⟨z.val,z.2,(mem_filter.mp hz).2⟩) (fun _ _ => mem_univ _)
    (fun z _ w _ h => Subtype.ext (Subtype.mk.inj h)) ?_ (fun _ _ => rfl)
  rintro ⟨v,hv,hg⟩ _
  exact ⟨⟨v,hv⟩,mem_filter.mpr ⟨mem_univ _,hg⟩, rfl⟩

private lemma twin_contacts (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (c : V → ℕ) (hf : GraphCapFails G c) (θ : A →₀ ℕ) (a b : A) (hab : a ≠ b)
    (hle : ∀ v : A, Nat.card {w : V // w ∈ R ∧ G.Adj v.val w} + θ v ≤ c v.val)
    (hr : let P := graphPolynomial (G.induce A) (orient _)
          let m := fun i => P.coeff (Finsupp.single i 1 + θ)
          P.coeff θ = 0 ∧ m a ≠ 0 ∧ m b = -m a ∧ ∀ i, i ≠ a → i ≠ b → m i = 0)
    (ω : EdgeOrientation (G.induce R)) :
    ((∑ z ∈ outside G R a.1, X z) - ∑ z ∈ outside G R b.1, X z) *
      graphPolynomial (G.induce R) ω ∈ cappedIdeal (fun v => c v.1) := by
  classical
  let P := graphPolynomial (G.induce A) (orient _)
  let Q := graphPolynomial (G.induce R) (orient _)
  let m (i : A) := P.coeff (Finsupp.single i 1 + θ)
  obtain ⟨hθ,hma,hmb,ho⟩ := hr
  rw [capFails_iff_coeff_zero.2.1]
  intro α ha
  let F (i : A) := ((∑ z ∈ outside G R i.1, X z) * Q).coeff α
  have he : ∑ i : A, m i * F i = 0 := first_relation G hR c hf θ hθ hle α ha
  rw [← add_sum_erase _ _ (mem_univ a),
    sum_eq_single_of_mem b (mem_erase.mpr ⟨hab.symm,mem_univ _⟩)] at he
  · change m b = -m a at hmb
    rw [hmb, neg_mul, ← sub_eq_add_neg, ← mul_sub] at he
    have hz := (mul_eq_zero.mp he).resolve_left hma
    obtain ⟨ε,hε,hw⟩ := capFails_iff_coeff_zero.1 _ (orient _) ω
    rcases hε with rfl | rfl <;>
      simp [hw,sub_mul, show F a = F b from sub_eq_zero.mp hz, F, Q] at *
  · intro i hi hib
    change m i * F i = 0
    exact mul_eq_zero.mpr (Or.inl (ho i (mem_erase.mp hi).1 hib))

@[instance_reducible] private noncomputable def setFinite (S : Set V) : Fintype S := inferInstance

private lemma twin_contacts_ft (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (fa : Fintype A) (fr : Fintype R) (c : V → ℕ) (hf : GraphCapFails G c) (θ : A →₀ ℕ) (a b : A) (hab : a ≠ b)
    (hle : ∀ v : A, Nat.card {w : V // w ∈ R ∧ G.Adj v.val w} + θ v ≤ c v.val)
    (hr : let P := @graphPolynomial _ fa (G.induce A) (orient _)
          let m := fun i => P.coeff (Finsupp.single i 1 + θ)
          P.coeff θ = 0 ∧ m a ≠ 0 ∧ m b = -m a ∧ ∀ i, i ≠ a → i ≠ b → m i = 0)
    (ω : EdgeOrientation (G.induce R)) :
    ((∑ z ∈ outside G R a.1, X z) - ∑ z ∈ outside G R b.1, X z) *
      @graphPolynomial _ fr (G.induce R) ω ∈ cappedIdeal (fun v => c v.1) := by
  revert hr
  have ea : fa = setFinite A := Subsingleton.elim _ _
  have er : fr = setFinite R := Subsingleton.elim _ _
  subst fa fr
  exact fun h => twin_contacts G hR c hf θ a b hab hle h ω

end

section
open MvPolynomial
variable {W : Type*} [Fintype W]

private lemma exchange_row [DecidableEq W] (G : SimpleGraph W) (ω : EdgeOrientation G)
    (a b : W) (_hab : a ≠ b)
    (hs : rename (Equiv.swap a b) (graphPolynomial G ω) = -graphPolynomial G ω)
    (θ : W →₀ ℕ) (he : θ a = θ b) (h : (graphPolynomial G ω).coeff
      (Finsupp.single a 1 + θ) ≠ 0) :
    let P := graphPolynomial G ω
    let m := fun i => P.coeff (Finsupp.single i 1 + θ)
    P.coeff θ = 0 ∧ m a ≠ 0 ∧ m b = -m a ∧ ∀ i, i ≠ a → i ≠ b → m i = 0 := by
  intro P m
  let f := Equiv.swap a b
  have hx (t : W →₀ ℕ) : P.coeff t = -P.coeff (Finsupp.mapDomain f t) := by
    have h' := coeff_rename_mapDomain f f.injective P t
    change rename f P = -P at hs
    rw [hs] at h'
    simpa using h'.symm
  have ht : Finsupp.mapDomain f θ = θ := by
    ext x
    obtain ⟨y,rfl⟩ := f.surjective x
    rw [Finsupp.mapDomain_apply_of_injective f.injective]
    exact (Equiv.apply_swap_eq_self he y).symm
  have hm (i : W) : m i = -m (f i) := by
    have h := hx (Finsupp.single i 1 + θ)
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, ht] at h
    exact h
  refine ⟨?_,h,?_,?_⟩
  · have := hx θ
    rw [ht] at this
    linarith
  · simpa only [f, Equiv.swap_apply_right] using hm b
  · intro i hia hib
    have hi := hm i
    rw [show f i = i from Equiv.swap_apply_of_ne_of_ne hia hib] at hi
    linarith

end

section
open MvPolynomial
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma outside_equal (U : Finset M.Vert) (hu : 4 ≤ U.card) (a b : ↥U)
    (he : ∀ ω : EdgeOrientation (M.Y.induce ((U : Set M.Vert)ᶜ)),
      ((∑ z ∈ outside M.Y ((U : Set M.Vert)ᶜ) a.1, X z) -
        ∑ z ∈ outside M.Y ((U : Set M.Vert)ᶜ) b.1, X z) *
        graphPolynomial _ ω ∈ cappedIdeal (fun v => M.cap v.1)) :
    ∀ z ∉ U, M.Y.Adj a.1 z ↔ M.Y.Adj b.1 z := by
  classical
  let R := (U : Set M.Vert)ᶜ
  let c (i : R) := M.cap i.1
  let S (i : ↥U) := outside M.Y R i.1
  have row (i : ↥U) (B : Finset R) (hb : B.card ≤ 1) :
      ∃ ω : EdgeOrientation (M.Y.induce R), ∃ α : R →₀ ℕ,
        (∀ v, α v + (if v ∈ S i then 1 else 0) ≤ c v) ∧
        (∀ v ∈ B, α v = 0) ∧ (graphPolynomial _ ω).coeff α ≠ 0 := by
    simpa only [S, outside, c, mem_filter, mem_univ, true_and] using marked_row M U hu i.1 i.2 B hb
  have eq : S a = S b := by
    rcases le_total (S b).card (S a).card with h | h
    · exact contact_inject c _ _ h (row a) he
    · symm
      apply contact_inject c _ _ h (row b)
      intro ω
      simpa only [← neg_mul, neg_sub] using neg_mem (he ω)
  intro z hz
  have hy : (⟨z,hz⟩ : R) ∈ S a ↔ (⟨z,hz⟩ : R) ∈ S b := by rw [eq]
  simpa [S,outside] using hy

set_option maxHeartbeats 350000 in
private lemma short_twins (U : Finset M.Vert) (hu : 4 ≤ U.card) (a b : ↥U)
    (hab : a ≠ b) (hd : deg (M.Y.induce (U : Set M.Vert)) a =
      deg (M.Y.induce (U : Set M.Vert)) b)
    (ha : M.IsDoubleVert a.1)
    (hs : let P := graphPolynomial (M.Y.induce (U : Set M.Vert)) (orient _)
          rename (Equiv.swap a b) P = -P)
    (t : ↥U →₀ ℕ) (ht : (graphPolynomial (M.Y.induce (U : Set M.Vert)) (orient _)).coeff t ≠ 0)
    (hta : t a = 1) (htb : t b = 2) (hpaid : ∀ i : ↥U, i ≠ a → M.demand i.1 ≤ t i) :
    ∀ z ∉ U, M.Y.Adj a.1 z ↔ M.Y.Adj b.1 z := by
  classical
  let G := M.Y.induce (U : Set M.Vert)
  let q := Finsupp.equivFunOnFinite.symm (fun i : ↥U => deg G i - t i)
  have hq (i : ↥U) : t i + q i = deg G i := by
    have hl : t i ≤ deg G i := row_le_deg (orient G) ht i
    change t i + (deg G i - t i) = deg G i
    omega
  have hrev : (graphPolynomial G (orient G)).coeff q ≠ 0 := by
    rw [(reciprocal_reversal_and_cut_gluing G).1 _ t q hq]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ht
  let θ := q - Finsupp.single a 1
  change deg G a = deg G b at hd
  have hqa := hq a
  have hqb := hq b
  have hθ : Finsupp.single a 1 + θ = q :=
    add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have ea := DFunLike.congr_fun hθ a
  have eb := DFunLike.congr_fun hθ b
  simp only [add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab.symm, zero_add] at ea eb
  apply outside_equal M U hu a b
  have hle : ∀ v : ↥U, Nat.card {w : M.Vert // w ∉ U ∧ M.Y.Adj v.val w} + θ v ≤ M.cap v.val := by
    intro v
    change Nat.card {w // w ∉ U ∧ M.Y.Adj v.val w} + θ v ≤ 10 - M.load v.1
    have hdeg : deg G v + Nat.card {w // w ∉ U ∧ M.Y.Adj v.val w} = deg M.Y v.1 := by
      rw [show deg G v = degIn M.Y U v from deg_ind _ _ _]
      exact deg_partition _ _ _
    have hv := hq v
    have he := DFunLike.congr_fun hθ v
    rw [add_apply] at he
    by_cases h : v = a
    · subst v
      unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at ha
      omega
    · have hp := hpaid v h
      unfold LoadedMinFailure.demand at hp
      omega
  have hh := exchange_row G (orient G) a b hab hs θ (by omega) (by rwa [hθ])
  have hc := twin_contacts_ft M.Y (R := (U : Set M.Vert)ᶜ) (A := (U : Set M.Vert)) (fun _ => Iff.rfl) inferInstance inferInstance M.cap M.fails_loaded_caps θ a b hab hle hh
  intro ω
  exact hc ω

end

/-- **Lemma: Common Double Clique Strictly Smaller
    Than Demand Sum at Nonadjacent Vertices.** -/
theorem common_double_clique_lt_demand_sum {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x y : M.Vert) (hxy : x ≠ y) (hNonAdj : ¬ M.Y.Adj x y)
    (A : Finset M.Vert)
    (hSub : ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj x w ∧ M.Y.Adj y w)
    (hClique : M.Y.IsClique (A : Set M.Vert)) :
    (A.card : ℤ) < M.demand x + M.demand y := by
  classical
  have hpos := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1
  have hx := (hpos x).1
  have hy := (hpos y).1
  have hxA : x ∉ A := fun h => (hSub x h).2.1.ne rfl
  have hyA : y ∉ A := fun h => (hSub y h).2.2.ne rfl
  by_contra! h
  have h2 : 1 < A.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
  let U := insert x (insert y A)
  let S := (univ \ U).filter (M.Y.Adj a)
  have hmem (z : M.Vert) : z ∈ S ↔ z ∉ U ∧ M.Y.Adj a z := by simp [S]
  have haU : a ∈ U := by simp [U,ha]
  have hcard : U.card = A.card + 2 := by simp [U, hxy, hxA, hyA]
  have contacts : HasShortRow M.Y U ⟨a,haU⟩ 1 M.demand ∧
      ∀ u ∈ A, ∀ z ∉ U, M.Y.Adj u z ↔ M.Y.Adj a z := by
    let X : ↥U := ⟨x, by simp [U]⟩
    let Y : ↥U := ⟨y, by simp [U]⟩
    let G := M.Y.induce (U : Set M.Vert)
    have hX : X ≠ Y := fun e => hxy (congrArg Subtype.val e)
    have hA (u : ↥U) : u = X ∨ u = Y ∨ u.1 ∈ A := by
      simpa only [X, Y, Subtype.ext_iff, U, mem_insert] using u.2
    have hall (u v : ↥U) (hne : u ≠ v) : G.Adj u v ∨ s(u,v) = s(X,Y) := by
      rcases hA u with rfl | rfl | hu <;> rcases hA v with rfl | rfl | hv
      · exact (hne rfl).elim
      · exact Or.inr rfl
      · exact Or.inl (hSub v.1 hv).2.1
      · exact Or.inr Sym2.eq_swap
      · exact (hne rfl).elim
      · exact Or.inl (hSub v.1 hv).2.2
      · exact Or.inl (hSub u.1 hu).2.1.symm
      · exact Or.inl (hSub u.1 hu).2.2.symm
      · exact Or.inl (hClique hu hv fun e => hne (Subtype.ext e))
    have hsize : Fintype.card (↑U : Set M.Vert) = A.card + 2 :=
      (Fintype.card_coe U).trans hcard
    let i : ↥U := ⟨a,haU⟩
    have xi : X ≠ i := fun e => (hSub a ha).2.1.ne (congrArg Subtype.val e)
    have yi : Y ≠ i := fun e => (hSub a ha).2.2.ne (congrArg Subtype.val e)
    have rows (j : ↥U) (xj : X ≠ j) (yj : Y ≠ j) (ij : i ≠ j) (ω : EdgeOrientation G) :
        ∃ t : ↥U →₀ ℕ, (graphPolynomial G ω).coeff t ≠ 0 ∧ t i = 1 ∧ t j = 2 ∧
          ∀ u : ↥U, u ≠ i → M.demand u.1 ≤ t u := by
      obtain ⟨t, ht, ht₁, ht₂, htX, htY, ht'⟩ :=
        missing_row G ω X Y i j hX hNonAdj hall xi yi xj yj ij
          A.card (by omega) hsize (M.demand x).toNat (A.card - (M.demand x).toNat) (by omega)
      refine ⟨t,ht,ht₁,ht₂,?_⟩
      intro u hne
      by_cases ux : u = X
      · subst u; change M.demand x ≤ (t X : ℤ); omega
      by_cases uy : u = Y
      · subst u; change M.demand y ≤ (t Y : ℤ); omega
      have hd : M.demand u.1 = 2 := (hSub u.1 (((hA u).resolve_left ux).resolve_left uy)).1
      have := ht' u ux uy hne
      omega
    have deg_eq (v : ↥U) (xv : X ≠ v) (yv : Y ≠ v) :
        deg G v = Fintype.card (↑U : Set M.Vert) - 1 := by
      rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, G.degree_eq_card_sub_one]
      intro w hne
      rcases hall v w hne with h | h
      · exact h
      · exact (Sym2.eq_iff.mp h).elim (fun h => (xv h.1.symm).elim) (fun h => (yv h.1.symm).elim)
    constructor
    · intro ω
      obtain ⟨t,ht,ht₁,_,hp⟩ := rows ⟨b,by simp [U,hb]⟩
        (fun e => (hSub b hb).2.1.ne (congrArg Subtype.val e))
        (fun e => (hSub b hb).2.2.ne (congrArg Subtype.val e))
        (fun e => hab (congrArg Subtype.val e)) ω
      have hda : M.demand a = 2 := (hSub a ha).1
      exact ⟨t, ht, by change (t i : ℤ) = M.demand a - _; rw [ht₁,hda]; norm_num, hp⟩
    · intro u hu z hz
      by_cases h : a = u
      · rw [h]
      let j : ↥U := ⟨u,by simp [U,hu]⟩
      have xj : X ≠ j := fun e => (hSub u hu).2.1.ne (congrArg Subtype.val e)
      have yj : Y ≠ j := fun e => (hSub u hu).2.2.ne (congrArg Subtype.val e)
      have ij : i ≠ j := fun e => h (congrArg Subtype.val e)
      obtain ⟨t,ht,ht₁,ht₂,hp⟩ := rows j xj yj ij (orient G)
      exact (short_twins M U (by omega) i j ij ((deg_eq i xi yi).trans (deg_eq j xj yj).symm)
        (hSub a ha).1 (missing_swap G (orient G) X Y i j hX hNonAdj hall ij xi yi xj yj)
        t ht ht₁ ht₂ hp z hz).symm
  obtain ⟨hl,hc,_⟩ := (short_clique_boundary M).1 U _ (by omega) contacts.1
  let C := A ∪ S
  have had (u : M.Vert) (hu : u ∈ A) (z : M.Vert) (hz : z ∈ S) : M.Y.Adj u z :=
    (contacts.2 u hu z ((hmem z).mp hz).1).mpr ((hmem z).mp hz).2
  have hcl : M.Y.IsClique (C : Set M.Vert) := by
    intro u hu v hv huv
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact hClique hu hv huv
    · exact had u hu v hv
    · exact (had v hv u hu).symm
    · exact hc (by omega) ((hmem u).mp hu) ((hmem v).mp hv) huv
  have hxc : x ∉ C := by simp [C,hxA,hmem,U]
  have hyc : y ∉ C := by simp [C,hyA,hmem,U]
  have hsize : C.card ≤ 8 := clique_bound M C hcl
  have heq (u : M.Vert) (hu : u ∈ A) : C.card + M.load u = 11 := by
    have huC : u ∈ C := mem_union_left _ hu
    have hneigh : M.Y.neighborFinset u = insert x (insert y (C.erase u)) := by
      ext z
      rw [mem_neighborFinset, mem_insert, mem_insert, mem_erase]
      constructor
      · intro hz
        by_cases hzU : z ∈ U
        · simp only [U, mem_insert] at hzU
          exact hzU.imp_right (Or.imp_right fun hzA => ⟨hz.ne.symm, mem_union_left _ hzA⟩)
        · exact Or.inr (Or.inr ⟨hz.ne.symm, mem_union_right _
            ((hmem z).mpr ⟨hzU, (contacts.2 u hu z hzU).mp hz⟩)⟩)
      · rintro (rfl | rfl | ⟨hne,hz⟩)
        · exact (hSub u hu).2.1.symm
        · exact (hSub u hu).2.2.symm
        · exact hcl huC hz hne.symm
    have hd := congrArg Finset.card hneigh
    rw [card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card] at hd
    change deg M.Y u = _ at hd
    simp [hxy, hxc, hyc, card_erase_of_mem huC] at hd
    have hb' := (hSub u hu).1
    change (deg M.Y u : ℤ) + M.load u - 10 = 2 at hb'
    have := card_pos.mpr (show C.Nonempty from ⟨u,huC⟩)
    omega
  have hsum : C.card * M.load a ≤ ∑ v ∈ C, M.load v := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · have := heq a ha
      have := heq v hv
      omega
    · exact hl v ((hmem v).mp hv).1 ((hmem v).mp hv).2
  have hout : 2 ≤ (univ \ C).card := by
    rw [← card_pair hxy]
    apply card_le_card
    simp [insert_subset_iff,hxc,hyc]
  have hg := (clique_excess M C hcl ⟨a,mem_union_left _ ha⟩ 2 hout le_rfl).1
  have := (clique_arith _ _ _ 1 hsize (hpos a).2.2 (by have := heq a ha; omega)
    hsum hg).1
  omega

section
open MvPolynomial
variable {W : Type*} [Fintype W] {n : ℕ}

private abbrev EdgeList (n : ℕ) := List (Fin n × Fin n)

-- Evaluate a single coefficient by choosing one endpoint of each edge.
private def entry : EdgeList n → (Fin n → ℕ) → ℤ
  | [], t => if ∀ i, t i = 0 then 1 else 0
  | (x,y) :: l, t =>
    (if t x = 0 then 0 else entry l (Function.update t x (t x - 1))) -
    (if t y = 0 then 0 else entry l (Function.update t y (t y - 1)))

private def spike (L : EdgeList n) (j : Fin n) :=
  entry L (fun i => if i = j then 2 else 1)

private noncomputable def edgeProduct (f : Fin n → W) (L : EdgeList n) : MvPolynomial W ℚ :=
  (L.map (fun p => (X (f p.1) - X (f p.2) : MvPolynomial W ℚ))).prod

omit [Fintype W] in
private lemma entry_spec (e : Fin n ≃ W) (L : EdgeList n) (t : W →₀ ℕ) :
    (edgeProduct e L).coeff t = (entry L (fun i => t (e i)) : ℚ) := by
  classical
  induction L generalizing t with
  | nil =>
    by_cases h : t = 0
    · simp [h,edgeProduct,entry]
    · have hn : ¬ ∀ i, t (e i) = 0 := fun h' => h (by
        ext w
        obtain ⟨i,rfl⟩ := e.surjective w
        exact h' i)
      simp [edgeProduct,entry,hn,coeff_one,h]
  | cons p L ih =>
    obtain ⟨x,y⟩ := p
    have he (x : Fin n) :
        (X (e x) * edgeProduct e L).coeff t =
        (((if t (e x) = 0 then 0 else entry L (Function.update (fun i => t (e i)) x
          (t (e x) - 1))) : ℤ) : ℚ) := by
      rw [coeff_X_mul', ih]
      have hu : (fun i => (t - Finsupp.single (e x) 1 : W →₀ ℕ) (e i)) =
          Function.update (fun i => t (e i)) x (t (e x) - 1) := by
        funext i
        by_cases h : i = x
        · subst i; simp
        · simp [h]
      rw [hu]
      simp [Finsupp.mem_support_iff]
    change ((X (e x) - X (e y)) * edgeProduct e L).coeff t = _
    rw [sub_mul, AddMonoidAlgebra.coeff_sub_apply, he, he, entry, Int.cast_sub]

private def linked (L : EdgeList n) (i j : Fin n) : Prop :=
  (i,j) ∈ L ∨ (j,i) ∈ L

private instance (L : EdgeList n) (i j : Fin n) : Decidable (linked L i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

private structure Layout (G : SimpleGraph W) (e : Fin n ≃ W) (L : EdgeList n) : Prop where
  nodup : L.Nodup
  single : ∀ i j, (i,j) ∈ L → (j,i) ∉ L
  edges : ∀ i j, G.Adj (e i) (e j) ↔ linked L i j

private lemma layout_sign {G : SimpleGraph W} {e : Fin n ≃ W} {L : EdgeList n}
    (H : Layout G e L) (ω : EdgeOrientation G) :
    graphPolynomial G ω = edgeProduct e L ∨ graphPolynomial G ω = -edgeProduct e L := by
  classical
  let E := L.toFinset
  let f : ↥E → G.edgeSet := fun p => ⟨s(e p.1.1,e p.1.2),
    (H.edges ..).mpr (Or.inl (List.mem_toFinset.mp p.2))⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x,y⟩,h⟩ ⟨⟨u,v⟩,k⟩ he
      have ho : s(e x,e y) = s(e u,e v) := Subtype.mk.inj he
      simp only [Sym2.eq_iff, Equiv.apply_eq_iff_eq] at ho
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact (H.single x y (List.mem_toFinset.mp h) (List.mem_toFinset.mp k)).elim
    · rintro ⟨z,hz⟩
      induction z using Sym2.ind with
      | _ x y =>
        obtain ⟨i,rfl⟩ := e.surjective x
        obtain ⟨j,rfl⟩ := e.surjective y
        rcases (H.edges i j).mp hz with h | h
        · exact ⟨⟨(i,j),List.mem_toFinset.mpr h⟩,rfl⟩
        · exact ⟨⟨(j,i),List.mem_toFinset.mpr h⟩,Subtype.ext Sym2.eq_swap⟩
  let g : G.edgeSet → MvPolynomial W ℚ := fun p => X (ω.chooseDart p).fst - X (ω.chooseDart p).snd
  let h : Fin n × Fin n → MvPolynomial W ℚ := fun p => X (e p.1) - X (e p.2)
  have eq : edgeProduct e L = ∏ p : E, h p.val := by
    rw [← prod_subtype E (p := fun p => p ∈ E) (fun _ => Iff.rfl) h]
    exact (List.prod_toFinset h H.nodup).symm
  rw [eq, show graphPolynomial G ω = ∏ p : E, g (f p) from
    ((Equiv.ofBijective f hf).prod_comp g).symm]
  apply prod_sign
  intro p
  have he : s((ω.chooseDart (f p)).fst,(ω.chooseDart (f p)).snd) = s(e p.1.1,e p.1.2) :=
    ω.edge_eq (f p)
  rcases Sym2.eq_iff.mp he with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [g,h,a,b,neg_sub]

private def incidence (L : EdgeList n) (i : Fin n) : ℕ :=
  (univ.filter (linked L i)).card

private lemma layout_deg {G : SimpleGraph W} {e : Fin n ≃ W} {L : EdgeList n}
    (H : Layout G e L) (i : Fin n) : deg G (e i) = incidence L i := by
  unfold incidence deg
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  symm
  exact Nat.card_congr (Equiv.subtypeEquiv e fun j => by simp [H.edges])

end

private abbrev Site (m : ℕ) := Option (Fin m) × Bool

private def siteEdge {m : ℕ} (d : Bool) (o : Fin m → Bool) : Site m → Site m → Bool
  | (none,b), (none,c) => d && (b != c)
  | (none,b), (some i,c) => !o i || (b == c)
  | (some i,c), (none,b) => !o i || (b == c)
  | (some i,b), (some j,c) => (i == j) && (b != c)

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {v w : M.Vert} {m n : ℕ} (P : UnitPaths M v w m)

private def UnitPaths.pt : Site m → M.Vert
  | (none,false) => v
  | (none,true) => w
  | (some i,false) => P.l i
  | (some i,true) => P.r i

private lemma UnitPaths.spec (hv : M.IsDoubleVert v) (hw : M.IsDoubleVert w) (hne : v ≠ w)
    (d : Bool) (o : Fin m → Bool) (hd : M.Y.Adj v w ↔ d = true)
    (ho : ∀ i, P.l i ≠ P.r i ↔ o i = true)
    (x y : Site m)
    (hx : ∀ i, x = (some i,true) → o i = true)
    (hy : ∀ i, y = (some i,true) → o i = true) :
    (P.pt x = P.pt y → x = y) ∧ (M.Y.Adj (P.pt x) (P.pt y) ↔ siteEdge d o x y = true) := by
  have nu {a b : M.Vert} (ha : M.IsDoubleVert a) (hb : M.IsUnitVert b) : a ≠ b := by
    rintro rfl
    unfold LoadedMinFailure.IsDoubleVert at ha
    unfold LoadedMinFailure.IsUnitVert at hb
    omega
  have hr (i : Fin m) : M.Y.Adj w (P.l i) ↔ o i = false := by
    by_cases h : P.l i = P.r i
    · have : o i ≠ true := fun e => (ho i).mpr e h
      simp [h,P.right i,Bool.eq_false_iff.mpr this]
    · simp [(P.induced i h).1,(ho i).mp h]
  obtain ⟨x,b⟩ := x
  obtain ⟨y,c⟩ := y
  cases x <;> cases y
  · cases b <;> cases c <;> simp [UnitPaths.pt, siteEdge, hne, hne.symm, hd, adj_comm (u := w)]
  · rename_i i
    cases c
    · cases b <;> simp [UnitPaths.pt,siteEdge,nu hv (P.ul i),nu hw (P.ul i),P.left,hr]
    · have hi := hy i rfl
      cases b <;> simp [UnitPaths.pt,siteEdge,nu hv (P.ur i),nu hw (P.ur i),
        (P.induced i ((ho i).mpr hi)).2,hi,P.right]
  · rename_i i
    cases b
    · cases c <;> simp [UnitPaths.pt,siteEdge,(nu hv (P.ul i)).symm,(nu hw (P.ul i)).symm,
        adj_comm (u := P.l i),P.left,hr]
    · have hi := hx i rfl
      cases c <;> simp [UnitPaths.pt,siteEdge,(nu hv (P.ur i)).symm,(nu hw (P.ur i)).symm,
        adj_comm (u := P.r i),(P.induced i ((ho i).mpr hi)).2,hi,P.right]
  · rename_i i j
    by_cases h : i = j
    · subst j
      cases b <;> cases c
      · simp [UnitPaths.pt,siteEdge]
      · have hn := (ho i).mpr (hy i rfl)
        simp [UnitPaths.pt,siteEdge,hn,(P.step i).resolve_left hn]
      · have hn := (ho i).mpr (hx i rfl)
        simp [UnitPaths.pt,siteEdge,hn.symm,((P.step i).resolve_left hn).symm]
      · simp [UnitPaths.pt,siteEdge]
    · have hh := P.separate i j h (P.pt (some i,b)) (by cases b <;> simp [UnitPaths.pt])
        (P.pt (some j,c)) (by cases c <;> simp [UnitPaths.pt])
      simp [siteEdge,h,hh.1,hh.2]

private lemma make_layout (hv : M.IsDoubleVert v) (hw : M.IsDoubleVert w) (hne : v ≠ w)
    (d : Bool) (o : Fin m → Bool) (hd : M.Y.Adj v w ↔ d = true)
    (ho : ∀ i, P.l i ≠ P.r i ↔ o i = true) (f : Fin n → Site m) (L : EdgeList n)
    (h : (∀ i j, f i = f j → i = j) ∧ (∀ i j, f i = (some j,true) → o j = true) ∧
      L.Nodup ∧ (∀ i j, (i,j) ∈ L → (j,i) ∉ L) ∧
      ∀ i j, siteEdge d o (f i) (f j) = true ↔ linked L i j) :
    ∃ (U : Finset M.Vert) (e : Fin n ≃ ↥U),
      Layout (M.Y.induce (U : Set M.Vert)) e L ∧ ∀ i, (e i).1 = P.pt (f i) := by
  classical
  obtain ⟨hi,hl,hn,ho',he⟩ := h
  have hs (i j) := P.spec hv hw hne d o hd ho (f i) (f j) (hl i) (hl j)
  let U := univ.image (P.pt ∘ f)
  let g : Fin n → ↥U := fun i => ⟨_,mem_image_of_mem (P.pt ∘ f) (mem_univ i)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      exact hi i j ((hs i j).1 (congrArg Subtype.val hij))
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨i,rfl⟩
  exact ⟨U, Equiv.ofBijective g hg, ⟨hn,ho',fun i j => (hs i j).2.trans (he i j)⟩,fun _ => rfl⟩

end

section
open MvPolynomial
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {n : ℕ} {U : Finset M.Vert} {e : Fin n ≃ ↥U} {L : EdgeList n}

private lemma layout_short (H : Layout (M.Y.induce (U : Set M.Vert)) e L)
    (h : ∀ i, M.demand (e i).1 + 1 = incidence L i)
    (j : Fin n) (hz : spike L j ≠ 0) :
    HasShortRow M.Y U (e j) 1 M.demand := by
  classical
  intro ω
  let G := M.Y.induce (U : Set M.Vert)
  let t := Finsupp.equivFunOnFinite.symm
    (fun u : ↥U => if e.symm u = j then 2 else (1 : ℕ))
  have ht (i : Fin n) : t (e i) = if i = j then 2 else 1 := by simp [t]
  have hp : (edgeProduct e L).coeff t ≠ 0 := by
    rw [entry_spec, show (fun i => t (e i)) = _ from funext ht]
    exact_mod_cast hz
  have hc : (graphPolynomial G ω).coeff t ≠ 0 := by
    rcases layout_sign H ω with eq | eq <;> simp [G,eq,hp]
  let q := Finsupp.equivFunOnFinite.symm (fun i : ↥U => deg G i - t i)
  have hq (i : ↥U) : t i + q i = deg G i := by
    have hl : t i ≤ deg G i := row_le_deg ω hc i
    change t i + (deg G i - t i) = deg G i
    omega
  have he (i : Fin n) := hq (e i)
  simp only [ht, show ∀ i, deg G (e i) = incidence L i from layout_deg H] at he
  refine ⟨q,?_,?_,?_⟩
  · rw [(reciprocal_reversal_and_cut_gluing G).1 _ t q hq]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
  · have := he j
    simp at this
    have := h j
    omega
  · intro u hu
    obtain ⟨i,rfl⟩ := e.surjective u
    have hi := he i
    rw [ite_eq_right (fun hh => hu (congrArg e hh))] at hi
    have := h i
    omega

private lemma layout_clique (H : Layout (M.Y.induce (U : Set M.Vert)) e L)
    (h : ∀ i, M.demand (e i).1 + 1 = incidence L i)
    (hn : 4 ≤ n) (j : Fin n) (hz : spike L j ≠ 0) :
    M.load (e j).1 = 2 ∧
      let C := insert (e j).1 ((univ \ U).filter (M.Y.Adj (e j).1))
      C.card = 8 ∧ M.Y.IsClique (C : Set M.Vert) ∧ (∀ v ∈ C, 2 ≤ M.load v) := by
  have hsize := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_coe] at hsize
  have hh := (short_power_residual_degree_ge_two M U (e j) (by omega)
    (layout_short H h j hz)).2 (by
      rw [layout_deg H]
      have := h j
      omega)
  exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1⟩

private lemma layout_odd (H : Layout (M.Y.induce (U : Set M.Vert)) e L)
    (h : ∀ i, M.demand (e i).1 + 1 = incidence L i)
    (hn : 4 ≤ n) (j k : Fin n) (hz : spike L j ≠ 0)
    (hu : M.IsUnitVert (e j).1) (hw : M.IsUnitVert (e k).1) (ha : linked L j k) : False := by
  have hp := (layout_clique H h hn j hz).1
  have := ((unit_edge_loads_le_one M).1 _ _ hu hw ((H.edges j k).mpr ha)).1
  omega

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D} {v w : M.Vert}

attribute [-instance] Classical.propDecidable
private def linksD3 : EdgeList 6 := [(0,1),(0,2),(2,3),(3,1),(0,4),(4,5),(5,1)]

set_option maxHeartbeats 800000 in
private lemma patchD3 (P : UnitPaths M v w 2)
    (hv : M.IsDoubleVert v) (hw : M.IsDoubleVert w) (hne : v ≠ w)
    (hd : M.Y.Adj v w)
    (ho : ∀ i, P.l i ≠ P.r i ↔ (![true,true] : Fin 2 → Bool) i = true) :
    ∃ (U : Finset M.Vert) (e : Fin 6 ≃ ↥U),
      Layout (M.Y.induce (U : Set M.Vert)) e linksD3 ∧
      ∀ i, M.demand (e i).1 + 1 = incidence linksD3 i := by
  let f : Fin 6 → Site 2 := ![(none,false),(none,true),(some 0,false),(some 0,true),(some 1,false),(some 1,true)]
  obtain ⟨U,e,H,he⟩ := make_layout P hv hw hne true ![true,true] (by simp [hd]) ho f linksD3
    (by unfold f; exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩)
  refine ⟨U,e,H,fun i => ?_⟩
  have hc : ∀ i : Fin 6, incidence linksD3 i = if i.val < 2 then 3 else 2 := by decide +kernel
  rw [hc, he]
  have hu (i : Fin 2) : M.demand (P.l i) = 1 := P.ul i
  have hr (i : Fin 2) : M.demand (P.r i) = 1 := P.ur i
  unfold LoadedMinFailure.IsDoubleVert at hv hw
  fin_cases i <;> norm_num [f, UnitPaths.pt, hv, hw, hu, hr]


private def linksD2 : EdgeList 5 := [(0,1),(0,2),(2,1),(0,3),(3,4),(4,1)]

set_option maxHeartbeats 800000 in
private lemma patchD2 (P : UnitPaths M v w 2)
    (hv : M.IsDoubleVert v) (hw : M.IsDoubleVert w) (hne : v ≠ w)
    (hd : M.Y.Adj v w)
    (ho : ∀ i, P.l i ≠ P.r i ↔ (![false,true] : Fin 2 → Bool) i = true) :
    ∃ (U : Finset M.Vert) (e : Fin 5 ≃ ↥U),
      Layout (M.Y.induce (U : Set M.Vert)) e linksD2 ∧
      ∀ i, M.demand (e i).1 + 1 = incidence linksD2 i := by
  let f : Fin 5 → Site 2 := ![(none,false),(none,true),(some 0,false),(some 1,false),(some 1,true)]
  obtain ⟨U,e,H,he⟩ := make_layout P hv hw hne true ![false,true] (by simp [hd]) ho f linksD2
    (by unfold f; exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩)
  refine ⟨U,e,H,fun i => ?_⟩
  have hc : ∀ i : Fin 5, incidence linksD2 i = if i.val < 2 then 3 else 2 := by decide +kernel
  rw [hc, he]
  have hu (i : Fin 2) : M.demand (P.l i) = 1 := P.ul i
  have hr (i : Fin 2) : M.demand (P.r i) = 1 := P.ur i
  unfold LoadedMinFailure.IsDoubleVert at hv hw
  fin_cases i <;> norm_num [f, UnitPaths.pt, hv, hw, hu, hr]

private def linksN1 : EdgeList 6 := [(0,2),(2,3),(3,1),(0,4),(4,1),(0,5),(5,1)]

set_option maxHeartbeats 800000 in
private lemma patchN1 (P : UnitPaths M v w 3)
    (hv : M.IsDoubleVert v) (hw : M.IsDoubleVert w) (hne : v ≠ w)
    (hd : ¬M.Y.Adj v w)
    (ho : ∀ i, P.l i ≠ P.r i ↔ (![true,false,false] : Fin 3 → Bool) i = true) :
    ∃ (U : Finset M.Vert) (e : Fin 6 ≃ ↥U),
      Layout (M.Y.induce (U : Set M.Vert)) e linksN1 ∧
      ∀ i, M.demand (e i).1 + 1 = incidence linksN1 i := by
  let f : Fin 6 → Site 3 := ![(none,false),(none,true),(some 0,false),(some 0,true),(some 1,false),(some 2,false)]
  obtain ⟨U,e,H,he⟩ := make_layout P hv hw hne false ![true,false,false] (by simp [hd]) ho f linksN1
    (by unfold f; exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩)
  refine ⟨U,e,H,fun i => ?_⟩
  have hc : ∀ i : Fin 6, incidence linksN1 i = if i.val < 2 then 3 else 2 := by decide +kernel
  rw [hc, he]
  have hu (i : Fin 3) : M.demand (P.l i) = 1 := P.ul i
  have hr (i : Fin 3) : M.demand (P.r i) = 1 := P.ur i
  unfold LoadedMinFailure.IsDoubleVert at hv hw
  fin_cases i <;> norm_num [f, UnitPaths.pt, hv, hw, hu, hr]

private def linksN3 : EdgeList 8 := [(0,2),(2,3),(3,1),(0,4),(4,5),(5,1),(0,6),(6,7),(7,1)]

set_option maxHeartbeats 800000 in
private lemma patchN3 (P : UnitPaths M v w 3)
    (hv : M.IsDoubleVert v) (hw : M.IsDoubleVert w) (hne : v ≠ w)
    (hd : ¬M.Y.Adj v w)
    (ho : ∀ i, P.l i ≠ P.r i ↔ (![true,true,true] : Fin 3 → Bool) i = true) :
    ∃ (U : Finset M.Vert) (e : Fin 8 ≃ ↥U),
      Layout (M.Y.induce (U : Set M.Vert)) e linksN3 ∧
      ∀ i, M.demand (e i).1 + 1 = incidence linksN3 i := by
  let f : Fin 8 → Site 3 := ![(none,false),(none,true),(some 0,false),(some 0,true),(some 1,false),(some 1,true),(some 2,false),(some 2,true)]
  obtain ⟨U,e,H,he⟩ := make_layout P hv hw hne false ![true,true,true] (by simp [hd]) ho f linksN3
    (by unfold f; exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩)
  refine ⟨U,e,H,fun i => ?_⟩
  have hc : ∀ i : Fin 8, incidence linksN3 i = if i.val < 2 then 3 else 2 := by decide +kernel
  rw [hc, he]
  have hu (i : Fin 3) : M.demand (P.l i) = 1 := P.ul i
  have hr (i : Fin 3) : M.demand (P.r i) = 1 := P.ur i
  unfold LoadedMinFailure.IsDoubleVert at hv hw
  fin_cases i <;> norm_num [f, UnitPaths.pt, hv, hw, hu, hr]

private def linksN2 : EdgeList 7 := [(0,2),(2,1),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1)]

set_option maxHeartbeats 800000 in
private lemma patchN2 (P : UnitPaths M v w 3)
    (hv : M.IsDoubleVert v) (hw : M.IsDoubleVert w) (hne : v ≠ w)
    (hd : ¬M.Y.Adj v w)
    (ho : ∀ i, P.l i ≠ P.r i ↔ (![false,true,true] : Fin 3 → Bool) i = true) :
    ∃ (U : Finset M.Vert) (e : Fin 7 ≃ ↥U),
      Layout (M.Y.induce (U : Set M.Vert)) e linksN2 ∧
      ∀ i, M.demand (e i).1 + 1 = incidence linksN2 i := by
  let f : Fin 7 → Site 3 := ![(none,false),(none,true),(some 0,false),(some 1,false),(some 1,true),(some 2,false),(some 2,true)]
  obtain ⟨U,e,H,he⟩ := make_layout P hv hw hne false ![false,true,true] (by simp [hd]) ho f linksN2
    (by unfold f; exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩)
  refine ⟨U,e,H,fun i => ?_⟩
  have hc : ∀ i : Fin 7, incidence linksN2 i = if i.val < 2 then 3 else 2 := by decide +kernel
  rw [hc, he]
  have hu (i : Fin 3) : M.demand (P.l i) = 1 := P.ul i
  have hr (i : Fin 3) : M.demand (P.r i) = 1 := P.ur i
  unfold LoadedMinFailure.IsDoubleVert at hv hw
  fin_cases i <;> norm_num [f, UnitPaths.pt, hv, hw, hu, hr]

private def linksN0 : EdgeList 5 := [(0,2),(2,1),(0,3),(3,1),(0,4),(4,1)]

set_option maxHeartbeats 800000 in
private lemma patchN0 (P : UnitPaths M v w 3)
    (hv : M.IsDoubleVert v) (hw : M.IsDoubleVert w) (hne : v ≠ w)
    (hd : ¬M.Y.Adj v w)
    (ho : ∀ i, P.l i ≠ P.r i ↔ (![false,false,false] : Fin 3 → Bool) i = true) :
    ∃ (U : Finset M.Vert) (e : Fin 5 ≃ ↥U),
      Layout (M.Y.induce (U : Set M.Vert)) e linksN0 ∧
      ∀ i, M.demand (e i).1 + 1 = incidence linksN0 i := by
  let f : Fin 5 → Site 3 := ![(none,false),(none,true),(some 0,false),(some 1,false),(some 2,false)]
  obtain ⟨U,e,H,he⟩ := make_layout P hv hw hne false ![false,false,false] (by simp [hd]) ho f linksN0
    (by unfold f; exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩)
  refine ⟨U,e,H,fun i => ?_⟩
  have hc : ∀ i : Fin 5, incidence linksN0 i = if i.val < 2 then 3 else 2 := by decide +kernel
  rw [hc, he]
  have hu (i : Fin 3) : M.demand (P.l i) = 1 := P.ul i
  have hr (i : Fin 3) : M.demand (P.r i) = 1 := P.ur i
  unfold LoadedMinFailure.IsDoubleVert at hv hw
  fin_cases i <;> norm_num [f, UnitPaths.pt, hv, hw, hu, hr]

private lemma oddN3 : spike linksN3 2 ≠ 0 := by decide +kernel
private lemma oddN1 : spike linksN1 2 ≠ 0 := by decide +kernel
private lemma oddD3 : spike linksD3 2 ≠ 0 := by decide +kernel

private def UnitPaths.reindex {m : ℕ} (P : UnitPaths M v w m) (g : Fin m → Fin m)
    (hg : ∀ i j, g i = g j → i = j) : UnitPaths M v w m :=
  ⟨P.l ∘ g,P.r ∘ g,fun _ => P.ul _, fun _ => P.ur _,fun _ => P.left _,fun _ => P.right _,
   fun _ => P.step _, fun _ => P.induced _,
   fun i j hij => P.separate _ _ (fun h => hij (hg i j h))⟩

private lemma order_paths3 (P : UnitPaths M v w 3) :
    ∃ Q : UnitPaths M v w 3, ∃ o : Fin 3 → Bool,
      (∀ i, Q.l i ≠ Q.r i ↔ o i = true) ∧
      (o = ![false,false,false] ∨ o = ![true,false,false] ∨
       o = ![false,true,true] ∨ o = ![true,true,true]) := by
  classical
  let o (i : Fin 3) := decide (P.l i ≠ P.r i)
  have hr : ∀ b : Fin 3 → Bool, ∃ g : Fin 3 → Fin 3, (∀ i j, g i = g j → i = j) ∧
      (b ∘ g = ![false,false,false] ∨ b ∘ g = ![true,false,false] ∨
       b ∘ g = ![false,true,true] ∨ b ∘ g = ![true,true,true]) := by decide +kernel
  obtain ⟨g,hg,h⟩ := hr o
  exact ⟨P.reindex g hg,o ∘ g,by simp [UnitPaths.reindex,o],h⟩


end

section
open MvPolynomial
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma three_budget (U B Z : Finset M.Vert) (hb : B.card = 3) (hu : 5 ≤ U.card)
    (hbU : B ⊆ U) (hload : ∑ i ∈ B, M.load i = 6) (he : 2 ≤ inducedEdges M.Y B)
    (hp : U.card = 5 → inducedEdges M.Y (U \ B) < inducedEdges M.Y B - 1)
    (hzU : Disjoint Z U) :
    inducedEdges M.Y Z + ∑ v ∈ Z, (M.load v + degIn M.Y B v) ≤
      6 * Z.card + excessCapK Z.card := by
  classical
  obtain ⟨_, _, hupp, hpos, _, _, floor, telescope⟩ :=
    (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  by_cases hz : Z.card ≤ 2
  · have he := edge_le M.Y Z
    have hq : ∑ v ∈ Z, (M.load v + degIn M.Y B v) ≤ Z.card * 8 := by
      rw [← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro v _
      have hl := five M v
      have hd' : degIn M.Y B v ≤ B.card := by
        rw [degIn_sum, ← card_filter]
        exact card_filter_le _ _
      omega
    generalize Z.card = n at *
    interval_cases n <;> norm_num only [Nat.choose, excessCapK] at he ⊢ <;> omega
  have hd := Disjoint.mono_right hbU hzU
  let T := univ \ (Z ∪ B)
  have hcard : T.card = M.verts.card - (Z.card + B.card) := by
    rw [show T = _ from rfl, card_sdiff_of_subset (subset_univ _), card_univ, size_eq,
      card_union_of_disjoint hd]
  have hsub : U \ B ⊆ T := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun he => (mem_union.mp he).elim
      (fun hz => disjoint_left.mp hzU hz hx) hn⟩
  have hl := card_le_card hsub
  have hc := card_sdiff_of_subset hbU
  have hfloor : 12 ≤ M.potential T + inducedEdges M.Y B := by
    by_cases hs : T.card = 2
    · have hs' := eq_of_subset_of_card_le hsub (by omega)
      have hsum : (T.card : ℤ) ≤ ∑ v ∈ T, M.demand v := by
        simpa using sum_le_sum (s := T) (f := fun _ => (1 : ℤ)) (g := M.demand)
          (fun v _ => (hpos v).1)
      have hm := hp (by omega)
      rw [hs'] at hm
      unfold LoadedMinFailure.potential
      omega
    · have := floor T (card_pos.mp (by omega)) (by omega)
      unfold excessCapK at this
      omega
  have ht := telescope (Z ∪ B)
  rw [edge_add _ _ _ hd, sum_union hd, card_union_of_disjoint hd,
    ← Nat.cast_sum, ← Nat.cast_sum] at ht
  rw [sum_add_distrib]
  unfold excessCapK
  unfold T at hfloor
  omega

private noncomputable def contact {W : Type*} [Fintype W] (G : SimpleGraph W)
    (R : Set W) (x : W) : MvPolynomial R ℚ := ∏ z ∈ outside G R x, X z

private lemma three_survive (U : Finset M.Vert) (hu : 5 ≤ U.card) (a b c : ↥U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp : M.load a.1 = 2) (hq : M.load b.1 = 2) (hr : M.load c.1 = 2)
    (he : M.Y.Adj a.1 c.1) (hf : M.Y.Adj b.1 c.1)
    (hs : U.card = 5 → ¬ M.Y.Adj a.1 b.1 →
      ∀ i j : ↥U, i ≠ a → i ≠ b → i ≠ c → j ≠ a → j ≠ b → j ≠ c → ¬M.Y.Adj i.1 j.1)
    (ω : EdgeOrientation (M.Y.induce ((U : Set M.Vert)ᶜ))) :
    let R := (U : Set M.Vert)ᶜ
    contact M.Y R a.1 * contact M.Y R b.1 * contact M.Y R c.1 *
      graphPolynomial (M.Y.induce R) ω ∉ cappedIdeal (fun v => M.cap v.1) := by
  classical
  intro R
  let B : Finset M.Vert := {a.1,b.1,c.1}
  have ab := Subtype.val_injective.ne hab
  have ac := Subtype.val_injective.ne hac
  have bc := Subtype.val_injective.ne hbc
  have hb : B.card = 3 := by simp [B,ab,ac,bc]
  have hbU : B ⊆ U := by simp [B,insert_subset_iff,a.2,b.2,c.2]
  have hload : ∑ v ∈ B, M.load v = 6 := by simp [B,ab,ac,bc,hp,hq,hr]
  have hedge : inducedEdges M.Y B = if M.Y.Adj a.1 b.1 then 3 else 2 := by
    have h := handshake_in M.Y B
    simp [-sum_boole, B,degIn_sum,ab,ac,bc,he,hf,he.symm,hf.symm,adj_comm (u := b.1) (v := a.1)] at h
    unfold B
    split_ifs at h ⊢ <;> omega
  have hsmall : Fintype.card R < M.verts.card := by
    have hlt := Fintype.card_le_of_injective (fun x : R =>
      (⟨x.1, mem_sdiff.mpr ⟨mem_univ _, x.2⟩⟩ : ↥(univ \ U))) (by
        intro x y h
        exact Subtype.ext (Subtype.mk.inj h))
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ U), card_univ, size_eq] at hlt
    have := order_lower M
    omega
  let f : R ↪ M.Vert := Function.Embedding.subtype _
  let q (v : M.Vert) := M.load v + degIn M.Y B v
  have hres := restriction M (H := M.Y.induce R) f (fun _ _ => Iff.rfl) hsmall q (by
    intro v
    change M.load v.1 + degIn M.Y B v.1 + deg (M.Y.induce R) v ≤ deg D v.1.1
    have hdeg : degIn M.Y U v.1 + deg (M.Y.induce R) v = deg M.Y v.1 := deg_out M.Y U v
    have hle : degIn M.Y B v.1 ≤ degIn M.Y U v.1 := by
      simp only [degIn_sum, ← card_filter]
      exact card_le_card (filter_subset_filter _ hbU)
    have hd : M.load v.1 + deg M.Y v.1 ≤ deg D v.1.1 := M.load_le_deg_loss _
    omega) (by
    intro Z hz
    apply three_budget M U B Z hb hu hbU hload (by split_ifs at hedge <;> omega)
    · intro h5
      have hcard : (U \ B).card = 2 := by rw [card_sdiff_of_subset hbU,h5,hb]
      by_cases h : M.Y.Adj a.1 b.1
      · have hle := edge_le M.Y (U \ B)
        rw [hcard,show Nat.choose 2 2 = 1 by decide] at hle
        rw [hedge,ite_eq_left h]; omega
      · have hz : inducedEdges M.Y (U \ B) = 0 := by
          have ht := handshake_in M.Y (U \ B)
          have zero (v : M.Vert) (hv : v ∈ U \ B) : degIn M.Y (U \ B) v = 0 := by
            rw [degIn_sum]
            apply sum_eq_zero
            intro w hw
            rw [ite_eq_right]
            simp only [B,mem_sdiff,mem_insert,mem_singleton,not_or] at hv hw
            exact hs h5 h ⟨v,hv.1⟩ ⟨w,hw.1⟩
              (fun e => hv.2.1 (Subtype.mk.inj e)) (fun e => hv.2.2.1 (Subtype.mk.inj e))
              (fun e => hv.2.2.2 (Subtype.mk.inj e)) (fun e => hw.2.1 (Subtype.mk.inj e))
              (fun e => hw.2.2.1 (Subtype.mk.inj e)) (fun e => hw.2.2.2 (Subtype.mk.inj e))
          rw [sum_eq_zero zero] at ht
          omega
        rw [hz,hedge,ite_eq_right h]; decide
    · apply Finset.disjoint_left.mpr
      intro z hz' hu'
      obtain ⟨w,rfl⟩ := hz z hz'
      exact w.2 hu')
  let m (x : M.Vert) : R →₀ ℕ := ∑ z ∈ outside M.Y R x, Finsupp.single z 1
  have hm (x : M.Vert) : contact M.Y R x = monomial (m x) 1 := by
    simp only [contact,X,← monomial_sum_prod,prod_const_one,m]
  have hx (v : R) : (m a.1 + m b.1 + m c.1) v = degIn M.Y B v.1 := by
    simp [-sum_boole,add_assoc,m, outside, sum_apply, Finsupp.single_apply,degIn_sum,B,ab,ac,bc,adj_comm (u := v.1)]
  obtain ⟨α,ha,hα⟩ := hres.2.2 ω
  intro h
  rw [hm,hm,hm,monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul] at h
  have H := (capFails_iff_coeff_zero.2.1 _ _).mp h (m a.1 + m b.1 + m c.1 + α) (by
    intro v
    rw [add_apply,hx]
    have hl : M.load v.1 + degIn M.Y B v.1 ≤ 10 := hres.1 v
    have hv : (α v : ℤ) ≤ ((10 - (M.load v.1 + degIn M.Y B v.1) : ℕ) : ℤ) := ha v
    unfold LoadedMinFailure.cap
    omega)
  rw [coeff_monomial_mul,one_mul] at H
  exact hα H

end

section
open MvPolynomial
variable {W : Type*} [Fintype W] {G : SimpleGraph W}

-- On a seven-clique each Vandermonde term uses exponent six somewhere.
-- Multiplying by the cube of its contact monomial exceeds cap eight there.
private lemma seven_cube (ω : EdgeOrientation G) (c : W → ℕ) (S : Finset W)
    (hs : S.card = 7) (hc : G.IsClique (S : Set W)) (hle : ∀ i ∈ S, c i ≤ 8) :
    (∏ i ∈ S, X i) ^ 3 * graphPolynomial G ω ∈ cappedIdeal c := by
  classical
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hs)).symm
  let v : Fin 7 → W := fun i => (e i).1
  have hi : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  let P := {q : Fin 7 × Fin 7 // q.1 < q.2}
  let f : P → G.edgeSet := fun p => ⟨s(v p.1.1,v p.1.2),
    hc (e p.1.1).2 (e p.1.2).2 (hi.ne p.2.ne)⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨a,b⟩,hab⟩ h
    change i < j at hij
    change a < b at hab
    have he : s(v i,v j) = s(v a,v b) := Subtype.mk.inj h
    simp only [Sym2.eq_iff, hi.eq_iff] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (not_lt_of_ge hij.le hab).elim
  let D := Matrix.vandermonde (fun i => X (v i) : Fin 7 → MvPolynomial W ℚ)
  have hd : D.det = ∏ p : P, (X (v p.1.2) - X (v p.1.1)) := by
    unfold D
    rw [Matrix.det_vandermonde, Finset.prod_sigma']
    symm
    refine Finset.prod_bij (fun q _ => ⟨q.1.1,q.1.2⟩) (fun q _ => by simp [q.2]) ?_ ?_
      (fun _ _ => rfl)
    · rintro ⟨⟨_,_⟩,_⟩ _ ⟨⟨_,_⟩,_⟩ _ h
      apply Subtype.ext; simpa using h
    · rintro ⟨i,j⟩ h
      exact ⟨⟨(i,j), by simpa using h⟩, mem_univ _, rfl⟩
  let g : G.edgeSet → MvPolynomial W ℚ := fun p => X (ω.chooseDart p).fst - X (ω.chooseDart p).snd
  have hdvd : D.det ∣ graphPolynomial G ω := by
    apply dvd_trans _ (prod_dvd_prod_of_subset (univ.image f) univ g (subset_univ _))
    rw [hd,prod_image hf.injOn]
    apply prod_dvd_prod_of_dvd
    intro p _
    have he : s((ω.chooseDart (f p)).fst,(ω.chooseDart (f p)).snd) = s(v p.1.1,v p.1.2) :=
      ω.edge_eq (f p)
    rcases Sym2.eq_iff.mp he with ⟨a,b⟩ | ⟨a,b⟩
    · unfold g; rw [a,b,← neg_sub (X (v p.1.2))]; exact dvd_neg.mpr dvd_rfl
    · unfold g; rw [a,b]
  obtain ⟨F,hF⟩ := hdvd
  rw [hF,← mul_assoc]
  apply Ideal.mul_mem_right
  rw [Matrix.det_apply,mul_sum]
  apply Ideal.sum_mem
  intro σ _
  rw [mul_smul_comm, Units.smul_def]
  rw [zsmul_eq_mul]
  apply Ideal.mul_mem_left
  let z := v (σ 6)
  have hz : z ∈ S := (e (σ 6)).2
  have hzmem : (X z : MvPolynomial W ℚ) ^ (c z + 1) ∈ cappedIdeal c := Ideal.subset_span ⟨z,rfl⟩
  refine (cappedIdeal c).mem_of_dvd (dvd_trans (pow_dvd_pow (X z) (show c z + 1 ≤ 3 + 6 by
    have := hle _ hz; omega)) ?_) hzmem
  rw [pow_add]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_prod_of_mem X hz) _) ?_
  have hdv := dvd_prod_of_mem (fun i => D (σ i) i) (mem_univ (6 : Fin 7))
  exact hdv

private lemma two_contacts (ω : EdgeOrientation G) (c : W → ℕ) (S T J : Finset W)
    (hs : S.card = 7) (ht : T.card = 7) (hj : J.card = 7)
    (hc : G.IsClique (J : Set W)) (hle : ∀ i ∈ J, c i ≤ 8)
    (h : (((∑ i ∈ S, X i) + ∑ i ∈ T, X i) - ((∑ i ∈ J, X i) + ∑ i ∈ J, X i)) *
      graphPolynomial G ω ∈ cappedIdeal c) :
    (∏ i ∈ S, X i) * (∏ i ∈ T, X i) * (∏ i ∈ J, X i) *
      graphPolynomial G ω ∈ cappedIdeal c := by
  let f : W ⊕ W → W := Sum.elim id id
  have H := contact_descend f ω c (S.disjSum T) (J.disjSum J) (by
    simpa only [sum_disjSum,f,Sum.elim_inl,Sum.elim_inr,id_eq] using h) 14
  rw [(descent_top f _ _).1 (by rw [card_disjSum,hs,ht]),
    (descent_top f _ _).1 (by rw [card_disjSum,hj]),prod_disjSum,prod_disjSum,
    ← smul_sub, smul_mul_assoc] at H
  have h' : (((∏ i ∈ S, X i) * ∏ i ∈ T, X i) - ((∏ i ∈ J, X i) * ∏ i ∈ J, X i)) *
      graphPolynomial G ω ∈ cappedIdeal c := by
    rw [capFails_iff_coeff_zero.2.1] at H ⊢
    intro α hα
    have he := H α hα
    rw [AddMonoidAlgebra.coeff_smul,smul_apply,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  convert add_mem (Ideal.mul_mem_left _ (∏ i ∈ J, X i) h') (seven_cube ω c J hj hc hle) using 1
  ring

end

section
open MvPolynomial
variable {V : Type*} [Fintype V] {A R : Set V}

private lemma average (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (fa : Fintype A) (fr : Fintype R)
    (c : V → ℕ) (hf : GraphCapFails G c) (θ : A →₀ ℕ) (a b i : A)
    (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i)
    (hle : ∀ v : A, Nat.card {w : V // w ∈ R ∧ G.Adj v.val w} + θ v ≤ c v.val)
    (hr : let P := @graphPolynomial _ fa (G.induce A) (orient _)
          let m := fun j => P.coeff (Finsupp.single j 1 + θ)
          P.coeff θ = 0 ∧ m a ≠ 0 ∧ m b = m a ∧ m i = -2 * m a ∧
            ∀ j, j ≠ a → j ≠ b → j ≠ i → m j = 0) :
    (((∑ z ∈ outside G R a.1, X z) + ∑ z ∈ outside G R b.1, X z) -
      ((∑ z ∈ outside G R i.1, X z) + ∑ z ∈ outside G R i.1, X z)) *
      @graphPolynomial _ fr (G.induce R) (orient _) ∈ cappedIdeal (fun v => c v.1) := by
  classical
  have ea : fa = setFinite A := Subsingleton.elim _ _
  have er : fr = setFinite R := Subsingleton.elim _ _
  subst fa fr
  let P := graphPolynomial (G.induce A) (orient _)
  let Q := graphPolynomial (G.induce R) (orient _)
  let m (j : A) := P.coeff (Finsupp.single j 1 + θ)
  obtain ⟨hθ,hma,hmb,hmi,ho⟩ := hr
  rw [capFails_iff_coeff_zero.2.1]
  intro α ha
  let F (j : A) := ((∑ z ∈ outside G R j.1, X z) * Q).coeff α
  have he : ∑ j : A, m j * F j = 0 := first_relation G hR c hf θ hθ hle α ha
  rw [← add_sum_erase _ _ (mem_univ a),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm,mem_univ _⟩),
    sum_eq_single_of_mem i (by simp [hai.symm,hbi.symm])] at he
  · change m b = m a at hmb
    change m i = -2 * m a at hmi
    rw [hmb,hmi] at he
    rw [sub_mul,add_mul,add_mul,AddMonoidAlgebra.coeff_sub_apply,
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply]
    change F a + F b - (F i + F i) = 0
    apply (mul_eq_zero.mp (show m a * (F a + F b - (F i + F i)) = 0 by
      linarith only [he])).resolve_left hma
  · intro j hj hji
    obtain ⟨hjb,hj'⟩ := mem_erase.mp hj
    exact mul_eq_zero.mpr (Or.inl (ho j (mem_erase.mp hj').1 hjb hji))

end

section
open MvPolynomial
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {n : ℕ} {U : Finset M.Vert} {e : Fin n ≃ ↥U} {L : EdgeList n}

private lemma clique_outside (a : ↥U)
    (h : let C := insert a.1 ((univ \ U).filter (M.Y.Adj a.1))
         C.card = 8 ∧ M.Y.IsClique (C : Set M.Vert) ∧ (∀ v ∈ C, 2 ≤ M.load v)) :
    let R := (U : Set M.Vert)ᶜ
    let S := outside M.Y R a.1
    S.card = 7 ∧ (M.Y.induce R).IsClique (S : Set R) ∧ ∀ z ∈ S, M.cap z.1 ≤ 8 := by
  classical
  intro R S
  let T := (univ \ U).filter (M.Y.Adj a.1)
  have hm (v : R) : v ∈ S ↔ M.Y.Adj a.1 v.1 := by simp [S,outside]
  have ht (v : R) (hv : v ∈ S) : v.val ∈ insert a.val T :=
    mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,v.2⟩,(hm v).mp hv⟩)
  refine ⟨?_,fun x hx y hy hn => h.2.1 (ht x hx) (ht y hy) (fun e => hn (Subtype.ext e)),?_⟩
  · have he : S.image Subtype.val = T := by
      ext v
      rw [mem_image]
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,z.2⟩,(hm z).mp hz⟩
      · intro hv
        obtain ⟨hu,hv⟩ := mem_filter.mp hv
        exact ⟨⟨v,(mem_sdiff.mp hu).2⟩,(hm _).mpr hv,rfl⟩
    have hs : (insert a.1 T).card = 8 := h.1
    rw [card_insert_of_notMem (by simp [T]),← he,card_image_of_injective _ Subtype.val_injective] at hs
    omega
  · intro z hz
    have := h.2.2 _ (ht z hz)
    unfold LoadedMinFailure.cap
    omega

-- For two odd paths the row with a single raised exponent gives multipliers
-- proportional to (1, 1, -2) at the doubles and the common unit. Applying
-- the quadratic derivation converts this relation to one between products,
-- so the three contacts reduce to the cube handled above.
private lemma two_odd_paths (H : Layout (M.Y.induce (U : Set M.Vert)) e L)
    (h : ∀ i, M.demand (e i).1 + 1 = incidence L i)
    (hn : 5 ≤ n) (a b i : Fin n) (hab : a ≠ b) (hai : linked L a i) (hbi : linked L b i)
    (h₅ : n = 5 → linked L a b)
    (hs : spike L a ≠ 0 ∧ spike L b = spike L a ∧ spike L i = -2 * spike L a ∧
      ∀ j, j ≠ a → j ≠ b → j ≠ i → spike L j = 0) : False := by
  classical
  let G := M.Y.induce (U : Set M.Vert)
  let R := (U : Set M.Vert)ᶜ
  let A := e a
  let B := e b
  let I := e i
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  have ab : A ≠ B := e.injective.ne hab
  have ai := (H.edges a i).mpr hai
  have bi := (H.edges b i).mpr hbi
  obtain ⟨hA,hS⟩ := layout_clique H h (by omega) a hs.1
  obtain ⟨hB,hT⟩ := layout_clique H h (by omega) b (by rw [hs.2.1]; exact hs.1)
  obtain ⟨hI,hJ⟩ := layout_clique H h (by omega) i (by rw [hs.2.2.1]; exact mul_ne_zero (by decide) hs.1)
  apply three_survive M U (by omega) A B I ab ai.ne bi.ne hA hB hI ai bi
    (fun h5 hn => (hn ((H.edges a b).mpr (h₅ (by omega)))).elim) (orient _)
  obtain ⟨hS',_⟩ := clique_outside (M := M) A hS
  obtain ⟨hT',_⟩ := clique_outside (M := M) B hT
  obtain ⟨hJ',hcl,hl⟩ := clique_outside (M := M) I hJ
  apply two_contacts _ _ _ _ _ hS' hT' hJ' hcl hl
  let θ : ↥U →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have ht (v : ↥U) : θ v = 1 := rfl
  refine average M.Y (A := (U : Set M.Vert)) (R := R) (fun _ => Iff.rfl)
    inferInstance inferInstance M.cap M.fails_loaded_caps θ A B I ab ai.ne bi.ne ?_ ?_
  · intro v
    obtain ⟨j,rfl⟩ := e.surjective v
    have hd := deg_partition M.Y U (e j).1
    rw [← deg_ind M.Y U (e j), layout_deg H] at hd
    have hd' := h j
    unfold LoadedMinFailure.demand at hd'
    change Nat.card {w // w ∉ U ∧ M.Y.Adj (e j).val w} + θ (e j) ≤ 10 - M.load (e j).1
    rw [ht]
    omega
  · let P := graphPolynomial G (orient G)
    obtain ⟨r,hne,hr⟩ : ∃ r : ℚ, r ≠ 0 ∧ P = r • edgeProduct e L := by
      rcases layout_sign H (orient G) with eq | eq
      · exact ⟨1,one_ne_zero,by simpa using eq⟩
      · exact ⟨-1,by norm_num,by simpa using eq⟩
    let m (j : ↥U) := P.coeff (Finsupp.single j 1 + θ)
    have hm (j : Fin n) : m (e j) = r * (spike L j : ℚ) := by
      have hfun : (fun k => (Finsupp.single (e j) 1 + θ : ↥U →₀ ℕ) (e k)) =
          fun k => if k = j then 2 else 1 := by
        funext k
        by_cases hk : k = j <;> simp [ht,hk]
      unfold m
      rw [hr,AddMonoidAlgebra.coeff_smul,smul_apply,smul_eq_mul,entry_spec,hfun]; rfl
    have hma : m (e a) ≠ 0 := by rw [hm]; exact mul_ne_zero hne (by exact_mod_cast hs.1)
    refine ⟨?_,hma,?_,?_,?_⟩
    · by_contra hθ
      have he := row_total _ hθ
      have he' := row_total (orient G) hma
      simp only [add_apply, sum_add_distrib, Finsupp.single_apply] at he'
      simp at he'
      change (∑ v : ↥U, θ v) = numEdges G at he
      simp at he
      omega
    · change m (e b) = m (e a)
      rw [hm,hm,hs.2.1]
    · change m (e i) = -2 * m (e a)
      rw [hm,hm,hs.2.2.1]; push_cast; ring
    · intro j ja jb ji
      obtain ⟨k,rfl⟩ := e.surjective j
      change m (e k) = 0
      rw [hm,hs.2.2.2 k (fun h => ja (congrArg e h)) (fun h => jb (congrArg e h))
        (fun h => ji (congrArg e h))]
      simp

end

section
variable {B : Type*} [CommRing B]

-- A divided difference lets us remove a spoke of the theta graph at cap eight.
private def ker8 (x y : B) := ∑ m ∈ range 9, x^m * y^(8-m)

private lemma diag8 (x y : B) (hx : x^9 = 0) (hy : y^9 = 0) :
    ker8 x y * (x-y) = 0 := (geom_sum₂_mul x y 9).trans (by rw [hx,hy,sub_self])

private lemma spoke (x y z P : B) (hz : z^9 = 0) (hy : y^9 = 0)
    (h : (x-z)*(z-y)*P = 0) : ker8 x y * (z-y) * P = 0 := by
  have hd : x-z ∣ ker8 x y - ker8 z y := by
    unfold ker8
    rw [← sum_sub_distrib]
    apply Finset.dvd_sum
    intro m _
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow x z m) _
  obtain ⟨q,hq⟩ := hd
  rw [show ker8 x y = (x-z)*q + ker8 z y by rw [← hq]; ring,
    add_mul, diag8 z y hz hy, add_zero]
  calc
    _ = q * ((x-z)*(z-y)*P) := by ring
    _ = 0 := by rw [h,mul_zero]

-- First remove the spoke through j. On the resulting ker8 x y factor we
-- can exchange x and y, so removing the spoke through k gives ker8 y y.
-- This is 9*y^8, and multiplication by y^8 selects the x^8 term of ker8 x y.
private lemma double_spoke [Algebra ℚ B] (x y j k F : B)
    (hx : x^9 = 0) (hy : y^9 = 0) (hj : j^9 = 0) (hk : k^9 = 0)
    (h : (x-j)*(j-y)*((x-k)*(k-y)*F) = 0) :
    x^8*y^8*j*k*F = 0 := by
  have h₁ := spoke x y j _ hj hy h
  have h₂ : (y-k)*(k-y)*(ker8 x y*(j-y)*F) = 0 := by
    calc
      _ = ker8 x y*(j-y)*((x-k)*(k-y)*F) - ker8 x y*(x-y)*((j-y)*(k-y)*F) := by ring
      _ = 0 := by rw [h₁,diag8 x y hx hy,zero_mul,sub_zero]
  have h₃ := spoke y y k _ hk hy h₂
  have he : ker8 y y = 9*y^8 := by
    unfold ker8
    rw [sum_congr (rfl : range 9 = _) (g := fun _ => y^8) (by
      intro m hm; rw [← pow_add]; congr 1; have := mem_range.mp hm; omega)]
    simp
  have ht : ker8 x y * y^8 = x^8 * y^8 := by
    unfold ker8
    rw [sum_mul, sum_eq_single_of_mem 8 (by decide)]
    · simp
    · intro m hm hn
      have := mem_range.mp hm
      rw [mul_assoc, ← pow_add, show 8-m+8 = 9+(7-m) by omega, pow_add,hy]
      simp
  have hu : IsUnit (9 : B) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (9 : ℚ) ≠ 0)).map (algebraMap ℚ B)
  apply hu.mul_right_eq_zero.mp
  calc
    _ = 9 * (x^8*y^8) * (k-y)*(j-y)*F + y^9 * (9*x^8*(j+k-y)*F) := by ring
    _ = ker8 y y*(k-y)*(ker8 x y*(j-y)*F) := by rw [← ht,he,hy]; ring
    _ = 0 := h₃

end

section
variable {B : Type*} [CommRing B]

private lemma third_spoke [Algebra ℚ B] (x y i j k F : B)
    (hx : x^9 = 0) (hy : y^9 = 0) (hj : j^9 = 0) (hk : k^9 = 0)
    (h : (x-j)*(j-y)*((x-k)*(k-y)*((x-i)*(i-y)*F)) = 0) :
    x^8*y^8*i^8*j*k*F = 0 := by
  have hd := double_spoke x y j k _ hx hy hj hk h
  calc
    _ = x^9 * (y^8*i^6*j*k*(i-y)*F) + y^9 * (x^8*i^7*j*k*F) -
        i^6 * (x^8*y^8*j*k*((x-i)*(i-y)*F)) := by ring
    _ = 0 := by rw [hx,hy,hd]; ring

private lemma prod_at_top {I : Type*} (S : Finset I) (z : I → B) (x : B) (hx : x^9 = 0) :
    x^8 * ∏ u ∈ S, (x-z u) = x^8 * ∏ u ∈ S, -z u := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a S ha ih =>
    rw [prod_insert ha,prod_insert ha,← mul_assoc, mul_sub,← pow_succ,hx,zero_sub]
    rw [show -(x^8*z a) * _ = -z a * (x^8 * ∏ u ∈ S, (x-z u)) by ring,ih]
    ring

end

section
open MvPolynomial
variable {V : Type*} [Fintype V] {A R : Set V}

private noncomputable def spokes (G : SimpleGraph V) (R : Set V) (a : V) :
    MvPolynomial V ℚ := ∏ z ∈ outside G R a, (X a - X z.val)

private lemma cross_spokes (G : SimpleGraph V) (A R : Set V) :
    crossPoly G A R = ∏ a : A, spokes G R a.val := by
  classical
  unfold crossPoly Crossing
  rw [Fintype.prod_sigma]
  apply Fintype.prod_congr
  intro a
  symm
  unfold spokes
  apply prod_bij (fun z hz => (⟨z.val,z.property,(mem_filter.mp hz).2⟩ :
    {w : V // w ∈ R ∧ G.Adj a.val w}))
  · intros; exact mem_univ _
  · intro x hx y hy he; have h := congrArg Subtype.val he; exact Subtype.ext h
  · exact fun w _ => ⟨⟨w.val,w.property.1⟩,mem_filter.mpr ⟨mem_univ _,w.property.2⟩,rfl⟩
  · intros; rfl

private lemma spoke_top {B : Type*} [CommRing B] (φ : MvPolynomial V ℚ →+* B)
    (G : SimpleGraph V) (R : Set V) (a : V) (h : (outside G R a).card = 7)
    (ha : (φ (X a))^9 = 0) :
    φ (X a)^8 * φ (spokes G R a) =
      -(φ (X a)^8 * φ (rename Subtype.val (contact G R a))) := by
  unfold spokes contact
  simp only [map_prod,map_sub,rename_X]
  rw [prod_at_top (outside G R a) (fun z => φ (X z.val)) _ ha, prod_neg,h]
  ring

private lemma split_fail (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (c : V → ℕ) (hf : GraphCapFails G c) :
    crossPoly G A R * (block G A * block G R) ∈ cappedIdeal c := by
  rw [capFails_iff_coeff_zero.2.1]
  intro t ht
  by_contra hn
  exact ((split_poly hR (orient G) t).mpr hn) (hf (orient G) t ht)

private lemma split_theta (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (c : V → ℕ) (hf : GraphCapFails G c)
    (e : Fin 5 ≃ A) (H : Layout (G.induce A) e linksN0) :
    let x := fun n => (X (e n).1 : MvPolynomial V ℚ)
    let s := fun n => spokes G R (e n).1
    (x 0 - x 3)*(x 3 - x 1)*((x 0 - x 4)*(x 4 - x 1)*((x 0 - x 2)*(x 2 - x 1)*
      (s 0*s 1*s 2*s 3*s 4*block G R))) ∈ cappedIdeal c := by
  intro x s
  have hf' := split_fail G hR c hf
  rw [cross_spokes, ← e.prod_comp (fun a => spokes G R a.val)] at hf'
  have hs : ∏ n : Fin 5, spokes G R (e n).1 = s 0*s 1*s 2*s 3*s 4 := by
    simp [Fin.prod_univ_succ,s,mul_assoc]
  rw [hs] at hf'
  have hr : (s 0*s 1*s 2*s 3*s 4) *
      (rename Subtype.val (edgeProduct e linksN0) * block G R) ∈ cappedIdeal c := by
    unfold block at *
    rcases layout_sign H (orient _) with he | he
    · rwa [he] at hf'
    · rw [he,map_neg,neg_mul,mul_neg] at hf'
      exact neg_mem_iff.mp hf'
  simp only [edgeProduct,linksN0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,map_mul,map_sub,rename_X] at hr
  convert hr using 1
  unfold x
  ac_rfl

private lemma arrange_theta {B : Type*} [CommRing B] (x y i j k u v w a b r l m n : B)
    (h : x*y*i*j*k*(u*v*w*a*b*r) = 0)
    (hx : x*u = -(x*l)) (hy : y*v = -(y*m)) (hi : i*w = -(i*n)) :
    x*y*i*j*k*(a*(b*(l*m*n*r))) = 0 := by
  have he : (x*u)*(y*v)*(i*w)*j*k*a*b*r = 0 := by
    convert h using 1; ac_rfl
  rw [hx,hy,hi] at he
  simp only [neg_mul,mul_neg,neg_neg,neg_eq_zero] at he
  convert he using 1; ac_rfl

set_option maxHeartbeats 500000 in
private lemma theta_shift (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (c : V → ℕ) (hf : GraphCapFails G c) (e : Fin 5 ≃ A) (H : Layout (G.induce A) e linksN0)
    (hc : ∀ n, c (e n).val = 8) (hs : ∀ n, (outside G R (e n).val).card = 7) :
    let t := fun n => (X (e n).1 : MvPolynomial V ℚ)
    let p := fun n => contact G R (e n).1
    let s := fun n => spokes G R (e n).1
    (t 0 ^ 8 * t 1 ^ 8 * t 2 ^ 8 * t 3 * t 4) * (s 3 * (s 4 *
      rename Subtype.val (p 0 * p 1 * p 2 * graphPolynomial (G.induce R) (orient _)))) ∈
        cappedIdeal c := by
  intro t p s
  let φ := Ideal.Quotient.mk (cappedIdeal c)
  let x := fun n => φ (t n)
  have h₉ (n) : x n ^ 9 = 0 := by
    unfold x
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    exact ⟨(e n).1,by simp [hc,t]⟩
  have h₀ := Ideal.Quotient.eq_zero_iff_mem.mpr (split_theta G hR c hf e H)
  change φ _ = 0 at h₀
  simp only [map_mul,map_sub] at h₀
  have hd := third_spoke (x 0) (x 1) (x 2) (x 3) (x 4) _
    (h₉ 0) (h₉ 1) (h₉ 3) (h₉ 4) h₀
  let q := fun n => φ (rename Subtype.val (p n))
  have ht (n) : x n ^ 8 * φ (s n) = -(x n ^ 8 * q n) :=
    spoke_top φ G R (e n).val (hs n) (h₉ n)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ _ = 0
  simp only [map_mul,map_pow]
  exact arrange_theta _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd (ht 0) (ht 1) (ht 2)

end

section
open MvPolynomial
variable {V : Type*} {R : Set V}

-- Extracting the top exponent at a remaining unit forces each exterior edge.
private lemma top_coeff (S : Finset R) (a : V) (ha : a ∉ R)
    (P : MvPolynomial V ℚ) (hp : ∀ t : V →₀ ℕ, t a ≠ 0 → P.coeff t = 0)
    (t : V →₀ ℕ) (ht : S.card ≤ t a) :
    ((∏ z ∈ S, (X a - X z.val)) * P).coeff t =
      P.coeff (t - Finsupp.single a S.card) := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => simp
  | @insert z S hz ih =>
    have hn : z.val ≠ a := fun h => ha (h ▸ z.property)
    rw [card_insert_of_notMem hz] at ht
    rw [prod_insert hz, mul_assoc,sub_mul,AddMonoidAlgebra.coeff_sub_apply,
        coeff_X_mul',coeff_X_mul', ite_eq_left (by rw [Finsupp.mem_support_iff]; omega),
        ih _ (by simp; omega), card_insert_of_notMem hz, tsub_tsub,
        add_comm (Finsupp.single a 1), ← Finsupp.single_add]
    split
    · rw [ih _ (by simp [hn.symm]; omega),
        hp (t - Finsupp.single z.val 1 - Finsupp.single a S.card)
          (by simp [hn.symm]; omega),sub_zero]
    · rw [sub_zero]

private lemma free_coeff (S : Finset R) (a b : V) (ha : a ∉ R) (hab : a ≠ b)
    (P : MvPolynomial V ℚ) (hp : ∀ t : V →₀ ℕ, t a ≠ 0 → P.coeff t = 0)
    (t : V →₀ ℕ) (ht : t a ≠ 0) :
    ((∏ z ∈ S, (X b - X z.val)) * P).coeff t = 0 := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => simpa using hp t ht
  | @insert z S hz ih =>
    have hn : z.val ≠ a := fun h => ha (h ▸ z.property)
    rw [prod_insert hz, mul_assoc,sub_mul,AddMonoidAlgebra.coeff_sub_apply,
        coeff_X_mul',coeff_X_mul',
        ih (t - Finsupp.single b 1) (by simpa [Finsupp.single_apply,hab,hab.symm] using ht),
        ih (t - Finsupp.single z.val 1) (by simpa [Finsupp.single_apply,hn,hn.symm] using ht)]
    simp

private lemma rename_free (a : V) (ha : a ∉ R) (P : MvPolynomial R ℚ)
    (t : V →₀ ℕ) (ht : t a ≠ 0) : (rename Subtype.val P).coeff t = 0 := by
  by_contra h
  obtain ⟨u,hu,_⟩ := coeff_rename_ne_zero _ _ _ h
  change liftRow u = t at hu
  subst t
  exact ht (lift_out u ha)

end

section
open MvPolynomial
variable {V : Type*} [Fintype V] {A R : Set V}

private lemma collect_theta (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (c : V → ℕ) (e : Fin 5 ≃ A)
    (hc : ∀ n, c (e n).val = 8) (hs : ∀ n, (outside G R (e n).val).card = 7)
    (P : MvPolynomial R ℚ)
    (hf : let t := fun n => (X (e n).1 : MvPolynomial V ℚ)
          let s := fun n => spokes G R (e n).1
          (t 0 ^ 8 * t 1 ^ 8 * t 2 ^ 8 * t 3 * t 4) * (s 3 * (s 4 *
            rename Subtype.val P)) ∈ cappedIdeal c) :
    P ∈ cappedIdeal (fun z => c z.val) := by
  classical
  let a (n : Fin 5) := (e n).val
  have ho (n) : a n ∉ R := fun h => (hR _).mp h (e n).property
  have he (m n) : a m = a n ↔ m = n :=
    (Subtype.val_injective.comp e.injective).eq_iff
  let u := Finsupp.single (a 0) 8 + Finsupp.single (a 1) 8 + Finsupp.single (a 2) 8 +
    Finsupp.single (a 3) 1 + Finsupp.single (a 4) (1 : ℕ)
  let S (n) := outside G R (a n)
  have hm : (monomial u 1 : MvPolynomial V ℚ) * (spokes G R (a 3) * (spokes G R (a 4) *
      rename Subtype.val P)) ∈ cappedIdeal c := by
    dsimp only at hf
    simp only [X_pow_eq_monomial] at hf
    simp only [X,monomial_mul_monomial,one_mul] at hf
    exact hf
  rw [capFails_iff_coeff_zero.2.1] at hm ⊢
  intro α hα
  let w (n) := Finsupp.single (a n) (7 : ℕ)
  let β := w 4 + liftRow α
  let γ := w 3 + β
  have h₃ : γ (a 3) = 7 := by simp [γ,β,w,he,lift_out α (ho 3)]
  have h₄ : β (a 4) = 7 := by simp [β,w,lift_out α (ho 4)]
  have ht := hm (u + γ) (by
    intro v
    by_cases hv : v ∈ A
    · obtain ⟨n,hn⟩ := e.surjective ⟨v,hv⟩
      have en : a n = v := congrArg Subtype.val hn
      rw [← en,show c (a n) = 8 from hc n]
      simp only [u,γ,β,w,add_apply,lift_out α (ho n),Finsupp.single_apply,he]
      fin_cases n <;> decide
    · let z : R := ⟨v,(hR _).mpr hv⟩
      have hz (n) : a n ≠ v := fun h => ho n (h.symm ▸ z.property)
      have hl : liftRow α v = α z := lift_in α z
      simpa [u,γ,β,w,Finsupp.single_apply,hz,hl, Ne.symm (hz _)] using
        (show α z ≤ c v from hα z))
  have hjk : a 3 ≠ a 4 := mt (he _ _).mp (by decide)
  have hp := free_coeff (S 4) _ _ (ho 3) hjk _ (rename_free _ (ho 3) P)
  rw [coeff_monomial_mul,one_mul] at ht
  unfold spokes at ht
  rw [top_coeff (S 3) _ (ho 3) _ hp γ (by rw [h₃]; exact (hs 3).le),
      show (S 3).card = 7 from hs 3,show γ - Finsupp.single (a 3) 7 = β from
        add_tsub_cancel_left _ _,top_coeff (S 4) _ (ho 4) _ (rename_free _ (ho 4) P) β
          (by rw [h₄]; exact (hs 4).le),
      show (S 4).card = 7 from hs 4,show β - Finsupp.single (a 4) 7 = liftRow α from
        add_tsub_cancel_left _ _] at ht
  unfold liftRow at ht
  rwa [coeff_rename_mapDomain _ Subtype.val_injective] at ht

end

private lemma theta_fail {V : Type*} [Fintype V] {A R : Set V}
    (G : SimpleGraph V) (hR : ∀ v, v ∈ R ↔ v ∉ A)
    (fr : Fintype R) (c : V → ℕ) (hf : GraphCapFails G c)
    (e : Fin 5 ≃ A) (H : Layout (G.induce A) e linksN0)
    (hc : ∀ n, c (e n).val = 8) (hs : ∀ n, (outside G R (e n).val).card = 7) :
    contact G R (e 0).val * contact G R (e 1).val * contact G R (e 2).val *
      @graphPolynomial _ fr (G.induce R) (orient _) ∈ cappedIdeal (fun z => c z.val) := by
  have er : fr = setFinite R := Subsingleton.elim _ _
  subst fr
  exact collect_theta G hR c e hc hs _ (theta_shift G hR c hf e H hc hs)

-- For three even paths, all five local caps equal eight. The kernel identity
-- saturates the two doubles and one unit. Extracting the other two top
-- exponents then contradicts survival after charging the saturated vertices.
private lemma three_even_paths {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} {U : Finset M.Vert} {e : Fin 5 ≃ ↥U}
    (H : Layout (M.Y.induce (U : Set M.Vert)) e linksN0)
    (h : ∀ i, M.demand (e i).1 + 1 = incidence linksN0 i) : False := by
  classical
  have hz : ∀ i, spike linksN0 i ≠ 0 := by decide +kernel
  have hl (i) := layout_clique H h (by decide) i (hz i)
  have hcard := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  apply three_survive M U hcard.le (e 0) (e 1) (e 2)
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (hl 0).1 (hl 1).1 (hl 2).1 ((H.edges 0 2).mpr (by decide))
    ((H.edges 1 2).mpr (by decide)) _ (orient _)
  · exact theta_fail M.Y (A := (U : Set M.Vert)) (R := (U : Set M.Vert)ᶜ)
      (fun _ => Iff.rfl) inferInstance M.cap M.fails_loaded_caps e H
      (fun i => by simp [LoadedMinFailure.cap,(hl i).1])
      (fun i => (clique_outside (M := M) (e i) (hl i).2).1)
  · intro _ _ i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [ne_eq, e.injective.eq_iff]
    have he : ∀ i j : Fin 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → j ≠ 0 → j ≠ 1 → j ≠ 2 →
        ¬linked linksN0 i j := by decide +kernel
    exact fun a b c d f g haj => he i j a b c d f g ((H.edges i j).mp haj)

/-- **Lemma: At Most Two Unit-Component or
    Direct Connections Between Any Pair of Doubles.** -/
theorem double_pair_unit_connections_le_two {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (v w : M.Vert)
    (hv : M.IsDoubleVert v) (hw : M.IsDoubleVert w) (hvw : v ≠ w) :
    let unitSub := M.Y.induce (M.units : Set M.Vert)
    let touchBoth : Set unitSub.ConnectedComponent :=
      { C | (∃ x : { u : M.Vert // u ∈ M.units }, unitSub.connectedComponentMk x = C ∧ M.Y.Adj v x.1) ∧
            (∃ y : { u : M.Vert // u ∈ M.units }, unitSub.connectedComponentMk y = C ∧ M.Y.Adj w y.1) }
    (by classical exact if M.Y.Adj v w then 1 else 0) + Nat.card touchBoth ≤ 2 := by
  classical
  intro G B
  by_contra! h
  by_cases ha : M.Y.Adj v w
  · obtain ⟨P⟩ := extract_paths M v w hv hw 2 (by
      change 2 ≤ Nat.card B
      rw [ite_eq_left ha] at h
      omega)
    have hodd : ∃ i, P.l i ≠ P.r i := by
      by_contra! he
      obtain ⟨hn, hna⟩ := P.separate 0 1 (by decide) (P.l 0) (by simp) (P.l 1) (by simp)
      have had (i : Fin 2) : M.Y.Adj (P.l i) v ∧ M.Y.Adj (P.l i) w :=
        ⟨(P.left i).symm, by rw [he i]; exact (P.right i).symm⟩
      have hlt := common_double_clique_lt_demand_sum M (P.l 0) (P.l 1) hn hna {v,w}
        (by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨hv, (had 0).1, (had 1).1⟩
          · exact ⟨hw, (had 0).2, (had 1).2⟩)
        (by
          rw [coe_insert, coe_singleton, isClique_insert]
          exact ⟨isClique_singleton _, fun z hz _ => by
            rw [Set.mem_singleton_iff.mp hz]; exact ha⟩)
      have heq (i : Fin 2) : M.demand (P.l i) = 1 := P.ul i
      rw [card_pair hvw, heq, heq] at hlt
      omega
    obtain ⟨Q,o,ho,hs⟩ : ∃ Q : UnitPaths M v w 2, ∃ o : Fin 2 → Bool,
        (∀ i, Q.l i ≠ Q.r i ↔ o i = true) ∧
        (o = ![false,true] ∨ o = ![true,true]) := by
      let t (i : Fin 2) := decide (P.l i ≠ P.r i)
      have hr : ∀ b : Fin 2 → Bool, (∃ i, b i = true) →
          ∃ g : Fin 2 → Fin 2, (∀ i j, g i = g j → i = j) ∧
          (b ∘ g = ![false,true] ∨ b ∘ g = ![true,true]) := by decide +kernel
      obtain ⟨g,hg,h⟩ := hr t (by simpa [t] using hodd)
      exact ⟨P.reindex g hg,t ∘ g,by simp [UnitPaths.reindex,t],h⟩
    rcases hs with rfl | rfl
    · obtain ⟨U,e,H,hD⟩ := patchD2 Q hv hw hvw ha ho
      exact two_odd_paths H hD (by decide) 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · obtain ⟨U,e,H,hD⟩ := patchD3 Q hv hw hvw ha ho
      exact layout_odd H hD (by decide) 2 3 oddD3
        (by have := hD 2; rw [show incidence linksD3 2 = 2 by decide] at this
            unfold LoadedMinFailure.IsUnitVert; omega)
        (by have := hD 3; rw [show incidence linksD3 3 = 2 by decide] at this
            unfold LoadedMinFailure.IsUnitVert; omega)
        (by decide)
  · obtain ⟨P⟩ := extract_paths M v w hv hw 3 (by
      change 3 ≤ Nat.card B
      rw [ite_eq_right ha] at h
      omega)
    obtain ⟨Q,o,ho,hs⟩ := order_paths3 P
    rcases hs with rfl | rfl | rfl | rfl
    · obtain ⟨U,e,H,hD⟩ := patchN0 Q hv hw hvw ha ho
      exact three_even_paths H hD
    · obtain ⟨U,e,H,hD⟩ := patchN1 Q hv hw hvw ha ho
      exact layout_odd H hD (by decide) 2 3 oddN1
        (by have := hD 2; rw [show incidence linksN1 2 = 2 by decide] at this
            unfold LoadedMinFailure.IsUnitVert; omega)
        (by have := hD 3; rw [show incidence linksN1 3 = 2 by decide] at this
            unfold LoadedMinFailure.IsUnitVert; omega)
        (by decide)
    · obtain ⟨U,e,H,hD⟩ := patchN2 Q hv hw hvw ha ho
      exact two_odd_paths H hD (by decide) 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · obtain ⟨U,e,H,hD⟩ := patchN3 Q hv hw hvw ha ho
      exact layout_odd H hD (by decide) 2 3 oddN3
        (by have := hD 2; rw [show incidence linksN3 2 = 2 by decide] at this
            unfold LoadedMinFailure.IsUnitVert; omega)
        (by have := hD 3; rw [show incidence linksN3 3 = 2 by decide] at this
            unfold LoadedMinFailure.IsUnitVert; omega)
        (by decide)

end EarthMoon
