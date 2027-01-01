import EarthMoon.Regions.Base
import EarthMoon.Planar.NoBiplanarK9
import EarthMoon.Polynomial.Merging
import EarthMoon.Polynomial.Master
import EarthMoon.Local.ExcessTwelveThirteen
import EarthMoon.Local.DoubleLinks
import EarthMoon.Local.LowTwoMarkAndPath

/-!
# Reservation Helpers and Anticomplete Unit-Edge Exclusions

Main declarations:
- `EarthMoon.charged_edge_and_unit_neighborhood_bounds`
- `EarthMoon.unloaded_four_double_path_contacts`
- `EarthMoon.preliminary_reservation_triple_privacy`
- `EarthMoon.no_two_anticomplete_unit_edges_at_double`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

open Finset
namespace Reservation

-- Local versions of the induced restriction and polynomial slice arguments
-- from ExcessTwelveThirteen, with arbitrary starting charges.
namespace SliceTools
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
    ∃ W ⊆ T, (∀ i ∈ W, 11 ≤ degIn R.F W i + p i) ∧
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
  refine ⟨W,hwt,?_,?_⟩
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
  obtain ⟨W,hw,_,Z,hz,hbad⟩ := witness R hf (fun i hi => ⟨(hq i hi).trans (by decide),le_rfl⟩)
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
private lemma omit_pair {R : Type*} [CommRing R] (x y : R) (P : R[X]) (n : ℕ)
    (hx : x ^ n = 0) (hy : y ^ n = 0) (hd : C (x - y) ∣ P)
    (h : X ^ (n+1) ∣ (X - C y) * ((X - C x) * P)) : P.coeff 0 = 0 := by
  rw [recur₂ x y P n h,hx,zero_mul,zero_add]
  have hd' : C (x-y) ∣ (X - C x) * P := dvd_mul_of_dvd_right hd _
  obtain ⟨Q,hQ⟩ := hd'
  rw [hQ,coeff_C_mul,← mul_assoc,kernel,geom_sum₂_mul,hx,hy,sub_self,zero_mul]

open Polynomial in
private lemma omit_clique {R : Type*} [CommRing R] (J : SimpleGraph B)
    (ω : EdgeOrientation J) (z : B → R) (K : Finset B) (n : ℕ) (P : R[X])
    (hK : K.card ≤ 2) (hc : J.IsClique (K : Set B))
    (hz : ∀ i ∈ K, z i ^ n = 0)
    (h : X ^ (n+1) ∣ (∏ i ∈ K, (X - C (z i))) * (P * C (gval ω z))) :
    (P * C (gval ω z)).coeff 0 = 0 := by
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
  change X ^ (a u + 1) ∣ (∏ i ∈ N, (X - C (z i))) * C (gval ω z) at hv
  let P := ∏ i ∈ N \ K, (X - C (z i))
  rw [← prod_sdiff sub,mul_assoc] at hv
  have hh := omit_clique (G.induce W) ω z K (a u) P hK hc (by
    intro i hi
    have hz : z i ^ (a i.val + 1) = 0 := by
      unfold z
      rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i,rfl⟩
    exact pow_eq_zero_of_le (hk i hi).2 hz) (dvd_trans hv (dvd_of_eq (mul_left_comm _ _ _)))
  have hn := residue_nonzero (G.induce W) (fun i => a i.val) b (N \ K)
    (by intro i; simpa [N] using hb i) (survives_of_not_fails h) ω
  rw [coeff_mul_C,← constantCoeff_apply] at hh
  simp only [P,_root_.map_prod,_root_.map_sub,show constantCoeff (X : (MvPolynomial W ℚ ⧸ I)[X]) = 0 by simp [constantCoeff_apply],
    show ∀ i : W, constantCoeff (C (z i)) = z i by simp [constantCoeff_apply],zero_sub] at hh
  apply hn
  exact prod_sign_zero (N \ K) z _ hh

end Slice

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
  have hmul := annihilate G a u hu B (by simp [B]) hf ω x y hxy hr hs
  exact detect_pair (fun i : B => a i.val) _ x y hxy t ht
    (hz x (mem_insert_self ..)) (hz y (mem_insert_of_mem (mem_singleton_self _))) hn
    (a u) hsum (by convert! hmul using 1)

private theorem twoDeg {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) {r s : A}
    (h : r ≠ s) (x : A) :
    degIn G {r,s} x = (if G.Adj r x then 1 else 0) + (if G.Adj s x then 1 else 0) := by
  have hh : degIn G {r,s} x = ∑ z ∈ ({r,s} : Finset A), if G.Adj x z then 1 else 0 := by rw [degIn_card,card_filter]
  rw [hh, sum_insert (by simp [h]), sum_singleton, adj_comm (u := x) (v := r), adj_comm (u := x) (v := s)]

end SliceTools

-- Keep every restriction on the original vertex type, as in LeafAndPath.
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma bipY : IsBiplanar M.Y :=
  isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.1 D _ M.isBiplanar_D

private lemma cliqueBound (S : Finset M.Vert) (h : M.Y.IsClique (S : Set M.Vert)) :
    S.card ≤ 8 :=
  not_isBiplanar_completeGraph_nine.2.2 M.Y (bipY M) S h

private lemma sizeY : 9 ≤ M.verts.card :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1

private lemma loadBound (v : M.Vert) : M.load v ≤ 5 :=
  (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).2.2

private lemma sizeUniv : (univ : Finset M.Vert).card = M.verts.card := by
  rw [card_univ, Fintype.card_coe]

private noncomputable abbrev neigh (S : Finset M.Vert) (u : M.Vert) := S.filter (M.Y.Adj u)

private lemma degSub (S : Finset M.Vert) (v : {u // u ∈ S}) :
    deg (M.Y.induce (S : Set M.Vert)) v = (neigh M S v.val).card := by
  classical
  rw [deg, show (neigh M S v.val).card = Nat.card ↥(neigh M S v.val) by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
  exact Nat.card_congr
    ⟨fun w => ⟨w.1.1, mem_filter.mpr ⟨w.1.2,w.2⟩⟩,
     fun w => ⟨⟨w.val,(mem_filter.mp w.2).1⟩,(mem_filter.mp w.2).2⟩,
     fun _ => rfl, fun _ => rfl⟩

private lemma degAll (u : M.Vert) : deg M.Y u = (neigh M univ u).card := by
  classical
  simp [deg, neigh, Nat.card_eq_fintype_card, neighborSet, Fintype.card_subtype]

private lemma neighInsert (S : Finset M.Vert) (u v : M.Vert) (h : v ∉ S) :
    (neigh M (insert v S) u).card =
      (neigh M S u).card + (if M.Y.Adj v u then 1 else 0) := by
  classical
  by_cases e : M.Y.Adj v u
  · simp [neigh, filter_insert, e, e.symm, h]
  · simp [neigh, filter_insert, e, show ¬ M.Y.Adj u v from mt Adj.symm e]

end

/-! ### Transport between induced graphs

All deletion sets below use vertices of the original loaded graph. The isomorphisms
identify an iterated induced graph with the graph on its surviving vertices. -/

open MvPolynomial

private noncomputable def anyOrient {V : Type*} (G : SimpleGraph V) : EdgeOrientation G := by
  have h (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x,y),he⟩,rfl⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

section
variable {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph A} {J : SimpleGraph B}

private lemma polyIso (f : G ≃g J) (ω : EdgeOrientation G) :
    ∃ ω' : EdgeOrientation J, graphPolynomial J ω' = rename f (graphPolynomial G ω) := by
  let o : EdgeOrientation J := {
    chooseDart := fun e => SimpleGraph.Hom.mapDart f (ω.chooseDart (f.mapEdgeSet.symm e))
    edge_eq := by
      intro e
      change Sym2.map f (ω.chooseDart (f.mapEdgeSet.symm e)).edge = _
      rw [ω.edge_eq]
      exact congrArg Subtype.val (f.mapEdgeSet.apply_symm_apply e) }
  refine ⟨o, ?_⟩
  unfold graphPolynomial
  rw [map_prod, ← Equiv.prod_comp f.mapEdgeSet]
  refine prod_congr rfl fun e _ => ?_
  simp only [o, Equiv.symm_apply_apply, map_sub,rename_X]
  rfl

private lemma failIso (f : G ≃g J) (a : A → ℕ) (b : B → ℕ)
    (he : ∀ u, a u = b (f u)) (hf : GraphCapFails G a) : GraphCapFails J b := by
  intro ω t ht
  obtain ⟨o,ho⟩ := polyIso f.symm ω
  have h := hf o (t.mapDomain f.symm) (by
    intro u
    obtain ⟨v,rfl⟩ := f.symm.surjective u
    rw [Finsupp.mapDomain_apply_of_injective f.symm.injective, he, f.apply_symm_apply]
    exact ht _)
  rwa [ho,coeff_rename_mapDomain f.symm f.symm.injective] at h

private lemma survives_of_not_fail (a : A → ℕ) (hf : ¬ GraphCapFails G a) :
    GraphCapSurvivesInt G (fun u => a u) := by
  unfold GraphCapFails CapFails at hf
  push Not at hf
  obtain ⟨o,t,ht,h⟩ := hf
  refine ⟨fun _ => by simp, fun ω => ⟨t, fun u => Int.ofNat_le.mpr (ht u), ?_⟩⟩
  obtain ⟨ε,he,hw⟩ := capFails_iff_coeff_zero.1 G o ω
  rw [hw]
  rcases he with rfl|rfl <;> simp [h]
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

/-! ### Charges, demands and the complementary potential identity

The function `over` measures excess with inherited charges. The function `pot` measures
potential with inherited demands. Deleting a vertex and applying `boost` preserves
demands at the surviving vertices. -/

private abbrev subG (S : Finset M.Vert) := M.Y.induce (S : Set M.Vert)

private def failsOn (S : Finset M.Vert) (q : M.Vert → ℕ) :=
  GraphCapFails (subG M S) (fun v => 10 - q v.1)

private noncomputable def over (q : M.Vert → ℕ) (S : Finset M.Vert) : ℤ :=
  (inducedEdges M.Y S : ℤ) + (∑ v ∈ S, (q v : ℤ)) - 6 * (S.card : ℤ)

private noncomputable def pot (d : M.Vert → ℤ) (S : Finset M.Vert) : ℤ :=
  4 * (S.card : ℤ) + (∑ v ∈ S, d v) - (inducedEdges M.Y S : ℤ)

private noncomputable def dem (S : Finset M.Vert) (q : M.Vert → ℕ) (v : M.Vert) : ℤ :=
  ((neigh M S v).card : ℤ) + q v - 10

private noncomputable def boost (q : M.Vert → ℕ) (r : M.Vert) (v : M.Vert) : ℕ :=
  q v + (if M.Y.Adj r v then 1 else 0)

private noncomputable def flatIso {A : Type*} (G : SimpleGraph A) (S : Finset M.Vert)
    (f : A → M.Vert) (hi : Function.Injective f)
    (ha : ∀ u v, G.Adj u v ↔ M.Y.Adj (f u) (f v))
    (hh : ∀ v, v ∈ S ↔ ∃ a, f a = v) : G ≃g subG M S :=
  { Equiv.ofBijective (fun a => (⟨f a,(hh _).mpr ⟨a,rfl⟩⟩ : (S : Set M.Vert)))
      ⟨fun _ _ h => hi (congrArg Subtype.val h), fun v => by
        obtain ⟨a,ha⟩ := (hh v.val).mp v.property
        exact ⟨a, Subtype.ext ha⟩⟩ with
    map_rel_iff' := (ha _ _).symm }

private noncomputable def flatSub (S : Finset M.Vert) (W : Set (S : Set M.Vert))
    (T : Finset M.Vert)
    (h : ∀ v, v ∈ T ↔ ∃ a : (S : Set M.Vert), a ∈ W ∧ a.val = v) :
    (subG M S).induce W ≃g subG M T :=
  flatIso M _ T (fun a => a.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    (fun _ _ => Iff.rfl) (fun v => (h v).trans (by simp))

private lemma edgeInsert (S : Finset M.Vert) (r : M.Vert) (hr : r ∉ S) :
    inducedEdges M.Y (insert r S) = inducedEdges M.Y S + (neigh M S r).card := by
  classical
  let T := insert r S
  let a : (T : Set M.Vert) := ⟨r,mem_insert_self _ _⟩
  let e := flatSub M T {a}ᶜ S (by
    intro v
    constructor
    · exact fun hv => ⟨⟨v,mem_insert_of_mem hv⟩,fun h => hr ((show v = r from congrArg Subtype.val
        (show (⟨v,_⟩ : (T : Set M.Vert)) = a from h)) ▸ hv),rfl⟩
    · rintro ⟨⟨w,hw⟩,hne,rfl⟩
      exact (mem_insert.mp hw).resolve_left fun h => hne (Subtype.ext h))
  have h := e.card_edgeFinset_eq
  rw [card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet] at h
  have he : (subG M T).degree a = (neigh M S r).card := by
    have hd := degSub M T a
    rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hd
    rw [hd]
    change (neigh M (insert r S) r).card = _
    rw [neighInsert _ _ _ _ hr]
    simp
  have hl := (subG M T).degree_le_card_edgeFinset a
  rw [he] at hl h
  have eq (X : Finset M.Vert) : inducedEdges M.Y X = (subG M X).edgeFinset.card := by
    rw [inducedEdges, Nat.card_eq_fintype_card,edgeFinset_card]
  rw [eq,eq]
  change (subG M T).edgeFinset.card = _
  omega

private lemma overInsert (q : M.Vert → ℕ) (S : Finset M.Vert) (r : M.Vert) (hr : r ∉ S) :
    over M q (insert r S) = over M (boost M q r) S + q r - 6 := by
  classical
  unfold over boost
  rw [edgeInsert _ _ _ hr, sum_insert hr, card_insert_of_notMem hr, neigh, card_filter]
  simp only [Nat.cast_add, Nat.cast_sum, sum_add_distrib, Nat.cast_one]
  omega

private lemma emptyEdges : inducedEdges M.Y ∅ = 0 := by
  classical
  rw [inducedEdges,Nat.card_eq_fintype_card,← edgeFinset_card]
  have := (subG M ∅).card_edgeFinset_le_card_choose_two
  simpa using this

private lemma potComplement (q : M.Vert → ℕ) (S A : Finset M.Vert) (ha : A ⊆ S) :
    pot M (dem M S q) A = over M q S - over M q (S \ A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [pot,emptyEdges M]
  | @insert a A ha' ih =>
    obtain ⟨has,hs⟩ := insert_subset_iff.mp ha
    specialize ih hs
    let B := S \ insert a A
    have hn : a ∉ B := by simp [B]
    have hB : S \ A = insert a B := by
      ext v
      by_cases h : v = a <;> simp [B,h,has,ha']
    have hd : (neigh M S a).card = (neigh M A a).card + (neigh M B a).card := by
      have e : neigh M S a = neigh M A a ∪ neigh M B a := by
        ext v
        simp only [neigh,mem_filter,mem_union,B,mem_sdiff,mem_insert]
        by_cases h : v ∈ A
        · simp [h,hs h]
        by_cases e : v = a <;> simp [h,e]
      rw [e,card_union_of_disjoint]
      exact disjoint_left.mpr fun v hv hv' =>
        (mem_sdiff.mp (mem_filter.mp hv').1).2 (mem_insert_of_mem (mem_filter.mp hv).1)
    rw [hB] at ih
    have he : over M q (insert a B) = over M q B + (neigh M B a).card + q a - 6 := by
      unfold over
      rw [edgeInsert _ _ _ hn, sum_insert hn, card_insert_of_notMem hn]
      push_cast
      omega
    unfold pot at *
    rw [sum_insert ha',card_insert_of_notMem ha',edgeInsert _ _ _ ha']
    unfold dem at *
    change _ = _ - over M q B
    omega

private lemma potFull (q : M.Vert → ℕ) (S : Finset M.Vert) :
    pot M (dem M S q) S = over M q S := by
  rw [potComplement _ _ _ _ Subset.rfl, sdiff_self]
  simp [over,emptyEdges M]

private lemma demDegree (q : M.Vert → ℕ) (S : Finset M.Vert) (v : (S : Set M.Vert)) :
    (deg (subG M S) v : ℤ) + q v.val - 10 = dem M S q v.val := by
  rw [subG,degSub]; rfl

private lemma demMono (q : M.Vert → ℕ) {S T : Finset M.Vert} (h : S ⊆ T) (v : M.Vert) :
    dem M S q v ≤ dem M T q v := by
  have hc : (neigh M S v).card ≤ (neigh M T v).card := card_le_card (filter_subset_filter _ h)
  unfold dem
  omega

private lemma degLoss (q : M.Vert → ℕ) (S : Finset M.Vert)
    (hd : ∀ v ∈ S, dem M S q v ≤ (deg D v.val : ℤ) - 10) (v : (S : Set M.Vert)) :
    q v.val + deg (subG M S) v ≤ deg D v.val.val := by
  have hh := hd v.val v.property
  rw [← demDegree M q S v] at hh
  have h : M.load v.val + deg M.Y v.val ≤ deg D v.val.val := M.load_le_deg_loss _
  omega

private lemma floorR (R : ProperChargedRestriction M) (q : M.Vert → ℕ)
    (eq : ∀ v : R.FVert, R.charge v = q v.val) (A : Finset M.Vert) (ha : A ⊆ R.fVerts) :
    (A.card = 2 → 9 ≤ pot M (dem M R.fVerts q) A) ∧
    (3 ≤ A.card → 12 ≤ pot M (dem M R.fVerts q) A) := by
  classical
  let W : Finset R.FVert := univ.filter fun v => v.val ∈ A
  let e := flatSub M R.fVerts W A (by
    intro v
    constructor
    · exact fun h => ⟨⟨v,ha h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · rintro ⟨a,hw,rfl⟩; exact (mem_filter.mp hw).2)
  have hc : W.card = A.card := by
    simpa using Fintype.card_congr e.toEquiv
  have he : inducedEdges R.F W = inducedEdges M.Y A := Nat.card_congr e.mapEdgeSet
  have hs : ∑ v ∈ W, R.cDemand v = ∑ v ∈ A, dem M R.fVerts q v := by
    refine sum_bij' (fun v _ => v.val) (fun v hv => ⟨v,ha hv⟩)
      (fun v hv => (mem_filter.mp hv).2) (fun v hv => mem_filter.mpr ⟨mem_univ _,hv⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro v _
    unfold ProperChargedRestriction.cDemand
    rw [eq]
    exact demDegree M q _ v
  have hp : R.piPot W = pot M (dem M R.fVerts q) A := by
    unfold ProperChargedRestriction.piPot pot
    rw [he,hc,hs]

  have h := SliceTools.lower R W
  rw [hp,hc] at h
  exact ⟨fun h2 => h.2.1 (by omega),h.2.2.1⟩
private def NoPay (S : Finset M.Vert) (d : M.Vert → ℤ) :=
  ∀ A : Finset ↥S, ¬ PaysDemands (subG M S) A (fun v => d v.val)

private lemma noPaySub {S T : Finset M.Vert} {d : M.Vert → ℤ}
    (hn : NoPay M S d) (ht : T ⊆ S) : NoPay M T d := by
  classical
  let f : ↥T ↪ ↥S := ⟨fun u => ⟨u.1,ht u.2⟩,fun _ _ h => Subtype.ext (congrArg (fun a : ↥S => a.val) h)⟩
  intro A hp
  apply hn (A.map f)
  refine ⟨hp.1.map,fun ω => ?_⟩
  let e : ((subG M T).induce (A : Set ↥T)) ≃g
      ((subG M S).induce (A.map f : Set ↥S)) :=
    { Equiv.ofBijective (fun a => (⟨f a.1, mem_map.mpr ⟨_,a.2,rfl⟩⟩ : ↥(A.map f)))
        ⟨fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)), fun a => by
          obtain ⟨b,hb,he⟩ := mem_map.mp a.property
          exact ⟨⟨b,hb⟩,Subtype.ext he⟩⟩ with
      map_rel_iff' := Iff.rfl }
  obtain ⟨o,ho⟩ := polyIso e.symm ω
  obtain ⟨t,h,ht'⟩ := hp.2 o
  refine ⟨t.mapDomain e,?_,?_⟩
  · erw [ho] at h
    have he : rename e (rename e.symm (graphPolynomial _ ω)) = graphPolynomial _ ω := by
      rw [rename_rename,show (⇑e ∘ ⇑e.symm) = id by funext x; exact e.apply_symm_apply x,rename_id]; rfl
    erw [← he,coeff_rename_mapDomain _ e.injective]
    exact h
  · intro a
    obtain ⟨b,rfl⟩ := e.surjective a
    rw [Finsupp.mapDomain_apply_of_injective e.injective]
    exact ht' b

/-- A charged restriction with both charge and demand functions on the ambient vertices.
Only their values on `S` enter the hypotheses. -/
-- A patch records charges on a proper vertex set. Its demand function lives
-- on the ambient vertex type, so restriction can preserve it unchanged.
private structure Patch (S : Finset M.Vert) (q : M.Vert → ℕ) (d : M.Vert → ℤ) : Prop where
  small : S.card < M.verts.card
  cap : ∀ v ∈ S, q v ≤ 10
  bound : ∀ v ∈ S, d v ≤ (deg D v.val : ℤ) - 10
  pos : ∀ v ∈ S, 1 ≤ d v
  eq : ∀ v ∈ S, dem M S q v = d v
  np : NoPay M S d

variable {M} {S : Finset M.Vert} {q : M.Vert → ℕ} {d : M.Vert → ℤ}

private noncomputable def Patch.restrict (p : Patch M S q d) : ProperChargedRestriction M where
  fVerts := S
  proper := p.small
  charge := fun v => q v.1
  charge_le_ten := fun v => p.cap _ v.2
  charge_le_deg_loss := degLoss M q S (fun v h => (p.eq v h).le.trans (p.bound v h))
  pos_demands := fun v => by
    change 1 ≤ (deg (subG M S) v : ℤ) + q v.val - 10
    rw [demDegree, p.eq _ v.2]
    exact p.pos _ v.2
  nonpaying := by
    have he : (fun v : ↥S => (deg (subG M S) v : ℤ) + q v.val - 10) =
        (fun v => d v.val) := funext fun v => (demDegree M q S v).trans (p.eq _ v.2)
    exact he.symm ▸ (show ∀ U : Finset ↥S, ¬ PaysDemands (subG M S) U (fun v => d v.val)
      from p.np)

-- A minimal failing subset is nonpaying. Its positive demands and charge ceiling
-- give at least three vertices, so the potential floor applies to the whole subset.
private lemma extractPatch (M : LoadedMinFailure D) (S : Finset M.Vert) (q : M.Vert → ℕ)
    (hs : S.card < M.verts.card) (hq : ∀ v ∈ S, q v ≤ 10 ∧ (1 ≤ dem M S q v → q v ≤ 9))
    (hd : ∀ v ∈ S, dem M S q v ≤ (deg D v.val : ℤ) - 10) (hf : failsOn M S q) :
    ∃ Z ⊆ S, 3 ≤ Z.card ∧ 12 ≤ over M q Z ∧ Patch M Z q (dem M Z q) := by
  classical
  let L := S.powerset.filter (fun Z => failsOn M Z q)
  obtain ⟨Z,hZ,hmin⟩ := exists_min_image L Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hf⟩⟩
  obtain ⟨hz,hf'⟩ := mem_filter.mp hZ
  have hz' := mem_powerset.mp hz
  let a : ↥Z → ℕ := fun u => 10 - q u.1
  have hsub (U : Finset (Z : Set M.Vert)) (hu : U.card < Fintype.card (Z : Set M.Vert)) :
      GraphCapSurvivesInt ((subG M Z).induce (U : Set _)) (fun u => (a u.1 : ℤ)) := by
    apply survives_of_not_fail
    intro h
    let W := U.map ⟨Subtype.val,Subtype.val_injective⟩
    have hw : W ⊆ S := by
      intro v hv
      obtain ⟨w,_,rfl⟩ := mem_map.mp hv
      exact hz' w.property
    let e := flatSub M Z U W (fun _ => mem_map)
    have hfw : failsOn M W q := failIso e _ _ (fun _ => rfl) h
    have hle := hmin W (mem_filter.mpr ⟨mem_powerset.mpr hw,hfw⟩)
    change U.card < Fintype.card ↥Z at hu
    rw [Fintype.card_coe] at hu
    rw [show W.card = U.card from card_map _] at hle
    omega
  have ht := (reciprocal_reversal_and_cut_gluing (subG M Z)).2.2.1 a ⟨hf',hsub⟩
  have he : (fun v => (deg (subG M Z) v : ℤ) - a v) =
      (fun v => (deg (subG M Z) v : ℤ) + q v.val - 10) := by
    funext v
    have := (hq v.val (hz' v.property)).1
    unfold a
    omega
  rw [he] at ht
  let R : ProperChargedRestriction M := {
    fVerts := Z
    proper := lt_of_le_of_lt (card_le_card hz') hs
    charge := fun v => q v.val
    charge_le_ten := fun v => (hq v.val (hz' v.property)).1
    charge_le_deg_loss := degLoss M q Z (fun v hv =>
      le_trans (demMono M q hz' v) (hd v (hz' hv)))
    pos_demands := fun v => (congrFun he v) ▸ ht.1 v
    nonpaying := ht.2 }
  have hn : Z.Nonempty := by
    by_contra h
    have hz0 := not_nonempty_iff_eq_empty.mp h
    subst Z
    have hE : IsEmpty (subG M ∅).edgeSet := by
      constructor
      intro e
      exact notMem_empty _ ((anyOrient _).chooseDart e).fst.property
    have hh := hf' (anyOrient _) 0 (by simp)
    simp [graphPolynomial] at hh
  obtain ⟨u,hu⟩ := hn
  have hc : 3 ≤ Z.card := by
    have hp := ht.1 ⟨u,hu⟩
    have hh' : (deg (subG M Z) ⟨u,hu⟩ : ℤ) - a ⟨u,hu⟩ = dem M Z q u :=
      (congrFun he _).trans (demDegree M q Z ⟨u,hu⟩)
    rw [hh'] at hp
    have he : neigh M Z u ⊆ Z.erase u := by
      intro v hv
      exact mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
    have hh := card_le_card he
    rw [card_erase_of_mem hu] at hh
    have := (hq u (hz' hu)).2 (hp.trans (demMono M q hz' u))
    change 1 ≤ dem M Z q u at hp
    unfold dem at hp
    omega
  refine ⟨Z,hz',hc,?_,⟨R.proper,fun v hv => (hq v (hz' hv)).1,
    fun v hv => (demMono M q hz' v).trans (hd v (hz' hv)),fun v hv => ?_,
    fun _ _ => rfl,?_⟩⟩
  case refine_3 =>
    have heq : (fun v : ↥Z => (deg (subG M Z) v : ℤ) + q v.val - 10) =
        (fun v => dem M Z q v.val) := funext (demDegree M q Z)
    unfold NoPay
    erw [← heq]
    exact ht.2
  case refine_2 =>
    rw [← demDegree M q Z ⟨v,hv⟩]
    exact (congrFun he ⟨v,hv⟩) ▸ ht.1 ⟨v,hv⟩
  rw [← potFull]
  exact (floorR M R q (fun _ => rfl) Z Subset.rfl).2 hc
private lemma Patch.fail (p : Patch M S q d) (hs : S.Nonempty) : failsOn M S q := by
  obtain ⟨x,hx⟩ := hs
  apply (reciprocal_reversal_and_cut_gluing (subG M S)).2.2.2 ⟨⟨x,hx⟩⟩
  have h : (fun v : ↥S => (deg (subG M S) v : ℤ) - ((10 - q v.1 : ℕ) : ℤ)) =
      (fun v => d v.val) := by
    funext v
    have := p.cap _ v.property
    rw [← p.eq _ v.property, ← demDegree M q S v]
    omega
  erw [h]
  exact p.np

private lemma Patch.potEq (p : Patch M S q d) (A : Finset M.Vert) (ha : A ⊆ S) :
    pot M d A = over M q S - over M q (S \ A) := by
  rw [← potComplement M q S A ha]
  unfold pot
  rw [sum_congr (s₁ := A) (f := dem M S q) (g := d) rfl (fun v h => p.eq v (ha h))]

private lemma Patch.floor (p : Patch M S q d) (A : Finset M.Vert) (ha : A ⊆ S) :
    (A.card = 2 → 9 ≤ pot M d A) ∧ (3 ≤ A.card → 12 ≤ pot M d A) := by
  rw [p.potEq A ha, ← potComplement M q S A ha]
  exact floorR M p.restrict q (fun _ => rfl) A ha

private lemma Patch.total (p : Patch M S q d) : pot M d S = over M q S := by
  rw [p.potEq S Subset.rfl, ← potComplement M q S S Subset.rfl, potFull]

private lemma demErase {r : M.Vert} (hr : r ∈ S) (v : M.Vert) :
    dem M (S.erase r) (boost M q r) v = dem M S q v := by
  classical
  have h := neighInsert M (S.erase r) v r (notMem_erase _ _)
  rw [insert_erase hr] at h
  unfold dem boost
  rw [h]
  split_ifs <;> omega

private lemma overErase {r : M.Vert} (hr : r ∈ S) :
    over M (boost M q r) (S.erase r) = over M q S + 6 - q r := by
  have h := overInsert M q (S.erase r) r (notMem_erase _ _)
  rw [insert_erase hr] at h
  omega

end
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {S U : Finset M.Vert} {q : M.Vert → ℕ} {d : M.Vert → ℤ} {x r s u : M.Vert}

private lemma patchH (p : Patch M S q d) : p.restrict.H = over M q S := by
  unfold ProperChargedRestriction.H over
  rw [← sum_attach S (fun v => (q v : ℤ))]
  rfl

private lemma noPayOfFail (hf : failsOn M S q) (hc : S.card < M.verts.card)
    (hq : ∀ v ∈ S, q v ≤ 9) (hd : ∀ v ∈ S, dem M S q v ≤ (deg D v.val : ℤ) - 10)
    (hp : ∀ v ∈ S, 1 ≤ dem M S q v)
    (hs : ∀ Z ⊆ S, Z.card + 2 ≤ S.card → over M q Z ≤ 11) :
    NoPay M S (dem M S q) := by
  classical
  intro A h
  let a : ↥S → ℤ := fun v => ((10 - q v.val : ℕ) : ℤ)
  have he (v : ↥S) : (deg (subG M S) v : ℤ) - a v = dem M S q v.val := by
    rw [← demDegree M q S v]
    have := hq _ v.property
    unfold a
    omega
  have hc2 : 2 ≤ A.card := by
    by_contra! hh
    have hn := card_pos.mpr h.1
    obtain ⟨v,hv⟩ := card_eq_one.mp (show A.card = 1 by omega)
    subst A
    let G := (subG M S).induce (↑({v} : Finset ↥S) : Set ↥S)
    have hi : IsEmpty G.edgeSet := by
      constructor
      intro e
      let w := (anyOrient G).chooseDart e
      exact w.adj.ne (Subtype.ext ((mem_singleton.mp w.fst.property).trans
        (mem_singleton.mp w.snd.property).symm))
    obtain ⟨t,ht,ht'⟩ := h.2 (anyOrient G)
    have h1 : graphPolynomial G (anyOrient G) = 1 := by simp [graphPolynomial]
    change (graphPolynomial G _).coeff t ≠ 0 at ht
    rw [h1,coeff_one] at ht
    have ht0 : t = 0 := by by_contra hh'; simp [hh'] at ht
    subst t
    have hz := ht' ⟨v,mem_singleton_self v⟩
    change dem M S q v.val ≤ 0 at hz
    have := hp _ v.property
    omega
  let W := A.map ⟨Subtype.val,Subtype.val_injective⟩
  have hW : W ⊆ S := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    exact w.property
  let e := flatSub M S (A : Set ↥S)ᶜ (S \ W) (by
    intro v
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := mem_sdiff.mp h
      exact ⟨⟨v,h1⟩,fun h => h2 (mem_map.mpr ⟨_,h,rfl⟩),rfl⟩
    · rintro ⟨w,hw,rfl⟩
      refine mem_sdiff.mpr ⟨w.property,?_⟩
      intro h
      obtain ⟨z,hz,hzw⟩ := mem_map.mp h
      exact hw ((show z = w from Subtype.ext hzw) ▸ hz))
  have hh : GraphCapSurvivesInt ((subG M S).induce (A : Set ↥S)ᶜ)
      (fun u => a u.val) := by
    apply survives_of_not_fail
    intro hg
    have h1 : S \ W ⊆ S := sdiff_subset
    have hw : failsOn M (S \ W) q := failIso e _ _ (fun _ => rfl) hg
    obtain ⟨Z,hz,_,h12,_⟩ := extractPatch M (S \ W) q (lt_of_le_of_lt (card_le_card h1) hc)
      (fun v hv => ⟨(hq v (h1 hv)).trans (by decide),fun _ => hq v (h1 hv)⟩) (fun v hv =>
        (demMono M q h1 v).trans (hd v (h1 hv))) hw
    have h2 := card_le_card hz
    rw [card_sdiff_of_subset hW,show W.card = A.card from card_map _] at h2
    have h3 := card_le_card hW
    rw [show W.card = A.card from card_map _] at h3
    have := hs Z (hz.trans h1) (by omega)
    omega
  have hsurv : GraphCapSurvivesInt (subG M S) a := by
    apply (reciprocal_reversal_and_cut_gluing (subG M S)).2.1 a A
    · convert! hh using 1
    · right
      rw [show (fun v => (deg (subG M S) v : ℤ) - a v) =
        (fun v => dem M S q v.val) from funext he]
      exact h
  obtain ⟨t,ht,ht'⟩ := hsurv.2 (anyOrient _)
  exact ht' (hf _ _ fun v => Int.ofNat_le.mp (ht v))

private lemma overAll (M : LoadedMinFailure D) :
    over M M.load univ = M.excess := by
  let e : subG M univ ≃g M.Y :=
    { Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun v => ⟨⟨v,mem_univ _⟩,rfl⟩⟩ with
      map_rel_iff' := Iff.rfl }
  have h : inducedEdges M.Y univ = numEdges M.Y := Nat.card_congr e.mapEdgeSet
  unfold over LoadedMinFailure.excess
  rw [sizeUniv,h]

private lemma failAll (M : LoadedMinFailure D) : failsOn M univ M.load := by
  let e := flatIso M M.Y univ id Function.injective_id (fun _ _ => Iff.rfl) (by simp)
  exact failIso e _ _ (fun _ => rfl) M.fails_loaded_caps

variable {T B : Finset M.Vert} {b : M.Vert → ℕ} {v y t : M.Vert}

private lemma potInsert (d : M.Vert → ℤ) (hv : v ∉ S) :
    pot M d (insert v S) = pot M d S + 4 + d v - (neigh M S v).card := by
  unfold pot
  rw [edgeInsert _ _ _ hv,card_insert_of_notMem hv,sum_insert hv]
  omega

private lemma potErase (p : Patch M S q d) (hv : v ∈ S) :
    pot M d (S.erase v) = pot M d S + 6 - q v := by
  have h := potInsert (M := M) d (notMem_erase v S)
  have e := neighInsert M (S.erase v) v v (notMem_erase v S)
  rw [insert_erase hv] at h e
  have hd := p.eq v hv
  simp at e
  unfold dem at hd
  omega

private lemma diffNeigh (M : LoadedMinFailure D) {S U : Finset M.Vert}
    (h : U ⊆ S) (v : M.Vert) :
    (neigh M (S \ U) v).card + (neigh M U v).card = (neigh M S v).card := by
  have e : neigh M (S \ U) v = neigh M S v \ neigh M U v := by
    ext; simp only [neigh,mem_filter,mem_sdiff]; tauto
  rw [e,card_sdiff_add_card_eq_card (filter_subset_filter _ h)]

private lemma shrink (p : Patch M S q d) (h : T ⊆ S)
    (hc : ∀ v ∈ T, pot M d T - 4 ≤ pot M d (T.erase v)) :
    ∃ b, Patch M T b d ∧ ∀ v ∈ T, q v ≤ b v := by
  let b := fun v => q v + ((neigh M S v).card - (neigh M T v).card)
  have eq (v) (hv : v ∈ T) : dem M T b v = d v := by
    have := p.eq v (h hv)
    have hl := card_le_card (filter_subset_filter (M.Y.Adj v) h)
    unfold dem neigh at *
    unfold b neigh
    omega
  refine ⟨b,⟨lt_of_le_of_lt (card_le_card h) p.small,?_,fun v hv => p.bound v (h hv),
    fun v hv => p.pos v (h hv),eq,noPaySub M p.np h⟩,fun v _ => Nat.le_add_right _ _⟩
  intro v hv
  have h1 := potInsert (M := M) d (notMem_erase v T)
  have h2 := neighInsert M (T.erase v) v v (notMem_erase v T)
  rw [insert_erase hv] at h1 h2
  have hd := eq v hv
  have := hc v hv
  unfold dem at hd
  omega

private lemma shrinkSmall (p : Patch M S q d) (h : T ⊆ S)
    (hc : 4 ≤ T.card) (he : pot M d T ≤ 16) :
    ∃ b, Patch M T b d ∧ ∀ v ∈ T, q v ≤ b v := by
  apply shrink p h
  intro v hv
  have := (p.floor _ ((erase_subset v T).trans h)).2 (by rw [card_erase_of_mem hv]; omega)
  omega
private lemma avoid (h : U ⊆ S) (hr : r ∉ U) : U ⊆ S.erase r :=
  fun _ hv => mem_erase.mpr ⟨fun e => hr (e ▸ hv), h hv⟩

private theorem clique_edges {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset V) (hc : G.IsClique (C : Set V)) :
    inducedEdges G C = C.card.choose 2 := by
  have he : G.induce (C : Set V) = ⊤ := by
    ext x y
    exact ⟨fun h => h.ne, fun h => hc x.2 y.2 (fun e => h (Subtype.ext e))⟩
  unfold inducedEdges
  rw [he, Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  have eq : Fintype.card (↑C : Set V) = C.card := Fintype.card_coe C
  rw [eq]

private structure MinSet (M : LoadedMinFailure D) (S U : Finset M.Vert)
    (d : M.Vert → ℤ) (n : ℕ) : Prop where
  sub : U ⊆ S
  size : n ≤ S.card
  lt : ∀ A ⊆ S, U ⊆ A → n ≤ A.card → A.card < S.card → pot M d S < pot M d A

variable {n : ℕ}

private lemma minimize (p : Patch M S q d) (h : U ⊆ S) (hn : n ≤ S.card)
    (hc : ∀ T ⊆ S, MinSet M T U d n → pot M d T ≤ pot M d S →
      ∀ v ∈ T, pot M d T - 4 ≤ pot M d (T.erase v)) :
    ∃ T ⊆ S, ∃ b, Patch M T b d ∧ MinSet M T U d n ∧ pot M d T ≤ pot M d S ∧
      ∀ v ∈ T, q v ≤ b v := by
  classical
  let L := S.powerset.filter fun T => U ⊆ T ∧ n ≤ T.card ∧ pot M d T ≤ pot M d S
  obtain ⟨T,ht,hm⟩ := exists_min_image L Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h,hn,le_rfl⟩⟩
  obtain ⟨ht,h1,h2,h3⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp ht
  have m : MinSet M T U d n := by
    refine ⟨h1,h2,fun A ha hU hn hl => ?_⟩
    by_contra! hh
    exact hl.not_ge (hm A (mem_filter.mpr
      ⟨mem_powerset.mpr (ha.trans hs),hU,hn,hh.trans h3⟩))
  obtain ⟨b,p',hb⟩ := shrink p hs (hc T hs m h3)
  exact ⟨T,hs,b,p',m,h3,hb⟩

private lemma MinSet.out (m : MinSet M S U d n) (p : Patch M S q d) (hn : n < S.card)
    (hr : r ∈ S) (hn' : r ∉ U) : q r ≤ 5 := by
  have h := m.lt _ (erase_subset r S) (avoid m.sub hn')
    (by rw [card_erase_of_mem hr]; omega) (card_erase_lt_of_mem hr)
  rw [potErase p hr] at h
  omega

private noncomputable abbrev extN (M : LoadedMinFailure D) (S U : Finset M.Vert)
    (v : M.Vert) := neigh M (S \ U) v

private lemma memExt : r ∈ extN M S U v ↔ r ∈ S ∧ r ∉ U ∧ M.Y.Adj r v := by
  simp [extN,neigh,and_assoc,adj_comm]

private lemma cliqueCost (p : Patch M S q d) (h : B ⊆ S)
    (hc : M.Y.IsClique (B : Set M.Vert)) {a : ℕ} (hq : ∀ v ∈ B, a ≤ q v) :
    (B.card.choose 2 : ℤ) + B.card * (a : ℤ) - 6 * B.card ≤
      pot M d S - pot M d (S \ B) := by
  have he := p.potEq (S \ B) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self h,← p.total] at he
  have hl := sum_le_sum (s := B) (f := fun _ => (a : ℤ)) (g := fun v => (q v : ℤ))
    (fun v hv => Int.ofNat_le.mpr (hq v hv))
  rw [sum_const,nsmul_eq_mul] at hl
  unfold over at he
  rw [clique_edges _ _ hc] at he
  omega

private lemma closedClique (hc : M.Y.IsClique (extN M S U u : Set M.Vert)) :
    M.Y.IsClique (insert u (extN M S U u) : Finset M.Vert) := by
  intro a ha b hb hne
  rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
  · contradiction
  · exact (memExt.mp hb).2.2.symm
  · exact (memExt.mp ha).2.2
  · exact hc ha hb hne

private lemma extCard (p : Patch M S q d) (h : U ⊆ S) (hu : u ∈ U) (hd : d u = 1) :
    (extN M S U u).card + (neigh M U u).card + q u = 11 := by
  have ht := diffNeigh M h u
  have he := p.eq u (h hu)
  unfold dem at he
  unfold extN
  omega

private lemma costFour {l a : ℕ} (h : l + a = 11) (hl : 1 ≤ l) (hu : l ≤ 8) :
    4 ≤ (l.choose 2 : ℤ) + l * (a : ℤ) - 6 * l := by
  interval_cases l <;> norm_num [Nat.choose] <;> omega

private noncomputable def charges (R : ProperChargedRestriction M) (v : M.Vert) :=
  if h : v ∈ R.fVerts then R.charge ⟨v,h⟩ else 0

private noncomputable abbrev demands (R : ProperChargedRestriction M) :=
  dem M R.fVerts (charges R)

private lemma qeq (R : ProperChargedRestriction M) (v : R.FVert) :
    charges R v.val = R.charge v := by simp [charges,v.property]

private lemma deq (R : ProperChargedRestriction M) (v : R.FVert) :
    demands R v.val = R.cDemand v := by
  unfold demands
  rw [← demDegree M _ _ v,qeq]
  rfl

private lemma original (R : ProperChargedRestriction M) :
    Patch M R.fVerts (charges R) (demands R) := by
  refine ⟨R.proper,?_,?_,?_,fun _ _ => rfl,?_⟩
  · intro v hv
    rw [qeq R ⟨v,hv⟩]
    exact R.charge_le_ten _
  · intro v hv
    rw [deq R ⟨v,hv⟩]
    let w : R.FVert := ⟨v,hv⟩
    have h : R.charge w + deg R.F w ≤ deg D v.val := R.charge_le_deg_loss w
    change (deg R.F w : ℤ) + R.charge w - 10 ≤ _
    omega
  · intro v hv
    rw [deq R ⟨v,hv⟩]
    exact R.pos_demands _
  · change ∀ A : Finset R.FVert, ¬ PaysDemands R.F A (fun w => demands R w.val)
    rw [show (fun w : R.FVert => demands R w.val) = R.cDemand from funext (deq R)]
    exact R.nonpaying

private lemma originalH (R : ProperChargedRestriction M) : pot M (demands R) R.fVerts = R.H := by
  rw [(original R).total]
  unfold over ProperChargedRestriction.H
  rw [← sum_attach R.fVerts (fun v => (charges R v : ℤ))]
  simp only [qeq]
  rfl

private lemma patchUnit (p : Patch M S q d) (hv : v ∈ S) (hd : d v = 1) :
    p.restrict.IsCUnit ⟨v,hv⟩ :=
  (demDegree M q S ⟨v,hv⟩).trans ((p.eq v hv).trans hd)

private lemma chargeSmall (p : Patch M S q d) (hs : 4 ≤ S.card)
    (hv : v ∈ S) : (q v : ℤ) ≤ pot M d S - 6 := by
  have := (p.floor _ (erase_subset v S)).2 (by rw [card_erase_of_mem hv]; omega)
  rw [potErase p hv] at this
  omega

end
end Reservation
open Reservation

namespace Reservation
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
    {S T U : Finset M.Vert} {q b : M.Vert → ℕ} {d : M.Vert → ℤ}
    {x y z v u r t s : M.Vert}
open SliceTools in
set_option maxHeartbeats 320000 in
private theorem markPair (hf : failsOn M S q) (hc : ∀ i ∈ S, q i ≤ 10)
    {u r s : M.Vert} (hu : u ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hd : dem M S q u = 1) (hur : M.Y.Adj u r) (hus : M.Y.Adj u s)
    (hne : r ≠ s) (hna : ¬ M.Y.Adj r s) (hle : q r + q s ≤ 10 + q u)
    (hcap : ∀ i ∈ ((S.erase r).erase s).erase u, boost M (boost M q r) s i ≤ 10) :
    failsOn M (((S.erase r).erase s).erase u) (boost M (boost M q r) s) := by
  classical
  let G := subG M S
  let a (v : S) := 10 - q v.val
  let v : S := ⟨u,hu⟩
  let x : S := ⟨r,hr⟩
  let y : S := ⟨s,ht⟩
  have he : (deg G v : ℤ) - a v = 1 := by
    rw [← hd,← demDegree M q S v]
    have := hc _ hu
    change (deg G v : ℤ) - ((10 - q u : ℕ) : ℤ) = (deg G v : ℤ) + q u - 10
    omega
  have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
  have hn := pairFail G a hf v x y he hur hus hxy hna (by
    change 10 - q u ≤ 10 - q r + (10 - q s)
    omega)
  let B : Set S := (↑({v} : Finset S) : Set S)ᶜ
  let xx : B := ⟨x,by simp [B,x,v,hur.ne.symm]⟩
  let yy : B := ⟨y,by simp [B,y,v,hus.ne.symm]⟩
  let I : Finset B := {xx,yy}
  let T := ((S.erase r).erase s).erase u
  let C := (↑I : Set B)ᶜ
  have mem (i : B) : i ∈ C ↔ i.val.val ≠ r ∧ i.val.val ≠ s := by
    simp only [C,I,Set.mem_compl_iff,mem_coe,mem_insert,mem_singleton,not_or]
    exact and_congr (not_congr ⟨fun h => congrArg (fun z : B => z.val.val) h,fun h => Subtype.ext (Subtype.ext h)⟩) (not_congr ⟨fun h => congrArg (fun z : B => z.val.val) h,fun h => Subtype.ext (Subtype.ext h)⟩)
  let e : M.Y.induce (T : Set M.Vert) ≃g (G.induce B).induce C := by
    refine RelIso.mk (Equiv.ofBijective (fun i : T => ?_) ?_) ?_
    · obtain ⟨h1,h2,h3,h4⟩ := show i.val ≠ u ∧ i.val ≠ s ∧ i.val ≠ r ∧ i.val ∈ S by
        simpa only [T,mem_erase] using i.property
      let j : B := ⟨⟨i.val,h4⟩,by simp [B,v,h1]⟩
      exact ⟨j,(mem j).mpr ⟨h3,h2⟩⟩
    · constructor
      · intro i j hij
        exact Subtype.ext (congrArg (fun z : C => z.val.val.val) hij)
      · intro i
        have h : i.val.val.val ≠ u := fun h => i.val.property (mem_singleton.mpr (Subtype.ext h))
        obtain ⟨h1,h2⟩ := (mem i.val).mp i.property
        exact ⟨⟨i.val.val.val,mem_erase.mpr ⟨h,mem_erase.mpr ⟨h2,mem_erase.mpr
          ⟨h1,i.val.val.property⟩⟩⟩⟩,rfl⟩
    · exact Iff.rfl
  by_contra h
  apply hn
  exact transport_survival (a := fun i : T => ((10 - boost M (boost M q r) s i.val : ℕ) : ℤ))
    (b := fun z : C => (a z.val.val : ℤ) - degIn (G.induce B) I z.val) e (by
    intro i
    change _ = (a (e i).val.val : ℤ) - (degIn (G.induce B) {xx,yy} (e i).val : ℤ)
    rw [twoDeg _ (show xx ≠ yy from fun h => hxy (congrArg Subtype.val h))]
    change _ = ((10 - q i.val : ℕ) : ℤ) - ((if M.Y.Adj r i.val then 1 else 0) +
      (if M.Y.Adj s i.val then 1 else 0) : ℕ)
    have := hcap i.val i.property
    unfold boost at this ⊢
    split_ifs at * <;> omega) (survives_of_not_fails h)

private noncomputable def omitQ (q : M.Vert → ℕ) (K : Finset M.Vert) (i : M.Vert) :=
  q i - if i ∈ K then 1 else 0

private lemma single (hf : failsOn M S q) (hp : ∀ i ∈ S, q i ≤ 9) (hv : v ∈ S)
    (E : Finset M.Vert) (hsmall : E.card ≤ 2) (he : M.Y.IsClique (E : Set M.Vert))
    (hle : ∀ i ∈ E, M.Y.Adj v i ∧ q v < q i) :
    failsOn M (S.erase v) (omitQ (boost M q v) E) := by
  classical
  let G := subG M S
  let a (i : S) := 10 - q i.val
  let x : S := ⟨v,hv⟩
  let W : Set S := {i | i ≠ x}
  let K := univ.filter (fun i : W => i.val.val ∈ E)
  let b (i : W) := 10 - omitQ (boost M q v) E i.val.val
  have hcard : K.card ≤ 2 := by
    apply le_trans _ hsmall
    exact card_le_card_of_injOn (fun i : W => i.val.val)
      (fun i hi => (mem_filter.mp hi).2) (fun i _ j _ eq => Subtype.ext (Subtype.ext eq))
  have hcl : (G.induce W).IsClique (K : Set W) := by
    intro i hi j hj ne
    exact he (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (fun h => ne (Subtype.ext (Subtype.ext h)))
  have hdel := SliceTools.omit_spokes G a x W (fun _ => Iff.rfl) hf K hcard hcl (by
    intro i hi
    obtain ⟨adj,le⟩ := hle _ (mem_filter.mp hi).2
    have := hp _ i.val.property
    exact ⟨adj,show 10 - q i.val.val < 10 - q v by omega⟩) b (by
      intro i
      change 10 - q i.val.val = b i + if M.Y.Adj v i.val.val ∧ i ∉ K then 1 else 0
      simp only [b,K,mem_filter,mem_univ,true_and,omitQ,boost]
      have := hp _ i.val.property
      by_cases hi : i.val.val ∈ E
      · simp [hi,(hle _ hi).1]
      simp only [hi,not_false_eq_true,and_true,↓reduceIte]
      split <;> omega)
  let g : G.induce W ≃g M.Y.induce (↑(S.erase v) : Set M.Vert) := {
    toFun := fun i => ⟨i.val.val,mem_erase.mpr
      ⟨fun e => i.property (Subtype.ext e),i.val.property⟩⟩
    invFun := fun j => ⟨⟨j.val,(mem_erase.mp j.property).2⟩,
      fun h => (mem_erase.mp j.property).1 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact SliceTools.transfer_failure g (fun _ => rfl) (SliceTools.fail_cast hdel)

private lemma boost_le (M : LoadedMinFailure D) (q : M.Vert → ℕ) (r v : M.Vert) :
    boost M q r v ≤ q v + 1 := by unfold boost; split <;> omega

private lemma demDrop (hv : v ∈ S) (u : M.Vert) :
    dem M (S.erase v) q u = dem M S q u - if M.Y.Adj v u then 1 else 0 := by
  have h := neighInsert M (S.erase v) u v (notMem_erase _ _)
  rw [insert_erase hv] at h
  unfold dem
  split_ifs at * <;> omega

private lemma oneN (hv : v ∈ S) (e : M.Y.Adj u v) :
    1 ≤ (neigh M S u).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩

private lemma twoN (hv : v ∈ S) (hy : y ∈ S) (ne : v ≠ y)
    (e : M.Y.Adj u v) (f : M.Y.Adj u y) : 2 ≤ (neigh M S u).card := by
  rw [← card_pair ne]
  exact card_le_card (insert_subset (mem_filter.mpr ⟨hv,e⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,f⟩)))

-- Extract a minimal failing set after a deletion. The complement A contains
-- every vertex released by the cascade, and its potential bounds the cascade.
private lemma test (hf : failsOn M T b) (hs : T ⊆ S) (ht : S.card < M.verts.card)
    (hb : ∀ v ∈ T, b v ≤ q v) (he : ∀ v ∈ S, dem M S q v = d v)
    (hd : ∀ v ∈ S, d v ≤ (deg D v.val : ℤ) - 10)
    (cap : ∀ v ∈ T, b v ≤ 10 ∧ (1 ≤ dem M T b v → b v ≤ 9)) :
    ∃ A ⊆ S, S \ A ⊆ T ∧ 3 ≤ (S \ A).card ∧
      Patch M (S \ A) b (dem M (S \ A) b) ∧
      12 ≤ over M b (S \ A) ∧ pot M d A ≤ over M q S - 12 ∧
      ∀ i ∈ S, (i ∈ T → d i ≤ (neigh M A i).card + (q i : ℤ) - b i) → i ∈ A := by
  have bd (i) (hi : i ∈ T) : dem M T b i ≤ (deg D i.val : ℤ) - 10 := by
    have h := demMono M b hs i
    have := hb i hi
    have h1 := hd i (hs hi)
    rw [← he i (hs hi)] at h1
    unfold dem at *
    omega
  obtain ⟨Z,hz,h3,h12,p⟩ := extractPatch M T b ((card_le_card hs).trans_lt ht) cap bd hf
  have hz' := hz.trans hs
  refine ⟨S \ Z,sdiff_subset,?_⟩
  rw [Finset.sdiff_sdiff_eq_self hz']
  refine ⟨hz,h3,p,h12,?_,?_⟩
  · have h := potComplement M q S (S \ Z) sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hz'] at h
    have hq := sum_le_sum (s := Z) (f := fun v => (b v : ℤ)) (g := fun v => (q v : ℤ))
      (fun i hi => Int.ofNat_le.mpr (hb i (hz hi)))
    unfold pot at h ⊢
    rw [sum_congr (s₁ := S \ Z) (f := dem M S q) (g := d) rfl
      (fun i hi => he i (mem_sdiff.mp hi).1)] at h
    unfold over at *
    change 4 * ((S \ Z).card : ℤ) + (S \ Z).sum d - _ ≤ _
    omega
  · intro i hi h
    refine mem_sdiff.mpr ⟨hi,fun hZ => ?_⟩
    have := p.pos i hZ
    have := h (hz hZ)
    have := diffNeigh M hz' i
    have := he i hi
    unfold dem at *
    omega

private lemma cap9 (hq : ∀ v ∈ T, b v ≤ 9) :
    ∀ v ∈ T, b v ≤ 10 ∧ (1 ≤ dem M T b v → b v ≤ 9) :=
  fun v hv => ⟨(hq v hv).trans (by decide),fun _ => hq v hv⟩

private lemma height (M : LoadedMinFailure D) : M.excess ≤ 11 :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1

private lemma ambient (M : LoadedMinFailure D) (u : M.Vert) :
    dem M univ M.load u = M.demand u := by rw [dem,← degAll]; rfl

private lemma ceiling (M : LoadedMinFailure D) (u : M.Vert) :
    M.demand u ≤ (deg D u.val : ℤ) - 10 := by
  have h : M.load u + deg M.Y u ≤ deg D u.val := M.load_le_deg_loss u
  unfold LoadedMinFailure.demand
  omega

private lemma baseFloor (M : LoadedMinFailure D) (A : Finset M.Vert) (ha : A.card < M.verts.card)
    (hn : A.Nonempty) : (excessCapK A.card : ℤ) < pot M M.demand A :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1 A hn ha

private lemma singletonPot (M : LoadedMinFailure D) (d : M.Vert → ℤ) (x : M.Vert) :
    pot M d {x} = 4 + d x := by
  have h := SliceTools.twice_edges_le M.Y {x}
  simp at h
  rw [pot,card_singleton,sum_singleton]
  omega

private lemma dropUnit (hf : failsOn M S q) (hs : S.card ≤ M.verts.card)
    (hc : ∀ v ∈ S, q v ≤ 8) (he : ∀ v ∈ S, dem M S q v = d v)
    (hd : ∀ v ∈ S, d v ≤ (deg D v.val : ℤ) - 10)
    (hp : ∀ A ⊆ S, A.card < S.card → 2 ≤ A.card → 9 ≤ pot M d A)
    (hh : over M q S ≤ 12) (hx : x ∈ S) (hy : y ∈ S)
    (e : M.Y.Adj y x) (hu : d x = 1) (hl : q y < q x) :
    let T := (S.erase y).erase x
    let b := boost M q y
    Patch M T b (dem M T b) ∧ over M b T ≤ over M q S + 1 ∧
      ∀ i ∈ T, dem M T b i = d i - if M.Y.Adj x i then 1 else 0 := by
  classical
  intro T b
  have hx' := mem_erase.mpr ⟨e.ne',hx⟩
  have ht := (card_erase_lt_of_mem hy).trans_le hs
  have eq (v) (hv : v ∈ S.erase y) : dem M (S.erase y) b v = d v := by
    rw [demErase hy,he v (mem_of_mem_erase hv)]
  have hq (v) (hv : v ∈ S.erase y) : b v ≤ 9 :=
    (boost_le M q y v).trans (Nat.succ_le_succ (hc _ (mem_of_mem_erase hv)))
  have h := single hf (fun v hv => (hc _ hv).trans (by decide)) hy {x}
    (by simp) (by simp) (by simp [e,hl])
  obtain ⟨A,ha,_,_,p,_,hpot,step⟩ := test h Subset.rfl ht (q := b)
    (fun _ _ => Nat.sub_le ..) eq (fun v hv => hd v (mem_of_mem_erase hv))
    (cap9 fun v hv => (Nat.sub_le ..).trans (hq v hv))
  have hm : x ∈ A := step x hx' (by
    have : 1 ≤ b x := by simp [b,boost,e]
    simp only [omitQ,mem_singleton,↓reduceIte,hu,← show b = boost M q y from rfl]
    omega)
  have ho : over M b (S.erase y) = over M q S + 6 - q y := overErase hy
  have ha' : A = {x} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hm)
    rw [card_singleton]
    by_contra! h
    have := hp A (ha.trans (erase_subset _ _))
      ((card_le_card ha).trans_lt (card_erase_lt_of_mem hy)) h
    omega
  rw [ha',sdiff_singleton_eq_erase] at p
  rw [ha',singletonPot,hu] at hpot

  have hde (v) (hv : v ∈ T) : dem M T b v = d v - if M.Y.Adj x v then 1 else 0 := by
    rw [demDrop hx',eq _ (mem_of_mem_erase hv)]
  have htot : over M b T ≤ over M q S + 1 := by
    have h := potComplement M b (S.erase y) {x} (singleton_subset_iff.mpr hx')
    rw [singletonPot,eq x hx',hu,sdiff_singleton_eq_erase] at h
    unfold T
    omega
  refine ⟨?_,htot,hde⟩
  have eq' (i) (hi : i ∈ T) : dem M T b i = dem M T (omitQ b {x}) i := by
    simp [dem,omitQ,(mem_erase.mp hi).1]
  refine ⟨p.small,fun i hi => (hq i (mem_of_mem_erase hi)).trans (by decide),
    fun i hi => (eq' i hi).le.trans (p.bound i hi),
    fun i hi => (p.pos i hi).trans (eq' i hi).ge,fun _ _ => rfl,?_⟩
  unfold NoPay
  erw [show (fun i : ↥T => dem M T b i.val) = (fun i => dem M T (omitQ b {x}) i.val) from
    funext fun i => eq' i i.property]
  exact p.np

private lemma firstDrop (hx : M.IsUnitVert x) (e : M.Y.Adj x y) (hl : M.load y < M.load x) :
    let T := (univ.erase y).erase x
    let b := boost M M.load y
    Patch M T b (dem M T b) ∧ over M b T ≤ 12 ∧
      ∀ i ∈ T, dem M T b i = M.demand i - if M.Y.Adj x i then 1 else 0 := by
  have h := dropUnit (failAll M) (sizeUniv M).le
    (fun v _ => (loadBound M v).trans (by decide)) (fun v _ => ambient M v)
    (fun v _ => ceiling M v) (by
      intro A _ h h2
      rw [sizeUniv] at h
      have := baseFloor M A h (card_pos.mp (by omega))
      unfold excessCapK at this
      omega) (by rw [overAll]; have := height M; omega) (mem_univ x) (mem_univ y) e.symm hx hl
  rw [overAll] at h
  exact ⟨h.1,h.2.1.trans (by have := height M; omega),h.2.2⟩

private lemma sizeDouble (hx : M.IsDoubleVert x) (hl : M.load x = 0) : 13 ≤ M.verts.card := by
  have h := M.Y.degree_lt_card_verts x
  rw [Fintype.card_coe] at h
  unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand deg at hx
  rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hx
  omega

private lemma eq12 (p : Patch M S q d) (hs : 3 ≤ S.card) (h : over M q S ≤ 12) :
    p.restrict.H = 12 := by
  rw [patchH]
  have h' := (p.floor S Subset.rfl).2 hs
  rw [p.total] at h'
  omega

private lemma privateEdge (hx : M.IsIsolatedUnit x) (hz : M.IsCenterVert z)
    (hxz : M.Y.Adj x z) (hl : M.load z < M.load x)
    (ha : M.IsDoubleVert u ∧ M.Y.Adj x u ∧ M.Y.Adj z u ∧ M.load u = 0)
    (hb : M.IsDoubleVert v ∧ M.Y.Adj x v ∧ M.Y.Adj z v ∧ M.load v = 0)
    (hab : M.Y.Adj u v) : M.IsPrivateTo u x := by
  classical
  let S := (univ.erase z).erase x
  let q := boost M M.load z
  obtain ⟨p,ho,eq⟩ := firstDrop hx.1 hxz hl
  let R := p.restrict
  have h9 : 9 ≤ S.card := by
    unfold S
    rw [card_erase_of_mem (by simp [hxz.ne]),card_erase_of_mem (mem_univ _),
      sizeUniv]
    have := sizeDouble ha.1 ha.2.2.2
    omega
  have H := eq12 p (by exact (show 3 ≤ 9 by decide).trans h9) ho
  have unit (i) (hi : i ∈ S) (h : M.demand i - (if M.Y.Adj x i then 1 else 0) = 1) :
      R.IsCUnit ⟨i,hi⟩ := patchUnit p hi ((eq i hi).trans h)
  have hu : u ∈ S := by simp [S,ha.2.1.ne',ha.2.2.1.ne']
  have hv : v ∈ S := by simp [S,hb.2.1.ne',hb.2.2.1.ne']
  let a : R.FVert := ⟨u,hu⟩
  let b : R.FVert := ⟨v,hv⟩
  have ca : R.IsCUnit a := unit _ hu (by simp [ha.2.1,show M.demand u = 2 from ha.1])
  have cb : R.IsCUnit b := unit _ hv (by simp [hb.2.1,show M.demand v = 2 from hb.1])
  intro y hy
  refine ⟨fun e => ?_,fun h => h.symm ▸ ha.2.1.symm⟩
  by_contra hyx
  have hyz : y ≠ z := fun h => by
    subst y
    unfold LoadedMinFailure.IsUnitVert at hy
    unfold LoadedMinFailure.IsCenterVert at hz
    omega
  have hy' : y ∈ S := by simp [S,hyx,hyz]
  let c : R.FVert := ⟨y,hy'⟩
  have cc : R.IsCUnit c := unit _ hy' (by simp [hx.2 y hy,show M.demand y = 1 from hy])
  have ab : R.F.Adj a b := hab
  have ac : R.F.Adj a c := e
  have bc : R.F.Adj b c := by
    apply (excess_twelve_unit_cliques_and_double_indep M R H).1 b a c cb ca cc _ ab.symm ac
    intro h
    have hvy : v = y := congrArg Subtype.val h
    have h1 : M.demand v = 2 := hb.1
    have h2 : M.demand v = 1 := hvy.symm ▸ hy
    omega
  have hcl : R.F.IsClique (↑({a,b,c} : Finset R.FVert) : Set R.FVert) := by
    simp [ab,ac,bc]
  have h := ((excess_thirteen_no_unit_k8_and_edge_charge M R h9 (H.le.trans (by decide))).2 H).2.2
    {a,b,c} (by simp [ab.ne,ac.ne,bc.ne]) (by simp [ca,cb,cc]) hcl
  have he : boost M M.load z u = 0 := h.1 a (by simp)
  simp [boost,ha.2.2.1] at he

private lemma unomit (p : Patch M T (omitQ b {x}) (dem M T (omitQ b {x}))) (hx : x ∉ T) :
    Patch M T b (dem M T b) := by
  have eq (i) (hi : i ∈ T) : omitQ b {x} i = b i := by
    simp [omitQ,show i ≠ x from fun h => hx (h ▸ hi)]
  have eq' (i) (hi : i ∈ T) : dem M T b i = dem M T (omitQ b {x}) i := by
    rw [dem,dem,eq i hi]
  refine ⟨p.small,fun i hi => (eq i hi).symm.le.trans (p.cap i hi),
    fun i hi => (eq' i hi).le.trans (p.bound i hi),
    fun i hi => (p.pos i hi).trans (eq' i hi).ge,fun _ _ => rfl,?_⟩
  unfold NoPay
  erw [show (fun i : ↥T => dem M T b i.val) = (fun i => dem M T (omitQ b {x}) i.val) from
    funext fun i => eq' i i.property]
  exact p.np

-- The complement A of a minimal failed subgraph is closed under all releases.
private structure Outcome (M : LoadedMinFailure D) (T A : Finset M.Vert)
    (b : M.Vert → ℕ) (d : M.Vert → ℤ) : Prop where
  sub : A ⊆ T
  size : 3 ≤ (T \ A).card
  patch : Patch M (T \ A) b (dem M (T \ A) b)
  eq : ∀ i ∈ T, dem M T b i = d i
  cost : pot M d A ≤ over M b T - 12
  step : ∀ i ∈ T, d i ≤ (neigh M A i).card → i ∈ A

private lemma Outcome.demand (h : Outcome M T U b d) (hv : v ∈ T) :
    dem M (T \ U) b v = d v - (neigh M U v).card := by
  have := diffNeigh M h.sub v
  have := h.eq v hv
  unfold dem at *
  omega

private lemma Outcome.total (h : Outcome M T U b d) :
    over M b (T \ U) = over M b T - pot M d U := by
  have h1 := potComplement M b T U h.sub
  unfold pot at *
  rw [sum_congr (s₁ := U) (f := dem M T b) (g := d) rfl (fun i hi => h.eq i (h.sub hi))] at h1
  change _ = _ - (4 * (U.card : ℤ) + U.sum d - inducedEdges M.Y U)
  omega

private lemma paired (hf : failsOn M S q) (hs : S.card ≤ M.verts.card)
    (hc : ∀ v ∈ S, q v ≤ 8) (he : ∀ v ∈ S, dem M S q v = d v)
    (hd : ∀ v ∈ S, d v ≤ (deg D v.val : ℤ) - 10)
    (hx : x ∈ S) (hu : d x = 1) (hr : r ∈ S) (ht : s ∈ S)
    (hur : M.Y.Adj x r) (hus : M.Y.Adj x s) (hne : r ≠ s) (hna : ¬ M.Y.Adj r s)
    (hle : q r + q s ≤ 10 + q x)
    (cap : ∀ v ∈ S, q v ≤ 7 ∨ v = r ∨ v = s ∨ v = x ∨ M.Y.Adj x v ∧ d v = 1) :
    let T := (S.erase r).erase s
    let b := boost M (boost M q r) s
    over M b T = over M q S + 12 - q r - q s ∧
    failsOn M (T.erase x) b ∧ ∃ A, x ∈ A ∧ Outcome M T A b d := by
  intro T b
  have ht' := mem_erase.mpr ⟨hne.symm,ht⟩
  have hT : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have htx : x ∈ T := by simp [T,hur.ne,hus.ne,hx]
  have eq (i) (hi : i ∈ T) : dem M T b i = d i := by
    rw [demErase ht',demErase hr,he i (hT hi)]
  have hb (i) (hi : i ∈ T.erase x) : b i ≤ 10 ∧ (1 ≤ dem M (T.erase x) b i → b i ≤ 9) := by
    obtain ⟨ix,hi⟩ := mem_erase.mp hi
    have h1 := boost_le M (boost M q r) s i
    have h2 := boost_le M q r i
    have h3 := hc i (hT hi)
    unfold b
    refine ⟨by omega,fun h => ?_⟩
    rcases cap i (hT hi) with h4|h4|h4|h4|h4
    · omega
    · exact ((mem_erase.mp (mem_of_mem_erase hi)).1 h4).elim
    · exact ((mem_erase.mp hi).1 h4).elim
    · exact (ix h4).elim
    · rw [demDrop htx,eq i hi,ite_eq_left h4.1,h4.2] at h
      omega
  have hf' := markPair hf (fun i hi => (hc i hi).trans (by decide)) hx hr ht
    ((he x hx).trans hu) hur hus hne hna hle (fun i hi => (hb i hi).1)
  have hl : T.card < M.verts.card :=
    (card_erase_lt_of_mem ht').trans ((card_erase_lt_of_mem hr).trans_le hs)
  obtain ⟨A,ha,_,h3,p,_,hpot,step⟩ := test hf' (erase_subset _ _) hl (q := b)
    (fun _ _ => le_rfl) eq (fun i hi => hd i (hT hi)) hb
  refine ⟨?_,hf',A,step x htx (fun h => (notMem_erase _ _ h).elim),
    ha,h3,p,eq,hpot,fun i hi h => step i hi (by intros; unfold b; omega)⟩
  unfold b T
  rw [overErase ht',overErase hr,show boost M q r s = q s by simp [boost,hna]]
  omega

private theorem pairY (hx : M.IsUnitVert x) (hr : M.Y.Adj x r) (hs : M.Y.Adj x s)
    (hne : r ≠ s) (hn : ¬ M.Y.Adj r s) :
    let T := (univ.erase r).erase s
    let b := boost M (boost M M.load r) s
    over M b T = over M M.load univ + 12 - M.load r - M.load s ∧
    failsOn M (T.erase x) b ∧ ∃ A, x ∈ A ∧ Outcome M T A b M.demand :=
  paired (failAll M) (sizeUniv M).le (fun v _ => (loadBound M v).trans (by decide))
    (fun v _ => ambient M v) (fun v _ => ceiling M v) (mem_univ x) hx
    (mem_univ r) (mem_univ s) hr hs hne hn
    (by have := loadBound M r; have := loadBound M s; omega)
    (fun v _ => Or.inl ((loadBound M v).trans (by decide)))

private lemma pairLoad (hx : M.IsUnitVert x) (hr : M.Y.Adj x r) (hs : M.Y.Adj x s)
    (hne : r ≠ s) (hn : ¬ M.Y.Adj r s) :
    (M.load r : ℤ) + M.load s ≤ M.excess - 5 ∧ M.load r + M.load s ≤ 6 := by
  obtain ⟨ho,_,A,ha,h⟩ := pairY hx hr hs hne hn
  have lt := (card_le_card (h.sub.trans (erase_subset _ _))).trans_lt
    ((card_erase_lt_of_mem (mem_univ r)).trans_le (sizeUniv M).le)
  have := baseFloor M A lt ⟨x,ha⟩
  have := card_pos.mpr (show A.Nonempty from ⟨x,ha⟩)
  have hp := h.cost
  rw [ho,overAll] at hp
  have := height M
  unfold excessCapK at *
  omega

private lemma singleTest (p : Patch M S q d) (hc : ∀ i ∈ S, q i ≤ 8)
    (hx : x ∈ S) (hr : r ∈ S) (e : M.Y.Adj r x) (hu : d x = 1) (hl : q r < q x) :
    ∃ A, x ∈ A ∧ Outcome M (S.erase r) A (boost M q r) d := by
  have hx' := mem_erase.mpr ⟨e.ne',hx⟩
  have eq (v) (hv : v ∈ S.erase r) : dem M (S.erase r) (boost M q r) v = d v := by
    rw [demErase hr,p.eq v (mem_of_mem_erase hv)]
  have h := single (p.fail ⟨r,hr⟩) (fun v hv => (hc _ hv).trans (by decide)) hr {x}
    (by simp) (by simp) (by simp [e,hl])
  obtain ⟨A,ha,_,h3,p',_,hp,step⟩ := test h Subset.rfl ((card_erase_lt_of_mem hr).trans p.small)
    (q := boost M q r) (fun _ _ => Nat.sub_le ..) eq (fun v hv => p.bound v (mem_of_mem_erase hv))
    (cap9 fun v hv => (Nat.sub_le ..).trans ((boost_le M q r v).trans
      (Nat.succ_le_succ (hc _ (mem_of_mem_erase hv)))))
  have hm : x ∈ A := step x hx' (by
    have : 1 ≤ boost M q r x := by simp [boost,e]
    simp only [omitQ,mem_singleton,↓reduceIte,hu]
    omega)
  exact ⟨A,hm,ha,h3,unomit p' (by simp [hm]),eq,hp,fun i hi h' =>
    step i hi (by intro; unfold omitQ; omega)⟩

private lemma floorTwo (p : Patch M S q d) (h : U ⊆ S) (hx : x ∈ U) (hy : y ∈ U)
    (ne : x ≠ y) : 9 ≤ pot M d U := by
  have n := card_le_card (insert_subset hx (singleton_subset_iff.mpr hy))
  rw [card_pair ne] at n
  rcases n.eq_or_lt with e|e
  · exact (p.floor U h).1 e.symm
  · exact le_trans (by decide) ((p.floor U h).2 e)

private lemma charged (p : Patch M S q d) (hp : pot M d S ≤ 14) (hc : ∀ i ∈ S, q i ≤ 7)
    (hx : x ∈ S) (hy : y ∈ S) (dx : d x = 1) (dy : d y = 1) (e : M.Y.Adj x y)
    (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≠ s) (hrx : r ≠ x) (hsx : s ≠ x)
    (nr : ¬ M.Y.Adj x r) (ns : ¬ M.Y.Adj x s) : q x ≤ 2 := by
  classical
  by_contra! h
  let C := insert x (extN M S {x,y} x)
  have sub : C ⊆ S := insert_subset hx (fun _ hw => (memExt.mp hw).1)
  have mem (i) (hi : i ∈ C) : i = x ∨ (i ≠ y ∧ M.Y.Adj i x) := by
    rcases mem_insert.mp hi with rfl|hi
    · exact .inl rfl
    obtain ⟨_,hn,he⟩ := memExt.mp hi
    exact .inr ⟨by simp at hn; tauto,he⟩
  have cnt : C.card + q x = 11 := by
    have ht := extCard p (insert_subset hx (singleton_subset_iff.mpr hy)) (mem_insert_self _ _) dx
    have hn : (neigh M {x,y} x).card = 1 := by simp [neigh,filter_insert,filter_singleton,e]
    unfold C
    rw [card_insert_of_notMem (fun h => (memExt.mp h).2.2.ne rfl)]
    omega
  have H : over M q S ≤ 14 := by rwa [← p.total]
  have cap (i) (hi : i ∈ S) := (hc i hi).trans (show 7 ≤ 8 by decide)
  have lo (i) (hi : i ∈ C) : q x ≤ q i := by
    rcases mem i hi with rfl|⟨ne,a⟩
    · exact le_rfl
    by_contra! hl
    obtain ⟨A,ax,g⟩ := singleTest p cap hx (sub hi) a dx hl
    have ay := g.step y (mem_erase.mpr ⟨ne.symm,hy⟩)
      (by rw [dy]; exact_mod_cast oneN ax e.symm)
    have := floorTwo p (g.sub.trans (erase_subset _ _)) ax ay e.ne
    have ht := g.cost
    rw [overErase (sub hi)] at ht
    omega
  have heavy (i) (hi : i ∈ C) (j) (hj : j ∈ C) (ne : i ≠ j) (n : ¬ M.Y.Adj i j) :
      q x = 3 ∧ q i = 7 := by
    obtain ⟨iy,ei⟩ := (mem i hi).resolve_left (fun h => n (h.symm ▸ (by
      rcases mem j hj with rfl|f; contradiction; exact f.2.symm)))
    obtain ⟨jy,ej⟩ := (mem j hj).resolve_left (fun h => n (h.symm ▸ ei))
    have qi := hc i (sub hi)
    have qj := hc j (sub hj)
    by_cases hl : q i + q j ≤ 10 + q x
    · obtain ⟨ho,_,A,ax,g⟩ := paired (p.fail ⟨x,hx⟩) p.small.le cap p.eq p.bound hx dx
        (sub hi) (sub hj) ei.symm ej.symm ne n hl (fun v hv => Or.inl (hc _ hv))
      have ay := g.step y (by simp [iy.symm,jy.symm,hy])
        (by rw [dy]; exact_mod_cast oneN ax e.symm)
      have := floorTwo p ((g.sub.trans (erase_subset _ _)).trans (erase_subset _ _)) ax ay e.ne
      have := g.cost
      have := lo i hi
      have := lo j hj
      omega
    omega
  have low (i) (hi : i ∈ C) :
      C.card - 1 + 2 * q x ≤ degIn M.Y C i + 2 * q i := by
    by_cases h' : ∀ j ∈ C, i ≠ j → M.Y.Adj i j
    · have hdeg : C.erase i ⊆ C.filter (M.Y.Adj i) := fun j hj =>
        mem_filter.mpr ⟨mem_of_mem_erase hj,h' j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm⟩
      have := card_le_card hdeg
      rw [card_erase_of_mem hi,← SliceTools.degIn_card] at this
      have := lo i hi
      omega
    · push Not at h'
      obtain ⟨j,hj,ne,n⟩ := h'
      obtain ⟨_,_⟩ := heavy i hi j hj ne n
      omega
  have sum := sum_le_sum low
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,SliceTools.sum_degIn] at sum
  have out : 3 ≤ (S \ C).card := by
    have h1 : y ∈ S \ C := mem_sdiff.mpr ⟨hy,fun h =>
      (mem y h).elim e.ne' (fun a => a.1 rfl)⟩
    have h2 : r ∈ S \ C := mem_sdiff.mpr ⟨hr,fun h => nr ((mem r h).resolve_left hrx).2.symm⟩
    have h3 : s ∈ S \ C := mem_sdiff.mpr ⟨hs,fun h => ns ((mem s h).resolve_left hsx).2.symm⟩
    have := card_le_card (insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3)))
    simpa [hrs,show y ≠ r from fun h => nr (h ▸ e),show y ≠ s from fun h => ns (h ▸ e)] using this
  have hh := (p.floor _ sdiff_subset).2 out
  rw [p.potEq _ sdiff_subset,Finset.sdiff_sdiff_eq_self sub] at hh
  unfold over at hh H
  simp only [← Nat.cast_sum] at hh H
  have : 4 ≤ C.card := by have := hc _ hx; omega
  have : C.card ≤ 8 := by omega
  generalize C.card = l at *
  interval_cases l <;> norm_num at sum <;> omega

-- W consists of the endpoints of disjoint unit edges. Each endpoint has
-- a unique mate in W and is adjacent to the double z.
private structure Fan (M : LoadedMinFailure D) (d : M.Vert → ℤ)
    (z : M.Vert) (W : Finset M.Vert) : Prop where
  center : d z = 2
  unit : ∀ i ∈ W, d i = 1
  spoke : ∀ i ∈ W, M.Y.Adj z i
  mate : ∀ i ∈ W, ∃ j ∈ W, M.Y.Adj i j ∧ ∀ k ∈ W, M.Y.Adj i k → k = j

variable {W : Finset M.Vert} {j k : M.Vert}

private lemma Fan.out (f : Fan M d z W) : z ∉ W := fun h => by
  have := f.center
  have := f.unit z h
  omega

private lemma Fan.unique (f : Fan M d z W) (hj : j ∈ W) (hk : k ∈ W)
    (e : M.Y.Adj j k) (hv : v ∈ W) (a : M.Y.Adj j v) : v = k := by
  obtain ⟨w,_,_,h⟩ := f.mate j hj
  exact (h v hv a).trans (h k hk e).symm

private lemma Fan.rest (f : Fan M d z W) (hj : j ∈ W) (hk : k ∈ W) (e : M.Y.Adj j k) :
    Fan M d z ((W.erase j).erase k) := by
  have sub : (W.erase j).erase k ⊆ W := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨f.center,fun i hi => f.unit i (sub hi),fun i hi => f.spoke i (sub hi),?_⟩
  intro i hi
  obtain ⟨w,hw,ew,h⟩ := f.mate i (sub hi)
  obtain ⟨ik,ij,_⟩ := show i ≠ k ∧ i ≠ j ∧ i ∈ W by simpa only [mem_erase] using hi
  refine ⟨w,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hw⟩⟩,ew,fun v hv => h v (sub hv)⟩
  · rintro rfl
    exact ij (f.unique hk hj e.symm (sub hi) ew.symm)
  · rintro rfl
    exact ik (f.unique hj hk e (sub hi) ew.symm)

private lemma Fan.outCount (f : Fan M d z W) (p : Patch M S q d)
    (sub : insert z W ⊆ S) (hj : j ∈ W) :
    (extN M S (insert z W) j).card + q j = 9 := by
  obtain ⟨k,hk,e,un⟩ := f.mate j hj
  have h : neigh M (insert z W) j = {z,k} := by
    ext i
    simp only [neigh,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|hi,a⟩
      · exact .inl rfl
      · exact .inr (un i hi a)
    rintro (rfl|rfl)
    · exact ⟨.inl rfl,(f.spoke _ hj).symm⟩
    · exact ⟨.inr hk,e⟩
  have ht := extCard p sub (mem_insert_of_mem hj) (f.unit _ hj)
  rw [h,card_pair (f.spoke k hk).ne] at ht
  omega

private lemma Fan.close (f : Fan M d z W) (sub : insert z W ⊆ T)
    (a : Outcome M T U b d) (hj : j ∈ W) (h : j ∈ U) : insert z W ⊆ U := by
  obtain ⟨k,hk,e,_⟩ := f.mate j hj
  have h' := a.step k (sub (mem_insert_of_mem hk)) (by
    rw [f.unit _ hk]; exact_mod_cast oneN h e.symm)
  have hz := a.step z (sub (mem_insert_self ..)) (by
    rw [f.center]; exact_mod_cast twoN h h' e.ne (f.spoke j hj) (f.spoke k hk))
  refine insert_subset hz (fun i hi => a.step i (sub (mem_insert_of_mem hi)) ?_)
  rw [f.unit _ hi]
  exact_mod_cast oneN hz (f.spoke i hi).symm

private lemma Fan.rim (f : Fan M d z W) (p : Patch M S q d)
    (m : MinSet M S (insert z W) d 0) (cap : ∀ i ∈ S, q i ≤ 7)
    (hj : j ∈ W) :
    2 ≤ q j ∧ M.Y.IsClique (extN M S (insert z W) j : Set M.Vert) ∧
      ∀ i ∈ extN M S (insert z W) j, q j ≤ q i := by
  have hjs := m.sub (mem_insert_of_mem hj)
  have small (i) := m.out (r := i) p (card_pos.mpr ⟨j,hjs⟩)
  have hcap (i) (hi : i ∈ S) := (cap i hi).trans (show 7 ≤ 8 by decide)
  have cl : M.Y.IsClique (extN M S (insert z W) j : Set M.Vert) := by
    intro r hr s hs ne
    obtain ⟨hr,hr',er⟩ := memExt.mp hr
    obtain ⟨hs,hs',es⟩ := memExt.mp hs
    by_contra hn
    obtain ⟨he,_,A,ha,g⟩ := paired (p.fail ⟨j,hjs⟩) p.small.le hcap p.eq p.bound hjs
      (f.unit _ hj) hr hs er.symm es.symm ne hn
      (by have := small _ hr hr'; have := small _ hs hs'; omega)
      (fun v hv => Or.inl (cap _ hv))
    have h1 := g.sub.trans (erase_subset _ _)
    have := m.lt A (h1.trans (erase_subset _ _))
      (f.close (avoid (avoid m.sub hr') hs') g hj ha) (Nat.zero_le _)
      ((card_le_card h1).trans_lt (card_erase_lt_of_mem hr))
    have := g.cost
    rw [← p.total] at he
    omega
  refine ⟨?_,cl,?_⟩
  · have h := cliqueBound M _ (closedClique cl)
    rw [card_insert_of_notMem (fun h => (memExt.mp h).2.2.ne rfl)] at h
    have := f.outCount p m.sub hj
    omega
  intro i hi
  obtain ⟨hi,hi',e⟩ := memExt.mp hi
  by_contra! hl
  obtain ⟨A,ha,g⟩ := singleTest p hcap hjs hi e (f.unit _ hj) hl
  have h := m.lt A (g.sub.trans (erase_subset _ _))
    (f.close (avoid m.sub hi') g hj ha) (Nat.zero_le _)
    ((card_le_card g.sub).trans_lt (card_erase_lt_of_mem hi))
  have ht := g.cost
  rw [overErase hi,← p.total] at ht
  omega

private lemma Fan.other (f : Fan M d z W) (h4 : 4 ≤ W.card)
    (hj : j ∈ W) (hk : k ∈ W) (e : M.Y.Adj j k) :
    ∃ a ∈ W, ∃ b ∈ W, M.Y.Adj a b ∧ a ≠ j ∧ a ≠ k ∧ b ≠ j ∧ b ≠ k ∧
      ¬ M.Y.Adj j a ∧ ¬ M.Y.Adj j b ∧ ¬ M.Y.Adj k a ∧ ¬ M.Y.Adj k b := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((W.erase j).erase k).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨e.ne',hk⟩),card_erase_of_mem hj]; omega)
  obtain ⟨b,hb,ab,_⟩ := (f.rest hj hk e).mate a ha
  simp only [mem_erase] at ha hb
  exact ⟨a,ha.2.2,b,hb.2.2,ab,ha.2.1,ha.1,hb.2.1,hb.1,
    fun h => ha.1 (f.unique hj hk e ha.2.2 h),fun h => hb.1 (f.unique hj hk e hb.2.2 h),
    fun h => ha.2.1 (f.unique hk hj e.symm ha.2.2 h),
    fun h => hb.2.1 (f.unique hk hj e.symm hb.2.2 h)⟩

private lemma Fan.light (f : Fan M d z W) (p : Patch M S q d) (sub : insert z W ⊆ S)
    (cap : ∀ i ∈ S, q i ≤ 7) (hp : pot M d S ≤ 14) (h4 : 4 ≤ W.card)
    (hj : j ∈ W) : q j ≤ 2 := by
  obtain ⟨k,hk,e,_⟩ := f.mate j hj
  obtain ⟨a,ha,b,hb,ab,aj,_,bj,_,na,nb,_⟩ := f.other h4 hj hk e
  have h := (insert_subset_iff.mp sub).2
  exact charged p hp cap (h hj) (h hk) (f.unit _ hj) (f.unit _ hk) e
    (h ha) (h hb) ab.ne aj bj na nb

private lemma smallTight (p : Patch M S q d) (hs : 3 ≤ S.card) (hu : S.card ≤ 8)
    (he : pot M d S ≤ 12) : (∀ i ∈ S, d i = 1) ∧ M.Y.IsClique (S : Set M.Vert) := by
  have ht := SliceTools.twice_edges_le M.Y S
  have hl : (S.card : ℤ) ≤ ∑ i ∈ S, d i := by
    simpa using (sum_le_sum (s := S) (f := fun _ => (1 : ℤ)) (g := d) p.pos)
  have hv : (S.card : ℤ) * (11 - S.card : ℤ) ≥ 24 := by
    interval_cases S.card <;> norm_num
  unfold pot at he
  have eq : (S.card : ℤ) = ∑ i ∈ S, d i := by linarith
  constructor
  · intro i hi
    by_contra h
    have h' := sum_lt_sum (s := S) (f := fun _ => (1 : ℤ)) (g := d)
      p.pos ⟨i,hi,lt_of_le_of_ne (p.pos i hi) (Ne.symm h)⟩
    simp only [sum_const,nsmul_eq_mul,mul_one] at h'
    omega
  intro i hi j hj ne
  by_contra hn
  have hd (i) (hi : i ∈ S) : degIn M.Y S i ≤ S.card - 1 := by
    rw [SliceTools.degIn_card,← card_erase_of_mem hi]
    exact card_le_card fun k hk => mem_erase.mpr
      ⟨(mem_filter.mp hk).2.ne',(mem_filter.mp hk).1⟩
  have hlt : degIn M.Y S i < S.card - 1 := by
    rw [SliceTools.degIn_card,← card_erase_of_mem (show i ∈ S from hi)]
    apply card_lt_card
    exact ⟨fun k hk => mem_erase.mpr ⟨(mem_filter.mp hk).2.ne',(mem_filter.mp hk).1⟩,
      fun sub => hn (mem_filter.mp (sub (mem_erase.mpr ⟨ne.symm,hj⟩))).2⟩
  have h := sum_lt_sum (s := S) hd ⟨i,hi,hlt⟩
  rw [SliceTools.sum_degIn,sum_const,smul_eq_mul] at h
  have h' : (2:ℤ) * inducedEdges M.Y S < (S.card:ℤ) * ((S.card - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_sub (by omega),Nat.cast_one] at h'
  linarith

private lemma tightEdge (p : Patch M S q d) (hs : 9 ≤ S.card)
    (he : pot M d S ≤ 12) (hv : v ∈ S) (hy : y ∈ S)
    (dv : d v = 1) (dy : d y = 1) (e : M.Y.Adj v y) : q v ≤ 1 := by
  have hh := eq12 p (by omega) (by rwa [← p.total])
  exact (((excess_thirteen_no_unit_k8_and_edge_charge M p.restrict hs
    (hh.le.trans (by decide))).2 hh).1 _ _ (patchUnit p hv dv) (patchUnit p hy dy) e).1

private lemma Fan.large (f : Fan M d z W) (p : Patch M S q d)
    (m : MinSet M S (insert z W) d 0)
    (hj : j ∈ W) : W.card + 1 + (9 - q j) ≤ S.card := by
  have h := f.outCount p m.sub hj
  have sub : extN M S (insert z W) j ⊆ S \ insert z W := filter_subset _ _
  have := card_le_card sub
  rw [card_sdiff_of_subset m.sub,card_insert_of_notMem f.out] at this
  have hl := card_le_card m.sub
  rw [card_insert_of_notMem f.out] at hl
  omega

private lemma Fan.size13 (f : Fan M d z W) (p : Patch M S q d)
    (m : MinSet M S (insert z W) d 0) (cap : ∀ i ∈ S, q i ≤ 7)
    (hp : pot M d S ≤ 14) (h4 : 4 ≤ W.card) : 13 ≤ S.card := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨k,hk,e,_⟩ := f.mate j hj
  by_contra! h
  let E := S \ insert z W
  have eq (i) (hi : i ∈ W) : extN M S (insert z W) i = E := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    have := f.outCount p m.sub hi
    have := f.light p m.sub cap hp h4 hi
    change (S \ insert z W).card ≤ (extN M S (insert z W) i).card
    rw [card_sdiff_of_subset m.sub,card_insert_of_notMem f.out]
    omega
  have hj' : j ∉ E := by simp [E,hj]
  have hk' : k ∉ E := by simp [E,hk]
  have cl := closedClique (f.rim p m cap hj).2.1
  rw [eq j hj] at cl
  have cl' : M.Y.IsClique (↑(insert k (insert j E)) : Set M.Vert) := by
    rw [coe_insert]
    apply (isClique_insert_of_notMem (by simp [hk',e.ne'])).mpr
    refine ⟨cl,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact e.symm
    rw [← eq k hk] at hi
    exact (memExt.mp hi).2.2.symm
  have h8 := cliqueBound M _ cl'
  rw [card_insert_of_notMem (by simp [e.ne',hk']),card_insert_of_notMem hj',← eq j hj] at h8
  have := f.outCount p m.sub hj
  have := f.light p m.sub cap hp h4 hj
  omega

private lemma Fan.compare (f : Fan M d z W) (p : Patch M S q d)
    (m : MinSet M S (insert z W) d 0) (cap : ∀ i ∈ S, q i ≤ 7)
    (hp : pot M d S ≤ 15) (h4 : 4 ≤ W.card) (big : pot M d S = 15 → 8 ≤ W.card)
    (hj : j ∈ W) : q j ≤ q z := by
  by_contra! h
  obtain ⟨k,hk,e,_⟩ := f.mate j hj
  obtain ⟨a,ha,b,hb,ab,aj,ak,bj,bk,nja,njb,nka,nkb⟩ := f.other h4 hj hk e
  obtain ⟨hz,sub⟩ := insert_subset_iff.mp m.sub
  have sw (i) (hi : i ∈ W) := mem_erase.mpr ⟨(f.spoke i hi).ne',sub hi⟩
  obtain ⟨A,ja,g⟩ := singleTest p (fun i hi => (cap _ hi).trans (by decide))
    (sub hj) hz (f.spoke _ hj) (f.unit _ hj) h
  have ka := g.step k (sw k hk) (by rw [f.unit _ hk]; exact_mod_cast oneN ja e.symm)
  have h9 := floorTwo p (g.sub.trans (erase_subset _ _)) ja ka e.ne
  have ht := g.cost
  rw [overErase hz,← p.total] at ht
  have h8 := big (by omega)
  have pair : A = {j,k} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ja (singleton_subset_iff.mpr ka))
    rw [card_pair e.ne]
    by_contra! h3
    have := (p.floor A (g.sub.trans (erase_subset _ _))).2 h3
    omega
  subst A
  have qa := (f.rim p m cap ha).1
  have large : 9 ≤ (S.erase z \ {j,k}).card := by
    rw [card_sdiff_of_subset g.sub,card_erase_of_mem hz,card_pair e.ne]
    have := f.large p m hj
    have := cap j (sub hj)
    have h11 : 12 ≤ S.card := by
      by_contra! h11
      have hk7 := cap k (sub hk)
      have hq : q j = 7 := by omega
      have hq' : q k = 7 := by have := f.large p m hk; omega
      have h' := p.potEq (S \ {j,k}) sdiff_subset
      rw [Finset.sdiff_sdiff_eq_self (insert_subset (sub hj) (singleton_subset_iff.mpr (sub hk))),
        ← p.total] at h'
      have hcl : M.Y.IsClique (↑({j,k} : Finset M.Vert) : Set M.Vert) := by simp [e]
      unfold over at h'
      rw [clique_edges _ _ hcl,card_pair e.ne,sum_insert (by simp [e.ne]),sum_singleton,hq,hq'] at h'
      have hl := (p.floor (S \ {j,k}) sdiff_subset).2 (by
        rw [card_sdiff_of_subset (insert_subset (sub hj) (singleton_subset_iff.mpr (sub hk))),
          card_pair e.ne]; omega)
      norm_num [Nat.choose] at h'
      obtain ⟨b',p',_⟩ := shrinkSmall p (show S \ {j,k} ⊆ S from sdiff_subset) (by
        rw [card_sdiff_of_subset (insert_subset (sub hj) (singleton_subset_iff.mpr (sub hk))),
          card_pair e.ne]; omega) (by omega)
      have eq := eq12 p' (by
        rw [card_sdiff_of_subset (insert_subset (sub hj) (singleton_subset_iff.mpr (sub hk))),
          card_pair e.ne]; omega) (by rw [← p'.total]; omega)
      have hz' : z ∈ S \ {j,k} := by simp [hz,(f.spoke j hj).ne,(f.spoke k hk).ne]
      have cz : p'.restrict.IsCDouble ⟨z,hz'⟩ :=
        (demDegree M _ _ _).trans ((p'.eq _ hz').trans f.center)
      exact (excess_twelve_unit_cliques_and_double_indep M _ eq).2 _ _ _ cz
        (patchUnit p' (mem_sdiff.mpr ⟨sub ha,by simp [aj,ak]⟩) (f.unit _ ha))
        (patchUnit p' (mem_sdiff.mpr ⟨sub hb,by simp [bj,bk]⟩) (f.unit _ hb))
        (f.spoke _ ha) (f.spoke _ hb) ab
    omega
  have hh := g.total
  rw [overErase hz,← p.total] at hh
  have h1 := tightEdge g.patch large (by rw [g.patch.total]; omega)
    (mem_sdiff.mpr ⟨sw a ha,by simp [aj,ak]⟩) (mem_sdiff.mpr ⟨sw b hb,by simp [bj,bk]⟩)
    (by rw [g.demand (sw a ha)]; simp [neigh,filter_insert,filter_singleton,
        mt Adj.symm nja,mt Adj.symm nka,f.unit _ ha])
    (by rw [g.demand (sw b hb)]; simp [neigh,filter_insert,filter_singleton,
        mt Adj.symm njb,mt Adj.symm nkb,f.unit _ hb]) ab
  simp [boost,f.spoke a ha] at h1
  omega

private lemma Fan.noMin (f : Fan M d z W) (p : Patch M S q d)
    (m : MinSet M S (insert z W) d 0) (cap : ∀ i ∈ S, q i ≤ 7)
    (h4 : 4 ≤ W.card) (hp : pot M d S ≤ 15) (hn : 2 * pot M d S ≤ 22 + W.card) :
    False := by
  obtain ⟨hz,sub⟩ := insert_subset_iff.mp m.sub
  have compare (v) (hv : v ∈ W) := f.compare p m cap hp h4 (by omega) hv
  have dz : W.card + q z ≤ 12 := by
    have he := p.eq z hz
    rw [dem,f.center] at he
    have := card_le_card (show W ⊆ neigh M S z from
      fun v hv => mem_filter.mpr ⟨sub hv,f.spoke _ hv⟩)
    omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨k,hk,e,_⟩ := f.mate j hj
  obtain ⟨a,ha,b,hb,ab,aj,ak,bj,bk,nja,njb,nka,nkb⟩ := f.other h4 hj hk e
  obtain ⟨low,cl,le⟩ := f.rim p m cap hj
  have leZ := compare j hj
  let E := extN M S (insert z W) j
  have hout : ∃ i ∈ E, ¬ M.Y.Adj z i := by
    by_contra! hall
    let C := insert z (insert j E)
    have hcl : M.Y.IsClique (↑C : Set M.Vert) := by
      unfold C
      rw [coe_insert]
      apply (isClique_insert_of_notMem (by
        rw [mem_coe,mem_insert]
        exact not_or.mpr ⟨(f.spoke j hj).ne,fun h => (memExt.mp h).2.1 (mem_insert_self ..)⟩)).mpr
      refine ⟨closedClique cl,fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl|hi
      · exact f.spoke _ hj
      · exact hall _ hi
    have count : C.card + q j = 11 := by
      have h := f.outCount p m.sub hj
      unfold C E
      rw [card_insert_of_notMem (fun h => (memExt.mp ((mem_insert.mp h).resolve_left
        (f.spoke j hj).ne)).2.1 (mem_insert_self ..)),
        card_insert_of_notMem (fun h => (memExt.mp h).2.2.ne rfl)]
      omega
    have cost := cliqueCost (B := C) p (insert_subset hz (insert_subset (sub hj)
      (show E ⊆ S from fun _ hi => (memExt.mp hi).1))) hcl (a := q j) (by
        intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact leZ
        rcases mem_insert.mp hi with rfl|hi
        · exact le_rfl
        exact le _ hi)
    have hc := costFour count (by have := cap j (sub hj); omega) (cliqueBound M C hcl)
    have hm : W.erase j ⊆ S \ C := by
      intro i hi
      obtain ⟨ne,hi⟩ := mem_erase.mp hi
      refine mem_sdiff.mpr ⟨sub hi,fun h => ?_⟩
      rcases mem_insert.mp h with h|h
      · exact (f.spoke i hi).ne' h
      exact (memExt.mp ((mem_insert.mp h).resolve_left ne)).2.1 (mem_insert_of_mem hi)
    have hl := card_le_card hm
    rw [card_erase_of_mem hj] at hl
    have := (p.floor (S \ C) sdiff_subset).2 (by omega)
    change _ ≤ _ - pot M d (S \ C) at cost
    omega
  obtain ⟨i,hi,ni⟩ := hout
  have qi := le i hi
  obtain ⟨hi,iout,ei⟩ := memExt.mp hi
  have qi5 := m.out p (card_pos.mpr ⟨z,hz⟩) hi iout
  have iz : i ≠ z := fun h => iout (h.symm ▸ mem_insert_self ..)
  have io : i ∉ W := fun h => iout (mem_insert_of_mem h)
  let T := (S.erase z).erase i
  have sw (v) (hv : v ∈ W) : v ∈ T := mem_erase.mpr
    ⟨fun h => io (h ▸ hv),mem_erase.mpr ⟨(f.spoke v hv).ne',sub hv⟩⟩
  obtain ⟨ho,_,A,ja,g⟩ := paired (p.fail ⟨z,hz⟩) p.small.le
    (fun v hv => (cap v hv).trans (by decide)) p.eq p.bound (sub hj) (f.unit _ hj)
    hz hi (f.spoke _ hj).symm ei.symm iz.symm ni
    (by have := cap z hz; omega) (fun v hv => Or.inl (cap v hv))
  rw [← p.total] at ho
  have ka := g.step k (sw k hk) (by rw [f.unit _ hk]; exact_mod_cast oneN ja e.symm)
  have ht := g.cost
  rw [ho] at ht
  have haS := (g.sub.trans (erase_subset _ _)).trans (erase_subset _ _)
  have h9 := floorTwo p haS ja ka e.ne
  have pair : A = {j,k} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ja (singleton_subset_iff.mpr ka))
    rw [card_pair e.ne]
    by_contra! h3
    have := (p.floor A haS).2 h3
    omega
  subst A
  let Q := boost M (boost M q z) i
  let B := T \ {j,k}
  have pp : Patch M B Q (dem M B Q) := g.patch
  have val : pot M (dem M B Q) B ≤ pot M d S - 1 := by
    rw [pp.total]
    have h := g.total
    rw [ho] at h
    exact h.le.trans (by omega)
  have qa : 3 ≤ Q a := by
    have := (f.rim p m cap ha).1
    simp only [Q,boost,f.spoke a ha,↓reduceIte]
    omega
  have am : a ∈ B := mem_sdiff.mpr ⟨sw a ha,by simp [aj,ak]⟩
  have bm : b ∈ B := mem_sdiff.mpr ⟨sw b hb,by simp [bj,bk]⟩
  have unit (v) (hv : v ∈ W) (nj : ¬ M.Y.Adj j v) (nk : ¬ M.Y.Adj k v) :
      dem M B Q v = 1 := by
    rw [g.demand (sw v hv)]
    simp [neigh,filter_insert,filter_singleton,mt Adj.symm nj,mt Adj.symm nk,f.unit _ hv]
  have ca := unit a ha nja nka
  have cb := unit b hb njb nkb
  have count : B.card + 4 = S.card := by
    have := g.size
    unfold B T
    rw [card_sdiff_of_subset g.sub,card_pair e.ne,card_erase_of_mem (mem_erase.mpr ⟨iz,hi⟩),
      card_erase_of_mem hz]
    have := f.large p m hj
    have := cap j (sub hj)
    omega
  by_cases h13 : pot M d S ≤ 13
  · have := f.size13 p m cap (by omega) h4
    have := tightEdge pp (by omega) (by omega) am bm ca cb ab
    omega
  have cap' (v) (hv : v ∈ B) : Q v ≤ 7 := by
    have hm := mem_sdiff.mp hv
    have hv' := mem_of_mem_erase (mem_of_mem_erase hm.1)
    have q5 : q v ≤ 5 := by
      by_cases hw : v ∈ W
      · have := compare v hw
        by_cases h : pot M d S = 15
        · omega
        exact (f.light p m.sub cap (by omega) h4 hw).trans (by decide)
      exact m.out p (card_pos.mpr ⟨z,hz⟩) hv' (by simp [hw,(mem_erase.mp (mem_of_mem_erase hm.1)).1])
    exact (boost_le M _ i v).trans (Nat.succ_le_succ ((boost_le M q z v).trans
      (Nat.succ_le_succ q5)))
  let W' := (W.erase j).erase k
  have hr : 4 ≤ W'.card := by
    unfold W'
    rw [card_erase_of_mem (mem_erase.mpr ⟨e.ne',hk⟩),card_erase_of_mem hj]
    omega
  obtain ⟨r,hr,s,hs,rs,ra,_,sa,_,nr,ns,_⟩ := (f.rest hj hk e).other hr
    (mem_erase.mpr ⟨ak,mem_erase.mpr ⟨aj,ha⟩⟩) (mem_erase.mpr ⟨bk,mem_erase.mpr ⟨bj,hb⟩⟩) ab
  have incl : W' ⊆ B := by
    intro v hv
    simp only [W',mem_erase] at hv
    exact mem_sdiff.mpr ⟨sw v hv.2.2,by simp [hv.1,hv.2.1]⟩
  have := charged pp (by omega) cap' am bm ca cb ab (incl hr) (incl hs) rs.ne ra sa nr ns
  omega

-- Induct on the number of edges. Removing a vertex of high charge
-- permits a smaller fan in a restriction of lower potential.
private lemma noFan (n : ℕ) (f : Fan M d z W) (p : Patch M S q d)
    (sub : insert z W ⊆ S) (h : W.card = 2 * n) (lo : 2 ≤ n) (hi : n ≤ 4)
    (hp : pot M d S ≤ 11 + n) : False := by
  induction n using Nat.strong_induction_on generalizing S q W with
  | ind n ih =>
    obtain ⟨T,_,b,p',m,ht,_⟩ := minimize p sub (Nat.zero_le _) (by
      intro T hT m h' v hv
      have hsize := card_le_card m.sub
      rw [card_insert_of_notMem f.out] at hsize
      have := (p.floor _ ((erase_subset v T).trans hT)).2
        (by rw [card_erase_of_mem hv]; omega)
      omega)
    have size := card_le_card m.sub
    rw [card_insert_of_notMem f.out] at size
    apply f.noMin p' m _ (by omega) (by omega) (by omega)
    intro i hv
    by_cases ho : i ∈ insert z W
    · rcases mem_insert.mp ho with rfl|hj
      · have hdeg := p'.eq i hv
        rw [dem,f.center] at hdeg
        have hN := card_le_card (show W ⊆ neigh M T i from fun w hw =>
          mem_filter.mpr ⟨m.sub (mem_insert_of_mem hw),f.spoke _ hw⟩)
        have := chargeSmall p' (by omega) hv
        omega
      by_contra! h8
      have := chargeSmall p' (by omega) hv
      obtain ⟨k,hk,e,_⟩ := f.mate i hj
      have h1 := potErase p' hv
      obtain ⟨q',p'',_⟩ := shrinkSmall p' (erase_subset i T)
        (by rw [card_erase_of_mem hv]; omega) (by omega)
      apply ih (n-1) (by omega) (f.rest hj hk e) p''
      · refine insert_subset (mem_erase.mpr ⟨(f.spoke _ hj).ne,m.sub (mem_insert_self ..)⟩) ?_
        intro w hw
        have h := mem_of_mem_erase hw
        exact mem_erase.mpr ⟨(mem_erase.mp h).1,m.sub (mem_insert_of_mem (mem_of_mem_erase h))⟩
      · rw [card_erase_of_mem (mem_erase.mpr ⟨e.ne',hk⟩),card_erase_of_mem hj]; omega
      all_goals omega
    exact (m.out p' (by omega) hv ho).trans (by decide)

private lemma noEdges (R : ProperChargedRestriction M) (n : ℕ)
    (z : R.FVert) (j k : Fin n → R.FVert) (hn : n = 2 ∨ n = 3 ∨ n = 4)
    (hh : R.H ≤ 11 + n) (hz : R.IsCDouble z)
    (he : ∀ m, R.IsCUnit (j m) ∧ R.IsCUnit (k m) ∧ R.F.Adj (j m) (k m) ∧
      R.F.Adj z (j m) ∧ R.F.Adj z (k m))
    (ha : ∀ i l, i ≠ l → IsAnticomplete R.F {j i,k i} {j l,k l}) : False := by
  classical
  let g := fun a : Fin n × Bool => if a.2 then (j a.1).val else (k a.1).val
  let W := univ.image g
  have mem (a : Fin n × Bool) : g a ∈ W := mem_image_of_mem g (mem_univ _)
  have adj (i : Fin n) (b : Bool) : M.Y.Adj (g (i,b)) (g (i,!b)) := by
    cases b
    · exact (he i).2.2.1.symm
    · exact (he i).2.2.1
  have diff (i l : Fin n) (b c : Bool) (a : M.Y.Adj (g (i,b)) (g (l,c))) : i = l := by
    by_contra h
    cases b <;> cases c
    · exact ha i l h (Set.mem_insert_of_mem _ rfl) (Set.mem_insert_of_mem _ rfl) a
    · exact ha i l h (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _) a
    · exact ha i l h (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) a
    · exact ha i l h (Set.mem_insert _ _) (Set.mem_insert _ _) a
  have inj : Function.Injective g := by
    rintro ⟨i,b⟩ ⟨l,c⟩ h
    have h' := adj i b
    rw [h] at h'
    obtain rfl := diff l i c (!b) h'
    cases b <;> cases c <;> first | rfl | exact ((adj _ true).ne h).elim | exact ((adj _ false).ne h).elim
  have f : Fan M (demands R) z.val W := by
    refine ⟨(deq R z).trans hz,?_,?_,?_⟩
    · intro v hv
      obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hv
      cases b
      · exact (deq R _).trans (he i).2.1
      · exact (deq R _).trans (he i).1
    · intro v hv
      obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hv
      cases b
      · exact (he i).2.2.2.2
      · exact (he i).2.2.2.1
    · intro v hv
      obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hv
      refine ⟨_,mem _,adj i b,?_⟩
      intro w hw e
      obtain ⟨⟨l,c⟩,_,rfl⟩ := mem_image.mp hw
      obtain rfl := diff i l b c e
      cases b <;> cases c <;> first | rfl | exact (e.ne rfl).elim
  refine noFan n f (original R) (insert_subset z.property ?_) ?_ (by omega) (by omega)
    (by rwa [originalH])
  · intro v hv
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hv
    cases b
    · exact (k i).property
    · exact (j i).property
  · simp [W,card_image_of_injective _ inj,Fintype.card_prod,Nat.mul_comm]

private lemma separate (R : ProperChargedRestriction M) (hs : 9 ≤ R.fVerts.card) (hh : R.H ≤ 13)
    (a b c e : R.FVert) (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hc : R.IsCUnit c)
    (he : R.IsCUnit e) (ab : R.F.Adj a b) (ce : R.F.Adj c e)
    (ac : a ≠ c) (ae : a ≠ e) (bc : b ≠ c) (be : b ≠ e) :
    IsAnticomplete R.F {a,b} {c,e} := by
  classical
  let G := R.F.induce (R.cUnits : Set R.FVert)
  have lift (v) (h : R.IsCUnit v) : v ∈ R.cUnits := mem_filter.mpr ⟨mem_univ _,h⟩
  let A : ↥R.cUnits := ⟨a,lift a ha⟩
  let B : ↥R.cUnits := ⟨b,lift b hb⟩
  let C : ↥R.cUnits := ⟨c,lift c hc⟩
  let E : ↥R.cUnits := ⟨e,lift e he⟩
  intro i hi j hj h
  have ar : G.Reachable A B := (show G.Adj A B from ab).reachable
  have cr : G.Reachable C E := (show G.Adj C E from ce).reachable
  have r : G.Reachable A C := by
    rcases hi with rfl|hi <;> rcases hj with rfl|hj
    · exact (show G.Adj A C from h).reachable
    · rw [Set.mem_singleton_iff] at hj
      subst j
      exact (show G.Adj A E from h).reachable.trans cr.symm
    · rw [Set.mem_singleton_iff] at hi
      subst i
      exact ar.trans (show G.Adj B C from h).reachable
    · rw [Set.mem_singleton_iff] at hi hj
      subst i j
      exact ar.trans ((show G.Adj B E from h).reachable.trans cr.symm)
  let F := G.connectedComponentMk A
  let U := {u : ↥R.cUnits // G.connectedComponentMk u = F}
  let L : Finset U := {⟨A,rfl⟩,⟨B,ConnectedComponent.sound ar.symm⟩,
    ⟨C,ConnectedComponent.sound r.symm⟩,⟨E,ConnectedComponent.sound (r.trans cr).symm⟩}
  have hL : L.card = 4 := by
    unfold L
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
      simp only [mem_insert,mem_singleton,not_or]
    all_goals
      repeat' apply And.intro
    all_goals
      intro eq
      have h' := congrArg (fun i : U => i.val.val) eq
      simp only [A,B,C,E] at h'
      first | exact ab.ne h' | exact ce.ne h' | contradiction
  have hle : Nat.card U ≤ 3 := (excess_thirteen_unit_component_le_three M R hs hh).1 F
  have h4 := card_le_univ L
  rw [Nat.card_eq_fintype_card] at hle
  omega

private lemma endPairs (R : ProperChargedRestriction M) (hs : 9 ≤ R.fVerts.card)
    (hh : R.H ≤ 13) (z a b c e : R.FVert) (hz : 2 ≤ R.cDemand z)
    (ha : R.IsCUnit a) (hb : R.IsCUnit b) (hc : R.IsCUnit c) (he : R.IsCUnit e)
    (ab : R.F.Adj a b) (ce : R.F.Adj c e) (za : R.F.Adj z a) (zb : R.F.Adj z b)
    (zc : R.F.Adj z c) (ze : R.F.Adj z e) (ac : a ≠ c) (ae : a ≠ e) (bc : b ≠ c) (be : b ≠ e) :
    IsAnticomplete R.F {a,b} {c,e} ∧ 3 ≤ R.cDemand z := by
  have h := separate R hs hh a b c e ha hb hc he ab ce ac ae bc be
  refine ⟨h,?_⟩
  by_contra! hl
  apply noEdges R 2 z (fun i => if i = 0 then a else c) (fun i => if i = 0 then b else e)
    (by simp) (by omega) (show R.cDemand z = 2 by omega)
  · intro m
    split
    · exact ⟨ha,hb,ab,za,zb⟩
    · exact ⟨hc,he,ce,zc,ze⟩
  · intro m n ne
    split_ifs <;> first | omega | exact fun _ hi _ hj e => h hj hi e.symm

-- Count distinct labels of noncentral spokes around x in one layer.
-- Moving back along the rotation preserves a label until a broken face or
-- a center is reached. A full circuit with no such stop has just one label.
private lemma planarCount (C : TwoLayerCompletion M) (l : Fin 2) (x : M.Vert)
    (L : M.Vert → Finset M.Vert)
    (step : ∀ i j, M.Y.Adj x i → M.Y.Adj x j → ¬ M.IsCenterVert i → ¬ M.IsCenterVert j →
      M.Y.Adj i j → L i = L j) :
    let N := (C.layerGraph l).neighborFinset x
    ((N.filter (fun i => ¬ M.IsCenterVert i)).image L).card ≤
      max 1 (C.fLayer l x + (N.filter M.IsCenterVert).card) := by
  classical
  intro N
  let T := C.tri l
  let G := C.layerGraph l
  let F := univ.filter (fun d : T.graph.Dart => d.fst = x ∧ G.Adj d.fst d.snd)
  let H := F.filter (C.IsWhollyOriginalDart l)
  let B := F \ H
  let Z := N.filter M.IsCenterVert
  let I := (N.filter (fun i => ¬ M.IsCenterVert i)).image L
  have fg : F.card = deg G x := by
    rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree]
    apply card_bij (fun d _ => d.snd)
    · intro d hd
      obtain ⟨e,h⟩ := (mem_filter.mp hd).2
      rw [mem_neighborFinset,← e]
      exact h
    · intro d hd e he h
      exact Dart.ext _ _ (Prod.ext
        (((mem_filter.mp hd).2.1).trans (mem_filter.mp he).2.1.symm) h)
    · intro y hy
      have ha := (mem_neighborFinset _ _ _).mp hy
      exact ⟨⟨(x,y),C.layer_le_tri l ha⟩,mem_filter.mpr ⟨mem_univ _,rfl,ha⟩,rfl⟩
  have bh : B.card = C.fLayer l x := by
    rw [card_sdiff_of_subset (filter_subset _ _),fg,TwoLayerCompletion.fLayer,
      TwoLayerCompletion.whollyOriginalFacesAt,Nat.card_eq_fintype_card,Fintype.card_subtype]
    apply congrArg (fun n => deg G x - n)
    apply congrArg Finset.card
    ext d
    simp only [F,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  let D0 := F.filter (fun d => M.IsCenterVert d.snd)
  have zle : D0.card ≤ Z.card := by
    apply card_le_card_of_injOn (fun d => d.snd)
    · intro d hd
      obtain ⟨hd,hc⟩ := mem_filter.mp hd
      obtain ⟨e,h⟩ := (mem_filter.mp hd).2
      exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (e ▸ h),hc⟩
    intro a ha b hb h
    exact Dart.ext _ _ (Prod.ext
      (((mem_filter.mp (mem_filter.mp ha).1).2.1).trans
        (mem_filter.mp (mem_filter.mp hb).1).2.1.symm) h)
  let R := T.map.rot
  let O := (B.image fun d => L d.snd) ∪ (D0.image fun d => L (R d).snd)
  have hO : O.card ≤ C.fLayer l x + Z.card :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans bh.le)
      (card_image_le.trans zle))
  by_cases h : I ⊆ O
  · exact (card_le_card h).trans (hO.trans (le_max_right _ _))
  obtain ⟨a,ha,ho⟩ := not_subset.mp h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hi,nc⟩ := mem_filter.mp hi
  have ei := (mem_neighborFinset _ _ _).mp hi
  let d : T.graph.Dart := ⟨(x,i),C.layer_le_tri l ei⟩
  have le : G ≤ M.Y := by
    rw [← C.layers_sup]
    unfold G
    fin_cases l
    · exact le_sup_left
    · exact le_sup_right
  have orbit (n : ℕ) :
      let e := (R⁻¹ ^ n) d
      e ∈ F ∧ ¬ M.IsCenterVert e.snd ∧ L e.snd = L i := by
    induction n with
    | zero => exact ⟨mem_filter.mpr ⟨mem_univ _,rfl,ei⟩,nc,rfl⟩
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      let e := (R⁻¹ ^ n) d
      obtain ⟨he,ne,eq⟩ := ih
      have hw : C.IsWhollyOriginalDart l e := by
        by_contra hn
        exact ho (mem_union_left _ (mem_image.mpr
          ⟨e,mem_sdiff.mpr ⟨he,fun h => hn (mem_filter.mp h).2⟩,eq⟩))
      let f := C.facePerm l
      have src (a) : (f a).fst = a.snd := T.map.rot_fst a.symm
      have cube : f (f (f e)) = e := T.facePerm_cubed e
      have inv : R⁻¹ e = (f (f e)).symm := R.injective (by rw [show R (R⁻¹ e) = e from R.apply_symm_apply e]; exact cube.symm)
      have ex : e.fst = x := (mem_filter.mp he).2.1
      have end' : (f (f e)).snd = x := by rw [← src,cube,ex]
      have hm : R⁻¹ e ∈ F := by
        rw [inv]
        exact mem_filter.mpr ⟨mem_univ _,end',hw.2.2.symm⟩
      have hn : ¬ M.IsCenterVert (R⁻¹ e).snd := by
        intro hc
        apply ho
        exact mem_union_right _ (mem_image.mpr
          ⟨R⁻¹ e,mem_filter.mpr ⟨hm,hc⟩,by rw [show R (R⁻¹ e) = e from R.apply_symm_apply e]; exact eq⟩)
      refine ⟨hm,hn,Eq.trans (step _ _ ?_ ?_ hn ne ?_) eq⟩
      · rw [inv]
        exact le (show G.Adj x (f (f e)).fst by rw [← end']; exact hw.2.2.symm)
      · exact le (show G.Adj x e.snd by rw [← ex]; exact hw.1)
      · rw [inv]
        change M.Y.Adj (f (f e)).fst e.snd
        rw [src,← src e]
        exact le hw.2.1.symm
  refine le_trans (b := 1) (card_le_one_iff_subset_singleton.mpr ⟨L i,?_⟩) (le_max_left _ _)
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  let e : T.graph.Dart := ⟨(x,j),C.layer_le_tri l ((mem_neighborFinset _ _ _).mp
    (mem_filter.mp hj).1)⟩
  obtain ⟨n,hn⟩ := (T.map.rot_single_cycle e d rfl).exists_nat_pow_eq
  have eq : (R⁻¹ ^ n) d = e := by
    rw [inv_pow,← hn]
    exact (R ^ n).symm_apply_apply e
  have h := (orbit n).2.2
  rw [eq] at h
  exact mem_singleton.mpr h

end
namespace Four

-- Adapt the two-mark and four-path arguments of Local.DoubleComponents.
-- Work with the same patches as above to test a three-mark deletion.
section
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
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

private noncomputable def bit (G : SimpleGraph V) (x y : V) : ℕ :=
  if G.Adj x y then 1 else 0

omit [Fintype V] in
private lemma bit_swap (G : SimpleGraph V) (x y : V) : bit G x y = bit G y x := by
  simp only [bit, adj_comm]

private lemma deg_compl [DecidableEq V] (G : SimpleGraph V) (B : Finset V) (v : V) :
    degIn G B v + degIn G (univ \ B) v = deg G v := by
  rw [← deg_univ]
  simp only [degIn_sum]
  rw [add_comm, sum_sdiff (subset_univ B)]

private lemma deg_mon (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) (i : V) :
    degIn G A i ≤ degIn G B i := by
  simp only [degIn_sum]
  exact sum_le_sum_of_subset h

end
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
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
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma pos_demand (i : M.Vert) : 1 ≤ M.demand i :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M |>.2.2.2.1 i).1

private lemma load_five (i : M.Vert) : M.load i ≤ 5 :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M |>.2.2.2.1 i).2.2

private lemma upper : M.excess ≤ 11 :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1

private def FailsOff (B : Finset M.Vert) (q : M.Vert → ℕ) : Prop :=
  failsOn M (univ \ B) q

private lemma pot_floor (A : Finset M.Vert) (ha : A.card < M.verts.card)
    (hn : A.Nonempty) : (excessCapK A.card : ℤ) < M.potential A :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1 A hn ha

-- The last three vertices of a four-step release cannot be a non-clique
-- of residual units, or contain a residual double.
set_option maxHeartbeats 750000 in
private lemma squeeze (x r s t b c d : M.Vert) (hu : M.IsIsolatedUnit x)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hr : M.Y.Adj x r) (hs : M.Y.Adj x s)
    (hb : M.IsDoubleVert b) (hc : M.IsDoubleVert c) (hd : M.IsDoubleVert d)
    (hxb : M.Y.Adj x b) (hxc : M.Y.Adj x c)
    (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d) (hbd : b ≠ d)
    (hbase : ¬ M.Y.Adj b d ∨ ¬ M.Y.Adj x d)
    (hbt : M.Y.Adj b t) (hbs : M.Y.Adj b s)
    (hst : s ≠ t)
    (A : Finset M.Vert) (hx : x ∈ A) (hb' : b ∈ A) (hc' : c ∈ A) (hd' : d ∈ A)
    (hr' : r ∉ A) (hs' : s ∉ A) (ht' : t ∉ A) (hp : M.potential A ≤ 17) : False := by
  classical
  have hdx : d ≠ x := fun h => by
    have h1 : M.demand x = 1 := hu.1
    have h2 : M.demand x = 2 := h ▸ hd
    omega
  have ha : 4 ≤ A.card := by
    have h := card_le_card (show ({x,b,c,d} : Finset M.Vert) ⊆ A by
      simp only [insert_subset_iff,singleton_subset_iff,hx,hb',hc',hd',and_self])
    simpa [hxb.ne,hxc.ne,hdx.symm,hbc.ne,hbd,hcd.ne] using h

  let T := (univ.erase r).erase s
  let S := T.erase x
  let q := boost M (boost M M.load r) s
  let F := A.erase x
  have xt : x ∈ T := by simp [T,hr.ne,hs.ne]
  have lt : T.card < M.verts.card := (card_erase_lt_of_mem (by simp [hrs.symm])).trans
    ((card_erase_lt_of_mem (mem_univ _)).trans_le (sizeUniv M).le)
  have ls := (card_erase_lt_of_mem xt).trans lt
  have sub : F ⊆ S := erase_subset_erase _ (avoid (avoid (subset_univ _) hr') hs')
  obtain ⟨cost,fail,_⟩ := pairY hu.1 hr hs hrs hn
  rw [overAll] at cost
  have eq (i) : dem M T q i = M.demand i := by
    rw [demErase (by simp [hrs.symm]),demErase (mem_univ r),ambient]
  have de (i) : dem M S q i = M.demand i - if M.Y.Adj x i then 1 else 0 := by
    rw [demDrop xt,eq]
  have cap (i) : q i ≤ 9 := by
    have := loadBound M i
    simp only [q,boost]
    split_ifs <;> omega
  have bd (i) (_ : i ∈ S) : dem M S q i ≤ (deg D i.val : ℤ) - 10 := by
    rw [de]
    have := ceiling M i
    split <;> omega
  have pos (i) (_ : i ∈ S) : 1 ≤ dem M S q i := by
    rw [de]
    have := pos_demand M i
    split
    · next e =>
      have : M.demand i ≠ 1 := fun h => hu.2 i h e
      omega
    · omega
  have p : Patch M S q (dem M S q) := by
    refine ⟨ls,fun i _ => (cap i).trans (by decide),bd,pos,fun _ _ => rfl,
      noPayOfFail fail ls (fun i _ => cap i) bd pos ?_⟩
    intro Z hz hsz
    have ht := hz.trans (erase_subset _ _)
    have h3 : 3 ≤ (T \ Z).card := by
      rw [card_sdiff_of_subset ht]
      unfold S at hsz
      rw [card_erase_of_mem xt] at hsz
      omega
    have pl := baseFloor M (T \ Z) ((card_le_card sdiff_subset).trans_lt lt)
      (card_pos.mp (by omega))
    have h := potComplement M q T (T \ Z) sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self ht,show dem M T q = M.demand from funext eq] at h
    change over M q T = _ at cost
    have := height M
    unfold excessCapK at pl
    omega
  have sz : 3 ≤ F.card := by unfold F; rw [card_erase_of_mem hx]; omega
  have small : pot M (dem M S q) F ≤ 12 := by
    have h := potInsert (M := M) M.demand (notMem_erase x A)
    rw [insert_erase hx,show M.demand x = 1 from hu.1] at h
    have sm : ∑ i ∈ F, dem M S q i = (∑ i ∈ F, M.demand i) - (neigh M F x).card := by
      simp only [de,sum_sub_distrib,neigh,card_filter,Nat.cast_sum,Nat.cast_ite,
        Nat.cast_one,Nat.cast_zero]
    change pot M M.demand A ≤ 17 at hp
    unfold pot
    rw [sm]
    unfold pot at h hp
    unfold F neigh at *
    omega
  obtain ⟨w,p',le⟩ := shrink p sub (by
    intro i hi
    have g := p.floor _ ((erase_subset i F).trans sub)
    rw [card_erase_of_mem hi] at g
    rcases sz.eq_or_lt with h|h
    · have := g.1 (by omega)
      omega
    · have := g.2 (by omega)
      omega)
  have ib : b ∈ F := mem_erase.mpr ⟨hxb.ne',hb'⟩
  have ic : c ∈ F := mem_erase.mpr ⟨hxc.ne',hc'⟩
  have id : d ∈ F := mem_erase.mpr ⟨hdx,hd'⟩
  have big : 9 ≤ F.card := by
    by_contra! h8
    obtain ⟨units,cl⟩ := smallTight p' sz (by omega) small
    rcases hbase with h|h
    · exact h (cl ib id hbd)
    · have := units d id
      simp [de,h,show M.demand d = 2 from hd] at this
  have bound := tightEdge p' big small ib ic
    (by simp [de,hxb,show M.demand b = 2 from hb])
    (by simp [de,hxc,show M.demand c = 2 from hc]) hbc
  have e : dem M F w b = dem M S q b := p'.eq _ ib
  have h := diffNeigh M sub b
  have l : 2 ≤ (neigh M (S \ F) b).card + q b := by
    have e' := diffNeigh M (show F ⊆ univ from subset_univ F) b
    have g := ambient M b
    have g' := de b
    have vx : 3 ≤ (neigh M (univ \ F) b).card := by
      have hj : ({x,s,t} : Finset M.Vert) ⊆ neigh M (univ \ F) b := by
        simp only [insert_subset_iff,singleton_subset_iff,neigh,F,mem_filter,mem_sdiff,mem_univ,mem_erase,hs',ht',hxb.symm,hbs,hbt]; simp
      have hxt : x ≠ t := fun h => ht' (h ▸ hx)
      simpa [hs.ne,hxt,hst] using card_le_card hj
    unfold dem at g g'
    omega
  unfold dem at e
  omega

end
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
private lemma fail_int {W : Type*} [Fintype W] (G : SimpleGraph W) (a : W → ℕ)
    (h : GraphCapFailsInt G (fun i => a i)) : GraphCapFails G a := by
  intro ω α ha
  rcases h ω with ⟨v,hv⟩|hf
  · exact (Int.natCast_nonneg _).not_gt hv |>.elim
  exact hf α fun i => Int.ofNat_le.mpr (ha i)

private lemma initial : FailsOff M ∅ M.load := by
  simpa only [FailsOff,sdiff_empty] using failAll M

private lemma omit_clique (B : Finset M.Vert) (a : M.Vert) (K : Finset M.Vert)
    (hc : B.card ≤ 2) (ha : a ∉ B) (hK : K.card ≤ 2)
    (hcl : M.Y.IsClique (K : Set M.Vert))
    (hk : ∀ i ∈ K, M.Y.Adj a i ∧ M.load a + degIn M.Y B a < M.load i + degIn M.Y B i)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i)) :
    FailsOff M (insert a B) (fun i => M.load i + degIn M.Y (insert a B) i -
      if i ∈ K then 1 else 0) := by
  let q := fun i => M.load i + degIn M.Y B i
  have bd (i) (_ : i ∈ univ \ B) : q i ≤ 9 := by
    have := loadBound M i
    have ht : degIn M.Y B i ≤ B.card := by rw [degIn_sum,← card_filter]; exact card_filter_le _ _
    unfold q
    omega
  have h := single hf bd (mem_sdiff.mpr ⟨mem_univ a,ha⟩) K hK hcl hk
  have sets : univ \ insert a B = (univ \ B).erase a := by ext; simp
  have eq (i) : M.load i + degIn M.Y (insert a B) i - (if i ∈ K then 1 else 0) =
      omitQ (boost M q a) K i := by
    rw [degIn_sum,sum_insert ha,← degIn_sum,adj_comm M.Y i a]
    simp only [omitQ,boost,q]
    omega
  rw [FailsOff,sets]
  simp_rw [eq]
  exact h

private lemma delete_two (r s : M.Vert) (h : r ≠ s) :
    FailsOff M {r,s} (fun i => M.load i + degIn M.Y {r,s} i) := by
  have h₁ := omit_clique M ∅ s ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simpa only [degIn_sum,sum_empty,add_zero] using initial M)
  have h₂ := omit_clique M {s} r ∅ (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    (by simpa using h₁)
  simpa using h₂

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma cascade (B K : Finset M.Vert) (hc : B.card ≤ 3) (hn : B.Nonempty)
    (hk : ∀ i ∈ K, ∃ j ∈ B, M.Y.Adj i j)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i - if i ∈ K then 1 else 0)) :
    ∃ A U : Finset M.Vert, U ⊆ A ∧ Disjoint A B ∧ A.card < M.verts.card ∧
      M.potential A ≤ 6 * (B.card : ℤ) - 1 ∧
      (∀ i, i ∉ B → M.demand i ≤ (degIn M.Y U i : ℤ) + (if i ∈ K then 1 else 0) → i ∈ U) := by
  classical
  let S := univ \ B
  let q := fun i => M.load i + degIn M.Y B i
  have eq (i) : dem M S q i = M.demand i := by
    have h := deg_compl M.Y B i
    rw [SliceTools.degIn_card M.Y (univ \ B)] at h
    unfold dem q S neigh LoadedMinFailure.demand
    omega
  have lt : S.card < M.verts.card := by
    rw [← sizeUniv]
    exact card_lt_card (sdiff_ssubset (subset_univ _) hn)
  have bd (i) : q i ≤ 9 := by
    have := loadBound M i
    have ht : degIn M.Y B i ≤ B.card := by rw [degIn_sum,← card_filter]; exact card_filter_le _ _
    unfold q
    omega
  obtain ⟨A,ha,_,_,_,_,hp,step⟩ := test hf Subset.rfl lt (q := q)
    (fun i _ => Nat.sub_le ..) (fun i _ => eq i) (fun i _ => ceiling M i)
    (cap9 fun i _ => (Nat.sub_le ..).trans (bd i))
  refine ⟨A,A,Subset.rfl,Finset.disjoint_left.mpr (fun _ hi => (mem_sdiff.mp (ha hi)).2),
    (card_le_card ha).trans_lt lt,?_,?_⟩
  · have h := potComplement M M.load univ S (subset_univ _)
    rw [show dem M univ M.load = M.demand from funext (ambient M),overAll,
      show univ \ S = B from Finset.sdiff_sdiff_eq_self (subset_univ _),
      ← show dem M S q = M.demand from funext eq, potFull] at h
    have hb : 0 ≤ ∑ i ∈ B, (M.load i : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
    have := height M
    unfold over at h hp
    unfold S at h
    change pot M M.demand A ≤ _
    omega
  intro i hi hh
  apply step i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
  intro _
  rw [SliceTools.degIn_card] at hh
  change M.demand i ≤ ((neigh M A i).card : ℤ) + (q i : ℤ) - (omitQ q K i : ℤ)
  by_cases h : i ∈ K
  · obtain ⟨j,hj,e⟩ := hk i h
    have hu := deg_mon M.Y (singleton_subset_iff.mpr hj) i
    rw [degIn_sum,sum_singleton,ite_eq_left e] at hu
    simp only [neigh,q,omitQ,h,↓reduceIte] at hh ⊢
    omega
  · simpa [neigh,omitQ,h] using hh

private lemma one_deg {U : Finset M.Vert} {i j : M.Vert} (hj : j ∈ U)
    (h : M.Y.Adj i j) : 1 ≤ degIn M.Y U i := by
  have ht := deg_mon M.Y (singleton_subset_iff.mpr hj) i
  rwa [degIn_sum,sum_singleton,ite_eq_left h] at ht

private lemma two_deg {U : Finset M.Vert} {i j k : M.Vert} (hj : j ∈ U) (hk : k ∈ U)
    (hne : j ≠ k) (h : M.Y.Adj i j) (h' : M.Y.Adj i k) : 2 ≤ degIn M.Y U i := by
  have ht := deg_mon M.Y (insert_subset hj (singleton_subset_iff.mpr hk)) i
  rw [degIn_sum,sum_insert (by simp [hne]),sum_singleton,ite_eq_left h,ite_eq_left h'] at ht
  exact ht

private lemma omit_pair (x b r s : M.Vert) (hxb : M.Y.Adj x b) (hr : M.Y.Adj x r)
    (hs : M.Y.Adj x s) (hbs : M.Y.Adj b s)
    (B : Finset M.Vert) (hrB : r ∈ B) (hsB : s ∉ B) (hc : B.card ≤ 2)
    (hn : degIn M.Y B s = 0) (hl : M.load s = 0) (hb : 0 < M.load b + degIn M.Y B b)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i)) :
    FailsOff M (insert s B) (fun i => M.load i + degIn M.Y (insert s B) i -
      if i ∈ ({x,b} : Finset M.Vert) then 1 else 0) := by
  refine omit_clique M B s {x,b} hc hsB (by simp [hxb.ne]) ?_ ?_ hf
  · simp [hxb]
  · have := one_deg M hrB hr
    simp [hl,hn,hs.symm,hbs.symm]
    omega

private lemma pair_chain (x b r s c : M.Vert)
    (hu : M.IsUnitVert x) (hb : M.IsDoubleVert b) (hc : M.IsDoubleVert c)
    (hxb : M.Y.Adj x b) (hxc : M.Y.Adj x c) (hbc : M.Y.Adj b c)
    (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) (hbs : M.Y.Adj b s)
    (hrs : r ≠ s) (hbr : b ≠ r) (hcr : c ≠ r) (hcs : c ≠ s)
    (hf : FailsOff M {s,r} (fun i => M.load i + degIn M.Y {s,r} i -
      if i ∈ ({x,b} : Finset M.Vert) then 1 else 0)) : False := by
  classical
  obtain ⟨A,U,hsub,_,hsize,hp,step⟩ := cascade M {s,r} {x,b} (by simp [hrs.symm]) (by simp)
    (by simp [hs,hbs]) hf
  have hx := step x (by simp [hs.ne,hr.ne]) (by simp [show M.demand x = 1 from hu])
  have hb' := step b (by simp [hbs.ne,hbr]) (by
    have := one_deg M hx hxb.symm
    simp only [show M.demand b = 2 from hb,mem_insert,mem_singleton,or_true,↓reduceIte]
    omega)
  have hc' := step c (by simp [hcs,hcr]) (by
    have := two_deg M hx hb' hxb.ne hxc.symm hbc.symm
    unfold LoadedMinFailure.IsDoubleVert at hc
    omega)
  have hcard : 3 ≤ A.card := by
    have hh := card_le_card (show ({x,b,c} : Finset M.Vert) ⊆ A by
      simp only [insert_subset_iff,singleton_subset_iff,hsub hx,hsub hb',hsub hc',and_self])
    simpa [hxb.ne,hxc.ne,hbc.ne] using hh
  have hl := pot_floor M A hsize ⟨_,hsub hx⟩
  simp [hrs.symm] at hp
  unfold excessCapK at hl
  omega

private lemma propagate_zero (x b r s c : M.Vert)
    (hu : M.IsUnitVert x) (hb : M.IsDoubleVert b) (hc : M.IsDoubleVert c)
    (hxb : M.Y.Adj x b) (hxc : M.Y.Adj x c) (hbc : M.Y.Adj b c)
    (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) (hbs : M.Y.Adj b s)
    (hrs : r ≠ s) (hbr : b ≠ r) (hcr : c ≠ r) (hcs : c ≠ s)
    (hn : ¬ M.Y.Adj r s) (hl : M.load s = 0) : M.load b = 0 := by
  by_contra! h
  apply pair_chain M x b r s c hu hb hc hxb hxc hbc hr hs hbs hrs hbr hcr hcs
  apply omit_pair M x b r s hxb hr hs hbs {r} (by simp) (by simp [hrs.symm]) (by simp)
    (by rw [degIn_sum,sum_singleton,ite_eq_right (fun h => hn h.symm)]) hl (by omega)
  have h₁ := omit_clique M ∅ r ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simpa only [degIn_sum,sum_empty,add_zero] using initial M)
  simpa using h₁

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- A zero-load mark at one end forces contact with the exterior of b.
private lemma contact (x b c d r s t : M.Vert)
    (hu : M.IsIsolatedUnit x) (hb : M.IsDoubleVert b) (hc : M.IsDoubleVert c)
    (hd : M.IsDoubleVert d) (hxb : M.Y.Adj x b) (hxc : M.Y.Adj x c)
    (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d) (hbd : b ≠ d)
    (hbase : (M.Y.Adj x d ∧ ¬ M.Y.Adj b d) ∨ (M.Y.Adj b d ∧ ¬ M.Y.Adj x d))
    (hr : M.Y.Adj x r) (hs : M.Y.Adj x s) (hbs : M.Y.Adj b s)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hl : M.load s = 0)
    (hbr : b ≠ r) (hcr : c ≠ r) (hdr : d ≠ r) (hcs : c ≠ s) (hds : d ≠ s)
    (ht : M.Y.Adj b t) (htx : t ≠ x) (htc : t ≠ c) (htd : t ≠ d)
    (hts : t ≠ s) (htr : t ≠ r) : M.Y.Adj s t := by
  classical
  by_contra hnt
  let B : Finset M.Vert := {r,t}
  have hf := omit_pair M x b r s hxb hr hs hbs B (by simp [B])
    (by simp [B,hrs.symm,hts.symm]) (by simp [B,htr.symm])
    (by rw [degIn_sum,sum_insert (by simp [htr.symm]),sum_singleton,
            ite_eq_right (fun h => hn h.symm),ite_eq_right hnt])
    hl (by have := one_deg M (show t ∈ B by simp [B]) ht; omega) (delete_two M r t htr.symm)
  obtain ⟨A,U,hsub,hdis,_,hp,step⟩ := cascade M (insert s B) {x,b}
    (by simp [B,hrs.symm,hts.symm,htr.symm]) (by simp)
    (by simp [hs,hbs]) hf
  have hx := step x (by simp [B,hs.ne,hr.ne,htx.symm]) (by simp [show M.demand x = 1 from hu.1])
  have hb' := step b (by simp [B,hbs.ne,hbr,ht.ne]) (by
    have := one_deg M hx hxb.symm
    simp only [show M.demand b = 2 from hb,mem_insert,mem_singleton,or_true,↓reduceIte]
    omega)
  have hc' := step c (by simp [B,hcs,hcr,htc.symm]) (by
    have := two_deg M hx hb' hxb.ne hxc.symm hbc.symm
    unfold LoadedMinFailure.IsDoubleVert at hc
    omega)
  have hd' := step d (by simp [B,hds,hdr,htd.symm]) (by
    unfold LoadedMinFailure.IsDoubleVert at hd
    rcases hbase with h|h
    · have := two_deg M hx hc' hxc.ne h.1.symm hcd.symm
      omega
    · have := two_deg M hb' hc' hbc.ne h.1.symm hcd.symm
      omega)
  exact squeeze M x r s t b c d hu hrs hn hr hs hb hc hd hxb hxc hbc hcd hbd
    (hbase.imp And.right And.right) ht hbs hts.symm A (hsub hx) (hsub hb') (hsub hc')
    (hsub hd') (disjoint_right.mp hdis (by simp [B])) (disjoint_right.mp hdis (by simp))
    (disjoint_right.mp hdis (by simp [B])) (by
      rw [show (insert s B).card = 3 by simp [B,hrs.symm,hts.symm,htr.symm]] at hp
      exact hp)
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)
private abbrev DX (x i : M.Vert) := M.IsDoubleVert i ∧ M.Y.Adj x i

private lemma no_extra {x b a c : M.Vert} (hu : M.IsUnitVert x)
    (hb : DX M x b) (ha : M.Y.Adj x a) (hc : M.Y.Adj x c)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hac : a ≠ c) (hn : ¬ M.Y.Adj a c) :
    M.IsIsolatedUnit x ∧ M.load a + M.load c ≤ 1 ∧
    ∀ t, DX M x t → t ≠ a → t ≠ c → ¬ M.Y.Adj b t := by
  obtain ⟨hi,hp,he,_⟩ := master_nonedge_merger_suppression M x b a c ∅ hu hb.1 hb.2
    hac hn ha hc hab.symm hbc (by simp) (by simp)
  exact ⟨hi,by have := upper M; omega,fun t ht hta htc hbt => he t hta htc ht.1 ⟨ht.2,hbt⟩⟩

private lemma exterior {x b a c : M.Vert} (hu : M.IsUnitVert x)
    (hb : DX M x b) (ha : DX M x a) (hc : DX M x c)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hac : a ≠ c) (hn : ¬ M.Y.Adj a c)
    (t : M.Vert) (ht : M.Y.Adj b t) (htx : t ≠ x) (hta : t ≠ a) (htc : t ≠ c) :
    ¬ M.IsUnitVert t ∧ (M.IsDoubleVert t → ¬ M.Y.Adj x t ∧
      (M.load a = 0 → M.load c = 0 → M.Y.Adj a t → ¬ M.Y.Adj c t)) := by
  obtain ⟨_,_,hex,R,_,_,_,hf,hq,hz⟩ := master_nonedge_merger_suppression M x b a c ∅
    hu hb.1 hb.2 hac hn ha.2 hc.2 hab.symm hbc (by simp) (by simp)
  let i : R.FVert := ⟨t,(hf t).mpr ⟨htx,ht.ne',hta,htc⟩⟩
  have hq' (j : R.FVert) :
      R.charge j = M.load j.val + (bit M.Y a j.val + bit M.Y c j.val) := by
    simpa [bit,add_assoc] using hq j
  have he : R.cDemand i = M.demand t - bit M.Y x t - 1 := by
    rw [deg_pair R hb.2 hac ha.2 hc.2 hab.symm hbc hf hq']
    simp [i,bit,ht]
  have hp : 1 ≤ R.cDemand i := R.pos_demands i
  constructor
  · unfold LoadedMinFailure.IsUnitVert
    omega
  intro hd
  have hm : ¬ M.Y.Adj x t := fun h => hex t hta htc hd ⟨h,ht⟩
  refine ⟨hm,fun h₁ h₂ h₃ h₄ => hz h₁ h₂ rfl i ?_ ⟨h₃,h₄⟩⟩
  simp [ProperChargedRestriction.IsCUnit,he,bit,hm,show M.demand t = 2 from hd]

private lemma find_outside (P : M.Vert → Prop) (S : Finset M.Vert)
    (h : S.card < Nat.card {i // P i}) : ∃ i, P i ∧ i ∉ S := by
  by_contra! hn
  have ht := Nat.card_le_card_of_injective (fun i : {i // P i} => (⟨i.val,hn _ i.property⟩ : ↥S))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  rw [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe] at ht
  omega

private lemma nonadj_symm {x y : M.Vert} (h : ¬ M.Y.Adj x y) : ¬ M.Y.Adj y x :=
  fun ha => h ha.symm

set_option maxHeartbeats 900000 in
private lemma four_end {x a b c d : M.Vert} (hu : M.IsIsolatedUnit x)
    (hX : 6 ≤ Nat.card {i // DX M x i})
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d)
    (hn : ¬ M.Y.Adj a c) (hn' : ¬ M.Y.Adj b d)
    (hz : M.load a = 0) : M.load b = 0 ∧ M.load c = 0 ∧
      8 ≤ (M.centers.filter (fun z => M.Y.Adj a z ∧ M.Y.Adj b z)).card := by
  classical
  have he := (no_extra M hu.1 hb ha.2 hc.2 hab hbc hac hn).2.2
  have hr : ∃ r, DX M x r ∧ r ∉ ({a,b,c,d} : Finset M.Vert) ∧ ¬ M.Y.Adj r a := by
    obtain ⟨j,hj,hjo⟩ := find_outside M (DX M x) {a,b,c,d} (by
      apply lt_of_lt_of_le _ hX; simp [hab.ne,hac,had,hbc.ne,hbd,hcd.ne])
    by_cases hj' : M.Y.Adj j a
    · simp only [mem_insert,mem_singleton,not_or] at hjo
      obtain ⟨k,hk,hko⟩ := find_outside M (DX M x) {j,a,b,c,d} (by
        apply lt_of_lt_of_le _ hX; simp [hjo.1,hjo.2.1,hjo.2.2.1,hjo.2.2.2,hab.ne,hac,had,hbc.ne,hbd,hcd.ne])
      obtain ⟨hkj,hk'⟩ := not_or.mp (mt mem_insert.mpr hko)
      have ht := (no_extra M hu.1 ha hb.2 hj.2 hab.symm hj'.symm (Ne.symm hjo.2.1)
        (he j hj hjo.1 hjo.2.2.1)).2.2
      exact ⟨k,hk,hk',nonadj_symm M (ht k hk (by simp at hk'; tauto) hkj)⟩
    exact ⟨j,hj,hjo,hj'⟩
  obtain ⟨r,hr,hro,hrn⟩ := hr
  simp only [mem_insert,mem_singleton,not_or] at hro
  obtain ⟨hra,hrb,hrc,hrd⟩ := hro
  have hbr := he r hr hra hrc
  have hbl := propagate_zero M x b r a c hu.1 hb.1 hc.1 hb.2 hc.2 hbc hr.2 ha.2 hab.symm
    hra (Ne.symm hrb) (Ne.symm hrc) hac.symm hrn hz
  have hcl := propagate_zero M x c r b d hu.1 hc.1 hd.1 hc.2 hd.2 hcd hr.2 hb.2 hbc.symm
    hrb (Ne.symm hrc) (Ne.symm hrd) hbd.symm (nonadj_symm M hbr) hbl
  refine ⟨hbl,hcl,?_⟩
  let T := M.centers.filter (fun z => M.Y.Adj a z ∧ M.Y.Adj b z)
  by_contra! hsmall
  have ht : T.card ≤ 7 := Nat.le_of_lt_succ hsmall
  have hdeg : deg M.Y b = 12 := by
    have := hb.1
    unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.demand at this
    omega
  have pick (i : M.Vert) : ∃ t, M.Y.Adj b t ∧ t ≠ i ∧ t ≠ x ∧ t ≠ a ∧ t ≠ c ∧
      t ≠ d ∧ t ≠ r ∧ M.IsDoubleVert t ∧ ¬ M.Y.Adj x t ∧ M.Y.Adj a t ∧ ¬ M.Y.Adj c t := by
    obtain ⟨t,hbt,ho⟩ := find_outside M (M.Y.Adj b) (insert i (insert x (insert a (insert c T)))) (by
      change _ < deg M.Y b
      exact lt_of_le_of_lt (card_insert_le _ _) (by
        have := card_insert_le x (insert a (insert c T))
        have := card_insert_le a (insert c T)
        have := card_insert_le c T
        omega))
    simp only [mem_insert,not_or] at ho
    obtain ⟨hti,htx,hta,htc,htT⟩ := ho
    have htd : t ≠ d := fun h => hn' (h ▸ hbt)
    have htr : t ≠ r := fun h => hbr (h ▸ hbt)
    have he' := exterior M hu.1 hb ha hc hab hbc hac hn t hbt htx hta htc
    have hat := contact M x b c d r a t hu hb.1 hc.1 hd.1 hb.2 hc.2 hbc hcd hbd
      (.inl ⟨hd.2,hn'⟩) hr.2 ha.2 hab.symm hra hrn hz (Ne.symm hrb) (Ne.symm hrc) (Ne.symm hrd) hac.symm
      had.symm hbt htx htc htd hta htr
    have hdt : M.IsDoubleVert t := by
      have ht' : ¬ M.IsCenterVert t := fun h => htT (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hat,hbt⟩)
      have := pos_demand M t
      have hne := he'.1
      unfold LoadedMinFailure.IsDoubleVert LoadedMinFailure.IsUnitVert LoadedMinFailure.IsCenterVert at *
      omega
    exact ⟨t,hbt,hti,htx,hta,htc,htd,htr,hdt,(he'.2 hdt).1,hat,(he'.2 hdt).2 hz hcl hat⟩
  obtain ⟨t,hbt,_,_,_,htc,_,htr,hdt,hxt,hat,_⟩ := pick x
  obtain ⟨s,hbs,hst,hsx,hsa,hsc,_,hsr,_,_,_,hcs⟩ := pick t
  have hrc' := (no_extra M hu.1 hc hb.2 hd.2 hbc hcd hbd hn').2.2 r hr hrb hrd
  exact hcs (contact M x b a t r c s hu hb.1 ha.1 hdt hb.2 ha.2 hab.symm hat hbt.ne
    (.inr ⟨hbt,hxt⟩) hr.2 hc.2 hbc hrc (nonadj_symm M hrc') hcl (Ne.symm hrb) (Ne.symm hra)
    htr hac htc hbs hsx hsa hst hsc hsr)

end
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

-- The marks b and d omit the singleton a and the edge xc respectively.
-- The singleton is either strictly heavier or backed by d.
set_option maxHeartbeats 600000 in
private lemma cyclic {x a b c d : M.Vert}
    (hxa : x ≠ a) (hxb : M.Y.Adj x b) (hxc : M.Y.Adj x c) (hxd : M.Y.Adj x d)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hn : ¬ M.Y.Adj b d) (hl : M.load b = 0) (hl' : M.load d = 0)
    (hp : M.load a ≠ 0 ∨ M.Y.Adj a d) :
    FailsOff M {b,d} (fun i => M.load i + degIn M.Y {b,d} i -
      if i ∈ ({x,c,a} : Finset M.Vert) then 1 else 0) := by
  classical
  let Z : Finset M.Vert := {b,d}
  let O := fun i : M.Vert => if i = b then ({a} : Finset M.Vert) else {x,c}
  have ob : O b = {a} := by simp [O]
  have od : O d = {x,c} := by simp [O,hbd.symm]
  have ho (i) (hi : i ∈ Z) : M.Y.IsClique (O i : Set M.Vert) := by
    rcases mem_insert.mp hi with rfl|h
    · simp [ob]
    rw [mem_singleton.mp h,od]
    simp [hxc]
  have hfail := clique_merge_and_cyclic_omissions.2.2 M.Y M.cap 10 Z O M.fails_loaded_caps
    (by
      intro i hi j hj hne
      simp only [mem_coe,Z,mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
        first | exact hn | exact nonadj_symm M hn | contradiction)
    (by simp [Z,LoadedMinFailure.cap,hl,hl']) (fun _ _ => Nat.sub_le _ _)
    (by simp only [Z,forall_mem_insert,mem_singleton,forall_eq,ob,od]; simp [hab.symm,hab.ne,had,hxb.ne,hxd.ne,hbc.ne',hcd.ne,hxd.symm,hcd.symm])
    (by
      intro i hi _
      rcases mem_insert.mp hi with hi|hi
      · subst i
        rcases hp with hp|hp
        · left
          simp [ob,LoadedMinFailure.cap]
          omega
        · right
          refine ⟨d,by simp [Z,hbd.symm],by simp [ob,hp.symm],?_⟩
          simp [ob,od,hxa.symm,hac]
      rw [mem_singleton.mp hi,od]
      right
      refine ⟨b,by simp [Z,hbd],by simp [hxb.symm,hbc],?_⟩
      simp [ob,hxa.symm,hac])
  have he : M.Y ⊔ SimpleGraph.fromRel (fun u w => ∃ i ∈ Z, u ∈ O i ∧ w ∈ O i) = M.Y := by
    apply sup_eq_left.mpr
    intro u w h
    rcases (fromRel_adj _ _ _).mp h with ⟨hne,⟨i,hi,h₁,h₂⟩|⟨i,hi,h₂,h₁⟩⟩ <;>
      exact ho i hi h₁ h₂ hne
  let K : Finset M.Vert := {x,c,a}
  let q := fun i => M.load i + degIn M.Y Z i - if i ∈ K then 1 else 0
  have hf : FailsOff M Z q := by
    dsimp only at hfail
    rw [he] at hfail
    have heq : (fun i : ↥((Z : Set M.Vert)ᶜ) => (M.cap i.val : ℤ) -
        ((Z.filter fun j => M.Y.Adj j i.val ∧ i.val ∉ O j).card : ℤ)) =
        fun i => ((10 - q i.val : ℕ) : ℤ) := by
      funext i
      have hv := load_five M i.val
      unfold q LoadedMinFailure.cap
      rw [degIn_sum,card_filter]
      simp only [Z,sum_insert (show b ∉ ({d} : Finset M.Vert) by simp [hbd]),
        sum_singleton,ob,od,K,mem_insert,mem_singleton,adj_comm M.Y b,adj_comm M.Y d]
      by_cases hx : i.val = x
      · rw [hx] at hv; simp [hx,hxb,hxd,hxa]
        omega
      by_cases hi : i.val = c
      · rw [hi] at hv; simp [hi,hbc.symm,hcd,hac.symm]
        omega
      by_cases hi' : i.val = a
      · rw [hi'] at hv; simp [hi',hab,hxa.symm,hac]
        split_ifs <;> omega
      simp only [hx,hi,hi',not_false_eq_true,and_true,or_false,↓reduceIte]
      split_ifs <;> omega
    rw [heq] at hfail
    have h := fail_int _ _ hfail
    let f := flatIso M (M.Y.induce (↑Z : Set M.Vert)ᶜ) (univ \ Z) Subtype.val
      Subtype.val_injective (fun _ _ => Iff.rfl) (by
        intro i
        exact ⟨fun hi => ⟨⟨i,(mem_sdiff.mp hi).2⟩,rfl⟩,by
          rintro ⟨i,rfl⟩; exact mem_sdiff.mpr ⟨mem_univ _,i.property⟩⟩)
    exact failIso f _ _ (fun _ => rfl) h
  exact hf

set_option maxHeartbeats 600000 in
private lemma zero_tip {x a b c d : M.Vert} (hu : M.IsUnitVert x)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d)
    (hab : M.Y.Adj a b) (hbc : M.Y.Adj b c) (hcd : M.Y.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hn : ¬ M.Y.Adj b d) (hl : M.load b = 0) (hl' : M.load d = 0) :
    M.load a = 0 := by
  classical
  by_contra! hp
  let Z : Finset M.Vert := {b,d}
  let K : Finset M.Vert := {x,c,a}
  have hf := cyclic M ha.2.ne hb.2 hc.2 hd.2 hab hbc hcd hac had hbd hn hl hl' (.inl hp)
  obtain ⟨A,U,hsub,_,hsize,hpot,step⟩ := cascade M Z K (by simp [Z,hbd]) (by simp [Z])
    (by simp [K,Z,hb.2,hbc.symm,hab]) hf
  have hx := step x (by simp [Z,hb.2.ne,hd.2.ne]) (by simp [K,show M.demand x = 1 from hu])
  have release (i) (hi : DX M x i) (hiz : i ∉ Z) (hik : i ∈ K) : i ∈ U := by
    apply step i hiz
    have := one_deg M hx hi.2.symm
    rw [ite_eq_left hik,show M.demand i = 2 from hi.1]
    omega
  have hc' := release c hc (by simp [Z,hbc.ne',hcd.ne]) (by simp [K])
  have ha' := release a ha (by simp [Z,hab.ne,had]) (by simp [K])
  have hcard : 3 ≤ A.card := by
    have hh := card_le_card (show ({x,a,c} : Finset M.Vert) ⊆ A by
      simp only [insert_subset_iff,singleton_subset_iff,hsub hx,hsub ha',hsub hc',and_self])
    simpa [ha.2.ne,hc.2.ne,hac] using hh
  have h₁ := pot_floor M A hsize ⟨_,hsub hx⟩
  simp [Z,hbd] at hpot
  unfold excessCapK at h₁
  omega
end

end Four

section
open Four
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
    {x y z a b c d : M.Vert}

private lemma manyDoubles (hx : M.IsIsolatedUnit x) (hx0 : M.load x = 0)
    (hc : (M.centers.filter (M.Y.Adj x)).card ≤ 2) :
    9 ≤ Nat.card {i // DX M x i} := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  change 9 ≤ (univ.filter (DX M x)).card
  have h := ambient M x
  rw [show M.demand x = 1 from hx.1,dem,hx0] at h
  have sub : neigh M univ x ⊆ univ.filter (DX M x) ∪ M.centers.filter (M.Y.Adj x) := by
    intro i hi
    have e := (mem_filter.mp hi).2
    by_cases ht : M.IsCenterVert i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,e⟩)
    have hu : M.demand i ≠ 1 := fun he => hx.2 i he e
    have := pos_demand M i
    unfold LoadedMinFailure.IsCenterVert at ht
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,show M.demand i = 2 by omega,e⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

private lemma outsidePair (hx : M.IsUnitVert x) (hX : 9 ≤ Nat.card {i // DX M x i})
    (U : Finset M.Vert) (hu : U.card ≤ 4) :
    ∃ i j, (i ∉ U ∧ M.Y.Adj x i) ∧ (j ∉ U ∧ M.Y.Adj x j) ∧ i ≠ j ∧ ¬ M.Y.Adj i j := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hX
  change 9 ≤ (univ.filter (DX M x)).card at hX
  let S := (univ.filter (DX M x)) \ U
  have h (i) (hi : i ∈ S) := (mem_filter.mp (mem_sdiff.mp hi).1).2
  by_contra hn
  have cl : M.Y.IsClique (S : Set M.Vert) := by
    intro i hi j hj e
    exact Classical.byContradiction fun n => hn ⟨i,j,⟨(mem_sdiff.mp hi).2,(h i hi).2⟩,
      ⟨(mem_sdiff.mp hj).2,(h j hj).2⟩,e,n⟩
  have := unit_double_neighbors_clique_le_three M x hx S h cl
  have hl : (univ.filter (DX M x)).card - U.card ≤ S.card := le_card_sdiff _ _
  omega

private lemma commonCounts (h : 8 ≤ (M.centers.filter (fun z => M.Y.Adj a z ∧ M.Y.Adj b z)).card) :
    8 ≤ (M.centers.filter (M.Y.Adj a)).card ∧ 8 ≤ (M.centers.filter (M.Y.Adj b)).card := by
  exact ⟨h.trans (card_le_card fun _ hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩),
    h.trans (card_le_card fun _ hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩)⟩

private lemma highLoad (hx : M.IsUnitVert x) (hl : 3 ≤ M.load x)
    (hw : ∀ i, M.Y.Adj x i → M.load x ≤ M.load i) : M.load x = 3 := by
  by_contra h
  let N := insert x (neigh M univ x)
  have mem (i) : i ∈ N ↔ i = x ∨ M.Y.Adj x i := by simp [N,neigh]
  have le (i) (hi : i ∈ N) : M.load x ≤ M.load i := by
    rcases (mem i).mp hi with rfl|e
    · exact le_rfl
    exact hw i e
  have cl : M.Y.IsClique (N : Set M.Vert) := by
    intro i hi j hj ne
    rcases (mem i).mp hi with rfl|ei
    · exact ((mem j).mp hj).resolve_left ne.symm
    rcases (mem j).mp hj with rfl|ej
    · exact ei.symm
    by_contra hn
    have := (pairLoad hx ei ej ne hn).2
    have := hw i ei
    have := hw j ej
    omega
  have card : N.card + M.load x = 12 := by
    rw [show N.card = (neigh M univ x).card + 1 from card_insert_of_notMem (by simp [neigh])]
    have e := ambient M x
    rw [dem,show M.demand x = 1 from hx] at e
    omega
  have hc := M.subset_budget N
  change inducedEdges M.Y N + (∑ i ∈ N, M.load i) ≤ _ at hc
  rw [show inducedEdges M.Y N = N.card.choose 2 from clique_edges _ _ cl] at hc
  have hh := sum_le_sum (s := N) (f := fun _ => M.load x) (g := M.load) le
  rw [sum_const,smul_eq_mul] at hh
  have hc := (Nat.add_le_add_left hh (N.card.choose 2)).trans hc
  have := loadBound M x
  have hN : N.card = 7 ∨ N.card = 8 := by omega
  rcases hN with H|H <;> rw [H] at hh hc <;> norm_num [Nat.choose,excessCapK] at hc <;> omega

private lemma fewLabels (C : TwoLayerCompletion M) (hf : C.f x ≤ 1)
    (hc : (M.centers.filter (M.Y.Adj x)).card ≤ 1)
    (L : M.Vert → Finset M.Vert)
    (step : ∀ i j, M.Y.Adj x i → M.Y.Adj x j → ¬ M.IsCenterVert i → ¬ M.IsCenterVert j →
      M.Y.Adj i j → L i = L j) :
    ((univ.filter (fun i => M.Y.Adj x i ∧ ¬ M.IsCenterVert i)).image L).card ≤ 3 := by
  let N := fun l => (C.layerGraph l).neighborFinset x
  let Z := fun l => (N l).filter M.IsCenterVert
  let I := fun l => ((N l).filter (fun i => ¬ M.IsCenterVert i)).image L
  have he (i) (l) : i ∈ N l ↔ (C.layerGraph l).Adj x i := mem_neighborFinset _ _ _
  have hd : Disjoint (Z 0) (Z 1) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact SimpleGraph.disjoint_left.mp C.layers_disjoint x i ((he _ _).mp (mem_filter.mp hi).1)
      ((he _ _).mp (mem_filter.mp hj).1)
  have hz : (Z 0).card + (Z 1).card ≤ 1 := by
    rw [← card_union_of_disjoint hd]
    refine le_trans (card_le_card ?_) hc
    intro i hi
    simp only [Z,mem_union,mem_filter,he] at hi
    simp only [LoadedMinFailure.centers,mem_filter,mem_univ,← C.layers_sup,sup_adj]
    tauto
  have hi (l) : (I l).card ≤ max 1 (C.fLayer l x + (Z l).card) := planarCount C l x L step
  refine le_trans (card_le_card ?_) ((card_union_le (I 0) (I 1)).trans ?_)
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨ei,ni⟩ := (mem_filter.mp hi).2
    rw [← C.layers_sup,sup_adj] at ei
    rcases ei with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨(he _ _).mpr e,ni⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨(he _ _).mpr e,ni⟩,rfl⟩)
  · have := hi 0
    have := hi 1
    unfold TwoLayerCompletion.f at hf
    omega

set_option maxHeartbeats 600000 in
private lemma isolated (hx : M.IsUnitVert x) (C : TwoLayerCompletion M) (hf : C.f x ≤ 1)
    (hc : (M.centers.filter (M.Y.Adj x)).card ≤ 1) : M.IsIsolatedUnit x := by
  classical
  refine ⟨hx,?_⟩
  intro y hy ey
  let L := fun i : M.Vert => univ.filter fun j => DX M x j ∧ (i = j ∨ M.Y.Adj i j)
  let I := (univ.filter (fun i => M.Y.Adj x i ∧ ¬ M.IsCenterVert i)).image L
  have mem (i j) : j ∈ L i ↔ DX M x j ∧ (i = j ∨ M.Y.Adj i j) := by simp [L]
  have trans (i j k) (hi : DX M x i) (hj : DX M x j) (hk : DX M x k)
      (e : M.Y.Adj i j) (f : M.Y.Adj j k) (ne : i ≠ k) : M.Y.Adj i k := by
    by_contra hn
    exact (no_extra M hx hj hi.2 hk.2 e f ne hn).1.2 y hy ey
  have center (i j) (ei : M.Y.Adj x i) (ej : M.Y.Adj x j) (nj : ¬ M.IsCenterVert j)
      (e : M.Y.Adj i j) : ¬ M.IsUnitVert i :=
    fun hu => nj (((unit_edge_loads_le_one M).1 x i hx hu ei).2.2 j ej e)
  have dbl (i) (ni : ¬ M.IsCenterVert i) (ui : ¬ M.IsUnitVert i) : M.IsDoubleVert i := by
    have := pos_demand M i
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.IsDoubleVert LoadedMinFailure.IsCenterVert at *
    omega
  have sub (i j) (hi : DX M x i) (hj : DX M x j) (e : M.Y.Adj i j) : L i ⊆ L j := by
    intro k hk
    obtain ⟨hk,hik⟩ := (mem _ _).mp hk
    refine (mem _ _).mpr ⟨hk,?_⟩
    rcases hik with rfl|f
    · exact .inr e.symm
    exact or_iff_not_imp_left.mpr (trans j i k hj hi hk e.symm f)
  have hI : I.card ≤ 3 := by
    apply fewLabels C hf hc
    intro i j ei ej ni nj e
    have hi : DX M x i := ⟨dbl i ni (center i j ei ej nj e),ei⟩
    have hj : DX M x j := ⟨dbl j nj (center j i ej ei ni e.symm),ej⟩
    exact Subset.antisymm (sub i j hi hj e) (sub j i hj hi e.symm)
  have empty (i) (ei : M.Y.Adj x i) (ui : M.IsUnitVert i) : L i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨⟨dj,ej⟩,e⟩ := (mem _ _).mp hj
    rcases e with rfl|e
    · exact absurd (show M.demand i = 2 from dj) (by rw [show M.demand i = 1 from ui]; decide)
    exact center i j ei ej (by unfold LoadedMinFailure.IsCenterVert; rw [show M.demand j = 2 from dj]; decide) e ui
  have hy' : ¬ M.IsCenterVert y := by
    unfold LoadedMinFailure.IsCenterVert
    rw [show M.demand y = 1 from hy]
    decide
  have hz : ∅ ∈ I := mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,ey,hy'⟩,empty y ey hy⟩
  have le (A) (ha : A ∈ I.erase ∅) : A.card ≤ 3 := by
    obtain ⟨hne,hi⟩ := mem_erase.mp ha
    obtain ⟨i,hii,rfl⟩ := mem_image.mp hi
    obtain ⟨ei,ni⟩ := (mem_filter.mp hii).2
    have di : DX M x i := ⟨dbl i ni (fun ui => hne (empty i ei ui)),ei⟩
    apply unit_double_neighbors_clique_le_three M x hx _ (fun j hj => ((mem _ _).mp hj).1)
    intro j hj k hk ne
    obtain ⟨dj,ej⟩ := (mem i j).mp hj
    obtain ⟨dk,ek⟩ := (mem i k).mp hk
    rcases ej with rfl|e
    · exact ek.resolve_left ne
    rcases ek with rfl|f
    · exact e.symm
    exact trans j i k dj di dk e.symm f ne
  have size : ((I.erase ∅).biUnion id).card ≤ 6 := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 3) le).trans ?_)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hz]
    omega
  have many := (unit_edge_loads_le_one M).2.1 x ⟨hx,y,hy,ey⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at many
  have small := (card_union_le (M.centers.filter (M.Y.Adj x)) ((I.erase ∅).biUnion id)).trans
    (Nat.add_le_add hc size)
  apply absurd (many.trans ((card_le_card ?_).trans small)) (by decide)
  intro i hi
  obtain ⟨ui,ei⟩ := (mem_filter.mp hi).2
  by_cases ni : M.IsCenterVert i
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ni⟩,ei⟩)
  have hi' := (mem i i).mpr ⟨⟨dbl i ni ui,ei⟩,.inl rfl⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨L i,mem_erase.mpr ⟨ne_empty_iff_nonempty.mpr ⟨i,hi'⟩,
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ei,ni⟩,rfl⟩⟩,hi'⟩)

private lemma centerNe (hz : M.IsCenterVert z) (ha : DX M x a) : z ≠ a := by
  intro h
  subst z
  unfold LoadedMinFailure.IsCenterVert at hz
  rw [show M.demand a = 2 from ha.1] at hz
  omega

private lemma noMiddle (hx : M.IsUnitVert x) (hz : M.IsCenterVert z) (xz : M.Y.Adj x z)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c)
    (ab : M.Y.Adj a b) (bc : M.Y.Adj b c) (ac : a ≠ c) (nac : ¬ M.Y.Adj a c)
    (la : M.load a = 1) : ¬ M.Y.Adj z b := by
  intro zb
  have za : M.Y.Adj z a := by
    by_contra n
    exact (no_extra M hx hb xz ha.2 zb ab.symm (centerNe hz ha) n).2.2 c hc
      (centerNe hz hc).symm ac.symm bc
  have zc : M.Y.Adj z c := by
    by_contra n
    exact (no_extra M hx hb xz hc.2 zb bc (centerNe hz hc) n).2.2 a ha
      (centerNe hz ha).symm ac ab.symm
  have h := (master_nonedge_merger_suppression M x b a c {z} hx hb.1 hb.2 ac nac
    ha.2 hc.2 ab.symm bc (by simp) (by simp [xz.ne',zb.ne,za.symm,zc.symm,xz,zb.symm])).2.1
  rw [card_singleton] at h
  have := height M
  omega

-- Delete the center, then the opposite interior double, exempting the unit and
-- the far endpoint. At zero center load both endpoints can be released.
set_option maxHeartbeats 1000000 in
private lemma noEnd (hx : M.IsUnitVert x) (hz : M.IsCenterVert z) (xz : M.Y.Adj x z)
    (ha : DX M x a) (hb : DX M x b) (hc : DX M x c) (hd : DX M x d)
    (ab : M.Y.Adj a b) (bc : M.Y.Adj b c) (cd : M.Y.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) (nac : ¬ M.Y.Adj a c) (nad : ¬ M.Y.Adj a d)
    (la : M.load a = 1) (lb : M.load b = 0) (ld : M.load d = 1) : ¬ M.Y.Adj z d := by
  intro zd
  have n := noMiddle hx hz xz ha hb hc ab bc ac nac la
  let E := ({d} : Finset M.Vert).filter fun _ => M.load z = 0
  let S := (univ.erase z).erase b
  let q := boost M (boost M M.load z) b
  let u := omitQ (boost M M.load z) E
  let v := omitQ (boost M u b) {x,a}
  have bz : b ∈ univ.erase z := by simp [(centerNe hz hb).symm]
  have hxS : x ∈ S := by simp [S,xz.ne,hb.2.ne]
  have haS : a ∈ S := by simp [S,ab.ne,(centerNe hz ha).symm]
  have hdS : d ∈ S := by simp [S,bd.symm,zd.ne']
  have hf : failsOn M (univ.erase z) u := single (failAll M)
    (fun i _ => (loadBound M i).trans (by decide)) (mem_univ z) E
    ((card_filter_le _ _).trans (by simp))
    (by intro i hi j hj ne; exact (ne ((mem_singleton.mp (mem_filter.mp hi).1).trans
      (mem_singleton.mp (mem_filter.mp hj).1).symm)).elim) (by
      intro i hi
      obtain ⟨hi,lz⟩ := mem_filter.mp hi
      rw [mem_singleton.mp hi]
      exact ⟨zd,by omega⟩)
  have hu (i) : u i ≤ 9 := (Nat.sub_le ..).trans
    ((boost_le _ _ _ _).trans (by have := loadBound M i; omega))
  have ub : u b = 0 := by simp [u,omitQ,boost,n,lb]
  have ux : 1 ≤ u x := by simp [u,omitQ,boost,xz.symm,show x ∉ E from fun h => hd.2.ne (mem_singleton.mp (mem_filter.mp h).1)]
  have ua : 1 ≤ u a := by simp [u,omitQ,boost,la,show a ∉ E from fun h => ad (mem_singleton.mp (mem_filter.mp h).1)]
  have hf' : failsOn M S v := single hf (fun i _ => hu i) bz {x,a} (by simp [ha.2.ne])
    (by simp [ha.2]) (by simp [hb.2.symm,ab.symm,ub]; omega)
  have le (i) : v i ≤ q i := by simp only [v,q,u,omitQ,boost]; omega
  have cap (i) : q i ≤ 9 := (boost_le ..).trans (by
    have := boost_le M M.load z i
    have := loadBound M i
    omega)
  have sz : S.card < M.verts.card := (card_erase_lt_of_mem bz).trans
    ((card_erase_lt_of_mem (mem_univ _)).trans_le (sizeUniv M).le)
  have eq (i) : dem M S q i = M.demand i := by
    rw [demErase bz,demErase (mem_univ z),ambient]
  obtain ⟨A,hA,_,_,p,_,hp,step⟩ := test hf' Subset.rfl sz (q := q)
    (fun i _ => le i) (fun i _ => eq i) (fun i _ => ceiling M i)
    (cap9 fun i _ => (le i).trans (cap i))
  have ho : over M q S = M.excess + 12 - M.load z := by
    unfold q S
    rw [overErase bz,overErase (mem_univ z),overAll]
    simp [boost,n,lb]
    omega
  have ix := step x hxS (by
    intro _
    rw [show M.demand x = 1 from hx]
    simp only [q,v,u,omitQ,boost,mem_insert,true_or,↓reduceIte,hb.2.symm]
    omega)
  have ia := step a haS (by
    intro _
    have := oneN ix ha.2.symm
    rw [show M.demand a = 2 from ha.1]
    simp only [q,v,u,omitQ,boost,mem_insert,mem_singleton,or_true,↓reduceIte]
    omega)
  have h2 : A = {x,a} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ix (singleton_subset_iff.mpr ia))
    rw [card_pair ha.2.ne]
    have h := baseFloor M A ((card_le_card hA).trans_lt sz) ⟨x,ix⟩
    have := height M
    unfold excessCapK at h
    omega
  have lz : M.load z ≠ 0 := by
    intro l
    have id := step d hdS (by
      intro _
      have := oneN ix hd.2.symm
      rw [show M.demand d = 2 from hd.1]
      simp only [q,v,u,omitQ,boost,E,mem_filter,mem_singleton,l,zd,↓reduceIte,and_self]
      omega)
    simp [h2,hd.2.ne',ad.symm] at id
  have he (i) (hi : i ∈ S \ A) : v i = q i := by
    have hn := (mem_sdiff.mp hi).2
    rw [h2] at hn
    simp [v,u,q,omitQ,boost,E,lz,hn]
  have tot : pot M (dem M (S \ A) v) (S \ A) ≤ 12 := by
    rw [p.total]
    have ov : over M v (S \ A) = over M q (S \ A) := by
      unfold over
      rw [sum_congr rfl (fun i hi => congrArg Nat.cast (he i hi))]
    rw [ov,← sub_sub_cancel (over M q S) (over M q (S \ A)),← potComplement M q S A hA,
      h2,potInsert _ (by simp [ha.2.ne]),singletonPot,eq,eq,
      show M.demand x = 1 from hx,show M.demand a = 2 from ha.1]
    have := height M
    simp [neigh,card_filter,-sum_boole,ha.2]
    omega
  have sz' : 9 ≤ (S \ A).card := by
    rw [card_sdiff_of_subset hA,h2,card_pair ha.2.ne]
    unfold S
    rw [card_erase_of_mem bz,card_erase_of_mem (mem_univ z),sizeUniv]
    have := sizeDouble hb.1 lb
    omega
  have ic : c ∈ S \ A := by simp [S,h2,bc.ne',hc.2.ne',ac.symm,(centerNe hz hc).symm]
  have id : d ∈ S \ A := mem_sdiff.mpr ⟨hdS,by simp [h2,hd.2.ne',ad.symm]⟩
  have unit (i) (hi : i ∈ S \ A) (di : DX M x i) (ni : ¬ M.Y.Adj a i) :
      dem M (S \ A) v i = 1 := by
    have h := diffNeigh M hA i
    have hi' := eq i
    have hh : (neigh M A i).card = 1 := by simp [h2,neigh,card_filter,-sum_boole,ha.2.ne,di.2.symm,nonadj_symm M ni]
    rw [show M.demand i = 2 from di.1] at hi'
    unfold dem at *
    rw [he i hi]
    omega
  have h := tightEdge p sz' tot id ic (unit d id hd nad) (unit c ic hc nac) cd.symm
  rw [he d id] at h
  simp [q,boost,zd,ld] at h
  omega

end
end Reservation
open Reservation.Four

/-- **Lemma: Charged Residual Unit-Edge
    Estimate, Local Unit-Neighborhood Load Bounds, and $(1, 0, 0, 1)$ Center Exclusion.** -/
theorem charged_edge_and_unit_neighborhood_bounds {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    (∀ (R : ProperChargedRestriction M), R.H ≤ 14 → (∀ v : R.FVert, R.charge v ≤ 7) →
      ∀ j k : R.FVert, R.IsCUnit j → R.IsCUnit k → R.F.Adj j k →
        2 ≤ Nat.card { w : R.FVert // w ≠ j ∧ ¬ R.F.Adj j w } → R.charge j ≤ 2) ∧
    (∀ x : M.Vert, M.IsUnitVert x →
      (∀ r s : M.Vert, r ≠ s → M.Y.Adj x r → M.Y.Adj x s → ¬ M.Y.Adj r s →
        (M.load r : ℤ) + (M.load s : ℤ) ≤ M.excess - 5 ∧ M.load r + M.load s ≤ 6) ∧
      (M.IsIsolatedUnit x → 3 ≤ M.load x → (∀ w : M.Vert, M.Y.Adj x w → M.load x ≤ M.load w) →
        M.load x = 3) ∧
      (∀ C : TwoLayerCompletion M,
        C.f x ≤ 1 → (M.centers.filter (M.Y.Adj x)).card ≤ 1 → M.IsIsolatedUnit x)) ∧
    (∀ (x z w₁ w₂ w₃ w₄ i j : M.Vert),
      M.IsIsolatedUnit x → M.load x = 0 → M.IsCenterVert z → M.Y.Adj x z →
      (∀ w ∈ ([w₁, w₂, w₃, w₄] : List M.Vert), M.IsDoubleVert w ∧ M.Y.Adj x w) →
      IsInducedPath M.Y [w₁, w₂, w₃, w₄] →
      M.load w₁ = 1 → M.load w₂ = 0 → M.load w₃ = 0 → M.load w₄ = 1 →
      i ∉ ({w₁, w₂, w₃, w₄, z} : Finset M.Vert) →
      j ∉ ({w₁, w₂, w₃, w₄, z} : Finset M.Vert) →
      i ≠ j → M.Y.Adj x i → M.Y.Adj x j → ¬ M.Y.Adj i j →
      ∀ w ∈ ([w₁, w₂, w₃, w₄] : List M.Vert), ¬ M.Y.Adj z w) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro R hp hc j k hj hk e hn
    let F := {w : R.FVert // w ≠ j ∧ ¬ R.F.Adj j w}
    rw [Nat.card_eq_fintype_card] at hn
    have : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨r,s,hne⟩ := exists_pair_ne F
    rw [← qeq]
    exact charged (original R) (by rwa [originalH])
      (fun i hi => (qeq R ⟨i,hi⟩).le.trans (hc _)) j.property k.property
      ((deq R j).trans hj) ((deq R k).trans hk) e
      r.val.property s.val.property (fun h => hne (Subtype.ext (Subtype.ext h)))
      (fun h => r.property.1 (Subtype.ext h)) (fun h => s.property.1 (Subtype.ext h))
      r.property.2 s.property.2
  · intro x hx
    exact ⟨fun _ _ ne hr hs hn => pairLoad hx hr hs ne hn,
      fun _ => highLoad hx,isolated hx⟩
  intro x z a b c d _ _ hu _ hz xz hx hpath la lb lc ld _ _ _ _ _ _
  have ha := hx a (by simp)
  have hb := hx b (by simp)
  have hc := hx c (by simp)
  have hd := hx d (by simp)
  have hab : M.Y.Adj a b := (hpath.2 ⟨0,by simp⟩ ⟨1,by simp⟩).mpr (by simp)
  have hbc : M.Y.Adj b c := (hpath.2 ⟨1,by simp⟩ ⟨2,by simp⟩).mpr (by simp)
  have hcd : M.Y.Adj c d := (hpath.2 ⟨2,by simp⟩ ⟨3,by simp⟩).mpr (by simp)
  have hn : ¬ M.Y.Adj a c := fun h =>
    (by decide : ¬ (0 + 1 = 2 ∨ 2 + 1 = 0)) ((hpath.2 ⟨0,by simp⟩ ⟨2,by simp⟩).mp h)
  have hn' : ¬ M.Y.Adj b d := fun h =>
    (by decide : ¬ (1 + 1 = 3 ∨ 3 + 1 = 1)) ((hpath.2 ⟨1,by simp⟩ ⟨3,by simp⟩).mp h)
  have nd := hpath.1
  simp at nd
  have hac : a ≠ c := by tauto
  have had : a ≠ d := by tauto
  have hbd : b ≠ d := by tauto
  have nad : ¬ M.Y.Adj a d := fun h =>
    (by decide : ¬ (0 + 1 = 3 ∨ 3 + 1 = 0)) ((hpath.2 ⟨0,by simp⟩ ⟨3,by simp⟩).mp h)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact noEnd hu.1 hz xz hd hc hb ha hcd.symm hbc.symm hab.symm hbd.symm had.symm
      hac.symm (nonadj_symm M hn') (nonadj_symm M nad) ld lc la
  · exact noMiddle hu.1 hz xz ha hb hc hab hbc hac hn la
  · exact noMiddle hu.1 hz xz hd hc hb hcd.symm hbc.symm hbd.symm (nonadj_symm M hn') ld
  · exact noEnd hu.1 hz xz ha hb hc hd hab hbc hcd hac had hbd hn nad la lb ld

/-- Six double neighbors suffice for the two endpoint arguments when the two
    nonadjacent marks outside the path are supplied separately. -/
theorem four_path_contacts_of_marks {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x w₁ w₂ w₃ w₄ : M.Vert)
    (hx : M.IsIsolatedUnit x)
    (hX : 6 ≤ Nat.card {i // M.IsDoubleVert i ∧ M.Y.Adj x i})
    (i j : M.Vert)
    (hi : i ∉ ({w₁,w₂,w₃,w₄} : Finset M.Vert) ∧ M.Y.Adj x i)
    (hj : j ∉ ({w₁,w₂,w₃,w₄} : Finset M.Vert) ∧ M.Y.Adj x j)
    (hij : i ≠ j ∧ ¬M.Y.Adj i j)
    (hDoubles : ∀ w ∈ ([w₁, w₂, w₃, w₄] : List M.Vert), M.IsDoubleVert w ∧ M.Y.Adj x w)
    (hPath : IsInducedPath M.Y [w₁, w₂, w₃, w₄])
    (hw₁ : M.load w₁ = 0) :
    M.load w₂ = 0 ∧ M.load w₃ = 0 ∧ M.load w₄ = 0 ∧
    (∀ w ∈ ([w₁, w₂, w₃, w₄] : List M.Vert),
      M.IsPrivateTo w x ∧ 8 ≤ (M.centers.filter (M.Y.Adj w)).card) ∧
    8 ≤ (M.centers.filter (fun z => M.Y.Adj w₁ z ∧ M.Y.Adj w₂ z)).card ∧
    8 ≤ (M.centers.filter (fun z => M.Y.Adj w₃ z ∧ M.Y.Adj w₄ z)).card := by
  classical
  rename' w₁ => a, w₂ => b, w₃ => c, w₄ => d
  have ha := hDoubles a (by simp)
  have hb := hDoubles b (by simp)
  have hc := hDoubles c (by simp)
  have hd := hDoubles d (by simp)
  have hab : M.Y.Adj a b := (hPath.2 ⟨0,by simp⟩ ⟨1,by simp⟩).mpr (by simp)
  have hbc : M.Y.Adj b c := (hPath.2 ⟨1,by simp⟩ ⟨2,by simp⟩).mpr (by simp)
  have hcd : M.Y.Adj c d := (hPath.2 ⟨2,by simp⟩ ⟨3,by simp⟩).mpr (by simp)
  have hn : ¬ M.Y.Adj a c := fun h =>
    (by decide : ¬ (0 + 1 = 2 ∨ 2 + 1 = 0)) ((hPath.2 ⟨0,by simp⟩ ⟨2,by simp⟩).mp h)
  have hn' : ¬ M.Y.Adj b d := fun h =>
    (by decide : ¬ (1 + 1 = 3 ∨ 3 + 1 = 1)) ((hPath.2 ⟨1,by simp⟩ ⟨3,by simp⟩).mp h)
  have nd := hPath.1
  simp at nd
  have hac : a ≠ c := by tauto
  have had : a ≠ d := by tauto
  have hbd : b ≠ d := by tauto
  obtain ⟨lb,lc,ab⟩ := four_end M hx hX ha hb hc hd hab hbc hcd hac hbd had hn hn' hw₁
  have ld := zero_tip M hx.1 hd hc hb ha hcd.symm hbc.symm hab.symm hbd.symm had.symm
    hac.symm (nonadj_symm M hn) lc hw₁
  have dc := (four_end M hx hX hd hc hb ha hcd.symm hbc.symm hab.symm hbd.symm hac.symm
    had.symm (nonadj_symm M hn') (nonadj_symm M hn) ld).2.2
  refine ⟨lb,lc,ld,?_,ab,by simpa only [and_comm] using dc⟩
  intro w hw
  refine ⟨four_double_path_private M x a b c d i j hx hDoubles hPath hi hj hij w hw,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact (commonCounts ab).1
  · exact (commonCounts ab).2
  · exact (commonCounts dc).2
  · exact (commonCounts dc).1

/-- **Lemma: Zero Loads, Full Privacy,
    and $\ge 8$ Common Exterior Centers on Each End Pair of an Unloaded Four-Double Path.** -/
theorem unloaded_four_double_path_contacts {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x w₁ w₂ w₃ w₄ : M.Vert)
    (hx : M.IsIsolatedUnit x) (hx0 : M.load x = 0)
    (hCenters : (M.centers.filter (M.Y.Adj x)).card ≤ 2)
    (hDoubles : ∀ w ∈ ([w₁, w₂, w₃, w₄] : List M.Vert), M.IsDoubleVert w ∧ M.Y.Adj x w)
    (hPath : IsInducedPath M.Y [w₁, w₂, w₃, w₄])
    (hw₁ : M.load w₁ = 0) :
    M.load w₂ = 0 ∧ M.load w₃ = 0 ∧ M.load w₄ = 0 ∧
    (∀ w ∈ ([w₁, w₂, w₃, w₄] : List M.Vert),
      M.IsPrivateTo w x ∧ 8 ≤ (M.centers.filter (M.Y.Adj w)).card) ∧
    8 ≤ (M.centers.filter (fun z => M.Y.Adj w₁ z ∧ M.Y.Adj w₂ z)).card ∧
    8 ≤ (M.centers.filter (fun z => M.Y.Adj w₃ z ∧ M.Y.Adj w₄ z)).card := by
  classical
  have hX := manyDoubles hx hx0 hCenters
  have nd := hPath.1
  simp at nd
  obtain ⟨i,j,hi,hj,hij⟩ := outsidePair hx.1 hX {w₁,w₂,w₃,w₄} (by
    simp [nd.1.1,nd.1.2.1,nd.1.2.2,nd.2.1.1,nd.2.1.2,nd.2.2])
  exact four_path_contacts_of_marks M x w₁ w₂ w₃ w₄ hx ((by decide : 6 ≤ 9).trans hX)
    i j hi hj hij hDoubles hPath hw₁

/-- **Lemma: Double-Edge Privacy and Demand
    $\ge 4$ on Every Unloaded Reservation Triple.** -/
theorem preliminary_reservation_triple_privacy {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (x z a b w : M.Vert)
    (hx : M.IsIsolatedUnit x) (hxPos : 0 < M.load x)
    (hz : M.IsCenterVert z) (hxz : M.Y.Adj x z) (hz0 : M.load z = 0)
    (ha : M.IsDoubleVert a ∧ M.Y.Adj x a ∧ M.Y.Adj z a ∧ M.load a = 0)
    (hb : M.IsDoubleVert b ∧ M.Y.Adj x b ∧ M.Y.Adj z b ∧ M.load b = 0)
    (hab : M.Y.Adj a b)
    (hw : w ∉ ({z, a, b} : Finset M.Vert) ∧ M.Y.Adj x w ∧ M.load w = 0) :
    M.IsPrivateTo a x ∧ M.IsPrivateTo b x ∧ 4 ≤ M.demand z := by
  classical
  refine ⟨privateEdge hx hz hxz (by omega) ha hb hab,
    privateEdge hx hz hxz (by omega) hb ha hab.symm,?_⟩
  obtain ⟨hw,hxw,hw0⟩ := hw
  simp only [mem_insert,mem_singleton,not_or] at hw
  obtain ⟨p,ho,eq⟩ := firstDrop hx.1 hxw (by omega)
  let R := p.restrict
  have h3 : 3 ≤ ( (univ.erase w).erase x).card := by
    rw [card_erase_of_mem (by simp [hxw.ne]),card_erase_of_mem (mem_univ _),sizeUniv]
    have := sizeY M
    omega
  have H := eq12 p h3 ho
  let A : R.FVert := ⟨a,by change a ∈ (univ.erase w).erase x; simp [ha.2.1.ne',Ne.symm hw.2.1]⟩
  let B : R.FVert := ⟨b,by change b ∈ (univ.erase w).erase x; simp [hb.2.1.ne',Ne.symm hw.2.2]⟩
  let Z : R.FVert := ⟨z,by change z ∈ (univ.erase w).erase x; simp [hxz.ne',Ne.symm hw.1]⟩
  have ca : R.IsCUnit A := patchUnit p A.property ((eq _ A.property).trans
    (by simp [A,ha.2.1,show M.demand a = 2 from ha.1]))
  have cb : R.IsCUnit B := patchUnit p B.property ((eq _ B.property).trans
    (by simp [B,hb.2.1,show M.demand b = 2 from hb.1]))
  by_contra! h
  have cz : R.IsCDouble Z := by
    have he : M.demand z = 3 := le_antisymm (by omega) hz
    exact (demDegree M _ _ Z).trans ((eq _ Z.property).trans (by simp [Z,hxz,he]))
  exact (excess_twelve_unit_cliques_and_double_indep M R H).2 Z A B cz ca cb
    ha.2.2.1 hb.2.2.1 hab

set_option maxHeartbeats 1000000 in
/-- **Lemma: No Residual Double Sees $r$
    Anticomplete Residual Unit Edges at Excess $\le 11 + r$, and Reservation Multiplicity Limits.** -/
theorem no_two_anticomplete_unit_edges_at_double {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    -- (1) No c-double complete to r in {2, 3, 4} pairwise anticomplete c-unit edges at H <= 11 + r:
    (∀ (R : ProperChargedRestriction M) (r : ℕ) (z : R.FVert) (j k : Fin r → R.FVert),
      (r = 2 ∨ r = 3 ∨ r = 4) →
      R.H ≤ 11 + (r : ℤ) → R.IsCDouble z →
      (∀ m : Fin r,
        R.IsCUnit (j m) ∧ R.IsCUnit (k m) ∧ R.F.Adj (j m) (k m) ∧
        R.F.Adj z (j m) ∧ R.F.Adj z (k m)) →
      ¬ (∀ m₁ m₂ : Fin r, m₁ ≠ m₂ →
          IsAnticomplete R.F ({j m₁, k m₁} : Set R.FVert) ({j m₂, k m₂} : Set R.FVert))) ∧
    -- (2) Distinct outside unloaded marks prevent two triple reservations at b_z = 4:
    (∀ (z x₁ x₂ a₁ b₁ a₂ b₂ y₁ y₂ : M.Vert),
      M.IsCenterVert z → M.load z = 0 →
      x₁ ≠ x₂ → M.IsIsolatedUnit x₁ → M.IsIsolatedUnit x₂ →
      3 ≤ M.load x₁ → 3 ≤ M.load x₂ →
      M.Y.Adj z x₁ → M.Y.Adj z x₂ →
      M.IsDoubleVert a₁ → M.IsDoubleVert b₁ → M.Y.Adj a₁ b₁ →
      M.load a₁ = 0 → M.load b₁ = 0 →
      M.Y.Adj x₁ a₁ → M.Y.Adj x₁ b₁ → M.Y.Adj z a₁ → M.Y.Adj z b₁ →
      M.IsDoubleVert a₂ → M.IsDoubleVert b₂ → M.Y.Adj a₂ b₂ →
      M.load a₂ = 0 → M.load b₂ = 0 →
      M.Y.Adj x₂ a₂ → M.Y.Adj x₂ b₂ → M.Y.Adj z a₂ → M.Y.Adj z b₂ →
      y₁ ∉ ({z, a₁, b₁} : Finset M.Vert) → M.Y.Adj x₁ y₁ → M.load y₁ = 0 →
      y₂ ∉ ({z, a₂, b₂} : Finset M.Vert) → M.Y.Adj x₂ y₂ → M.load y₂ = 0 →
      y₁ ≠ y₂ →
      IsAnticomplete M.Y ({a₁, b₁} : Set M.Vert) ({a₂, b₂} : Set M.Vert) ∧ 5 ≤ M.demand z) := by
  classical
  refine ⟨noEdges,?_⟩
  intro z x u a b c e y v hz lz xu hx hu lx lu zx zu da db ab la lb xa xb za zb dc de ce
    lc le' uc ue zc ze hy xy ly hv uv lv yv
  obtain ⟨pa,pb,high⟩ := preliminary_reservation_triple_privacy M x z a b y hx (by omega) hz
    zx.symm lz ⟨da,xa,za,la⟩ ⟨db,xb,zb,lb⟩ ab ⟨hy,xy,ly⟩
  obtain ⟨pc,pe,_⟩ := preliminary_reservation_triple_privacy M u z c e v hu (by omega) hz
    zu.symm lz ⟨dc,uc,zc,lc⟩ ⟨de,ue,ze,le'⟩ ce ⟨hv,uv,lv⟩
  let S := (univ.erase y).erase x
  let T := (S.erase v).erase u
  let q := boost M M.load y
  let Q := boost M q v
  obtain ⟨p,hp,eq⟩ := firstDrop hx.1 xy (by omega)
  have us : u ∈ S := by simp [S,xu.symm,show u ≠ y by intro h; subst y; omega]
  have vs : v ∈ S := by simp [S,yv.symm,show v ≠ x by intro h; subst v; omega]
  have du : dem M S q u = 1 := by
    rw [eq _ us]; simp [hx.2 u hu.1,show M.demand u = 1 from hu.1]
  have lt : q v < q u := by unfold q boost; split_ifs <;> omega
  obtain ⟨p',hh,eq'⟩ := dropUnit (p.fail ⟨u,us⟩) p.small.le
    (fun i _ => (boost_le M M.load y i).trans (by have := loadBound M i; omega))
    p.eq p.bound (by
      intro A hA _ h2
      rcases h2.eq_or_lt with h|h
      · exact (p.floor _ hA).1 h.symm
      · exact le_trans (by decide) ((p.floor _ hA).2 h)) hp us vs uv.symm du lt
  let R := p'.restrict
  have h9 : 9 ≤ T.card := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨uv.ne,us⟩),card_erase_of_mem vs]
    unfold S
    rw [card_erase_of_mem (by simp [xy.ne]),card_erase_of_mem (mem_univ _),sizeUniv]
    have := sizeDouble da la
    omega
  have h13 : R.H ≤ 13 := by
    unfold R
    rw [patchH]
    exact hh.trans (by omega)
  have he (i) (hi : i ∈ T) : R.cDemand ⟨i,hi⟩ = M.demand i -
      (if M.Y.Adj x i then 1 else 0) - (if M.Y.Adj u i then 1 else 0) := by
    exact (demDegree M Q T ⟨i,hi⟩).trans ((eq' i hi).trans (by
      rw [eq i (mem_of_mem_erase (mem_of_mem_erase hi))]))
  have ux (i) (pi : M.IsPrivateTo i x) : ¬ M.Y.Adj u i :=
    fun h => xu ((pi u hu.1).mp h.symm).symm
  have xx (i) (pi : M.IsPrivateTo i u) : ¬ M.Y.Adj x i :=
    fun h => xu ((pi x hx.1).mp h.symm)
  simp only [mem_insert,mem_singleton,not_or] at hy hv
  have ha : a ∈ T := by simp [T,S,xa.ne',Ne.symm hy.2.1,show a ≠ v from fun h => ux a pa (h.symm ▸ uv),
      show a ≠ u by intro h; subst a; omega]
  have hb : b ∈ T := by simp [T,S,xb.ne',Ne.symm hy.2.2,show b ≠ v from fun h => ux b pb (h.symm ▸ uv),
      show b ≠ u by intro h; subst b; omega]
  have hc : c ∈ T := by simp [T,S,uc.ne',Ne.symm hv.2.1,show c ≠ y from fun h => xx c pc (h.symm ▸ xy),
      show c ≠ x by intro h; subst c; omega]
  have hd : e ∈ T := by simp [T,S,ue.ne',Ne.symm hv.2.2,show e ≠ y from fun h => xx e pe (h.symm ▸ xy),
      show e ≠ x by intro h; subst e; omega]
  have ht : z ∈ T := by simp [T,S,zx.ne,zu.ne,Ne.symm hy.1,Ne.symm hv.1]
  have zval : R.cDemand ⟨z,ht⟩ = M.demand z - 2 := by rw [he z ht]; simp [zx.symm,zu.symm]; omega
  have ac (i j) (pi : M.IsPrivateTo i x) (ej : M.Y.Adj u j) : i ≠ j :=
    fun h => ux _ pi (h.symm ▸ ej)
  obtain ⟨ant,hh'⟩ := endPairs R h9 h13 ⟨z,ht⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨e,hd⟩
    (by rw [zval]; omega)
    ((he a ha).trans (by simp [xa,ux a pa,show M.demand a = 2 from da]))
    ((he b hb).trans (by simp [xb,ux b pb,show M.demand b = 2 from db]))
    ((he c hc).trans (by simp [uc,xx c pc,show M.demand c = 2 from dc]))
    ((he e hd).trans (by simp [ue,xx e pe,show M.demand e = 2 from de]))
    ab ce za zb zc ze (fun h => ac a c pa uc (congrArg Subtype.val h))
    (fun h => ac a e pa ue (congrArg Subtype.val h))
    (fun h => ac b c pb uc (congrArg Subtype.val h))
    (fun h => ac b e pb ue (congrArg Subtype.val h))
  rw [zval] at hh'
  refine ⟨?_,by omega⟩
  intro i hi j hj
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact ant (Set.mem_insert _ _) (Set.mem_insert _ _)
  · exact ant (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl)
  · exact ant (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _)
  · exact ant (Set.mem_insert_of_mem _ rfl) (Set.mem_insert_of_mem _ rfl)

end EarthMoon
