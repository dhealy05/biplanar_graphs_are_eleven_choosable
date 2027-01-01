import EarthMoon.Reduction.Peeling
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Combinatorial Nullstellensatz Grid Evaluation and Universal 11-Choosability ($M \le 11$)

Main declarations:
- `EarthMoon.combinatorial_nullstellensatz_grid_eval`
- `EarthMoon.biplanar_eleven_choosable_and_colorable`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

/-- **Theorem: Combinatorial Nullstellensatz Grid
    Evaluation for the Signed Edge-Difference Graph Polynomial.**
    Whenever `[x^α] P_G ≠ 0` over `ℚ` and `(S v)_{v ∈ V}` are finite subsets of `ℚ` with
    `|S v| = α v + 1` for every `v : V`, there exists `c : V → ℚ` with `c v ∈ S v` for all `v`
    such that `P_G(c) ≠ 0` (making `c` a proper list coloring of `G`). -/
theorem combinatorial_nullstellensatz_grid_eval
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ω : EdgeOrientation G)
    (α : V →₀ ℕ) (hCoeff : (graphPolynomial G ω).coeff α ≠ 0)
    (S : V → Finset ℚ) (hCard : ∀ v : V, (S v).card = α v + 1) :
    ∃ c : V → ℚ, (∀ v : V, c v ∈ S v) ∧
      MvPolynomial.eval c (graphPolynomial G ω) ≠ 0 := by
  classical
  have hHom : (graphPolynomial G ω).IsHomogeneous (∑ _ : G.edgeSet, 1) := by
    unfold graphPolynomial
    exact MvPolynomial.IsHomogeneous.prod _ _ (fun _ => 1) fun _ _ =>
      (MvPolynomial.isHomogeneous_X ℚ _).sub (MvPolynomial.isHomogeneous_X ℚ _)
  refine MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    _ α hCoeff ?_ S (fun v => by rw [hCard]; exact Nat.lt_succ_self _)
  have hne : graphPolynomial G ω ≠ 0 := by
    intro h
    simp [h] at hCoeff
  rw [hHom.totalDegree hne]
  symm
  by_contra h
  exact hCoeff (hHom.coeff_eq_zero h)

private lemma proper_of_eval_ne_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ω : EdgeOrientation G) (c : V → ℚ)
    (hc : MvPolynomial.eval c (graphPolynomial G ω) ≠ 0) {u v : V}
    (huv : G.Adj u v) : c u ≠ c v := by
  classical
  intro heq
  apply hc
  unfold graphPolynomial
  rw [map_prod]
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, sub_eq_zero]
  rcases Sym2.eq_iff.mp (ω.edge_eq e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (congrArg c h₁).trans (heq.trans (congrArg c h₂).symm)
  · exact (congrArg c h₁).trans (heq.symm.trans (congrArg c h₂).symm)

/-- **Theorem 2:
    Universal 11-Choosability and Earth–Moon $M \le 11$ Bound.**
    Every finite simple biplanar graph `G` is `11`-choosable (`IsChoosable G 11`) and properly
    `11`-colorable (`G.Colorable 11`). Elaborated type matches standalone `Challenge.lean`
    identically. -/
theorem biplanar_eleven_choosable_and_colorable
    {V : Type} [Fintype V] (G : SimpleGraph V) (hG : IsBiplanar G) :
    IsChoosable G 11 ∧ G.Colorable 11 := by
  classical
  have hd : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.val := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩
  choose d hd using hd
  let ω : EdgeOrientation G := ⟨d, hd⟩
  obtain ⟨α, hα, hCoeff⟩ := biplanar_cap10_survival G ω hG
  have hchoose : IsChoosable G 11 := by
    intro C L hL
    -- Encode the finite union so that each color has the same code at every vertex.
    let U := Finset.univ.biUnion L
    obtain ⟨f, _, hf⟩ := U.finite_toSet.exists_injOn_of_encard_le
      (t := (Set.univ : Set ℚ)) (by rw [Set.encard_eq_top (Set.infinite_univ)]; exact le_top)
    have hsize (v : V) : α v + 1 ≤ ((L v).image f).card := by
      rw [Finset.card_image_of_injOn (hf.mono (by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hx⟩))]
      exact (Nat.succ_le_succ (hα v)).trans (hL v)
    choose S hS hcard using fun v => Finset.exists_subset_card_eq (hsize v)
    obtain ⟨c, hc, hne⟩ := combinatorial_nullstellensatz_grid_eval G ω α hCoeff S hcard
    choose φ hφ hcode using fun v => Finset.mem_image.mp (hS v (hc v))
    refine ⟨φ, hφ, ?_⟩
    intro u v huv heq
    exact proper_of_eval_ne_zero ω c hne huv
      ((hcode u).symm.trans ((congrArg f heq).trans (hcode v)))
  obtain ⟨φ, _, hφ⟩ := hchoose (fun _ => Finset.univ : V → Finset (Fin 11)) (by simp)
  exact ⟨hchoose, ⟨Coloring.mk φ (fun h => hφ h)⟩⟩

end EarthMoon
