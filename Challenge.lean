import EarthMoon.Defs

/-!
# Public Challenge Statements for the Earth–Moon $M \le 11$ Proof

This standalone challenge module imports **only** `EarthMoon.Defs` (and is never imported by
`EarthMoon` or `Solution.lean`). It records the two main public theorems:

1. **`biplanar_cap10_survival`:** For every finite simple biplanar graph `G` (including
   disconnected and empty graphs) and every per-edge subtraction order `ω`, the rational
   signed edge-difference polynomial `graphPolynomial G ω` has a nonzero collected
   coefficient `[x^α] P_G ≠ 0` with `0 ≤ α v ≤ 10` at every vertex `v`.
2. **`biplanar_eleven_choosable_and_colorable`:** Every finite simple biplanar graph `G` is
   `11`-choosable (`IsChoosable G 11`, $\chi_\ell(G) \le 11$) and properly `11`-colorable
   (`G.Colorable 11`, establishing the Earth–Moon upper bound $M \le 11$).
-/

namespace EarthMoon

/-- **Theorem 1 (Rational Cap-Ten Graph-Polynomial Survival).**
    For every finite simple biplanar graph `G` and every choice of edge orientation `ω`,
    `P_G(x) = ∏_{uv ∈ E(G)} (x_u - x_v)` over `ℚ` has a nonzero collected coefficient
    `(graphPolynomial G ω).coeff α ≠ 0` with `α v ≤ 10` for all `v : V`. -/
theorem biplanar_cap10_survival
    {V : Type} [Fintype V] (G : SimpleGraph V) (ω : EdgeOrientation G)
    (hG : IsBiplanar G) :
    ∃ α : V →₀ ℕ, (∀ v : V, α v ≤ 10) ∧
      (graphPolynomial G ω).coeff α ≠ 0 := by
  sorry

/-- **Theorem 2 (Universal 11-Choosability and Earth–Moon $M \le 11$ Bound).**
    Every finite simple biplanar graph `G` is `11`-choosable ($\chi_\ell(G) \le 11$) and admits
    a proper vertex coloring with at most `11` colors (`G.Colorable 11`, giving $M \le 11$). -/
theorem biplanar_eleven_choosable_and_colorable
    {V : Type} [Fintype V] (G : SimpleGraph V) (hG : IsBiplanar G) :
    IsChoosable G 11 ∧ G.Colorable 11 := by
  sorry

end EarthMoon
