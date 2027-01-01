# Every Biplanar Graph Is 11-Choosable: A Bound of Eleven Colors for the Earth–Moon Problem

**Daniel J. Healy** ([AttractorState.com](https://AttractorState.com)) and **Liz Lemma** ([LizLemma.com](https://LizLemma.com))

This repository contains the self-contained mathematical manuscript ([`paper/paper.pdf`](paper/paper.pdf)) and complete, machine-checked Lean 4 formalization ([`lean/`](lean/)) proving that **every finite simple biplanar (thickness-two) graph is $11$-choosable ($\chi_\ell(G) \le 11$) and properly $11$-colorable ($\chi(G) \le 11$)**.

In 1959, Gerhard Ringel posed the two-map coloring problem—later popularized by Martin Gardner (1980) as the *Earth–Moon problem*—asking for the maximum chromatic number $M$ of a finite simple graph whose edge set decomposes into two planar spanning subgraphs. Since Thomas Sulanke's 1974 construction of the $9$-chromatic biplanar join $K_6 \vee C_5$, the bounds have stood at $9 \le M \le 12$. Our result improves the upper bound to:

$$9 \le M \le 11.$$

---

## Main Formalized Theorems

The public specification consists of just **153 lines of Lean 4** across two files:
- [`lean/EarthMoon/Defs.lean`](lean/EarthMoon/Defs.lean) (114 lines): defines combinatorial genus-$0$ Edmonds–Heffter dart rotation maps (`PlanarMap`, `IsPlanar`), two-layer planar decompositions (`IsBiplanar`), the rational signed edge-difference polynomial $P_G(x) = \prod_{uv \in E(G)} (x_u - x_v)$ on shared vertex variables (`graphPolynomial`), and list colorability (`IsChoosable`), alongside Mathlib's `SimpleGraph.Colorable`.
- [`Challenge.lean`](Challenge.lean) (39 lines): states the two main theorems importing **only** `EarthMoon.Defs`:

```lean
/-- Theorem 1 (Rational Cap-Ten Graph-Polynomial Survival; Theorem 8.2 in paper.pdf). -/
theorem biplanar_cap10_survival
    {V : Type} [Fintype V] (G : SimpleGraph V) (ω : EdgeOrientation G)
    (hG : IsBiplanar G) :
    ∃ α : V →₀ ℕ, (∀ v : V, α v ≤ 10) ∧
      (graphPolynomial G ω).coeff α ≠ 0

/-- Theorem 2 (Universal 11-Choosability and Earth–Moon M ≤ 11 Bound; Theorem 8.5 in paper.pdf). -/
theorem biplanar_eleven_choosable_and_colorable
    {V : Type} [Fintype V] (G : SimpleGraph V) (hG : IsBiplanar G) :
    IsChoosable G 11 ∧ G.Colorable 11
```

Both theorems are proved unconditionally in [`lean/`](lean/) (`leanprover/lean4:v4.37.1`, Mathlib `v4.37.1`), with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide` / compiler-trust axioms**—depending solely on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Repository Layout

| Path | Description |
| :--- | :--- |
| [`paper/paper.pdf`](paper/paper.pdf) | Compiled 148-page self-contained mathematical paper (Sections 1–8) |
| [`paper/`](paper/) | Complete LaTeX sources (`paper.tex`, `macros.tex`, `sec1`–`sec5b`) |
| [`Challenge.lean`](Challenge.lean) | Standalone public challenge statements (`import EarthMoon.Defs` only) |
| [`lean/EarthMoon/Defs.lean`](lean/EarthMoon/Defs.lean) | Minimal trusted ambient definitions (`PlanarMap`, `IsPlanar`, `IsBiplanar`, `graphPolynomial`, `IsChoosable`) |
| [`lean/`](lean/) | Complete Lean 4 proof package (`68` `.lean` files, ~105k lines; `EarthMoon` and `Solution` targets) |
| [`PAPER_TO_LEAN.md`](PAPER_TO_LEAN.md) | Complete 97-row cross-walk mapping every Definition, Proposition, Lemma, and Theorem in `paper.pdf` to its exact Lean declaration, file, and line |
| [`comparator.json`](comparator.json) | Configuration for independent zero-trust verification via [`lake comparator`](https://github.com/leanprover/comparator) |
| [`comparator_report.json`](comparator_report.json) | Output from Linux `bubblewrap`-sandboxed `lake comparator` + `leanchecker` export replay (`"judgement": "accepted"`) |
| [`scripts/verify.sh`](scripts/verify.sh) | One-command build, axiom check, and clean-room `lake comparator` runner |

---

## Proof Architecture

1. **Combinatorial Planar Foundation (`Section 1`, `EarthMoon/Planar/`):** Formulates planarity via genus-$0$ Edmonds–Heffter dart rotation systems without continuous surface topology; proves component/minor heredity, Euler edge bounds ($e(G) \le 6|V| - 12$), same-vertex sphere triangulation completion, and non-biplanarity of $K_9$.
2. **Capped Graph Polynomials & Least-Order Loaded Minima (`Section 2`, `EarthMoon/Polynomial/`):** Develops shift isomorphisms, Vandermonde division kernels, nonadjacent clique-merging with duplicate spoke suppression, short-patch shifts, and reciprocal variable reversal in $\mathbb{Q}[x_V] / \langle x_v^{a_v+1} \rangle$; extracts a least-order loaded failure $(Y, p)$ inside any hypothetical connected $\delta(D) \ge 11$ core $D$ and proves Master Reduction Lemmas M1–M4.
3. **Local Residual Unit & Unrestricted Triangle Structure (`Sections 3–4`, `EarthMoon/Local/`):** Bounds unit-pair loads, double-neighborhood components, $+4$-per-leaf residual unit-tree potentials, single-layer $4$-paths, attached leaves, and claws unconditionally, establishing the sharp excess-$13$ charged-triangle dichotomy and low-center common-pair bounds.
4. **Two-Layer Counting Completions & Local Hall Placement (`Section 5`, `EarthMoon/Regions/`):** Derives the exact unit-deficit identity $\sum_{x \in L} \delta_x = 2\xi + a + s + 24 - 2h \ge 2\xi + a + 2$ on two independent sphere-triangulation completions of $Y$, settles preliminary $\le 2$-center owners, and proves Simultaneous Undivided Local Hall Placement across all $2\sigma$ layer-insertion places via dual cut-component Euler rank and $\mathbb{F}_2$ wheel-cycle independence.
5. **Simultaneous Two-Layer Discharging, Peeling & Nullstellensatz (`Sections 6–8`, `EarthMoon/Allocation/`, `EarthMoon/Reduction/`):** Constructs a simultaneous fractional allocation schedule covering every positive-deficit unit $x \in L$ while respecting every low- and high-center recipient capacity $2(b_z - 2)$ and net auxiliary insertion capacity $a$, yielding $\sum_{x \in L} \delta_x \le 2\xi + a$ (contradiction). Degree-$\le 10$ vertex peeling and univariate Lagrange Combinatorial Nullstellensatz evaluation conclude $\chi_\ell(G) \le 11$ and $M \le 11$.

---

## Verification & Reproduction

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.1` from [`lean/lean-toolchain`](lean/lean-toolchain))
- Python 3 (used by `scripts/verify.sh` to parse `#print axioms`)

### 1. Build the Lean 4 Proof & Audit Axioms

From the repository root:

```bash
./scripts/verify.sh
```

Or manually inside `lean/`:

```bash
cd lean
lake exe cache get
lake build EarthMoon Solution
```

`scripts/verify.sh` checks that `lean/` never imports `Challenge.lean`, builds `EarthMoon` and `Solution`, and verifies via `#print axioms` that both `EarthMoon.biplanar_cap10_survival` and `EarthMoon.biplanar_eleven_choosable_and_colorable` depend only on `[propext, Classical.choice, Quot.sound]`.

### 2. Independent Zero-Trust Verification with `lake comparator`

If [`comparator`](https://github.com/leanprover/comparator) is installed on a Linux host with `bubblewrap` (`bwrap`):

```bash
./scripts/verify.sh --comparator
```

(On macOS where Linux `bwrap` is unavailable, `./scripts/verify.sh --comparator-unsandboxed` runs `lake comparator --inadvisably-no-sandbox`.) The pre-recorded Linux `bubblewrap`-sandboxed report is provided in [`comparator_report.json`](comparator_report.json).

### 3. Recompile the LaTeX Paper

With TeX Live (`latexmk` / `pdflatex`):

```bash
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

---

## License

Released under the [Apache License 2.0](LICENSE).
