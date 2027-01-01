# Paper-to-Lean Cross-Walk (`M ≤ 11`)

Every numbered Definition, Proposition, Lemma, and Theorem in [`paper/paper.pdf`](paper/paper.pdf) (`97` formal items across Sections 1–8) is formalized and machine-checked with zero `sorry` axioms in [`lean/`](lean/).

The two public theorems stated in [`Challenge.lean`](Challenge.lean) correspond to:
- **Theorem 8.2 (p. 146)** — [`EarthMoon.biplanar_cap10_survival`](lean/EarthMoon/Reduction/Peeling.lean#L190)
- **Theorem 8.5 (p. 148)** — [`EarthMoon.biplanar_eleven_choosable_and_colorable`](lean/EarthMoon/Reduction/Nullstellensatz.lean#L66)

## Section 1 — Introduction and Combinatorial Planar Foundation (`paper/sec1_planar_foundation.tex`)

| Paper Item | PDF Page | Title | Lean 4 Declaration | Source Location |
| :--- | :---: | :--- | :--- | :--- |
| **Definition 1.1** | 5 | Combinatorial genus-zero planar map | `EarthMoon.PlanarMap` | [`lean/EarthMoon/Defs.lean:57`](lean/EarthMoon/Defs.lean#L57) |
| **Definition 1.2** | 6 | Planar graph | `EarthMoon.IsPlanar` | [`lean/EarthMoon/Defs.lean:73`](lean/EarthMoon/Defs.lean#L73) |
| **Definition 1.3** | 6 | Biplanar graph | `EarthMoon.IsBiplanar` | [`lean/EarthMoon/Defs.lean:78`](lean/EarthMoon/Defs.lean#L78) |
| **Lemma 1.4** | 6 | Universal genus nonnegativity, component decomposition, and minor heredity | `EarthMoon.isPlanar_induce_and_deleteEdges` | [`lean/EarthMoon/Planar/Heredity.lean:744`](lean/EarthMoon/Planar/Heredity.lean#L744) |
| **Lemma 1.5** | 9 | Euler planar and biplanar edge bounds and critical cores | `EarthMoon.biplanar_edge_bound` | [`lean/EarthMoon/Planar/Heredity.lean:920`](lean/EarthMoon/Planar/Heredity.lean#L920) |
| **Lemma 1.6** | 10 | Combinatorial face-addition and cycle separation on planar maps | `EarthMoon.planarMap_cycle_separation` | [`lean/EarthMoon/Planar/Triangulation.lean:857`](lean/EarthMoon/Planar/Triangulation.lean#L857) |
| **Definition 1.7** | 12 | Combinatorial sphere triangulation | `EarthMoon.SphereTriangulation` | [`lean/EarthMoon/Defs.lean:83`](lean/EarthMoon/Defs.lean#L83) |
| **Lemma 1.8** | 12 | Structure and same-vertex-set completion of sphere triangulations | `EarthMoon.exists_sphereTriangulation_completion` | [`lean/EarthMoon/Planar/Triangulation.lean:1084`](lean/EarthMoon/Planar/Triangulation.lean#L1084) |
| **Theorem 1.9** | 14 | Non-biplanarity of $K_9$ | `EarthMoon.not_isBiplanar_completeGraph_nine` | [`lean/EarthMoon/Planar/NoBiplanarK9.lean:646`](lean/EarthMoon/Planar/NoBiplanarK9.lean#L646) |

## Section 2 — Capped Graph Polynomials, Loaded Minima, and Master Reductions (`paper/sec2_polynomial_minimum.tex`)

| Paper Item | PDF Page | Title | Lean 4 Declaration | Source Location |
| :--- | :---: | :--- | :--- | :--- |
| **Definition 2.1** | 17 | Oriented Graph and Multigraph Polynomials | `EarthMoon.graphPolynomial` | [`lean/EarthMoon/Defs.lean:97`](lean/EarthMoon/Defs.lean#L97) |
| **Definition 2.2** | 18 | Capped Ideals, Quotient Algebras, Cap Failure, and Payments | `EarthMoon.CapFails` | [`lean/EarthMoon/Defs.lean:105`](lean/EarthMoon/Defs.lean#L105) |
| **Proposition 2.3** | 18 | Orientation Sign Rule, Truncation, Shift Isomorphism, and Zero Specialization | `EarthMoon.capFails_iff_coeff_zero` | [`lean/EarthMoon/Polynomial/CappedRing.lean:714`](lean/EarthMoon/Polynomial/CappedRing.lean#L714) |
| **Lemma 2.4** | 20 | Vandermonde Remainder Annihilation and Kernel Division Identity | `EarthMoon.vandermonde_kernel_identity` | [`lean/EarthMoon/Polynomial/CappedRing.lean:775`](lean/EarthMoon/Polynomial/CappedRing.lean#L775) |
| **Theorem 2.5** | 21 | Clique Merging, Hub Spoke Omission, and Cyclic Independent-Set Omissions | `EarthMoon.clique_merge_and_cyclic_omissions` | [`lean/EarthMoon/Polynomial/Merging.lean:976`](lean/EarthMoon/Polynomial/Merging.lean#L976) |
| **Theorem 2.6** | 24 | Inverse-Series Annihilation and Uncapped Shift Identity for a One-Short Patch | `EarthMoon.short_patch_annihilation_and_shifts` | [`lean/EarthMoon/Polynomial/Merging.lean:1664`](lean/EarthMoon/Polynomial/Merging.lean#L1664) |
| **Lemma 2.7** | 26 | Reciprocal Variable Reversal and Forced-Cut Gluing | `EarthMoon.reciprocal_reversal_and_cut_gluing` | [`lean/EarthMoon/Polynomial/CappedRing.lean:807`](lean/EarthMoon/Polynomial/CappedRing.lean#L807) |
| **Definition 2.8** | 27 | Admissible Degree-Loss Loaded Failures, Least-Order Minima, Potentials, and Charged Restrictions | `EarthMoon.LoadedMinFailure` | [`lean/EarthMoon/Polynomial/Base.lean:93`](lean/EarthMoon/Polynomial/Base.lean#L93) |
| **Theorem 2.9** | 28 | Existence and Structural Properties of a Least-Order Loaded Failure | `EarthMoon.loaded_minimum_properties` | [`lean/EarthMoon/Polynomial/LoadedMin.lean:438`](lean/EarthMoon/Polynomial/LoadedMin.lean#L438) |
| **Theorem 2.10** | 30 | Unit Sites Form a Matching and Isolates | `EarthMoon.unit_sites_matching` | [`lean/EarthMoon/Polynomial/LoadedMin.lean:1003`](lean/EarthMoon/Polynomial/LoadedMin.lean#L1003) |
| **Theorem 2.11** | 32 | Short-Set Clique Boundary and Exclusion of Common Doubles at Unit Edges | `EarthMoon.short_clique_boundary` | [`lean/EarthMoon/Polynomial/LoadedMin.lean:1018`](lean/EarthMoon/Polynomial/LoadedMin.lean#L1018) |
| **Theorem 2.12** | 33 | Endpoint Load Bound on Every Unit Edge | `EarthMoon.unit_edge_loads_le_one` | [`lean/EarthMoon/Polynomial/LoadedMin.lean:1039`](lean/EarthMoon/Polynomial/LoadedMin.lean#L1039) |
| **Lemma 2.13** | 33 | Master Lemma M1: Charged Restrictions, Cascade Release, and the $(5, 9, 12)$ Potential Floor | `EarthMoon.master_charged_restriction_floor` | [`lean/EarthMoon/Polynomial/Master.lean:963`](lean/EarthMoon/Polynomial/Master.lean#L963) |
| **Lemma 2.14** | 35 | Master Lemma M2: Shortfall Tableau Tests, Clique-Exempted Deletions, and Universal Corollaries | `EarthMoon.master_short_token_and_clique_release` | [`lean/EarthMoon/Polynomial/Master.lean:1993`](lean/EarthMoon/Polynomial/Master.lean#L1993) |
| **Lemma 2.15** | 40 | Master Lemma M3: Single and Two-Stage Nonedge Mergers with Common-Clique Suppression | `EarthMoon.master_nonedge_merger_suppression` | [`lean/EarthMoon/Polynomial/Master.lean:2226`](lean/EarthMoon/Polynomial/Master.lean#L2226) |
| **Lemma 2.16** | 41 | Master Lemma M4: Symmetric Diagonal Propagation and Euler-Derivation Contact Equality | `EarthMoon.master_symmetric_contact_polynomial` | [`lean/EarthMoon/Polynomial/Master.lean:2835`](lean/EarthMoon/Polynomial/Master.lean#L2835) |

## Section 3 — Residual Unit Components and Double-Neighborhood Structure (`paper/sec3a_unit_components.tex`)

| Paper Item | PDF Page | Title | Lean 4 Declaration | Source Location |
| :--- | :---: | :--- | :--- | :--- |
| **Lemma 3.1** | 43 | Matched unit load bound and strict four-part excess from eight units | `EarthMoon.matched_unit_load_le_one` | [`lean/EarthMoon/Local/UnitConnections.lean:271`](lean/EarthMoon/Local/UnitConnections.lean#L271) |
| **Lemma 3.2** | 45 | A single short power forces residual degree at least two | `EarthMoon.short_power_residual_degree_ge_two` | [`lean/EarthMoon/Local/UnitConnections.lean:462`](lean/EarthMoon/Local/UnitConnections.lean#L462) |
| **Lemma 3.3** | 46 | At most two connections between two doubles through units or a direct edge | `EarthMoon.double_pair_unit_connections_le_two` | [`lean/EarthMoon/Local/UnitConnections.lean:3231`](lean/EarthMoon/Local/UnitConnections.lean#L3231) |
| **Lemma 3.4** | 48 | Tight subsets and residual unit components after charging one lower-load neighbor | `EarthMoon.lower_neighbor_release` | [`lean/EarthMoon/Local/LowerNeighbor.lean:2188`](lean/EarthMoon/Local/LowerNeighbor.lean#L2188) |
| **Lemma 3.5** | 50 | A common clique of doubles at nonadjacent poles is strictly smaller than the demand sum | `EarthMoon.common_double_clique_lt_demand_sum` | [`lean/EarthMoon/Local/UnitConnections.lean:1914`](lean/EarthMoon/Local/UnitConnections.lean#L1914) |
| **Lemma 3.6** | 51 | Nine common unloaded high-center contacts of a lower-neighbor residual triangle | `EarthMoon.lower_neighbor_triangle_nine_centers` | [`lean/EarthMoon/Local/LowerNeighbor.lean:2229`](lean/EarthMoon/Local/LowerNeighbor.lean#L2229) |
| **Lemma 3.7** | 53 | Double-neighborhood components at arbitrary maximum degree | `EarthMoon.double_neighborhood_link_bounds` | [`lean/EarthMoon/Local/DoubleLinks.lean:5129`](lean/EarthMoon/Local/DoubleLinks.lean#L5129) |
| **Lemma 3.8** | 55 | Zero endpoint charges on unit paths after marking two nonadjacent neighbors of a matched unit | `EarthMoon.matched_unit_pair_path_endpoints_zero` | [`lean/EarthMoon/Local/DoubleLinks.lean:5177`](lean/EarthMoon/Local/DoubleLinks.lean#L5177) |
| **Lemma 3.9** | 56 | Clique number at most three among double neighbors of a unit | `EarthMoon.unit_double_neighbors_clique_le_three` | [`lean/EarthMoon/Local/DoubleLinks.lean:5210`](lean/EarthMoon/Local/DoubleLinks.lean#L5210) |
| **Lemma 3.10** | 57 | Charged residual unit-edge bounds at excess fourteen and two-sided center rigidity | `EarthMoon.charged_edge_estimate_and_side_rigidity` | [`lean/EarthMoon/Local/DoubleLinks.lean:5219`](lean/EarthMoon/Local/DoubleLinks.lean#L5219) |
| **Lemma 3.11** | 58 | Locally minimum load at least two at an isolated unit forces a double matching | `EarthMoon.local_min_load_two_double_matching` | [`lean/EarthMoon/Local/DoubleLinks.lean:5259`](lean/EarthMoon/Local/DoubleLinks.lean#L5259) |
| **Lemma 3.12** | 58 | Potential increases by four per induced residual unit leaf | `EarthMoon.residual_unit_leaf_potential` | [`lean/EarthMoon/Local/LeafAndPath.lean:2540`](lean/EarthMoon/Local/LeafAndPath.lean#L2540) |
| **Lemma 3.13** | 59 | Positively charged unit-triangle exterior lists and two triangles sharing a vertex | `EarthMoon.two_unit_triangles_excess_ge_eighteen` | [`lean/EarthMoon/Local/LeafAndPath.lean:2608`](lean/EarthMoon/Local/LeafAndPath.lean#L2608) |
| **Lemma 3.14** | 59 | Charge thresholds on induced three-vertex residual unit paths | `EarthMoon.three_unit_path_charge_thresholds` | [`lean/EarthMoon/Local/LeafAndPath.lean:2689`](lean/EarthMoon/Local/LeafAndPath.lean#L2689) |
| **Lemma 3.15** | 60 | Two-mark deletion and second identification at a unit–double edge | `EarthMoon.unit_double_two_mark_deletion` | [`lean/EarthMoon/Local/DoubleComponents.lean:861`](lean/EarthMoon/Local/DoubleComponents.lean#L861) |
| **Lemma 3.16** | 61 | Six-site fan propagation along five consecutive double neighbors | `EarthMoon.five_double_fan_propagation` | [`lean/EarthMoon/Local/DoubleComponents.lean:2627`](lean/EarthMoon/Local/DoubleComponents.lean#L2627) |
| **Lemma 3.17** | 62 | Three-deletion triangle squeeze at an isolated unit | `EarthMoon.three_deletion_triangle_squeeze` | [`lean/EarthMoon/Local/DoubleComponents.lean:2645`](lean/EarthMoon/Local/DoubleComponents.lean#L2645) |
| **Lemma 3.18** | 62 | Double neighbors of a unit induce only small cliques and short paths | `EarthMoon.unit_double_neighbors_small_components` | [`lean/EarthMoon/Local/DoubleComponents.lean:2872`](lean/EarthMoon/Local/DoubleComponents.lean#L2872) |
| **Lemma 3.19** | 64 | Disjoint residual unit cliques and independent unit neighbors of doubles at excess twelve | `EarthMoon.excess_twelve_unit_cliques_and_double_indep` | [`lean/EarthMoon/Local/ExcessTwelveThirteen.lean:3671`](lean/EarthMoon/Local/ExcessTwelveThirteen.lean#L3671) |
| **Lemma 3.20** | 64 | Charges vanish to distance two from a non-$K_8$ tight unit triangle | `EarthMoon.tight_unit_triangle_zero_charge_distance_two` | [`lean/EarthMoon/Local/ExcessTwelveThirteen.lean:3692`](lean/EarthMoon/Local/ExcessTwelveThirteen.lean#L3692) |
| **Lemma 3.21** | 65 | No eight-clique of residual units at excess thirteen and excess-twelve classification | `EarthMoon.excess_thirteen_no_unit_k8_and_edge_charge` | [`lean/EarthMoon/Local/ExcessTwelveThirteen.lean:3720`](lean/EarthMoon/Local/ExcessTwelveThirteen.lean#L3720) |
| **Lemma 3.22** | 65 | Residual unit components have order at most three through excess thirteen | `EarthMoon.excess_thirteen_unit_component_le_three` | [`lean/EarthMoon/Local/ExcessTwelveThirteen.lean:3777`](lean/EarthMoon/Local/ExcessTwelveThirteen.lean#L3777) |
| **Lemma 3.23** | 66 | Cross edges between private flank pairs at a low center form at most a matching | `EarthMoon.low_center_private_flank_matching` | [`lean/EarthMoon/Local/LowTwoMarkAndPath.lean:1488`](lean/EarthMoon/Local/LowTwoMarkAndPath.lean#L1488) |
| **Lemma 3.24** | 66 | Two-mark suppression and forced contacts at a low center | `EarthMoon.low_center_two_mark_suppression` | [`lean/EarthMoon/Local/LowTwoMarkAndPath.lean:1082`](lean/EarthMoon/Local/LowTwoMarkAndPath.lean#L1082) |
| **Lemma 3.25** | 67 | No two adjacent residual doubles share two nonadjacent residual units at excess thirteen | `EarthMoon.no_adjacent_doubles_sharing_independent_units` | [`lean/EarthMoon/Local/LowTwoMarkAndPath.lean:3104`](lean/EarthMoon/Local/LowTwoMarkAndPath.lean#L3104) |
| **Lemma 3.26** | 68 | Full unit-privacy of an induced four-double path at an isolated unit | `EarthMoon.four_double_path_private` | [`lean/EarthMoon/Local/LowTwoMarkAndPath.lean:1749`](lean/EarthMoon/Local/LowTwoMarkAndPath.lean#L1749) |
| **Lemma 3.27** | 68 | Strict exterior demands on residual three-vertex paths through excess fifteen | `EarthMoon.three_unit_path_strict_exterior_fifteen` | [`lean/EarthMoon/Local/LeafAndPath.lean:2737`](lean/EarthMoon/Local/LeafAndPath.lean#L2737) |

## Section 4 — Unrestricted Claw, Common-Pair, and Charged-Triangle Dichotomy (`paper/sec3b_unrestricted_triangles.tex`)

| Paper Item | PDF Page | Title | Lean 4 Declaration | Source Location |
| :--- | :---: | :--- | :--- | :--- |
| **Lemma 4.1** | 69 | Shared double triangle forces two unloaded isolated units | `EarthMoon.shared_double_triangle_isolated_units` | [`lean/EarthMoon/Local/DoubleTriangles.lean:646`](lean/EarthMoon/Local/DoubleTriangles.lean#L646) |
| **Lemma 4.2** | 71 | Simultaneous exclusivity of double-triangle spokes through demand four | `EarthMoon.double_triangle_spokes_exclusive_le_four` | [`lean/EarthMoon/Local/DoubleTriangles.lean:2414`](lean/EarthMoon/Local/DoubleTriangles.lean#L2414) |
| **Lemma 4.3** | 73 | Two private members of a double triangle at an isolated unit | `EarthMoon.double_triangle_two_private_members` | [`lean/EarthMoon/Local/DoubleTriangles.lean:675`](lean/EarthMoon/Local/DoubleTriangles.lean#L675) |
| **Lemma 4.4** | 73 | Active neighbors at a charged residual unit edge and excess-fourteen triangle | `EarthMoon.charged_unit_edge_four_active_neighbors` | [`lean/EarthMoon/Local/DoubleTriangles.lean:4447`](lean/EarthMoon/Local/DoubleTriangles.lean#L4447) |
| **Lemma 4.5** | 75 | Vanishing charge on a single-layer residual four-path | `EarthMoon.single_layer_four_path_zero_charge` | [`lean/EarthMoon/Local/CrowdedLowAndFourPath.lean:2664`](lean/EarthMoon/Local/CrowdedLowAndFourPath.lean#L2664) |
| **Lemma 4.6** | 77 | Unit independence, common-neighbor cliques, and double sharing at crowded low centers | `EarthMoon.crowded_low_center_cliques_and_sharing` | [`lean/EarthMoon/Local/CrowdedLowAndFourPath.lean:2687`](lean/EarthMoon/Local/CrowdedLowAndFourPath.lean#L2687) |
| **Lemma 4.7** | 78 | Potential of a residual double with a unit edge and independent leaves | `EarthMoon.double_with_unit_edge_and_leaves_potential` | [`lean/EarthMoon/Local/CrowdedLowAndFourPath.lean:2751`](lean/EarthMoon/Local/CrowdedLowAndFourPath.lean#L2751) |
| **Theorem 4.8** | 79 | Unrestricted residual claw vanishing and charged-triangle dichotomy | `EarthMoon.unrestricted_claw_and_triangle_dichotomy` | [`lean/EarthMoon/Local/ClawAndLowCommonPair.lean:5346`](lean/EarthMoon/Local/ClawAndLowCommonPair.lean#L5346) |
| **Lemma 4.9** | 81 | A positively charged residual double at excess twelve sees at most three residual units | `EarthMoon.charged_residual_double_at_most_three_units` | [`lean/EarthMoon/Local/ClawAndLowCommonPair.lean:5389`](lean/EarthMoon/Local/ClawAndLowCommonPair.lean#L5389) |
| **Theorem 4.10** | 82 | Attached-leaf zero-charge theorem and unrestricted low-center common-pair bound | `EarthMoon.attached_leaf_zero_charge_and_low_common_pair` | [`lean/EarthMoon/Local/ClawAndLowCommonPair.lean:5408`](lean/EarthMoon/Local/ClawAndLowCommonPair.lean#L5408) |

## Section 5 — Two-Layer Completions, Deficit Identity, and Local Hall Placement (`paper/sec4_planar_regions.tex`)

| Paper Item | PDF Page | Title | Lean 4 Declaration | Source Location |
| :--- | :---: | :--- | :--- | :--- |
| **Definition 5.1** | 85 | Two-layer counting completions and unit deficit invariants | `EarthMoon.TwoLayerCompletion` | [`lean/EarthMoon/Regions/Base.lean:21`](lean/EarthMoon/Regions/Base.lean#L21) |
| **Lemma 5.2** | 86 | Two-layer existence and exact unit deficit identity | `EarthMoon.unit_deficit_identity` | [`lean/EarthMoon/Regions/Base.lean:501`](lean/EarthMoon/Regions/Base.lean#L501) |
| **Lemma 5.3** | 87 | Charged unit-edge estimate and local unit-neighborhood bounds | `EarthMoon.charged_edge_and_unit_neighborhood_bounds` | [`lean/EarthMoon/Regions/ReservationHelpers.lean:3909`](lean/EarthMoon/Regions/ReservationHelpers.lean#L3909) |
| **Lemma 5.4** | 90 | Zero loads, full privacy, and center contacts on four-double paths | `EarthMoon.unloaded_four_double_path_contacts` | [`lean/EarthMoon/Regions/ReservationHelpers.lean:4028`](lean/EarthMoon/Regions/ReservationHelpers.lean#L4028) |
| **Lemma 5.5** | 91 | Privacy and high-center threshold of unloaded reservation triples | `EarthMoon.preliminary_reservation_triple_privacy` | [`lean/EarthMoon/Regions/ReservationHelpers.lean:4051`](lean/EarthMoon/Regions/ReservationHelpers.lean#L4051) |
| **Lemma 5.6** | 91 | Anticomplete residual unit edges around a double and reservation limits | `EarthMoon.no_two_anticomplete_unit_edges_at_double` | [`lean/EarthMoon/Regions/ReservationHelpers.lean:4089`](lean/EarthMoon/Regions/ReservationHelpers.lean#L4089) |
| **Lemma 5.7** | 93 | Preliminary owner assignments and weighted deferred expansion | `EarthMoon.preliminary_owner_assignments` | [`lean/EarthMoon/Regions/PreliminaryOwners.lean:16587`](lean/EarthMoon/Regions/PreliminaryOwners.lean#L16587) |
| **Definition 5.8** | 100 | Dual cut components and the seven layer-insertion request families | `EarthMoon.LayerRequestSystem` | [`lean/EarthMoon/Regions/Base.lean:522`](lean/EarthMoon/Regions/Base.lean#L522) |
| **Lemma 5.9** | 101 | Dual region rank identity and $\mathbb{F}_2$ wheel-cycle independence | `EarthMoon.dual_rank_and_wheel_independence` | [`lean/EarthMoon/Regions/HallPlacement.lean:368`](lean/EarthMoon/Regions/HallPlacement.lean#L368) |
| **Theorem 5.10** | 102 | Simultaneous undivided local Hall placement | `EarthMoon.unified_undivided_hall_placement` | [`lean/EarthMoon/Regions/HallPlacement.lean:1212`](lean/EarthMoon/Regions/HallPlacement.lean#L1212) |

## Section 6 — Simultaneous Discharging Allocation I: Open, Lower-Neighbor, and Three-Center Owners (`paper/sec5a_base_allocation.tex`)

| Paper Item | PDF Page | Title | Lean 4 Declaration | Source Location |
| :--- | :---: | :--- | :--- | :--- |
| **Definition 6.1** | 106 | Center Position Accounts, Offer Schedule, and Disjointness Invariants | `EarthMoon.AllocationSchedule` | [`lean/EarthMoon/Allocation/Base.lean:29`](lean/EarthMoon/Allocation/Base.lean#L29) |
| **Lemma 6.2** | 108 | Double-Triangle Pricing of Preliminary Six-Contact Groups | `EarthMoon.six_contact_group_triangle_pricing` | [`lean/EarthMoon/Allocation/Base.lean:117`](lean/EarthMoon/Allocation/Base.lean#L117) |
| **Lemma 6.3** | 110 | Open Four-Center, Open Low-Middle Turn, and Closed Six-Center Coverage | `EarthMoon.open_four_and_closed_six_coverage` | [`lean/EarthMoon/Allocation/Base.lean:384`](lean/EarthMoon/Allocation/Base.lean#L384) |
| **Lemma 6.4** | 111 | Unified Lower-Neighbor Split Collapse and Single Reservation Bound | `EarthMoon.lower_neighbor_split_one_reservation` | [`lean/EarthMoon/Allocation/Base.lean:1234`](lean/EarthMoon/Allocation/Base.lean#L1234) |
| **Lemma 6.5** | 113 | Mated Closed Three-Center Coverage | `EarthMoon.closed_triple_mated_coverage` | [`lean/EarthMoon/Allocation/OppositeTriangles.lean:2000`](lean/EarthMoon/Allocation/OppositeTriangles.lean#L2000) |
| **Lemma 6.6** | 115 | Marked Opposite Double-Triangle Coverage | `EarthMoon.marked_opposite_triangle_coverage` | [`lean/EarthMoon/Allocation/OppositeTriangles.lean:2047`](lean/EarthMoon/Allocation/OppositeTriangles.lean#L2047) |
| **Lemma 6.7** | 117 | Lower-Member Opposite Double-Triangle Coverage | `EarthMoon.lower_opposite_triangle_coverage` | [`lean/EarthMoon/Allocation/OppositeTriangles.lean:2137`](lean/EarthMoon/Allocation/OppositeTriangles.lean#L2137) |
| **Lemma 6.8** | 118 | Concentrated Closed Three-Center Coverage at Positive Load | `EarthMoon.concentrated_triple_load_one_coverage` | [`lean/EarthMoon/Allocation/ConcentratedTriples.lean:3431`](lean/EarthMoon/Allocation/ConcentratedTriples.lean#L3431) |
| **Lemma 6.9** | 119 | Unloaded Concentrated Three-Center Coverage with a Size-Three Gap | `EarthMoon.concentrated_triple_three_gap_coverage` | [`lean/EarthMoon/Allocation/ConcentratedTriples.lean:3462`](lean/EarthMoon/Allocation/ConcentratedTriples.lean#L3462) |
| **Lemma 6.10** | 119 | Unloaded Concentrated Three-Center Coverage with $(2, 2, 1)$ Gaps | `EarthMoon.concentrated_triple_two_two_one_coverage` | [`lean/EarthMoon/Allocation/ConcentratedTriples.lean:3493`](lean/EarthMoon/Allocation/ConcentratedTriples.lean#L3493) |
| **Lemma 6.11** | 120 | Simultaneous Ordinary Half-Payments on Full Spokes | `EarthMoon.ordinary_full_spoke_half_offers` | [`lean/EarthMoon/Allocation/SplitAndOpenTriples.lean:305`](lean/EarthMoon/Allocation/SplitAndOpenTriples.lean#L305) |
| **Lemma 6.12** | 121 | Excess-Fourteen Charged Unit-Triangle Four-Center Lists | `EarthMoon.s5a_excess14_triangle_four_centers` | [`lean/EarthMoon/Allocation/SplitAndOpenTriples.lean:5460`](lean/EarthMoon/Allocation/SplitAndOpenTriples.lean#L5460) |
| **Lemma 6.13** | 122 | Unloaded and Locally-Minimal Positive Split Three-Center Coverage | `EarthMoon.split_closed_triples_coverage` | [`lean/EarthMoon/Allocation/SplitAndOpenTriples.lean:5498`](lean/EarthMoon/Allocation/SplitAndOpenTriples.lean#L5498) |
| **Lemma 6.14** | 124 | Open Three-Center Coverage Without Optional Breaks | `EarthMoon.open_triples_no_optional_breaks_coverage` | [`lean/EarthMoon/Allocation/SplitAndOpenTriples.lean:5514`](lean/EarthMoon/Allocation/SplitAndOpenTriples.lean#L5514) |
| **Lemma 6.15** | 125 | Mated Closed Four- and Five-Center Coverage with a Double Triangle | `EarthMoon.mated_four_five_with_triangle_coverage` | [`lean/EarthMoon/Allocation/FourFiveOwners.lean:2941`](lean/EarthMoon/Allocation/FourFiveOwners.lean#L2941) |

## Section 7 — Simultaneous Discharging Allocation II: Four- and Five-Center Owners and Recipient Capacities (`paper/sec5b_four_five_and_main.tex`)

| Paper Item | PDF Page | Title | Lean 4 Declaration | Source Location |
| :--- | :---: | :--- | :--- | :--- |
| **Lemma 7.1** | 127 | Triangle-free mated closed four- and five-center owners | `EarthMoon.mated_four_five_triangle_free_coverage` | [`lean/EarthMoon/Allocation/FourFiveOwners.lean:3136`](lean/EarthMoon/Allocation/FourFiveOwners.lean#L3136) |
| **Lemma 7.2** | 130 | Low-center half offers, exclusion of $(1,5)$, and Vandermonde gap separation | `EarthMoon.low_center_exclusive_raises_and_gap_separation` | [`lean/EarthMoon/Allocation/FourFiveOwners.lean:3154`](lean/EarthMoon/Allocation/FourFiveOwners.lean#L3154) |
| **Lemma 7.3** | 135 | Remaining isolated closed four- and five-center owners | `EarthMoon.remaining_four_five_center_orders_coverage` | [`lean/EarthMoon/Allocation/FourFiveOwners.lean:3189`](lean/EarthMoon/Allocation/FourFiveOwners.lean#L3189) |
| **Lemma 7.4** | 141 | Simultaneous recipient capacity verification at low and high centers | `EarthMoon.recipient_center_capacity_bounds` | [`lean/EarthMoon/Allocation/CoreSurvival.lean:71`](lean/EarthMoon/Allocation/CoreSurvival.lean#L71) |
| **Theorem 7.5** | 144 | Unrestricted cap-ten survival on minimum-degree-eleven biplanar cores | `EarthMoon.connected_min_deg_eleven_cap10_survival` | [`lean/EarthMoon/Allocation/CoreSurvival.lean:172`](lean/EarthMoon/Allocation/CoreSurvival.lean#L172) |

## Section 8 — Peeling, Combinatorial Nullstellensatz, and the Eleven-Color Bound (`paper/sec5b_four_five_and_main.tex`)

| Paper Item | PDF Page | Title | Lean 4 Declaration | Source Location |
| :--- | :---: | :--- | :--- | :--- |
| **Lemma 8.1** | 145 | Disjoint-component multiplication and reverse vertex reinsertion | `EarthMoon.peeling_and_reinsertion_cap10` | [`lean/EarthMoon/Reduction/Peeling.lean:124`](lean/EarthMoon/Reduction/Peeling.lean#L124) |
| **Theorem 8.2** | 146 | Cap-ten graph-polynomial survival for all finite simple biplanar graphs | `EarthMoon.biplanar_cap10_survival` | [`lean/EarthMoon/Reduction/Peeling.lean:190`](lean/EarthMoon/Reduction/Peeling.lean#L190) |
| **Definition 8.3** | 147 | List-colorability ($k$-choosability) and proper $k$-colorability | `EarthMoon.IsChoosable` | [`lean/EarthMoon/Defs.lean:110`](lean/EarthMoon/Defs.lean#L110) |
| **Theorem 8.4** | 147 | Combinatorial Nullstellensatz via univariate Lagrange interpolation | `EarthMoon.combinatorial_nullstellensatz_grid_eval` | [`lean/EarthMoon/Reduction/Nullstellensatz.lean:24`](lean/EarthMoon/Reduction/Nullstellensatz.lean#L24) |
| **Theorem 8.5** | 148 | Universal $11$-choosability and the Earth–Moon bound $M ≤ 11$ | `EarthMoon.biplanar_eleven_choosable_and_colorable` | [`lean/EarthMoon/Reduction/Nullstellensatz.lean:66`](lean/EarthMoon/Reduction/Nullstellensatz.lean#L66) |
