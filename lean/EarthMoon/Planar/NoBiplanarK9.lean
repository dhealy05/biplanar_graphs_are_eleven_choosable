import EarthMoon.Planar.Triangulation
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Non-Biplanarity of $K_9$

Main declarations:
- `EarthMoon.not_isBiplanar_completeGraph_nine`

Complete both layers to triangulations. At a high-degree vertex r, choose five
neighbors in the first layer in their rotation order, leaving three neighbors
of r in the second layer. A diagonal of the pentagon is active if it is an
edge of the first layer or has a two-edge path through one of the other three
vertices. Disjoint crossing paths give a K₅ minor using the wheel around r.
Explicit minors in the second layer then force activity to alternate around
the five diagonals, which is impossible.
-/

namespace EarthMoon

open SimpleGraph Function

namespace K9

private abbrev K33 := completeBipartiteGraph (Fin 3) (Fin 3)

private theorem nonplanar33 : ¬ IsPlanar K33 := by
  intro h
  have b := (biplanar_edge_bound (V := Fin 3 ⊕ Fin 3)).2.1 K33 (by simp) h
    (IsBipartite.completeBipartiteGraph _ _)
  have e : numEdges K33 = 9 := by
    rw [numEdges, Nat.card_coe_set_eq, Set.ncard_def, K33, encard_edgeSet_completeBipartiteGraph]
    simp [ENat.card_eq_coe_fintype_card]
  simp [e] at b

variable {V : Type*} {G : SimpleGraph V} {A B C D E F : Set V}

private def Touch (G : SimpleGraph V) (A B : Set V) :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

private theorem Touch.symm (h : Touch G A B) : Touch G B A := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  exact ⟨b, hb, a, ha, h.symm⟩

private theorem one (G : SimpleGraph V) (a : V) : (G.induce {a}).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  exact ⟨⟨a, rfl⟩, fun y => by rw [Subsingleton.elim y (⟨a, rfl⟩ : ({a} : Set V))]⟩

private theorem planarMinor [Fintype V] {U : Type} [Fintype U] (M : SimpleGraph U)
    (hp : IsPlanar G) (s : U → Set V)
    (hc : ∀ i, (G.induce (s i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (ht : ∀ i j, M.Adj i j → Touch G (s i) (s j)) : IsPlanar M := by
  apply isPlanar_induce_and_deleteEdges.2.2.2.1 M G _ hp
  refine ⟨s, ?_, hd, hc, fun i j => ht i j⟩
  intro i
  obtain ⟨v, hv⟩ := (hc i).nonempty
  exact ⟨v, hv⟩

private theorem noFive [Fintype V] (hp : IsPlanar G)
    (hd : [A, B, C, D, E].Pairwise Disjoint)
    (ha : (G.induce A).Connected) (hb : (G.induce B).Connected)
    (hc : (G.induce C).Connected) (hd' : (G.induce D).Connected)
    (he : (G.induce E).Connected)
    (ht : Touch G A B ∧ Touch G A C ∧ Touch G A D ∧ Touch G A E ∧
      Touch G B C ∧ Touch G B D ∧ Touch G B E ∧ Touch G C D ∧ Touch G C E ∧
      Touch G D E) : False := by
  apply (biplanar_edge_bound (V := Fin 5)).2.2.1
  simp at hd
  rcases hd with ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩
  obtain ⟨ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩ := ht
  apply planarMinor _ hp ![A, B, C, D, E]
  · intro i; fin_cases i <;> assumption
  · intro i j h; fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | assumption
      | apply Disjoint.symm; assumption
  · intro i j h; fin_cases i <;> fin_cases j <;> first
      | exact (h.ne rfl).elim
      | assumption
      | apply Touch.symm; assumption

private theorem noSix [Fintype V] (hp : IsPlanar G)
    (hd : [A, B, C, D, E, F].Pairwise Disjoint)
    (ha : (G.induce A).Connected) (hb : (G.induce B).Connected)
    (hc : (G.induce C).Connected) (hd' : (G.induce D).Connected)
    (he : (G.induce E).Connected) (hf : (G.induce F).Connected)
    (ht : Touch G A D ∧ Touch G A E ∧ Touch G A F ∧
      Touch G B D ∧ Touch G B E ∧ Touch G B F ∧
      Touch G C D ∧ Touch G C E ∧ Touch G C F) : False := by
  apply nonplanar33
  simp at hd
  rcases hd with ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩
  obtain ⟨ad, ae, af, bd, be, bf, cd, ce, cf⟩ := ht
  apply planarMinor _ hp (Sum.elim ![A, B, C] ![D, E, F])
  · rintro (i|i) <;> fin_cases i <;> assumption
  · rintro (i|i) (j|j) h <;> fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | assumption
      | apply Disjoint.symm; assumption
  · rintro (i|i) (j|j) h <;> simp [K33] at h
    · fin_cases i <;> fin_cases j <;> assumption
    · fin_cases i <;> fin_cases j <;> apply Touch.symm <;> assumption

/-- The neighbors of the hub in rotation order. -/
private structure Wheel (G : SimpleGraph V) (r : V) where
  n : ℕ
  w : ℕ → V
  inj : ∀ {i j}, i < n → j < n → w i = w j → i = j
  spoke : ∀ i, G.Adj r (w i)
  step : ∀ i, G.Adj (w i) (w (i+1))
  close : w n = w 0
  covers : ∀ v, G.Adj r v → ∃ i < n, w i = v

variable {r : V} (W : Wheel G r) {i j k l : ℕ}

private def arc (a b : ℕ) : Set V := W.w '' Set.Ico a b

private theorem inside (h : i ≤ j) (h' : j < k) : W.w j ∈ arc W i k :=
  ⟨j, ⟨h, h'⟩, rfl⟩

private theorem arcConn (h : i < j) : (G.induce (arc W i j)).Connected := by
  induction j, h using Nat.le_induction with
  | base =>
    have e : arc W i (i+1) = {W.w i} := by
      ext x
      simp [arc, Set.mem_Ico]
      grind
    rw [e]
    exact one _ _
  | succ j hij ih =>
    have e : arc W i (j+1) = arc W i j ∪ {W.w j} := by
      ext x
      simp only [arc, Set.mem_image, Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
        by_cases eq : t = j
        · exact Or.inr (by rw [eq])
        exact Or.inl ⟨t, ⟨ht, by omega⟩, rfl⟩
      · rintro (⟨t, ⟨ht, ht'⟩, rfl⟩|rfl)
        · exact ⟨t, ⟨ht, by omega⟩, rfl⟩
        · exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
    rw [e]
    apply connected_induce_union ih.preconnected (one _ _).preconnected
      (inside W (j := j-1) (by omega) (by omega)) (Set.mem_singleton _)
    simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using W.step (j-1)

private theorem arcTouch (h : i < j) (h' : j < k) :
    Touch G (arc W i j) (arc W j k) := by
  refine ⟨_, inside W (j := j-1) (by omega) (by omega), _, inside W le_rfl h', ?_⟩
  simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using W.step (j-1)

private def Short (G : SimpleGraph V) (X : Set V) (a b : V) :=
  G.Adj a b ∨ ∃ x ∈ X, G.Adj x a ∧ G.Adj x b

private theorem extendArc {X : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hc : (G.induce A).Connected) (h : Short G X a b) :
    ∃ A' : Set V, A ⊆ A' ∧ A' ⊆ A ∪ X ∧ (G.induce A').Connected ∧ Touch G A' B := by
  rcases h with ab | ⟨x, hx, xa, xb⟩
  · exact ⟨A, Set.Subset.rfl, Set.subset_union_left, hc, a, ha, b, hb, ab⟩
  exact ⟨A ∪ {x}, Set.subset_union_left, Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr hx),
    connected_induce_union hc.preconnected (one G x).preconnected ha rfl xa.symm,
    x, Or.inr rfl, b, hb, xb⟩

private theorem Touch.mono {A' B' : Set V} (h : Touch G A B) (a : A ⊆ A') (b : B ⊆ B') :
    Touch G A' B' := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, a hx, y, b hy, hxy⟩

private theorem arcDisj (h : j ≤ k) (h'' : l ≤ W.n) :
    Disjoint (arc W i j) (arc W k l) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, ⟨_, hs⟩, rfl⟩ ⟨t, ⟨ht, ht'⟩, eq⟩
  have := W.inj (by omega : t < W.n) (by omega : s < W.n) eq
  omega

variable {X Y : Set V}

private def Outside (X : Set V) := ∀ x ∈ X, x ≠ r ∧ ¬ G.Adj r x

private theorem arcOff (h : Outside (G := G) (r := r) X) : Disjoint (arc W i j) X := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, _, rfl⟩ ht
  exact (h _ ht).2 (W.spoke t)

private theorem arcHub : Disjoint (arc W i j) {r} := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, _, rfl⟩ h
  exact (W.spoke t).ne (Eq.symm h)

/-- Contract the four consecutive rim arcs and absorb each off-rim
intermediate vertex into the arc at the start of its diagonal. These
four branch sets and the hub are pairwise adjacent. -/
private theorem wheelCross [Fintype V] (hp : IsPlanar G) (hij : i < j) (hjk : j < k)
    (hkl : k < l) (hl : l < W.n) (hx : Outside (G := G) (r := r) X)
    (hy : Outside (G := G) (r := r) Y) (hd : Disjoint X Y)
    (p : Short G X (W.w i) (W.w k)) (q : Short G Y (W.w j) (W.w l)) : False := by
  obtain ⟨a, aa, ax, ca, ac⟩ := extendArc (inside W (Nat.zero_le i) hij) (inside W le_rfl hkl)
    (arcConn W (by omega : 0 < j)) p
  obtain ⟨b, bb, bx, cb, bd⟩ := extendArc (inside W le_rfl hjk) (inside W le_rfl hl)
    (arcConn W hjk) q
  have da : Touch G (arc W l W.n) a := by
    refine ⟨_, inside W (j := W.n-1) (by omega) (by omega), _,
      aa (inside W le_rfl (by omega : 0 < j)), ?_⟩
    simpa [Nat.sub_add_cancel (show 1 ≤ W.n by omega), W.close] using W.step (W.n-1)
  have xr : Disjoint X {r} := Set.disjoint_left.mpr fun x h e => (hx x h).1 e
  have yr : Disjoint Y {r} := Set.disjoint_left.mpr fun y h e => (hy y h).1 e
  have ds : [a, b, arc W k l, arc W l W.n, {r}].Pairwise Disjoint := by
    simp [-Set.disjoint_singleton_right]
    refine ⟨⟨Disjoint.mono ax bx ?_, Disjoint.mono_left ax ?_, Disjoint.mono_left ax ?_,
      Disjoint.mono_left ax ?_⟩, ⟨Disjoint.mono_left bx ?_, Disjoint.mono_left bx ?_,
      Disjoint.mono_left bx ?_⟩, ⟨?_, arcHub W⟩, arcHub W⟩
    all_goals
      try simp only [Set.disjoint_union_left, Set.disjoint_union_right]
      repeat' first | apply And.intro | exact hd | exact xr | exact yr | exact arcHub W
                    | exact arcOff W hy | exact (arcOff W hx).symm | exact (arcOff W hy).symm
                    | apply arcDisj <;> omega
  exact noFive hp ds ca cb (arcConn W hkl) (arcConn W hl) (one G r)
    ⟨(arcTouch W (by omega : 0 < j) hjk).mono aa bb, ac, da.symm,
     ⟨_, aa (inside W (Nat.zero_le i) hij), r, rfl, (W.spoke i).symm⟩,
     (arcTouch W hjk hkl).mono bb Set.Subset.rfl, bd,
     ⟨_, bb (inside W le_rfl hjk), r, rfl, (W.spoke j).symm⟩, arcTouch W hkl hl,
     ⟨_, inside W le_rfl hkl, r, rfl, (W.spoke k).symm⟩,
     ⟨_, inside W le_rfl hl, r, rfl, (W.spoke l).symm⟩⟩

private def Alt (n i k j l : ℕ) :=
  (i < j ∧ j < k ∧ k < l ∧ l < n) ∨ (j < i ∧ i < l ∧ l < k ∧ k < n)

private theorem Alt.flip {n : ℕ} (h : Alt n i k j l) : Alt n j l i k := Or.symm h

private def off (G : SimpleGraph V) (r : V) (X : Set V) := {x ∈ X | x ≠ r ∧ ¬ G.Adj r x}

/-- If the middle vertex lies on the rim, one of the two edges already
alternates with the other diagonal. -/
private theorem trim (alt : Alt W.n i k j l) (hj : W.w j ∉ X) (hl : W.w l ∉ X)
    (hr : r ∉ X) (p : Short G X (W.w i) (W.w k)) :
    ∃ a c, Alt W.n a c j l ∧ Short G (off G r X) (W.w a) (W.w c) ∧
      (W.w a = W.w i ∨ W.w a = W.w k ∨ W.w a ∈ X) ∧ (W.w c = W.w k ∨ W.w c = W.w i ∨ W.w c ∈ X) := by
  rcases p with p | ⟨x, hx, xi, xk⟩
  · exact ⟨i, k, alt, .inl p, .inl rfl, .inl rfl⟩
  by_cases h : G.Adj r x
  · obtain ⟨s, hs, rfl⟩ := W.covers x h
    have sj : s ≠ j := by rintro rfl; contradiction
    have sl : s ≠ l := by rintro rfl; contradiction
    have cases : Alt W.n i s j l ∨ Alt W.n s i j l ∨ Alt W.n s k j l ∨ Alt W.n k s j l := by
      unfold Alt at *
      grind only
    rcases cases with e|e|e|e
    · exact ⟨i, s, e, .inl xi.symm, .inl rfl, .inr (.inr hx)⟩
    · exact ⟨s, i, e, .inl xi, .inr (.inr hx), .inr (.inl rfl)⟩
    · exact ⟨s, k, e, .inl xk, .inr (.inr hx), .inl rfl⟩
    · exact ⟨k, s, e, .inl xk.symm, .inr (.inl rfl), .inr (.inr hx)⟩
  · exact ⟨i, k, alt, .inr ⟨x, ⟨hx, fun e => hr (e ▸ hx), h⟩, xi, xk⟩, .inl rfl, .inl rfl⟩

private theorem noCross [Fintype V] (hp : IsPlanar G) (alt : Alt W.n i k j l)
    (hx : r ∉ X ∧ W.w j ∉ X ∧ W.w l ∉ X)
    (hy : r ∉ Y ∧ W.w i ∉ Y ∧ W.w k ∉ Y) (hd : Disjoint X Y)
    (p : Short G X (W.w i) (W.w k)) (q : Short G Y (W.w j) (W.w l)) : False := by
  obtain ⟨a, c, alt', p', ha, hc⟩ := trim W alt hx.2.1 hx.2.2 hx.1 p
  have ha' : W.w a ∉ Y := by rcases ha with h|h|h <;> grind
  have hc' : W.w c ∉ Y := by rcases hc with h|h|h <;> grind
  obtain ⟨b, d, alt'', q', _, _⟩ := trim W alt'.flip ha' hc' hy.1 q
  have dis : Disjoint (off G r X) (off G r Y) :=
    Disjoint.mono (fun _ h => h.1) (fun _ h => h.1) hd
  have ho (Z : Set V) : Outside (G := G) (r := r) (off G r Z) := fun _ h => h.2
  rcases alt'' with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · exact wheelCross W hp h₁ h₂ h₃ h₄ (ho _) (ho _) dis.symm q' p'
  · exact wheelCross W hp h₁ h₂ h₃ h₄ (ho _) (ho _) dis p' q'

variable {a b c d e x y z : V}

private def Diag (G : SimpleGraph V) (x a c : V) :=
  G.Adj a c ∨ (G.Adj x a ∧ G.Adj x c)

private theorem conflict [Fintype V] (hp : IsPlanar G) (alt : Alt W.n i k j l)
    (hx : r ≠ x ∧ W.w j ≠ x ∧ W.w l ≠ x)
    (hy : r ≠ y ∧ W.w i ≠ y ∧ W.w k ≠ y) (hxy : x ≠ y) :
    ¬ (Diag G x (W.w i) (W.w k) ∧ Diag G y (W.w j) (W.w l)) := by
  rintro ⟨p, q⟩
  apply noCross W hp (X := {x}) (Y := {y}) alt hx hy (by simpa using hxy)
  · simpa [Short, Diag] using p
  · simpa [Short, Diag] using q

private theorem hits (h : G.Adj x a ∨ G.Adj x c) : Touch G {x} {a, c} := by
  simpa [Touch] using h

private theorem joins (h : G.Adj x y) : Touch G {x} {y} := ⟨x, rfl, y, rfl, h⟩

/-- In the second layer, contract ac and bd. If all three vertices hit
both pairs, they form a K₃,₃ with the pairs and r. If e hits both pairs
and x, use y, z, e opposite the pairs and {r, x}. Finally, if the two pairs
are adjacent and e sees y and z, contracting ry gives a K₅. -/
private theorem obstruction [Fintype V] (hp : IsPlanar G)
    (hn : [r, a, b, c, d, e, x, y, z].Nodup) (rx : G.Adj r x) (ry : G.Adj r y) (rz : G.Adj r z)
    (ac : G.Adj a c) (bd : G.Adj b d)
    (ya : G.Adj y a ∨ G.Adj y c) (yb : G.Adj y b ∨ G.Adj y d)
    (za : G.Adj z a ∨ G.Adj z c) (zb : G.Adj z b ∨ G.Adj z d) :
    (¬ ((G.Adj x a ∨ G.Adj x c) ∧ (G.Adj x b ∨ G.Adj x d))) ∧
    (G.Adj c e → G.Adj b e → ¬ G.Adj x e ∧ ¬ (G.Adj a d ∧ G.Adj y e ∧ G.Adj z e)) := by
  simp at hn
  have ca := induce_pair_connected_of_adj ac
  have cb := induce_pair_connected_of_adj bd
  constructor
  · rintro ⟨xa, xb⟩
    exact noSix hp (by simp; grind) (one G x) (one G y) (one G z) (one G r) ca cb
      ⟨joins rx.symm, hits xa, hits xb, joins ry.symm, hits ya, hits yb,
        joins rz.symm, hits za, hits zb⟩
  intro ce be
  constructor
  · intro xe
    exact noSix hp (by simp; grind) (one G y) (one G z) (one G e)
      (induce_pair_connected_of_adj rx) ca cb
      ⟨hits (.inl ry.symm), hits ya, hits yb, hits (.inl rz.symm), hits za, hits zb,
        hits (.inr xe.symm), hits (.inr ce.symm), hits (.inl be.symm)⟩
  · rintro ⟨ad, ye, ze⟩
    exact noFive hp (by simp; grind) (induce_pair_connected_of_adj ry) (one G z)
      (one G e) ca cb
      ⟨(hits (.inl rz.symm)).symm, (hits (.inr ye.symm)).symm,
        (hits ya).mono (by simp) Set.Subset.rfl, (hits yb).mono (by simp) Set.Subset.rfl,
        joins ze, hits za, hits zb, hits (.inr ce.symm), hits (.inl be.symm),
        ⟨a, by simp, d, by simp, ad⟩⟩

/-- Restrictions on two crossing diagonals ac and bd. The first two clauses
come from the wheel and the last from the three minors in the second layer. -/
private def Rule (G : SimpleGraph V) (a b c d e x y z : V) :=
  ¬ (Diag G x a c ∧ Diag G y b d) ∧ ¬ (Diag G x a c ∧ Diag G z b d) ∧
  (¬ Diag G y a c → ¬ Diag G y b d → ¬ Diag G z a c → ¬ Diag G z b d →
    (Diag G x a c ∨ Diag G x b d) ∧
    (¬ G.Adj c e → ¬ G.Adj b e → G.Adj x e ∧ (G.Adj a d ∨ G.Adj y e ∨ G.Adj z e)))

variable {H : SimpleGraph V}

private theorem getRule [Fintype V] (hp : IsPlanar H)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v)
    (hn : [r, a, b, c, d, e, x, y, z].Nodup) (rx : H.Adj r x) (ry : H.Adj r y) (rz : H.Adj r z)
    (xy : ¬ (Diag G x a c ∧ Diag G y b d)) (xz : ¬ (Diag G x a c ∧ Diag G z b d)) :
    Rule G a b c d e x y z := by
  refine ⟨xy, xz, ?_⟩
  have obs := obstruction hp hn rx ry rz
  simp at hn
  have hit (u v w : V) (hu : u ≠ v) (hw : u ≠ w) (h : ¬ Diag G u v w) :
      H.Adj u v ∨ H.Adj u w := by
    by_cases huv : G.Adj u v
    · exact .inr (cover _ _ hw fun h' => h (.inr ⟨huv, h'⟩))
    exact .inl (cover _ _ hu huv)
  intro ya yb za zb
  obtain ⟨h₁, h₂⟩ := obs (cover a c (by grind) (fun h => ya (.inl h)))
    (cover b d (by grind) (fun h => yb (.inl h)))
    (hit _ _ _ (by grind) (by grind) ya) (hit _ _ _ (by grind) (by grind) yb)
    (hit _ _ _ (by grind) (by grind) za) (hit _ _ _ (by grind) (by grind) zb)
  constructor
  · by_contra! h
    exact h₁ ⟨hit _ _ _ (by grind) (by grind) h.1, hit _ _ _ (by grind) (by grind) h.2⟩
  intro ce be
  obtain ⟨xe, rest⟩ := h₂ (cover _ _ (by grind) ce) (cover _ _ (by grind) be)
  constructor
  · by_contra h
    exact xe (cover _ _ (by grind) h)
  · by_contra! h
    exact rest ⟨cover _ _ (by grind) h.1, cover _ _ (by grind) h.2.1, cover _ _ (by grind) h.2.2⟩

private def Rules (G : SimpleGraph V) (a b c d e x y z : V) :=
  Rule G a b c d e x y z ∧ Rule G a b c d e y z x ∧ Rule G a b c d e z x y

/-- If two crossing diagonals both go through x, they force all five
spokes from x. The other two vertices must cover the fifth corner
unless the opposite diagonal is an edge. -/
private theorem forceFifth (prev : Rules G e a b c d x y z)
    (cur : Rules G a b c d e x y z) (next : Rules G b c d e a x y z)
    (p : Diag G x a c) (q : Diag G x b d) :
    (G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ G.Adj x d ∧ G.Adj x e) ∧
    ¬ Diag G y a c ∧ ¬ Diag G z a c ∧ (G.Adj a d ∨ G.Adj y e ∨ G.Adj z e) := by
  have ny : ¬ Diag G y a c := fun h => cur.2.1.2.1 ⟨h, q⟩
  have nz : ¬ Diag G z a c := fun h => cur.2.2.1 ⟨h, q⟩
  have my : ¬ Diag G y b d := fun h => cur.1.1 ⟨p, h⟩
  have mz : ¬ Diag G z b d := fun h => cur.1.2.1 ⟨p, h⟩
  obtain ⟨xe, rest⟩ := (cur.1.2.2 ny my nz mz).2
    (fun h => next.1.1 ⟨q, .inl h⟩) (fun h => prev.2.1.2.1 ⟨.inl h.symm, p⟩)
  obtain ⟨xa, xc⟩ := Or.resolve_left p (fun h => ny (.inl h))
  obtain ⟨xb, xd⟩ := Or.resolve_left q (fun h => my (.inl h))
  exact ⟨⟨xa, xb, xc, xd, xe⟩, ny, nz, rest⟩

/-- Once x sees all five corners, y and z must cover them without
either seeing both ends of any diagonal. The diagonals form an odd cycle. -/
private theorem noPair (h₁ : Rules G a b c d e x y z) (h₂ : Rules G b c d e a x y z)
    (h₃ : Rules G c d e a b x y z) (h₄ : Rules G d e a b c x y z)
    (h₅ : Rules G e a b c d x y z) (p : Diag G x a c) (q : Diag G x b d) : False := by
  obtain ⟨⟨xa, xb, xc, xd, xe⟩, u₁⟩ := forceFifth h₅ h₁ h₂ p q
  have s : Diag G x c e := .inr ⟨xc, xe⟩
  have t : Diag G x d a := .inr ⟨xd, xa⟩
  have u : Diag G x e b := .inr ⟨xe, xb⟩
  have u₂ := (forceFifth h₁ h₂ h₃ q s).2
  have u₃ := (forceFifth h₂ h₃ h₄ s t).2
  have u₄ := (forceFifth h₃ h₄ h₅ t u).2
  have u₅ := (forceFifth h₄ h₅ h₁ u p).2
  simp only [Diag, G.adj_comm a d, G.adj_comm b e, G.adj_comm c a,
    G.adj_comm d b, G.adj_comm e c] at u₁ u₂ u₃ u₄ u₅
  grind only

private def Active (G : SimpleGraph V) (x y z a c : V) :=
  Diag G x a c ∨ Diag G y a c ∨ Diag G z a c

private theorem Rules.shift (h : Rules G a b c d e x y z) : Rules G a b c d e y z x :=
  ⟨h.2.1, h.2.2, h.1⟩

private theorem alternate (h₁ : Rules G a b c d e x y z) (h₂ : Rules G b c d e a x y z)
    (h₃ : Rules G c d e a b x y z) (h₄ : Rules G d e a b c x y z)
    (h₅ : Rules G e a b c d x y z) :
    Active G x y z a c ↔ ¬ Active G x y z b d := by
  have nx := noPair h₁ h₂ h₃ h₄ h₅
  have ny := noPair h₁.shift h₂.shift h₃.shift h₄.shift h₅.shift
  have nz := noPair h₁.shift.shift h₂.shift.shift h₃.shift.shift h₄.shift.shift h₅.shift.shift
  simp only [Rules, Rule] at h₁
  unfold Active
  grind only

/-- Activity cannot alternate around the five diagonals either. -/
private theorem pentagon (h₁ : Rules G a b c d e x y z) (h₂ : Rules G b c d e a x y z)
    (h₃ : Rules G c d e a b x y z) (h₄ : Rules G d e a b c x y z)
    (h₅ : Rules G e a b c d x y z) : False := by
  have a₁ := alternate h₁ h₂ h₃ h₄ h₅
  have a₂ := alternate h₂ h₃ h₄ h₅ h₁
  have a₃ := alternate h₃ h₄ h₅ h₁ h₂
  have a₄ := alternate h₄ h₅ h₁ h₂ h₃
  have a₅ := alternate h₅ h₁ h₂ h₃ h₄
  grind only

private theorem Diag.symm (h : Diag G x a c) : Diag G x c a :=
  h.imp Adj.symm And.symm

private def Cyclic (n i j k l : ℕ) :=
  (i < j ∧ j < k ∧ k < l ∧ l < n) ∨ (j < k ∧ k < l ∧ l < i ∧ i < n) ∨
  (k < l ∧ l < i ∧ i < j ∧ j < n) ∨ (l < i ∧ i < j ∧ j < k ∧ k < n)

private theorem cyclicConflict [Fintype V] (hp : IsPlanar G) (cy : Cyclic W.n i j k l)
    (hx : r ≠ x ∧ W.w j ≠ x ∧ W.w l ≠ x)
    (hy : r ≠ y ∧ W.w i ≠ y ∧ W.w k ≠ y) (hxy : x ≠ y) :
    ¬ (Diag G x (W.w i) (W.w k) ∧ Diag G y (W.w j) (W.w l)) := by
  rintro ⟨p, q⟩
  rcases cy with h|h|h|h
  · exact conflict W hp (.inl h) hx hy hxy ⟨p, q⟩
  · exact conflict W hp (.inr h) hx ⟨hy.1, hy.2.symm⟩ hxy ⟨p.symm, q⟩
  · exact conflict W hp (.inl h) ⟨hx.1, hx.2.symm⟩ ⟨hy.1, hy.2.symm⟩ hxy ⟨p.symm, q.symm⟩
  · exact conflict W hp (.inr h) ⟨hx.1, hx.2.symm⟩ hy hxy ⟨p, q.symm⟩

private theorem wheelRule [Fintype V] (pg : IsPlanar G) (ph : IsPlanar H)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v)
    (cy : Cyclic W.n i j k l)
    (hn : [r, W.w i, W.w j, W.w k, W.w l, e, x, y, z].Nodup)
    (rx : H.Adj r x) (ry : H.Adj r y) (rz : H.Adj r z) :
    Rule G (W.w i) (W.w j) (W.w k) (W.w l) e x y z := by
  apply getRule ph cover hn rx ry rz
  all_goals simp at hn; apply cyclicConflict W pg cy <;> grind

private theorem wheelRules [Fintype V] (pg : IsPlanar G) (ph : IsPlanar H)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v)
    (cy : Cyclic W.n i j k l)
    (hn : [r, W.w i, W.w j, W.w k, W.w l, e, x, y, z].Nodup)
    (rx : H.Adj r x) (ry : H.Adj r y) (rz : H.Adj r z) :
    Rules G (W.w i) (W.w j) (W.w k) (W.w l) e x y z := by
  refine ⟨wheelRule W pg ph cover cy hn rx ry rz, wheelRule W pg ph cover cy ?_ ry rz rx,
    wheelRule W pg ph cover cy ?_ rz rx ry⟩ <;> simp at * <;> grind

private theorem fiveRim [Fintype V] (pg : IsPlanar G) (ph : IsPlanar H)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v)
    {m : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hlm : l < m) (hm : m < W.n)
    (hn : [r, W.w i, W.w j, W.w k, W.w l, W.w m, x, y, z].Nodup)
    (rx : H.Adj r x) (ry : H.Adj r y) (rz : H.Adj r z) : False := by
  apply pentagon (wheelRules W pg ph cover (.inl ⟨hij, hjk, hkl, hlm.trans hm⟩) hn rx ry rz)
  · apply wheelRules W pg ph cover (.inl ⟨hjk, hkl, hlm, hm⟩) _ rx ry rz
    simp at hn ⊢; grind
  · apply wheelRules W pg ph cover (.inr (.inr (.inr ⟨hij.trans hjk, hkl, hlm, hm⟩))) _ rx ry rz
    simp at hn ⊢; grind
  · apply wheelRules W pg ph cover (.inr (.inr (.inl ⟨hij, hjk.trans hkl, hlm, hm⟩))) _ rx ry rz
    simp at hn ⊢; grind
  · apply wheelRules W pg ph cover (.inr (.inl ⟨hij, hjk, hkl.trans hlm, hm⟩)) _ rx ry rz
    simp at hn ⊢; grind

/-- Triangular faces join consecutive neighbors in the rotation at r. -/
private theorem hasWheel [Fintype V] (T : SphereTriangulation V) (r : V) :
    Nonempty (Wheel T.graph r) := by
  classical
  have h := (exists_sphereTriangulation_completion.1 T).2.2.1 r
  rw [deg, Nat.card_eq_fintype_card] at h
  obtain ⟨⟨v, hv⟩⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (T.graph.neighborSet r)
    by omega)
  let d : T.graph.Dart := ⟨(r, v), hv⟩
  let ρ := T.map.rot
  let f (i : ℕ) := ρ^[i] d
  let n := minimalPeriod ρ d
  have hpos : 0 < n := minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts d)
  have next (i : ℕ) : f (i+1) = ρ (f i) := iterate_succ_apply' _ _ _
  have src (i : ℕ) : (f i).fst = r := by
    induction i with
    | zero => rfl
    | succ i ih => rw [next, show (ρ (f i)).fst = _ from T.map.rot_fst _, ih]
  refine ⟨⟨n, fun i => (f i).snd, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hi hj eq
    apply iterate_injOn_Iio_minimalPeriod (f := ρ) (x := d) hi hj
    exact Dart.ext _ _ (Prod.ext ((src i).trans (src j).symm) eq)
  · intro i
    exact src i ▸ (f i).adj
  · intro i
    let φ := (dartSymmEquiv T.graph).trans ρ
    have a (e : T.graph.Dart) : (φ e).fst = e.snd := T.map.rot_fst e.symm
    have b : φ (f i).symm = f (i+1) := by
      change ρ (f i).symm.symm = _
      rw [Dart.symm_symm, next]
    have c : φ (φ (f (i+1))) = (f i).symm := by
      rw [← b]
      exact T.facePerm_cubed _
    have h₁ := a (f (i+1))
    have h₂ := a (φ (f (i+1)))
    rw [c] at h₂
    change (f i).snd = _ at h₂
    rw [h₂, ← h₁]
    exact (φ (f (i+1))).adj.symm
  · exact congrArg (fun t : T.graph.Dart => t.snd) (iterate_minimalPeriod (f := ρ) (x := d))
  · intro u hu
    let e : T.graph.Dart := ⟨(r, u), hu⟩
    obtain ⟨t, ht⟩ := (T.map.rot_single_cycle d e rfl).exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at ht
    refine ⟨t % n, Nat.mod_lt _ hpos, ?_⟩
    exact congrArg (fun t : T.graph.Dart => t.snd) ((iterate_mod_minimalPeriod_eq (f := ρ) (x := d) (n := t)).trans ht)

private theorem highDegree [Fintype V] (hV : Fintype.card V = 9)
    (T : SphereTriangulation V) : ∃ r, 5 ≤ deg T.graph r := by
  classical
  have e := (exists_sphereTriangulation_completion.1 T).1
  rw [hV, numEdges, Nat.card_eq_fintype_card] at e
  by_contra! h
  have b : ∑ r, T.graph.degree r ≤ ∑ _r : V, 4 := by
    refine Finset.sum_le_sum fun r _ => ?_
    have hr := h r
    rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hr
    omega
  rw [sum_degrees_eq_twice_card_edges, edgeFinset_card, Finset.sum_const,
    Finset.card_univ, hV] at b
  simp only [smul_eq_mul] at b
  omega

/-- Choose three neighbors in the second graph, including every vertex
other than r missed by the first graph. The other five lie on the wheel. -/
private theorem chooseThree [Fintype V] (hV : Fintype.card V = 9)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v)
    (hg : 5 ≤ deg G r) (hh : 3 ≤ deg H r) :
    ∃ U : Finset V, U.card = 3 ∧ (∀ u ∈ U, H.Adj r u) ∧
      ∀ v, v ≠ r → v ∉ U → G.Adj r v := by
  classical
  let s := Finset.univ.erase r
  have sc : s.card = 8 := by simp [s, hV]
  have sub : G.neighborFinset r ⊆ s := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨(G.mem_neighborFinset _ _ |>.mp hv).ne.symm, Finset.mem_univ _⟩
  have st : s \ G.neighborFinset r ⊆ H.neighborFinset r := by
    intro v hv
    simp [s] at hv
    exact (H.mem_neighborFinset _ _).mpr (cover r v (Ne.symm hv.1) hv.2)
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hg hh
  have size : (s \ G.neighborFinset r).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset sub, sc, card_neighborFinset_eq_degree]
    omega
  obtain ⟨U, lo, hi, card⟩ := Finset.exists_subsuperset_card_eq st size
    (by rwa [card_neighborFinset_eq_degree])
  refine ⟨U, card, fun _ h => (H.mem_neighborFinset _ _).mp (hi h), ?_⟩
  intro v hv hu
  by_contra h
  exact hu (lo (by simp [s, hv, h]))

private theorem chooseFive [Fintype V] (hV : Fintype.card V = 9)
    (U : Finset V) (hc : U.card = 3) (hr : r ∉ U)
    (hall : ∀ v, v ≠ r → v ∉ U → G.Adj r v) :
    ∃ f : Fin 5 ↪o ℕ, ∀ i, f i < W.n ∧ W.w (f i) ∉ U := by
  classical
  let s := (Finset.range W.n).filter fun i => W.w i ∉ U
  have img : s.image W.w = (Finset.univ.erase r) \ U := by
    ext v
    simp only [Finset.mem_image, s, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      exact ⟨(W.spoke i).ne.symm, hi⟩
    · rintro ⟨ne, hu⟩
      obtain ⟨i, hi, rfl⟩ := W.covers v (hall v ne hu)
      exact ⟨i, ⟨hi, hu⟩, rfl⟩
  have inj : Set.InjOn W.w s := by
    intro i hi j hj
    exact W.inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have sub : U ⊆ Finset.univ.erase r := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, Finset.mem_univ _⟩
  have size : s.card = 5 := by
    rw [← Finset.card_image_of_injOn inj, img, Finset.card_sdiff_of_subset sub, hc]
    simp [hV]
  refine ⟨s.orderEmbOfFin size, fun i => ?_⟩
  simpa only [s, Finset.mem_filter, Finset.mem_range] using s.orderEmbOfFin_mem size i

private theorem twoTriangulations [Fintype V] (hV : Fintype.card V = 9)
    (T S : SphereTriangulation V)
    (cover : ∀ u v, u ≠ v → ¬ T.graph.Adj u v → S.graph.Adj u v) : False := by
  classical
  obtain ⟨r, hr⟩ := highDegree hV T
  obtain ⟨W⟩ := hasWheel T r
  obtain ⟨U, hc, hu, hall⟩ := chooseThree hV cover hr
    ((exists_sphereTriangulation_completion.1 S).2.2.1 r)
  have ru : r ∉ U := fun h => (hu _ h).ne rfl
  obtain ⟨f, hf⟩ := chooseFive W hV U hc ru hall
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := Finset.card_eq_three.mp hc
  have rx := hu x (by simp)
  have ry := hu y (by simp)
  have rz := hu z (by simp)
  refine fiveRim W ⟨T.map⟩ ⟨S.map⟩ cover
    (f.strictMono (by decide : (0 : Fin 5) < 1)) (f.strictMono (by decide : (1 : Fin 5) < 2))
    (f.strictMono (by decide : (2 : Fin 5) < 3)) (f.strictMono (by decide : (3 : Fin 5) < 4))
    (hf 4).1 ?_ rx ry rz
  have h₁ (i j : Fin 5) : W.w (f i) = W.w (f j) ↔ i = j :=
    ⟨fun e => f.injective (W.inj (hf i).1 (hf j).1 e), by rintro rfl; rfl⟩
  have h₂ (i : Fin 5) := (W.spoke (f i)).ne
  have h₃ (i : Fin 5) : W.w (f i) ≠ x ∧ W.w (f i) ≠ y ∧ W.w (f i) ≠ z := by
    simpa using (hf i).2
  simp [h₁, h₂, rx.ne, ry.ne, rz.ne, xy, xz, yz, fun i => (h₃ i).1,
    fun i => (h₃ i).2.1, fun i => (h₃ i).2.2]

private theorem noCover (G H : SimpleGraph (Fin 9)) (pg : IsPlanar G) (ph : IsPlanar H)
    (cover : ∀ u v, u ≠ v → ¬ G.Adj u v → H.Adj u v) : False := by
  obtain ⟨T, ht⟩ := exists_sphereTriangulation_completion.2 G (by simp) pg
  obtain ⟨S, hs⟩ := exists_sphereTriangulation_completion.2 H (by simp) ph
  exact twoTriangulations (by simp) T S (fun u v ne hn => hs (cover u v ne fun h => hn (ht h)))

private theorem restrictPlanar [Fintype V] (pg : IsPlanar G) (f : Fin 9 ↪ V) :
    IsPlanar (G.comap f) := by
  apply planarMinor _ pg (fun i => {f i}) (fun i => one _ _)
  · intro i j h; simpa using h
  · intro i j h; exact joins h

end K9

/-- **Theorem: No Biplanar Graph Contains $K_9$.**
    No simple graph on `9` vertices has both itself and its complement planar; equivalently,
    `K₉` is not biplanar and every clique in a finite simple biplanar graph has size at most `8`. -/
theorem not_isBiplanar_completeGraph_nine :
    (∀ H : SimpleGraph (Fin 9), ¬ (IsPlanar H ∧ IsPlanar Hᶜ)) ∧
    ¬ IsBiplanar (⊤ : SimpleGraph (Fin 9)) ∧
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      IsBiplanar G → ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ 8) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro H ⟨h, h'⟩
    exact K9.noCover H Hᶜ h h' (fun _ _ ne hn => ⟨ne, hn⟩)
  · rintro ⟨G, H, pg, ph, _, eq⟩
    apply K9.noCover G H pg ph
    intro u v ne hn
    have h : (G ⊔ H).Adj u v := eq.symm ▸ (top_adj u v).mpr ne
    exact ((sup_adj _ _ _ _).mp h).resolve_left hn
  · rintro V _ G ⟨A, B, pa, pb, _, eq⟩ S hc
    by_contra! h
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Fin 9) (β := ↥S)
      (by simp; omega)
    let f : Fin 9 ↪ V := e.trans (Embedding.subtype _)
    apply K9.noCover _ _ (K9.restrictPlanar pa f) (K9.restrictPlanar pb f)
    intro u v ne hn
    have adj : G.Adj (f u) (f v) := hc (e u).property (e v).property (f.injective.ne ne)
    rw [← eq, sup_adj] at adj
    exact adj.resolve_left hn

end EarthMoon
