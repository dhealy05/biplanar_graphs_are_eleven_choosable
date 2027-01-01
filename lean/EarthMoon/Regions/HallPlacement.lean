import EarthMoon.Regions.Base
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max

/-!
# Dual Cut-Component Rank, Wheel-Cycle Independence, and Simultaneous Undivided Hall Placement

Main declarations:
- `EarthMoon.dual_rank_and_wheel_independence`
- `EarthMoon.unified_undivided_hall_placement`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

section Dual
variable {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) (ℓ : Fin 2)

local notation "Δ" => SimpleGraph.Dart (SphereTriangulation.graph (C.tri ℓ))
local notation "φ" => C.facePerm ℓ
local notation "π" => Quotient.mk (FaceSetoid (SphereTriangulation.graph (C.tri ℓ)) (C.facePerm ℓ))

private lemma step_src (d : Δ) : (φ d).fst = d.snd :=
  (C.tri ℓ).map.rot_fst d.symm

private lemma cube_id (d : Δ) : φ (φ (φ d)) = d :=
  (C.tri ℓ).facePerm_cubed d

private lemma step_end (d : Δ) : (φ (φ d)).snd = d.fst := by
  rw [← step_src, cube_id]

private lemma step_face (d : Δ) : π (φ d) = π d :=
  Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_right.symm)

private lemma face_cases (d e : Δ) (h : π e = π d) :
    e = d ∨ e = φ d ∨ e = φ (φ d) := by
  have hh : (φ).SameCycle d e := Quotient.exact h.symm
  obtain ⟨n, rfl⟩ := hh.exists_nat_pow_eq
  clear h hh
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with h | h | h <;> rw [h] <;> simp [cube_id]

private lemma face_unique (d e : Δ) (h : π e = π d) (hs : e.fst = d.fst) : e = d := by
  rcases face_cases C ℓ d e h with rfl | rfl | rfl
  · rfl
  · exact False.elim (d.snd_ne_fst ((step_src C ℓ d).symm.trans hs))
  · exact False.elim ((φ (φ d)).fst_ne_snd (hs.trans (step_end C ℓ d).symm))

private lemma face_ne_flip (d : Δ) : π d ≠ π d.symm := by
  intro h
  have he := face_unique C ℓ (φ d) d.symm (h.symm.trans (step_face C ℓ d).symm)
    (step_src C ℓ d).symm
  have ht : (φ d).snd = d.fst := congrArg (fun a : Δ => a.snd) he.symm
  exact (φ (φ d)).fst_ne_snd (by rw [step_src, ht, step_end])

private lemma along_walk {X : Type*} {G : SimpleGraph X} (P : X → Prop)
    (step : ∀ x y, G.Adj x y → P x → P y) {x y : X} (h : G.Reachable x y) :
    P x → P y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact id
  | cons ha _ ih => exact fun hx => ih (step _ _ ha hx)

/-- A collection of faces closed under reversal covers every vertex. -/
private lemma cover_sources (P : C.Face ℓ → Prop)
    (flip : ∀ d : Δ, P (π d) → P (π d.symm))
    (d : Δ) (hd : P (π d)) (v : M.Vert) :
    ∃ e : Δ, P (π e) ∧ e.fst = v := by
  apply along_walk (fun x => ∃ e : Δ, P (π e) ∧ e.fst = x) _
    ((C.tri ℓ).connected.preconnected d.fst v) ⟨d, hd, rfl⟩
  rintro x y ha ⟨e, he, hx⟩
  let a : Δ := ⟨(x, y), ha⟩
  refine ⟨a.symm, flip a ?_, rfl⟩
  obtain ⟨n, hn⟩ := ((C.tri ℓ).map.rot_single_cycle e a hx).exists_nat_pow_eq
  rw [← hn]
  clear hn
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    let b := ((C.tri ℓ).map.rot ^ n) e
    have eq : φ b.symm = (C.tri ℓ).map.rot b :=
      congrArg (C.tri ℓ).map.rot b.symm_symm
    rw [← eq, step_face]
    exact flip _ ih

private lemma no_reversed_triangle (d : Δ) :
    π (φ d).symm ≠ π d.symm := by
  classical
  intro h
  have h₁ : φ (φ d).symm = d.symm := by
    apply face_unique
    · rw [step_face, h]
    · rw [step_src]
      exact step_src C ℓ d
  have h₂ : φ d.symm = (φ (φ d)).symm := by
    apply Dart.ext
    apply Prod.ext
    · change (φ d.symm).fst = (φ (φ d)).snd
      rw [step_src, step_end]
      rfl
    · change (φ d.symm).snd = (φ (φ d)).fst
      have hh := cube_id C ℓ (φ d).symm
      rw [h₁] at hh
      rw [← step_src, hh, step_src]
      rfl
  have h₃ : π (φ (φ d)).symm = π d.symm := by rw [← h₂, step_face]
  let P := fun F => F = π d ∨ F = π d.symm
  have casesP : ∀ a : Δ, P (π a) →
      a = d ∨ a = φ d ∨ a = φ (φ d) ∨
      a = d.symm ∨ a = (φ (φ d)).symm ∨ a = (φ d).symm := by
    rintro a (ha | ha)
    · rcases face_cases C ℓ d a ha with h' | h' | h' <;> simp [h']
    · have hh := cube_id C ℓ (φ d).symm
      rw [h₁] at hh
      rcases face_cases C ℓ d.symm a ha with h' | h' | h'
      · simp [h']
      · simp [h', h₂]
      · simp [h', hh]
  have flip : ∀ a : Δ, P (π a) → P (π a.symm) := by
    intro a ha
    rcases casesP a ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [P, h, h₃, step_face]
  let X : Finset M.Vert := {d.fst, d.snd, (φ d).snd}
  have hx : Finset.univ ⊆ X := by
    intro v _
    obtain ⟨a, ha, rfl⟩ := cover_sources C ℓ P flip d (.inl rfl) v
    rcases casesP a ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [X, step_src, step_end]
  have hl := Finset.card_le_card hx
  rw [Finset.card_univ] at hl
  have hu : X.card ≤ 3 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    simp
  exact (by decide : ¬ 4 ≤ 3) ((C.tri ℓ).card_ge_four.trans (hl.trans hu))

private lemma same_dual_edge (d e : Δ) (h : π e = π d) (h' : π e.symm = π d.symm) :
    e = d := by
  rcases face_cases C ℓ d e h with rfl | rfl | rfl
  · rfl
  · exact False.elim (no_reversed_triangle C ℓ d h')
  · exact False.elim (no_reversed_triangle C ℓ (φ (φ d)) (by rw [cube_id, h']))

private lemma count_faces (F : Finset (C.Face ℓ)) :
    (Finset.univ.filter fun a : Δ => π a ∈ F).card = 3 * F.card := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter]
  have h : ∀ f ∈ F, (Finset.univ.filter fun a : Δ => π a = f).card = 3 := by
    intro f _
    obtain ⟨d, rfl⟩ := Quotient.exists_rep f
    have hd : d ≠ φ d := fun e => d.fst_ne_snd (by rw [← step_src C ℓ d, ← e])
    have he : φ d ≠ φ (φ d) := (φ).injective.ne hd
    have hf : d ≠ φ (φ d) := fun e => hd ((cube_id C ℓ d).symm.trans
      (congrArg (φ) e.symm))
    have eq : (Finset.univ.filter fun a : Δ => π a = π d) = {d, φ d, φ (φ d)} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨face_cases C ℓ d a, by rintro (rfl | rfl | rfl) <;> simp [step_face]⟩
    rw [eq]
    simp [hd, he, hf]
  rw [Finset.sum_congr rfl h]
  simp [Nat.mul_comm]

private structure Patch (F : Finset (C.Face ℓ)) (E : Finset (Sym2 M.Vert)) : Prop where
  representative : ∀ e ∈ E, ∃ d : Δ, d.edge = e
  inside : ∀ d : Δ, d.edge ∈ E → π d ∈ F
  propagate : ∀ P : C.Face ℓ → Prop,
    (∀ d : Δ, d.edge ∈ E → P (π d) → P (π d.symm)) →
    ∀ f ∈ F, P f → ∀ g ∈ F, P g

private lemma component_patch (S : Finset (Sym2 M.Vert))
    (K : (C.dualSubgraph ℓ S).ConnectedComponent) :
    let F := Finset.univ.filter fun f => (C.dualSubgraph ℓ S).connectedComponentMk f = K
    let E := S.filter fun e => ∃ d : Δ, d.edge = e ∧ π d ∈ F
    Patch C ℓ F E := by
  intro F E
  let G := C.dualSubgraph ℓ S
  have same : ∀ d : Δ, d.edge ∈ S →
      G.connectedComponentMk (π d) = G.connectedComponentMk (π d.symm) := by
    intro d hd
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    exact ⟨face_ne_flip C ℓ d, Or.inl ⟨d, hd, rfl, rfl⟩⟩
  constructor
  · intro e he
    obtain ⟨d, h, _⟩ := (Finset.mem_filter.mp he).2
    exact ⟨d, h⟩
  · intro d hd
    obtain ⟨hs, a, ha, hf⟩ := Finset.mem_filter.mp hd
    rcases (dart_edge_eq_iff _ _).mp ha with rfl | rfl
    · exact hf
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (same d hs).trans (Finset.mem_filter.mp hf).2⟩
  · intro P step f hf hp g hg
    have reach : G.Reachable f g := ConnectedComponent.exact
      ((Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hg).2.symm)
    suffices g ∈ F ∧ P g from this.2
    refine along_walk (fun x => x ∈ F ∧ P x) ?_ reach ⟨hf, hp⟩
    rintro x y hadj ⟨hx, hpx⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans
        (Finset.mem_filter.mp hx).2⟩, ?_⟩
    rcases hadj.2 with ⟨d, hd, rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩
    · exact step d (Finset.mem_filter.mpr ⟨hd, d, rfl, hx⟩) hpx
    · have he : d.symm.edge ∈ E := Finset.mem_filter.mpr
        ⟨by rwa [Dart.edge_symm], d.symm, rfl, hx⟩
      simpa using step d.symm he hpx

variable {F : Finset (C.Face ℓ)} {E : Finset (Sym2 M.Vert)}

private lemma dart_counts (H : Patch C ℓ F E) :
    2 * E.card ≤ 3 * F.card ∧
    (2 * E.card < 3 * F.card → ∃ d : Δ, d.edge ∉ E) := by
  classical
  let X := Finset.univ.filter fun d : Δ => d.edge ∈ E
  let Y := Finset.univ.filter fun d : Δ => π d ∈ F
  have hc : X.card = 2 * E.card := by
    unfold X
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    have h : ∀ e ∈ E, (Finset.univ.filter fun d : Δ => d.edge = e).card = 2 := by
      intro e he
      obtain ⟨d, rfl⟩ := H.representative e he
      exact (C.tri ℓ).graph.dart_edge_fiber_card _ d.edge_mem
    rw [Finset.sum_congr rfl h]
    simp [Nat.mul_comm]
  rw [← hc, ← count_faces C ℓ F]
  refine ⟨Finset.card_le_card ?_, fun h => ?_⟩
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.inside d (Finset.mem_filter.mp hd).2⟩
  · by_contra! hn
    exact h.not_ge (Finset.card_le_card (fun d _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn d⟩))

private lemma two_faces (H : Patch C ℓ F E) (ht : F.card = 2) : E.card ≤ 1 := by
  classical
  obtain ⟨x, y, hxy, hF⟩ := Finset.card_eq_two.mp ht
  have orient : ∀ e ∈ E, ∃ d : Δ, π d = x ∧ π d.symm = y ∧ d.edge = e := by
    intro e he
    obtain ⟨d, rfl⟩ := H.representative e he
    have h := H.inside d he
    have h' := H.inside d.symm (by rwa [Dart.edge_symm])
    simp only [hF, Finset.mem_insert, Finset.mem_singleton] at h h'
    have ne := face_ne_flip C ℓ d
    rcases h with h | h <;> rcases h' with h' | h'
    · exact (ne (h.trans h'.symm)).elim
    · exact ⟨d, h, h', rfl⟩
    · exact ⟨d.symm, h', by rwa [Dart.symm_symm], d.edge_symm⟩
    · exact (ne (h.trans h'.symm)).elim
  apply Finset.card_le_one.mpr
  intro e he a ha
  obtain ⟨d, hd, hd', rfl⟩ := orient e he
  obtain ⟨b, hb, hb', rfl⟩ := orient a ha
  rw [same_dual_edge C ℓ d b (hb.trans hd.symm) (hb'.trans hd'.symm)]

/-- Equality of the two potential differences forces both to vanish. At a
maximal face each primal difference is nonnegative, and the three telescope. -/
private lemma potentials (H : Patch C ℓ F E) (f : C.Face ℓ → ℚ) (v : M.Vert → ℚ)
    (hf : ∃ a ∈ F, f a = 0) (hv : ∃ x, v x = 0)
    (hin : ∀ a : Δ, a.edge ∈ E → f (π a) - f (π a.symm) = v a.fst - v a.snd)
    (hout : ∀ a : Δ, a.edge ∉ E → v a.fst = v a.snd) :
    (∀ a ∈ F, f a = 0) ∧ ∀ x, v x = 0 := by
  obtain ⟨a, ha, ha0⟩ := hf
  obtain ⟨m, hm, hmax⟩ := F.exists_max_image f ⟨a, ha⟩
  have dec : ∀ b : Δ, f (π b) = f m → v b.snd ≤ v b.fst := by
    intro b hb
    by_cases he : b.edge ∈ E
    · have h := hin b he
      have hle := hmax _ (H.inside b.symm (by rwa [Dart.edge_symm]))
      linarith
    · exact (hout b he).symm.le
  have eq : ∀ g ∈ F, f g = f m := by
    refine H.propagate (fun g => f g = f m) ?_ m hm rfl
    intro b he hb
    have h₁ := dec b hb
    have h₂ := dec (φ b) (by rwa [step_face])
    have h₃ := dec (φ (φ b)) (by rwa [step_face, step_face])
    rw [step_src] at h₂
    rw [step_src, step_end] at h₃
    change f (π b.symm) = f m
    change f (π b) = f m at hb
    linarith [hin b he]
  refine ⟨fun g hg => (eq g hg).trans ((eq a ha).symm.trans ha0), ?_⟩
  obtain ⟨x, hx⟩ := hv
  intro y
  refine along_walk (fun z => v z = 0) ?_ ((C.tri ℓ).connected.preconnected x y) hx
  intro i j hij hi
  let d : Δ := ⟨(i, j), hij⟩
  change v d.snd = 0
  change v d.fst = 0 at hi
  by_cases he : d.edge ∈ E
  · have h := hin d he
    rw [eq _ (H.inside d he), eq _ (H.inside d.symm (by rwa [Dart.edge_symm]))] at h
    linarith
  · exact (hout d he).symm.trans hi

private noncomputable def extendZero {X : Type*} (U : Finset X) (x : X) :
    (↥U → ℚ) →ₗ[ℚ] ℚ :=
  if h : x ∈ U then LinearMap.proj (⟨x, h⟩ : ↥U) else 0

/-- Fix the potential on one face and off the chosen set of wheel centers.
The difference map on internal edges is then injective. -/
private lemma rank_bound (H : Patch C ℓ F E) (hne : F.Nonempty)
    (W : Finset M.Vert) (ho : ∃ v, v ∉ W)
    (hw : ∀ d : Δ, d.fst ∈ W → d.edge ∈ E) :
    F.card + W.card ≤ E.card + 1 := by
  classical
  obtain ⟨a, ha⟩ := hne
  let A := F.erase a
  choose rep hrep using fun e : ↥E => H.representative e.1 e.2
  let L : ((↥A → ℚ) × (↥W → ℚ)) →ₗ[ℚ] (↥E → ℚ) :=
    LinearMap.pi fun e =>
      (extendZero A (π (rep e)) - extendZero A (π (rep e).symm)).comp
        (LinearMap.fst ℚ _ _) -
      (extendZero W (rep e).fst - extendZero W (rep e).snd).comp
        (LinearMap.snd ℚ _ _)
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    rintro ⟨p, q⟩ h
    let f := fun x => extendZero A x p
    let v := fun x => extendZero W x q
    have heq : ∀ e : ↥E, f (π (rep e)) - f (π (rep e).symm) =
        v (rep e).fst - v (rep e).snd :=
      fun e => sub_eq_zero.mp (congrFun h e)
    have hin : ∀ d : Δ, d.edge ∈ E → f (π d) - f (π d.symm) = v d.fst - v d.snd := by
      intro d hd
      let e : ↥E := ⟨d.edge, hd⟩
      have hh := heq e
      rcases (dart_edge_eq_iff (rep e) d).mp (hrep e) with h' | h'
      · rwa [h'] at hh
      · rw [h', Dart.symm_symm] at hh
        change f (π d.symm) - f (π d) = v d.snd - v d.fst at hh
        linarith
    have hout : ∀ d : Δ, d.edge ∉ E → v d.fst = v d.snd := by
      intro d hd
      have h₁ := mt (hw d) hd
      have h₂ : d.snd ∉ W := mt (hw d.symm) (by rwa [Dart.edge_symm])
      simp [v, extendZero, h₁, h₂]
    obtain ⟨x, hx⟩ := ho
    obtain ⟨hp, hq⟩ := potentials C ℓ H f v
      ⟨a, ha, by simp [f, extendZero, A]⟩ ⟨x, by simp [v, extendZero, hx]⟩ hin hout
    apply Prod.ext
    · funext i
      simpa [f, extendZero, i.property] using hp i.1 (Finset.mem_of_mem_erase i.2)
    · funext i
      simpa [v, extendZero, i.property] using hq i.1
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at h
  have hc : A.card + 1 = F.card := Finset.card_erase_add_one ha
  omega

end Dual

/-- **Lemma: Dual Cut-Component Rank Identity $2k = 2b + 6d - 6$
    and $\mathbb{F}_2$ Empty-Wheel Cycle Independence $e \le d + 1$.** -/
theorem dual_rank_and_wheel_independence {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) (ℓ : Fin 2)
    (S : Finset (Sym2 M.Vert)) (hSub : S ⊆ C.addedEdges ℓ) (hNonempty : S.Nonempty)
    (K : (C.dualSubgraph ℓ S).ConnectedComponent)
    (hActive : 2 ≤ Nat.card { F : C.Face ℓ // (C.dualSubgraph ℓ S).connectedComponentMk F = K }) :
    let facesK : Finset (C.Face ℓ) :=
      Finset.univ.filter fun F => (C.dualSubgraph ℓ S).connectedComponentMk F = K
    let edgesK : Finset (Sym2 M.Vert) :=
      S.filter fun e =>
        ∃ d : (C.tri ℓ).graph.Dart,
          d.edge = e ∧ Quotient.mk (FaceSetoid (C.tri ℓ).graph (C.facePerm ℓ)) d ∈ facesK
    let t : ℕ := facesK.card
    let k : ℕ := edgesK.card
    let d : ℕ := k + 1 - t
    let b : ℕ := 3 * t - 2 * k
    1 ≤ k ∧ t ≤ k + 1 ∧ 2 * k + 6 = 2 * b + 6 * d ∧
    (d = 0 → t = k + 1 ∧ b = k + 3 ∧ 4 ≤ b) ∧
    (d = 1 → 3 ≤ k ∧ b = k) ∧
    ∀ W_emp : Finset M.Vert,
      (∀ v ∈ W_emp, deg (C.layerGraph ℓ) v = 0 ∧
        ∀ e ∈ (C.tri ℓ).graph.edgeSet, v ∈ e → e ∈ edgesK) →
      W_emp.card ≤ d + 1 ∧ (0 < b → W_emp.card ≤ d) := by
  classical
  intro F E t k d b
  have H : Patch C ℓ F E := component_patch C ℓ S K
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hActive
  have ht : 2 ≤ F.card := hActive
  have hn : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, _⟩ := hNonempty.mono hSub
  obtain ⟨x, _⟩ := e
  have hr := rank_bound C ℓ H hn ∅ ⟨x, by simp⟩ (by simp)
  have hs := two_faces C ℓ H
  obtain ⟨hc, hmiss⟩ := dart_counts C ℓ H
  have hsmall : F.card ≠ 2 ∨ E.card ≤ 1 := or_iff_not_imp_left.mpr (fun h => hs (not_not.mp h))
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro W hW
  have hw : ∀ a : (C.tri ℓ).graph.Dart, a.fst ∈ W → a.edge ∈ E :=
    fun a ha => (hW a.fst ha).2 _ a.edge_mem (Sym2.mem_mk_left _ _)
  constructor
  · have hr' := rank_bound C ℓ H hn (W.erase x) ⟨x, by simp⟩
      (fun a ha => hw a (Finset.mem_of_mem_erase ha))
    have hcard : W.card ≤ (W.erase x).card + 1 := by
      by_cases hx : x ∈ W
      · exact (Finset.card_erase_add_one hx).symm.le
      · simp [Finset.erase_eq_of_notMem hx]
    omega
  · intro hb
    obtain ⟨a, ha⟩ := hmiss (by omega)
    have := rank_bound C ℓ H hn W ⟨a.fst, mt (hw a) ha⟩ hw
    omega

/-- An undivided placement of all seven request families of `R : LayerRequestSystem C ℓ` onto the
    `2 * σ_ℓ` places `{e // e ∈ C.addedEdges ℓ} × Bool` of layer `ℓ`. -/
structure ValidLayerPlacement {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} {C : TwoLayerCompletion M} {ℓ : Fin 2}
    (R : LayerRequestSystem C ℓ) where
  placeP : { d // d ∈ R.pReqs } → { e // e ∈ C.addedEdges ℓ } × Bool
  placeE : { p // p ∈ R.eReqs } → { e // e ∈ C.addedEdges ℓ } × Bool
  placeJ : { u // u ∈ R.jUnits } → { e // e ∈ C.addedEdges ℓ } × Bool
  placeH : { x // x ∈ R.hUnits } → { e // e ∈ C.addedEdges ℓ } × Bool
  placeG : { d // d ∈ R.gReqs } → { e // e ∈ C.addedEdges ℓ } × Bool
  placeC : { d // d ∈ R.cSectors } → { e // e ∈ C.addedEdges ℓ } × Bool
  placeD : { i // i ∈ R.dDoubles } → { e // e ∈ C.addedEdges ℓ } × Bool
  mem_listP : ∀ d, (placeP d).1.1 ∈ R.pList d.1
  mem_listE : ∀ p, (placeE p).1.1 ∈ R.eList p.1
  mem_listJ : ∀ u, (placeJ u).1.1 ∈ R.jList u.1
  mem_listH : ∀ x, (placeH x).1.1 = R.hEdge x.1
  mem_listG : ∀ d, (placeG d).1.1 = R.gEdge d.1
  mem_listC : ∀ d, (placeC d).1.1 ∈ R.cList d.1
  mem_listD : ∀ i, (placeD i).1.1 ∈ R.dList i.1
  /-- Every place `(e, side)` receives either at most one full-place request (from
      `P ⊔ E ⊔ J ⊔ H ⊔ G ⊔ C`, and zero from `D`) or at most three distinct `D` thirds. -/
  capacity_per_place :
    ∀ pl : { e // e ∈ C.addedEdges ℓ } × Bool,
      let fullLoad :=
        Nat.card { d // placeP d = pl } +
        Nat.card { p // placeE p = pl } +
        Nat.card { u // placeJ u = pl } +
        Nat.card { x // placeH x = pl } +
        Nat.card { d // placeG d = pl } +
        Nat.card { d // placeC d = pl }
      let thirdLoad := Nat.card { i // placeD i = pl }
      (fullLoad ≤ 1 ∧ thirdLoad = 0) ∨ (fullLoad = 0 ∧ thirdLoad ≤ 3)

section Matching

private lemma count_sum {I J : Type*} [Finite I] [Finite J] (p : I ⊕ J → Prop) :
    Nat.card {i // p i} = Nat.card {i // p (.inl i)} + Nat.card {j // p (.inr j)} :=
  (Nat.card_congr (Equiv.subtypeSum (p := p))).trans Nat.card_sum

private lemma count_filtered {X : Type*} (s : Finset X) (p : X → Prop) [DecidablePred p] :
    Nat.card {i : ↥s // p i.val} = (s.filter p).card := by
  classical
  let e : {i : ↥s // p i.val} ≃ ↥(s.filter p) :=
    { toFun := fun i => ⟨i.1.1, Finset.mem_filter.mpr ⟨i.1.2, i.2⟩⟩
      invFun := fun i => ⟨⟨i.1, (Finset.mem_filter.mp i.2).1⟩, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Capacitated Hall with a fixed collection of places. The same lemma works
for the full requests (one slot) and the thirds (three slots). -/
private lemma match_slots {X I P : Type*} [Finite I] [DecidableEq X] [DecidableEq P]
    (A : Finset X) (B : Finset P) (edge : P → X) (n : ℕ) (L : I → Finset X)
    (sub : ∀ i, L i ⊆ A)
    (h : ∀ S ⊆ A, Nat.card {i // L i ⊆ S} ≤ (B.filter fun p => edge p ∈ S).card * n) :
    ∃ f : I → P × Fin n, Function.Injective f ∧
      ∀ i, (f i).1 ∈ B ∧ edge (f i).1 ∈ L i := by
  classical
  let T := fun i => (B.filter fun p => edge p ∈ L i) ×ˢ (Finset.univ : Finset (Fin n))
  have hh : ∀ s : Finset I, s.card ≤ (s.biUnion T).card := by
    intro s
    let S := s.biUnion L
    have hS : S ⊆ A := Finset.biUnion_subset.mpr fun i _ => sub i
    have hi : ∀ i : ↥s, L i.val ⊆ S :=
      fun i e he => Finset.mem_biUnion.mpr ⟨i, i.property, he⟩
    let f : ↥s → {i // L i ⊆ S} := fun i => ⟨i.val, hi i⟩
    have hf := Nat.card_le_card_of_injective f
      (fun _ _ he => Subtype.ext (congrArg (fun z : {i // L i ⊆ S} => z.1) he))
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hf
    refine (hf.trans (h S hS)).trans ?_
    have hEq : s.biUnion T =
        (B.filter fun p => edge p ∈ S) ×ˢ (Finset.univ : Finset (Fin n)) := by
      ext ⟨p, j⟩
      simp only [T, S, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨i, hi, hp, he⟩
        exact ⟨hp, i, hi, he⟩
      · rintro ⟨hp, i, hi, he⟩
        exact ⟨i, hi, hp, he⟩
    simp [hEq]
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hh
  exact ⟨f, hinj, fun i => Finset.mem_filter.mp (Finset.mem_product.mp (hf i)).1⟩

private lemma hall_slots {X I P : Type*} [Finite I] [DecidableEq X] [DecidableEq P]
    (A : Finset X) (B : Finset P) (edge : P → X) (n : ℕ) (L : I → Finset X)
    (sub : ∀ i, L i ⊆ A)
    (h : ∀ S ⊆ A, Nat.card {i // L i ⊆ S} ≤ (B.filter fun p => edge p ∈ S).card * n) :
    ∃ assign : I → P, (∀ i, edge (assign i) ∈ L i) ∧
      ∀ p, Nat.card {i // assign i = p} ≤ if p ∈ B then n else 0 := by
  obtain ⟨f, hinj, hmem⟩ := match_slots A B edge n L sub h
  refine ⟨fun i => (f i).1, fun i => (hmem i).2, fun p => ?_⟩
  split
  · let g := fun i : {i // (f i).1 = p} => (f i.1).2
    have hg : Function.Injective g := fun i j he =>
      Subtype.ext (hinj (Prod.ext (i.2.trans j.2.symm) he))
    simpa using Nat.card_le_card_of_injective g hg
  · rename_i hp
    have : IsEmpty {i // (f i).1 = p} :=
      ⟨fun i => hp (i.2 ▸ (hmem i.1).1)⟩
    simp

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} {C : TwoLayerCompletion M} {ℓ : Fin 2}
    (R : LayerRequestSystem C ℓ)

private abbrev Full :=
  ↥R.pReqs ⊕ ↥R.eReqs ⊕ ↥R.jUnits ⊕ ↥R.hUnits ⊕ ↥R.gReqs ⊕ ↥R.cSectors

private abbrev Place (C : TwoLayerCompletion M) (ℓ : Fin 2) :=
  ↥(C.addedEdges ℓ) × Bool

private def fullList : Full R → Finset (Sym2 M.Vert) :=
  Sum.elim (fun d => R.pList d.1) <|
  Sum.elim (fun p => R.eList p.1) <|
  Sum.elim (fun u => R.jList u.1) <|
  Sum.elim (fun x => {R.hEdge x.1}) <|
  Sum.elim (fun d => {R.gEdge d.1}) (fun d => R.cList d.1)

private lemma full_sub (i : Full R) : fullList R i ⊆ C.addedEdges ℓ := by
  rcases i with d | p | u | x | d | d
  · exact (R.pList_sub d.1 d.2).2
  · change R.eList p.1 ⊆ _
    rw [R.eList_eq p.1 p.2]
    exact Finset.filter_subset _ _
  · exact (R.jList_sub u.1 u.2).2
  · exact Finset.singleton_subset_iff.mpr (R.hEdge_mem x.1 x.2).2
  · exact Finset.singleton_subset_iff.mpr (R.gReqs_valid d.1 d.2).2
  · exact (R.cSectors_valid d.1 d.2).2.2

private lemma full_count (S : Finset (Sym2 M.Vert)) :
    Nat.card {i // fullList R i ⊆ S} =
      (R.pReqs.filter (fun d => R.pList d ⊆ S)).card +
      (R.eReqs.filter (fun p => R.eList p ⊆ S)).card +
      (R.jUnits.filter (fun u => R.jList u ⊆ S)).card +
      (R.hUnits.filter (fun x => R.hEdge x ∈ S)).card +
      (R.gReqs.filter (fun d => R.gEdge d ∈ S)).card +
      (R.cSectors.filter (fun d => R.cList d ⊆ S)).card := by
  simp only [Full, fullList, count_sum, Sum.elim_inl, Sum.elim_inr,
    Finset.singleton_subset_iff, add_assoc]
  simp only [← count_filtered]

private lemma pack (full : Full R → Place C ℓ) (third : ↥R.dDoubles → Place C ℓ)
    (hf : ∀ i, (full i).1.val ∈ fullList R i)
    (hd : ∀ i, (third i).1.val ∈ R.dList i.1)
    (cap : ∀ p, let a := Nat.card {i // full i = p}
                let b := Nat.card {i // third i = p}
                (a ≤ 1 ∧ b = 0) ∨ (a = 0 ∧ b ≤ 3)) :
    Nonempty (ValidLayerPlacement R) := by
  refine ⟨{
    placeP := fun i => full (.inl i)
    placeE := fun i => full (.inr (.inl i))
    placeJ := fun i => full (.inr (.inr (.inl i)))
    placeH := fun i => full (.inr (.inr (.inr (.inl i))))
    placeG := fun i => full (.inr (.inr (.inr (.inr (.inl i)))))
    placeC := fun i => full (.inr (.inr (.inr (.inr (.inr i)))))
    placeD := third
    mem_listP := fun i => hf (.inl i)
    mem_listE := fun i => hf (.inr (.inl i))
    mem_listJ := fun i => hf (.inr (.inr (.inl i)))
    mem_listH := fun i => Finset.mem_singleton.mp (hf (.inr (.inr (.inr (.inl i)))))
    mem_listG := fun i => Finset.mem_singleton.mp (hf (.inr (.inr (.inr (.inr (.inl i))))))
    mem_listC := fun i => hf (.inr (.inr (.inr (.inr (.inr i)))))
    mem_listD := hd
    capacity_per_place := ?_
  }⟩
  intro p
  simpa only [Full, count_sum, add_assoc] using cap p

private def FitsCut (B : Finset (Place C ℓ)) (S : Finset (Sym2 M.Vert)) : Prop :=
  let reserved := (B.filter fun p => p.1.val ∈ S).card
  (R.dDoubles.filter (fun i => R.dList i ⊆ S)).card ≤ reserved * 3 ∧
  Nat.card {i // fullList R i ⊆ S} + reserved ≤ 2 * S.card

/-- The same set of places for thirds must work on all cuts. -/
private def Reservations : Prop :=
  ∃ B : Finset (Place C ℓ), ∀ S ⊆ C.addedEdges ℓ, FitsCut R B S

private lemma all_places (S : Finset (Sym2 M.Vert)) (hs : S ⊆ C.addedEdges ℓ) :
    (Finset.univ.filter fun p : Place C ℓ => p.1.val ∈ S).card = 2 * S.card := by
  classical
  have he : (Finset.univ.filter fun p : Place C ℓ => p.1.val ∈ S) =
      (Finset.univ.filter fun e : ↥(C.addedEdges ℓ) => e.val ∈ S) ×ˢ
        (Finset.univ : Finset Bool) := by ext; simp
  have hc := count_filtered (C.addedEdges ℓ) (fun e => e ∈ S)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  have heq : ((C.addedEdges ℓ).filter fun e => e ∈ S) = S := by
    ext e
    simp only [Finset.mem_filter, and_iff_right_of_imp (fun h => hs h)]
  rw [he, Finset.card_product, hc, heq]
  simp [mul_comm]

/-- On a single cut the aggregate bound supplies enough places by rounding
up the number of thirds trapped on that cut. -/
private lemma fits_one_cut (S : Finset (Sym2 M.Vert)) (hs : S ⊆ C.addedEdges ℓ) :
    ∃ B, FitsCut R B S := by
  classical
  let n := (R.dDoubles.filter fun i => R.dList i ⊆ S).card
  let X := Finset.univ.filter fun p : Place C ℓ => p.1.val ∈ S
  have hb : Nat.card {i // fullList R i ⊆ S} + (n + 2) / 3 ≤ 2 * S.card := by
    rw [full_count]
    exact R.trapped_capacity_bound S hs
  have hx : X.card = 2 * S.card := all_places S hs
  obtain ⟨B, hB, hc⟩ := Finset.exists_subset_card_eq (show (n + 2) / 3 ≤ X.card by omega)
  refine ⟨B, ?_⟩
  have eq : (B.filter fun p => p.1.val ∈ S) = B :=
    Finset.filter_true_of_mem fun _ hp => (Finset.mem_filter.mp (hB hp)).2
  unfold FitsCut
  rw [eq, hc]
  exact ⟨show n ≤ (n + 2) / 3 * 3 by omega, hb⟩

private lemma forced_count_le {I : Type*} [Finite I] (L : I → Finset (Sym2 M.Vert))
    (f : I → Place C ℓ) (hf : ∀ i, (f i).1.val ∈ L i) (S : Finset (Sym2 M.Vert)) :
    Nat.card {i // L i ⊆ S} ≤
      ∑ p ∈ Finset.univ.filter (fun p : Place C ℓ => p.1.val ∈ S), Nat.card {i // f i = p} := by
  classical
  let _ := Fintype.ofFinite I
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 (hf i)⟩⟩

private lemma placement_of_reservations (h : Reservations R) :
    Nonempty (ValidLayerPlacement R) := by
  classical
  obtain ⟨B, hb⟩ := h
  let edge := fun p : Place C ℓ => p.1.val
  have hD : ∀ S ⊆ C.addedEdges ℓ,
      Nat.card {i : ↥R.dDoubles // R.dList i.1 ⊆ S} ≤
        (B.filter fun p => edge p ∈ S).card * 3 := by
    intro S hS
    simpa only [← count_filtered] using (hb S hS).1
  have hF : ∀ S ⊆ C.addedEdges ℓ, Nat.card {i // fullList R i ⊆ S} ≤
      (Bᶜ.filter fun p => edge p ∈ S).card * 1 := by
    intro S hS
    let X := Finset.univ.filter fun p : Place C ℓ => edge p ∈ S
    have split := Finset.card_filter_add_card_filter_not (s := X) (fun p => p ∈ B)
    have h₁ : (X.filter fun p => p ∈ B) = B.filter fun p => edge p ∈ S := by
      ext; simp [X, and_comm]
    have h₂ : (X.filter fun p => p ∉ B) = Bᶜ.filter fun p => edge p ∈ S := by
      ext; simp [X, and_comm]
    rw [h₁, h₂] at split
    have hx : X.card = 2 * S.card := all_places S hS
    have hh : Nat.card {i // fullList R i ⊆ S} +
        (B.filter fun p => edge p ∈ S).card ≤ 2 * S.card := (hb S hS).2
    omega
  obtain ⟨full, hf, cf⟩ := hall_slots _ Bᶜ edge 1 (fullList R) (full_sub R) hF
  obtain ⟨third, hd, cd⟩ := hall_slots _ B edge 3 (fun i : ↥R.dDoubles => R.dList i.1)
    (fun i => (R.dDoubles_valid i.1 i.2).2.2.2) hD
  refine pack R full third hf hd ?_
  intro p
  have h₁ := cf p
  have h₂ := cd p
  by_cases hp : p ∈ B
  · simp only [Finset.mem_compl, hp, not_true_eq_false, ite_true, ite_false, Nat.le_zero] at h₁ h₂
    exact .inr ⟨h₁, h₂⟩
  · simp only [Finset.mem_compl, hp, not_false_eq_true, ite_true, ite_false, Nat.le_zero] at h₁ h₂
    exact .inl ⟨h₁, h₂⟩

/-- Every placement determines a simultaneous reservation by collecting
precisely the places occupied by at least one third. -/
private lemma reservations_of_placement (P : ValidLayerPlacement R) : Reservations R := by
  classical
  let f : Full R → Place C ℓ := Sum.elim P.placeP (Sum.elim P.placeE
    (Sum.elim P.placeJ (Sum.elim P.placeH (Sum.elim P.placeG P.placeC))))
  have hf : ∀ i, (f i).1.val ∈ fullList R i := by
    rintro (d | p | u | x | g | c)
    · exact P.mem_listP d
    · exact P.mem_listE p
    · exact P.mem_listJ u
    · exact Finset.mem_singleton.mpr (P.mem_listH x)
    · exact Finset.mem_singleton.mpr (P.mem_listG g)
    · exact P.mem_listC c
  let a := fun p => Nat.card {i // f i = p}
  let b := fun p => Nat.card {i // P.placeD i = p}
  let B := Finset.univ.filter fun p => b p ≠ 0
  have cap : ∀ p, b p ≤ (if p ∈ B then 1 else 0) * 3 ∧
      a p + (if p ∈ B then 1 else 0) ≤ 1 := by
    intro p
    have hp : (a p ≤ 1 ∧ b p = 0) ∨ (a p = 0 ∧ b p ≤ 3) := by
      simpa only [a, b, f, Full, count_sum, Sum.elim_inl, Sum.elim_inr, add_assoc]
        using P.capacity_per_place p
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> omega
  refine ⟨B, fun S hs => ?_⟩
  let X := Finset.univ.filter fun p : Place C ℓ => p.1.val ∈ S
  have hc : (B.filter fun p => p.1.val ∈ S).card = ∑ p ∈ X, if p ∈ B then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  unfold FitsCut
  rw [hc]
  constructor
  · have hd := forced_count_le (fun i : ↥R.dDoubles => R.dList i.val) P.placeD P.mem_listD S
    rw [count_filtered R.dDoubles (fun i => R.dList i ⊆ S)] at hd
    rw [Finset.sum_mul]
    exact hd.trans (Finset.sum_le_sum fun p _ => (cap p).1)
  · have hsum := Finset.sum_le_sum (s := X) fun p _ => (cap p).2
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      show X.card = 2 * S.card from all_places S hs] at hsum
    exact (Nat.add_le_add_right (forced_count_le (fullList R) f hf S) _).trans hsum

private lemma placement_iff_reservations :
    Nonempty (ValidLayerPlacement R) ↔ Reservations R :=
  ⟨fun ⟨P⟩ => reservations_of_placement R P, placement_of_reservations R⟩

/-- Hall after rounding each third up to a full request, as in Step 2. -/
private def RoundedHall : Prop :=
  ∀ S ⊆ C.addedEdges ℓ, Nat.card {i // fullList R i ⊆ S} +
    (R.dDoubles.filter fun i => R.dList i ⊆ S).card ≤ 2 * S.card

private lemma rounded_of_one (h : R.dDoubles.card ≤ 1) : RoundedHall R := by
  intro S hs
  rw [full_count]
  have hb := R.trapped_capacity_bound S hs
  dsimp only at hb
  have hd := (Finset.card_filter_le R.dDoubles (fun i => R.dList i ⊆ S)).trans h
  omega

/-- On both exceptional kinds of regions every full request touching the
region has a singleton list. The remaining thirds may be rounded up. -/
private def RegularCut (U S : Finset (Sym2 M.Vert)) : Prop :=
  Nat.card {i // fullList R i ⊆ S} +
    (R.dDoubles.filter fun i => ¬ R.dList i ⊆ U ∧ R.dList i \ U ⊆ S).card ≤ 2 * S.card

private def FixedOn (U : Finset (Sym2 M.Vert)) : Prop :=
  ∀ i, ∀ e ∈ fullList R i, e ∈ U → ∀ x ∈ fullList R i, x = e

private lemma match_selected (U : Finset (Sym2 M.Vert)) (J : Finset M.Vert)
    (hJ : J ⊆ R.dDoubles)
    (h : ∀ S ⊆ C.addedEdges ℓ, Nat.card {i // fullList R i ⊆ S} +
      (J.filter fun i => R.dList i \ U ⊆ S).card ≤ 2 * S.card) :
    ∃ f : Full R ⊕ ↥J → Place C ℓ, Function.Injective f ∧
      (∀ i, (f (.inl i)).1.val ∈ fullList R i) ∧
      ∀ i, (f (.inr i)).1.val ∈ R.dList i.1 \ U := by
  classical
  let L : Full R ⊕ ↥J → Finset (Sym2 M.Vert) :=
    Sum.elim (fullList R) (fun i => R.dList i.1 \ U)
  have hsub : ∀ i, L i ⊆ C.addedEdges ℓ := by
    rintro (i | i)
    · exact full_sub R i
    · exact Finset.sdiff_subset.trans
        (R.dDoubles_valid i.1 (hJ i.2)).2.2.2
  let edge := fun p : Place C ℓ => p.1.val
  have hh : ∀ S ⊆ C.addedEdges ℓ, Nat.card {i // L i ⊆ S} ≤
      (Finset.univ.filter fun p => edge p ∈ S).card * 1 := by
    intro S hs
    rw [count_sum, mul_one, show (Finset.univ.filter fun p => edge p ∈ S).card =
      2 * S.card from all_places S hs]
    change Nat.card {i // fullList R i ⊆ S} +
      Nat.card {i : ↥J // R.dList i.val \ U ⊆ S} ≤ _
    rw [count_filtered J (fun i => R.dList i \ U ⊆ S)]
    exact h S hs
  obtain ⟨f, hf, hmem⟩ := match_slots _ Finset.univ edge 1 L hsub hh
  exact ⟨fun i => (f i).1, fun i j he => hf (Prod.ext he (Subsingleton.elim _ _)),
    fun i => (hmem (.inl i)).2, fun i => (hmem (.inr i)).2⟩

/-- A selected subfamily of thirds can represent the others if at least
one member is selected per three trapped requests on every cut. -/
private lemma placement_of_selection (J : Finset M.Vert) (hJ : J ⊆ R.dDoubles)
    (h : ∀ S ⊆ C.addedEdges ℓ, let n := (J.filter fun i => R.dList i ⊆ S).card
      (R.dDoubles.filter fun i => R.dList i ⊆ S).card ≤ n * 3 ∧
      Nat.card {i // fullList R i ⊆ S} + n ≤ 2 * S.card) :
    Nonempty (ValidLayerPlacement R) := by
  classical
  obtain ⟨f, inj, hf, hd⟩ := match_selected R ∅ J hJ (by
    intro S hs
    simpa only [Finset.sdiff_empty] using (h S hs).2)
  let g := fun i : Full R => f (.inl i)
  let k := fun j : ↥J => f (.inr j)
  have ig : Function.Injective g := fun _ _ e => Sum.inl.inj (inj e)
  have ik : Function.Injective k := fun _ _ e => Sum.inr.inj (inj e)
  let A := Finset.univ.image g
  let B := Finset.univ.image k
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq
    exact Sum.inr_ne_inl (inj hj)
  apply placement_of_reservations
  refine ⟨B, fun S hs => ?_⟩
  let onS := fun p : Place C ℓ => p.1.val ∈ S
  constructor
  · refine (h S hs).1.trans (Nat.mul_le_mul_right 3 ?_)
    rw [← count_filtered, Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold B
    rw [Finset.filter_image, Finset.card_image_of_injective _ ik]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hi).2 (Finset.mem_sdiff.mp (hd i)).1⟩
  · have hu : (A.filter onS ∪ B.filter onS).card ≤ 2 * S.card := by
      rw [← all_places S hs]
      exact Finset.card_le_card (by
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hp with hp | hp <;> exact (Finset.mem_filter.mp hp).2)
    rw [Finset.card_union_of_disjoint (dis.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))] at hu
    refine (Nat.add_le_add_right ?_ _).trans hu
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold A
    rw [Finset.filter_image, Finset.card_image_of_injective _ ig]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 (hf i)⟩

private lemma placement_of_common_list (L : Finset (Sym2 M.Vert))
    (same : ∀ i ∈ R.dDoubles, R.dList i = L) :
    Nonempty (ValidLayerPlacement R) := by
  obtain ⟨J, hJ, hc⟩ := Finset.exists_subset_card_eq
    (show (R.dDoubles.card + 2) / 3 ≤ R.dDoubles.card by omega)
  apply placement_of_selection R J hJ
  intro S hs
  have h := R.trapped_capacity_bound S hs
  dsimp only at h ⊢
  rw [full_count]
  by_cases hl : L ⊆ S
  · have he : ∀ i ∈ R.dDoubles, R.dList i ⊆ S := fun i hi => (same i hi).subset.trans hl
    rw [Finset.filter_true_of_mem he] at h ⊢
    rw [Finset.filter_true_of_mem (fun i hi => he i (hJ hi))]
    omega
  · have he : ∀ i ∈ R.dDoubles, ¬ R.dList i ⊆ S := fun i hi => by rwa [same i hi]
    rw [Finset.filter_false_of_mem he] at h ⊢
    rw [Finset.filter_false_of_mem (fun i hi => he i (hJ hi))]
    simp only [Finset.card_empty] at h ⊢
    omega

private lemma reserve_exceptions (U : Finset (Sym2 M.Vert)) (fixed : FixedOn R U)
    (h : ∀ S ⊆ C.addedEdges ℓ, RegularCut R U S) : Reservations R := by
  classical
  let J := R.dDoubles.filter fun i => ¬ R.dList i ⊆ U
  obtain ⟨f, inj, hf, hd⟩ := match_selected R U J (Finset.filter_subset _ _) (by
    intro S hs
    unfold J
    rw [Finset.filter_filter]
    exact h S hs)
  let g : Full R → Place C ℓ := fun i => f (.inl i)
  have ig : Function.Injective g := fun _ _ e => Sum.inl.inj (inj e)
  let B := (Finset.univ.image g)ᶜ
  let free := fun S : Finset (Sym2 M.Vert) => B.filter fun p => p.1.val ∈ S
  have split : ∀ S ⊆ C.addedEdges ℓ,
      (Finset.univ.filter fun i => (g i).1.val ∈ S).card + (free S).card = 2 * S.card := by
    intro S hs
    let T := Finset.univ.filter fun p : Place C ℓ => p.1.val ∈ S
    have hc := Finset.card_filter_add_card_filter_not (s := T) (fun p => p ∈ Finset.univ.image g)
    have h₁ : (T.filter fun p => p ∈ Finset.univ.image g) =
        (Finset.univ.image g).filter fun p => p.1.val ∈ S := by
      ext; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    have h₂ : (T.filter fun p => p ∉ Finset.univ.image g) = free S := by
      ext; simp only [free, B, T, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      exact and_comm
    rw [h₁, h₂, Finset.filter_image, Finset.card_image_of_injective _ ig] at hc
    exact hc.trans (all_places S hs)
  have localD : ∀ S ⊆ C.addedEdges ℓ, S ⊆ U →
      (R.dDoubles.filter fun i => R.dList i ⊆ S).card ≤ (free S).card * 3 := by
    intro S hs hu
    have h₁ : (Finset.univ.filter fun i => (g i).1.val ∈ S).card ≤
        Nat.card {i // fullList R i ⊆ S} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      apply Finset.card_le_card
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx =>
        (fixed i _ (hf i) (hu he) x hx).symm ▸ he⟩
    rw [full_count] at h₁
    have h₂ := R.trapped_capacity_bound S hs
    dsimp only at h₂
    have h₃ := split S hs
    omega
  refine ⟨B, fun S hs => ?_⟩
  constructor
  · let T := (R.dDoubles.filter fun i => R.dList i ⊆ S)
    have hx := Finset.card_filter_add_card_filter_not (s := T) (fun i => R.dList i ⊆ U)
    have h₁ : (T.filter fun i => R.dList i ⊆ U).card ≤ (free (S ∩ U)).card * 3 := by
      refine le_trans (Finset.card_le_card ?_)
        (localD (S ∩ U) (Finset.inter_subset_left.trans hs) Finset.inter_subset_right)
      intro i hi
      obtain ⟨ht, hu⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi, hsi⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hi, Finset.subset_inter hsi hu⟩
    have h₂ : (T.filter fun i => ¬ R.dList i ⊆ U).card ≤ (free (S \ U)).card := by
      let K := T.filter fun i => ¬ R.dList i ⊆ U
      have incl : K ⊆ J := by
        intro i hi
        obtain ⟨ht, hu⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hu⟩
      let lift : ↥K → ↥J := fun i => ⟨i.1, incl i.2⟩
      have mem : ∀ i : ↥K, f (.inr (lift i)) ∈ free (S \ U) := by
        intro i
        obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp (hd (lift i))
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_compl.mpr ?_, Finset.mem_sdiff.mpr ⟨?_, hn⟩⟩
        · intro hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
          exact Sum.inl_ne_inr (inj hj)
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp i.2).1).2 he
      let q : ↥K → ↥(free (S \ U)) := fun i => ⟨_, mem i⟩
      apply Finset.card_le_card_of_injective (f := q)
      intro i j heq
      have eq : f (.inr (lift i)) = f (.inr (lift j)) := congrArg Subtype.val heq
      exact Subtype.ext (congrArg (fun x : ↥J => x.val) (Sum.inr.inj (inj eq)))
    have hy := Finset.card_filter_add_card_filter_not (s := free S) (fun p => p.1.val ∈ U)
    have hy₁ : ((free S).filter fun p => p.1.val ∈ U) = free (S ∩ U) := by
      ext; simp [free, and_assoc]
    have hy₂ : ((free S).filter fun p => p.1.val ∉ U) = free (S \ U) := by
      ext; simp [free, and_assoc]
    rw [hy₁, hy₂] at hy
    change T.card ≤ (free S).card * 3
    omega
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← split S hs]
    apply Nat.add_le_add_right
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 (hf i)⟩

/-- A cut meeting an exceptional region splits into a cut off that region
and a part with only singleton full lists. -/
private lemma reduce_cut (U : Finset (Sym2 M.Vert)) (fixed : FixedOn R U)
    (h : ∀ S ⊆ C.addedEdges ℓ \ U, RegularCut R U S) :
    ∀ S ⊆ C.addedEdges ℓ, RegularCut R U S := by
  classical
  intro S hs
  have hb : Nat.card {i // fullList R i ⊆ S ∩ U} ≤ 2 * (S ∩ U).card := by
    rw [full_count]
    exact le_trans (Nat.le_add_right _ _)
      (R.trapped_capacity_bound (S ∩ U) (Finset.inter_subset_left.trans hs))
  have hr := h (S \ U) (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))
  have hF : Nat.card {i // fullList R i ⊆ S} ≤
      Nat.card {i // fullList R i ⊆ S \ U} + Nat.card {i // fullList R i ⊆ S ∩ U} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro i hi
    have hsi := (Finset.mem_filter.mp hi).2
    by_cases hm : ∃ e ∈ fullList R i, e ∈ U
    · obtain ⟨e, he, hu⟩ := hm
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun x hx =>
          Finset.mem_inter.mpr ⟨hsi hx, (fixed i e he hu x hx).symm ▸ hu⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun x hx => Finset.mem_sdiff.mpr ⟨hsi hx, fun hu =>
          hm ⟨x, hx, hu⟩⟩⟩)
  have eq : ∀ i, R.dList i \ U ⊆ S \ U ↔ R.dList i \ U ⊆ S := by
    intro i
    exact ⟨fun hi => hi.trans Finset.sdiff_subset,
      fun hi _ hx => Finset.mem_sdiff.mpr ⟨hi hx, (Finset.mem_sdiff.mp hx).2⟩⟩
  unfold RegularCut at hr ⊢
  simp only [eq] at hr
  have := Finset.card_sdiff_add_card_inter S U
  omega

private lemma placement_with_exceptions (U : Finset (Sym2 M.Vert)) (fixed : FixedOn R U)
    (h : ∀ S ⊆ C.addedEdges ℓ \ U, RegularCut R U S) :
    Nonempty (ValidLayerPlacement R) :=
  placement_of_reservations R (reserve_exceptions R U fixed (reduce_cut R U fixed h))

/-- A union of whole exceptional regions has no third list crossing
its boundary. Only the ordinary rounded Hall bound remains off it. -/
private lemma placement_of_regions (U : Finset (Sym2 M.Vert)) (fixed : FixedOn R U)
    (closed : ∀ i ∈ R.dDoubles, ∀ e ∈ R.dList i, e ∈ U → R.dList i ⊆ U)
    (h : ∀ S ⊆ C.addedEdges ℓ \ U, Nat.card {i // fullList R i ⊆ S} +
        (R.dDoubles.filter fun i => R.dList i ⊆ S).card ≤ 2 * S.card) :
    Nonempty (ValidLayerPlacement R) := by
  refine placement_with_exceptions R U fixed ?_
  intro S hs
  refine le_trans (Nat.add_le_add_left (Finset.card_le_card ?_) _) (h S hs)
  intro i hi
  obtain ⟨hi, hn, hl⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi, fun e he =>
    hl (Finset.mem_sdiff.mpr ⟨he, fun hu => hn (closed i hi e he hu)⟩)⟩

private lemma placement_of_rounded (h : RoundedHall R) :
    Nonempty (ValidLayerPlacement R) :=
  placement_of_selection R R.dDoubles (Finset.Subset.refl _)
    (fun S hs => ⟨by omega, h S hs⟩)

private lemma placement_of_fixed (h : FixedOn R (C.addedEdges ℓ)) :
    Nonempty (ValidLayerPlacement R) := by
  apply placement_of_regions R (C.addedEdges ℓ) h
  · exact fun i hi _ _ _ => (R.dDoubles_valid i hi).2.2.2
  · intro S hs
    rw [Finset.sdiff_self, Finset.subset_empty] at hs
    subst S
    rw [full_count]
    have h₀ := R.trapped_capacity_bound ∅ (Finset.empty_subset _)
    simp only [Finset.card_empty] at h₀ ⊢
    omega

/-- The paper separates a set of exceptional edges. Each full list
meeting that set is a singleton, and each third list lies wholly inside
or outside it. On the remaining edges the cut bound counts each trapped
third as a full request. -/
def LayerRequestSystem.RegionCuts : Prop :=
  ∃ U : Finset (Sym2 M.Vert),
    (∀ d ∈ R.pReqs, ¬Disjoint (R.pList d) U → (R.pList d).card ≤ 1) ∧
    (∀ p ∈ R.eReqs, ¬Disjoint (R.eList p) U → (R.eList p).card ≤ 1) ∧
    (∀ u ∈ R.jUnits, ¬Disjoint (R.jList u) U → (R.jList u).card ≤ 1) ∧
    (∀ d ∈ R.cSectors, ¬Disjoint (R.cList d) U → (R.cList d).card ≤ 1) ∧
    (∀ i ∈ R.dDoubles, ¬Disjoint (R.dList i) U → R.dList i ⊆ U) ∧
    ∀ S ⊆ C.addedEdges ℓ \ U,
      (R.pReqs.filter fun d => R.pList d ⊆ S).card +
      (R.eReqs.filter fun p => R.eList p ⊆ S).card +
      (R.jUnits.filter fun u => R.jList u ⊆ S).card +
      (R.hUnits.filter fun x => R.hEdge x ∈ S).card +
      (R.gReqs.filter fun d => R.gEdge d ∈ S).card +
      (R.cSectors.filter fun d => R.cList d ⊆ S).card +
      (R.dDoubles.filter fun i => R.dList i ⊆ S).card ≤ 2 * S.card

private lemma placement_of_region_cuts (h : R.RegionCuts) :
    Nonempty (ValidLayerPlacement R) := by
  obtain ⟨U, hp, he, hj, hc, hd, hr⟩ := h
  apply placement_of_regions R U
  · intro i e hei heU x hx
    have hn : ¬ Disjoint (fullList R i) U := Finset.not_disjoint_iff.mpr ⟨e, hei, heU⟩
    have hcard : (fullList R i).card ≤ 1 := by
      rcases i with d | p | u | v | g | c
      · exact hp d.1 d.2 hn
      · exact he p.1 p.2 hn
      · exact hj u.1 u.2 hn
      · simp [fullList]
      · simp [fullList]
      · exact hc c.1 c.2 hn
    exact Finset.card_le_one.mp hcard x hx e hei
  · exact fun i hi e he heU => hd i hi (Finset.not_disjoint_iff.mpr ⟨e, he, heU⟩)
  · intro S hs
    rw [full_count]
    exact hr S hs

/-- Test of the request hypotheses. Under the indicated layer counts, the
record permits three full lists equal to the same pair of edges and a
singleton third on each. This would require five distinct places on two
edges. The lemma is conditional on the layer counts and does not assert
the existence of a loaded minimum with these counts. -/
private lemma two_edge_obstruction (hc : R.pReqs.card = 3) (hE : R.eReqs = ∅)
    (a b : Sym2 M.Vert) (ha : a ∈ C.addedEdges ℓ) (hb : b ∈ C.addedEdges ℓ) (hab : a ≠ b)
    (x y : M.Vert) (hx : M.IsDoubleVert x) (hy : M.IsDoubleVert y) (hxy : x ≠ y) :
    ∃ Q : LayerRequestSystem C ℓ,
      (∀ S ⊆ C.addedEdges ℓ, ∃ B, FitsCut Q B S) ∧ ¬Nonempty (ValidLayerPlacement Q) := by
  classical
  let T : Finset (Sym2 M.Vert) := {a, b}
  have ht : T ⊆ C.addedEdges ℓ := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have ht2 : T.card = 2 := Finset.card_pair hab
  let W : Finset M.Vert := {x, y}
  have hw : W.card = 2 := Finset.card_pair hxy
  let L := fun i : M.Vert => if i = x then ({a} : Finset (Sym2 M.Vert)) else {b}
  have bound : ∀ S : Finset (Sym2 M.Vert),
      (R.pReqs.filter fun _ => T ⊆ S).card + ((W.filter fun i => L i ⊆ S).card + 2) / 3 ≤
      2 * S.card := by
    intro S
    have h1 := Finset.card_filter_le R.pReqs (fun _ => T ⊆ S)
    have h2 := Finset.card_filter_le W (fun i => L i ⊆ S)
    by_cases h : T ⊆ S
    · have := Finset.card_le_card h
      omega
    rw [Finset.filter_false_of_mem (fun _ _ => h), Finset.card_empty]
    by_cases e : S = ∅
    · subst S
      have hz : (W.filter fun i => L i ⊆ ∅) = ∅ := by
        ext i
        by_cases hi : i = x <;> simp [L, hi]
      rw [hz, Finset.card_empty, Finset.card_empty]
    · have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp e)
      omega
  let Q : LayerRequestSystem C ℓ := {
    pReqs := R.pReqs
    pList := fun _ => T
    pReqs_card := R.pReqs_card
    pList_sub := fun _ _ => ⟨Finset.card_pos.mp (by omega), ht⟩
    eReqs := ∅
    eList := R.eList
    eReqs_eq := hE.symm.trans R.eReqs_eq
    eList_eq := by simp
    jUnits := ∅
    jList := R.jList
    jUnits_sub := Finset.empty_subset _
    jList_sub := by simp
    hUnits := ∅
    hEdge := R.hEdge
    hEdge_mem := by simp
    gReqs := ∅
    gEdge := R.gEdge
    gReqs_valid := by simp
    cSectors := ∅
    cList := R.cList
    cSectors_valid := by simp
    dDoubles := W
    dList := L
    dDoubles_valid := by
      intro i hi
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [L, hx, ha]
      · simp [L, hy, hb, hxy.symm]
    trapped_capacity_bound := by
      intro S _
      simpa using bound S
  }
  refine ⟨Q, fits_one_cut Q, ?_⟩
  rw [placement_iff_reservations]
  rintro ⟨B, hB⟩
  have need (i : M.Vert) (hi : i ∈ W) (e : Sym2 M.Vert)
      (he : e ∈ C.addedEdges ℓ) (hl : L i = {e}) : ∃ p ∈ B, p.1.val = e := by
    have h := (hB {e} (Finset.singleton_subset_iff.mpr he)).1
    have pos : 0 < (Q.dDoubles.filter fun j => Q.dList j ⊆ {e}).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hl.subset⟩⟩
    have hr : 0 < (B.filter fun p => p.1.val ∈ ({e} : Finset _)).card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hr
    exact ⟨p, (Finset.mem_filter.mp hp).1, Finset.mem_singleton.mp (Finset.mem_filter.mp hp).2⟩
  obtain ⟨u, hu, ea⟩ := need x (by simp [W]) a ha (by simp [L])
  obtain ⟨v, hv, eb⟩ := need y (by simp [W]) b hb (by simp [L, hxy.symm])
  have ne : u ≠ v := fun e => hab (by rw [← ea, ← eb, e])
  have two : 2 ≤ (B.filter fun p => p.1.val ∈ T).card := by
    rw [← Finset.card_pair ne]
    apply Finset.card_le_card
    exact Finset.insert_subset (Finset.mem_filter.mpr ⟨hu, by simp [ea, T]⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hv, by simp [eb, T]⟩))
  have one := (hB T ht).2
  rw [full_count] at one
  have hthree : (Q.pReqs.filter fun d => Q.pList d ⊆ T).card = 3 := by
    rw [Finset.filter_true_of_mem (fun _ _ => Finset.Subset.refl T)]
    exact hc
  omega

/-- The obstruction is local to one layer. A system for the other
layer can be kept unchanged. -/
private lemma two_layer_obstruction (sys : ∀ i, LayerRequestSystem C i)
    (hc : (sys ℓ).pReqs.card = 3) (hE : (sys ℓ).eReqs = ∅)
    (ha : 2 ≤ (C.addedEdges ℓ).card) (hw : 2 ≤ M.doubles.card) :
    ∃ Q : ∀ i, LayerRequestSystem C i,
      (∀ i, i ≠ ℓ → Q i = sys i) ∧
      (∀ i, ∀ S ⊆ C.addedEdges i, ∃ B, FitsCut (Q i) B S) ∧
      ¬ (∀ i, Nonempty (ValidLayerPlacement (Q i))) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp ha
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hw
  obtain ⟨P, _, hp⟩ := two_edge_obstruction (sys ℓ) hc hE a b ha hb hab x y
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  let Q := Function.update sys ℓ P
  refine ⟨Q, fun i hi => Function.update_of_ne hi _ _, fun i => fits_one_cut (Q i), ?_⟩
  intro h
  exact hp (by simpa [Q] using h ℓ)

end Matching

private lemma layer_budget {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} {C : TwoLayerCompletion M} {ℓ : Fin 2}
    (R : LayerRequestSystem C ℓ) :
    ((R.eReqs.card + R.jUnits.card + R.hUnits.card + R.gReqs.card + R.cSectors.card : ℕ) : ℚ) +
      (R.dDoubles.card : ℚ) / 3 ≤
      2 * (C.sigmaLayer ℓ : ℚ) - ∑ x ∈ M.units, (C.fLayer ℓ x : ℚ) := by
  have h := R.trapped_capacity_bound (C.addedEdges ℓ) (Finset.Subset.refl _)
  dsimp only at h
  have he : ∀ p ∈ R.eReqs, R.eList p ⊆ C.addedEdges ℓ := by
    intro p hp
    rw [R.eList_eq p hp]
    exact Finset.filter_subset _ _
  rw [Finset.filter_true_of_mem (fun d hd => (R.pList_sub d hd).2),
      Finset.filter_true_of_mem he,
      Finset.filter_true_of_mem (fun u hu => (R.jList_sub u hu).2),
      Finset.filter_true_of_mem (fun x hx => (R.hEdge_mem x hx).2),
      Finset.filter_true_of_mem (fun d hd => (R.gReqs_valid d hd).2),
      Finset.filter_true_of_mem (fun d hd => (R.cSectors_valid d hd).2.2),
      Finset.filter_true_of_mem (fun i hi => (R.dDoubles_valid i hi).2.2.2),
      R.pReqs_card] at h
  have hh : 3 * ((∑ x ∈ M.units, C.fLayer ℓ x) + R.eReqs.card + R.jUnits.card +
      R.hUnits.card + R.gReqs.card + R.cSectors.card) + R.dDoubles.card ≤
      6 * C.sigmaLayer ℓ := by
    unfold TwoLayerCompletion.sigmaLayer
    omega
  have hq := Nat.cast_le (α := ℚ) |>.mpr hh
  push_cast at hq ⊢
  linarith

/-- Include both layers' thirds in the expenditure. -/
private lemma total_budget {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (sys : ∀ ℓ : Fin 2, LayerRequestSystem C ℓ) :
    (∑ i : Fin 2, ((((sys i).eReqs.card + (sys i).jUnits.card + (sys i).hUnits.card +
      (sys i).gReqs.card + (sys i).cSectors.card : ℕ) : ℚ) + ((sys i).dDoubles.card : ℚ) / 3)) ≤
      (C.insertionBudget : ℚ) := by
  rw [Fin.sum_univ_two]
  refine (add_le_add (layer_budget (sys 0)) (layer_budget (sys 1))).trans ?_
  unfold TwoLayerCompletion.insertionBudget TwoLayerCompletion.sigma TwoLayerCompletion.f
  push_cast
  rw [Finset.sum_add_distrib]
  exact le_of_eq (by ring)

/-- **Theorem:
    Simultaneous Undivided Local Hall Placement Across Both Planar Layers.** -/
theorem unified_undivided_hall_placement {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (sys : ∀ ℓ : Fin 2, LayerRequestSystem C ℓ)
    (hCuts : ∀ ℓ : Fin 2, (sys ℓ).RegionCuts) :
    (∀ ℓ : Fin 2, Nonempty (ValidLayerPlacement (sys ℓ))) ∧
    (∑ ℓ : Fin 2,
      ((((sys ℓ).eReqs.card + (sys ℓ).jUnits.card + (sys ℓ).hUnits.card +
        (sys ℓ).gReqs.card + (sys ℓ).cSectors.card : ℕ) : ℚ) +
        ((sys ℓ).dDoubles.card : ℚ) / 3)) ≤
      (C.insertionBudget : ℚ) :=
  ⟨fun ℓ => placement_of_region_cuts (sys ℓ) (hCuts ℓ), total_budget C sys⟩

end EarthMoon
