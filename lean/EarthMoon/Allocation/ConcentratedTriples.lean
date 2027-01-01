import EarthMoon.Local.LeafAndPath
import EarthMoon.Local.DoubleComponents
import EarthMoon.Local.DoubleTriangles
import EarthMoon.Local.ClawAndLowCommonPair
import EarthMoon.Allocation.OppositeTriangles

/-!
# Concentrated Closed Three-Center Owners

Main declarations:
- `EarthMoon.concentrated_triple_load_one_coverage`
- `EarthMoon.concentrated_triple_three_gap_coverage`
- `EarthMoon.concentrated_triple_two_two_one_coverage`
-/

namespace EarthMoon

open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

/-- Unit `x` is a concentrated closed `3`-center owner if `x` is closed with `|N_Y(x) ∩ T| = 3`
    and all three active neighbors lie in the same layer `ℓ`. -/
def IsConcentratedClosedTriple {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M) (x : M.Vert) (ℓ : Fin 2) : Prop :=
  C.IsClosedUnit x ∧
  (M.centers.filter (M.Y.Adj x)).card = 3 ∧
  ∀ z ∈ M.centers.filter (M.Y.Adj x), (C.layerGraph ℓ).Adj x z

namespace Concentrated

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {x : M.Vert} {ℓ : Fin 2}

private lemma memN {α : Type*} [Fintype α] {G : SimpleGraph α} {a b : α} :
    b ∈ NFinset G a ↔ G.Adj a b := mem_neighborFinset _ _ _

private lemma cardN {α : Type*} [Fintype α] (G : SimpleGraph α) (a : α) :
    (NFinset G a).card = deg G a := by
  classical
  rw [NFinset, card_neighborFinset_eq_degree, deg, Nat.card_eq_fintype_card,
    card_neighborSet_eq_degree]

private lemma layers (C : TwoLayerCompletion M) (ℓ : Fin 2) :
    Disjoint (C.layerGraph ℓ) (C.layerGraph (1 - ℓ)) ∧
    C.layerGraph ℓ ⊔ C.layerGraph (1 - ℓ) = M.Y := by
  fin_cases ℓ
  · exact ⟨C.layers_disjoint,C.layers_sup⟩
  · exact ⟨C.layers_disjoint.symm,(sup_comm ..).trans C.layers_sup⟩

private lemma inY {a b : M.Vert} (h : (C.layerGraph ℓ).Adj a b) : M.Y.Adj a b :=
  (show C.layerGraph ℓ ≤ M.Y from (layers C ℓ).2 ▸
    (le_sup_left : C.layerGraph ℓ ≤ C.layerGraph ℓ ⊔ C.layerGraph (1-ℓ))) h

structure Circuit (G : SimpleGraph M.Vert) (S : Finset M.Vert) where
  step : M.Vert → M.Vert
  next : ∀ i ∈ S, step i ∈ S
  edge : ∀ i ∈ S, G.Adj i (step i)
  all : ∀ (P : M.Vert → Prop) (a), a ∈ S → P a →
    (∀ i ∈ S, P i → P (step i)) → ∀ j ∈ S, P j
  size : 3 ≤ S.card
  two : ∀ i ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj i a ∧ G.Adj i b

-- Equality in the face count makes every original outgoing corner wholly original.
lemma closedCircuit (hc : C.IsClosedUnit x) (ℓ : Fin 2) :
    Nonempty (Circuit M.Y (NFinset (C.layerGraph ℓ) x)) ∧
    ∀ i ∈ NFinset (C.layerGraph ℓ) x, deg (C.origLink ℓ x) i = 2 := by
  classical
  let T := C.tri ℓ
  let R : Equiv.Perm T.graph.Dart := T.map.rot.symm
  let S := NFinset (C.layerGraph ℓ) x
  let F := C.facePerm ℓ
  have src (d : T.graph.Dart) : (F d).fst = d.snd := T.map.rot_fst d.symm
  have cube (d : T.graph.Dart) : F (F (F d)) = d := T.facePerm_cubed d
  have rev (d : T.graph.Dart) : R d = (F (F d)).symm :=
    T.map.rot.symm_apply_eq.mpr (cube d).symm
  have rs (d : T.graph.Dart) : (R d).fst = d.fst := by
    rw [rev, Dart.fst_symm, ← src, cube]
  have hf : C.fLayer ℓ x = 0 ∧ 0 < S.card := by
    have h := hc.2.1
    unfold TwoLayerCompletion.f at h
    unfold S
    rw [cardN]
    fin_cases ℓ
    · exact ⟨Nat.eq_zero_of_add_eq_zero_right h,hc.2.2.1⟩
    · exact ⟨Nat.eq_zero_of_add_eq_zero_left h,hc.2.2.2⟩
  let A := univ.filter fun d : T.graph.Dart => d.fst = x ∧ C.IsWhollyOriginalDart ℓ d
  have sub (d) (h : d ∈ A) : d.snd ∈ S := by
    obtain ⟨e,o⟩ := (mem_filter.mp h).2
    exact memN.mpr (e ▸ o.1)
  have inj : Set.InjOn (fun d : T.graph.Dart => d.snd) (A : Set T.graph.Dart) := by
    intro d hd e he eq
    exact Dart.ext _ _ (Prod.ext (((mem_filter.mp hd).2.1).trans
      (mem_filter.mp he).2.1.symm) eq)
  have im : A.image (fun d : T.graph.Dart => d.snd) = S := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr sub)
    rw [card_image_of_injOn inj]
    have h := Nat.sub_eq_zero_iff_le.mp hf.1
    simpa [S, cardN, A, TwoLayerCompletion.whollyOriginalFacesAt, Nat.card_eq_fintype_card,
      Fintype.card_subtype] using h
  have orig (d : T.graph.Dart) (h : d.fst = x) (hd : d.snd ∈ S) :
      C.IsWhollyOriginalDart ℓ d := by
    obtain ⟨e,he,eq⟩ := mem_image.mp (im.symm ▸ hd : d.snd ∈ A.image (fun d : T.graph.Dart => d.snd))
    have : e = d := Dart.ext _ _ (Prod.ext (((mem_filter.mp he).2.1).trans h.symm) eq)
    exact this ▸ (mem_filter.mp he).2.2
  have go (d : T.graph.Dart) (h : d.fst = x) (hd : d.snd ∈ S) :
      (R d).snd ∈ S ∧ M.Y.Adj d.snd (R d).snd := by
    have o := orig d h hd
    have e : (F (F d)).snd = x := (src _).symm.trans ((congrArg (fun d : T.graph.Dart => d.fst) (cube d)).trans h)
    rw [rev]
    change (F (F d)).fst ∈ S ∧ M.Y.Adj d.snd (F (F d)).fst
    refine ⟨memN.mpr (e ▸ (show (C.layerGraph ℓ).Adj (F (F d)).snd (F (F d)).fst from
      o.2.2.symm)),inY (C := C) (ℓ := ℓ) ?_⟩
    rw [src, ← src d]
    exact o.2.1
  let dart (i : M.Vert) (h : i ∈ S) : T.graph.Dart := ⟨(x,i), C.layer_le_tri ℓ (memN.mp h)⟩
  let f := fun i => if h : i ∈ S then (R (dart i h)).snd else i
  have fe (d : T.graph.Dart) (h : d.fst = x) (hd : d.snd ∈ S) :
      f d.snd = (R d).snd := by
    have e : dart d.snd hd = d := Dart.ext _ _ (Prod.ext h.symm rfl)
    simp only [f,dite_eq_left hd,e]
  have step (i) (h : i ∈ S) : f i ∈ S ∧ M.Y.Adj i (f i) := by
    rw [show f i = (R (dart i h)).snd from fe (dart i h) rfl h]
    exact go (dart i h) rfl h
  have walk (P : M.Vert → Prop) (a) (ha : a ∈ S) (pa : P a)
      (p : ∀ i ∈ S, P i → P (f i)) (e : T.graph.Dart) (he : e.fst = x) :
      e.snd ∈ S ∧ P e.snd := by
    obtain ⟨n,hn⟩ := (show R.SameCycle (dart a ha) e from
      Equiv.Perm.sameCycle_inv.mpr (T.map.rot_single_cycle _ _ he.symm)).exists_nat_pow_eq
    have aux (k : ℕ) : ((R ^ k) (dart a ha)).fst = x ∧ ((R ^ k) (dart a ha)).snd ∈ S ∧
        P ((R ^ k) (dart a ha)).snd := by
      induction k with
      | zero => exact ⟨rfl,ha,pa⟩
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, rs, ← fe _ ih.1 ih.2.1]
        exact ⟨ih.1,(step _ ih.2.1).1,p _ ih.2.1 ih.2.2⟩
    exact hn ▸ (aux n).2
  have all (P : M.Vert → Prop) (a) (ha : a ∈ S) (pa : P a)
      (p : ∀ i ∈ S, P i → P (f i)) (j) (hj : j ∈ S) : P j :=
    (walk P a ha pa p (dart j hj) rfl).2
  have size : 3 ≤ S.card := by
    obtain ⟨a,ha⟩ := card_pos.mp hf.2
    have h : NFinset T.graph x ⊆ S := fun i hi =>
      (walk (fun _ => True) a ha trivial (by simp) ⟨(x,i),memN.mp hi⟩ rfl).1
    have := card_le_card h
    rw [cardN] at this
    exact ((exists_sphereTriangulation_completion.1 T).2.2.1 x).trans this
  have pred (i) (hi : i ∈ S) : ∃ j ∈ S, f j = i ∧ j ≠ f i := by
    let e := T.map.rot (dart i hi)
    have hj := (walk (fun _ => True) i hi trivial (by simp) e (T.map.rot_fst _)).1
    have eq : f e.snd = i := by
      rw [fe e (T.map.rot_fst _) hj]
      simp [R,e,dart]
    refine ⟨_,hj,eq,fun h => ?_⟩
    rw [h] at eq
    have hs : S ⊆ {i,f i} := fun {k} hk => all (fun v => v ∈ ({i,f i} : Finset M.Vert)) i hi
      (by simp) (by intro v _ hv; simp at hv; rcases hv with rfl|rfl <;> simp [eq])
      k hk
    have := card_le_card hs
    have := card_insert_le i ({f i} : Finset M.Vert)
    rw [card_singleton] at this
    omega
  have fi (i j) (hi : i ∈ S) (hj : j ∈ S) (h : f i = f j) : i = j := by
    rw [show f i = _ from fe (dart i hi) rfl hi,show f j = _ from fe (dart j hj) rfl hj] at h
    exact congrArg (fun d : T.graph.Dart => d.snd) (R.injective (Dart.ext _ _ (Prod.ext
      ((rs (dart i hi)).trans (rs (dart j hj)).symm) h)))
  constructor
  · refine ⟨f,fun i hi => (step i hi).1,fun i hi => (step i hi).2,all,size,?_⟩
    intro i hi
    obtain ⟨j,hj,e,n⟩ := pred i hi
    exact ⟨j,hj,f i,(step i hi).1,n,e ▸ (step j hj).2.symm,(step i hi).2⟩
  intro i hi
  obtain ⟨j,hj,e,n⟩ := pred i hi
  have link (v) (hv : v ∈ S) : (C.origLink ℓ x).Adj v (f v) := by
    refine ⟨(step v hv).2.ne,Or.inl ⟨dart v hv,rfl,orig _ rfl hv,rfl,?_⟩⟩
    rw [show f v = _ from fe (dart v hv) rfl hv,rev]; rfl
  have hs : NFinset (C.origLink ℓ x) i = {j,f i} := by
    ext w
    rw [memN,mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,(⟨d,hd,o,rfl,rfl⟩|⟨d,hd,o,rfl,rfl⟩)⟩
      · right; rw [fe _ hd hi,rev]; rfl
      · have hw : d.snd ∈ S := memN.mpr (hd ▸ o.1)
        left; apply fi _ _ hw hj
        rw [e,fe _ hd hw,rev]; rfl
    · rintro (rfl|rfl)
      · exact e ▸ (link _ hj).symm
      · exact link i hi
  rw [← cardN,hs,card_pair n]

private lemma notPath {S : Finset M.Vert} (c : Circuit M.Y S)
    (L : List M.Vert) (h : IsInducedPath M.Y L) (sub : ∀ v ∈ S, v ∈ L) : False := by
  classical
  have idx (v) (hv : v ∈ S) := List.mem_iff_get.mp (sub v hv)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by have := c.size; omega)
  obtain ⟨k,hk⟩ := idx v hv
  obtain ⟨i,hi,hm⟩ := exists_min_image (univ.filter fun j => L.get j ∈ S) Fin.val
    ⟨k,mem_filter.mpr ⟨mem_univ _,hk.symm ▸ hv⟩⟩
  obtain ⟨a,ha,b,hb,n,e,f⟩ := c.two _ (mem_filter.mp hi).2
  obtain ⟨j,rfl⟩ := idx a ha
  obtain ⟨l,rfl⟩ := idx b hb
  have := hm j (mem_filter.mpr ⟨mem_univ _,ha⟩)
  have := hm l (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have := (h.2 i j).mp e
  have := (h.2 i l).mp f
  exact n (congrArg _ (Fin.ext (by omega)))

noncomputable abbrev centersAt (M : LoadedMinFailure D) (x : M.Vert) :=
  M.centers.filter (M.Y.Adj x)

private lemma ctr {u : M.Vert} :
    u ∈ centersAt M x ↔ M.IsCenterVert u ∧ M.Y.Adj x u := by
  simp [centersAt,LoadedMinFailure.centers]

private lemma dbl (hx : M.IsIsolatedUnit x) {u : M.Vert} (e : M.Y.Adj x u)
    (h : u ∉ centersAt M x) : M.IsDoubleVert u := by
  have hn : ¬ M.IsCenterVert u := fun g => h (ctr.mpr ⟨g,e⟩)
  have hu : ¬ M.IsUnitVert u := fun g => hx.2 u g e
  have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 u).1
  unfold LoadedMinFailure.IsCenterVert at hn
  unfold LoadedMinFailure.IsUnitVert at hu
  unfold LoadedMinFailure.IsDoubleVert
  omega

lemma opposite_of_centers (hc : C.IsClosedUnit x) (hx : M.IsIsolatedUnit x)
    (all : ∀ z ∈ M.centers.filter (M.Y.Adj x), (C.layerGraph ℓ).Adj x z) :
    ∃ K, IsFullDoubleTriangleLink C x (1-ℓ) K := by
  classical
  let S := NFinset (C.layerGraph (1-ℓ)) x
  obtain ⟨⟨c⟩,deg2⟩ := closedCircuit hc (1-ℓ)
  let X : Set M.Vert := {w | M.IsDoubleVert w ∧ M.Y.Adj x w}
  have sub (v) (hv : v ∈ S) : v ∈ X := by
    have e := memN.mp hv
    exact ⟨dbl hx (inY e) (fun g =>
      SimpleGraph.disjoint_left.mp (layers C ℓ).1 _ _ (all v g) e),inY e⟩
  have hl : 3 ≤ S.card := c.size
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  let G := M.Y.induce X
  let B := G.connectedComponentMk ⟨a,sub a ha⟩
  let U := univ.filter fun w => ∃ hw : w ∈ X, G.connectedComponentMk ⟨w,hw⟩ = B
  have su : S ⊆ U := by
    intro j hj
    refine c.all (fun w => w ∈ U) a ha
      (mem_filter.mpr ⟨mem_univ _,sub a ha,rfl⟩) ?_ j hj
    intro i hi hu
    obtain ⟨g,hg⟩ := (mem_filter.mp hu).2
    have e : G.Adj ⟨i,g⟩ ⟨c.step i,sub _ (c.next i hi)⟩ := c.edge i hi
    exact mem_filter.mpr ⟨mem_univ _,sub _ (c.next i hi),(ConnectedComponent.connectedComponentMk_eq_of_adj e).symm.trans hg⟩
  rcases (unit_double_neighbors_small_components M).2 x hx.1 B with
    hcl | ⟨b,d,e,eq,hp⟩ | ⟨b,d,e,f,eq,hp⟩
  · exact ⟨S,le_antisymm ((card_le_card su).trans hcl.1) hl,fun _ => memN.symm,
      fun v hv => ⟨(sub v hv).1,deg2 v hv⟩,fun _ hv _ hw => hcl.2 (su hv) (su hw)⟩
  · change U = _ at eq
    rw [eq] at su
    exact (notPath c _ hp (fun v hv => by simpa using su hv)).elim
  · change U = _ at eq
    rw [eq] at su
    exact (notPath c _ hp (fun v hv => by simpa using su hv)).elim

lemma opposite (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x) :
    ∃ K, IsFullDoubleTriangleLink C x (1-ℓ) K :=
  opposite_of_centers h.1 hx h.2.2

noncomputable abbrev spokes (C : TwoLayerCompletion M) (x : M.Vert) (ℓ : Fin 2) :=
  NFinset (C.layerGraph ℓ) x

def Clear (C : TwoLayerCompletion M) (x : M.Vert) (ℓ : Fin 2) :=
  ∀ w ∈ M.doubles, M.Y.Adj x w → (C.layerGraph ℓ).Adj x w →
    M.Y.IsClique { u : M.Vert | M.Y.Adj x u ∧ M.Y.Adj w u }

structure Arc (c : Circuit M.Y (spokes C x ℓ)) (r z : M.Vert)
    (A : Finset M.Vert) : Prop where
  left : r ∈ centersAt M x
  right : z ∈ centersAt M x
  edge : M.Y.Adj r z
  inside : ∀ w ∈ A, M.IsDoubleVert w ∧ (C.layerGraph ℓ).Adj x w
  clique : M.Y.IsClique (A : Set M.Vert)
  flank : ∀ w ∈ A, M.Y.Adj r w ∧ M.Y.Adj z w
  step : ∀ i ∈ insert r A, c.step i ∈ insert z A

private lemma notCtr {w : M.Vert} (dw : M.IsDoubleVert w) : w ∉ centersAt M x := by
  intro hw
  have h : 3 ≤ M.demand w := (ctr.mp hw).1
  unfold LoadedMinFailure.IsDoubleVert at dw
  omega

private lemma arcExists (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x)
    (clear : Clear C x ℓ) (c : Circuit M.Y (spokes C x ℓ))
    {r : M.Vert} (hr : r ∈ centersAt M x) : ∃ z A, Arc c r z A := by
  classical
  let S := spokes C x ℓ
  have rs : r ∈ S := memN.mpr (h.2.2 _ hr)
  have hc : (centersAt M x).card = 3 := h.2.1
  obtain ⟨t,ht,nt⟩ := exists_mem_ne (show 1 < (centersAt M x).card by omega) r
  let P := fun v => ∃ A : Finset M.Vert,
    (∀ w ∈ A, M.IsDoubleVert w ∧ (C.layerGraph ℓ).Adj x w) ∧
    M.Y.IsClique (↑(insert r A : Finset M.Vert) : Set M.Vert) ∧
    (∀ w ∈ insert r A, M.Y.Adj w v) ∧
    (∀ i ∈ insert r A, c.step i ∈ insert v A)
  have first : P (c.step r) := by
    refine ⟨∅,by simp,by simp,?_,?_⟩
    · simpa using c.edge _ rs
    · simp
  have done (v) (hv : v ∈ centersAt M x) (pv : P v) : ∃ z A, Arc c r z A := by
    obtain ⟨A,da,cl,e,g⟩ := pv
    refine ⟨v,A,hr,hv,e r (mem_insert_self ..),da,
      fun _ hi _ hj => cl (mem_insert_of_mem hi) (mem_insert_of_mem hj),?_,g⟩
    intro w hw
    exact ⟨cl (mem_insert_self ..) (mem_insert_of_mem hw)
      (fun eq => notCtr (da w hw).1 (eq ▸ hr)),(e _ (mem_insert_of_mem hw)).symm⟩
  by_contra no
  apply no
  apply done _ ht
  refine c.all P _ (c.next _ rs) first ?_ t (memN.mpr (h.2.2 _ ht))
  intro v hv pv
  have nv : v ∉ centersAt M x := fun a => no (done _ a pv)
  obtain ⟨A,da,cl,e,g⟩ := pv
  have dv := dbl hx (inY (memN.mp hv)) nv
  have hvA : v ∉ A := fun a => (e _ (mem_insert_of_mem a)).ne rfl
  have step (i) (hi : i ∈ insert r (insert v A)) :
      c.step i ∈ insert (c.step v) (insert v A) := by
    rw [insert_comm] at hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (g _ hi)
  have out : c.step v ∉ insert r (insert v A) := by
    intro hs
    have ht' := c.all (fun w => w ∈ insert r (insert v A)) r rs (mem_insert_self ..)
      (fun i _ hi => (mem_insert.mp (step _ hi)).elim (fun eq => eq.symm ▸ hs)
        (fun hi => mem_insert_of_mem hi)) t (memN.mpr (h.2.2 _ ht))
    rcases mem_insert.mp ((mem_insert.mp ht').resolve_left nt) with eq|a
    · exact nv (eq ▸ ht)
    · exact notCtr (da t a).1 ht
  refine ⟨insert v A,?_,?_,?_,step⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨dv,memN.mp hv⟩
    · exact da w hw
  · rw [insert_comm,coe_insert]
    exact cl.insert (fun w hw _ => (e w hw).symm)
  · intro w hw
    have ne : w ≠ c.step v := fun eq => out (eq ▸ hw)
    rw [insert_comm] at hw
    rcases mem_insert.mp hw with rfl|hw
    · exact c.edge _ hv
    have ew : M.Y.Adj x w := (mem_insert.mp hw).elim
      (fun eq => eq.symm ▸ (ctr.mp hr).2) (fun hw => inY (da w hw).2)
    exact clear v (mem_filter.mpr ⟨mem_univ _,dv⟩) (inY (memN.mp hv)) (memN.mp hv)
      ⟨ew,(e w hw).symm⟩ ⟨inY (memN.mp (c.next _ hv)),c.edge _ hv⟩ ne

private lemma arcs (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x)
    (clear : Clear C x ℓ) (c : Circuit M.Y (spokes C x ℓ)) :
    ∃ r z t A B D, centersAt M x = {r,z,t} ∧ Arc c r z A ∧ Arc c z t B ∧ Arc c t r D ∧
      spokes C x ℓ ⊆ centersAt M x ∪ (A ∪ B ∪ D) := by
  classical
  have hc : (centersAt M x).card = 3 := h.2.1
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (centersAt M x).card by omega)
  obtain ⟨z,A,a⟩ := arcExists h hx clear c hr
  obtain ⟨t,B,b⟩ := arcExists h hx clear c a.right
  have noBack {i j P Q} (p : Arc c i j P) (q : Arc c j i Q) : False := by
    have sub : centersAt M x ⊆ {i,j} := by
      intro w hw
      have hw' := c.all (fun v => v ∈ insert i P ∨ v ∈ insert j Q) i
        (memN.mpr (h.2.2 _ p.left)) (.inl (mem_insert_self ..)) (by
          intro v _ hv
          simp only [mem_insert] at *
          rcases hv with hv|hv
          · have := mem_insert.mp (p.step v (mem_insert.mpr hv)); tauto
          · have := mem_insert.mp (q.step v (mem_insert.mpr hv)); tauto)
        w (memN.mpr (h.2.2 _ hw))
      simp only [mem_insert,mem_singleton] at hw' ⊢
      rcases hw' with (e|hp)|(e|hq)
      · exact .inl e
      · exact (notCtr (p.inside _ hp).1 hw).elim
      · exact .inr e
      · exact (notCtr (q.inside _ hq).1 hw).elim
    have := card_le_card sub
    rw [card_pair p.edge.ne] at this
    omega
  have rt : r ≠ t := fun e => noBack a (e.symm ▸ b)
  have eq : centersAt M x = {r,z,t} := by
    symm
    exact eq_of_subset_of_card_le
      (by simp [insert_subset_iff,hr,a.right,b.right])
      (by simp [hc,a.edge.ne,rt,b.edge.ne])
  obtain ⟨u,E,d⟩ := arcExists h hx clear c b.right
  have hu := d.right
  rw [eq] at hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with hru|hzu|htu
  · subst u
    refine ⟨r,z,t,A,B,E,eq,a,b,d,?_⟩
    intro w hw
    apply c.all (fun v => v ∈ centersAt M x ∪ (A ∪ B ∪ E)) r
      (memN.mpr (h.2.2 _ hr)) (mem_union_left _ hr) _ w hw
    intro i _ hi
    rw [eq] at hi ⊢
    simp only [mem_union,mem_insert,mem_singleton] at hi ⊢
    have h1 := a.step i
    have h2 := b.step i
    have h3 := d.step i
    simp only [mem_insert] at h1 h2 h3
    rcases hi with (hr|hz|ht)|((ha|hb)|hd)
    · exact (h1 (.inl hr)).elim (fun e => .inl (.inr (.inl e))) (fun e => .inr (.inl (.inl e)))
    · exact (h2 (.inl hz)).elim (fun e => .inl (.inr (.inr e))) (fun e => .inr (.inl (.inr e)))
    · exact (h3 (.inl ht)).elim (fun e => .inl (.inl e)) (fun e => .inr (.inr e))
    · exact (h1 (.inr ha)).elim (fun e => .inl (.inr (.inl e))) (fun e => .inr (.inl (.inl e)))
    · exact (h2 (.inr hb)).elim (fun e => .inl (.inr (.inr e))) (fun e => .inr (.inl (.inr e)))
    · exact (h3 (.inr hd)).elim (fun e => .inl (.inl e)) (fun e => .inr (.inr e))
  · subst u; exact (noBack b d).elim
  · exact (d.edge.ne htu.symm).elim

private lemma centerClique (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x)
    (clear : Clear C x ℓ) : M.Y.IsClique (centersAt M x : Set M.Vert) := by
  obtain ⟨c⟩ := (closedCircuit h.1 ℓ).1
  obtain ⟨r,z,t,_,_,_,eq,a,b,d,_⟩ := arcs h hx clear c
  rw [eq]
  simp [coe_insert,isClique_insert,a.edge,b.edge,d.edge.symm]

private lemma spokeSize (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x)
    (h0 : M.load x = 0) : (spokes C x ℓ).card = 8 := by
  classical
  obtain ⟨K,hk⟩ := opposite h hx
  have eq : NFinset M.Y x = spokes C x ℓ ∪ K := by
    ext v
    rw [mem_union, ← hk.2.1, memN, memN]
    exact (congrArg (fun G : SimpleGraph M.Vert => G.Adj x v) (layers C ℓ).2.symm).to_iff
  have dis : Disjoint (spokes C x ℓ) K := Finset.disjoint_left.mpr fun v hv hv' =>
    SimpleGraph.disjoint_left.mp (layers C ℓ).1 _ _ (memN.mp hv) ((hk.2.1 v).mpr hv')
  have hu := hx.1
  unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hu
  rw [← cardN, eq, card_union_of_disjoint dis,hk.1,h0] at hu
  omega

-- With two surviving common doubles the small-set alternative leaves no room
-- for a second unit. The exceptional alternative already gives unit degree one.
lemma lowPair (hx : M.IsIsolatedUnit x) {z r s : M.Vert}
    (hz : M.IsLowCenter z) (xz : M.Y.Adj x z)
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (zr : M.Y.Adj z r) (zs : M.Y.Adj z s)
    (ne : r ≠ s) (miss : ¬ M.Y.Adj r s)
    (U : Finset M.Vert) (size : 2 ≤ U.card)
    (good : ∀ w ∈ U, w ≠ r ∧ w ≠ s ∧ M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w) :
    M.unitDeg z = 1 := by
  classical
  let B := univ.filter fun w : M.Vert =>
    w ∉ ({r,s,x} : Finset M.Vert) ∧
    ((M.IsUnitVert w ∧ M.Y.Adj z w) ∨ (M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w))
  have h := ((attached_leaf_zero_charge_and_low_common_pair M).2 x z r s hx.1 hz xz
    (fun g => hx.2 r g xr) (fun g => hx.2 s g xs) ne miss xr xs zr zs).2
  rcases h with small|large
  · change B.card ≤ 2 at small
    have sub : U ⊆ B := by
      intro w hw
      obtain ⟨a,b,d,e,f⟩ := good _ hw
      exact mem_filter.mpr ⟨mem_univ _,by simp [a,b,f.ne'],.inr ⟨d,e,f⟩⟩
    have eq := eq_of_subset_of_card_le sub (small.trans size)
    unfold LoadedMinFailure.unitDeg
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext y
    simp only [mem_inter,memN,LoadedMinFailure.units,mem_filter,mem_univ,true_and,mem_singleton]
    refine ⟨fun ⟨zy,dy⟩ => ?_,by rintro rfl; exact ⟨xz.symm,hx.1⟩⟩
    by_contra yn
    have yr : y ≠ r := fun e => hx.2 y dy (e.symm ▸ xr)
    have ys : y ≠ s := fun e => hx.2 y dy (e.symm ▸ xs)
    have yb : y ∈ B := mem_filter.mpr ⟨mem_univ _,by simp [yr,ys,yn],.inl ⟨dy,zy⟩⟩
    have d : M.demand y = 2 := (good y (eq.symm ▸ yb)).2.2.1
    unfold LoadedMinFailure.IsUnitVert at dy
    omega
  · exact large.2.1

lemma fourCommon (hx : M.IsIsolatedUnit x) {z : M.Vert} (hz : M.IsLowCenter z)
    (xz : M.Y.Adj x z) (U : Finset M.Vert) (n : 4 ≤ U.card)
    (good : ∀ w ∈ U, M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w) :
    M.unitDeg z = 1 := by
  classical
  have no : ¬ M.Y.IsClique (U : Set M.Vert) := by
    intro cl
    have := unit_double_neighbors_clique_le_three M x hx.1 U
      (fun w hw => ⟨(good w hw).1,(good w hw).2.2⟩) cl
    omega
  unfold SimpleGraph.IsClique Set.Pairwise at no
  push Not at no
  obtain ⟨r,hr,s,hs,ne,miss⟩ := no
  refine lowPair hx hz xz (good r hr).2.2 (good s hs).2.2 (good r hr).2.1 (good s hs).2.1
    ne miss ((U.erase r).erase s) ?_ ?_
  · rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hs⟩),card_erase_of_mem hr]
    omega
  · intro w hw
    obtain ⟨b,hb⟩ := mem_erase.mp hw
    obtain ⟨a,ha⟩ := mem_erase.mp hb
    exact ⟨a,b,good _ ha⟩

def ShortGaps (C : TwoLayerCompletion M) (x : M.Vert) (ℓ : Fin 2) :=
  ¬ ∃ A : Finset M.Vert, A.card = 3 ∧
    (∀ w ∈ A, M.IsDoubleVert w ∧ (C.layerGraph ℓ).Adj x w) ∧ M.Y.IsClique (A : Set M.Vert)

private lemma shortBound (no : ShortGaps C x ℓ) (A : Finset M.Vert)
    (ha : ∀ w ∈ A, M.IsDoubleVert w ∧ (C.layerGraph ℓ).Adj x w)
    (cl : M.Y.IsClique (A : Set M.Vert)) : A.card ≤ 2 := by
  by_contra! n
  obtain ⟨U,sub,h⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ A.card by omega)
  exact no ⟨U,h,fun w hw => ha w (sub hw),fun _ hi _ hj => cl (sub hi) (sub hj)⟩

lemma pairSeparate (no : ShortGaps C x ℓ) (clear : Clear C x ℓ)
    {A : Finset M.Vert} (ha : A.card = 2)
    (da : ∀ w ∈ A, M.IsDoubleVert w ∧ (C.layerGraph ℓ).Adj x w)
    (cl : M.Y.IsClique (A : Set M.Vert))
    {v : M.Vert} (dv : M.IsDoubleVert v ∧ (C.layerGraph ℓ).Adj x v)
    (nv : v ∉ A) {a : M.Vert} (ia : a ∈ A) : ¬ M.Y.Adj a v := by
  classical
  intro av
  have e := da _ ia
  apply no
  refine ⟨insert v A,by rw [card_insert_of_notMem nv,ha],?_,?_⟩
  · intro w hw
    exact (mem_insert.mp hw).elim (fun h => h.symm ▸ dv) (da w)
  · rw [coe_insert]
    apply cl.insert
    intro b hb ne
    by_cases eq : a = b
    · exact eq ▸ av.symm
    exact clear _ (mem_filter.mpr ⟨mem_univ _,e.1⟩) (inY e.2) e.2
      ⟨inY dv.2,av⟩ ⟨inY (da _ hb).2,cl ia hb eq⟩ ne

lemma twoArcs (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x)
    (h0 : M.load x = 0) (clear : Clear C x ℓ) (no : ShortGaps C x ℓ)
    (c : Circuit M.Y (spokes C x ℓ)) :
    ∃ r z t A B, centersAt M x = {r,z,t} ∧ Arc c r z A ∧ Arc c z t B ∧
      A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
      ∃ d, d ∉ A ∧ d ∉ B ∧ M.IsDoubleVert d ∧ (C.layerGraph ℓ).Adj x d ∧
        M.Y.Adj t d ∧ M.Y.Adj r d := by
  classical
  obtain ⟨r,z,t,A,B,E,eq,a,b,d,sub⟩ := arcs h hx clear c
  have na := shortBound no A a.inside a.clique
  have nb := shortBound no B b.inside b.clique
  have nd := shortBound no E d.inside d.clique
  have size : 5 ≤ (A ∪ B ∪ E).card := by
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [spokeSize h hx h0,show (centersAt M x).card = 3 from h.2.1] at this
    omega
  have sep {i j k P Q} (p : Arc c i j P) (q : Arc c j k Q)
      (np : P.card = 2) (nq : Q.card = 2) (n : 3 ≤ (P ∪ Q).card) : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun w hp hq => ?_
    have eq : Q ⊆ P := by
      intro v hv
      by_contra hn
      exact pairSeparate no clear np p.inside p.clique (q.inside v hv) hn hp
        (q.clique hq hv (fun e => hn (e ▸ hp)))
    rw [union_eq_left.mpr eq,np] at n
    omega
  have ab : 3 ≤ (A ∪ B).card := by have := card_union_le (A ∪ B) E; omega
  have bc : 3 ≤ (B ∪ E).card := by
    rw [union_assoc,union_comm A] at size
    have := card_union_le (B ∪ E) A
    omega
  have ca : 3 ≤ (E ∪ A).card := by
    rw [union_comm,← union_assoc] at size
    have := card_union_le (E ∪ A) B
    omega
  have := card_union_le (A ∪ B) E
  have := card_union_le A B
  have extra {i j} {P Q T : Finset M.Vert} (l : Arc c i j T) (n : 5 ≤ (P ∪ Q ∪ T).card)
      (u : P.card = 2) (v : Q.card = 2) :
      ∃ d, d ∉ P ∧ d ∉ Q ∧ M.IsDoubleVert d ∧ (C.layerGraph ℓ).Adj x d ∧
        M.Y.Adj i d ∧ M.Y.Adj j d := by
    have : ¬T ⊆ P ∪ Q := by
      intro k
      rw [union_eq_left.mpr k] at n
      have := card_union_le P Q
      omega
    obtain ⟨w,hw,g⟩ := not_subset.mp this
    simp at g
    exact ⟨_,g.1,g.2,(l.inside _ hw).1,(l.inside _ hw).2,l.flank _ hw⟩
  by_cases aa : A.card = 2
  · by_cases bb : B.card = 2
    · exact ⟨r,z,t,A,B,eq,a,b,aa,bb,sep a b aa bb ab,extra d size aa bb⟩
    have ee : E.card = 2 := by omega
    exact ⟨t,r,z,E,A,by rw [eq]; ext; simp; tauto,d,a,ee,aa,sep d a ee aa ca,extra b (by rwa [union_comm,← union_assoc] at size) ee aa⟩
  have bb : B.card = 2 := by omega
  have ee : E.card = 2 := by omega
  exact ⟨z,t,r,B,E,by rw [eq]; ext; simp; tauto,b,d,bb,ee,sep b d bb ee bc,extra a (by rwa [union_assoc,union_comm A] at size) bb ee⟩

private lemma outsideGap (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x)
    (h0 : M.load x = 0) (A : Finset M.Vert) (ha : A.card = 3) :
    ∃ i j : M.Vert, i ∉ A ∧ j ∉ A ∧ i ≠ j ∧
      M.Y.Adj x i ∧ M.Y.Adj x j ∧ ¬ M.Y.Adj i j := by
  classical
  let U := NFinset M.Y x \ (centersAt M x ∪ A)
  have sub (w) (hw : w ∈ U) : M.IsDoubleVert w ∧ M.Y.Adj x w := by
    obtain ⟨e,hn⟩ := mem_sdiff.mp hw
    exact ⟨dbl hx (memN.mp e) (fun a => hn (mem_union_left _ a)),memN.mp e⟩
  have no : ¬ M.Y.IsClique (U : Set M.Vert) := by
    intro hc
    have hu := hx.1
    unfold LoadedMinFailure.IsUnitVert LoadedMinFailure.demand at hu
    have := unit_double_neighbors_clique_le_three M x hx.1 U sub hc
    have b : (NFinset M.Y x).card ≤ U.card + (centersAt M x ∪ A).card :=
      card_le_card_sdiff_add_card
    rw [cardN] at b
    have c := card_union_le (centersAt M x) A
    rw [ha,show (centersAt M x).card = 3 from h.2.1] at c
    omega
  unfold SimpleGraph.IsClique Set.Pairwise at no
  push Not at no
  obtain ⟨i,hi,j,hj,ne,miss⟩ := no
  exact ⟨i,j,fun e => (mem_sdiff.mp hi).2 (mem_union_right _ e),
    fun e => (mem_sdiff.mp hj).2 (mem_union_right _ e),ne,(sub i hi).2,(sub j hj).2,miss⟩

private lemma degreeTwo (h : IsConcentratedClosedTriple C x ℓ)
    (cl : M.Y.IsClique (centersAt M x : Set M.Vert))
    {z : M.Vert} (iz : z ∈ centersAt M x) : 2 ≤ M.centerDeg z := by
  classical
  have sub : (centersAt M x).erase z ⊆ NFinset M.Y z ∩ M.centers := by
    intro w hw
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    exact mem_inter.mpr ⟨memN.mpr (cl iz hw ne.symm),(mem_filter.mp hw).1⟩
  have b := card_le_card sub
  rw [card_erase_of_mem iz,show (centersAt M x).card = 3 from h.2.1] at b
  exact b

-- In the universal case the paper chooses the endpoints of another gap.
-- Each chosen center then has a common double outside A.
private def Eligible (M : LoadedMinFailure D) (x : M.Vert) (A : Finset M.Vert)
    (z : M.Vert) : Prop :=
  (¬ ∀ r ∈ centersAt M x, ∀ w ∈ A, M.Y.Adj r w) ∨
    ∃ w, M.IsDoubleVert w ∧ M.Y.Adj x w ∧ M.Y.Adj z w ∧ w ∉ A

private lemma lowTriangle (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x)
    (clear : Clear C x ℓ)
    (A : Finset M.Vert) (ha : A.card = 3)
    (da : ∀ w ∈ A, M.IsDoubleVert w ∧ (C.layerGraph ℓ).Adj x w)
    {z : M.Vert} (iz : z ∈ centersAt M x)
    (za : ∀ w ∈ A, M.Y.Adj z w) (hz : M.IsLowCenter z)
    (eligible : Eligible M x A z) : M.unitDeg z = 1 := by
  classical
  have xz := (ctr.mp iz).2
  by_cases all : ∀ r ∈ centersAt M x, ∀ w ∈ A, M.Y.Adj r w
  · obtain ⟨w,dw,xw,zw,nw⟩ := eligible.resolve_left (not_not.mpr all)
    apply fourCommon hx hz xz (insert w A) (by rw [card_insert_of_notMem nw,ha])
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨dw,zw,xw⟩
    · exact ⟨(da i hi).1,za i hi,inY (da i hi).2⟩
  push Not at all
  obtain ⟨r,ir,w,hw,miss⟩ := all
  have zr := centerClique h hx clear iz ir (fun e => miss (e ▸ za w hw))
  refine lowPair hx hz xz (ctr.mp ir).2 (inY (da _ hw).2) zr (za w hw)
    (fun e => notCtr (da _ hw).1 (e ▸ ir)) miss (A.erase w)
    (by rw [card_erase_of_mem hw,ha]) ?_
  intro i hi
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  exact ⟨fun e => notCtr (da _ hi).1 (e.symm ▸ ir),ne,(da i hi).1,za _ hi,inY (da _ hi).2⟩

-- Every spoke that is not a center lies on an arc between two distinct centers.
private lemma ends (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x)
    (clear : Clear C x ℓ) {w : M.Vert} (dw : M.IsDoubleVert w)
    (xw : (C.layerGraph ℓ).Adj x w) :
    ∃ r ∈ centersAt M x, ∃ t ∈ centersAt M x, r ≠ t ∧ M.Y.Adj r w ∧ M.Y.Adj t w := by
  obtain ⟨c⟩ := (closedCircuit h.1 ℓ).1
  obtain ⟨r,z,t,A,B,E,_,a,b,d,sub⟩ := arcs h hx clear c
  have hw := (mem_union.mp (sub (memN.mpr xw))).resolve_left (notCtr dw)
  simp only [mem_union] at hw
  rcases hw with (ha|hb)|hd
  · exact ⟨_,a.left,_,a.right,a.edge.ne,a.flank _ ha⟩
  · exact ⟨_,b.left,_,b.right,b.edge.ne,b.flank _ hb⟩
  · exact ⟨_,d.left,_,d.right,d.edge.ne,d.flank _ hd⟩


/-- Every double on the center cycle meets the two distinct centers bounding its gap. -/
lemma gap_endpoints (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x)
    (clear : ∀ w ∈ M.doubles, M.Y.Adj x w → (C.layerGraph ℓ).Adj x w →
      M.Y.IsClique { u : M.Vert | M.Y.Adj x u ∧ M.Y.Adj w u })
    {w : M.Vert} (dw : M.IsDoubleVert w) (xw : (C.layerGraph ℓ).Adj x w) :
    ∃ r ∈ M.centers.filter (M.Y.Adj x), ∃ t ∈ M.centers.filter (M.Y.Adj x),
      r ≠ t ∧ M.Y.Adj r w ∧ M.Y.Adj t w :=
  ends h hx clear dw xw

end

/-! ### The remaining low center

When the three doubles see every center, the paper selects the endpoints of
another gap. The theorem here quantifies over the third center too. Suppose
that center `z` has another unit neighbor `y`. Exclusivity makes `y` miss
the triangle `{a,b,c}`.

* Merge `a` and a double from another gap, suppressing at `x` and the two
  endpoints of that gap. The resulting excess is at most 16. The edge
  `bc` now consists of units, `z` is a double and `y` remains a unit.
* Minimize the restriction containing these four vertices. Releasing either
  endpoint releases all four. The deletion and merger tests force a clique
  of at least six exterior neighbors at one endpoint.
* A partial contact with the triangle would allow a further deletion using
  the opposite link. The resulting potential bound contradicts the residual
  unit-edge bounds. Thus the exterior clique is complete to the triangle,
  giving a forbidden clique of order at least nine.

The restriction and deletion arguments below adapt the private helpers in
`CrowdedLowAndFourPath`, `LeafAndPath` and `DoubleComponents`.
-/
namespace TriangleReduction

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma bipY : IsBiplanar M.Y :=
  isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.1 D _ M.isBiplanar_D

private lemma cliqueBound (S : Finset M.Vert) (h : M.Y.IsClique (S : Set M.Vert)) :
    S.card ≤ 8 :=
  not_isBiplanar_completeGraph_nine.2.2 M.Y (bipY M) S h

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

private lemma fail_of_int (a : A → ℤ) (b : A → ℕ)
    (he : ∀ u, a u = (b u : ℤ)) (hf : GraphCapFailsInt G a) : GraphCapFails G b := by
  intro ω t ht
  rcases hf ω with ⟨u,hu⟩|h
  · rw [he] at hu
    omega
  · exact h t fun u => by rw [he]; exact_mod_cast ht u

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
  have h := ((master_charged_restriction_floor M).2 R).2.1 W
  rw [hp,hc] at h
  exact ⟨h.2.1,h.2.2.1⟩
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
private structure Patch (S : Finset M.Vert) (q : M.Vert → ℕ) (d : M.Vert → ℤ) : Prop where
  small : S.card < M.verts.card
  cap : ∀ v ∈ S, q v ≤ 10
  bound : ∀ v ∈ S, d v ≤ (deg D v.val : ℤ) - 10
  pos : ∀ v ∈ S, 1 ≤ d v
  eq : ∀ v ∈ S, dem M S q v = d v
  np : NoPay M S d

-- Retain the entire nonpaying restriction so that later arguments can use
-- both the positive demands and the induced subgraph on its vertices.
private lemma minimalFailure (S : Finset M.Vert) (q : M.Vert → ℕ)
    (hs : S.card < M.verts.card) (hq : ∀ v ∈ S, q v ≤ 10)
    (hd : ∀ v ∈ S, dem M S q v ≤ (deg D v.val : ℤ) - 10) (hf : failsOn M S q) :
    ∃ Z ⊆ S, Z.Nonempty ∧ Patch M Z q (dem M Z q) := by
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
    have := (hq v.val (hz' v.property))
    unfold a
    omega
  rw [he] at ht
  let R : ProperChargedRestriction M := {
    fVerts := Z
    proper := lt_of_le_of_lt (card_le_card hz') hs
    charge := fun v => q v.val
    charge_le_ten := fun v => (hq v.val (hz' v.property))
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
  refine ⟨Z,hz',hn,R.proper,fun v hv => hq v (hz' hv),fun v hv =>
    le_trans (demMono M q hz' v) (hd v (hz' hv)),?_,fun _ _ => rfl,?_⟩
  · intro v hv
    rw [← demDegree M q Z ⟨v,hv⟩]
    exact R.pos_demands ⟨v,hv⟩
  · unfold NoPay
    erw [show (fun v : ↥Z => dem M Z q v.val) =
      (fun v => (deg (subG M Z) v : ℤ) + q v.val - 10) from
      funext fun v => (demDegree M q Z v).symm]
    exact R.nonpaying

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

-- With the stronger charge ceiling a minimal failure has at least three
-- vertices, so the potential floor applies to the whole subset.
private lemma witness (M : LoadedMinFailure D) (S : Finset M.Vert) (q : M.Vert → ℕ)
    (hs : S.card < M.verts.card) (hq : ∀ v ∈ S, q v ≤ 10 ∧ (1 ≤ dem M S q v → q v ≤ 9))
    (hd : ∀ v ∈ S, dem M S q v ≤ (deg D v.val : ℤ) - 10) (hf : failsOn M S q) :
    ∃ Z ⊆ S, 3 ≤ Z.card ∧ 12 ≤ over M q Z ∧ (∀ v ∈ Z, 1 ≤ dem M Z q v) ∧ Patch M Z q (dem M Z q) := by
  obtain ⟨Z,hz',⟨u,hu⟩,p⟩ := minimalFailure M S q hs (fun v hv => (hq v hv).1) hd hf
  have hp := p.pos u hu
  have hc : 3 ≤ Z.card := by
    have he : neigh M Z u ⊆ Z.erase u := by
      intro v hv
      exact mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
    have hh := card_le_card he
    rw [card_erase_of_mem hu] at hh
    have := (hq u (hz' hu)).2 (hp.trans (demMono M q hz' u))
    change 1 ≤ dem M Z q u at hp
    unfold dem at hp
    omega
  refine ⟨Z,hz',hc,?_,p.pos,p⟩
  rw [← potFull]
  exact (p.floor Z Subset.rfl).2 hc

private lemma deleteOne (hf : failsOn M S q) (hc : ∀ v ∈ S, q v ≤ 10)
    (r : M.Vert) (hr : r ∈ S) (K : Finset M.Vert) (_hk : K ⊆ S)
    (ht : M.Y.IsClique (K : Set M.Vert))
    (he : ∀ v ∈ K, M.Y.Adj r v ∧ q r < q v)
    (hb : ∀ v ∈ S.erase r, boost M q r v ≤ 10) :
    failsOn M (S.erase r) (fun v => boost M q r v - if v ∈ K then 1 else 0) := by
  classical
  let a : ↥S := ⟨r,hr⟩
  let W := univ.filter (fun u : ↥S => u.val ∈ K)
  have hw (u : ↥S) : u ∈ W ↔ u.val ∈ K := by simp [W]
  have hg := (master_short_token_and_clique_release M).1 S (fun v => 10 - q v.1) a W hf
    (fun h => (he _ ((hw _).mp h)).1.ne rfl)
    (fun u hu v hv hne => ht ((hw u).mp hu) ((hw v).mp hv) (fun h => hne (Subtype.ext h)))
    (fun u hu => by
      obtain ⟨h1,h2⟩ := he _ ((hw u).mp hu)
      have h3 := hc _ u.property
      exact ⟨h1,show 10 - q u.val < 10 - q r by omega⟩)
  let e := flatSub M S {w | w ≠ a} (S.erase r) (by
    intro v
    constructor
    · intro h
      obtain ⟨hne,hm⟩ := mem_erase.mp h
      exact ⟨⟨v,hm⟩,fun e => hne (congrArg Subtype.val e),rfl⟩
    · rintro ⟨v,hn,rfl⟩
      exact mem_erase.mpr ⟨fun h => hn (Subtype.ext h),v.property⟩)
  refine failIso e (fun w => 10 - (boost M q r w.val.val -
    if w.val.val ∈ K then 1 else 0)) _ (fun _ => rfl) (fail_of_int _ _ ?_ hg)
  intro w
  have h := hc w.val.val w.val.property
  have hh := hb w.val.val (mem_erase.mpr ⟨fun e => w.property (Subtype.ext e),w.val.property⟩)
  unfold boost at hh
  have ha : (subG M S).Adj a w.val ↔ M.Y.Adj r w.val.val := Iff.rfl
  simp only [hw,ha,boost]
  by_cases hk' : w.val.val ∈ K
  · simp [hk',(he _ hk').1]
  · simp only [hk',not_false_eq_true,and_true,↓reduceIte]
    split_ifs at hh ⊢ <;> omega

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
variable {A : Type*} [Fintype A]

/-! ### Merging a nonadjacent pair

Convert the simple graph polynomial to the multigraph convention, suppress one
duplicate spoke at the chosen triangle vertex, and extract the constant term at
the merged vertex. This gives the pair deletion even when both marks carry charge. -/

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
    (r s u : A) (hrs : r ≠ s) (hn : ¬ G.Adj r s) (hr : G.Adj r u) (hs : G.Adj s u)
    (hl : a u ≤ a r + a s) :
    let B := {v : A // v ≠ r}
    let z : B := ⟨s,hrs.symm⟩
    let C := {v : B // v ≠ z}
    ∀ b : C → ℕ, (∀ v, b v +
      ((if G.Adj r v.val.val then 1 else 0) + (if G.Adj s v.val.val then 1 else 0) -
        (if v.val.val = u then 1 else 0)) = a v.val.val) →
    GraphCapFails ((G.induce {v | v ≠ r}).induce {v | v ≠ z}) b := by
  classical
  intro B z C b hb
  let L := max (max (a r) (a s)) (({u} : Finset A).sup a)
  have hL : L ≤ a r + a s := by simp [L,hl]
  have h' := clique_merge_and_cyclic_omissions.1 (simpleMulti G) a r s {u}
    (toMulti G a h) hrs (by simp [simpleMulti,hn]) (by simp [hr.ne]) (by simp [hs.ne])
    (by simp [simpleMulti,hr,hs]) hL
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
    have hne : ¬(v.1.1 = u ∧ w.1.1 = u) := fun h => e (Subtype.ext (h.1.trans h.2.symm))
    simp [e,hv,hw,hne,simpleMulti]
  · intro v
    have hv : v.1.1 ≠ s := fun h => v.property (Subtype.ext h)
    have he : z ≠ v.val := v.property.symm
    have hz : z.val = s := rfl
    have hh := hb v
    by_cases h : v.val.val = u <;> simp [he,hz,hv,a',simpleMulti,h,hs.ne.symm] at hh ⊢ <;> exact hh

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {S U : Finset M.Vert} {q : M.Vert → ℕ} {d : M.Vert → ℤ} {x r s u : M.Vert}

private lemma pairFail (hf : failsOn M S q) (hc : ∀ v ∈ S, q v ≤ 10)
    (hr : r ∈ S) (hs : s ∈ S) (hu : u ∈ S)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (hr' : M.Y.Adj r u) (hs' : M.Y.Adj s u)
    (hl : q r + q s ≤ 10 + q u)
    (hb : ∀ v ∈ (S.erase r).erase s, boost M (boost M q r) s v ≤ 10) :
    failsOn M ((S.erase r).erase s)
      (fun v => boost M (boost M q r) s v - if v = u then 1 else 0) := by
  classical
  let a : ↥S := ⟨r,hr⟩
  let b : ↥S := ⟨s,hs⟩
  let c : ↥S := ⟨u,hu⟩
  have hab : a ≠ b := fun e => hrs (congrArg Subtype.val e)
  let B := {v : ↥S // v ≠ a}
  let z : B := ⟨b,hab.symm⟩
  let C := {v : B // v ≠ z}
  let g := ((subG M S).induce {v | v ≠ a}).induce {v | v ≠ z}
  let f : C → M.Vert := fun v => v.val.val.val
  let e := flatIso M g ((S.erase r).erase s) f
    (Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    (fun _ _ => Iff.rfl) (by
      intro v
      constructor
      · intro hv
        obtain ⟨hvs,hv⟩ := mem_erase.mp hv
        obtain ⟨hvr,hv⟩ := mem_erase.mp hv
        let w : B := ⟨⟨v,hv⟩,fun e => hvr (congrArg Subtype.val e)⟩
        exact ⟨⟨w,fun e => hvs (congrArg (fun t : B => t.val.val) e)⟩,rfl⟩
      · rintro ⟨v,rfl⟩
        exact mem_erase.mpr ⟨fun h => v.property (Subtype.ext (Subtype.ext h)),
          mem_erase.mpr ⟨fun h => v.val.property (Subtype.ext h),v.val.val.property⟩⟩)
  let Q := fun v => boost M (boost M q r) s v - if v = u then 1 else 0
  have hcu := hc u hu
  have h := mergedSimple (subG M S) (fun v => 10 - q v.val) hf a b c hab hn hr' hs'
    (show 10 - q u ≤ 10 - q r + (10 - q s) by omega) (fun v => 10 - Q (f v)) (by
      intro v
      have hv := hc (f v) v.val.val.property
      have hh := hb (f v) (e v).property
      unfold boost at hh
      have he : v.val.val = c ↔ f v = u := Subtype.ext_iff
      have h1 : (subG M S).Adj a v.val.val ↔ M.Y.Adj r (f v) := Iff.rfl
      have h2 : (subG M S).Adj b v.val.val ↔ M.Y.Adj s (f v) := Iff.rfl
      simp only [he,h1,h2,Q,boost]
      change _ = 10 - q (f v)
      by_cases hv' : f v = u
      · simp [hv',hr',hs'] at hh ⊢
        have := hc u hu
        omega
      · simp only [hv',↓reduceIte]
        split_ifs at hh ⊢ <;> omega)
  refine failIso e (fun v => 10 - Q (f v)) _ (fun _ => rfl) ?_
  convert! h using 1

private lemma patchH (p : Patch M S q d) : p.restrict.H = over M q S := by
  unfold ProperChargedRestriction.H over
  rw [← sum_attach S (fun v => (q v : ℤ))]
  rfl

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

private structure Block (M : LoadedMinFailure D) (d : M.Vert → ℤ)
    (U : Finset M.Vert) (u : M.Vert) : Prop where
  deg : ∀ v ∈ U, d v ≤ (neigh M U v).card
  run : ∀ A : Finset M.Vert, (∀ v ∈ U, d v ≤ (neigh M A v).card +
    (if v = u then 1 else 0 : ℤ) → v ∈ A) → U ⊆ A

private lemma Block.cap (c : Block M d U u) (h : U ⊆ T)
    (eq : ∀ v ∈ T, dem M T b v = d v) (hv : v ∈ U) : b v ≤ 10 := by
  have hd := eq v (h hv)
  have hd' := c.deg v hv
  have hl := card_le_card (filter_subset_filter (M.Y.Adj v) h)
  change (neigh M U v).card ≤ (neigh M T v).card at hl
  unfold dem at hd
  omega

private lemma afterRelease (p : Patch M S q d) (c : Block M d U u)
    (h : U ⊆ T) (hs : T ⊆ S) (eq : ∀ v ∈ T, dem M T b v = d v)
    (cap : ∀ v ∈ T, v ∉ U → b v ≤ 9 ∨ d v ≤ (neigh M U v).card)
    (hu : u ∈ U) (hb : 1 ≤ b u)
    (hf : failsOn M T (fun v => b v - if v = u then 1 else 0)) :
    ∃ A ⊆ T, U ⊆ A ∧ pot M d A ≤ over M b T - 12 ∧
      ∀ w ∈ T, d w ≤ (neigh M U w).card → w ∈ A := by
  classical
  let a := fun v => b v - if v = u then 1 else 0
  have ha (v) (hv : v ∈ T) : a v ≤ 10 := by
    apply (Nat.sub_le _ _).trans
    by_cases e : v ∈ U
    · exact c.cap h eq e
    · rcases cap v hv e with h1|h1
      · omega
      have hd := eq v hv
      have ht := diffNeigh M h v
      unfold dem at hd
      omega

  have le (v) (hv : v ∈ T) : dem M T a v ≤ (deg D v.val : ℤ) - 10 := by
    have := (eq v hv).le.trans (p.bound v (hs hv))
    unfold dem a at *
    omega
  obtain ⟨Z,hz,⟨w,hw⟩,P⟩ := minimalFailure M T a
    (lt_of_le_of_lt (card_le_card hs) p.small) ha le hf
  have step (v) (hv : v ∈ T) (hd : d v ≤ (neigh M (T \ Z) v).card +
      (if v = u then 1 else 0 : ℤ)) : v ∈ T \ Z := by
    refine mem_sdiff.mpr ⟨hv,fun e => ?_⟩
    have hp : 1 ≤ dem M Z a v := P.pos v e
    have e1 := eq v hv
    have e2 := diffNeigh M hz v
    unfold dem a at *
    by_cases H : v = u
    · subst v; simp at hp hd; omega
    · simp [H] at hp hd; omega
  have hU := c.run _ fun v hv => step v (h hv)
  have more (v) (hv : v ∈ T) (hd : d v ≤ (neigh M U v).card) : v ∈ T \ Z := by
    have hl := card_le_card (filter_subset_filter (M.Y.Adj v) hU)
    change (neigh M U v).card ≤ (neigh M (T \ Z) v).card at hl
    apply step v hv
    split <;> omega
  have he (v) (hv : v ∈ Z) : a v = b v := by
    have e : v ≠ u := fun e => (mem_sdiff.mp (hU hu)).2 (e ▸ hv)
    simp [a,e]
  have h12 : 12 ≤ over M a Z := by
    rw [← P.total]
    apply (P.floor Z Subset.rfl).2
    have hp : 1 ≤ dem M Z a w := P.pos w hw
    have hl : neigh M Z w ⊆ Z.erase w := fun v hv =>
      mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
    have hh := card_le_card hl
    rw [card_erase_of_mem hw] at hh
    have lim := (cap w (hz hw) (fun e => (mem_sdiff.mp (hU e)).2 hw)).resolve_right
      (fun e => (mem_sdiff.mp (more w (hz hw) e)).2 hw)
    rw [dem,he w hw] at hp
    omega
  have hz' := hz
  have h1 := potComplement M b T (T \ Z) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hz'] at h1
  have h2 : pot M (dem M T b) (T \ Z) = pot M d (T \ Z) := by
    unfold pot
    rw [sum_congr (s₁ := T \ Z) (f := dem M T b) (g := d) rfl
      (fun v hv => eq v (mem_sdiff.mp hv).1)]
  have h3 : over M a Z = over M b Z := by
    unfold over
    rw [sum_congr (s₁ := Z) (f := fun v => (a v : ℤ)) (g := fun v => (b v : ℤ)) rfl
      (fun v hv => by rw [he v hv])]
  exact ⟨T \ Z,sdiff_subset,hU,by omega,more⟩

private lemma avoid (h : U ⊆ S) (hr : r ∉ U) : U ⊆ S.erase r :=
  fun _ hv => mem_erase.mpr ⟨fun e => hr (e ▸ hv), h hv⟩

private lemma singleTest (p : Patch M S q d) (c : Block M d U u) (h : U ⊆ S)
    (hu : u ∈ U) (hr : r ∈ S) (hn : r ∉ U) (e : M.Y.Adj r u)
    (cap : ∀ v ∈ S, v ∉ U → v ≠ r → q v ≤ 8)
    (hlt : q r < q u) :
    ∃ A ⊆ S.erase r, U ⊆ A ∧ pot M d A ≤ pot M d S - 6 - q r := by
  let T := S.erase r
  let b := boost M q r
  have sub := avoid h hn
  have eq (v) (hv : v ∈ T) : dem M T b v = d v := by
    rw [show dem M T b v = dem M S q v from demErase hr v,p.eq v (mem_of_mem_erase hv)]
  have hb (v) (hv : v ∈ T) (hn : v ∉ U) : b v ≤ 9 := by
    have := cap v (mem_of_mem_erase hv) hn (mem_erase.mp hv).1
    unfold b boost
    split_ifs <;> omega
  have hf := deleteOne (p.fail ⟨r,hr⟩) p.cap r hr {u}
    (singleton_subset_iff.mpr (h hu)) (by simp) (by simp [e,hlt])
    (fun v hv => by
      by_cases hm : v ∈ U
      · exact c.cap sub eq hm
      · exact (hb v hv hm).trans (by decide))
  obtain ⟨A,ha,h1,h2,_⟩ := afterRelease p c sub (erase_subset _ _) eq
    (fun v hv hn => Or.inl (hb v hv hn)) hu (by simp [b,boost,e])
    (by simpa only [mem_singleton] using hf)
  have he : over M b T = pot M d S + 6 - q r := by rw [p.total]; exact overErase hr
  dsimp only [T] at he
  exact ⟨A,ha,h1,by omega⟩

private lemma pairTest (p : Patch M S q d) (c : Block M d U u) (h : U ⊆ S)
    (hu : u ∈ U) (hr : r ∈ S) (hs : s ∈ S) (hr' : r ∉ U) (hs' : s ∉ U)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s) (e : M.Y.Adj r u) (f : M.Y.Adj s u)
    (cap : ∀ v ∈ S, v ∉ U → q v ≤ 7 ∨ d v ≤ (neigh M U v).card)
    (hl : q r + q s ≤ 10 + q u) :
    ∃ A ⊆ (S.erase r).erase s, U ⊆ A ∧ pot M d A ≤ pot M d S - q r - q s ∧
      ∀ w ∈ (S.erase r).erase s, d w ≤ (neigh M U w).card → w ∈ A := by
  let T := (S.erase r).erase s
  let b := boost M (boost M q r) s
  have sub := avoid (avoid h hr') hs'
  have hT : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hs0 := mem_erase.mpr ⟨hrs.symm,hs⟩
  have eq (v) (hv : v ∈ T) : dem M T b v = d v := by
    unfold T b
    rw [demErase hs0,demErase hr,p.eq v (hT hv)]
  have hb (v) (hv : v ∈ T) (hn : v ∉ U) : b v ≤ 9 ∨ d v ≤ (neigh M U v).card := by
    refine (cap v (hT hv) hn).imp_left fun h0 => ?_
    unfold b boost
    split_ifs <;> omega
  have hf := pairFail (p.fail ⟨r,hr⟩) p.cap hr hs (h hu) hrs hn e f hl (by
    intro v hv
    by_cases hm : v ∈ U
    · exact c.cap sub eq hm
    change b v ≤ 10
    have h1 := eq v hv
    have h2 := diffNeigh M sub v
    have h3 := hb v hv hm
    unfold dem at h1
    dsimp only [T] at h1
    omega)
  obtain ⟨A,ha,h1,h2,h3⟩ := afterRelease p c sub hT eq hb hu (by simp [b,boost,e,f]) hf
  have he : over M b T = pot M d S + 12 - q r - q s := by
    unfold b T
    rw [overErase hs0,overErase hr,p.total,show boost M q r s = q s by simp [boost,hn]]
    omega
  dsimp only [T] at he
  exact ⟨A,ha,h1,by omega,h3⟩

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

private lemma MinSet.out (m : MinSet M S U d n) (p : Patch M S q d) (hn : n < S.card)
    (hr : r ∈ S) (hn' : r ∉ U) : q r ≤ 5 := by
  have h := m.lt _ (erase_subset r S) (avoid m.sub hn')
    (by rw [card_erase_of_mem hr]; omega) (card_erase_lt_of_mem hr)
  rw [potErase p hr] at h
  omega

private lemma minBlock (p : Patch M S q d) (c : ∀ v ∈ U, d v ≤ (neigh M U v).card) (_h : U ⊆ S)
    {A : Finset M.Vert} (ha : A ⊆ S) (hu : U ⊆ A) :
    ∃ T ⊆ A, ∃ b, Patch M T b d ∧ MinSet M T U d 0 ∧ pot M d T ≤ pot M d A := by
  classical
  let L := A.powerset.filter fun T => U ⊆ T ∧ pot M d T ≤ pot M d A
  obtain ⟨T,ht,hm⟩ := exists_min_image L Finset.card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hu,le_rfl⟩⟩
  obtain ⟨ht,h1,h2⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp ht
  have m : MinSet M T U d 0 := by
    refine ⟨h1,Nat.zero_le _,fun B hb hu _ hl => ?_⟩
    by_contra! hh
    exact hl.not_ge (hm B (mem_filter.mpr
      ⟨mem_powerset.mpr (hb.trans hs),hu,hh.trans h2⟩))
  suffices he : ∀ v ∈ T, pot M d T - 4 ≤ pot M d (T.erase v) by
    obtain ⟨b,p',_⟩ := shrink p (hs.trans ha) he
    exact ⟨T,hs,b,p',m,h2⟩
  intro v hv
  by_cases e : v ∈ U
  · have hd := c v e
    have h3 := card_le_card (filter_subset_filter (M.Y.Adj v) h1)
    change (neigh M U v).card ≤ (neigh M T v).card at h3
    have h4 := potInsert (M := M) d (notMem_erase v T)
    have h5 := neighInsert M (T.erase v) v v (notMem_erase v T)
    rw [insert_erase hv] at h4
    simp [insert_erase hv] at h5
    omega
  · have := m.lt _ (erase_subset v T) (avoid h1 e) (Nat.zero_le _) (card_erase_lt_of_mem hv)
    omega

private noncomputable abbrev extN (M : LoadedMinFailure D) (S U : Finset M.Vert)
    (v : M.Vert) := neigh M (S \ U) v

private lemma memExt : r ∈ extN M S U v ↔ r ∈ S ∧ r ∉ U ∧ M.Y.Adj r v := by
  simp [extN,neigh,and_assoc,adj_comm]

private lemma boundary (p : Patch M S q d) (c : Block M d U u) (m : MinSet M S U d n)
    (hs : n < S.card) (hu : u ∈ U)
    (ha : n ≤ U.card ∨ pot M d S ≤ pot M d U + 5 ∧ n = U.card + 1)
    (hb : n ≤ U.card ∨ pot M d S < pot M d U + 2 * q u ∧ n = U.card + 1) :
    (∀ i ∈ extN M S U u, q u ≤ q i) ∧ M.Y.IsClique (extN M S U u : Set M.Vert) := by
  have cap (v) (hv : v ∈ S) (hn : v ∉ U) := m.out p hs hv hn
  have ht (r : M.Vert) (hr : r ∈ S) (A : Finset M.Vert) (hA : A ⊆ S.erase r)
      (hU : U ⊆ A) (hle : pot M d A ≤ pot M d S) : A = U ∧ U.card < n := by
    have hn : A.card < n := by
      by_contra! e
      exact hle.not_gt (m.lt A (hA.trans (erase_subset _ _)) hU e
        (lt_of_le_of_lt (card_le_card hA) (card_erase_lt_of_mem hr)))
    have := card_le_card hU
    exact ⟨(eq_of_subset_of_card_le hU (by omega)).symm,by omega⟩
  have hq (r) (h : r ∈ extN M S U u) : q u ≤ q r := by
    obtain ⟨hr,hn,he⟩ := memExt.mp h
    by_contra! hlt
    obtain ⟨A,hA,hU,hle⟩ := singleTest p c m.sub hu hr hn he
      (fun v hv hn _ => (cap v hv hn).trans (by decide)) hlt
    obtain ⟨rfl,h1⟩ := ht r hr A hA hU (by omega)
    omega
  refine ⟨hq,fun r hr s hs' hrs => ?_⟩
  by_contra hn
  have qr := hq r hr
  have qs := hq s hs'
  obtain ⟨hr,hr',e⟩ := memExt.mp hr
  obtain ⟨hs',hs'',f⟩ := memExt.mp hs'
  obtain ⟨A,hA,hU,hle,_⟩ := pairTest p c m.sub hu hr hs' hr' hs'' hrs hn e f
    (fun v hv hn => Or.inl ((cap v hv hn).trans (by decide)))
    (by have := cap r hr hr'; have := cap s hs' hs''; omega)
  obtain ⟨rfl,h1⟩ := ht r hr A (hA.trans (erase_subset _ _)) hU (by omega)
  omega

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

private lemma extCard (p : Patch M S q d) (h : U ⊆ S) (hu : u ∈ U) (hd : d u = 1) :
    (extN M S U u).card + (neigh M U u).card + q u = 11 := by
  have ht := diffNeigh M h u
  have he := p.eq u (h hu)
  unfold dem at he
  unfold extN
  omega

end
namespace Marks
open Finset MvPolynomial

section
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

omit [Fintype V] in
private theorem orientation_exists (G : SimpleGraph V) : Nonempty (EdgeOrientation G) := by
  have h : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨⟨(u,v), he⟩, rfl⟩
  exact ⟨⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩⟩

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

end

section
variable {V : Type*} [Fintype V]

private noncomputable def bit (G : SimpleGraph V) (x y : V) : ℕ :=
  if G.Adj x y then 1 else 0

private lemma simple_product (G : SimpleGraph V) (r : V → V → Prop)
    (hr : ∀ x y, x ≠ y → (r x y ↔ ¬ r y x)) :
    ∃ ω : EdgeOrientation G, graphPolynomial G ω =
      ∏ p : { q : V × V // q.1 ≠ q.2 ∧ r q.1 q.2 },
        (X p.1.1 - X p.1.2) ^ bit G p.1.1 p.1.2 := by
  classical
  have hd (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val ∧ r d.fst d.snd := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      change G.Adj x y at he
      by_cases h : r x y
      · exact ⟨⟨(x,y), he⟩, rfl, h⟩
      · exact ⟨⟨(y,x), he.symm⟩, Sym2.eq_swap, (hr y x he.ne').mpr h⟩
  let ω : EdgeOrientation G := ⟨fun e => (hd e).choose, fun e => (hd e).choose_spec.1⟩
  have ho (e : G.edgeSet) : r (ω.chooseDart e).fst (ω.chooseDart e).snd := (hd e).choose_spec.2
  refine ⟨ω, ?_⟩
  unfold graphPolynomial
  let P := {q : V × V // q.1 ≠ q.2 ∧ r q.1 q.2}
  let S := univ.filter fun p : P => G.Adj p.1.1 p.1.2
  apply Eq.trans _ (prod_subset (subset_univ S) (by
    intro p _ hp
    have hn : ¬ G.Adj p.1.1 p.1.2 := fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [bit,hn]))
  refine prod_bij (fun e _ => (⟨(ω.chooseDart e).toProd,
    (ω.chooseDart e).adj.ne,ho e⟩ : P)) (fun e _ =>
      mem_filter.mpr ⟨mem_univ _,(ω.chooseDart e).adj⟩) ?_ ?_ ?_
  · intro a _ b _ h
    apply Subtype.ext
    rw [← ω.edge_eq, ← ω.edge_eq]
    exact congrArg (fun p : P => s(p.val.1,p.val.2)) h
  · rintro ⟨⟨x,y⟩,hxy,hrxy⟩ hp
    let e : G.edgeSet := ⟨s(x,y),(mem_filter.mp hp).2⟩
    refine ⟨e,mem_univ _,Subtype.ext ?_⟩
    rcases Sym2.eq_iff.mp (show s((ω.chooseDart e).fst,(ω.chooseDart e).snd) = s(x,y)
        from ω.edge_eq e) with ⟨h,k⟩ | ⟨h,k⟩
    · exact Prod.ext h k
    · have he := ho e
      rw [h,k] at he
      exact ((hr x y hxy).mp hrxy he).elim
  · intro e _
    change _ = (X (ω.chooseDart e).fst - X (ω.chooseDart e).snd : MvPolynomial V ℚ) ^ _
    rw [show bit G (ω.chooseDart e).fst (ω.chooseDart e).snd = 1 from
      ite_eq_left (ω.chooseDart e).adj, pow_one]

private lemma multi_simple (G : SimpleGraph V) (T : MultiGraph V) (a : V → ℕ)
    (ht : ∀ x y, T.mult x y = bit G x y) :
    multiGraphCapFails T (fun v => (a v : ℤ)) ↔ GraphCapFails G a := by
  constructor
  · intro h
    let f := Fintype.equivFin V
    let r := fun x y => f x < f y
    have hr (x y : V) (hn : x ≠ y) : r x y ↔ ¬ r y x := by
      exact ⟨lt_asymm,fun h => lt_of_le_of_ne (le_of_not_gt h) (f.injective.ne hn)⟩
    obtain ⟨ω,he⟩ := simple_product G r hr
    have hh := h r hr
    simp only [ht, ← he] at hh
    rcases hh with ⟨v,hv⟩ | hh
    · simp at hv; omega
    intro ω' α ha
    have hz := hh α (fun v => Int.ofNat_le.mpr (ha v))
    obtain ⟨ε,hε,eq⟩ := capFails_iff_coeff_zero.1 G ω ω'
    rcases hε with rfl | rfl <;> simp [eq,hz]
  · intro h r hr
    obtain ⟨ω,he⟩ := simple_product G r hr
    simp only [ht, ← he]
    exact Or.inr fun α ha => h ω α (fun v => Int.ofNat_le.mp (ha v))

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

-- Keep the merged vertex available for a second identification.
private lemma merge_step (T : MultiGraph V) (a : V → ℕ) (x z : V) (S : Finset V)
    (h : multiGraphCapFails T (fun v => a v)) (hne : x ≠ z) (hn : T.mult x z = 0)
    (hx : x ∉ S) (hz : z ∉ S)
    (hs : ∀ i ∈ S, 1 ≤ T.mult x i ∧ 1 ≤ T.mult z i)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ T.mult i j)
    (ha : ∀ i, a i ≤ 10) (hb : ∀ i ∈ S, a i ≤ a x + a z) :
    ∃ (T' : MultiGraph {i // i ≠ x}) (a' : {i // i ≠ x} → ℕ),
      multiGraphCapFails T' (fun v => a' v) ∧
      (∀ i, a' i ≤ 10) ∧ a x + a z ≤ a' ⟨z,hne.symm⟩ + 10 ∧
      (∀ i, i.val ≠ z → a' i = a i.val) ∧
      (∀ i, i.val ≠ z → T'.mult ⟨z,hne.symm⟩ i =
        T.mult x i.val + T.mult z i.val - if i.val ∈ S then 1 else 0) ∧
      (∀ i j, i.val ≠ z → j.val ≠ z → T'.mult i j = T.mult i.val j.val) := by
  let L := max (max (a x) (a z)) (S.sup a)
  have hL : L ≤ 10 := max_le (max_le (ha x) (ha z)) (Finset.sup_le fun i _ => ha i)
  have hlo : a x ≤ L := le_sup_of_le_left (le_max_left _ _)
  let b := fun i : {i // i ≠ x} => if i.val = z then a x + a z - L else a i.val
  have h' := clique_merge_and_cyclic_omissions.1 T a x z S h hne hn hx hz hs
    (max_le (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Finset.sup_le hb))
  simp only [← apply_ite (Nat.cast : ℕ → ℤ)] at h'
  refine ⟨_, b, h', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := ha z
    have := ha i.val
    unfold b
    split <;> omega
  · simp [b]
    omega
  · intro i hi
    simp [b,hi]
  · intro i hi
    have hn' : (⟨z,hne.symm⟩ : {i // i ≠ x}) ≠ i := fun he => hi (congrArg Subtype.val he.symm)
    simp only [hn', ↓reduceIte]
    split <;> simp
  · intro i j hi hj
    by_cases hij : i = j
    · subst j
      simp [T.loopless]
    simp only [hij,hi,hj,↓reduceIte]
    split
    · next hmem => exact max_eq_left (hc _ hmem.1 _ hmem.2 (fun he => hij (Subtype.ext he)))
    · rfl

end

section
variable {V W : Type*} [Fintype V] [Fintype W]

private lemma extract_hub [DecidableEq V] (T : MultiGraph V) (a : V → ℕ)
    (z : V) (h : multiGraphCapFails T (fun i => a i)) (G : SimpleGraph W)
    (b : W → ℕ) (f : {i // i ≠ z} ≃ W)
    (hm : ∀ i j, T.mult i.val j.val = bit G (f i) (f j))
    (hb : ∀ i, b (f i) + T.mult z i.val = a i.val) :
    GraphCapFails G b := by
  let H := G.comap f
  let e : H ≃g G := ⟨f, Iff.rfl⟩
  apply fail_iso (G := G) (H := H) e.symm (b := fun i => b (f i)) _ (fun v => by
    change b (f (f.symm v)) = b v
    rw [Equiv.apply_symm_apply])
  have h' := clique_merge_and_cyclic_omissions.2.1 T a z ∅ h (by simp) (by simp) (Or.inl (by simp))
  have he : (fun i : {i // i ≠ z} => (a i.val : ℤ) -
      if i.val ∈ (∅ : Finset V) then ((T.mult z i.val - 1 : ℕ) : ℤ)
      else (T.mult z i.val : ℤ)) = fun i => (b (f i) : ℤ) := by
    funext i
    simp [← hb i]
  dsimp only at h'
  rw [he] at h'
  exact (multi_simple H ⟨fun i j => T.mult i.val j.val, fun i j => T.symm _ _,
    fun i => T.loopless _⟩ _ hm).mp h'

omit [Fintype V] in
private lemma bit_swap (G : SimpleGraph V) (x y : V) : bit G x y = bit G y x := by
  simp only [bit, adj_comm]

omit [Fintype V] in
private lemma bit_le (G : SimpleGraph V) (x y : V) : bit G x y ≤ 1 := by
  unfold bit
  split <;> decide

variable {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma load_five (i : M.Vert) : M.load i ≤ 5 :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M |>.2.2.2.1 i).2.2

private lemma upper : M.excess ≤ 11 :=
  ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1

private def FailsOff (B : Finset M.Vert) (q : M.Vert → ℕ) : Prop :=
  GraphCapFails (M.Y.induce ((B : Set M.Vert)ᶜ)) (fun i => 10 - q i.val)

-- Perform both identifications before any releases. The remaining graph is simple,
-- so the cascade can be read from the positive demands of a minimal failed subset.
set_option maxHeartbeats 800000 in
private lemma three_marks (r s w d : M.Vert) (K : Finset M.Vert)
    (hrs : r ≠ s) (hwr : w ≠ r) (hws : w ≠ s)
    (hn : ¬ M.Y.Adj r s) (hrw : ¬ M.Y.Adj r w) (hsw : ¬ M.Y.Adj s w)
    (hload : M.load r + M.load s + M.load w ≤ 10)
    (hc : M.Y.IsClique (K : Set M.Vert))
    (hk : ∀ i ∈ K, M.Y.Adj r i ∧ M.Y.Adj s i)
    (hdr : d ≠ r) (hds : d ≠ s) (hd : d ∉ K)
    (hdw : M.Y.Adj d w) (ht : M.Y.Adj r d ∨ M.Y.Adj s d) :
    FailsOff M {r,s,w} (fun i => M.load i + bit M.Y r i + bit M.Y s i + bit M.Y w i -
        (if i ∈ K then 1 else 0) - (if i = d then 1 else 0)) := by
  classical
  let T : MultiGraph M.Vert := ⟨bit M.Y,bit_swap _,fun i => by simp [bit]⟩
  have hf := (multi_simple M.Y T M.cap (fun _ _ => rfl)).mpr M.fails_loaded_caps
  obtain ⟨T₁,a,hf₁,ha,haz,hai,hm,ht₁⟩ := merge_step T M.cap r s K hf hrs
    (by simp [T,bit,hn]) (fun h => (hk r h).1.ne rfl) (fun h => (hk s h).2.ne rfl)
    (fun i h => by simp [T,bit,(hk i h).1,(hk i h).2])
    (fun i hi j hj hij => by simp [T,bit,hc hi hj hij])
    (fun i => Nat.sub_le _ _) (by intro i _; unfold LoadedMinFailure.cap; omega)
  let z := (⟨s,hrs.symm⟩ : {i // i ≠ r})
  let w' := (⟨w,hwr⟩ : {i // i ≠ r})
  let d' := (⟨d,hdr⟩ : {i // i ≠ r})
  have hwz : w' ≠ z := fun h => hws (congrArg Subtype.val h)
  have hn' : T₁.mult w' z = 0 := by
    rw [T₁.symm, hm w' hws]
    simp [w',T,bit,hrw,hsw]
  have hd' : 1 ≤ T₁.mult w' d' ∧ 1 ≤ T₁.mult z d' := by
    rw [ht₁ w' d' hws hds,hm d' hds]
    rcases ht with h|h <;> simp [T,w',d',bit,hd,hdw.symm,h]
  have ha' : 10 ≤ a w' + a z := by
    rw [hai w' hws]
    change M.cap r + M.cap s ≤ a z + 10 at haz
    change 10 ≤ M.cap w + a z
    unfold LoadedMinFailure.cap at *
    omega
  obtain ⟨T₂,b,hf₂,_,_,hbi,hm₂,ht₂⟩ := merge_step T₁ a w' z {d'} hf₁ hwz hn'
    (fun h => hdw.ne' (congrArg Subtype.val (mem_singleton.mp h)))
    (fun h => hds (congrArg Subtype.val (mem_singleton.mp h).symm))
    (by simpa) (by simp) ha (fun i _ => (ha i).trans ha')
  let z' := (⟨z,hwz.symm⟩ : {i // i ≠ w'})
  let B : Finset M.Vert := {r,s,w}
  let f : {i // i ≠ z'} ≃ ↥((B : Set M.Vert)ᶜ) :=
    { toFun := fun i => ⟨i.val.val.val, by
        simp only [Set.mem_compl_iff, mem_coe, B,mem_insert,mem_singleton,not_or]
        exact ⟨i.val.val.property, fun h => i.property (Subtype.ext (Subtype.ext h)),
          fun h => i.val.property (Subtype.ext h)⟩⟩
      invFun := fun i => by
        have hi := i.property
        simp only [Set.mem_compl_iff, mem_coe, B,mem_insert,mem_singleton,not_or] at hi
        exact ⟨⟨⟨i.val,hi.1⟩,fun h => hi.2.2 (congrArg Subtype.val h)⟩,
          fun h => hi.2.1 (congrArg (fun j => j.val.val) h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have nz (i : {i // i ≠ z'}) : i.val.val ≠ z := fun h => i.property (Subtype.ext h)
  have ns (i : {i // i ≠ z'}) : i.val.val.val ≠ s := fun h => nz i (Subtype.ext h)
  unfold FailsOff
  apply extract_hub T₂ b z' hf₂ _ _ f
  · intro i j
    rw [ht₂ _ _ (nz i) (nz j),ht₁ _ _ (ns i) (ns j)]
    exact if_congr Iff.rfl rfl rfl
  intro i
  rw [hbi _ (nz i),hai _ (ns i),hm₂ _ (nz i),hm _ (ns i),ht₁ _ _ hws (ns i)]
  let y := i.val.val.val
  have hy : (i.val.val ∈ ({d'} : Finset _)) ↔ y = d := by
    rw [mem_singleton]
    exact Subtype.ext_iff
  rw [if_congr hy rfl rfl]
  change 10 - (M.load y + bit M.Y r y + bit M.Y s y + bit M.Y w y -
    (if y ∈ K then 1 else 0) - (if y = d then 1 else 0)) +
    (bit M.Y w y + (bit M.Y r y + bit M.Y s y - (if y ∈ K then 1 else 0)) -
    (if y = d then 1 else 0)) = 10 - M.load y
  have := load_five M y
  have := bit_le M.Y r y
  have := bit_le M.Y s y
  have := bit_le M.Y w y
  have h₁ : (if y ∈ K then 1 else 0) ≤ bit M.Y r y := by
    split
    · next h => simp [bit,(hk y h).1]
    · omega
  have h₂ : (if y = d then 1 else 0) ≤ bit M.Y w y := by
    split
    · next h => simp [h,bit,hdw.symm]
    · omega
  omega
end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma fails_copy {W : Type*} [Fintype W] (H : SimpleGraph W)
    (f : W ↪ M.Vert) (hf : ∀ i j, M.Y.Adj (f i) (f j) ↔ H.Adj i j)
    (q : M.Vert → ℕ) (h : GraphCapFails H (fun i => 10 - q (f i))) :
    ∃ Z : Finset M.Vert, (∀ i ∈ Z, i ∈ Set.range f) ∧
      GraphCapFails (M.Y.induce (Z : Set M.Vert)) (fun i => 10 - q i.val) := by
  classical
  let Z := univ.image f
  let e : H ≃g M.Y.induce (Z : Set M.Vert) :=
    { toEquiv := Equiv.ofBijective
        (fun i => (⟨f i, mem_image_of_mem _ (mem_univ i)⟩ : ↥Z)) (by
          constructor
          · intro i j he
            exact f.injective (congrArg Subtype.val he)
          · rintro ⟨j,hj⟩
            obtain ⟨i,_,rfl⟩ := mem_image.mp hj
            exact ⟨i,rfl⟩)
      map_rel_iff' := fun {i j} => hf i j }
  refine ⟨Z,fun i hi => ?_,fail_iso e.symm h ?_⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨j,rfl⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [RelIso.symm_apply_apply]
    rfl

private lemma deg_compl [DecidableEq V] (G : SimpleGraph V) (B : Finset V) (v : V) :
    degIn G B v + degIn G (univ \ B) v = deg G v := by
  rw [← deg_univ]
  simp only [degIn_sum]
  rw [add_comm, sum_sdiff (subset_univ B)]

private lemma deg_mon (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) (i : V) :
    degIn G A i ≤ degIn G B i := by
  simp only [degIn_sum]
  exact sum_le_sum_of_subset h

-- A least failed subset F has positive demands. Some Z inside F breaks the
-- hereditary budget, since otherwise F would contradict least order in D.
private lemma violation (B : Finset M.Vert) (q : M.Vert → ℕ)
    (hb : B.Nonempty) (hc : B.card ≤ 4)
    (hq : ∀ i, q i ≤ M.load i + degIn M.Y B i) (h : FailsOff M B q) :
    ∃ F Z : Finset M.Vert, Disjoint F B ∧ Z ⊆ F ∧
      (∀ i ∈ F, 11 ≤ degIn M.Y F i + q i) ∧
      3 ≤ Z.card ∧ 6 * Z.card + 12 ≤ inducedEdges M.Y Z + ∑ i ∈ Z, q i := by
  classical
  let P := fun F : Finset M.Vert => GraphCapFails (M.Y.induce (F : Set M.Vert))
    (fun i => 10 - q i.val)
  let S := univ.filter fun F => Disjoint F B ∧ P F
  have hne : S.Nonempty := by
    obtain ⟨Z,hZ,hf⟩ := fails_copy M (M.Y.induce ((B : Set M.Vert)ᶜ))
      (Function.Embedding.subtype _) (fun _ _ => Iff.rfl) q h
    refine ⟨Z,mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_,hf⟩⟩
    intro i hi
    obtain ⟨j,rfl⟩ := hZ i hi
    exact j.property
  obtain ⟨F,hF,hmin⟩ := S.exists_min_image Finset.card hne
  obtain ⟨hd,hf⟩ := (mem_filter.mp hF).2
  have hpos (i : M.Vert) (hi : i ∈ F) : 11 ≤ degIn M.Y F i + q i := by
    let G := M.Y.induce (F : Set M.Vert)
    let a := fun j : ↥F => 10 - q j.val
    have hp := (reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hf,by
      intro U hu
      apply survive_of_not_fail
      intro hh
      let f : ↥U ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
      obtain ⟨Z,hz,hz'⟩ := fails_copy M (G.induce (U : Set ↥F)) f (fun _ _ => Iff.rfl) q hh
      have hs : Z ⊆ univ.image f := by
        intro j hj
        obtain ⟨k,rfl⟩ := hz j hj
        exact mem_image_of_mem _ (mem_univ _)
      have hd' : Disjoint Z B := Disjoint.mono_left (by
        intro j hj
        obtain ⟨k,rfl⟩ := hz j hj
        exact k.val.property) hd
      have := hmin Z (mem_filter.mpr ⟨mem_univ _,hd',hz'⟩)
      have hzle := (card_le_card hs).trans card_image_le
      rw [card_univ,Fintype.card_coe] at hzle
      change U.card < Fintype.card ↥F at hu
      rw [Fintype.card_coe] at hu
      omega⟩
    have hi' := hp.1 ⟨i,hi⟩
    change 1 ≤ (deg (M.Y.induce (F : Set M.Vert)) ⟨i,hi⟩ : ℤ) - ((10 - q i : ℕ) : ℤ) at hi'
    rw [deg_ind] at hi'
    dsimp only at hi'
    omega
  have bad : ∃ Z ⊆ F, 6 * Z.card + excessCapK Z.card < inducedEdges M.Y Z + ∑ i ∈ Z, q i := by
    by_contra! hbudget
    have hsize : Fintype.card ↥F < M.verts.card := by
      obtain ⟨x,hx⟩ := hb
      rw [Fintype.card_coe, ← size_eq]
      exact card_lt_univ_of_notMem (x := x) (fun hi => disjoint_left.mp hd hi hx)
    have hr := restriction M (H := M.Y.induce (F : Set M.Vert))
      (Function.Embedding.subtype _) (fun _ _ => Iff.rfl) hsize q (by
        intro i
        change q i.val + deg (M.Y.induce (F : Set M.Vert)) i ≤ deg D i.val.val
        rw [deg_ind]
        have hle := deg_mon M.Y (show F ⊆ univ \ B from fun j hj =>
          mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd hj⟩) i.val
        have := deg_compl M.Y B i.val
        have := hq i.val
        have : M.load i.val + deg M.Y i.val ≤ deg D i.val.val := M.load_le_deg_loss i.val
        omega) (by
        intro Z hz
        apply hbudget
        intro i hi
        obtain ⟨j,rfl⟩ := hz i hi
        exact j.property)
    obtain ⟨ω⟩ := orientation_exists (M.Y.induce (F : Set M.Vert))
    obtain ⟨α,ha,hn⟩ := hr.2.2 ω
    exact hn (hf ω α fun i => Int.ofNat_le.mp (ha i))
  obtain ⟨Z,hz,he⟩ := bad
  have h3 : 3 ≤ Z.card := by
    have he' := edge_le M.Y Z
    have hsum : ∑ i ∈ Z, q i ≤ Z.card * 9 := by
      rw [← show (Z.card • (9 : ℕ)) = Z.card * 9 by simp, ← sum_const]
      apply sum_le_sum
      intro i _
      have hi : degIn M.Y B i ≤ B.card := by
        rw [degIn_sum, ← card_filter]
        exact card_filter_le _ _
      have := hq i
      have := load_five M i
      omega
    by_contra! hlt
    generalize Z.card = n at *
    interval_cases n <;> norm_num only [Nat.choose,excessCapK] at he he' <;> omega
  exact ⟨F,Z,hd,hz,hpos,h3,by unfold excessCapK at he; omega⟩

end
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma pair_fail {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (p : W → ℕ)
    (hp : ∀ i, p i ≤ 7) (hfail : GraphCapFails G (fun i => 10 - p i))
    (r s : W) (K : Finset W)
    (hrs : r ≠ s) (hn : ¬ G.Adj r s)
    (hc : G.IsClique (K : Set W))
    (hk : ∀ i ∈ K, G.Adj r i ∧ G.Adj s i)
    (hab : ∀ i ∈ K, p r + p s ≤ 10 + p i) :
    GraphCapFails (G.induce ((↑({r,s} : Finset W) : Set W)ᶜ)) (fun i =>
      10 - (p i.val + degIn G {r,s} i.val - if i.val ∈ K then 1 else 0)) := by
  classical
  let T : MultiGraph W := ⟨bit G,bit_swap _,fun i => by simp [bit]⟩
  have hf := (multi_simple G T (fun i => 10 - p i) (fun _ _ => rfl)).mpr hfail
  obtain ⟨T₁,a,hf₁,_,_,hai,hm,ht₁⟩ := merge_step T (fun i => 10 - p i) r s K hf hrs
    (by simp [T,bit,hn]) (fun h => (hk r h).1.ne rfl) (fun h => (hk s h).2.ne rfl)
    (fun i h => by simp [T,bit,(hk i h).1,(hk i h).2])
    (fun i hi j hj hij => by simp [T,bit,hc hi hj hij])
    (fun i => Nat.sub_le _ _) (by
      intro i hi
      have := hp r
      have := hp s
      have := hab i hi
      omega)
  let z := (⟨s,hrs.symm⟩ : {i // i ≠ r})
  let B : Finset W := {r,s}
  let f : {i // i ≠ z} ≃ ↥((B : Set W)ᶜ) :=
    { toFun := fun i => ⟨i.val.val, by
        simp only [Set.mem_compl_iff,mem_coe,B,mem_insert,mem_singleton,not_or]
        exact ⟨i.val.property, fun h => i.property (Subtype.ext h)⟩⟩
      invFun := fun i => by
        have hi := i.property
        simp only [Set.mem_compl_iff,mem_coe,B,mem_insert,mem_singleton,not_or] at hi
        exact ⟨⟨i.val,hi.1⟩,fun h => hi.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have ns (i : {i // i ≠ z}) : i.val.val ≠ s := fun h => i.property (Subtype.ext h)
  apply extract_hub T₁ a z hf₁ _ _ f
  · intro i j
    rw [ht₁ _ _ (ns i) (ns j)]
    exact if_congr Iff.rfl rfl rfl
  intro i
  rw [hai _ (ns i),hm _ (ns i)]
  let y := i.val.val
  change 10 - (p y + degIn G {r,s} y - (if y ∈ K then 1 else 0)) +
    (bit G r y + bit G s y - (if y ∈ K then 1 else 0)) = 10 - p y
  have hd : degIn G {r,s} y = bit G r y + bit G s y := by
    rw [bit_swap G r,bit_swap G s]
    simp only [degIn_sum,bit,sum_insert (show r ∉ ({s} : Finset W) by simp [hrs]),sum_singleton]
  rw [hd]
  have := hp y
  have := bit_le G r y
  have := bit_le G s y
  have h₁ : (if y ∈ K then 1 else 0) ≤ bit G r y := by
    split
    · next h => simp [bit,(hk y h).1]
    · omega
  omega

private lemma two_marks (r s : M.Vert) (K : Finset M.Vert)
    (hrs : r ≠ s) (hn : ¬ M.Y.Adj r s)
    (hc : M.Y.IsClique (K : Set M.Vert))
    (hk : ∀ i ∈ K, M.Y.Adj r i ∧ M.Y.Adj s i) :
    FailsOff M {r,s} (fun i => M.load i + degIn M.Y {r,s} i - if i ∈ K then 1 else 0) := by
  classical
  exact pair_fail M.Y M.load (fun i => (load_five M i).trans (by decide))
    M.fails_loaded_caps r s K hrs hn hc hk (by
      intro i _
      have := load_five M r
      have := load_five M s
      omega)

private lemma bad_potential (B Z : Finset M.Vert) (hd : Disjoint Z B)
    (hb : 6 * Z.card + 12 ≤ inducedEdges M.Y Z + ∑ i ∈ Z, (M.load i + degIn M.Y B i)) :
    M.potential (univ \ (Z ∪ B)) + (∑ i ∈ B, (M.load i : ℤ)) + inducedEdges M.Y B ≤
      6 * (B.card : ℤ) - 1 := by
  have ht := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2 (Z ∪ B)
  rw [edge_add _ _ _ hd,sum_union hd,card_union_of_disjoint hd,← Nat.cast_sum] at ht
  rw [sum_add_distrib] at hb
  have := upper M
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
  let T := ((↑(∅ : Finset M.Vert) : Set M.Vert)ᶜ)
  let e : (M.Y.induce T) ≃g M.Y :=
    { toEquiv := ⟨Subtype.val,fun i => ⟨i,by simp [T]⟩,fun _ => rfl,fun _ => rfl⟩
      map_rel_iff' := Iff.rfl }
  exact fail_iso e M.fails_loaded_caps fun _ => rfl

set_option maxHeartbeats 500000 in
private lemma omit_clique (B : Finset M.Vert) (a : M.Vert) (K : Finset M.Vert)
    (hc : B.card ≤ 3) (ha : a ∉ B)
    (hcl : M.Y.IsClique (K : Set M.Vert))
    (hk : ∀ i ∈ K, M.Y.Adj a i ∧ M.load a + degIn M.Y B a < M.load i + degIn M.Y B i)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i)) :
    FailsOff M (insert a B) (fun i => M.load i + degIn M.Y (insert a B) i -
      if i ∈ K then 1 else 0) := by
  classical
  let F := univ \ B
  let q := fun i => M.load i + degIn M.Y B i
  let g := fun i : ↥F => 10 - q i.val
  let G := M.Y.induce (F : Set M.Vert)
  let e : G ≃g M.Y.induce ((B : Set M.Vert)ᶜ) :=
    { toEquiv := ⟨fun i => ⟨i.val,(mem_sdiff.mp i.property).2⟩,
        fun i => ⟨i.val,mem_sdiff.mpr ⟨mem_univ _,i.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
      map_rel_iff' := Iff.rfl }
  have hG : GraphCapFails G g := by
    unfold FailsOff at hf
    exact fail_iso e hf fun _ => rfl
  let v : ↥F := ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩
  let S := univ.filter fun i : ↥F => i.val ∈ K
  have hq (i : M.Vert) : q i ≤ 8 := by
    have ht : degIn M.Y B i ≤ B.card := by rw [degIn_sum,← card_filter]; exact card_filter_le _ _
    have := load_five M i
    unfold q
    omega
  have ht := (master_short_token_and_clique_release M).1 F g v S hG
    (fun h => (hk a (mem_filter.mp h).2).1.ne rfl)
    (fun _ hi _ hj hne => hcl (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (fun h => hne (Subtype.ext h))) (by
        intro i hi
        obtain ⟨h₁,h₂⟩ := hk i.val (mem_filter.mp hi).2
        refine ⟨h₁,?_⟩
        change q a < q i.val at h₂
        change 10 - q i.val < 10 - q a
        have := hq a
        omega)
  let L := {i : ↥F | i ≠ v}
  let p := fun i => M.load i + degIn M.Y (insert a B) i - if i ∈ K then 1 else 0
  have he : (fun i : ↥L => (g i.val : ℤ) - if G.Adj v i.val ∧ i.val ∉ S then 1 else 0) =
      fun i => ((10 - p i.val.val : ℕ) : ℤ) := by
    funext i
    have hd : degIn M.Y (insert a B) i.val.val =
        degIn M.Y B i.val.val + bit M.Y a i.val.val := by
      rw [degIn_sum,sum_insert ha,add_comm,degIn_sum,bit_swap]
      rfl
    have hm : i.val ∈ S ↔ i.val.val ∈ K := by simp [S]
    have hr : G.Adj v i.val ↔ M.Y.Adj a i.val.val := Iff.rfl
    have := hq i.val.val
    unfold g q p at *
    simp only [hd,hm,hr]
    unfold bit
    by_cases h : i.val.val ∈ K
    · simp only [h,(hk _ h).1,↓reduceIte,not_true_eq_false,and_false]; omega
    · simp only [h,not_false_eq_true,and_true,↓reduceIte]
      split <;> omega
  change GraphCapFailsInt (G.induce L)
    (fun i => (g i.val : ℤ) - if G.Adj v i.val ∧ i.val ∉ S then 1 else 0) at ht
  rw [he] at ht
  let H := M.Y.induce ((↑(insert a B) : Set M.Vert)ᶜ)
  let j : (G.induce L) ≃g H :=
    { toEquiv :=
        { toFun := fun i => ⟨i.val.val,fun h => (mem_insert.mp h).elim
            (fun hi => i.property (Subtype.ext hi)) (mem_sdiff.mp i.val.property).2⟩
          invFun := fun i => ⟨⟨i.val,mem_sdiff.mpr ⟨mem_univ _,fun h => i.property (mem_insert_of_mem h)⟩⟩,
            fun h => i.property (mem_insert.mpr (Or.inl (congrArg Subtype.val h)))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  exact fail_iso j.symm (fail_int _ _ ht) fun _ => rfl

private lemma delete_two (r s : M.Vert) (h : r ≠ s) :
    FailsOff M {r,s} (fun i => M.load i + degIn M.Y {r,s} i) := by
  have h₁ := omit_clique M ∅ s ∅ (by simp) (by simp) (by simp) (by simp)
    (by simpa only [degIn_sum,sum_empty,add_zero] using initial M)
  have h₂ := omit_clique M {s} r ∅ (by simp) (by simp [h]) (by simp) (by simp)
    (by simpa using h₁)
  simpa using h₂

end

section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} (M : LoadedMinFailure D)

private lemma cascade (B K : Finset M.Vert) (hc : B.card ≤ 4) (hn : B.Nonempty)
    (hk : ∀ i ∈ K, ∃ j ∈ B, M.Y.Adj i j)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i - if i ∈ K then 1 else 0)) :
    ∃ A U : Finset M.Vert, U ⊆ A ∧ Disjoint A B ∧ A.card < M.verts.card ∧
      M.potential A + (∑ i ∈ B, (M.load i : ℤ)) + inducedEdges M.Y B ≤ 6 * (B.card : ℤ) - 1 ∧
      (∀ i, i ∉ B → M.demand i ≤ (degIn M.Y U i : ℤ) + (if i ∈ K then 1 else 0) → i ∈ U) := by
  classical
  let q := fun i => M.load i + degIn M.Y B i - if i ∈ K then 1 else 0
  obtain ⟨F,Z,hd,hz,hp,h3,hbad⟩ := violation M B q hn hc (fun i => Nat.sub_le _ _) hf
  let A := univ \ (Z ∪ B)
  let U := univ \ (F ∪ B)
  have hdis : Disjoint A B := disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp hi).2 (mem_union_right _ hi')
  refine ⟨A,U,sdiff_subset_sdiff (Subset.refl _) (union_subset_union hz (Subset.refl _)),hdis,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := hn
    rw [← size_eq]
    exact card_lt_univ_of_notMem (x := i) fun h => disjoint_left.mp hdis h hi
  · have h := bad_potential M B Z (Disjoint.mono_left hz hd)
      (hbad.trans (Nat.add_le_add_left (sum_le_sum (fun i _ => Nat.sub_le _ _)) _))
    have hq : 0 ≤ ∑ i ∈ B, (M.load i : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
    unfold A
    omega
  intro i hi hl
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  have hp' := hp i ((mem_union.mp h).resolve_right hi)
  have hdeg : degIn M.Y F i + degIn M.Y B i + degIn M.Y U i = deg M.Y i := by
    have he : degIn M.Y (F ∪ B) i = degIn M.Y F i + degIn M.Y B i := by
      simp only [degIn_sum,sum_union hd]
    rw [← he]
    exact deg_compl _ _ _
  unfold q at hp'
  unfold LoadedMinFailure.demand at hl
  by_cases hK : i ∈ K
  · obtain ⟨j,hj,hij⟩ := hk i hK
    have hh := deg_mon M.Y (singleton_subset_iff.mpr hj) i
    rw [degIn_sum,sum_singleton,ite_eq_left hij] at hh
    simp only [hK,↓reduceIte] at hl hp'
    omega
  · simp only [hK,↓reduceIte] at hl hp'
    omega

private lemma one_deg {U : Finset M.Vert} {i j : M.Vert} (hj : j ∈ U)
    (h : M.Y.Adj i j) : 1 ≤ degIn M.Y U i := by
  have ht := deg_mon M.Y (singleton_subset_iff.mpr hj) i
  rwa [degIn_sum,sum_singleton,ite_eq_left h] at ht

private lemma two_deg {U : Finset M.Vert} {i j k : M.Vert} (hj : j ∈ U) (hk : k ∈ U)
    (hne : j ≠ k) (h : M.Y.Adj i j) (h' : M.Y.Adj i k) : 2 ≤ degIn M.Y U i := by
  have ht := deg_mon M.Y (insert_subset hj (singleton_subset_iff.mpr hk)) i
  rw [degIn_sum,sum_insert (by simp [hne]),sum_singleton,ite_eq_left h,ite_eq_left h'] at ht
  exact ht

end
end Marks

open Marks
section
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {x z y a b c i j r t : M.Vert}

private lemma lost (i : M.Vert) (B : Finset M.Vert) :
    degIn M.Y B i = (neigh M B i).card := by
  rw [degIn_sum,← card_filter]

private lemma patchOff {B K : Finset M.Vert}
    (hn : B.Nonempty) (hc : B.card ≤ 2)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i - if i ∈ K then 1 else 0))
    (hk : ∀ i ∈ K, 1 ≤ degIn M.Y B i) :
    ∃ Z q, Patch M Z q (dem M Z q) ∧ Disjoint Z B ∧
      12 ≤ over M q Z ∧
      over M q Z + M.potential (univ \ (Z ∪ B)) + (∑ i ∈ B, (M.load i : ℤ)) +
        ((Z ∩ K).card : ℤ) ≤ 11 + 6 * (B.card : ℤ) ∧
      (∀ i, q i = M.load i + degIn M.Y B i - if i ∈ K then 1 else 0) ∧
      ∀ i ∈ Z, dem M Z q i = M.demand i - (degIn M.Y (univ \ (Z ∪ B)) i : ℤ)
         - if i ∈ K then 1 else 0 := by
  classical
  let q := fun i => M.load i + degIn M.Y B i - if i ∈ K then 1 else 0
  let S := univ \ B
  have hq (i) : q i + (if i ∈ K then 1 else 0) = M.load i + degIn M.Y B i := by
    by_cases e : i ∈ K
    · have := hk _ e; simp [q,e]; omega
    · simp [q,e]
  have hd (i) := deg_compl M.Y B i
  have cap (i) : q i ≤ 7 := by
    have le : degIn M.Y B i ≤ B.card := by rw [lost]; exact card_filter_le _ _
    have := load_five M i
    have := hq i
    omega
  let he : subG M S ≃g M.Y.induce ((B : Set M.Vert)ᶜ) :=
    { toEquiv := ⟨fun i => ⟨i.val,(mem_sdiff.mp i.property).2⟩,
        fun i => ⟨i.val,mem_sdiff.mpr ⟨mem_univ _,i.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
      map_rel_iff' := Iff.rfl }
  obtain ⟨w,hw⟩ := hn
  obtain ⟨Z,hZ,_,lo,_,p⟩ := witness M S q (by
    rw [← size_eq]; exact card_lt_univ_of_notMem (x := w) fun h => (mem_sdiff.mp h).2 hw)
    (fun i _ => ⟨(cap i).trans (by decide),fun _ => (cap i).trans (by decide)⟩)
    (by
      intro i _
      have := hd i
      rw [lost (M := M) i (univ \ B)] at this
      have := hq i
      have : M.load i + deg M.Y i ≤ deg D i.val := M.load_le_deg_loss i
      unfold dem S
      omega) (fail_iso he hf (fun _ => rfl))
  have dis : Disjoint Z B := disjoint_left.mpr fun v hv => (mem_sdiff.mp (hZ hv)).2
  refine ⟨Z,q,p,dis,lo,?_,fun _ => rfl,?_⟩
  · have ht := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.2 (Z ∪ B)
    rw [edge_add _ _ _ dis,sum_union dis,card_union_of_disjoint dis] at ht
    have eq := sum_congr (s₁ := Z) rfl (fun i _ => hq i)
    rw [sum_add_distrib,sum_add_distrib,← card_filter,filter_mem_eq_inter] at eq
    unfold over
    simp only [← Nat.cast_sum] at ht ⊢
    have := upper M
    omega
  · intro i _
    have h := deg_compl M.Y (Z ∪ B) i
    have eq : degIn M.Y (Z ∪ B) i = degIn M.Y Z i + degIn M.Y B i := by
      simp only [degIn_sum,sum_union dis]
    rw [eq,lost (M := M) i Z] at h
    have := hq i
    unfold dem LoadedMinFailure.demand
    split_ifs at * <;> omega

private lemma floor (M : LoadedMinFailure D) {S : Finset M.Vert}
    (h : S.card < M.verts.card) (hn : S.Nonempty) :
    (5 ≤ M.potential S) ∧ (3 ≤ S.card → 12 ≤ M.potential S) := by
  have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1 S hn h
  have := card_pos.mpr hn
  unfold excessCapK at *
  omega

private lemma lowComplement (hx : M.IsIsolatedUnit x) {S : Finset M.Vert}
    (h : S.card < M.verts.card) (hs : x ∈ S) (le : M.potential S ≤ 11) :
    S = {x} ∨ ∃ v, v ≠ x ∧ S = {x,v} ∧ 10 ≤ M.potential S ∧
      (M.IsCenterVert v → 11 ≤ M.potential S) := by
  classical
  have := (floor M h ⟨x,hs⟩).2
  have := card_pos.mpr (show S.Nonempty from ⟨x,hs⟩)
  by_cases he : S.card = 1
  · exact .inl ((eq_of_subset_of_card_le (singleton_subset_iff.mpr hs) (by simp [he])).symm)
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (S.erase x).card = 1 by rw [card_erase_of_mem hs];omega)
  have nv : v ≠ x := (mem_erase.mp (hv.symm ▸ mem_singleton_self v : v ∈ S.erase x)).1
  refine .inr ⟨v,nv,by rw [← hv,insert_erase hs],?_⟩
  have eq := potInsert (M := M) M.demand (notMem_erase x S)
  rw [insert_erase hs,hv,show M.demand x = 1 from hx.1] at eq
  have one := potInsert (M := M) M.demand (notMem_empty v)
  simp [neigh,pot,emptyEdges] at one
  change M.potential S = M.potential {v} + _ + _ - _ at eq
  have pos := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).1
  unfold LoadedMinFailure.potential LoadedMinFailure.IsCenterVert at *
  by_cases e : M.Y.Adj x v
  · have := show M.demand v ≠ 1 from fun h => hx.2 v h e
    simp [neigh,filter_singleton,e] at eq
    omega
  · simp [neigh,filter_singleton,e] at eq
    omega


-- The two roots of the residual edge both release the double and its leaf.
private structure Tail (M : LoadedMinFailure D) (b c z y : M.Vert) : Prop where
  bc : M.Y.Adj b c
  bz : M.Y.Adj b z
  cz : M.Y.Adj c z
  zy : M.Y.Adj z y
  byne : b ≠ y
  cyne : c ≠ y
  bymiss : ¬ M.Y.Adj b y
  cymiss : ¬ M.Y.Adj c y

private lemma Tail.rev (l : Tail M b c z y) : Tail M c b z y :=
  ⟨l.bc.symm,l.cz,l.bz,l.zy,l.cyne,l.byne,l.cymiss,l.bymiss⟩

private lemma Tail.block (l : Tail M b c z y) {d : M.Vert → ℤ}
    (db : d b = 1) (dc : d c = 1) (dz : d z = 2) (dy : d y = 1) :
    Block M d {b,c,z,y} b := by
  classical
  constructor
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;>
      simp [neigh,filter_insert,filter_singleton,l.bc,l.bc.symm,l.bz,l.bz.symm,l.cz,
        l.cz.symm,l.zy,l.zy.symm,l.bymiss,l.cymiss,mt Adj.symm l.bymiss,mt Adj.symm l.cymiss,
        db,dc,dz,dy,l.bc.ne,l.byne,l.cyne,l.bz.ne,l.cz.ne]
  · intro A step
    simp only [insert_subset_iff,singleton_subset_iff]
    have h1 := step b (by simp) (by simp [db])
    have h2 := step c (by simp) (by
      have := one_deg M h1 l.bc.symm
      rw [lost] at this
      rw [dc]; split <;> omega)
    have h3 := step z (by simp) (by
      have := two_deg M h1 h2 l.bc.ne l.bz.symm l.cz.symm
      rw [lost] at this
      rw [dz]; split <;> omega)
    exact ⟨h1,h2,h3,step y (by simp) (by
      have := one_deg M h3 l.zy.symm
      rw [lost] at this
      rw [dy]; split <;> omega)⟩

private lemma extLarge (l : Tail M b c z y) {S : Finset M.Vert} {q : M.Vert → ℕ}
    {d : M.Vert → ℤ} (p : Patch M S q d) (m : MinSet M S {b,c,z,y} d 0)
    (db : d b = 1) (dc : d c = 1) (dz : d z = 2) (dy : d y = 1) :
    q b = 9 ∨ (q b ≤ 3 ∧ ∃ E : Finset M.Vert, 6 ≤ E.card ∧ M.Y.IsClique (E : Set M.Vert) ∧
      ∀ v ∈ E, v ∈ S ∧ v ∉ ({b,c,z,y} : Finset M.Vert) ∧ M.Y.Adj b v) := by
  classical
  let U : Finset M.Vert := {b,c,z,y}
  let E := extN M S U b
  have hb : b ∈ U := by simp [U]
  have ⟨hq,hcl⟩ := boundary p (l.block db dc dz dy) m
    (card_pos.mpr ⟨b,m.sub hb⟩) hb (.inl (Nat.zero_le _)) (.inl (Nat.zero_le _))
  have H := extCard p m.sub hb db
  have degB : (neigh M U b).card = 2 := by
    simp [U,neigh,filter_insert,filter_singleton,l.bc,l.bz,l.bymiss,l.cz.ne]
  change E.card + (neigh M U b).card + q b = 11 at H
  by_cases zero : E.card = 0
  · left; omega
  have sub : E ⊆ S := fun _ hv => (memExt.mp hv).1
  have cost := cliqueCost p sub hcl hq
  have hlt := m.lt (S \ E) sdiff_subset (fun v hv =>
    mem_sdiff.mpr ⟨m.sub hv,fun e => (memExt.mp e).2.1 hv⟩) (Nat.zero_le _) (by
      rw [card_sdiff_of_subset sub]; have := card_le_card sub; omega)
  have le : q b ≤ 3 := by
    have h : E.card ≤ 9 := by omega
    generalize E.card = n at *
    interval_cases n <;> norm_num [Nat.choose] at cost <;> omega
  exact .inr ⟨le,E,by omega,hcl,fun v hv =>
    ⟨(memExt.mp hv).1,(memExt.mp hv).2.1,(memExt.mp hv).2.2.symm⟩⟩

private lemma largeSide (l : Tail M b c z y) {S : Finset M.Vert} {q : M.Vert → ℕ}
    {d : M.Vert → ℤ} (p : Patch M S q d) (h : {b,c,z,y} ⊆ S)
    (H : pot M d S ≤ 16)
    (db : d b = 1) (dc : d c = 1) (dz : d z = 2) (dy : d y = 1) :
    ∃ E : Finset M.Vert, 6 ≤ E.card ∧ M.Y.IsClique (E : Set M.Vert) ∧
      ∀ v ∈ E, v ∈ S ∧ v ∉ ({b,c,z,y} : Finset M.Vert) ∧
        (M.Y.Adj b v ∨ M.Y.Adj c v) := by
  classical
  obtain ⟨T,ht,q,P,m,le⟩ := minBlock p (l.block db dc dz dy).deg h (Subset.refl _) h
  have e : ({b,c,z,y} : Finset M.Vert) = {c,b,z,y} := by rw [insert_comm]
  have m' := m
  rw [e] at m'
  rcases extLarge l P m db dc dz dy with h1|⟨_,E,sz,cl,g⟩
  · rcases extLarge l.rev P m' dc db dz dy with h2|⟨_,E,sz,cl,g⟩
    · exfalso
      have sub := m.sub
      simp only [insert_subset_iff,singleton_subset_iff] at sub
      have h3 := potErase P sub.1
      have h4 := potInsert (M := M) d (notMem_erase c (T.erase b))
      have h5 := neighInsert M ((T.erase b).erase c) c c (notMem_erase _ _)
      have ic := mem_erase.mpr ⟨l.bc.ne.symm,sub.2.1⟩
      rw [insert_erase ic] at h4 h5
      have h6 := neighInsert M (T.erase b) c b (notMem_erase _ _)
      rw [insert_erase sub.1,ite_eq_left l.bc] at h6
      have h7 := P.eq c sub.2.1
      unfold dem at h7
      simp at h5
      let R := (T.erase b).erase c
      have hh : ({z,y} : Finset M.Vert) ⊆ R := by
        exact insert_subset (mem_erase.mpr ⟨l.cz.ne',mem_erase.mpr ⟨l.bz.ne',sub.2.2.1⟩⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨l.cyne.symm,mem_erase.mpr ⟨l.byne.symm,sub.2.2.2⟩⟩))
      have sz := card_le_card hh
      rw [card_pair l.zy.ne] at sz
      have H' : pot M d R ≤ 9 := by unfold R; omega
      have n : R.card = 2 := by
        have := (P.floor R ((erase_subset _ _).trans (erase_subset _ _))).2
        omega
      rw [← eq_of_subset_of_card_le hh (by simp [l.zy.ne,n])] at H'
      simp [pot,l.zy.ne,dz,dy,clique_edges M.Y {z,y} (by simp [l.zy])] at H'
    · rw [e]
      exact ⟨E,sz,cl,fun v hv => ⟨ht (g v hv).1,(g v hv).2.1,.inr (g v hv).2.2⟩⟩
  · exact ⟨E,sz,cl,fun v hv => ⟨ht (g v hv).1,(g v hv).2.1,.inl (g v hv).2.2⟩⟩


-- Delete x with the whole triangle exempted. A cheaper neighbor of
-- a triangle member would then release at least a residual unit edge.
private lemma positive (_hx : M.IsIsolatedUnit x) (h0 : M.load x = 0)
    {A : Finset M.Vert} (sz : A.card = 3) (cl : M.Y.IsClique (A : Set M.Vert))
    (sub : ∀ v ∈ A, M.IsDoubleVert v ∧ M.Y.Adj x v)
    (pos : ∀ v ∈ A, 0 < M.load v)
    (ib : b ∈ A) (s : M.Vert) (ns : s ≠ x) (sb : M.Y.Adj s b) :
    M.load b ≤ M.load s + (if M.Y.Adj s x ∧ s ∉ A then 1 else 0) := by
  classical
  have hf := omit_clique M ∅ x A (by simp) (by simp) cl
    (fun v hv => ⟨(sub v hv).2,by simpa [degIn_sum,h0] using pos v hv⟩)
    (by simpa [degIn_sum] using initial M)
  rw [insert_empty_eq] at hf
  obtain ⟨Z,q,p,dis,lo,le,eq,dems⟩ := patchOff (B := {x}) (K := A)
    (by simp) (by simp) hf (fun v hv => one_deg M (mem_singleton_self _) (sub v hv).2.symm)
  let S := univ \ (Z ∪ {x})
  have iz (v) (nv : v ≠ x) : v ∈ Z := by
    by_contra n
    have hs : v ∈ S := by simp [S,n,nv]
    have sm : S.card < M.verts.card := by
      rw [← size_eq]; exact card_lt_univ_of_notMem (x := x) (by simp [S])
    have h := (floor M sm ⟨v,hs⟩).1
    change _ + M.potential S + _ + _ ≤ _ at le
    simp only [card_singleton,sum_singleton] at le
    have card : S.card ≤ 1 := by
      have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1 S ⟨v,hs⟩ sm
      unfold excessCapK at this; omega
    have subA : A ⊆ S ∪ (Z ∩ A) := by
      intro u hu
      by_cases e : u ∈ Z <;> simp [S,e,hu,(sub _ hu).2.ne']
    have := (card_le_card subA).trans (card_union_le _ _)
    omega
  have ia (v) (hv : v ∈ A) := iz v (sub v hv).2.ne'
  have H : pot M (dem M Z q) Z ≤ 14 := by
    rw [p.total]
    rw [inter_eq_right.mpr (show A ⊆ Z from fun v hv => ia v hv),sz,card_singleton] at le
    have : S = ∅ := by
      ext v
      by_cases e : v = x
      · simp [S,e]
      · simp [S,iz v e]
    unfold S at this
    rw [this] at le
    simp [LoadedMinFailure.potential,emptyEdges] at le
    omega
  obtain ⟨c,hcc⟩ := card_pos.mp (show 0 < ((A.erase b).erase s).card by
    by_cases e : s ∈ A.erase b
    · rw [card_erase_of_mem e,card_erase_of_mem ib,sz]; decide
    · rw [erase_eq_of_notMem e,card_erase_of_mem ib,sz]; decide)
  obtain ⟨cs,hc1⟩ := mem_erase.mp hcc
  obtain ⟨cb,hc⟩ := mem_erase.mp hc1
  have bc := cl ib hc cb.symm
  have du (v) (hv : v ∈ A) : dem M Z q v = 1 := by
    have empty : univ \ (Z ∪ {x}) = ∅ := by
      ext w
      by_cases e : w = x
      · simp [e]
      · simp [iz w e]
    rw [dems v (ia v hv),empty]
    simp [degIn_sum,hv,show M.demand v = 2 from (sub v hv).1]
  have block : Block M (dem M Z q) {b,c} b := by
    constructor
    · intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with h|h <;> subst v <;> simp [neigh,filter_insert,filter_singleton,bc,bc.symm,du b ib,du c hc]
    · intro E step
      have h := step b (by simp) (by simp [du _ ib])
      exact insert_subset h (singleton_subset_iff.mpr (step c (by simp) (by
        have := one_deg M h bc.symm; rw [lost] at this
        rw [du _ hc]; split <;> omega)))
  have load (v) : q v = M.load v + if M.Y.Adj v x ∧ v ∉ A then 1 else 0 := by
    rw [eq,degIn_sum,sum_singleton]
    by_cases e : v ∈ A
    · simp [e,(sub v e).2.symm]
    · simp [e]
  rw [← load]
  suffices q b ≤ q s by simpa [load b,ib] using this
  by_contra! hlt
  obtain ⟨E,hE,subE,leE⟩ := singleTest p block
    (insert_subset (ia b ib) (singleton_subset_iff.mpr (ia c hc)))
    (mem_insert_self _ _) (iz s ns) (by simp [sb.ne,cs.symm]) sb
    (fun v _ _ _ => by rw [load]; have := load_five M v; split <;> omega) hlt
  have he := p.floor E (hE.trans (erase_subset _ _))
  have hc := card_le_card subE
  rw [card_pair bc.ne] at hc
  rcases he with ⟨h1,h2⟩
  omega


private lemma restricted (hx : M.IsIsolatedUnit x)
    (ia : i ≠ a) (miss : ¬ M.Y.Adj i a) (xi : M.Y.Adj x i) (xa : M.Y.Adj x a) :
    ∃ S q, over M q S ≤ 18 - (M.load i : ℤ) - M.load a ∧ Patch M S q (fun v => M.demand v - if M.Y.Adj x v then 1 else 0) ∧
      (∀ v, v ∈ S ↔ v ≠ x ∧ v ≠ i ∧ v ≠ a) ∧
      ∀ v ∈ S, q v = M.load v + ((if M.Y.Adj i v then 1 else 0) +
        (if M.Y.Adj a v then 1 else 0)) := by
  classical
  obtain ⟨R,rH,_,hr,hq⟩ := (residual_unit_leaf_potential M).2.2 x i a hx ia miss xi xa
  let q := fun v => M.load v + ((if M.Y.Adj i v then 1 else 0) + (if M.Y.Adj a v then 1 else 0))
  have eq (v : R.FVert) : q v.val = R.charge v := (hq v).symm
  let d := fun v => M.demand v - if M.Y.Adj x v then 1 else 0
  have demEq (v) : dem M R.fVerts q v = d v := by
    have H : R.fVerts = ((univ.erase x).erase i).erase a := by
      ext w; simp [hr]; tauto
    have h := demErase (M := M) (q := boost M (boost M M.load x) i)
      (mem_erase.mpr ⟨ia.symm,mem_erase.mpr ⟨xa.ne',mem_univ a⟩⟩) v
    rw [demErase (mem_erase.mpr ⟨xi.ne',mem_univ i⟩),demErase (mem_univ x)] at h
    unfold d LoadedMinFailure.demand dem q at *
    rw [H]
    unfold boost at h
    rw [← degAll] at h
    split_ifs at * <;> omega
  have de (v : R.FVert) : d v.val = R.cDemand v := by
    rw [← demEq,← demDegree M q _ v,eq]; rfl
  refine ⟨R.fVerts,q,?_,⟨R.proper,?_,?_,?_,fun v _ => demEq v,?_⟩,hr,fun _ _ => rfl⟩
  · have he : over M q R.fVerts = R.H := by
      unfold over ProperChargedRestriction.H
      rw [← sum_attach R.fVerts (fun v => (q v : ℤ))]
      simp only [eq,attach_eq_univ]
      rfl
    have := upper M; omega
  · intro v hv; rw [eq ⟨v,hv⟩]; exact R.charge_le_ten _
  · intro v hv; change d v ≤ _; rw [de ⟨v,hv⟩]
    have h := R.charge_le_deg_loss ⟨v,hv⟩
    unfold ProperChargedRestriction.cDemand
    change (deg R.F ⟨v,hv⟩ : ℤ) + _ - 10 ≤ _
    change R.charge ⟨v,hv⟩ + deg R.F ⟨v,hv⟩ ≤ deg D v.val at h
    omega
  · intro v hv; change 1 ≤ d v; rw [de ⟨v,hv⟩]; exact R.pos_demands _
  · change ∀ A : Finset R.FVert, ¬ PaysDemands R.F A (fun v => d v.val)
    rw [show (fun v : R.FVert => d v.val) = R.cDemand from funext de]
    exact R.nonpaying

private lemma Tail.floor (l : Tail M b c z y) {S : Finset M.Vert} {q : M.Vert → ℕ}
    {d : M.Vert → ℤ} (p : Patch M S q d) (h : {b,c,z,y} ⊆ S)
    (db : d b = 1) (dc : d c = 1) (dz : d z = 2) (dy : d y = 1)
    (H : pot M d S ≤ 13) (hc : pot M d S ≤ 12 ∨ 3 ≤ q b) : False := by
  classical
  have sz := card_le_card h
  simp [l.bc.ne,l.bz.ne,l.cz.ne,l.byne,l.cyne,l.zy.ne] at sz
  simp only [insert_subset_iff,singleton_subset_iff] at h
  have min (A) (ha : A ⊆ S) (lo : 4 ≤ A.card) (up : A.card ≤ 7) : 14 ≤ pot M d A := by
    have hl : (A.card : ℤ) ≤ ∑ v ∈ A, d v := by
      simpa using sum_le_sum (s := A) (f := fun _ => (1:ℤ)) (g := d)
        (fun v hv => p.pos v (ha hv))
    have := edge_le M.Y A
    unfold pot
    generalize A.card = n at *
    interval_cases n <;> norm_num [Nat.choose] at * <;> omega
  have big : 9 ≤ S.card := by
    by_contra! hn
    have h8 : S.card = 8 := by
      by_contra! h'; have := min S Subset.rfl sz (by omega); omega
    have hh := min (S.erase y) (erase_subset _ _) (by rw [card_erase_of_mem h.2.2.2,h8]; decide)
      (by rw [card_erase_of_mem h.2.2.2,h8])
    have le : neigh M (S.erase y) y ⊆ ((S.erase y).erase b).erase c := by
      intro w hw
      obtain ⟨hw,e⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨fun eq => l.cymiss (eq ▸ e.symm),
        mem_erase.mpr ⟨fun eq => l.bymiss (eq ▸ e.symm),hw⟩⟩
    have H1 := card_le_card le
    rw [card_erase_of_mem (mem_erase.mpr ⟨l.bc.ne',mem_erase.mpr ⟨l.cyne,h.2.1⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨l.byne,h.1⟩),card_erase_of_mem h.2.2.2,h8] at H1
    have := potInsert (M := M) d (notMem_erase y S)
    rw [insert_erase h.2.2.2] at this
    omega
  let R := p.restrict
  have eq : R.H = pot M d S := (patchH p).trans p.total.symm
  have de (v : R.FVert) : R.cDemand v = d v.val := by
    change (deg (subG M S) v : ℤ) + q v.val - 10 = _
    exact (demDegree M q S v).trans (p.eq _ v.2)
  let B : R.FVert := ⟨b,h.1⟩
  let C : R.FVert := ⟨c,h.2.1⟩
  have ub : R.IsCUnit B := (de B).trans db
  have uc : R.IsCUnit C := (de C).trans dc
  rcases hc with hc|hc
  · have := (p.floor S Subset.rfl).2 (by omega)
    let Z : R.FVert := ⟨z,h.2.2.1⟩
    exact (excess_twelve_unit_cliques_and_double_indep M R (by omega)).2 Z B C
      ((de Z).trans dz) ub uc l.bz.symm l.cz.symm l.bc
  · have le : q b ≤ 2 := ((charged_unit_edge_four_active_neighbors M R big).1
      (by omega) B C ub uc l.bc).1
    omega


private structure Frame (M : LoadedMinFailure D) (x z y a b c : M.Vert) : Prop where
  iso : M.IsIsolatedUnit x
  low : M.IsLowCenter z
  unit : M.IsUnitVert y
  yx : y ≠ x
  xz : M.Y.Adj x z
  tail : Tail M b c z y
  da : M.IsDoubleVert a
  db : M.IsDoubleVert b
  dc : M.IsDoubleVert c
  xa : M.Y.Adj x a
  xb : M.Y.Adj x b
  xc : M.Y.Adj x c
  ab : M.Y.Adj a b
  ac : M.Y.Adj a c

-- Releasing x and b also releases c, z and y. Remove x from the
-- complementary set and use the two-mark restriction to bound its potential.
private lemma noMarks (l : Frame M x z y a b c)
    (xi : M.Y.Adj x i) (ia : i ≠ a) (miss : ¬ M.Y.Adj i a)
    (B : Finset M.Vert) (hc : B.card ≤ 4) (ai : a ∈ B) (ii : i ∈ B)
    (nx : x ∉ B) (nb : b ∉ B) (nc : c ∉ B) (nz : z ∉ B) (ny : y ∉ B)
    (hf : FailsOff M B (fun v => M.load v + degIn M.Y B v -
      if v ∈ ({x,b} : Finset M.Vert) then 1 else 0))
    (cost : 6 * (B.card : ℤ) ≤ 18 + (∑ i ∈ B, (M.load i : ℤ)) + inducedEdges M.Y B ∨
      (6 * (B.card : ℤ) ≤ 19 + (∑ i ∈ B, (M.load i : ℤ)) + inducedEdges M.Y B ∧
        1 ≤ M.load b ∧ ∃ s ∈ B, s ≠ a ∧ s ≠ i ∧ M.Y.Adj b s)) : False := by
  classical
  obtain ⟨A,U,sub,dis,_,hp,step⟩ := Marks.cascade M B {x,b} hc ⟨_,ai⟩ (by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨_,ai,l.xa⟩
    · exact ⟨_,ai,l.ab.symm⟩) hf
  have hx := step x nx (by simp [show M.demand x = 1 from l.iso.1])
  have hb := step b nb (by
    have := one_deg M hx l.xb.symm
    simp [show M.demand b = 2 from l.db];omega)
  have h := l.tail
  have hC := step c nc (by
    have := two_deg M hx hb l.xb.ne l.xc.symm h.bc.symm
    rw [show M.demand c = 2 from l.dc]; split <;> omega)
  have hz := step z nz (by
    have := deg_mon M.Y (insert_subset hx (insert_subset hb (singleton_subset_iff.mpr hC))) z
    rw [degIn_sum,sum_insert (by simp [l.xb.ne,l.xc.ne]),sum_insert (by simp [h.bc.ne]),sum_singleton,ite_eq_left l.xz.symm,ite_eq_left h.bz.symm,ite_eq_left h.cz.symm] at this
    rw [show M.demand z = 3 from l.low]; split <;> omega)
  have hy := step y ny (by
    have := one_deg M hz h.zy.symm
    rw [show M.demand y = 1 from l.unit]; split <;> omega)
  obtain ⟨S,q,_,p,mem,ch⟩ := restricted l.iso ia miss xi l.xa
  let T := A.erase x
  have ts : T ⊆ S := by
    intro v hv
    obtain ⟨n,hv⟩ := mem_erase.mp hv
    exact (mem v).mpr ⟨n,fun e => disjoint_left.mp dis hv (e.symm ▸ ii),
      fun e => disjoint_left.mp dis hv (e.symm ▸ ai)⟩
  have inc : ({b,c,z,y} : Finset M.Vert) ⊆ T :=
    insert_subset (mem_erase.mpr ⟨l.xb.ne',sub hb⟩) (insert_subset
      (mem_erase.mpr ⟨l.xc.ne',sub hC⟩) (insert_subset (mem_erase.mpr ⟨l.xz.ne',sub hz⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨l.yx,sub hy⟩))))
  have sz := card_le_card inc
  simp [h.bc.ne,h.bz.ne,h.cz.ne,h.zy.ne,h.byne,h.cyne] at sz
  let d := fun v => M.demand v - if M.Y.Adj x v then 1 else 0
  have tel : M.potential A = pot M d T + 5 := by
    have e := potInsert (M := M) M.demand (notMem_erase x A)
    rw [insert_erase (sub hx),show M.demand x = 1 from l.iso.1] at e
    change pot M M.demand A = _
    rw [e]
    unfold pot d T neigh
    rw [sum_sub_distrib,card_filter]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    omega
  have le : pot M d T ≤ 13 := by rcases cost with g|⟨g,_⟩ <;> omega
  obtain ⟨q',P,incq⟩ := shrinkSmall p ts sz (by exact le.trans (by decide))
  have db : d b = 1 := by simp [d,l.xb,show M.demand b = 2 from l.db]
  apply h.floor P inc db (by simp [l.xc,show M.demand c = 2 from l.dc])
    (by simp [l.xz,show M.demand z = 3 from l.low])
    (by simp [l.iso.2 y l.unit,show M.demand y = 1 from l.unit]) le
  rcases cost with g|⟨g,lb,s,si,sa,sne,bs⟩
  · left; change pot M d T ≤ 12; omega
  right
  have ib := inc (mem_insert_self _ _)
  have is : s ∈ S := (mem s).mpr ⟨fun e => nx (e ▸ si),sne,sa⟩
  have dif := diffNeigh M ts b
  have ns : s ∉ T := fun hs => disjoint_left.mp dis (mem_of_mem_erase hs) si
  have hi : 1 ≤ (neigh M (S \ T) b).card :=
    card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_sdiff.mpr ⟨is,ns⟩,bs⟩⟩
  have h1 := p.eq b (ts ib)
  have h2 := P.eq b ib
  unfold dem at h1 h2
  rw [ch b (ts ib),ite_eq_left l.ab] at h1
  omega


private structure Extra (M : LoadedMinFailure D) (x z y a b c i : M.Vert) : Prop where
  xi : M.Y.Adj x i
  ai : a ≠ i
  bi : b ≠ i
  ci : c ≠ i
  zi : z ≠ i
  yi : y ≠ i
  miss : ¬ M.Y.Adj i a

private lemma zero (l : Frame M x z y a b c) (e : Extra M x z y a b c i)
    (ha : M.load a = 0) (ya : y ≠ a) (za : z ≠ a) : M.load b = 0 := by
  classical
  by_contra! hn
  have hf := omit_clique M ∅ i ∅ (by simp) (by simp) (by simp) (by simp)
    (by simpa [degIn_sum] using initial M)
  have g := omit_clique M {i} a {x,b} (by simp) (by simp [e.ai]) (by simp [l.xb])
    (by
      have := one_deg M (mem_singleton_self _) e.xi
      have eq : degIn M.Y {i} a = 0 := by
        rw [degIn_sum,sum_singleton,ite_eq_right (mt Adj.symm e.miss)]
      simp only [mem_insert,mem_singleton]
      rintro v (rfl|rfl)
      · exact ⟨l.xa.symm,by omega⟩
      · exact ⟨l.ab,by omega⟩) (by simpa using hf)
  apply noMarks l e.xi e.ai.symm e.miss {a,i} (by simp [e.ai]) (by simp) (by simp)
    (by simp [l.xa.ne,e.xi.ne]) (by simp [l.ab.ne',e.bi]) (by simp [l.ac.ne',e.ci])
    (by simp [za,e.zi]) (by simp [ya,e.yi]) g
  left; simp [e.ai]; omega

-- If s misses a, first test three independent marks. When both opposite
-- vertices see s, their triangle with s pays for using a fourth mark.
private lemma contact (l : Frame M x z y a b c) (e : Extra M x z y a b c i)
    (f : Extra M x z y a b c j) (ij : M.Y.Adj i j)
    (za : z ≠ a) (ya : y ≠ a)
    (s : M.Vert) (sx : s ≠ x) (sz : s ≠ z) (sy : s ≠ y) (sa : s ≠ a) (sc : s ≠ c)
    (si : s ≠ i) (sj : s ≠ j) (bs : M.Y.Adj b s)
    (load : M.load a = 0 ∨ (M.load a = 1 ∧ M.load b = 1 ∧ 1 ≤ M.load s)) :
    M.Y.Adj a s := by
  classical
  by_contra mis
  have lim (k) (w : Extra M x z y a b c k) : M.load k + M.load a ≤ 5 := by
    obtain ⟨S,q,H,p,mem,ch⟩ := restricted l.iso w.ai.symm w.miss w.xi l.xa
    have ib := (mem b).mpr ⟨l.xb.ne',w.bi,l.ab.ne'⟩
    have ic := (mem c).mpr ⟨l.xc.ne',w.ci,l.ac.ne'⟩
    have iz := (mem z).mpr ⟨l.xz.ne',w.zi,za⟩
    have iy := (mem y).mpr ⟨l.yx,w.yi,ya⟩
    by_contra! hn
    rw [← p.total] at H
    have lt : pot M (fun v => M.demand v - if M.Y.Adj x v then 1 else 0) S ≤ 12 := by omega
    exact l.tail.floor p (insert_subset ib (insert_subset ic (insert_subset iz
      (singleton_subset_iff.mpr iy)))) (by simp [l.xb,show M.demand b = 2 from l.db])
      (by simp [l.xc,show M.demand c = 2 from l.dc]) (by simp [l.xz,show M.demand z = 3 from l.low])
      (by simp [l.iso.2 y l.unit,show M.demand y = 1 from l.unit]) (lt.trans (by decide)) (.inl lt)
  have three (k) (w : Extra M x z y a b c k) (sk : s ≠ k)
      (hf : FailsOff M {a,k,s} (fun v => M.load v + degIn M.Y {a,k,s} v -
          if v ∈ ({x,b} : Finset M.Vert) then 1 else 0)) : False := by
    apply noMarks l w.xi w.ai.symm w.miss {a,k,s} (by simp [w.ai,sa.symm,sk.symm])
      (by simp) (by simp) (by simp [l.xa.ne,w.xi.ne,sx.symm])
      (by simp [l.ab.ne',w.bi,bs.ne]) (by simp [l.ac.ne',w.ci,sc.symm])
      (by simp [za,w.zi,sz.symm]) (by simp [ya,w.yi,sy.symm]) hf
    left; simp [w.ai,sa.symm,sk.symm];omega
  have touch (k) (w : Extra M x z y a b c k) (sk : s ≠ k) : M.Y.Adj s k := by
    by_contra miss
    have hf := three_marks M a k s b {x} w.ai sa sk (mt Adj.symm w.miss) mis
      (mt Adj.symm miss) (by have := lim k w; have := load_five M s;omega)
      (by simp) (by simp [l.xa.symm,w.xi.symm]) l.ab.ne' w.bi (by simp [l.xb.ne'])
      bs (.inl l.ab)
    apply three k w sk
    convert! hf using 1
    funext v
    rw [degIn_sum,sum_insert (by simp [w.ai,sa.symm]),sum_insert (by simp [sk.symm]),sum_singleton]
    simp only [mem_insert,mem_singleton,Marks.bit,show M.Y.Adj v a ↔ M.Y.Adj a v from ⟨Adj.symm,Adj.symm⟩, show M.Y.Adj v k ↔ M.Y.Adj k v from ⟨Adj.symm,Adj.symm⟩, show M.Y.Adj v s ↔ M.Y.Adj s v from ⟨Adj.symm,Adj.symm⟩]
    by_cases h : v = x
    · subst v; simp [l.xb.ne,add_assoc]
    · simp [h,add_assoc]
  rcases load with ha|⟨ha,hb,hs⟩
  · apply three i e si
    apply omit_clique M {i,s} a {x,b} (by simp [si.symm]) (by simp [e.ai,sa.symm]) (by simp [l.xb])
    · have eq : degIn M.Y {i,s} a = 0 := by
        rw [degIn_sum,sum_insert (by simp [si.symm]),sum_singleton,ite_eq_right mis,
          ite_eq_right (mt Adj.symm e.miss)]
      simp only [mem_insert,mem_singleton]
      rintro v (rfl|rfl)
      · exact ⟨l.xa.symm,by have := one_deg M (show i ∈ ({i,s} : Finset M.Vert) by simp) e.xi;omega⟩
      · exact ⟨l.ab,by have := one_deg M (show s ∈ ({i,s} : Finset M.Vert) by simp) bs;omega⟩
    · exact delete_two M i s si.symm
  have esi := touch i e si
  have esj := touch j f sj
  let B : Finset M.Vert := {s,i,j}
  have na : a ∉ B := by simp [B,sa.symm,e.ai,f.ai]
  have eq : degIn M.Y B a = 0 := by
    rw [degIn_sum,sum_insert (by simp [si,sj]),sum_insert (by simp [ij.ne]),sum_singleton,
      ite_eq_right mis,ite_eq_right (mt Adj.symm e.miss),ite_eq_right (mt Adj.symm f.miss)]
    rfl
  have hf : FailsOff M B (fun v => M.load v + degIn M.Y B v) := by
    simpa [B] using omit_clique M {i,j} s ∅ (by simp [ij.ne]) (by simp [si,sj])
      (by simp) (by simp) (delete_two M i j ij.ne)
  have g := omit_clique M B a {x,b} (by simp [B,si,sj,ij.ne]) na (by simp [l.xb])
    (by
      simp only [mem_insert,mem_singleton]
      rintro v (rfl|rfl)
      · exact ⟨l.xa.symm,by have := two_deg M (U := B) (by simp [B]) (by simp [B]) ij.ne e.xi f.xi;omega⟩
      · exact ⟨l.ab,by have := one_deg M (U := B) (by simp [B]) bs;omega⟩) hf
  have card : B.card = 3 := by simp [B,si,sj,ij.ne]
  apply noMarks l e.xi e.ai.symm e.miss (insert a B) (by rw [card_insert_of_notMem na,card])
    (by simp) (by simp [B]) (by simp [B,l.xa.ne,e.xi.ne,f.xi.ne,sx.symm])
    (by simp [B,l.ab.ne',e.bi,f.bi,bs.ne]) (by simp [B,l.ac.ne',e.ci,f.ci,sc.symm])
    (by simp [B,za,e.zi,f.zi,sz.symm]) (by simp [B,ya,e.yi,f.yi,sy.symm]) g
  right
  refine ⟨?_,hb.ge,s,by simp [B],sa,si,bs⟩
  rw [card_insert_of_notMem na,sum_insert na,edgeInsert M B a na,
    clique_edges M.Y B (by simp [B,esi,esj,ij]),card]
  simp [B,si,sj,ij.ne]
  omega


-- Suppress the common clique {x,r,t}. The budget forces the minimal
-- failure to retain every other vertex outside the two marks.
private lemma core (l : Frame M x z y a b c) {w : M.Vert}
    (e : Extra M x z y a b c w) (za : z ≠ a) (ya : y ≠ a)
    (ir : M.IsCenterVert r) (it : M.IsCenterVert t)
    (xr : M.Y.Adj x r) (xt : M.Y.Adj x t) (rt : M.Y.Adj r t)
    (zr : z ≠ r) (zt : z ≠ t)
    (ar : M.Y.Adj a r) (at' : M.Y.Adj a t)
    (wr : M.Y.Adj w r) (wt : M.Y.Adj w t)
    (xi : M.Y.Adj x i) (ia : i ≠ a) (iw : i ≠ w) (iy : i ≠ y) (ib : i ≠ b)
    (miss : ¬ M.Y.Adj b i) (eqLoad : M.load a = M.load b) :
    M.load a ≤ 1 ∧ ∃ E : Finset M.Vert, 6 ≤ E.card ∧ M.Y.IsClique (E : Set M.Vert) ∧
      ∀ v ∈ E, v ≠ x ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ z ∧ v ≠ y ∧
        (M.Y.Adj b v ∨ M.Y.Adj c v) := by
  classical
  let K : Finset M.Vert := {x,r,t}
  have hf := two_marks M w a K e.ai.symm e.miss (by simp [K,xr,xt,rt])
    (by simp [K,e.xi.symm,l.xa.symm,wr,wt,ar,at'])
  obtain ⟨Z,q,p,dis,lo,le,eq,dems⟩ := patchOff (B := {w,a}) (K := K)
    (by simp) (by simp [e.ai.symm]) hf (by
      intro v hv
      apply one_deg M (mem_insert_self _ _)
      simp only [K,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact e.xi
      · exact wr.symm
      · exact wt.symm)
  let S := univ \ (Z ∪ {w,a})
  have nx : x ∉ Z := by
    intro hx
    have h := p.pos x hx
    rw [dems x hx,show M.demand x = 1 from l.iso.1,ite_eq_left (show x ∈ K by simp [K])] at h
    omega
  have xs : x ∈ S := by simp [S,nx,e.xi.ne,l.xa.ne]
  have small : S.card < M.verts.card := by
    rw [← size_eq]; exact card_lt_univ_of_notMem (x := w) (by simp [S])
  rw [card_pair e.ai.symm,sum_insert (by simp [e.ai.symm]),sum_singleton] at le
  change over M q Z + M.potential S + _ + _ ≤ _ at le
  have only : S = {x} := by
    rcases lowComplement l.iso small xs (by omega) with h|⟨v,nv,h,low,high⟩
    · exact h
    exfalso
    have incl (s) (hs : s ∈ K) (ns : s ≠ x) (ne : s ≠ v) (ws : M.Y.Adj w s)
        (as' : M.Y.Adj a s) : s ∈ Z ∩ K := by
      refine mem_inter.mpr ⟨?_,hs⟩
      by_contra hn
      have : s ∈ S := by simp [S,hn,ws.ne',as'.ne']
      simp [h,ns,ne] at this
    by_cases ev : r = v
    · have := high (ev ▸ ir)
      have := card_pos.mpr (show (Z ∩ K).Nonempty from
        ⟨t,incl t (by simp [K]) xt.ne' (ev ▸ rt.ne') wt at'⟩)
      omega
    have hr := incl r (by simp [K]) xr.ne' ev wr ar
    by_cases ev' : t = v
    · have := high (ev' ▸ it)
      have := card_pos.mpr (show (Z ∩ K).Nonempty from ⟨r,hr⟩)
      omega
    have hh := card_le_card (insert_subset hr (singleton_subset_iff.mpr
      (incl t (by simp [K]) xt.ne' ev' wt at')))
    rw [card_pair rt.ne] at hh
    omega
  have mem (v) (n : v ≠ x) (n' : v ≠ w) (n'' : v ≠ a) : v ∈ Z := by
    by_contra hn
    have : v ∈ S := by simp [S,hn,n',n'']
    simp [only,n] at this
  have hr := mem r xr.ne' wr.ne' ar.ne'
  have ht := mem t xt.ne' wt.ne' at'.ne'
  have hh := card_le_card (show ({r,t} : Finset M.Vert) ⊆ Z ∩ K from
    insert_subset (mem_inter.mpr ⟨hr,by simp [K]⟩) (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨ht,by simp [K]⟩)))
  rw [card_pair rt.ne] at hh
  have := (floor M small ⟨x,xs⟩).1
  have H : pot M (dem M Z q) Z ≤ 16 - M.load a := by rw [p.total];omega
  have hb := mem b l.xb.ne' e.bi l.ab.ne'
  have hc := mem c l.xc.ne' e.ci l.ac.ne'
  have hz := mem z l.xz.ne' e.zi za
  have hy := mem y l.yx e.yi ya
  have smaller (v) (hv : v ∈ Z) (dv : M.demand v ≤ 2) : v ∉ K := by
    simp only [K,mem_insert,mem_singleton]
    unfold LoadedMinFailure.IsCenterVert at ir it
    rintro (hv'|hv'|hv') <;> subst v <;> first | contradiction | omega
  unfold S at only
  have db : dem M Z q b = 1 := by
    rw [dems b hb,only,ite_eq_right (smaller b hb l.db.le)]
    simp [degIn_sum,filter_singleton,l.xb.symm,show M.demand b = 2 from l.db]
  have dc : dem M Z q c = 1 := by
    rw [dems c hc,only,ite_eq_right (smaller c hc l.dc.le)]
    simp [degIn_sum,filter_singleton,l.xc.symm,show M.demand c = 2 from l.dc]
  have dz : dem M Z q z = 2 := by
    rw [dems z hz,only]; simp [degIn_sum,filter_singleton,K,zr,zt,l.xz.ne',l.xz.symm,show M.demand z = 3 from l.low]
  have dy : dem M Z q y = 1 := by
    rw [dems y hy,only,ite_eq_right (smaller y hy (l.unit.le.trans (by decide)))]
    simp [degIn_sum,filter_singleton,mt Adj.symm (l.iso.2 y l.unit),show M.demand y = 1 from l.unit]
  constructor
  · by_contra! ha
    let R := p.restrict
    have de (v : R.FVert) : R.cDemand v = dem M Z q v.val := demDegree M q Z v
    have H' : R.H ≤ 14 := by rw [patchH,← p.total]; omega
    have cap (v : R.FVert) : R.charge v ≤ 7 := by
      change q v.val ≤ 7
      rw [eq]
      have := load_five M v.val
      have le : degIn M.Y {w,a} v.val ≤ 2 := by
        rw [lost]; exact (card_filter_le _ _).trans (by simp [e.ai.symm])
      omega
    let B : R.FVert := ⟨b,hb⟩
    let C : R.FVert := ⟨c,hc⟩
    let I : R.FVert := ⟨i,mem i xi.ne' iw ia⟩
    let Y : R.FVert := ⟨y,hy⟩
    have hq : q b ≤ 2 := ((charged_edge_estimate_and_side_rigidity M).1 R H' cap B C
      ((de B).trans db) ((de C).trans dc) l.tail.bc).1 (by
        rw [Nat.card_eq_fintype_card]
        apply Fintype.one_lt_card_iff_nontrivial.mpr
        exact ⟨⟨⟨I,fun eq => ib (congrArg Subtype.val eq),miss⟩,
          ⟨Y,fun eq => l.tail.byne.symm (congrArg Subtype.val eq),l.tail.bymiss⟩,
          fun eq => iy (congrArg (fun v => v.val.val) eq)⟩⟩)
    rw [eq,ite_eq_right (smaller b hb l.db.le)] at hq
    have := one_deg M (show a ∈ ({w,a} : Finset M.Vert) by simp) l.ab.symm
    omega
  obtain ⟨E,n,cl,sub⟩ := largeSide l.tail p (insert_subset hb (insert_subset hc
    (insert_subset hz (singleton_subset_iff.mpr hy)))) (by omega) db dc dz dy
  refine ⟨E,n,cl,?_⟩
  intro v hv
  obtain ⟨hv,nv,g⟩ := sub v hv
  simp only [mem_insert,mem_singleton,not_or] at nv
  exact ⟨fun e => nx (e ▸ hv),fun e => disjoint_left.mp dis hv (by simp [e]),
    nv.1,nv.2.1,nv.2.2.1,nv.2.2.2,g⟩


set_option maxHeartbeats 1500000 in
private lemma universalCase {C : TwoLayerCompletion M} {ℓ : Fin 2}
    (h : IsConcentratedClosedTriple C x ℓ) (hx : M.IsIsolatedUnit x)
    (h0 : M.load x = 0) (clear : Clear C x ℓ)
    (A : Finset M.Vert) (ha : A.card = 3)
    (da : ∀ w ∈ A, M.IsDoubleVert w ∧ (C.layerGraph ℓ).Adj x w)
    (cl : M.Y.IsClique (A : Set M.Vert))
    (iz : z ∈ centersAt M x) (hz : M.IsLowCenter z)
    (all : ∀ r ∈ centersAt M x, ∀ w ∈ A, M.Y.Adj r w)
    (only : ∀ w, M.IsDoubleVert w → M.Y.Adj x w → M.Y.Adj z w → w ∈ A) :
    M.unitDeg z = 1 := by
  classical
  have xz := (ctr.mp iz).2
  unfold LoadedMinFailure.unitDeg
  apply card_eq_one.mpr
  refine ⟨x,?_⟩
  ext y
  simp only [mem_inter,memN,LoadedMinFailure.units,mem_filter,mem_univ,true_and,mem_singleton]
  refine ⟨fun ⟨zy,hy⟩ => ?_,by rintro rfl; exact ⟨xz.symm,hx.1⟩⟩
  by_contra yx
  have sub (v) (hv : v ∈ A) : M.IsDoubleVert v ∧ M.Y.Adj x v := ⟨(da _ hv).1,inY (da _ hv).2⟩
  have ny : y ∉ A := fun hy' => hx.2 y hy (sub y hy').2
  have nz : z ∉ A := fun hz' => notCtr (sub z hz').1 iz
  have ex := (double_triangle_spokes_exclusive_le_four M x z hx.1 (ctr.mp iz).1 xz A ha
    sub cl (by obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
               exact ⟨v,hv,all _ iz v hv⟩)).2.2 (hz.le.trans (by decide))
  have miss (v) (hv : v ∈ A) : ¬ M.Y.Adj v y := fun e => yx ((ex v hv y hy zy).mp e)
  have frame (a b c) (aa : a ∈ A) (bb : b ∈ A) (cc : c ∈ A)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Frame M x z y a b c :=
    ⟨hx,hz,hy,yx,xz,⟨cl bb cc bc,(all _ iz b bb).symm,(all _ iz c cc).symm,zy,
      fun e => ny (e ▸ bb),fun e => ny (e ▸ cc),miss b bb,miss c cc⟩,
      (sub _ aa).1,(sub _ bb).1,(sub _ cc).1,(sub _ aa).2,(sub _ bb).2,(sub _ cc).2,
      cl aa bb ab,cl aa cc ac⟩
  have shared := (shared_double_triangle_isolated_units M x hx.1 A ha sub cl).1
  have no (k) (dk : M.IsDoubleVert k) (xk : M.Y.Adj x k) (nk : k ∉ A)
      (v) (hv : v ∈ A) : ¬ M.Y.Adj k v :=
    fun e => notCtr dk (ctr.mpr ⟨(shared k nk xk ⟨v,hv,e⟩).1,xk⟩)
  have extra (k) (dk : M.IsDoubleVert k) (xk : M.Y.Adj x k) (nk : k ∉ A)
      (a b c) (aa : a ∈ A) (bb : b ∈ A) (cc : c ∈ A) : Extra M x z y a b c k :=
    ⟨xk,fun e => nk (e ▸ aa),fun e => nk (e ▸ bb),fun e => nk (e ▸ cc),
      fun e => notCtr dk (e ▸ iz),fun e => hx.2 k (e ▸ hy) xk,no k dk xk nk a aa⟩
  obtain ⟨K,hk⟩ := opposite h hx
  obtain ⟨i,j,k,ij,_,_,eqK⟩ := card_eq_three.mp hk.1
  have hi : i ∈ K := by simp [eqK]
  have hj : j ∈ K := by simp [eqK]
  have other (v) (hv : v ∈ K) : M.IsDoubleVert v ∧ M.Y.Adj x v ∧ v ∉ A :=
    ⟨(hk.2.2.1 v hv).1,inY ((hk.2.1 v).mpr hv),fun h' =>
      SimpleGraph.disjoint_left.mp (layers C ℓ).1 _ _ (da v h').2 ((hk.2.1 v).mpr hv)⟩
  obtain ⟨di,xi,ni⟩ := other i hi
  obtain ⟨dj,xj,nj⟩ := other j hj
  have ei := extra i di xi ni
  have ej := extra j dj xj nj
  have third (a b) : ∃ c ∈ A, a ≠ c ∧ b ≠ c := by
    have n : ¬ A ⊆ ({a,b} : Finset M.Vert) := by
      intro h'
      have := card_le_card h'
      have hh : ({a,b} : Finset M.Vert).card ≤ 2 := by
        by_cases e : a = b <;> simp [e]
      omega
    obtain ⟨c,hc,nc⟩ := not_subset.mp n
    exact ⟨c,hc,fun e => nc (by simp [e]),fun e => nc (by simp [e])⟩
  have uniform (a) (aa : a ∈ A) (b) (bb : b ∈ A) : M.load a ≤ M.load b := by
    by_cases ab : b = a
    · rw [ab]
    by_cases pos : ∀ v ∈ A, 0 < M.load v
    · simpa [bb] using positive hx h0 ha cl sub pos aa b (sub b bb).2.ne' (cl bb aa ab)
    push Not at pos
    obtain ⟨u,hu,lu⟩ := pos
    by_cases ua : u = a
    · subst u; omega
    obtain ⟨c,cc,uc,ac⟩ := third u a
    have := zero (frame u a c hu aa cc ua uc ac) (ei u a c hu aa cc)
      (by omega) (fun e => ny (e.symm ▸ hu)) (fun e => nz (e.symm ▸ hu))
    omega
  obtain ⟨a,b,c,ab,ac,bc,eqA⟩ := card_eq_three.mp ha
  have aa : a ∈ A := by simp [eqA]
  have bb : b ∈ A := by simp [eqA]
  have cc : c ∈ A := by simp [eqA]
  have n : ¬ spokes C x ℓ ⊆ centersAt M x ∪ A := by
    intro hs
    have := (card_le_card hs).trans (card_union_le _ _)
    rw [spokeSize h hx h0,ha,show (centersAt M x).card = 3 from h.2.1] at this
    omega
  obtain ⟨w,hw,hn⟩ := not_subset.mp n
  have xw := inY (memN.mp hw)
  have dw := dbl hx xw (fun a => hn (mem_union_left _ a))
  have nw : w ∉ A := fun a => hn (mem_union_right _ a)
  obtain ⟨r,hr,t,ht,ne,rw,tw⟩ := ends h hx clear dw (memN.mp hw)
  have zw : ¬ M.Y.Adj z w := fun e => nw (only w dw xw e)
  have ie := ei a b c aa bb cc
  obtain ⟨lim,E,le,clE,g⟩ := core (frame a b c aa bb cc ab ac bc)
    (extra w dw xw nw a b c aa bb cc) (all _ iz _ aa).ne (fun e => ny (e.symm ▸ aa))
    (ctr.mp hr).1 (ctr.mp ht).1 (ctr.mp hr).2 (ctr.mp ht).2 (centerClique h hx clear hr ht ne)
    (fun e => zw (e.symm ▸ rw)) (fun e => zw (e.symm ▸ tw))
    (all _ hr _ aa).symm (all _ ht _ aa).symm rw.symm tw.symm xi ie.ai.symm
    (fun e => SimpleGraph.disjoint_left.mp (layers C ℓ).1 _ _ (memN.mp hw)
      ((hk.2.1 w).mpr (e ▸ hi))) ie.yi.symm ie.bi.symm (mt Adj.symm (no i di xi ni b bb))
    (le_antisymm (uniform a aa b bb) (uniform b bb a aa))
  have dis : Disjoint A E := by
    apply Finset.disjoint_left.mpr
    intro v hv he
    rw [eqA] at hv
    simp only [mem_insert,mem_singleton] at hv
    obtain ⟨_,n1,n2,n3,_⟩ := g v he
    exact hv.elim n1 (fun h => h.elim n2 n3)
  have complete (s) (hs : s ∈ E) (u) (hu : u ∈ A) : M.Y.Adj u s := by
    obtain ⟨sx,_,_,_,sz,sy,touch⟩ := g s hs
    have ns := disjoint_right.mp dis hs
    obtain ⟨v,hv,vs⟩ : ∃ v ∈ A, M.Y.Adj v s :=
      touch.elim (fun e => ⟨b,bb,e⟩) (fun e => ⟨c,cc,e⟩)
    by_cases uv : u = v
    · exact uv.symm ▸ vs
    by_cases xs : M.Y.Adj x s
    · exact ((shared s ns xs ⟨v,hv,vs.symm⟩).2 u hu).symm
    obtain ⟨m,hm,um,vm⟩ := third u v
    apply contact (frame u v m hu hv hm uv um vm) (ei u v m hu hv hm) (ej u v m hu hv hm)
      (hk.2.2.2 hi hj ij) (all _ iz _ hu).ne (fun e => ny (e.symm ▸ hu)) s sx sz sy
      (fun e => ns (e.symm ▸ hu)) (fun e => ns (e.symm ▸ hm))
      (fun e => xs (e.symm ▸ xi)) (fun e => xs (e.symm ▸ xj)) vs
    by_cases lu : M.load u = 0
    · exact .inl lu
    have pos (v) (hv : v ∈ A) : 0 < M.load v := by have := uniform u hu v hv; omega
    have pl := positive hx h0 ha cl sub pos hv s sx vs.symm
    rw [ite_eq_right (fun h => xs h.1.symm)] at pl
    have := uniform u hu a aa
    have := uniform v hv a aa
    have := pos v hv
    right; omega
  have bound := cliqueBound M (A ∪ E) (by
    intro v hv u hu ene
    rcases mem_union.mp hv with hv|hv <;> rcases mem_union.mp hu with hu|hu
    · exact cl hv hu ene
    · exact complete u hu v hv
    · exact (complete v hv u hu).symm
    · exact clE hv hu ene)
  rw [card_union_of_disjoint dis,ha] at bound
  omega
end

end TriangleReduction

end Concentrated
open Concentrated

/-- **Lemma: Concentrated Closed
    Three-Center Owners of Locally Minimal Positive Load Have $p_x = 1$ and Center Triangle.** -/
theorem concentrated_triple_load_one_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (ℓ : Fin 2)
    (hConc : IsConcentratedClosedTriple C x ℓ)
    (hxIso : M.IsIsolatedUnit x)
    (hPos : 1 ≤ M.load x)
    (hMin : ∀ s : M.Vert, M.Y.Adj x s → M.load x ≤ M.load s)
    (hUnmarked : ∀ w ∈ M.doubles, M.Y.Adj x w → ¬ (C.layerGraph (1 - ℓ)).Adj x w →
      M.Y.IsClique { u : M.Vert | M.Y.Adj x u ∧ M.Y.Adj w u }) :
    M.load x = 1 ∧
    M.Y.IsClique ((M.centers.filter (M.Y.Adj x) : Finset M.Vert) : Set M.Vert) ∧
    ∃ K : Finset M.Vert, IsFullDoubleTriangleLink C x (1 - ℓ) K := by
  classical
  obtain ⟨K,hK⟩ := opposite hConc hxIso
  refine ⟨?_,centerClique hConc hxIso (fun w hw e g =>
    hUnmarked w hw e (SimpleGraph.disjoint_left.mp (layers C ℓ).1 _ _ g)),K,hK⟩
  by_contra hn
  obtain ⟨a,b,c,ab,ac,bc,h⟩ := card_eq_three.mp hK.1
  have ha : a ∈ K := by simp [h]
  have hb : b ∈ K := by simp [h]
  have hc : c ∈ K := by simp [h]
  have sub (w) (hw : w ∈ K) := inY ((hK.2.1 w).mpr hw)
  have h1 := local_min_load_two_double_matching M x hxIso (by omega) hMin a
    (hK.2.2.1 a ha).1 (sub _ ha)
  rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff] at h1
  exact bc (congrArg Subtype.val (h1
    ⟨b,(hK.2.2.1 b hb).1,sub _ hb,hK.2.2.2 ha hb ab⟩
    ⟨c,(hK.2.2.1 c hc).1,sub _ hc,hK.2.2.2 ha hc ac⟩))

/-- **Lemma: Unloaded Concentrated Closed
    Three-Center Owners With a Three-Double Gap.** -/
theorem concentrated_triple_three_gap_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (ℓ : Fin 2)
    (hConc : IsConcentratedClosedTriple C x ℓ)
    (hxIso : M.IsIsolatedUnit x) (hx0 : M.load x = 0)
    (hUnmarked : ∀ w ∈ M.doubles, M.Y.Adj x w → (C.layerGraph ℓ).Adj x w →
      M.Y.IsClique { u : M.Vert | M.Y.Adj x u ∧ M.Y.Adj w u })
    (A : Finset M.Vert) (hCard : A.card = 3)
    (hGap : ∀ w ∈ A, M.IsDoubleVert w ∧ (C.layerGraph ℓ).Adj x w)
    (hCliqueA : M.Y.IsClique (A : Set M.Vert)) :
    M.Y.IsClique ((M.centers.filter (M.Y.Adj x) : Finset M.Vert) : Set M.Vert) ∧
    2 ≤ (A.filter (fun w => M.IsPrivateTo w x)).card ∧
    ∀ u ∈ M.centers.filter (M.Y.Adj x),
      (∀ w ∈ A, M.Y.Adj u w) → M.IsLowCenter u →
      M.unitDeg u = 1 ∧ 2 ≤ M.centerDeg u := by
  have cl := centerClique hConc hxIso hUnmarked
  refine ⟨cl,double_triangle_two_private_members M x hxIso A hCard
    (fun w hw => ⟨(hGap _ hw).1,inY (hGap _ hw).2⟩) hCliqueA
    (outsideGap hConc hxIso hx0 A hCard),?_⟩
  intro z iz za hz
  refine ⟨?_,degreeTwo hConc cl iz⟩
  by_cases e : Eligible M x A z
  · exact lowTriangle hConc hxIso hUnmarked A hCard hGap iz za hz e
  unfold Eligible at e
  push Not at e
  obtain ⟨universal,onlyA⟩ := e
  exact TriangleReduction.universalCase hConc hxIso hx0 hUnmarked A hCard hGap hCliqueA
    iz hz universal onlyA

/-- **Lemma: Unloaded Concentrated
    Closed Three-Center Owners With Gap Profile $(2, 2, 1)$.** -/
theorem concentrated_triple_two_two_one_coverage {V : Type*} [Fintype V] {D : SimpleGraph V}
    {M : LoadedMinFailure D} (C : TwoLayerCompletion M)
    (x : M.Vert) (ℓ : Fin 2)
    (hConc : IsConcentratedClosedTriple C x ℓ)
    (hxIso : M.IsIsolatedUnit x) (hx0 : M.load x = 0)
    (hUnmarked : ∀ w ∈ M.doubles, M.Y.Adj x w → (C.layerGraph ℓ).Adj x w →
      M.Y.IsClique { u : M.Vert | M.Y.Adj x u ∧ M.Y.Adj w u })
    (hNoThreeGap : ¬ ∃ A : Finset M.Vert, A.card = 3 ∧
      (∀ w ∈ A, M.IsDoubleVert w ∧ (C.layerGraph ℓ).Adj x w) ∧
      M.Y.IsClique (A : Set M.Vert)) :
    M.Y.IsClique ((M.centers.filter (M.Y.Adj x) : Finset M.Vert) : Set M.Vert) ∧
    ∃ (r z t d : M.Vert) (A B : Finset M.Vert),
      M.centers.filter (M.Y.Adj x) = {r, z, t} ∧
      A.card = 2 ∧ B.card = 2 ∧ M.IsDoubleVert d ∧
      M.Y.IsClique (A : Set M.Vert) ∧ M.Y.IsClique (B : Set M.Vert) ∧
      IsAnticomplete M.Y (A : Set M.Vert) (B : Set M.Vert) ∧
      (∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj r w ∧ M.Y.Adj z w) ∧
      (∀ w ∈ B, M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj t w) ∧
      (M.IsLowCenter z → M.unitDeg z = 1) := by
  classical
  obtain ⟨c⟩ := (closedCircuit hConc.1 ℓ).1
  obtain ⟨r,z,t,A,B,eq,a,b,na,nb,dis,_⟩ := twoArcs hConc hxIso hx0 hUnmarked hNoThreeGap c
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < A.card by omega)
  refine ⟨centerClique hConc hxIso hUnmarked,r,z,t,d,A,B,eq,na,nb,(a.inside d hd).1,
    a.clique,b.clique,?_,fun w hw => ⟨(a.inside _ hw).1,a.flank _ hw⟩,
    fun w hw => ⟨(b.inside _ hw).1,b.flank _ hw⟩,?_⟩
  · intro i hi j hj
    exact pairSeparate hNoThreeGap hUnmarked na a.inside a.clique (b.inside _ hj)
      (fun hj' => Finset.disjoint_left.mp dis hj' hj) hi
  · intro hz
    apply fourCommon hxIso hz (ctr.mp a.right).2 (A ∪ B) (by rw [card_union_of_disjoint dis,na,nb])
    intro w hw
    rcases mem_union.mp hw with ha|hb
    · exact ⟨(a.inside _ ha).1,(a.flank _ ha).2,inY (a.inside _ ha).2⟩
    · exact ⟨(b.inside _ hb).1,(b.flank _ hb).1,inY (b.inside _ hb).2⟩

end EarthMoon
