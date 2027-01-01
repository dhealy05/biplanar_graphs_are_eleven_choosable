import EarthMoon.Local.CrowdedLowAndFourPath
import EarthMoon.Allocation.GeometricRequests
import EarthMoon.Allocation.OwnerAccounts

/-!
# Gap separation between low-center raises

A column of the cross-edge matrix is enough to test a pair of raises.
We keep only one double at the second unit, so the short rows need six
vertices for the two cross-edge tests and seven for the common-unit test.
-/

namespace EarthMoon.LowGap

open SimpleGraph Finset
section Rows
open MvPolynomial
attribute [local instance] Classical.propDecidable

variable {n : ℕ}

-- The signed recurrence from Local.CrowdedLowAndFourPath, evaluated on
-- a list of labels with each label repeated as often as its target exponent.
def rowCoeff {n : ℕ} : List (Fin n × Fin n) → List (Fin n) → ℤ
  | [], t => if t = [] then 1 else 0
  | (i,j)::L, t =>
    (if i ∈ t then rowCoeff L (t.erase i) else 0) -
    (if j ∈ t then rowCoeff L (t.erase j) else 0)

section
variable {A : Type*} {f : Fin n → A}
private noncomputable def powers (f : Fin n → A) (t : List (Fin n)) :=
  (t.map (fun i => Finsupp.single (f i) (1 : ℕ))).sum

private lemma powersAt (hf : Function.Injective f) (t : List (Fin n)) (i : Fin n) :
    powers f t (f i) = t.count i := by
  classical
  induction t with
  | nil => simp [powers]
  | cons j t ih =>
    unfold powers at *
    by_cases e : j = i
    · simp [e,ih,add_comm]
    · simp [e,ih,hf.eq_iff]

private noncomputable def listed (f : Fin n → A) (L : List (Fin n × Fin n)) :
    MvPolynomial A ℚ := (L.map fun p => X (f p.1) - X (f p.2)).prod

private lemma listedCoeff (hf : Function.Injective f) (L : List (Fin n × Fin n))
    (t : List (Fin n)) : (listed f L).coeff (powers f t) = (rowCoeff L t : ℚ) := by
  classical
  induction L generalizing t with
  | nil =>
    have h : powers f t = 0 ↔ t = [] := by
      cases t with
      | nil => simp [powers]
      | cons i t =>
        have h := powersAt hf (i::t) i
        simp only [List.count_cons_self] at h
        exact iff_of_false (fun e => by rw [e,zero_apply] at h; omega) (by simp)
    simp [rowCoeff,listed,coeff_one,h]
  | cons p L ih =>
    have step (i : Fin n) : (X (f i) * listed f L).coeff (powers f t) =
        ((if i ∈ t then rowCoeff L (t.erase i) else 0 : ℤ) : ℚ) := by
      by_cases h : i ∈ t
      · have he : powers f t = Finsupp.single (f i) 1 + powers f (t.erase i) := by
          unfold powers
          exact ((List.perm_cons_erase h).map _).sum_eq.trans (by simp)
        rw [he,coeff_X_mul,ih,ite_eq_left h]
      · rw [coeff_X_mul',ite_eq_right h]
        simp [Finsupp.mem_support_iff,powersAt hf,List.count_eq_zero_of_not_mem h]
    change ((X (f p.1) - X (f p.2)) * listed f L).coeff _ = _
    rw [sub_mul,AddMonoidAlgebra.coeff_sub_apply,step,step,rowCoeff,Int.cast_sub]

private lemma listedGraph [Fintype A] (G : SimpleGraph A) (o : EdgeOrientation G)
    (hf : Function.Bijective f) (L : List (Fin n × Fin n))
    (hl : L.Nodup) (ho : ∀ p ∈ L, p.1 < p.2)
    (he : ∀ i j, G.Adj (f i) (f j) ↔ (i,j) ∈ L ∨ (j,i) ∈ L) :
    graphPolynomial G o = listed f L ∨ graphPolynomial G o = -listed f L := by
  classical
  let g (e : G.edgeSet) : MvPolynomial A ℚ := X (o.chooseDart e).fst - X (o.chooseDart e).snd
  let w (p : Fin n × Fin n) (h : p ∈ L.toFinset) : G.edgeSet :=
    ⟨s(f p.1,f p.2),(he _ _).mpr (.inl (List.mem_toFinset.mp h))⟩
  let a (p : Fin n × Fin n) := if h : p ∈ L.toFinset then g (w p h) else 0
  let b (p : Fin n × Fin n) : MvPolynomial A ℚ := X (f p.1) - X (f p.2)
  have eq : ∏ p ∈ L.toFinset, a p = graphPolynomial G o := by
    refine prod_bij w (fun _ _ => mem_univ _) ?_ ?_ (fun p h => dite_eq_left h)
    · intro p hp r hr h
      have e : s(f p.1,f p.2) = s(f r.1,f r.2) := congrArg Subtype.val h
      simp only [Sym2.eq_iff,hf.1.eq_iff] at e
      rcases e with h|⟨h1,h2⟩
      · exact Prod.ext h.1 h.2
      · have := ho p (List.mem_toFinset.mp hp)
        have := ho r (List.mem_toFinset.mp hr)
        omega
    · intro e _
      let a := o.chooseDart e
      obtain ⟨i,hi⟩ := hf.2 a.fst
      obtain ⟨j,hj⟩ := hf.2 a.snd
      have ha : G.Adj (f i) (f j) := by rw [hi,hj]; exact a.adj
      have h : s(f i,f j) = e.val := by rw [hi,hj]; exact o.edge_eq _
      rcases (he _ _).mp ha with h1|h1
      · exact ⟨_,List.mem_toFinset.mpr h1,Subtype.ext h⟩
      · exact ⟨_,List.mem_toFinset.mpr h1,Subtype.ext (Sym2.eq_swap.trans h)⟩
  have eq' : ∏ p ∈ L.toFinset, b p = listed f L := List.prod_toFinset b hl
  rw [← eq,← eq']
  have sign (p) (hp : p ∈ L.toFinset) : a p = b p ∨ a p = -b p := by
    have h : s((o.chooseDart (w p hp)).fst,(o.chooseDart (w p hp)).snd) =
        s(f p.1,f p.2) := o.edge_eq _
    unfold a
    rw [dite_eq_left hp]
    unfold g b
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2]
  generalize L.toFinset = B at sign ⊢
  induction B using Finset.induction_on with
  | empty => simp
  | @insert r B hr ih =>
    rw [prod_insert hr,prod_insert hr]
    rcases sign r (mem_insert_self _ _) with h|h <;>
      rcases ih (fun p hp => sign p (mem_insert_of_mem hp)) with h'|h' <;> simp [h,h']
end

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}

/-- The exterior of the unique short vertex in a listed induced subgraph
is a clique. -/
lemma boundary (M : LoadedMinFailure D) (f : Fin n → M.Vert) (k : Fin n)
    (L : List (Fin n × Fin n)) (t : List (Fin n))
    (hn : 3 ≤ n) (hl : L.Nodup) (ho : ∀ p ∈ L, p.1 < p.2)
    (hr : rowCoeff L t ≠ 0) (hf : Function.Injective f)
    (he : ∀ i j, i < j → (M.Y.Adj (f i) (f j) ↔ (i,j) ∈ L))
    (hk : (t.count k : ℤ) = M.demand (f k) - 1)
    (hd : ∀ i, i ≠ k → M.demand (f i) ≤ (t.count i : ℤ)) :
    M.Y.IsClique {w | (∀ i, w ≠ f i) ∧ M.Y.Adj (f k) w} := by
  classical
  let A := univ.image f
  let g : Fin n → ↥A := fun i => ⟨f i,mem_image_of_mem _ (mem_univ _)⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => hf (congrArg Subtype.val h),fun a => ?_⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp a.2
    exact ⟨i,Subtype.ext hi⟩
  have e (i j : Fin n) :
      M.Y.Adj (f i) (f j) ↔ (i,j) ∈ L ∨ (j,i) ∈ L := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases lt_or_gt_of_ne (hf.ne_iff.mp h.ne) with hi|hi
      · exact .inl ((he i j hi).mp h)
      · exact .inr ((he j i hi).mp h.symm)
    · rcases h with h|h
      · exact (he i j (ho _ h)).mpr h
      · exact ((he j i (ho _ h)).mpr h).symm
  have hrow : HasShortRow M.Y A (g k) 1 M.demand := by
    intro o
    refine ⟨powers g t,?_,?_,?_⟩
    · have h := listedCoeff hg.1 L t
      rcases listedGraph _ o hg L hl ho e with eq|eq <;> rw [eq] <;> simp [h,hr]
    · rw [powersAt hg.1, Nat.cast_one]
      exact hk
    · intro a h
      obtain ⟨i,rfl⟩ := hg.2 a
      rw [powersAt hg.1]
      exact hd i (fun eq => h (congrArg g eq))
  have hc : 3 ≤ A.card := by simpa [A, card_image_of_injective _ hf]
  have hb := ((short_clique_boundary M).1 A (g k) (by omega) hrow).2.1 hc
  have not_in (w) (h : ∀ i, w ≠ f i) : w ∉ A := by
    intro hw
    obtain ⟨i,_,hi⟩ := mem_image.mp hw
    exact h i hi.symm
  exact fun i hi j hj hij =>
    hb ⟨not_in i hi.1,hi.2⟩ ⟨not_in j hj.1,hj.2⟩ hij


/-- An isolated unloaded unit and its two exclusive raised positions at z. -/
structure Fan (M : LoadedMinFailure D) (z x a b : M.Vert) : Prop where
  iso : M.IsIsolatedUnit x
  zero : M.load x = 0
  zx : M.Y.Adj z x
  da : M.IsDoubleVert a
  db : M.IsDoubleVert b
  diff : a ≠ b
  za : M.Y.Adj z a
  zb : M.Y.Adj z b
  exa : M.IsExclusiveAt z a x
  exb : M.IsExclusiveAt z b x

variable {z x y a b c d : M.Vert}

private lemma Fan.xa (h : Fan M z x a b) : M.Y.Adj x a :=
  ((h.exa _ h.iso.1 h.zx).mpr rfl).symm

private lemma Fan.xb (h : Fan M z x a b) : M.Y.Adj x b :=
  ((h.exb _ h.iso.1 h.zx).mpr rfl).symm

lemma common_clique (hz : M.IsLowCenter z) (hl : 4 ≤ M.unitDeg z)
    (hx : M.IsUnitVert x) (zx : M.Y.Adj z x) :
    M.Y.IsClique {w | ¬ M.IsUnitVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w} := by
  classical
  intro r hr s hs hrs
  by_contra h
  obtain ⟨_, hc⟩ := (attached_leaf_zero_charge_and_low_common_pair M).2
    x z r s hx hz zx.symm hr.1 hs.1 hrs h hr.2.2 hs.2.2 hr.2.1 hs.2.1
  let A := (NFinset M.Y z ∩ M.units).erase x
  have sub : A ⊆ univ.filter fun w => w ∉ ({r,s,x} : Finset M.Vert) ∧
      ((M.IsUnitVert w ∧ M.Y.Adj z w) ∨ (M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w)) := by
    intro w hw
    obtain ⟨ne, hw⟩ := mem_erase.mp hw
    obtain ⟨ha, hu⟩ := mem_inter.mp hw
    have uw : M.IsUnitVert w := (mem_filter.mp hu).2
    have wr : w ≠ r := by rintro rfl; exact hr.1 uw
    have ws : w ≠ s := by rintro rfl; exact hs.1 uw
    exact mem_filter.mpr ⟨mem_univ _, by simp [wr,ws,ne],
      .inl ⟨uw,(mem_neighborFinset _ _ _).mp ha⟩⟩
  have hx' : x ∈ NFinset M.Y z ∩ M.units :=
    mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr zx,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hc' : A.card = M.unitDeg z - 1 := card_erase_of_mem hx'
  have hle := card_le_card sub
  dsimp only at hc
  rcases hc with hc|hc
  · exact (show 3 ≤ A.card by omega).not_gt (Nat.lt_succ_of_le (hle.trans hc))
  · have := hc.2.1; omega

private lemma Fan.ab (h : Fan M z x a b) (hz : M.IsLowCenter z)
    (hl : 4 ≤ M.unitDeg z) : M.Y.Adj a b := by
  refine common_clique hz hl h.iso.1 h.zx ?_ ?_ h.diff
  · exact ⟨fun u => (show (2:ℤ) ≠ 1 by decide) ((show M.demand a = 2 from h.da).symm.trans u),
      h.za,h.xa⟩
  · exact ⟨fun u => (show (2:ℤ) ≠ 1 by decide) ((show M.demand b = 2 from h.db).symm.trans u),
      h.zb,h.xb⟩


private lemma no_unit_boundary (M : LoadedMinFailure D) (x a b z : M.Vert)
    (f : Fin n → M.Vert) (hx : M.IsUnitVert x) (hp : M.load x = 0)
    (links : ∀ i, M.Y.Adj x (f i) → f i ∈ ({a,b,z} : Finset M.Vert))
    (hc : M.Y.IsClique {w | (∀ i, w ≠ f i) ∧ M.Y.Adj x w}) : False := by
  classical
  let N := M.Y.neighborFinset x
  let B := ({a,b,z} : Finset M.Vert)
  have sub (w) (hw : w ∈ N \ B) : (∀ i, w ≠ f i) ∧ M.Y.Adj x w := by
    have ha := (mem_neighborFinset _ _ _).mp (mem_sdiff.mp hw).1
    refine ⟨?_,ha⟩
    rintro i rfl
    exact (mem_sdiff.mp hw).2 (links _ ha)
  have hs : M.Y.IsClique (↑(insert x (N \ B)) : Set M.Vert) := by
    rw [coe_insert, isClique_insert]
    exact ⟨fun i hi j hj => hc (sub i hi) (sub j hj),fun i hi _ => (sub i hi).2⟩
  have hb := not_isBiplanar_completeGraph_nine.2.2 M.Y
    (isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.1 D _ M.isBiplanar_D) _ hs
  have h11 : N.card = 11 := by
    rw [LoadedMinFailure.IsUnitVert,LoadedMinFailure.demand,deg,
      Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at hx
    unfold N
    omega
  rw [card_insert_of_notMem (fun h => (sub _ h).2.ne rfl)] at hb
  have hthree : B.card ≤ 3 := by
    have := card_insert_le a ({b,z} : Finset M.Vert)
    have := card_insert_le b ({z} : Finset M.Vert)
    unfold B
    rw [card_singleton] at this
    omega
  have := card_le_card_sdiff_add_card (s := N) (t := B)
  omega

private lemma no_center_boundary (M : LoadedMinFailure D) (z x y : M.Vert)
    (f : Fin n → M.Vert) (hz : M.IsLowCenter z) (hl : 4 ≤ M.unitDeg z)
    (hi : M.unitDeg z = 4 → ∀ t, M.IsUnitVert t → M.Y.Adj z t → M.IsIsolatedUnit t)
    (links : ∀ i, M.IsUnitVert (f i) → f i ∈ ({x,y} : Finset M.Vert))
    (hc : M.Y.IsClique {w | (∀ i, w ≠ f i) ∧ M.Y.Adj z w}) : False := by
  classical
  let N := NFinset M.Y z ∩ M.units
  let B := ({x,y} : Finset M.Vert)
  have sub (w) (hw : w ∈ N \ B) : M.IsUnitVert w ∧ (∀ i, w ≠ f i) ∧ M.Y.Adj z w := by
    obtain ⟨ha,hb⟩ := mem_inter.mp (mem_sdiff.mp hw).1
    have u : M.IsUnitVert w := (mem_filter.mp hb).2
    refine ⟨u,?_,(mem_neighborFinset _ _ _).mp ha⟩
    rintro i rfl
    exact (mem_sdiff.mp hw).2 (links _ u)
  have two : 1 < (N \ B).card := by
    have := card_le_card_sdiff_add_card (s := N) (t := B)
    have h2 : B.card ≤ 2 := by simpa using card_insert_le x ({y} : Finset M.Vert)
    change 4 ≤ N.card at hl
    omega
  obtain ⟨i,hi',j,hj',ne⟩ := one_lt_card.mp two
  obtain ⟨ui,si⟩ := sub i hi'
  obtain ⟨uj,sj⟩ := sub j hj'
  have ij := hc si sj ne
  rcases show M.unitDeg z = 4 ∨ 5 ≤ M.unitDeg z by omega with h|h
  · exact (hi h i ui si.2).2 j uj ij
  · exact ((crowded_low_center_cliques_and_sharing M z hz).1 h).1 ⟨ui,si.2⟩ ⟨uj,sj.2⟩ ne ij


private structure Column (M : LoadedMinFailure D) (z x a b y c : M.Vert) : Prop where
  ux : M.IsUnitVert x
  px : M.load x = 0
  da : M.IsDoubleVert a
  db : M.IsDoubleVert b
  low : M.IsLowCenter z
  uy : M.IsUnitVert y
  dc : M.IsDoubleVert c
  xy : x ≠ y
  xa : M.Y.Adj x a
  xb : M.Y.Adj x b
  xz : M.Y.Adj x z
  nxy : ¬ M.Y.Adj x y
  nxc : ¬ M.Y.Adj x c
  ab : M.Y.Adj a b
  az : M.Y.Adj a z
  nay : ¬ M.Y.Adj a y
  bz : M.Y.Adj b z
  nby : ¬ M.Y.Adj b y
  zy : M.Y.Adj z y
  zc : M.Y.Adj z c
  yc : M.Y.Adj y c

private lemma Column.inj (h : Column M z x a b y c) :
    Function.Injective ![x,a,b,z,y,c] := by
  have nd : [x,a,b,z,y,c].Nodup := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
    simp
    grind [Adj.symm]
  simp at nd
  clear h
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

-- If exactly one cross edge to c is present, the first unit is short.
private lemma single_row : rowCoeff (n := 6)
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(2,5),(3,4),(3,5),(4,5)]
    [1,1,2,2,3,3,3,4,5,5] ≠ 0 := by decide +kernel

-- If both are present, the center is short.
private lemma both_row : rowCoeff (n := 6)
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(1,5),(2,5),(3,4),(3,5),(4,5)]
    [0,1,1,1,2,2,3,3,4,5,5] ≠ 0 := by decide +kernel

-- With no cross edge, a two-edge path through a new unit makes x short.
private lemma path_row : rowCoeff (n := 7)
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(2,6),(5,6),(3,4),(3,5),(4,5)]
    [1,1,2,2,3,3,3,4,5,5,6] ≠ 0 := by decide +kernel


set_option maxHeartbeats 1000000 in
private lemma Column.no_single (h : Column M z x a b y c) (na : ¬ M.Y.Adj a c)
    (bc : M.Y.Adj b c) : False := by
  refine no_unit_boundary M x a b z ![x,a,b,z,y,c] h.ux h.px ?_ ?_
  · intro i
    fin_cases i <;> simp [h.nxy,h.nxc]
  refine boundary M ![x,a,b,z,y,c] 0
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(2,5),(3,4),(3,5),(4,5)]
    [1,1,2,2,3,3,3,4,5,5] (by decide) (by decide) (by decide)
    single_row h.inj ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [h.xa,h.xb,h.xz,h.nxy,h.nxc,h.ab,h.az,h.nay,na,h.bz,h.nby,bc,h.zy,h.zc,h.yc]
  · rw [show M.demand (![x,a,b,z,y,c] 0) = 1 from h.ux]; decide
  · have da : M.demand a = 2 := h.da
    have db : M.demand b = 2 := h.db
    have lz : M.demand z = 3 := h.low
    have uy : M.demand y = 1 := h.uy
    have dc : M.demand c = 2 := h.dc
    intro i hi
    fin_cases i <;> simp [da,db,lz,uy,dc] at hi ⊢

set_option maxHeartbeats 1000000 in
private lemma Column.no_both (h : Column M z x a b y c) (ac : M.Y.Adj a c)
    (bc : M.Y.Adj b c) (hl : 4 ≤ M.unitDeg z)
    (hi : M.unitDeg z = 4 → ∀ t, M.IsUnitVert t → M.Y.Adj z t → M.IsIsolatedUnit t) :
    False := by
  have da : M.demand a = 2 := h.da
  have db : M.demand b = 2 := h.db
  have lz : M.demand z = 3 := h.low
  have ux : M.demand x = 1 := h.ux
  have uy : M.demand y = 1 := h.uy
  have dc : M.demand c = 2 := h.dc
  refine no_center_boundary M z x y ![x,a,b,z,y,c] h.low hl hi ?_ ?_
  · intro i
    fin_cases i <;> simp [LoadedMinFailure.IsUnitVert,da,db,lz,dc]
  refine boundary M ![x,a,b,z,y,c] 3
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(1,5),(2,5),(3,4),(3,5),(4,5)]
    [0,1,1,1,2,2,3,3,4,5,5] (by decide) (by decide) (by decide)
    both_row h.inj ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [h.xa,h.xb,h.xz,h.nxy,h.nxc,h.ab,h.az,h.nay,ac,h.bz,h.nby,bc,h.zy,h.zc,h.yc]
  · rw [show M.demand (![x,a,b,z,y,c] 3) = 3 from h.low]; decide
  · intro i hk
    fin_cases i <;> simp [da,db,ux,uy,dc] at hk ⊢

private lemma Column.no_cross (h : Column M z x a b y c)
    (hl : 4 ≤ M.unitDeg z)
    (hi : M.unitDeg z = 4 → ∀ t, M.IsUnitVert t → M.Y.Adj z t → M.IsIsolatedUnit t)
    (bc : M.Y.Adj b c) : False := by
  by_cases ac : M.Y.Adj a c
  · exact h.no_both ac bc hl hi
  · exact h.no_single ac bc


set_option maxHeartbeats 2000000 in
private lemma Column.no_path (h : Column M z x a b y c)
    (na : ¬ M.Y.Adj a c) (nb : ¬ M.Y.Adj b c)
    {u : M.Vert} (hu : M.IsIsolatedUnit u) (zu : ¬ M.Y.Adj z u)
    (bu : M.Y.Adj b u) (cu : M.Y.Adj c u) : False := by
  have ux : u ≠ x := fun e => zu (e.symm ▸ h.xz.symm)
  have uy : u ≠ y := fun e => zu (e.symm ▸ h.zy)
  have xu := mt Adj.symm (hu.2 x h.ux)
  have yu := mt Adj.symm (hu.2 y h.uy)
  have da : M.demand a = 2 := h.da
  have db : M.demand b = 2 := h.db
  have lz : M.demand z = 3 := h.low
  have dy : M.demand y = 1 := h.uy
  have dc : M.demand c = 2 := h.dc
  have du : M.demand u = 1 := hu.1
  have au : ¬ M.Y.Adj a u := by
    intro ha
    have t := common_double_clique_lt_demand_sum M u x ux (hu.2 x h.ux) {a,b} (by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨h.da,ha.symm,h.xa⟩
      · rw [mem_singleton.mp hi]
        exact ⟨h.db,bu.symm,h.xb⟩) (by simp [h.ab])
    rw [card_pair h.ab.ne,du,show M.demand x = 1 from h.ux] at t
    omega
  refine no_unit_boundary M x a b z ![x,a,b,z,y,c,u] h.ux h.px ?_ ?_
  · intro i
    fin_cases i <;> simp [h.nxy,h.nxc,xu]
  refine boundary M ![x,a,b,z,y,c,u] 0
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(2,6),(5,6),(3,4),(3,5),(4,5)]
    [1,1,2,2,3,3,3,4,5,5,6] (by decide) (by decide) (by decide)
    path_row ?_ ?_ ?_ ?_
  · have nd : [x,a,b,z,y,c,u].Nodup := by
      have dx : M.demand x = 1 := h.ux
      have xyc := h.xy
      have ab := h.ab.ne
      have ac : a ≠ c := fun e => h.nxc (e ▸ h.xa)
      have bc : b ≠ c := fun e => h.nxc (e ▸ h.xb)
      simp
      grind
    simp at nd
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [h.xa,h.xb,h.xz,h.nxy,h.nxc,h.ab,h.az,h.nay,na,h.bz,h.nby,nb,h.zy,h.zc,h.yc,
          xu,yu,zu,au,bu,cu]
  · rw [show M.demand (![x,a,b,z,y,c,u] 0) = 1 from h.ux]; decide
  · intro i hi
    fin_cases i <;> simp [da,db,lz,dy,dc,du] at hi ⊢

/-- A raised pair cannot meet another unit's unshared double across the
gap, even via an isolated unit away from the low center. -/
theorem separateColumn (hz : M.IsLowCenter z) (hl : 4 ≤ M.unitDeg z)
    (hi : M.unitDeg z = 4 → ∀ t, M.IsUnitVert t → M.Y.Adj z t → M.IsIsolatedUnit t)
    (fx : Fan M z x a b)
    (uy : M.IsUnitVert y) (zy : M.Y.Adj z y)
    (dc : M.IsDoubleVert c) (zc : M.Y.Adj z c) (yc : M.Y.Adj y c)
    (xc : ¬ M.Y.Adj x c) (hxy : x ≠ y) :
    ¬ M.Y.Adj b c ∧ ∀ u, M.IsIsolatedUnit u → M.Y.Adj b u → ¬ M.Y.Adj c u := by
  have ay : ¬ M.Y.Adj a y := fun h => hxy ((fx.exa y uy zy).mp h).symm
  have by' : ¬ M.Y.Adj b y := fun h => hxy ((fx.exb y uy zy).mp h).symm
  have col : Column M z x a b y c :=
    ⟨fx.iso.1,fx.zero,fx.da,fx.db,hz,uy,dc,hxy,fx.xa,fx.xb,fx.zx.symm,fx.iso.2 y uy,xc,
      fx.ab hz hl,fx.za.symm,ay,fx.zb.symm,by',zy,zc,yc⟩
  have rev : Column M z x b a y c :=
    ⟨fx.iso.1,fx.zero,fx.db,fx.da,hz,uy,dc,hxy,fx.xb,fx.xa,fx.zx.symm,fx.iso.2 y uy,xc,
      (fx.ab hz hl).symm,fx.zb.symm,by',fx.za.symm,ay,zy,zc,yc⟩
  refine ⟨col.no_cross hl hi,?_⟩
  intro u hu bu cu
  refine col.no_path (rev.no_cross hl hi) (col.no_cross hl hi) hu ?_ bu cu
  intro zu
  have eq := (fx.exb u hu.1 zu).mp bu
  exact xc (eq ▸ cu.symm)

/-- No original rim or isolated opposite corner between exclusive raises. -/
theorem separate (hz : M.IsLowCenter z) (hl : 4 ≤ M.unitDeg z)
    (hi : M.unitDeg z = 4 → ∀ t, M.IsUnitVert t → M.Y.Adj z t → M.IsIsolatedUnit t)
    (fx : Fan M z x a b) (fy : Fan M z y c d) (hxy : x ≠ y) :
    ¬ M.Y.Adj b c ∧ ∀ u, M.IsIsolatedUnit u → M.Y.Adj b u → ¬ M.Y.Adj c u :=
  separateColumn hz hl hi fx fy.iso.1 fy.zx fy.da fy.za fy.xa
    (fun h => hxy ((fy.exa x fx.iso.1 fx.zx).mp h.symm)) hxy


-- Testing simultaneous sharing needs one short row for each possible
-- adjacency between the two other doubles.
private lemma shared_row : rowCoeff (n := 6)
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
    [0,1,1,2,2,2,3,3,4,5,5] ≠ 0 := by decide +kernel

private lemma shared_chord_row : rowCoeff (n := 6)
    [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
    [0,0,1,1,2,2,2,3,3,4,5,5] ≠ 0 := by decide +kernel

private lemma missing (ux : M.IsUnitVert x) (uy : M.IsUnitVert y)
    (xy : x ≠ y) (nxy : ¬ M.Y.Adj x y)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (yb : M.Y.Adj y b) (ab : M.Y.Adj a b) : ¬ M.Y.Adj y a := by
  intro ya
  have h := common_double_clique_lt_demand_sum M x y xy nxy {a,b} (by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨da,xa,ya⟩
    · rw [mem_singleton.mp hi]; exact ⟨db,xb,yb⟩) (by simp [ab])
  rw [card_pair ab.ne,show M.demand x = 1 from ux,show M.demand y = 1 from uy] at h
  omega

set_option maxHeartbeats 2500000 in
theorem no_shared (hz : M.IsLowCenter z) (hl : 4 ≤ M.unitDeg z)
    (hi : M.unitDeg z = 4 → ∀ t, M.IsUnitVert t → M.Y.Adj z t → M.IsIsolatedUnit t)
    (ux : M.IsUnitVert x) (uy : M.IsUnitVert y)
    (zx : M.Y.Adj z x) (zy : M.Y.Adj z y) (xy : x ≠ y)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (dc : M.IsDoubleVert c)
    (ab : a ≠ b) (cb : c ≠ b)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b) (zc : M.Y.Adj z c)
    (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (yc : M.Y.Adj y c) (yb : M.Y.Adj y b) : False := by
  have nxy : ¬ M.Y.Adj x y := by
    rcases show M.unitDeg z = 4 ∨ 5 ≤ M.unitDeg z by omega with h|h
    · exact (hi h x ux zx).2 y uy
    · exact ((crowded_low_center_cliques_and_sharing M z hz).1 h).1 ⟨ux,zx⟩ ⟨uy,zy⟩ xy
  change M.demand a = 2 at da
  change M.demand b = 2 at db
  change M.demand c = 2 at dc
  change M.demand z = 3 at hz
  change M.demand x = 1 at ux
  change M.demand y = 1 at uy
  have na : ¬ M.IsUnitVert a := by unfold LoadedMinFailure.IsUnitVert; omega
  have nb : ¬ M.IsUnitVert b := by unfold LoadedMinFailure.IsUnitVert; omega
  have nc : ¬ M.IsUnitVert c := by unfold LoadedMinFailure.IsUnitVert; omega
  have eab := common_clique hz hl ux zx ⟨na,za,xa⟩ ⟨nb,zb,xb⟩ ab
  have ebc := common_clique hz hl uy zy ⟨nb,zb,yb⟩ ⟨nc,zc,yc⟩ cb.symm
  have nxc := missing uy ux xy.symm (mt Adj.symm nxy) dc db yc yb xb ebc.symm
  have nay := mt Adj.symm (missing ux uy xy nxy da db xa xb yb eab)
  have inj : Function.Injective ![x,a,b,z,y,c] := by
    have nd : [x,a,b,z,y,c].Nodup := by simp; grind
    simp at nd
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  refine no_center_boundary M z x y ![x,a,b,z,y,c] hz hl hi ?_ ?_
  · intro i
    fin_cases i <;> simp [LoadedMinFailure.IsUnitVert,da,db,hz,dc]
  by_cases ac : M.Y.Adj a c
  · refine boundary M ![x,a,b,z,y,c] 3
      [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
      [0,0,1,1,2,2,2,3,3,4,5,5] (by decide) (by decide) (by decide)
      shared_chord_row inj ?_ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [xa,xb,zx.symm,nxy,nxc,eab,za.symm,nay,ac,zb.symm,yb.symm,ebc,zy,zc,yc]
    · rw [show M.demand (![x,a,b,z,y,c] 3) = 3 from hz]; decide
    · intro i hk
      fin_cases i <;> simp [da,db,ux,uy,dc] at hk ⊢
  · refine boundary M ![x,a,b,z,y,c] 3
      [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
      [0,1,1,2,2,2,3,3,4,5,5] (by decide) (by decide) (by decide)
      shared_row inj ?_ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [xa,xb,zx.symm,nxy,nxc,eab,za.symm,nay,ac,zb.symm,yb.symm,ebc,zy,zc,yc]
    · rw [show M.demand (![x,a,b,z,y,c] 3) = 3 from hz]; decide
    · intro i hk
      fin_cases i <;> simp [da,db,ux,uy,dc] at hk ⊢


/-- The common doubles of neighboring units with pairs are disjoint,
and the low center has degree at most thirteen. -/
theorem not_all_pairs (hz : M.IsLowCenter z) (hl : 5 ≤ M.unitDeg z)
    (pairs : ∀ x, M.IsUnitVert x → M.Y.Adj z x →
      ∃ a b, M.IsDoubleVert a ∧ M.IsDoubleVert b ∧ a ≠ b ∧
        M.Y.Adj x a ∧ M.Y.Adj x b ∧ M.Y.Adj z a ∧ M.Y.Adj z b) : False := by
  classical
  let N := NFinset M.Y z
  let U := N ∩ M.units
  let F := fun x => N.filter fun w => M.IsDoubleVert w ∧ M.Y.Adj x w
  have get (x) (h : x ∈ U) : M.IsUnitVert x ∧ M.Y.Adj z x :=
    ⟨(mem_filter.mp (mem_inter.mp h).2).2,(mem_neighborFinset _ _ _).mp (mem_inter.mp h).1⟩
  have getF {x w} (h : w ∈ F x) : M.IsDoubleVert w ∧ M.Y.Adj x w ∧ M.Y.Adj z w :=
    ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,(mem_neighborFinset _ _ _).mp (mem_filter.mp h).1⟩
  have two (x) (hx : x ∈ U) : 2 ≤ (F x).card := by
    obtain ⟨ux,zx⟩ := get x hx
    obtain ⟨a,b,da,db,ab,xa,xb,za,zb⟩ := pairs x ux zx
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr za,da,xa⟩,
      b,mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr zb,db,xb⟩,ab⟩
  have dis : (U : Set M.Vert).PairwiseDisjoint F := by
    intro x hx y hy xy
    refine disjoint_left.mpr fun b xb yb => ?_
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((F x).erase b).card by
      rw [card_erase_of_mem xb]; have := two x hx; omega)
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((F y).erase b).card by
      rw [card_erase_of_mem yb]; have := two y hy; omega)
    obtain ⟨ab,ha⟩ := mem_erase.mp ha
    obtain ⟨cb,hc⟩ := mem_erase.mp hc
    obtain ⟨da,xa,za⟩ := getF ha
    obtain ⟨db,xb,zb⟩ := getF xb
    obtain ⟨dc,yc,zc⟩ := getF hc
    obtain ⟨ux,zx⟩ := get _ hx
    obtain ⟨uy,zy⟩ := get _ hy
    exact no_shared hz (by omega) (by intro e; omega) ux uy zx zy xy da db dc ab cb
      za zb zc xa xb yc (getF yb).2.1
  have apart : Disjoint U (U.biUnion F) := by
    refine disjoint_left.mpr fun w hw hb => ?_
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hb
    have a : M.demand w = 1 := (get w hw).1
    have b : M.demand w = 2 := (getF h).1
    omega
  have sub : U ∪ U.biUnion F ⊆ N := union_subset inter_subset_left
    (biUnion_subset.mpr fun _ _ => filter_subset _ _)
  have le := card_le_card sub
  rw [card_union_of_disjoint apart, card_biUnion dis] at le
  have b := sum_le_sum two
  rw [sum_const,smul_eq_mul] at b
  change 5 ≤ U.card at hl
  rw [LoadedMinFailure.IsLowCenter,LoadedMinFailure.demand,deg,
    Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at hz
  change (N.card : ℤ) + M.load z - 10 = 3 at hz
  omega


end Rows

attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
section Rotation

variable (C : TwoLayerCompletion M) (ℓ : Fin 2)
  (z : M.Vert) (P : M.Vert → Prop)

set_option quotPrecheck false
local notation "E" => (C.tri ℓ).graph.Dart
local notation "r" => (C.tri ℓ).map.rot.symm
local notation "s" => (C.tri ℓ).map.rot
local notation "O" => fun d : (C.tri ℓ).graph.Dart => (C.layerGraph ℓ).Adj d.fst d.snd

/-- All unit spokes at a vertex in a layer, filtered by a predicate. -/
noncomputable def selected : Finset E :=
  univ.filter fun d => d.fst = z ∧ O d ∧ M.IsUnitVert d.snd ∧ P d.snd

lemma mem_selected {d : E} : d ∈ selected C ℓ z P ↔
    d.fst = z ∧ O d ∧ M.IsUnitVert d.snd ∧ P d.snd :=
  mem_filter.trans (and_iff_right (mem_univ _))

private noncomputable def original : Finset E :=
  univ.filter fun d => d.fst = z ∧ O d

private lemma count_original : (original C ℓ z).card = deg (C.layerGraph ℓ) z := by
  classical
  rw [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree]
  apply card_bij (fun d _ => d.snd)
  · intro d hd
    obtain ⟨_,hs,h⟩ := mem_filter.mp hd
    exact (mem_neighborFinset _ _ _).mpr (hs ▸ h)
  · intro d hd e he h
    exact Dart.ext _ _ (Prod.ext (((mem_filter.mp hd).2.1).trans (mem_filter.mp he).2.1.symm) h)
  · intro x hx
    have h := (mem_neighborFinset _ _ _).mp hx
    exact ⟨⟨(z,x),C.layer_le_tri ℓ h⟩,mem_filter.mpr ⟨mem_univ _,rfl,h⟩,rfl⟩

private lemma split_graph (Q : M.Vert → Prop) [DecidablePred Q] :
    ((C.layerGraph 0).neighborFinset z |>.filter Q).card +
      ((C.layerGraph 1).neighborFinset z |>.filter Q).card =
        (M.Y.neighborFinset z |>.filter Q).card := by
  classical
  rw [← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_union,mem_filter,mem_neighborFinset,← C.layers_sup,sup_adj]
    tauto
  · refine disjoint_left.mpr fun v hv hv' => ?_
    exact disjoint_left.mp C.layers_disjoint z v
      ((mem_neighborFinset _ _ _).mp (mem_filter.mp hv).1)
      ((mem_neighborFinset _ _ _).mp (mem_filter.mp hv').1)

private lemma count_selected :
    (selected C ℓ z P).card =
      ((C.layerGraph ℓ).neighborFinset z |>.filter fun w => M.IsUnitVert w ∧ P w).card := by
  classical
  apply card_bij (fun d _ => d.snd)
  · intro d hd
    obtain ⟨_,hs,h,hu⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hs ▸ h),hu⟩
  · intro d hd e he h
    exact Dart.ext _ _ (Prod.ext (((mem_filter.mp hd).2.1).trans (mem_filter.mp he).2.1.symm) h)
  · intro x hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    have h := (mem_neighborFinset _ _ _).mp hx
    exact ⟨⟨(z,x),C.layer_le_tri ℓ h⟩,mem_filter.mpr ⟨mem_univ _,rfl,h,hu⟩,rfl⟩

lemma total_selected :
    (selected C 0 z P).card + (selected C 1 z P).card =
      ((NFinset M.Y z ∩ M.units).filter P).card := by
  rw [count_selected,count_selected,split_graph]
  congr 1
  ext w
  simp only [mem_filter,mem_inter,LoadedMinFailure.units,mem_univ,true_and,and_assoc,NFinset]

private lemma total_original (hz : M.IsLowCenter z) (hp : M.load z = 0) :
    (original C 0 z).card + (original C 1 z).card = 13 := by
  classical
  have h := split_graph C z (fun _ => True)
  simp only [filter_true,card_neighborFinset_eq_degree] at h
  rw [count_original,count_original]
  rw [LoadedMinFailure.IsLowCenter,LoadedMinFailure.demand] at hz
  simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hz ⊢
  omega

private lemma prev_eq (d : E) :
    r d = (C.facePerm ℓ (C.facePerm ℓ d)).symm := by
  apply (s).injective
  rw [Equiv.apply_symm_apply]
  exact ((C.tri ℓ).facePerm_cubed d).symm

private lemma prev_rim (d : E) (hd : C.IsWhollyOriginalDart ℓ d) :
    O (r d) ∧ M.Y.Adj d.snd (r d).snd := by
  have sub : C.layerGraph ℓ ≤ M.Y := by
    rw [← C.layers_sup]
    fin_cases ℓ
    · exact le_sup_left
    · exact le_sup_right
  have src (e : E) : (C.facePerm ℓ e).fst = e.snd := (C.tri ℓ).map.rot_fst e.symm
  rw [prev_eq]
  refine ⟨hd.2.2.symm, ?_⟩
  change M.Y.Adj d.snd (C.facePerm ℓ (C.facePerm ℓ d)).fst
  rw [src,← src d]
  exact sub hd.2.1

private lemma orbit_closed {prop : E → Prop} (d : E)
    (hd : prop d) (step : ∀ a, prop a → prop (s a)) :
    ∀ e : E, d.fst = e.fst → prop e := by
  intro e he
  obtain ⟨n, rfl⟩ := ((C.tri ℓ).map.rot_single_cycle d e he).exists_nat_pow_eq
  clear he
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact step _ ih

private lemma noSwap {W : Type*} [Fintype W] (T : SphereTriangulation W)
    (a b : T.graph.Dart) (ha : T.map.rot a = b) (hb : T.map.rot b = a) : False := by
  classical
  have orbit (n : ℕ) : (T.map.rot ^ n) a = a ∨ (T.map.rot ^ n) a = b := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · rw [h, ha]; exact Or.inr rfl
      · rw [h, hb]; exact Or.inl rfl
  have sub : T.graph.neighborFinset a.fst ⊆ ({a.snd, b.snd} : Finset W) := by
    intro w hw
    let d : T.graph.Dart := ⟨(a.fst, w), (T.graph.mem_neighborFinset _ _).mp hw⟩
    obtain ⟨n, hn⟩ := (T.map.rot_single_cycle a d rfl).exists_nat_pow_eq
    have h := orbit n
    rw [hn] at h
    exact mem_insert.mpr (h.imp (congrArg (fun e : T.graph.Dart => e.snd))
      (fun e => mem_singleton.mpr (congrArg (fun e : T.graph.Dart => e.snd) e)))
  have h := card_le_card sub
  rw [card_neighborFinset_eq_degree] at h
  have hmin := (exists_sphereTriangulation_completion.1 T).2.2.1 a.fst
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hmin
  have := card_insert_le a.snd ({b.snd} : Finset W)
  rw [card_singleton] at this
  omega


private lemma prev_src (d : E) : (r d).fst = d.fst := by
  rw [← (C.tri ℓ).map.rot_fst (r d), Equiv.apply_symm_apply]

variable (G : Finset (C.tri ℓ).graph.Dart)

/-- Local shape of a saturated rotation. Every ordinary full spoke has
a second ordinary unit on the other side of its next flank. -/
structure Shape : Prop where
  raised : ∀ d ∈ selected C ℓ z P,
    Fan M z d.snd (s d).snd (r d).snd ∧ O (s d) ∧ O (r d) ∧
      (∀ g ∈ G, g.fst ≠ (s d).snd) ∧ (∀ g ∈ G, g.fst ≠ (r d).snd)
  ordinary : ∀ d ∈ selected C ℓ z (fun x => ¬ P x),
    O (s d) ∧ ¬ M.IsUnitVert (s d).snd ∧ s (s d) ∈ selected C ℓ z (fun x => ¬ P x)
  single : M.unitDeg z = 6 → deg (C.layerGraph ℓ) z = 1 →
    ∀ d : E, d.fst = z → O d → M.IsDoubleVert d.snd ∧ ∀ g ∈ G, g.fst ≠ d.snd

local notation "A" => selected C ℓ z P
local notation "B" => selected C ℓ z (fun x => ¬ P x)
local notation "I" => original C ℓ z


private lemma alternating (H : Shape C ℓ z P G) (hb : (B).Nonempty) :
    (A).card = 0 ∧ (I).card = 2 * (B).card := by
  classical
  obtain ⟨d,hd⟩ := hb
  have sub : B ∪ (B).image s ⊆ I := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact mem_filter.mpr ⟨mem_univ _,((mem_selected _ _ _ _).mp h).1,((mem_selected _ _ _ _).mp h).2.1⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _, ((C.tri ℓ).map.rot_fst _).trans ((mem_selected _ _ _ _).mp hu).1,
        (H.ordinary u hu).1⟩
  have cover (e : E) (he : e.fst = z) : e ∈ B ∪ (B).image s := by
    refine orbit_closed C ℓ (prop := fun f => f ∈ B ∪ (B).image s) d (mem_union_left _ hd) ?_ e
      (((mem_selected _ _ _ _).mp hd).1.trans he.symm)
    intro f hf
    rcases mem_union.mp hf with h|h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (H.ordinary u hu).2.2
  have nonunit (e : E) (he : e ∈ (B).image s) : ¬ M.IsUnitVert e.snd := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact (H.ordinary u hu).2.1
  have dis : Disjoint B ((B).image s) :=
    disjoint_left.mpr fun e he he' => nonunit e he' ((mem_selected _ _ _ _).mp he).2.2.1
  have eq : I = B ∪ (B).image s :=
    Subset.antisymm (fun e he => cover e (mem_filter.mp he).2.1) sub
  constructor
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨fs,_,hu,hp⟩ := (mem_selected _ _ _ _).mp he
    rcases mem_union.mp (cover e fs) with h|h
    · exact ((mem_selected _ _ _ _).mp h).2.2.2 hp
    · exact nonunit e h hu
  rw [eq,card_union_of_disjoint dis,card_image_of_injective _ (s).injective,two_mul]


local notation "W" => A ∪ (A).image s ∪ (A).image r

private lemma slots (H : Shape C ℓ z P G) :
    W ⊆ I ∧ (W).card = 3 * (A).card ∧
    Disjoint A ((A).image s) ∧ Disjoint A ((A).image r) ∧
    Disjoint ((A).image s) ((A).image r) := by
  classical
  have ds : Disjoint A ((A).image s) := by
    refine disjoint_left.mpr fun d hd h => ?_
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have hu : M.demand (s e).snd = 1 := (H.raised _ hd).1.iso.1
    have hw : M.demand (s e).snd = 2 := (H.raised _ he).1.da
    omega
  have dr : Disjoint A ((A).image r) := by
    refine disjoint_left.mpr fun d hd h => ?_
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    have hu : M.demand (r e).snd = 1 := (H.raised _ hd).1.iso.1
    have hw : M.demand (r e).snd = 2 := (H.raised _ he).1.db
    omega
  have dsr : Disjoint ((A).image s) ((A).image r) := by
    refine disjoint_left.mpr fun d hd h => ?_
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨f,hf,h⟩ := mem_image.mp hd
    have ef := (H.raised _ he).1
    have ff := (H.raised _ hf).1
    have eq : e.snd = f.snd := (ff.exa _ ef.iso.1 ef.zx).mp (by rw [h]; exact ef.xb.symm)
    have ee : e = f := Dart.ext _ _ (Prod.ext
      (((mem_selected _ _ _ _).mp he).1.trans ((mem_selected _ _ _ _).mp hf).1.symm) eq)
    subst f
    exact ef.diff (congrArg (fun d : E => d.snd) h)
  refine ⟨?_,?_,ds,dr,dsr⟩
  · intro d hd
    simp only [mem_union] at hd
    rcases hd with (h|h)|h
    · have hs := (mem_selected _ _ _ _).mp h
      exact mem_filter.mpr ⟨mem_univ _,hs.1,hs.2.1⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,
        ((C.tri ℓ).map.rot_fst e).trans ((mem_selected _ _ _ _).mp he).1,(H.raised _ he).2.1⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,
        (prev_src _ _ e).trans ((mem_selected _ _ _ _).mp he).1,(H.raised _ he).2.2.1⟩
  · rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dr,dsr⟩),card_union_of_disjoint ds,
      card_image_of_injective _ (s).injective,card_image_of_injective _ (r).injective]
    omega

private lemma single_sector (H : Shape C ℓ z P G) (hz : M.IsLowCenter z)
    (hl : M.unitDeg z = 6) (hs : (I).card = 1) :
    ∃ d : E, d.fst = z ∧ C.FundedSector ℓ G d := by
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (I).card by omega)
  obtain ⟨_,fs,ho⟩ := mem_filter.mp hd
  have unique (e : E) (he : e.fst = z) (h : O e) : e = d :=
    card_le_one.mp hs.le e (mem_filter.mpr ⟨mem_univ _,he,h⟩) d hd
  have hn : ¬ O (r d) := by
    intro h
    have eq := unique _ ((prev_src _ _ d).trans fs) h
    have step : s d = d := by simpa only [eq] using Equiv.apply_symm_apply s d
    exact noSwap _ _ _ step step
  have h2 : ¬ O (r (r d)) := by
    intro h
    have eq := unique _ ((prev_src _ _ _).trans ((prev_src _ _ d).trans fs)) h
    exact noSwap _ (r d) d (Equiv.apply_symm_apply _ _) (by
      simpa only [eq] using Equiv.apply_symm_apply s (r d))
  exact ⟨d,fs,fs.symm ▸ hz,ho,H.single hl ((count_original C ℓ z).symm.trans hs) _ fs ho,
    fun h => hn (prev_rim C ℓ _ h).1,fun h => (hn h).elim,fun _ h => (h2 h).elim⟩


/-- The first or second dart after the outgoing flank may meet another
fan. It cannot be the incoming flank of the same fan, as this would
close a cycle containing just one raised unit. -/
private lemma different (H : Shape C ℓ z P G) (two : 2 ≤ (A).card)
    {d e : E} (hd : d ∈ A) (he : e ∈ A)
    (hit : r (r d) = s e ∨ (¬ O (r (r d)) ∧ r (r (r d)) = s e)) :
    d.snd ≠ e.snd := by
  intro eq
  have de : d = e := Dart.ext _ _ (Prod.ext
    (((mem_selected _ _ _ _).mp hd).1.trans ((mem_selected _ _ _ _).mp he).1.symm) eq)
  subst e
  have late : s (s d) = r d ∨ ¬ O (r (r d)) ∧ s (s d) = r (r d) := by
    rcases hit with h|⟨hn,h⟩
    · left; rw [← h,Equiv.apply_symm_apply]
    · right; exact ⟨hn,by rw [← h,Equiv.apply_symm_apply]⟩
  have block (v : E) (hv : v.fst = z) :
      v = d ∨ v = s d ∨ v = r d ∨ ¬ O (r (r d)) ∧ v = r (r d) := by
    refine orbit_closed C ℓ (prop := fun v =>
      v = d ∨ v = s d ∨ v = r d ∨ ¬ O (r (r d)) ∧ v = r (r d)) d
      (.inl rfl) ?_ v (((mem_selected _ _ _ _).mp hd).1.trans hv.symm)
    intro a h
    rcases h with rfl|rfl|rfl|⟨_,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr late)
    · exact .inl (Equiv.apply_symm_apply _ _)
    · exact .inr (.inr (.inl (Equiv.apply_symm_apply _ _)))
  have sub : A ⊆ {d} := by
    intro v hv
    obtain ⟨_,_,ds,dr,_⟩ := slots C ℓ z P G H
    obtain ⟨fs,ho,_⟩ := (mem_selected _ _ _ _).mp hv
    rcases block v fs with h|rfl|rfl|⟨hn,rfl⟩
    · exact mem_singleton.mpr h
    · exact (disjoint_left.mp ds hv (mem_image_of_mem _ hd)).elim
    · exact (disjoint_left.mp dr hv (mem_image_of_mem _ hd)).elim
    · exact (hn ho).elim
  have := card_le_card sub
  rw [card_singleton] at this
  omega

private lemma gap_sector (H : Shape C ℓ z P G)
    (hz : M.IsLowCenter z) (hl : 4 ≤ M.unitDeg z)
    (hi : M.unitDeg z = 4 → ∀ t, M.IsUnitVert t → M.Y.Adj z t → M.IsIsolatedUnit t)
    (two : 2 ≤ (A).card) {d e : E} (hd : d ∈ A) (he : e ∈ A)
    (hit : r (r d) = s e ∨ (¬ O (r (r d)) ∧ r (r (r d)) = s e)) :
    C.FundedSector ℓ G (r d) := by
  have fs := (prev_src C ℓ d).trans ((mem_selected _ _ _ _).mp hd).1
  obtain ⟨fd,_,ho,_,ng⟩ := H.raised d hd
  obtain ⟨fe,oe,_,ng',_⟩ := H.raised e he
  have sep := separate hz hl hi fd fe (different C ℓ z P G H two hd he hit)
  refine ⟨fs.symm ▸ hz,ho,⟨fd.db,ng⟩,?_,?_,?_⟩
  · intro hw
    obtain ⟨o,e'⟩ := prev_rim C ℓ _ hw
    rcases hit with h|h
    · rw [h] at e'
      exact sep.1 e'
    · exact h.1 o
  · intro h
    rw [hit.resolve_right (fun p => p.1 h)]
    exact ⟨⟨fe.da,ng'⟩,sep.2⟩
  · intro h _
    have heq := (hit.resolve_left (fun eq => h (eq.symm ▸ oe))).2
    rw [heq]
    exact ⟨⟨fe.da,ng'⟩,sep.2⟩


/-- With no eligible sector, each gap between two raised triples must
contain an extra original spoke. -/
private lemma extra_spoke (H : Shape C ℓ z P G)
    (hz : M.IsLowCenter z) (hl : 4 ≤ M.unitDeg z)
    (hi : M.unitDeg z = 4 → ∀ t, M.IsUnitVert t → M.Y.Adj z t → M.IsIsolatedUnit t)
    (two : 2 ≤ (A).card)
    (none : ∀ e : E, e.fst = z → ¬ C.FundedSector ℓ G e)
    (d : E) (hd : d ∈ A) :
    ∃ e ∈ I \ W, e = r (r d) ∨ ¬ O (r (r d)) ∧ e = r (r (r d)) := by
  classical
  obtain ⟨_,_,_,dr,sr⟩ := slots C ℓ z P G H
  have fs := (prev_src C ℓ d).trans ((mem_selected _ _ _ _).mp hd).1
  have fs' := (prev_src C ℓ (r d)).trans fs
  obtain ⟨fd,_,ho,_,ng⟩ := H.raised d hd
  have use := none (r d) fs
  have miss (e : E) (he : e ∈ A) :=
    mt (gap_sector C ℓ z P G H hz hl hi two hd he) use
  by_cases h : O (r (r d))
  · refine ⟨_,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fs',h⟩,?_⟩,.inl rfl⟩
    intro h'
    simp only [mem_union] at h'
    rcases h' with (k|k)|k
    · have ed : r d ∈ (A).image s := mem_image.mpr ⟨_,k,Equiv.apply_symm_apply _ _⟩
      exact disjoint_left.mp sr ed (mem_image_of_mem _ hd)
    · obtain ⟨e,he,eq⟩ := mem_image.mp k
      exact miss e he (.inl eq.symm)
    · obtain ⟨e,he,eq⟩ := mem_image.mp k
      rw [(r).injective eq] at he
      exact disjoint_left.mp dr he (mem_image_of_mem _ hd)
  have h' : O (r (r (r d))) := by
    by_contra hn
    exact use ⟨fs.symm ▸ hz,ho,⟨fd.db,ng⟩,fun q => h (prev_rim C ℓ _ q).1,
      fun k => (h k).elim,fun _ k => (hn k).elim⟩
  have fs'' := (prev_src C ℓ (r (r d))).trans fs'
  refine ⟨_,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fs'',h'⟩,?_⟩,.inr ⟨h,rfl⟩⟩
  intro k
  simp only [mem_union] at k
  rcases k with (k|k)|k
  · have ho := (H.raised _ k).2.1
    rw [Equiv.apply_symm_apply] at ho
    exact h ho
  · obtain ⟨e,he,eq⟩ := mem_image.mp k
    exact miss e he (.inr ⟨h,eq.symm⟩)
  · obtain ⟨e,he,eq⟩ := mem_image.mp k
    rw [(r).injective eq] at he
    exact h ((mem_selected _ _ _ _).mp he).2.1

private lemma packing (H : Shape C ℓ z P G)
    (hz : M.IsLowCenter z) (hl : 4 ≤ M.unitDeg z)
    (hi : M.unitDeg z = 4 → ∀ t, M.IsUnitVert t → M.Y.Adj z t → M.IsIsolatedUnit t)
    (none : ∀ e : E, e.fst = z → ¬ C.FundedSector ℓ G e) :
    3 * (A).card ≤ (I).card ∧ (2 ≤ (A).card → 3 * (A).card + 2 ≤ (I).card) := by
  obtain ⟨sub,size,_,_,_⟩ := slots C ℓ z P G H
  refine ⟨size ▸ card_le_card sub,fun two => ?_⟩
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp two
  obtain ⟨u,hu,eu⟩ := extra_spoke C ℓ z P G H hz hl hi two none a ha
  obtain ⟨v,hv,ev⟩ := extra_spoke C ℓ z P G H hz hl hi two none b hb
  have uv : u ≠ v := by
    rintro rfl
    rcases eu with h|h <;> rcases ev with k|k
    · exact ne ((r).injective ((r).injective (h.symm.trans k)))
    · have eq := (r).injective ((r).injective (h.symm.trans k.2))
      rw [eq] at ha
      exact k.1 (H.raised _ ha).2.2.1
    · have eq := (r).injective ((r).injective (k.symm.trans h.2))
      rw [eq] at hb
      exact h.1 (H.raised _ hb).2.2.1
    · exact ne ((r).injective ((r).injective ((r).injective (h.2.symm.trans k.2))))
  have count : 1 < (I \ W).card := one_lt_card.mpr ⟨u,hu,v,hv,uv⟩
  rw [card_sdiff_of_subset sub,size] at count
  omega


private lemma all_raised
    (G' : ∀ i, Finset (C.tri i).graph.Dart)
    (H : ∀ i, Shape C i z P (G' i))
    (he : ((NFinset M.Y z ∩ M.units).filter P).card = M.unitDeg z) :
    ∀ t, M.IsUnitVert t → M.Y.Adj z t → M.IsIsolatedUnit t := by
  intro t ht hzt
  have eq : (NFinset M.Y z ∩ M.units).filter P = NFinset M.Y z ∩ M.units :=
    eq_of_subset_of_card_le (filter_subset _ _) he.ge
  have hp : P t := (mem_filter.mp (show t ∈ (NFinset M.Y z ∩ M.units).filter P from
    eq.symm ▸ mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hzt,
      mem_filter.mpr ⟨mem_univ _,ht⟩⟩)).2
  obtain ⟨i,hi⟩ : ∃ i, (C.layerGraph i).Adj z t := by
    rw [← C.layers_sup,sup_adj] at hzt
    exact hzt.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  let d : (C.tri i).graph.Dart := ⟨(z,t),C.layer_le_tri i hi⟩
  exact ((H i).raised d ((mem_selected _ _ _ _).mpr ⟨rfl,hi,ht,hp⟩)).1.iso

private lemma sum_classes :
    (selected C 0 z P).card + (selected C 1 z P).card +
      ((selected C 0 z (fun x => ¬ P x)).card +
      (selected C 1 z (fun x => ¬ P x)).card) = M.unitDeg z := by
  rw [total_selected,total_selected]
  convert! card_filter_add_card_filter_not («s» := NFinset M.Y z ∩ M.units) P using 2
  congr 1
  ext x
  simp

/-- In each of the four tight cases the two layers together contain
a sector that can be charged without interfering with the transitions. -/
theorem sector (G' : ∀ i, Finset (C.tri i).graph.Dart)
    (hz : M.IsLowCenter z) (hp : M.load z = 0)
    (ht : let a := ((NFinset M.Y z ∩ M.units).filter P).card
      (M.unitDeg z = 4 ∧ a = 4) ∨ (M.unitDeg z = 5 ∧ (a = 3 ∨ a = 2)) ∨
      (M.unitDeg z = 6 ∧ a = 0))
    (H : ∀ i, Shape C i z P (G' i)) :
    ∃ i, ∃ d : (C.tri i).graph.Dart, d.fst = z ∧ C.FundedSector i (G' i) d := by
  classical
  dsimp only at ht
  by_contra! hn
  have htotal := total_original C z hz hp
  have hi (he : M.unitDeg z = 4) := all_raised C z P G' H (by omega)
  have h (i : Fin 2) := packing C i z P (G' i) (H i) hz (by omega) hi (hn i)
  have w (i : Fin 2) (hl : M.unitDeg z = 6) : (original C i z).card ≠ 1 := by
    intro he
    obtain ⟨d,hd,hf⟩ := single_sector C i z P (G' i) (H i) hz hl he
    exact hn i d hd hf
  have k (i : Fin 2) (hb : 0 < (selected C i z (fun x => ¬ P x)).card) :=
    alternating C i z P (G' i) (H i) (card_pos.mp hb)
  rw [← total_selected C z P] at ht
  have hsum := sum_classes C z P
  have h0 := h 0
  have h1 := h 1
  have k0 := k 0
  have k1 := k 1
  have w0 := w 0
  have w1 := w 1
  omega


open OwnerAccounts

/-- Saturated low-center claims expressed using the original flanks,
before choosing a layer or a corner. -/
structure Profile (C : TwoLayerCompletion M) (z : M.Vert)
    (P : M.Vert → Prop) (G : ∀ i, Finset (C.tri i).graph.Dart) : Prop where
  raised : ∀ x, M.IsUnitVert x → M.Y.Adj z x → P x →
    (flanks C x z).card = 2 ∧ M.IsIsolatedUnit x ∧ M.load x = 0 ∧
    ∀ w ∈ flanks C x z, M.IsDoubleVert w ∧ M.IsExclusiveAt z w x ∧
      ∀ i, ∀ g ∈ G i, g.fst ≠ w
  ordinary : ∀ x, M.IsUnitVert x → M.Y.Adj z x → ¬ P x →
    (flanks C x z).card = 2 ∧
    ∀ w ∈ flanks C x z, ¬ M.IsUnitVert w ∧
      ∃ y, M.IsUnitVert y ∧ M.Y.Adj z y ∧ ¬ P y ∧ y ≠ x ∧ w ∈ flanks C y z
  single : M.unitDeg z = 6 → ∀ w, M.Y.Adj z w → ¬ M.IsUnitVert w →
    (∀ x, M.IsUnitVert x → M.Y.Adj z x → ¬ P x → w ∉ flanks C x z) →
    M.IsDoubleVert w ∧ ∀ i, ∀ g ∈ G i, g.fst ≠ w

private lemma rotation_positions (d : E) (ho : O d) (w : M.Vert)
    (h : ∃ i, (C.origLink i d.fst).Adj d.snd w) :
    (w = (r d).snd ∧ O (r d)) ∨ (w = (s d).snd ∧ O (s d)) := by
  obtain ⟨i,hi⟩ := h
  have adj (j : Fin 2) (e : (C.tri j).graph.Dart) (hw : C.IsWhollyOriginalDart j e) :
      (C.layerGraph j).Adj e.fst (C.facePerm j (C.facePerm j e)).fst := by
    have hf : (C.facePerm j (C.facePerm j e)).snd = e.fst := by
      rw [← (show (C.facePerm j (C.facePerm j (C.facePerm j e))).fst =
        (C.facePerm j (C.facePerm j e)).snd from (C.tri j).map.rot_fst _)]
      rw [show C.facePerm j (C.facePerm j (C.facePerm j e)) = e from
        (C.tri j).facePerm_cubed e]
    have := hw.2.2.symm
    rwa [hf] at this
  have he : (C.layerGraph i).Adj d.fst d.snd := by
    rcases hi.2 with ⟨e,hf,hw,ha,_⟩|⟨e,hf,hw,_,ha⟩
    · rw [← hf,← ha]; exact hw.1
    · rw [← hf,← ha]; exact adj i e hw
  have eq : i = ℓ := by
    have hn := SimpleGraph.disjoint_left.mp C.layers_disjoint d.fst d.snd
    fin_cases i <;> fin_cases ℓ <;> first | rfl | exact (hn ho he).elim | exact (hn he ho).elim
  subst i
  rcases hi.2 with ⟨e,hf,hw,ha,hw'⟩|⟨e,hf,hw,hw',ha⟩
  · have de := Dart.ext e d (Prod.ext hf ha)
    subst e
    left
    rw [prev_eq]
    exact ⟨hw'.symm,hw.2.2.symm⟩
  · have de : r e = d := by
      apply Dart.ext
      apply Prod.ext
      · exact (prev_src C ℓ _).trans hf
      · rw [prev_eq]; exact ha
    right
    rw [← de, Equiv.apply_symm_apply]
    exact ⟨hw'.symm,hw.1⟩

private lemma centered {x z w : M.Vert} (h : w ∈ flanks C x z) :
    ∃ i, (C.origLink i z).Adj w x := by
  obtain ⟨i,hi⟩ := (flank_mem _ _ _ _).mp h
  exact (turn_corner _ i _ _ _ hi).2.2.2

private lemma actual (d : E) (ho : O d) (h : (flanks C d.snd d.fst).card = 2) :
    (s d).snd ∈ flanks C d.snd d.fst ∧ (r d).snd ∈ flanks C d.snd d.fst ∧
      O (s d) ∧ O (r d) ∧ (s d).snd ≠ (r d).snd := by
  have positions (w) (hw : w ∈ flanks C d.snd d.fst) :=
    rotation_positions C ℓ d ho w ((centered C hw).imp fun _ he => he.symm)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (flanks C d.snd d.fst).card by omega)
  have left := positions _ ha
  have right := positions _ hb
  grind


private lemma sublayer : C.layerGraph ℓ ≤ M.Y := by
  rw [← C.layers_sup]
  fin_cases ℓ
  · exact le_sup_left
  · exact le_sup_right

private lemma shape_of_profile (G' : ∀ i, Finset (C.tri i).graph.Dart)
    (H : Profile C z P G') : Shape C ℓ z P (G' ℓ) := by
  classical
  constructor
  · intro d hd
    obtain ⟨fs,ho,hu,hp⟩ := (mem_selected _ _ _ _).mp hd
    subst z
    obtain ⟨h2,hi,h0,info⟩ := H.raised _ hu (sublayer C ℓ ho) hp
    obtain ⟨hs,hr,os',or',ne⟩ := actual C ℓ d ho h2
    obtain ⟨ds,exs,gs⟩ := info _ hs
    obtain ⟨dr,exr,gr⟩ := info _ hr
    refine ⟨⟨hi,h0,sublayer C ℓ ho,ds,dr,ne,?_,?_,exs,exr⟩,os',or',gs ℓ,gr ℓ⟩
    · rw [(C.tri ℓ).map.rot_fst] at os'
      exact sublayer C ℓ os'
    · rw [prev_src] at or'
      exact sublayer C ℓ or'
  · intro d hd
    obtain ⟨fs,ho,hu,hp⟩ := (mem_selected _ _ _ _).mp hd
    subst z
    obtain ⟨h2,info⟩ := H.ordinary _ hu (sublayer C ℓ ho) hp
    obtain ⟨hs,_,os',_,_⟩ := actual C ℓ d ho h2
    obtain ⟨nu,y,uy,_,py,ne,hw⟩ := info _ hs
    have hturn : ∃ i, (C.origLink i (s d).fst).Adj (s d).snd y := by
      rw [(C.tri ℓ).map.rot_fst]
      exact centered C hw
    rcases rotation_positions C ℓ (s d) os' y hturn with h|⟨eq,oo⟩
    · exact (ne (h.1.trans (congrArg (fun v : E => v.snd) (Equiv.symm_apply_apply _ _)))).elim
    subst y
    exact ⟨os',nu,(mem_selected _ _ _ _).mpr
      ⟨by rw [(C.tri ℓ).map.rot_fst,(C.tri ℓ).map.rot_fst],oo,uy,py⟩⟩
  · intro hl h1 d fs ho
    subst z
    have one : (original C ℓ d.fst).card = 1 := (count_original _ _ _).trans h1
    have hd : d ∈ original C ℓ d.fst := mem_filter.mpr ⟨mem_univ _,rfl,ho⟩
    have no (e : E) (he : e.fst = d.fst) (orig : O e) : e = d :=
      card_le_one.mp one.le e (mem_filter.mpr ⟨mem_univ _,he,orig⟩) d hd
    have ns : ¬ O (s d) := by
      intro h
      have eq := no _ ((C.tri ℓ).map.rot_fst _) h
      exact noSwap _ _ _ eq eq
    have nr : ¬ O (r d) := by
      intro h
      have eq := no _ (prev_src C ℓ _) h
      have sd : s d = d := by simpa only [eq] using Equiv.apply_symm_apply s d
      exact ns (sd.symm ▸ ho)
    have zu := sublayer C ℓ ho
    have nu : ¬ M.IsUnitVert d.snd := by
      intro hu
      have h2 : (flanks C d.snd d.fst).card = 2 := by
        by_cases p : P d.snd
        · exact (H.raised _ hu zu p).1
        · exact (H.ordinary _ hu zu p).1
      exact ns (actual C ℓ d ho h2).2.2.1
    have nh (x) (_ : M.IsUnitVert x) (_ : M.Y.Adj d.fst x) (_ : ¬ P x)
        (hw : d.snd ∈ flanks C x d.fst) : False := by
      rcases rotation_positions C ℓ d ho x (centered C hw) with h|h
      · exact nr h.2
      · exact ns h.2
    obtain ⟨db,ng⟩ := H.single hl _ zu nu nh
    exact ⟨db,ng ℓ⟩

theorem Profile.sector {C : TwoLayerCompletion M} {z : M.Vert} {P : M.Vert → Prop}
    {G : ∀ i, Finset (C.tri i).graph.Dart} (H : Profile C z P G)
    (hz : M.IsLowCenter z) (hp : M.load z = 0)
    (ht : let a := ((NFinset M.Y z ∩ M.units).filter P).card
      (M.unitDeg z = 4 ∧ a = 4) ∨ (M.unitDeg z = 5 ∧ (a = 3 ∨ a = 2)) ∨
      (M.unitDeg z = 6 ∧ a = 0)) :
    ∃ i, ∃ d : (C.tri i).graph.Dart, d.fst = z ∧ C.FundedSector i (G i) d :=
  LowGap.sector C z P G hz hp ht (fun i => shape_of_profile C i z P G H)

end Rotation
end EarthMoon.LowGap
