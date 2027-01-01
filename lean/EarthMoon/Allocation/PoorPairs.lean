import EarthMoon.Allocation.LowGapSeparation
import EarthMoon.Allocation.LowLists
import EarthMoon.Allocation.FourFiveOwners
import EarthMoon.Local.DoubleTriangles

/-!
# Common doubles at crowded low centers

A signed five-vertex test forces a clique outside the two common doubles and the
center. At load two, the two-mark restriction instead rules out the extra unit
on either double. This gives Step 1 of the remaining four- and five-center orders.
-/

namespace EarthMoon.OwnerAccounts
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {x y z a b c : M.Vert}

namespace PoorPairs

omit [Fintype V] in
private lemma degSet (G : SimpleGraph V) (s : Finset V) (x : {v // v ∈ s}) :
    deg (G.induce (s : Set V)) x = (s.filter (G.Adj x.val)).card := by
  classical
  let e : (G.induce (s : Set V)).neighborSet x ≃ {u : V // u ∈ s.filter (G.Adj x.val)} :=
    { toFun := fun y => ⟨y.val.val,Finset.mem_filter.mpr ⟨y.val.property,y.property⟩⟩
      invFun := fun y => ⟨⟨y.val,(Finset.mem_filter.mp y.property).1⟩,
          (Finset.mem_filter.mp y.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [deg, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma outsideDegree (M : LoadedMinFailure D) (F B : Finset M.Vert) (hc : ∀ w, w ∈ F ↔ w ∉ B)
    (v : {v // v ∈ F}) :
    deg (M.Y.induce (F : Set M.Vert)) v + (B.filter (M.Y.Adj v.val)).card = deg M.Y v.val := by
  classical
  rw [degSet, ← Owners.degAll]
  have hu : F ∪ B = Finset.univ := by ext; simp [hc]; tauto
  have hd : Disjoint F B := Finset.disjoint_left.mpr (fun a h => (hc a).mp h)
  rw [← hu, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]

private lemma pathThree {W : Type*} {G : SimpleGraph W} {a b c : W}
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c) (miss : ¬ G.Adj a c) :
    IsInducedPath G [a,b,c] := by
  refine ⟨by simp [ab.ne,bc.ne,ac],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ab,bc,ab.symm,bc.symm,miss,mt Adj.symm miss]

/-- At load two, omitting any pair of nonadjacent marks away from a linked pair
    of double neighbors leaves no induced three-unit path on that pair. -/
lemma marked_pair {r t : M.Vert} (hi : M.IsIsolatedUnit x) (g : 2 ≤ M.load x)
    (hmin : ∀ v, M.Y.Adj x v → M.load x ≤ M.load v)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (ab : M.Y.Adj a b) (dy : M.IsUnitVert y) (yx : y ≠ x) (ya : M.Y.Adj y a)
    (yb : ¬ M.Y.Adj y b) (xr : M.Y.Adj x r) (xt : M.Y.Adj x t)
    (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) (ar : a ≠ r) (at' : a ≠ t)
    (br : b ≠ r) (bt : b ≠ t) : False := by
  classical
  obtain ⟨R,hH,_,mem,q⟩ := (residual_unit_leaf_potential M).2.2 x r t hi rt nrt xr xt
  have hc : 4 ≤ R.fVerts.card := by
    have hs : univ ⊆ R.fVerts ∪ ({x,r,t} : Finset M.Vert) := by
      intro v _
      simp [mem]
      tauto
    have l := (card_le_card hs).trans (card_union_le ..)
    rw [card_univ,Fintype.card_coe] at l
    have h3 := (card_insert_le x ({r,t} : Finset M.Vert)).trans (Nat.succ_le_succ (card_le_two ..))
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
    omega
  have hh : R.H ≤ 14 := by
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.1
    have := hmin r xr
    have := hmin t xt
    omega
  have dem (v : R.FVert) : R.cDemand v = M.demand v.val - (if M.Y.Adj x v.val then 1 else 0) := by
    have eq := outsideDegree M R.fVerts {x,r,t} (by simp [mem,not_or]) v
    rw [card_filter,sum_insert (by simp [xr.ne,xt.ne]),sum_pair rt,
      adj_comm (u := v.val) (v := x), adj_comm (u := v.val) (v := r),
      adj_comm (u := v.val) (v := t)] at eq
    change deg R.F v + _ = _ at eq
    unfold ProperChargedRestriction.cDemand LoadedMinFailure.demand
    rw [q]
    by_cases e : M.Y.Adj x v.val <;> simp only [e,↓reduceIte] at eq ⊢ <;> omega
  have xy := hi.2 y dy
  let A : R.FVert := ⟨a,(mem _).mpr ⟨xa.ne',ar,at'⟩⟩
  let B : R.FVert := ⟨b,(mem _).mpr ⟨xb.ne',br,bt⟩⟩
  let Y : R.FVert := ⟨y,(mem _).mpr ⟨yx,fun e => xy (e.symm ▸ xr),fun e => xy (e.symm ▸ xt)⟩⟩
  have ca : R.IsCUnit A := by
    simp [ProperChargedRestriction.IsCUnit,dem,A,xa,show M.demand a = 2 from da]
  have cb : R.IsCUnit B := by
    simp [ProperChargedRestriction.IsCUnit,dem,B,xb,show M.demand b = 2 from db]
  have cy : R.IsCUnit Y := by
    simp [ProperChargedRestriction.IsCUnit,dem,Y,xy,show M.demand y = 1 from dy]
  have hpath : IsInducedPath R.F [Y,A,B] :=
    pathThree (a := Y) (b := A) (c := B) ya ab
      (fun e => xy ((show y = b from congrArg Subtype.val e).symm ▸ xb)) yb
  have h0 := ((three_unit_path_charge_thresholds M R hc Y A B cy ca cb hpath).1 hh).2.1
  rw [q] at h0
  change M.load a + _ = 0 at h0
  have := hmin a xa
  omega
lemma missing (ux : M.IsUnitVert x) (uy : M.IsUnitVert y)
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

open LowGap

private lemma pair_row : rowCoeff (n := 5)
    [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(1,4),(3,4)]
    [1,1,2,2,3,3,3,4] ≠ 0 := by decide +kernel

set_option maxHeartbeats 800000 in
lemma pair_clique (hi : M.IsIsolatedUnit x) (hz : M.IsLowCenter z) (zx : M.Y.Adj z x)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b) (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (ab : M.Y.Adj a b) (dy : M.IsUnitVert y) (yx : y ≠ x) (zy : M.Y.Adj z y)
    (ya : M.Y.Adj y a) (yb : ¬ M.Y.Adj y b) :
    M.Y.IsClique {w | M.Y.Adj x w ∧ w ≠ z ∧ w ≠ a ∧ w ≠ b} := by
  have nxy := hi.2 y dy
  have by' : b ≠ y := by rintro rfl; exact nxy xb
  have inj : Function.Injective ![x,a,b,z,y] := by
    intro i j
    have nd : [x,a,b,z,y].Nodup := by
      simp [xa.ne,xb.ne,zx.ne',yx.symm,ab.ne,za.ne',ya.ne',zb.ne',by',zy.ne]
    simp only [List.nodup_cons,List.mem_cons] at nd
    fin_cases i <;> fin_cases j <;> simp <;> grind
  have hc : M.Y.IsClique {w | (∀ i, w ≠ ![x,a,b,z,y] i) ∧ M.Y.Adj x w} := by
    refine boundary M ![x,a,b,z,y] 0
      [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(1,4),(3,4)]
      [1,1,2,2,3,3,3,4] (by decide) (by decide) (by decide)
      pair_row inj ?_ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [xa,xb,zx.symm,nxy,ab,za.symm,ya.symm,zb.symm,mt Adj.symm yb,zy]
    · rw [show M.demand (![x,a,b,z,y] 0) = 1 from hi.1]; decide
    · have ha : M.demand a = 2 := da
      have hb : M.demand b = 2 := db
      have hz' : M.demand z = 3 := hz
      have hy : M.demand y = 1 := dy
      intro i h
      fin_cases i <;> simp [ha,hb,hz',hy] at h ⊢
  have sub (w) (h : M.Y.Adj x w ∧ w ≠ z ∧ w ≠ a ∧ w ≠ b) :
      (∀ i, w ≠ ![x,a,b,z,y] i) ∧ M.Y.Adj x w := by
    obtain ⟨hw,wz,wa,wb⟩ := h
    have wy : w ≠ y := by rintro rfl; exact nxy hw
    exact ⟨by intro i; fin_cases i <;> simp [hw.ne',wz,wa,wb,wy],hw⟩
  exact fun i hi j hj => hc (sub i hi) (sub j hj)

lemma double_count (hi : M.IsIsolatedUnit x) :
    (M.doubles.filter (M.Y.Adj x)).card + (M.centers.filter (M.Y.Adj x)).card + M.load x = 11 := by
  have he : (M.doubles.filter (M.Y.Adj x)) ∪ (M.centers.filter (M.Y.Adj x)) =
      M.Y.neighborFinset x := by
    ext v
    simp [LoadedMinFailure.doubles,LoadedMinFailure.centers,LoadedMinFailure.IsDoubleVert,
      LoadedMinFailure.IsCenterVert]
    have := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 v).1
    by_cases h : M.Y.Adj x v
    · have ne : M.demand v ≠ 1 := fun e => hi.2 v e h
      simp [h]
      omega
    · simp [h]
  have hd : Disjoint (M.doubles.filter (M.Y.Adj x)) (M.centers.filter (M.Y.Adj x)) := by
    refine disjoint_left.mpr (fun v hv kv => ?_)
    have h : M.demand v = 2 := (mem_filter.mp (mem_filter.mp hv).1).2
    have k : 3 ≤ M.demand v := (mem_filter.mp (mem_filter.mp kv).1).2
    omega
  rw [←card_union_of_disjoint hd,he]
  have hx := hi.1
  rw [LoadedMinFailure.IsUnitVert,LoadedMinFailure.demand,deg,
    Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at hx
  omega

lemma loaded (hi : M.IsIsolatedUnit x)
    (cl : M.Y.IsClique {w | M.Y.Adj x w ∧ w ≠ z ∧ w ≠ a ∧ w ≠ b}) :
    1 ≤ M.load x := by
  let N := M.Y.neighborFinset x
  let B := ({a,b,z} : Finset M.Vert)
  have sub (w) (hw : w ∈ N \ B) : M.Y.Adj x w ∧ w ≠ z ∧ w ≠ a ∧ w ≠ b := by
    simp [N,B,not_or] at hw
    tauto
  have hs : M.Y.IsClique (↑(insert x (N \ B)) : Set M.Vert) := by
    rw [coe_insert, isClique_insert]
    exact ⟨fun i hi j hj => cl (sub i hi) (sub j hj),fun i hi _ => (sub i hi).1⟩
  have hb := not_isBiplanar_completeGraph_nine.2.2 M.Y
    (isPlanar_induce_and_deleteEdges.{_,0}.2.2.2.2.2.2.1 D _ M.isBiplanar_D) _ hs
  have hx := hi.1
  rw [LoadedMinFailure.IsUnitVert,LoadedMinFailure.demand,deg,
    Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at hx
  rw [card_insert_of_notMem (fun h => (sub _ h).1.ne rfl)] at hb
  have h3 : B.card ≤ 3 :=
    (card_insert_le a ({b,z} : Finset M.Vert)).trans (Nat.succ_le_succ (card_le_two ..))
  have := card_le_card_sdiff_add_card (s := N) (t := B)
  change ((N.card : ℤ) + _ - _ = _) at hx
  omega

private lemma double_ne_low (d : M.IsDoubleVert a) (h : M.IsLowCenter z) : a ≠ z := by
  rintro rfl
  exact (show (2:ℤ) ≠ 3 by decide) ((show M.demand a = 2 from d).symm.trans h)

private lemma common (hz : M.IsLowCenter z) (hl : 4 ≤ M.unitDeg z)
    (hi : M.IsIsolatedUnit x) (zx : M.Y.Adj z x)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b) (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (ne : a ≠ b) : M.Y.Adj a b :=
  common_clique hz hl hi.1 zx ⟨fun u => hi.2 a u xa,za,xa⟩
    ⟨fun u => hi.2 b u xb,zb,xb⟩ ne

private lemma no_external (hc : C.IsClosedUnit x) (hi : M.IsIsolatedUnit x)
    (hr : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5}:Finset ℕ))
    (hmin : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y) (hz : M.IsLowCenter z)
    (zx : M.Y.Adj z x) (hl : 4 ≤ M.unitDeg z)
    (h5 : (M.centers.filter (M.Y.Adj x)).card = 5 →
      ∃ t, M.IsLowCenter t ∧ M.Y.Adj t x ∧ t ≠ z ∧ (claims M t x).card ≤ 1)
    (da : M.IsDoubleVert a) (db : M.IsDoubleVert b) (ne : a ≠ b)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b) (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (dy : M.IsUnitVert y) (yx : y ≠ x) (zy : M.Y.Adj z y) (ya : M.Y.Adj y a) : False := by
  have ab := common hz hl hi zx za zb xa xb ne
  have yb := missing hi.1 dy yx.symm (hi.2 y dy) db da xb xa ya ab.symm
  have cl := pair_clique hi hz zx da db za zb xa xb ab dy yx zy ya yb
  have gl := loaded hi cl
  have gu := (remaining_four_five_center_orders_coverage C x hc hi hr hmin).1
  simp only [mem_insert,mem_singleton] at hr
  let K := M.doubles.filter (M.Y.Adj x) \ {a,b}
  have sz : 11 ≤ K.card + 2 + (M.centers.filter (M.Y.Adj x)).card + M.load x := by
    have le : (M.doubles.filter (M.Y.Adj x)).card ≤ K.card + 2 :=
      (card_le_card_sdiff_add_card (s := M.doubles.filter (M.Y.Adj x))
        (t := ({a,b}:Finset M.Vert))).trans (Nat.add_le_add_left (card_le_two ..) _)
    have := double_count hi
    omega
  have sub (w) (hw : w ∈ K) : M.IsDoubleVert w ∧ M.Y.Adj x w := by
    obtain ⟨dw,xw⟩ := mem_filter.mp (mem_sdiff.mp hw).1
    exact ⟨(mem_filter.mp dw).2,xw⟩
  have out (w) (hw : w ∈ K) : M.Y.Adj x w ∧ w ≠ z ∧ w ≠ a ∧ w ≠ b := by
    have := (mem_sdiff.mp hw).2
    simp [not_or] at this
    exact ⟨(sub w hw).2,double_ne_low (sub w hw).1 hz,this⟩
  obtain ⟨c,ch⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨dc,xc⟩ := sub c ch
  by_cases g : 2 ≤ M.load x
  · obtain ⟨_,cz,ca,cb⟩ := out c ch
    have zc : ¬ M.Y.Adj z c := by
      intro h
      have ac := common hz hl hi zx za h xa xc ca.symm
      have hsub := local_min_load_two_double_matching M x hi g hmin a da xa
      rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff_subsingleton] at hsub
      exact cb (congrArg Subtype.val (hsub.elim ⟨c,dc,xc,ac⟩ ⟨b,db,xb,ab⟩))
    exact marked_pair hi g hmin da db xa xb ab dy yx ya yb zx.symm xc cz.symm zc
      za.ne' ca.symm zb.ne' cb.symm
  have ck : M.Y.IsClique (K : Set M.Vert) := fun i hi j hj => cl (out i hi) (out j hj)
  have le := unit_double_neighbors_clique_le_three M x hi.1 K sub ck
  obtain ⟨t,ht,tx,tz,hp⟩ := h5 (by omega)
  have center : M.IsCenterVert t := (show M.demand t = 3 from ht).ge
  have tk (w) (hw : w ∈ K) : M.Y.Adj t w :=
    cl ⟨tx.symm,tz,(double_ne_low da ht).symm,(double_ne_low db ht).symm⟩
      (out w hw) (double_ne_low (sub w hw).1 ht).symm
  have tri := double_triangle_spokes_exclusive_le_four M x t hi.1 center tx.symm K
    (by omega) sub ck ⟨c,ch,tk c ch⟩
  have lk : K ⊆ claims M t x := by
    intro w hw
    exact mem_claims.mpr ⟨tk w hw,(sub w hw).1,.inr ⟨tx,tri.2.2
      ((show M.demand t = 3 from ht).le.trans (by decide)) w hw⟩⟩
  have := card_le_card lk
  omega

end PoorPairs

/-- A center lacking the two exclusive doubles for a half offer sees at most
    one double of this owner. At five centers, one further poor center suffices. -/
theorem poor_pair (hc : C.IsClosedUnit x) (hi : M.IsIsolatedUnit x)
    (hr : (M.centers.filter (M.Y.Adj x)).card ∈ ({4,5}:Finset ℕ))
    (hmin : ∀ y, M.Y.Adj x y → M.load x ≤ M.load y) (hz : M.IsLowCenter z)
    (zx : M.Y.Adj z x) (hl : 4 ≤ M.unitDeg z) (hp : (claims M z x).card ≤ 1)
    (h5 : (M.centers.filter (M.Y.Adj x)).card = 5 →
      ∃ t, M.IsLowCenter t ∧ M.Y.Adj t x ∧ t ≠ z ∧ (claims M t x).card ≤ 1) :
    (M.doubles.filter (fun w => M.Y.Adj x w ∧ M.Y.Adj z w)).card ≤ 1 := by
  let A := M.doubles.filter (fun w => M.Y.Adj x w ∧ M.Y.Adj z w)
  have claim (a b) (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) : a ∈ claims M z x := by
    obtain ⟨da,xa,za⟩ := mem_filter.mp ha
    obtain ⟨db,xb,zb⟩ := mem_filter.mp hb
    refine mem_claims.mpr ⟨za,(mem_filter.mp da).2,.inr ⟨zx,?_⟩⟩
    intro y dy zy
    refine ⟨fun ay => by_contra fun yx => ?_,fun e => e.symm ▸ xa.symm⟩
    exact PoorPairs.no_external hc hi hr hmin hz zx hl h5
      (mem_filter.mp da).2 (mem_filter.mp db).2 ab za zb xa xb dy yx zy ay.symm
  by_contra! h
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp h
  exact ab (card_le_one.mp hp a (claim a b ha hb ab) b (claim b a hb ha ab.symm))

end EarthMoon.OwnerAccounts
