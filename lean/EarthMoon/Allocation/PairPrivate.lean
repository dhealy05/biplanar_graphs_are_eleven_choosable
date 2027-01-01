import EarthMoon.Allocation.FiveOwners

/-!
# A private endpoint on a pair of double neighbors

Two marks with at least two center exemptions give excess at most sixteen.
Competing unit neighbors then give either a forbidden four-unit tree
or a short row on a cycle through the pair.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x y z a b c d r u v w t : M.Vert} {i j : Fin 2}

private noncomputable abbrev dbl (M : LoadedMinFailure D) (x : M.Vert) :=
  M.doubles.filter (M.Y.Adj x)

private lemma dbl_mem : a ∈ dbl M x ↔ DX M x a := by
  simp [dbl,LoadedMinFailure.doubles,DX]

section Merge
open TripleMarks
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

private lemma hand (G : SimpleGraph V) :
    ∑ u, deg G u = 2 * numEdges G := by
  classical
  simp only [deg, numEdges, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    ← edgeFinset_card, sum_degrees_eq_twice_card_edges]

private lemma doubleEdges (G : SimpleGraph V) (s : Finset V) :
    2 * inducedEdges G s = ∑ v ∈ s, (s.filter (G.Adj v)).card := by
  classical
  change 2 * numEdges (G.induce (s : Set V)) = _
  rw [← hand,
    Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl (fun x _ => degSet G s x)

private lemma addEdges [DecidableEq V] (G : SimpleGraph V) (s : Finset V) (x : V) (hx : x ∉ s) :
    inducedEdges G (insert x s) = inducedEdges G s + (s.filter (G.Adj x)).card := by
  classical
  have e := doubleEdges G (insert x s)
  rw [Finset.sum_insert hx, Finset.filter_insert, ite_eq_right (G.loopless.irrefl x)] at e
  have hs : ∑ v ∈ s, ((insert x s).filter (G.Adj v)).card =
      2 * inducedEdges G s + (s.filter (G.Adj x)).card := by
    rw [doubleEdges, Finset.card_filter (G.Adj x), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.filter_insert]
    by_cases h : G.Adj v x
    · rw [ite_eq_left h, ite_eq_left h.symm, Finset.card_insert_of_notMem (by simp [hx])]
    · rw [ite_eq_right h, ite_eq_right (mt Adj.symm h),add_zero]
  omega

private lemma hPot {M : LoadedMinFailure D} (R : ProperChargedRestriction M) :
    R.H = R.piPot Finset.univ := by
  classical
  have hn : Fintype.card R.FVert = R.fVerts.card := Fintype.card_coe _
  have h := hand R.F
  have he := doubleEdges R.F Finset.univ
  simp_rw [Owners.degAll] at he
  have hi : inducedEdges R.F Finset.univ = numEdges R.F := by omega
  have hh : ∑ u, (deg R.F u : ℤ) = 2 * (numEdges R.F : ℤ) := by exact_mod_cast h
  simp only [ProperChargedRestriction.piPot, ProperChargedRestriction.H,
    ProperChargedRestriction.cDemand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, hi, hh]
  omega

private lemma fourTree (R : ProperChargedRestriction M) (a b c e : R.FVert)
    (ca : R.IsCUnit a) (cb : R.IsCUnit b) (cc : R.IsCUnit c) (ce : R.IsCUnit e)
    (ab : R.F.Adj a b) (bc : R.F.Adj b c) (ec : R.F.Adj c e)
    (ac : a ≠ c) (ae : a ≠ e) (be : b ≠ e)
    (nac : ¬ R.F.Adj a c) (nae : ¬ R.F.Adj a e) (nbe : ¬ R.F.Adj b e) :
    17 ≤ R.H := by
  classical
  have add (v w : R.FVert) (S : Finset R.FVert) (ws : w ∈ S) (vw : R.F.Adj v w)
      (conn : (R.F.induce (S : Set R.FVert)).Connected) :
      (R.F.induce (↑(insert v S : Finset R.FVert) : Set R.FVert)).Connected := by
    rw [show (↑(insert v S : Finset R.FVert) : Set R.FVert) = {v} ∪ (S : Set R.FVert)
        by ext; simp]
    have h : (R.F.induce {v}).Preconnected := fun i j =>
      (Subsingleton.elim i j) ▸ Reachable.rfl
    exact connected_induce_union h conn.preconnected (Set.mem_singleton v) ws vw
  let T : Finset R.FVert := {a,b,c,e}
  have conn : (R.F.induce (T : Set R.FVert)).Connected := by
    apply add a b _ (by simp) ab
    apply add b c _ (by simp) bc
    rw [show (↑({c,e} : Finset R.FVert) : Set R.FVert) = {c,e} by ext; simp]
    exact induce_pair_connected_of_adj ec
  have sz : T.card = 4 := by simp [T,ab.ne,bc.ne,ec.ne,ac,ae,be]
  have h := doubleEdges R.F T
  simp [T,ab.ne,bc.ne,ec.ne,ac,ae,be,card_filter,-sum_boole,ab,bc,ec,ab.symm,bc.symm,
    ec.symm,nac,nae,nbe,mt Adj.symm nac,mt Adj.symm nae,mt Adj.symm nbe] at h
  have h' : inducedEdges R.F T + 1 = T.card := by rw [sz]; unfold T; omega
  have := (residual_unit_leaf_potential M).2.1 R T univ (by simp [T])
    (subset_univ _) conn h' (by simp [T,ca,cb,cc,ce])
  rw [← hPot,sz] at this
  omega


/-- Two marks with at least two center exemptions leave every unmarked double
    neighbor and every other unit as a residual unit. -/
lemma Short.merge_centers (h : Short P x) (xr : M.Y.Adj x r) (xy : M.Y.Adj x y)
    (ry : r ≠ y) (miss : ¬M.Y.Adj r y)
    (E : Finset M.Vert) (ex : x ∈ E) (sz : 3 ≤ E.card)
    (cl : M.Y.IsClique (E : Set M.Vert))
    (see : ∀ i ∈ E, M.Y.Adj r i ∧ M.Y.Adj y i)
    (center : ∀ i ∈ E, i ≠ x → M.IsCenterVert i) :
    ∃ R : ProperChargedRestriction M, R.H ≤ 16 ∧ (4 ≤ E.card → R.H ≤ 15) ∧
      (∀ w ∈ E, M.Y.Adj x w → ∃ k : w ∈ R.fVerts,
        R.cDemand ⟨w,k⟩ = M.demand w - 2) ∧
      (∀ a, DX M x a → a ≠ r → a ≠ y → ∃ k : a ∈ R.fVerts, R.IsCUnit ⟨a,k⟩) ∧
      (∀ u, M.IsUnitVert u → u ≠ x → ∃ k : u ∈ R.fVerts, R.IsCUnit ⟨u,k⟩) := by
  obtain ⟨R,A,mem,off,_,_,dem,hl,_,le⟩ :=
    markedCore M {r,y} E (by simp) (by simp [ry])
      (mergeFail M r y E ry miss see cl) (fun i hi => ⟨r,by simp,(see _ hi).1.symm⟩)
  rw [card_pair ry,sum_pair ry] at le
  have hx : M.demand x = 1 := h.iso.1
  have xa : x ∈ A := by
    by_contra e
    let i : R.FVert := ⟨x,(mem x).mpr ⟨by simp [xr.ne,xy.ne],e⟩⟩
    have hi : 1 ≤ R.cDemand i := R.pos_demands i
    rw [dem i,ite_eq_left (show i.val ∈ E from ex),show M.demand i.val = 1 from hx] at hi
    omega
  have hp := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.2.2.2.1
    A ⟨x,xa⟩ (by simpa only [Fintype.card_coe] using
      card_lt_univ_of_notMem (show r ∉ A from fun h => off r h (by simp)))
  unfold excessCapK at hp
  have keep : E \ A ⊆ R.fVerts.filter (· ∈ E) := by
    intro u hu
    obtain ⟨ue,na⟩ := mem_sdiff.mp hu
    exact mem_filter.mpr ⟨(mem _).mpr ⟨by simp [(see _ ue).1.ne',(see _ ue).2.ne'],na⟩,ue⟩
  have k := card_le_card keep
  have s := le_card_sdiff A E
  have sm : A.card ≤ 1 := by
    by_contra! n
    have ka : A.card = 2 := by omega
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (A.erase x).card by rw [card_erase_of_mem xa,ka]; decide)
    obtain ⟨tx,ta⟩ := mem_erase.mp ht
    have eq : A = {x,t} := (eq_of_subset_of_card_le
      (insert_subset xa (singleton_subset_iff.mpr ta)) (by rw [card_pair tx.symm,ka])).symm
    have ed := doubleEdges M.Y ({x,t} : Finset M.Vert)
    have pos := ((Owners.bounds M).2.2 t).1
    have kt : 10 ≤ M.potential A ∧ (t ∈ E → 11 ≤ M.potential A) := by
      rw [eq,LoadedMinFailure.potential,card_pair tx.symm,sum_pair tx.symm]
      have c : t ∈ E → 3 ≤ M.demand t := fun e => center t e tx
      by_cases xt : M.Y.Adj x t
      · have nt : M.demand t ≠ 1 := fun e => h.iso.2 _ e xt
        simp [tx.symm,card_filter,-sum_boole,xt,xt.symm] at ed
        exact ⟨by omega,fun e => by have := c e; omega⟩
      · simp [tx.symm,card_filter,-sum_boole,xt,mt Adj.symm xt] at ed
        exact ⟨by omega,fun e => by have := c e; omega⟩
    have nt : t ∉ E := fun e => by have := kt.2 e; omega
    have ea : E \ A = E.erase x := by ext; simp [eq,not_or]; grind
    rw [ea,card_erase_of_mem ex] at k
    omega
  have eq : A = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr xa)
    (by rw [card_singleton]; exact sm)).symm
  have mk (w) (wx : w ≠ x) (wr : w ≠ r) (wy : w ≠ y) (dw : M.demand w ≤ 2)
      (f : M.Y.Adj x w ∨ M.demand w = 1) : ∃ k : w ∈ R.fVerts, R.IsCUnit ⟨w,k⟩ := by
    let i : R.FVert := ⟨w,(mem _).mpr ⟨by simp [wr,wy],by simp [eq,wx]⟩⟩
    have p : 1 ≤ R.cDemand i := R.pos_demands i
    have e : w ∉ E := fun k => by have : 3 ≤ M.demand w := center w k wx; omega
    refine ⟨i.property,show R.cDemand i = 1 from ?_⟩
    rw [dem,eq] at p ⊢
    simp only [i,e,↓reduceIte,filter_singleton] at p ⊢
    rcases f with xt|dt
    · simp [xt.symm] at p ⊢; omega
    · have nx : ¬ M.Y.Adj w x := fun k => h.iso.2 _ dt k.symm
      simp [dt,nx]
  rw [eq,card_singleton] at hp
  rw [eq] at le k
  rw [eq,card_singleton] at s
  refine ⟨R,by omega,by omega,?_,fun a da ar ay => mk a da.2.ne' ar ay (show M.demand a = 2 from da.1).le
    (.inl da.2),fun u du ux => mk u ux ?_ ?_ ?_ (.inr du)⟩
  · intro w hw xw
    have u : w ∈ R.fVerts := (mem _).mpr
      ⟨by simp [(see _ hw).1.ne',(see _ hw).2.ne'],by simp [eq,xw.ne']⟩
    refine ⟨u,?_⟩
    rw [dem,eq]
    simp [filter_singleton,xw.symm,hw]
    omega
  · exact fun e => h.iso.2 u du (e.symm ▸ xr)
  · exact fun e => h.iso.2 u du (e.symm ▸ xy)
  · exact (show M.demand u = 1 from du).le.trans (by decide)

set_option maxHeartbeats 800000 in
private lemma Short.no_cycle (h : Short P x) (n : (neighbors M x).card ≤ 4) (g : M.load x = 0) (da : DX M x a) (db : DX M x b)
    (ab : M.Y.Adj a b) (yu : M.IsUnitVert u) (yv : M.IsUnitVert v)
    (ux : u ≠ x) (vx : v ≠ x) (au : M.Y.Adj a u) (bv : M.Y.Adj b v)
    (na : ¬ M.Y.Adj a v) (nb : ¬ M.Y.Adj b u) (uv : M.Y.Adj u v) : False := by
  have xu := h.iso.2 _ yu
  have xv := h.iso.2 _ yv
  have av : a ≠ v := fun e => xv (e ▸ da.2)
  have bu : b ≠ u := fun e => xu (e ▸ db.2)
  have inj : Function.Injective ![x,a,b,u,v] := by
    intro i j
    have nd : [x,a,b,u,v].Nodup := by
      simp [da.2.ne,db.2.ne,ux.symm,vx.symm,ab.ne,au.ne,av,bu,bv.ne,uv.ne]
    simp only [List.nodup_cons,List.mem_cons] at nd
    fin_cases i <;> fin_cases j <;> simp <;> grind
  have cl : M.Y.IsClique {w | (∀ i, w ≠ ![x,a,b,u,v] i) ∧ M.Y.Adj x w} := by
    refine LowGap.boundary M ![x,a,b,u,v] 0
      [(0,1),(0,2),(1,2),(1,3),(2,4),(3,4)] [1,1,2,2,3,4]
      (by decide) (by decide) (by decide) (by decide +kernel) inj ?_ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | simp [da.2,db.2,xu,xv,ab,au,na,nb,bv,uv]
    · rw [show M.demand (![x,a,b,u,v] 0) = 1 from h.iso.1]; decide
    · intro i hi
      fin_cases i <;> simp [show M.demand a = 2 from da.1,show M.demand b = 2 from db.1,
        show M.demand u = 1 from yu,show M.demand v = 1 from yv] at hi ⊢
  let A := dbl M x \ {a,b}
  have sub (w) (hw : w ∈ A) : (∀ i, w ≠ ![x,a,b,u,v] i) ∧ M.Y.Adj x w := by
    have xw := (dbl_mem.mp (mem_sdiff.mp hw).1).2
    have wu : w ≠ u := fun e => xu (e ▸ xw)
    have wv : w ≠ v := fun e => xv (e ▸ xw)
    have g := (mem_sdiff.mp hw).2
    simp [not_or] at g
    exact ⟨by intro i; fin_cases i <;> simp [xw.ne',wu,wv,g.1,g.2],xw⟩
  have le := unit_double_neighbors_clique_le_three M x h.iso.1 A
    (fun _ hw => dbl_mem.mp (mem_sdiff.mp hw).1)
    (fun i hi j hj => cl (sub i hi) (sub j hj))
  have := le_card_sdiff ({a,b} : Finset M.Vert) (dbl M x)
  have k := PoorPairs.double_count h.iso
  have cnt : 7 ≤ (dbl M x).card := by unfold dbl; unfold neighbors at n; omega
  rw [card_pair ab.ne] at this
  unfold A at le
  omega

lemma Short.pair_private (h : Short P x) (n : (neighbors M x).card ≤ 4) (g : M.load x = 0) (da : DX M x a) (db : DX M x b)
    (ab : M.Y.Adj a b) (xr : M.Y.Adj x r) (xy : M.Y.Adj x y)
    (ry : r ≠ y) (miss : ¬ M.Y.Adj r y)
    (ar : a ≠ r) (ay : a ≠ y) (br : b ≠ r) (by' : b ≠ y)
    (ht : t ∈ neighbors M x) (hz : z ∈ neighbors M x) (tz : M.Y.Adj t z)
    (rt : M.Y.Adj r t) (rz : M.Y.Adj r z) (yt : M.Y.Adj y t) (yz : M.Y.Adj y z) :
    M.IsPrivateTo a x ∨ M.IsPrivateTo b x := by
  have xt := (center_neighbor ht).2
  have xz := (center_neighbor hz).2
  obtain ⟨R,le,_,_,kd,kunit⟩ := h.merge_centers xr xy ry miss {x,t,z} (by simp)
    (by simp [xt.ne,xz.ne,tz.ne]) (by simp [xt,xz,tz])
    (by simp [xr.symm,xy.symm,rt,rz,yt,yz])
    (by simp [(center_neighbor ht).1,(center_neighbor hz).1])
  obtain ⟨ka,ca⟩ := kd a da ar ay
  obtain ⟨kb,cb⟩ := kd b db br by'
  refine or_iff_not_imp_left.mpr fun np => ?_
  obtain ⟨u,du,ux,au⟩ : ∃ u, M.IsUnitVert u ∧ u ≠ x ∧ M.Y.Adj a u := by
    by_contra! n
    exact np (fun u hu => ⟨fun e => by_contra fun ne => n u hu ne e,fun e => e.symm ▸ da.2.symm⟩)
  intro v dv
  refine ⟨fun bv => by_contra fun vx => ?_,fun e => e.symm ▸ db.2.symm⟩
  have nb := mt Adj.symm (PoorPairs.missing h.iso.1 du ux.symm (h.iso.2 u du)
    db.1 da.1 db.2 da.2 au.symm ab.symm)
  have na := mt Adj.symm (PoorPairs.missing h.iso.1 dv (Ne.symm vx) (h.iso.2 v dv)
    da.1 db.1 da.2 db.2 bv.symm ab)
  have nuv := h.no_cycle n g da db ab du dv ux vx au bv na nb
  obtain ⟨ku,cu⟩ := kunit u du ux
  obtain ⟨kv,cv⟩ := kunit v dv vx
  have ub : u ≠ b := fun e => h.iso.2 _ du (e.symm ▸ db.2)
  have av : a ≠ v := fun e => h.iso.2 _ dv (e ▸ da.2)
  have uv : u ≠ v := fun e => na (e ▸ au)
  have := fourTree R ⟨u,ku⟩ ⟨a,ka⟩ ⟨b,kb⟩ ⟨v,kv⟩ cu ca cb cv au.symm ab bv
    (fun e => ub (congrArg Subtype.val e)) (fun e => uv (congrArg Subtype.val e))
    (fun e => av (congrArg Subtype.val e)) (mt Adj.symm nb) nuv na
  omega

end Merge

end EarthMoon.OwnerAccounts
