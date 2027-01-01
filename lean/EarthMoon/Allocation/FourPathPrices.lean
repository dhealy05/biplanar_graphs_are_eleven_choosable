import EarthMoon.Allocation.ClosedPrices
import EarthMoon.Allocation.FourOne

/-!
# Four consecutive double spokes at an unloaded closed owner

The order on the link is in the layers of the completion of Y. The
vanishing argument applies directly to this planar cover of Y. In the
four-center case an underpaying center provides one of the two marks.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x z w a b c d : M.Vert} {i : Fin 2}

namespace FourPath

private lemma path_on_path {T : Type*} {G : SimpleGraph T}
    {u v w t : T} {L : List T} (ind : IsInducedPath G L)
    (n : [u,v,w,t].Nodup)
    (sub : ∀ x ∈ [u,v,w,t], x ∈ L)
    (uv : G.Adj u v) (vw : G.Adj v w) (wt : G.Adj w t) : IsInducedPath G [u,v,w,t] := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (sub u (by simp))
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (sub v (by simp))
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (sub w (by simp))
  obtain ⟨l,hl⟩ := List.mem_iff_get.mp (sub t (by simp))
  have g := n
  simp at g
  have ik : i.val ≠ k.val := fun e => g.1.2.1 (hi.symm.trans
    ((congrArg L.get (Fin.ext e)).trans hk))
  have jl : j.val ≠ l.val := fun e => g.2.1.2 (hj.symm.trans
    ((congrArg L.get (Fin.ext e)).trans hl))
  rw [← hi,← hj] at uv
  rw [← hj,← hk] at vw
  rw [← hk,← hl] at wt
  have := (ind.2 _ _).mp uv
  have := (ind.2 _ _).mp vw
  have := (ind.2 _ _).mp wt
  have h₁ : ¬G.Adj u w := by rw [← hi,← hk,ind.2]; omega
  have h₂ : ¬G.Adj v t := by rw [← hj,← hl,ind.2]; omega
  have h₃ : ¬G.Adj u t := by rw [← hi,← hl,ind.2]; omega
  rw [hi,hj] at uv
  rw [hj,hk] at vw
  rw [hk,hl] at wt
  refine ⟨n,?_⟩
  intro r s
  fin_cases r <;> fin_cases s <;> simp [uv,uv.symm,vw,vw.symm,wt,wt.symm,h₁,h₂,h₃,
    mt Adj.symm h₁,mt Adj.symm h₂,mt Adj.symm h₃]

lemma path (hx : M.IsUnitVert x) (nd : [a,b,c,d].Nodup)
    (sub : ∀ w ∈ [a,b,c,d], DX M x w)
    (ab : M.Y.Adj a b) (bc : M.Y.Adj b c) (cd : M.Y.Adj c d) :
    IsInducedPath M.Y [a,b,c,d] := by
  let X := {w | DX M x w}
  let G := M.Y.induce X
  let K := G.connectedComponentMk ⟨a,sub a (by simp)⟩
  let S := univ.filter fun w => ∃ hw : w ∈ X, G.connectedComponentMk ⟨w,hw⟩ = K
  have step {u w} (hu : u ∈ S) (dw : DX M x w) (e : M.Y.Adj u w) : w ∈ S := by
    obtain ⟨_,h,k⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_univ _,dw,(ConnectedComponent.connectedComponentMk_eq_of_adj
      (G := G) (v := ⟨w,dw⟩) (w := ⟨u,h⟩) e.symm).trans k⟩
  have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _,sub a (by simp),rfl⟩
  have hb := step ha (sub b (by simp)) ab
  have hc := step hb (sub c (by simp)) bc
  have hd := step hc (sub d (by simp)) cd
  have incl : ({a,b,c,d} : Finset _) ⊆ S := by simp [insert_subset_iff,ha,hb,hc,hd]
  have four := card_le_card incl
  have n := nd
  simp at n
  rw [show ({a,b,c,d} : Finset _).card = 4 by
    simp [n.1.1,n.1.2.1,n.1.2.2,n.2.1.1,n.2.1.2,n.2.2]] at four
  rcases (unit_double_neighbors_small_components M).2 x hx K with
      ⟨l,_⟩ | ⟨u,v,w,e,_⟩ | ⟨u,v,w,t,e,h⟩
  · exact (not_le.mpr (show 3 < S.card from four) l).elim
  · have r : S.card ≤ 3 := by
      rw [show S = _ from e]
      exact (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))
    omega
  · refine path_on_path h nd ?_ ab bc cd
    rw [show S = _ from e] at incl
    intro y hy
    simpa using incl (show y ∈ ({a,b,c,d} : Finset _) by simpa using hy)


lemma layer_edge (h : (C.layerGraph i).Adj x a) (f : b ∈ flanks C x a) :
    (C.layerGraph i).Adj a b := by
  obtain ⟨j,g⟩ := (flank_mem C x a b).mp f
  have e := Lower.link_layer g
  have k := SimpleGraph.disjoint_left.mp C.layers_disjoint x a
  have ij : i = j := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (k h e).elim | exact (k e h).elim
  subst j
  have src (d : (C.tri i).graph.Dart) : (C.facePerm i d).fst = d.snd :=
    (C.tri i).map.rot_fst d.symm
  rcases g.2 with ⟨d,_,u,rfl,rfl⟩|⟨d,_,u,rfl,rfl⟩
  · rw [src,← src d]; exact u.2.1
  · rw [src,← src d]; exact u.2.1.symm

lemma marks (s : Short P x) (g : M.load x = 0) (n : (neighbors M x).card ≤ 4)
    (A : Finset M.Vert) (h : A.card = 4) (sub : ∀ w ∈ A, DX M x w) :
    ∃ r t, r ∉ A ∧ t ∉ A ∧ M.Y.Adj x r ∧ M.Y.Adj x t ∧ r ≠ t ∧ ¬M.Y.Adj r t := by
  let E := (M.doubles.filter (M.Y.Adj x)) \ A
  have k : E.card + 4 + (neighbors M x).card = 11 := by
    have p := card_sdiff_add_card_eq_card (show A ⊆ M.doubles.filter (M.Y.Adj x)
      from fun w hw => Lower.near_iff.mpr (sub _ hw))
    rw [h] at p
    rw [show E.card + 4 = _ from p]
    simpa [g] using PoorPairs.double_count s.iso
  have u (w) (hw : w ∈ E) : DX M x w := Lower.near_iff.mp (mem_sdiff.mp hw).1
  by_cases eq : (neighbors M x).card = 4
  · have := s.cheap_card
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (cheap P x).card by omega)
    obtain ⟨m,q⟩ := mem_filter.mp hz
    obtain ⟨lo,l,v⟩ := s.poor m q
    have d := poor_pair s.closed s.iso (mem_insert.mpr (.inl eq)) (fun y _ => g ▸ Nat.zero_le _)
      lo (center_neighbor m).2.symm l (v (by omega))
      (fun e => by unfold neighbors at eq; omega)
    by_contra! hn
    have j : E ⊆ M.doubles.filter fun w => M.Y.Adj x w ∧ M.Y.Adj z w := by
      intro w hw
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1,(u _ hw).2,
        hn z w (fun b => Lower.away (sub _ b) m rfl) (mem_sdiff.mp hw).2 (center_neighbor m).2
          (u _ hw).2 (Lower.away (u _ hw) m).symm⟩
    have := (card_le_card j).trans d
    omega
  · by_contra! hn
    have t := unit_double_neighbors_clique_le_three M x s.iso.1 E u (fun r hr t ht ne =>
      hn r t (mem_sdiff.mp hr).2 (mem_sdiff.mp ht).2 (u _ hr).2 (u _ ht).2 ne)
    omega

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

lemma zero (s : Short P x) (h : IsInducedPath M.Y [a,b,c,d])
    (sub : ∀ w ∈ [a,b,c,d], DX M x w)
    (ab : (C.layerGraph i).Adj a b) (bc : (C.layerGraph i).Adj b c)
    (cd : (C.layerGraph i).Adj c d)
    {r t : M.Vert} (ro : r ∉ ({a,b,c,d} : Finset M.Vert))
    (to' : t ∉ ({a,b,c,d} : Finset M.Vert)) (xr : M.Y.Adj x r)
    (xt : M.Y.Adj x t) (rt : r ≠ t) (nrt : ¬ M.Y.Adj r t) : M.load a = 0 := by
  obtain ⟨R,_,hH,mem,q⟩ := (residual_unit_leaf_potential M).2.2 x r t s.iso rt nrt xr xt
  have hc : 5 ≤ R.fVerts.card := by
    have hs : univ ⊆ R.fVerts ∪ ({x,r,t} : Finset M.Vert) := by
      intro v _
      simp [mem]
      tauto
    have l := (card_le_card hs).trans (card_union_le ..)
    rw [card_univ,Fintype.card_coe] at l
    have h3 := (card_insert_le x ({r,t} : Finset M.Vert)).trans (Nat.succ_le_succ (card_le_two ..))
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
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
  have inc (w) (m : w ∈ [a,b,c,d]) : w ∈ R.fVerts := by
    have u : w ∈ ({a,b,c,d} : Finset _) := by simpa using m
    exact (mem _).mpr ⟨(sub w m).2.ne',fun e => ro (e ▸ u),fun e => to' (e ▸ u)⟩
  let A : R.FVert := ⟨a,inc _ (by simp)⟩
  let B : R.FVert := ⟨b,inc _ (by simp)⟩
  let U : R.FVert := ⟨c,inc _ (by simp)⟩
  let T : R.FVert := ⟨d,inc _ (by simp)⟩
  have cu (v : R.FVert) (u : DX M x v.val) : R.IsCUnit v := by
    simp [ProperChargedRestriction.IsCUnit,dem,u.2,show M.demand v.val = 2 from u.1]
  have hpath : IsInducedPath R.F [A,B,U,T] := by
    have n := h.1
    simp at n
    refine ⟨by simpa [A,B,U,T] using n,?_⟩
    intro j k
    have jk := h.2 j k
    fin_cases j <;> fin_cases k <;> exact jk
  have hh := (four_path_zero_charge_on_layers M _ _ (C.layer_planar 0) (C.layer_planar 1)
    C.layers_sup.ge R hc hH A B U T
    ⟨cu A (sub a (by simp)),cu B (sub b (by simp)),cu U (sub c (by simp)),cu T (sub d (by simp))⟩
    hpath (by fin_cases i; exact .inl ⟨ab,bc,cd⟩; exact .inr ⟨ab,bc,cd⟩)).1
  rw [q] at hh
  change M.load a + _ = 0 at hh
  omega

lemma exterior (s : Short P x) (A : Finset M.Vert) (h : A.card = 4)
    (sub : ∀ w ∈ A, DX M x w)
    (pr : ∀ w ∈ A, M.IsPrivateTo w x ∧ 8 ≤ (neighbors M w).card) : False := by
  let F w := neighbors M w \ neighbors M x
  let T w := ({w} : Finset M.Vert) ×ˢ F w
  have size : 32 ≤ (A.biUnion T).card + 4 * (neighbors M x).card := by
    have d : (A : Set _).PairwiseDisjoint T := by
      intro w _ v _ ne
      exact disjoint_left.mpr fun p hp hq => ne ((mem_singleton.mp
        (mem_product.mp hp).1).symm.trans (mem_singleton.mp (mem_product.mp hq).1))
    rw [card_biUnion d]
    calc
      32 = ∑ _w ∈ A, (8 : ℕ) := by simp [h]
      _ ≤ ∑ w ∈ A, ((T w).card + (neighbors M x).card) := by
        apply sum_le_sum
        intro w hw
        simp only [T,card_product,card_singleton,one_mul,F]
        have q := card_sdiff_add_card_inter (neighbors M w) (neighbors M x)
        have := card_le_card (inter_subset_right (s₁ := neighbors M w) (s₂ := neighbors M x))
        have := (pr w hw).2
        omega
      _ = _ := by simp [sum_add_distrib,h]
  have u := s.no_exterior (A.biUnion T) (by
    rintro ⟨w,z⟩ hw
    obtain ⟨v,hv,k⟩ := mem_biUnion.mp hw
    have m : w = v := mem_singleton.mp (mem_product.mp k).1
    subst v
    obtain ⟨hz,nz⟩ := mem_sdiff.mp (mem_product.mp k).2
    exact ⟨(sub _ hv).1,(pr _ hv).1,(center_neighbor hz).2,(mem_filter.mp hz).1,
      fun e => nz (mem_filter.mpr ⟨(mem_filter.mp hz).1,e⟩)⟩)
  omega

end FourPath

theorem Short.no4 (s : Short P x) (n : (neighbors M x).card ≤ 4) (g : M.load x = 0) :
    ∀ i, ∀ a b c d, [a,b,c,d].Nodup →
      (∀ w ∈ [a,b,c,d], DX M x w ∧ (C.layerGraph i).Adj x w) →
      b ∈ flanks C x a → c ∈ flanks C x b → d ∈ flanks C x c → False := by
  intro i a b c d nd sub fa fb fc
  have ab := FourPath.layer_edge (sub a (by simp)).2 fa
  have bc := FourPath.layer_edge (sub b (by simp)).2 fb
  have cd := FourPath.layer_edge (sub c (by simp)).2 fc
  have yl : C.layerGraph i ≤ M.Y := by
    rw [← C.layers_sup]
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  have dx w hw := (sub w hw).1
  have path := FourPath.path s.iso.1 nd dx (yl ab) (yl bc) (yl cd)
  let A : Finset M.Vert := {a,b,c,d}
  have ha : A.card = 4 := by
    simp at nd
    simp [A,nd.1.1,nd.1.2.1,nd.1.2.2,nd.2.1.1,nd.2.1.2,nd.2.2]
  have su (w) (hw : w ∈ A) := dx w (by simpa [A] using hw)
  obtain ⟨r,t,ro,ot,xr,xt,rt,nrt⟩ := FourPath.marks s g n A ha su
  have zero := FourPath.zero s path dx ab bc cd ro ot xr xt rt nrt
  have hn : 6 ≤ Nat.card {w // M.IsDoubleVert w ∧ M.Y.Adj x w} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    have h := PoorPairs.double_count s.iso
    simp only [LoadedMinFailure.doubles,filter_filter] at h
    unfold neighbors at n
    omega
  have pr := (four_path_contacts_of_marks M x a b c d s.iso hn r t ⟨ro,xr⟩ ⟨ot,xt⟩
    ⟨rt,nrt⟩ dx path zero).2.2.2.1
  exact FourPath.exterior s A ha su (fun w hw => pr w (by simpa [A] using hw))

end EarthMoon.OwnerAccounts
