import EarthMoon.Allocation.FiveOwners

/-!
# Short double runs and surviving triples at unloaded split owners
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x a b t v z u w r s c d y : M.Vert} {i j : Fin 2} {A B K L : Finset M.Vert}

namespace SplitZero

variable {nc : ℕ}

structure Case (P : PreliminaryClassification C) (x : M.Vert) (nc : ℕ) : Prop where
  s : Short P x
  n : (neighbors M x).card = nc
  range : 3 ≤ nc ∧ nc ≤ 4
  g : M.load x = 0
  no4 : ∀ i, ∀ a b c d, [a,b,c,d].Nodup →
    (∀ w ∈ [a,b,c,d], DX M x w ∧ (C.layerGraph i).Adj x w) →
    b ∈ flanks C x a → c ∈ flanks C x b → d ∈ flanks C x c → False

lemma ne_center (da : DX M x a) (hz : z ∈ neighbors M x) : z ≠ a := by
  have h : 3 ≤ M.demand z := (center_neighbor hz).1
  have d : M.demand a = 2 := da.1
  intro e
  rw [e] at h
  omega

lemma flip : a ∈ flanks C x z ↔ z ∈ flanks C x a := by
  simp only [flank_mem]
  exact exists_congr fun _ => ⟨Adj.symm,Adj.symm⟩

lemma Case.kind (h : Case P x nc) (xa : M.Y.Adj x a) :
    DX M x a ∨ a ∈ neighbors M x := by
  by_cases p : M.demand a = 2
  · exact .inl ⟨p,xa⟩
  have l := ((Owners.bounds M).2.2 a).1
  have u : M.demand a ≠ 1 := fun e => h.s.iso.2 a e xa
  have c : 3 ≤ M.demand a := by omega
  exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,c⟩,xa⟩)


noncomputable abbrev dbl (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  M.doubles.filter ((C.layerGraph i).Adj x)

noncomputable abbrev ctr (C : TwoLayerCompletion M) (x : M.Vert) (i : Fin 2) :=
  M.centers.filter ((C.layerGraph i).Adj x)

lemma dmem (ha : a ∈ dbl C x i) : DX M x a :=
  ⟨(mem_filter.mp (mem_filter.mp ha).1).2,C.subY _ (mem_filter.mp ha).2⟩

lemma cmem (hz : z ∈ ctr C x i) : z ∈ neighbors M x :=
  mem_filter.mpr ⟨(mem_filter.mp hz).1,C.subY _ (mem_filter.mp hz).2⟩

lemma diff (ne : i ≠ j) (xa : (C.layerGraph i).Adj x a)
    (xa' : (C.layerGraph j).Adj x a) : False := by
  have hd := SimpleGraph.disjoint_left.mp C.layers_disjoint (x := x) (y := a)
  fin_cases i <;> fin_cases j <;> first | exact ne rfl | exact hd xa xa' | exact hd xa' xa

lemma split_count (C : TwoLayerCompletion M) (x : M.Vert) (A : Finset M.Vert) :
    (A.filter ((C.layerGraph 0).Adj x)).card + (A.filter ((C.layerGraph 1).Adj x)).card =
      (A.filter (M.Y.Adj x)).card := by
  have h : Disjoint (A.filter ((C.layerGraph 0).Adj x)) (A.filter ((C.layerGraph 1).Adj x)) :=
    Finset.disjoint_left.mpr fun i hi hj =>
      SimpleGraph.disjoint_left.mp C.layers_disjoint x i (mem_filter.mp hi).2 (mem_filter.mp hj).2
  rw [← card_union_of_disjoint h,← C.layers_sup,← filter_or]
  congr 1
  ext i
  simp

lemma walk (hc : C.IsClosedUnit x) (v : M.Vert) (A : M.Vert → Prop)
    (step : ∀ u t, (C.layerGraph i).Adj x u → (C.layerGraph i).Adj x t →
      u ≠ v → t ≠ v → t ∈ flanks C x u → A u → A t)
    (xa : (C.layerGraph i).Adj x a) (xb : (C.layerGraph i).Adj x b)
    (av : a ≠ v) (bv : b ≠ v) (pa : A a) : A b := by
  classical
  let T := C.tri i
  let B := C.spokes i x
  let dart (u : M.Vert) (h : (C.layerGraph i).Adj x u) : T.graph.Dart :=
    ⟨(x,u),C.layer_le_tri _ h⟩
  have mem (u) (hu) : dart u hu ∈ B := mem_filter.mpr ⟨mem_univ _,rfl,hu⟩
  have src (d) (h : d ∈ B) : d.fst = x := (mem_filter.mp h).2.1
  have out (d) (h : d ∈ B) : (C.layerGraph i).Adj x d.snd := by
    rw [← src d h]
    exact (mem_filter.mp h).2.2
  obtain ⟨d,hd,reset⟩ : ∃ d ∈ B, ∀ e ∈ B, e.snd = v → T.map.rot e = d := by
    by_cases e : (C.layerGraph i).Adj x v
    · refine ⟨_,(C.rotStep hc i _ (mem v e)).1,fun f hf eq => ?_⟩
      exact congrArg T.map.rot (Dart.ext _ _ (Prod.ext (src f hf) eq))
    exact ⟨_,mem a xa,fun f hf eq => (e (eq ▸ out f hf)).elim⟩
  have visit (k : ℕ) :
      let e := (T.map.rot ^ k) d
      e ∈ B ∧ (e.snd ≠ v → (A e.snd ↔ A d.snd)) := by
    induction k with
    | zero => exact ⟨hd,fun _ => Iff.rfl⟩
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      let e := (T.map.rot ^ k) d
      obtain ⟨hm,_⟩ := C.rotStep hc i e ih.1
      have h1 := (mem_filter.mp ((C.fullOrder hc i).1.symm ▸ hm :
        T.map.rot e ∈ C.corners i x)).2.2
      have a := TriangleSides.face_link C i (T.map.rot e) h1
      rw [src _ hm,show (C.facePerm i (T.map.rot e)).snd = e.snd from
        ((T.map.rot_fst (C.facePerm i (C.facePerm i e.symm)).symm).symm.trans
          (congrArg (fun d : T.graph.Dart => d.fst) (T.facePerm_cubed e.symm)))] at a
      have hj := (flank_mem C x _ _).mpr ⟨i,a.symm⟩
      refine ⟨hm,fun hn => ?_⟩
      by_cases h : e.snd = v
      · change A (T.map.rot e).snd ↔ _
        rw [reset e ih.1 h]
      exact Iff.trans ⟨step _ _ (out _ hm) (out _ ih.1) hn h (flip.mp hj),
        step _ _ (out _ ih.1) (out _ hm) h hn hj⟩ (ih.2 h)
  have reach (u) (h : (C.layerGraph i).Adj x u) (uv : u ≠ v) : A u ↔ A d.snd := by
    obtain ⟨n,hn⟩ := (T.map.rot_single_cycle d (dart u h) (src _ hd)).exists_nat_pow_eq
    have r := visit n
    rw [hn] at r
    exact r.2 uv
  exact (reach b xb bv).mpr ((reach a xa av).mp pa)


lemma Case.next (h : Case P x nc) (fa : a ∈ flanks C x b) :
    ∃ c, c ≠ a ∧ c ∈ flanks C x b := by
  have n := (flank_card C x b).trans (full_spoke h.s.closed (flank_info fa).2.1.symm)
  obtain ⟨u,v,e,k⟩ := card_eq_two.mp n
  by_cases w : u = a
  · exact ⟨v,by subst a; exact e.symm,by simp [k]⟩
  exact ⟨u,w,by simp [k]⟩

lemma third (fa : a ∈ flanks C x b) (fc : c ∈ flanks C x b) (ne : a ≠ c)
    (fw : w ∈ flanks C x b) : w = a ∨ w = c := by
  have e : ({a,c} : Finset _) = flanks C x b := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,fa,fc]) (by rw [card_pair ne,flank_card]; exact spoke_bound C _ _)
  simpa [← e] using fw



def sealedAt (C : TwoLayerCompletion M) (x z t : M.Vert) (A : Finset M.Vert) :=
  ∀ u ∈ A, ∀ w ∈ flanks C x u, w = z ∨ w = t ∨ w ∈ A

structure Run (C : TwoLayerCompletion M) (x z t : M.Vert) (A : Finset M.Vert) : Prop where
  sub : ∀ u ∈ A, DX M x u
  shape : ∃ a c, a ≠ c ∧ a ∈ flanks C x z ∧ c ∈ flanks C x t ∧
    (A = {a,c} ∧ M.Y.Adj a c ∨
     ∃ b, A = {a,b,c} ∧ M.Y.Adj a b ∧ M.Y.Adj b c)

lemma Case.trace (h : Case P x nc)
    (hz : z ∈ ctr C x i) (ht : t ∈ ctr C x i)
    (all : ∀ u ∈ ctr C x i, u = z ∨ u = t)
    (fa : a ∈ flanks C x z) :
    ∃ A ⊆ dbl C x i, A.card ≤ 3 ∧ (a = t ∨ a ∈ A) ∧ sealedAt C x z t A ∧
      (2 ≤ A.card → Run C x z t A) := by
  have side (u) (e : (C.layerGraph i).Adj x u) :
      u = z ∨ u = t ∨ u ∈ dbl C x i := by
    rcases h.kind (C.subY _ e) with d|c
    · exact .inr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,d.1⟩,e⟩))
    exact (all u (mem_filter.mpr ⟨(mem_filter.mp c).1,e⟩)).imp_right Or.inl
  have avoid (A) (sub : A ⊆ dbl C x i) (ha : a ∈ A) (f : sealedAt C x z z A) : z = t := by
    by_contra ne
    suffices t ∈ A from ne_center (dmem (sub this)) (cmem ht) rfl
    refine walk h.s.closed z (fun u => u ∈ A) ?_ (mem_filter.mp (sub ha)).2
      (mem_filter.mp ht).2 (flank_info fa).1.ne' (Ne.symm ne) ha
    intro u v _ _ _ nv uv hu
    exact ((f u hu v uv).resolve_left nv).resolve_left nv
  have xa := (Five.flank_layer (mem_filter.mp hz).2 fa).1
  rcases (side a xa).resolve_left (flank_info fa).1.ne' with at'|da
  · exact ⟨∅,empty_subset _,by simp,.inl at',by simp [sealedAt],by simp⟩
  obtain ⟨b,bz,ab⟩ := h.next (flip.mp fa)
  have xb := (Five.flank_layer xa ab).1
  rcases (side b xb).resolve_left bz with bt|db
  · subst b
    refine ⟨{a},singleton_subset_iff.mpr da,by simp,by simp,?_,by simp⟩
    intro u hu w hw
    rw [mem_singleton.mp hu] at hw
    exact (third (flip.mp fa) ab bz.symm hw).imp_right Or.inl
  obtain ⟨c,ca,bc⟩ := h.next (flip.mp ab)
  have xc := (Five.flank_layer xb bc).1
  have small : ({a,b} : Finset _) ⊆ dbl C x i := by simp [insert_subset_iff,da,db]
  have close : sealedAt C x z c {a,b} := by
    intro u hu w hw
    rcases mem_insert.mp hu with rfl|hu
    · exact (third (flip.mp fa) ab bz.symm hw).imp_right (fun e => .inr (by simp [e]))
    rw [mem_singleton.mp hu] at hw
    exact .inr ((third bc (flip.mp ab) ca hw).imp_right (fun e => by simp [e]))
  rcases (side c xc).symm with (ct|dc)|cz
  · subst c
    exact ⟨_,small,(card_le_two ..).trans (by decide),by simp,close,fun _ =>
      ⟨fun _ e => dmem (small e),a,b,(flank_info ab).1.ne,fa,flip.mp bc,
        .inl ⟨rfl,(flank_info ab).1⟩⟩⟩
  · obtain ⟨d,db',cd⟩ := h.next (flip.mp bc)
    have xd := (Five.flank_layer xc cd).1
    have ad : a ≠ d := by
      rintro rfl
      have k := third (flip.mp fa) ab bz.symm (flip.mp cd)
      exact k.elim (ne_center (dmem dc) (cmem hz)).symm (flank_info bc).1.ne'
    have large : ({a,b,c} : Finset _) ⊆ dbl C x i := by simp [insert_subset_iff,da,db,dc]
    have shut : sealedAt C x z d {a,b,c} := by
      intro u hu w hw
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · exact (third (flip.mp fa) ab bz.symm hw).imp_right (fun e => .inr (by simp [e]))
      · rcases third bc (flip.mp ab) ca hw with rfl|rfl <;> simp
      · exact .inr ((third cd (flip.mp bc) db' hw).imp_right (fun e => by simp [e]))
    have dt : d = t := by
      rcases side d xd with dz|dt|dd
      · subst d
        exact avoid _ large (by simp) shut
      · exact dt
      exfalso
      apply h.no4 i a b c d (by simp [(flank_info ab).1.ne,ca.symm,ad,
        (flank_info bc).1.ne,db'.symm,(flank_info cd).1.ne]) _ ab bc cd
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · exact ⟨dmem da,xa⟩
      · exact ⟨dmem db,xb⟩
      · exact ⟨dmem dc,xc⟩
      · exact ⟨dmem dd,xd⟩
    subst d
    exact ⟨_,large,(card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..)),by simp,shut,fun _ =>
      ⟨fun _ e => dmem (large e),a,c,ca.symm,fa,flip.mp cd,
        .inr ⟨b,rfl,(flank_info ab).1,(flank_info bc).1⟩⟩⟩
  · subst c
    have := avoid _ small (by simp) close
    subst t
    exact ⟨_,small,(card_le_two ..).trans (by decide),by simp,close,fun _ =>
      ⟨fun _ e => dmem (small e),a,b,(flank_info ab).1.ne,fa,flip.mp bc,
        .inl ⟨rfl,(flank_info ab).1⟩⟩⟩



lemma Run.spread (r : Run C x z t A) (p : M.Vert → Prop)
    (step : ∀ u ∈ A, ∀ w ∈ A, M.Y.Adj u w → p u → p w)
    (start : ∃ a ∈ A, p a) : ∀ a ∈ A, p a := by
  obtain ⟨u,hu,pu⟩ := start
  obtain ⟨a,c,_,_,_,⟨rfl,ac⟩|⟨b,rfl,ab,bc⟩⟩ := r.shape
  · have link := step a (by simp) c (by simp) ac
    have back := step c (by simp) a (by simp) ac.symm
    simp only [mem_insert,mem_singleton] at hu ⊢
    rcases hu with rfl|rfl <;> rintro w (rfl|rfl) <;> solve | assumption | exact link pu | exact back pu
  have pb : p b := by
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact step _ (by simp) _ (by simp) ab pu
    · exact pu
    · exact step _ (by simp) _ (by simp) bc.symm pu
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact step _ (by simp) _ (by simp) ab.symm pb
  · exact pb
  · exact step _ (by simp) _ (by simp) bc pb

lemma Run.sep (r : Run C x z t A) (r' : Run C x u w B)
    (dx : M.IsUnitVert x) (big : 5 ≤ (A ∪ B).card) :
    Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ M.Y.Adj a b := by
  let G := M.Y.induce {v | DX M x v}
  have claim (a) (ha : a ∈ A) (b) (hb : b ∈ B) (h : a = b ∨ M.Y.Adj a b) : False := by
    let K := G.connectedComponentMk ⟨a,r.sub _ ha⟩
    let S := univ.filter fun v => ∃ dv : DX M x v, G.connectedComponentMk ⟨v,dv⟩ = K
    have step {y v} (dy : DX M x y) (dv : DX M x v) (e : M.Y.Adj y v) (hy : y ∈ S) : v ∈ S := by
      obtain ⟨_,_,k⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _,dv,(ConnectedComponent.connectedComponentMk_eq_of_adj
        (G := G) (v := ⟨v,dv⟩) (w := ⟨y,dy⟩) e.symm).trans k⟩
    have aa : a ∈ S := mem_filter.mpr ⟨mem_univ _,r.sub _ ha,rfl⟩
    have bb : b ∈ S := h.elim (fun k => k ▸ aa) (fun e => step (r.sub _ ha) (r'.sub _ hb) e aa)
    have sub : A ∪ B ⊆ S := union_subset
      (fun _ hy => r.spread (· ∈ S) (fun _ e _ f => step (r.sub _ e) (r.sub _ f)) ⟨a,ha,aa⟩ _ hy)
      (fun _ hy => r'.spread (· ∈ S) (fun _ e _ f => step (r'.sub _ e) (r'.sub _ f)) ⟨b,hb,bb⟩ _ hy)
    have lim : S.card ≤ 4 := by
      rcases (unit_double_neighbors_small_components M).2 x dx K with
        ⟨l,_⟩|⟨u,v,w,e,_⟩|⟨u,v,w,t,e,_⟩
      · exact le_trans l (by decide)
      · rw [show S = _ from e]
        exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_le_two ..).trans (by decide)))
      · rw [show S = _ from e]
        exact (card_insert_le ..).trans (Nat.succ_le_succ
          ((card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))))
    exact (show ¬ 5 ≤ 4 by decide) (big.trans ((card_le_card sub).trans lim))
  exact ⟨Finset.disjoint_left.mpr (fun a ha hb => claim a ha a hb (.inl rfl)),
    fun a ha b hb e => claim a ha b hb (.inr e)⟩

open Owners
lemma Case.large (h : Case P x nc) : 13 ≤ M.verts.card := by
  have hl := (unit_deficit_identity M).2 C |>.1
  have hc : (M.centers.card : ℤ) ≤ C.centerBudget := by
    unfold TwoLayerCompletion.centerBudget
    calc
      _ = ∑ _ ∈ M.centers, (1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun z hz => by
        have h : 3 ≤ M.demand z := (mem_filter.mp hz).2
        omega
  have := card_filter_le M.centers (M.Y.Adj x)
  have := (bounds M).2.1
  have dis : Disjoint (outside M x) M.units := Finset.disjoint_left.mpr fun _ h k =>
    (out.mp h).2 (mem_filter.mp k).2
  have le := card_le_univ (outside M x ∪ M.units)
  rw [card_union_of_disjoint dis, Fintype.card_coe] at le
  have n : (M.centers.filter (M.Y.Adj x)).card = nc := h.n
  have := h.range
  have y : outside M x = M.Y.neighborFinset x := by
    ext u
    rw [out,mem_neighborFinset]
    exact ⟨And.left,fun e => ⟨e,fun g => h.s.iso.2 u g e⟩⟩
  rw [y,card_neighborFinset_eq_degree,←card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] at le
  change deg M.Y x + M.units.card ≤ M.verts.card at le
  have := h.g
  have d : M.demand x = 1 := h.s.iso.1
  unfold LoadedMinFailure.demand at d
  omega


lemma Run.triple (r : Run C x z t A) (n : A.card = 3) :
    ∃ a b c, A = {a,b,c} ∧ a ≠ c ∧ a ∈ flanks C x z ∧ c ∈ flanks C x t ∧
      M.Y.Adj a b ∧ M.Y.Adj b c := by
  obtain ⟨a,c,ac,f,g,⟨rfl,_⟩|⟨b,rfl,ab,bc⟩⟩ := r.shape
  · have : ({a,c} : Finset _).card ≤ 2 := card_le_two
    omega
  exact ⟨a,b,c,rfl,ac,f,g,ab,bc⟩

lemma Run.pair (r : Run C x z t A) (n : A.card = 2) :
    ∃ a b, A = {a,b} ∧ a ∈ flanks C x z ∧ b ∈ flanks C x t ∧ M.Y.Adj a b := by
  obtain ⟨a,c,ac,f,g,⟨rfl,e⟩|⟨b,rfl,ab,bc⟩⟩ := r.shape
  · exact ⟨a,c,rfl,f,g,e⟩
  simp [ab.ne,ac,bc.ne] at n

lemma Run.ends (r : Run C x z t A) :
    (∃ a ∈ A, M.Y.Adj z a) ∧ ∃ b ∈ A, M.Y.Adj t b := by
  obtain ⟨a,b,_,f,g,p⟩ := r.shape
  refine ⟨⟨a,?_,(flank_info f).1⟩,⟨b,?_,(flank_info g).1⟩⟩ <;>
    rcases p with ⟨rfl,_⟩|⟨_,rfl,_⟩ <;> simp

lemma Case.half (h : Case P x nc) (hz : z ∈ neighbors M x) (ra : Run C x z t A)
    (rb : Run C x z t B) (big : 5 ≤ (A ∪ B).card) : 1/2 ≤ price P z x := by
  obtain ⟨a,ha,za⟩ := ra.ends.1
  obtain ⟨b,hb,zb⟩ := rb.ends.1
  obtain ⟨dj,miss⟩ := ra.sep rb h.s.iso.1 big
  by_contra! e
  exact miss _ ha _ hb (h.s.poor_clique (mem_filter.mpr ⟨hz,e⟩)
    ⟨(ra.sub _ ha).2,za⟩ ⟨(rb.sub _ hb).2,zb⟩ (fun g => Finset.disjoint_left.mp dj ha (g.symm ▸ hb)))

lemma Case.exterior (h : Case P x nc)
    (L : Finset M.Vert)
    (e : ∀ z ∈ L, M.IsCenterVert z ∧ ¬M.Y.Adj x z ∧
      ∃ i, M.IsDoubleVert i ∧ M.IsPrivateTo i x ∧ M.Y.Adj i z) :
    (∑ z ∈ neighbors M x, price P z x) + (L.card:ℚ)/16 < 2 := by
  have k (z) (hz : z ∈ L) : 1/16 ≤ price P z x := by
    obtain ⟨_,n,i,di,pi,iz⟩ := e z hz
    simpa using price_exterior P x h.s.tri z n {i} (by simpa using And.intro di (And.intro pi iz))
  have pay := sum_le_sum k
  rw [sum_const,nsmul_eq_mul] at pay
  have sub : L ⊆ M.centers \ neighbors M x := fun z hz =>
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(e z hz).1⟩,fun t => (e z hz).2.1 (mem_filter.mp t).2⟩
  have l := sum_le_sum_of_subset_of_nonneg (f := fun z => price P z x)
    sub (fun _ _ _ => price_nonneg ..)
  have lt := h.s.lt
  rw [← sum_sdiff (show neighbors M x ⊆ M.centers from filter_subset ..)] at lt
  linarith only [pay,l,lt]

structure Trial (M : LoadedMinFailure D) (x d r s : M.Vert) : Prop where
  dx : DX M x d
  xr : M.Y.Adj x r
  xs : M.Y.Adj x s
  dr : M.Y.Adj d r
  ds : M.Y.Adj d s
  rs : r ≠ s
  miss : ¬ M.Y.Adj r s

structure Leftover (M : LoadedMinFailure D) (x d r s : M.Vert)
    (R : ProperChargedRestriction M) : Prop where
  size : 9 ≤ R.fVerts.card
  hh : R.H ≤ 13
  mem : ∀ u, u ∈ R.fVerts ↔ u ≠ x ∧ u ≠ d ∧ u ≠ r ∧ u ≠ s
  q : ∀ u : R.FVert, R.charge u = M.load u.val + (bit M.Y r u.val + bit M.Y s u.val)
  dem : ∀ u : R.FVert, R.cDemand u = M.demand u.val - bit M.Y x u.val - bit M.Y d u.val

lemma Trial.delete (e : Trial M x d r s) (h : Case P x nc) :
    ∃ R : ProperChargedRestriction M, Leftover M x d r s R := by
  obtain ⟨_,R,k,_,m,q,_⟩ := unit_double_two_mark_deletion M x d r s h.s.iso.1 e.dx.1
    e.dx.2 e.rs e.miss e.xr e.xs e.dr e.ds
  exact ⟨R,four_size R m h.large,by omega,m,q,fun i =>
    four_demand R e.dx.2 e.rs e.xr e.xs e.dr.ne e.ds.ne m i (q i)⟩



variable {R : ProperChargedRestriction M}

lemma Leftover.retained (l : Leftover M x d r s R) (e : Trial M x d r s)
    (da : DX M x a) (ad : a ≠ d) (miss : ¬ M.Y.Adj d a) :
    ∃ h : a ∈ R.fVerts, R.IsCUnit ⟨a,h⟩ := by
  have m := (l.mem a).mpr ⟨da.2.ne',ad,fun k => miss (k.symm ▸ e.dr),fun k => miss (k.symm ▸ e.ds)⟩
  refine ⟨m,?_⟩
  simp [ProperChargedRestriction.IsCUnit,l.dem,bit,show M.demand a = 2 from da.1,da.2,miss]

lemma Leftover.priv (l : Leftover M x d r s R) (e : Trial M x d r s) (h : Case P x nc)
    (k : K.card = 3) (run : Run C x z t K) (keep : K ⊆ R.fVerts)
    (cu : ∀ i : R.FVert, i.val ∈ K → R.IsCUnit i) :
    ∀ u ∈ K, M.IsPrivateTo u x := by
  intro u hu y dy
  refine ⟨fun uy => ?_,by rintro rfl; exact (run.sub u hu).2.symm⟩
  by_contra yx
  have ny := h.s.iso.2 y dy
  have my := (l.mem y).mpr ⟨yx,fun g => ny (g.symm ▸ e.dx.2),fun g => ny (g.symm ▸ e.xr),
    fun g => ny (g.symm ▸ e.xs)⟩
  have uY : R.IsCUnit ⟨y,my⟩ := by
    have p : 1 ≤ R.cDemand ⟨y,my⟩ := R.pos_demands _
    unfold ProperChargedRestriction.IsCUnit
    simp only [l.dem,show M.demand y = 1 from dy] at p ⊢
    omega
  let G := R.F.induce (R.cUnits : Set R.FVert)
  let Y : ↥R.cUnits := ⟨⟨y,my⟩,mem_filter.mpr ⟨mem_univ _,uY⟩⟩
  let W := {w : ↥R.cUnits // G.connectedComponentMk w = G.connectedComponentMk Y}
  let A := insert y K
  have mm : A ⊆ R.fVerts := insert_subset my keep
  have uc (w : R.FVert) (mw : w.val ∈ A) : R.IsCUnit w := by
    rcases mem_insert.mp mw with a|a
    · rw [show w = ⟨y,my⟩ from Subtype.ext a]
      exact uY
    exact cu _ a
  let f (w) (hw : w ∈ A) : ↥R.cUnits :=
    ⟨⟨w,mm hw⟩,mem_filter.mpr ⟨mem_univ _,uc _ hw⟩⟩
  let p (w) := ∀ hw : w ∈ A, G.connectedComponentMk (f w hw) = G.connectedComponentMk Y
  have along : ∀ w ∈ K, p w := by
    refine run.spread p ?_ ⟨u,hu,?_⟩
    · intro a ha b _ ab pa mb
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj (G := G)
        (v := f b mb) (w := f a (mem_insert_of_mem ha)) ab.symm).trans (pa (mem_insert_of_mem ha))
    · intro mu
      exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := G) uy
  have eq (w) : p w := by
    intro hw
    rcases mem_insert.mp hw with rfl|mw
    · rfl
    exact along _ mw hw
  let g : ↥A → W := fun w => ⟨f _ w.property,eq _ w.property⟩
  have upper := (Nat.card_le_card_of_injective g (fun i j h =>
    Subtype.ext (congrArg (fun w : W => w.val.val.val) h))).trans
      ((excess_thirteen_unit_component_le_three M R l.size l.hh).1 _)
  have nk : y ∉ K := fun m => ny (run.sub y m).2
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at upper
  unfold A at upper
  rw [card_insert_of_notMem nk,k] at upper
  omega

lemma Leftover.contacts (l : Leftover M x d r s R) (h : Case P x nc)
    (pay : 4/3 ≤ ∑ z ∈ neighbors M x, price P z x)
    {a b c : R.FVert}
    (da : M.IsDoubleVert a.val) (db : M.IsDoubleVert b.val) (dc : M.IsDoubleVert c.val)
    (pa : M.IsPrivateTo a.val x) (pb : M.IsPrivateTo b.val x) (pc : M.IsPrivateTo c.val x)
    (A B K : Finset R.FVert)
    (ab : Disjoint A B) (bc : Disjoint B K) (ac : Disjoint A K)
    (ea : ∀ u ∈ A, R.F.Adj a u) (eb : ∀ u ∈ B, R.F.Adj b u) (ec : ∀ u ∈ K, R.F.Adj c u)
    (ca : 6 ≤ (A.filter (fun u => 3 ≤ R.cDemand u)).card)
    (cb : 6 ≤ (B.filter (fun u => 3 ≤ R.cDemand u)).card)
    (cc : 6 ≤ (K.filter (fun u => 3 ≤ R.cDemand u)).card) : False := by
  let T := (A ∪ B ∪ K).filter (fun u => 3 ≤ R.cDemand u)
  let L := T.image Subtype.val \ neighbors M x
  have n : 18 ≤ T.card := by
    unfold T
    rw [filter_union,card_union_of_disjoint ((Finset.disjoint_union_left.mpr ⟨ac,bc⟩).mono
      (filter_subset ..) (filter_subset ..)),filter_union,
      card_union_of_disjoint (ab.mono (filter_subset ..) (filter_subset ..))]
    omega
  have k : 14 ≤ L.card := by
    have := h.range
    refine le_trans ?_ (le_card_sdiff (neighbors M x) (T.image Subtype.val))
    rw [card_image_of_injective _ Subtype.val_injective,h.n]
    omega
  have low := h.exterior L (by
    intro y hy
    obtain ⟨u,ne⟩ := mem_sdiff.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp u
    obtain ⟨hw,g⟩ := mem_filter.mp hw
    rw [l.dem] at g
    have dw : 3 ≤ M.demand w.val := by omega
    refine ⟨dw,fun e => ne (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dw⟩,e⟩),?_⟩
    rcases mem_union.mp hw with u|u
    · rcases mem_union.mp u with ha|hb
      · exact ⟨a.val,da,pa,ea w ha⟩
      · exact ⟨b.val,db,pb,eb w hb⟩
    exact ⟨c.val,dc,pc,ec w u⟩)
  have big : (14:ℚ) ≤ L.card := by exact_mod_cast k
  linarith only [low,big,pay]



lemma pathThree {W : Type*} {G : SimpleGraph W} {a b c : W}
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c) (miss : ¬ G.Adj a c) :
    IsInducedPath G [a,b,c] := by
  refine ⟨by simp [ab.ne,bc.ne,ac],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ab,bc,ab.symm,bc.symm,miss,mt Adj.symm miss]


lemma Leftover.bounds (l : Leftover M x d r s R) (h : Case P x nc)
    (pay : 4/3 ≤ ∑ z ∈ neighbors M x, price P z x)
    {a b c : R.FVert}
    (da : M.IsDoubleVert a.val) (db : M.IsDoubleVert b.val) (dc : M.IsDoubleVert c.val)
    (pa : M.IsPrivateTo a.val x) (pb : M.IsPrivateTo b.val x) (pc : M.IsPrivateTo c.val x)
    (ua : R.IsCUnit a) (ub : R.IsCUnit b) (uc : R.IsCUnit c)
    (ab : R.F.Adj a b) (bc : R.F.Adj b c) (ac : a ≠ c) :
    R.charge a = 0 ∧ R.charge b = 0 ∧ R.charge c = 0 ∧
      ∀ w : R.FVert, w ∉ ({a,b,c} : Finset _) →
        1 + (({a,b,c} : Finset _).filter (R.F.Adj w)).card ≤ R.cDemand w := by
  by_cases e : R.F.Adj a c
  · rcases (unrestricted_claw_and_triangle_dichotomy M R).2 l.hh l.size a b c ua ub uc
        ab bc e with p|⟨_,A,B,K,_,_,_,_,_,_,_,_,_,dj1,dj2,dj3,_,_,_,_,_,_,ea,eb,ec,ca,cb,cc⟩
    · exact p
    exact (l.contacts h pay (a := a) (b := b) (c := c) da db dc pa pb pc A B K
      dj1 dj2 dj3 (fun _ e => (ea _ e).2) (fun _ e => (eb _ e).2)
      (fun _ e => (ec _ e).2) ca cb cc).elim
  obtain ⟨qa,qb,qc,le⟩ := (three_unit_path_charge_thresholds M R (by have := l.size; omega)
    a b c ua ub uc (pathThree ab bc ac e)).1 (by have := l.hh; omega)
  refine ⟨qa,qb,qc,fun w hw => ?_⟩
  simp only [mem_insert,mem_singleton,not_or] at hw
  have g := le w hw.1 hw.2.1 hw.2.2
  rw [card_filter,sum_insert (by simp [ab.ne,ac]),sum_pair bc.ne]
  push_cast
  split_ifs at g ⊢ <;> omega

structure Safe (M : LoadedMinFailure D) (x r s : M.Vert) (K : Finset M.Vert) : Prop where
  priv : ∀ u ∈ K, M.IsPrivateTo u x
  miss : ∀ u ∈ K, ¬ M.Y.Adj r u ∧ ¬ M.Y.Adj s u
  bound : ∀ v ∈ neighbors M x, v ≠ r → v ≠ s →
    2 + ((K.filter (M.Y.Adj v)).card : ℤ) ≤ M.demand v

set_option maxHeartbeats 600000 in
lemma Trial.safe (e : Trial M x d r s) (h : Case P x nc)
    (pay : 4/3 ≤ ∑ z ∈ neighbors M x, price P z x)
    (run : Run C x z t K) (k : K.card = 3) (n : d ∉ K)
    (miss : ∀ u ∈ K, ¬ M.Y.Adj d u) : Safe M x r s K := by
  obtain ⟨R,l⟩ := e.delete h
  have keep (u) (hu : u ∈ K) := l.retained e (run.sub _ hu) (fun a => n (a ▸ hu)) (miss _ hu)
  have sub : K ⊆ R.fVerts := fun _ hu => (keep _ hu).choose
  have unit (w : R.FVert) (hw : w.val ∈ K) : R.IsCUnit w := (keep _ hw).choose_spec
  have p := l.priv e h k run sub unit
  obtain ⟨a,b,c,eq,ac,_,_,ab,bc⟩ := run.triple k
  have ha : a ∈ K := by simp [eq]
  have hb : b ∈ K := by simp [eq]
  have hc : c ∈ K := by simp [eq]
  let A : R.FVert := ⟨a,sub ha⟩
  let B : R.FVert := ⟨b,sub hb⟩
  let U : R.FVert := ⟨c,sub hc⟩
  obtain ⟨qa,qb,qc,le⟩ := l.bounds h pay (a := A) (b := B) (c := U)
    (run.sub _ ha).1 (run.sub _ hb).1 (run.sub _ hc).1 (p _ ha) (p _ hb) (p _ hc)
    (unit _ ha) (unit _ hb) (unit _ hc) ab bc (fun e => ac (congrArg Subtype.val e))
  have zero (w : R.FVert) (q : R.charge w = 0) : ¬ M.Y.Adj r w.val ∧ ¬ M.Y.Adj s w.val := by
    rw [l.q] at q
    unfold bit at q
    constructor <;> intro g <;> rw [ite_eq_left g] at q <;> omega
  refine ⟨p,?_,?_⟩
  · intro u hu
    rw [eq,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact zero A qa
    · exact zero B qb
    · exact zero U qc
  intro v hv vr vs
  have xv := (center_neighbor hv).2
  let V : R.FVert := ⟨v,(l.mem v).mpr ⟨xv.ne',ne_center e.dx hv,vr,vs⟩⟩
  have z : V ∉ ({A,B,U} : Finset _) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun k => ne_center (run.sub _ ha) hv (congrArg Subtype.val k),
      fun k => ne_center (run.sub _ hb) hv (congrArg Subtype.val k),
      fun k => ne_center (run.sub _ hc) hv (congrArg Subtype.val k)⟩
  have q := le V z
  have same : ({A,B,U} : Finset _).image Subtype.val = K := by simp [A,B,U,eq]
  have card : (({A,B,U} : Finset _).filter (R.F.Adj V)).card =
      (K.filter (M.Y.Adj v)).card := by
    rw [← same,filter_image,card_image_of_injective _ Subtype.val_injective]
    rfl
  rw [card,l.dem,show V.val = v from rfl] at q
  unfold bit at q
  rw [ite_eq_left xv] at q
  omega



lemma Run.rev (ra : Run C x z t A) : Run C x t z A := by
  refine ⟨ra.sub,?_⟩
  obtain ⟨a,c,ac,f,g,p⟩ := ra.shape
  refine ⟨c,a,ac.symm,g,f,?_⟩
  rcases p with ⟨rfl,ab⟩|⟨b,rfl,ab,bc⟩
  · exact .inl ⟨pair_comm _ _,ab.symm⟩
  · exact .inr ⟨b,by ext; simp; tauto,bc.symm,ab.symm⟩

lemma Case.direct (h : Case P x nc) : (∑ z ∈ neighbors M x, price P z x) < 2 :=
  lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun _ _ _ => price_nonneg ..)) h.s.lt

lemma Case.full (h : Case P x nc) (pay : 4/3 ≤ ∑ z ∈ neighbors M x, price P z x)
    (hz : z ∈ neighbors M x) (ra : Run C x z t A) (rb : Run C x z t B)
    (n : B.card = 3) (big : 5 ≤ (A ∪ B).card) : ∀ a ∈ A, M.Y.Adj z a := by
  obtain ⟨dj,miss⟩ := ra.sep rb h.s.iso.1 big
  refine ra.spread (M.Y.Adj z) ?_ ra.ends.1
  intro d hd u hu du zd
  by_contra zu
  have e : Trial M x d z u := ⟨ra.sub _ hd,(center_neighbor hz).2,(ra.sub _ hu).2,
    zd.symm,du,ne_center (ra.sub _ hu) hz,zu⟩
  have lk := e.safe h pay rb n (Finset.disjoint_left.mp dj hd) (miss _ hd)
  obtain ⟨b,hb,zb⟩ := rb.ends.1
  exact (lk.miss _ hb).1 zb

lemma Case.high_pair (h : Case P x nc) (hz : z ∈ neighbors M x)
    (high : 4 ≤ M.demand z) (da : DX M x a) (db : DX M x b)
    (pa : M.IsPrivateTo a x) (pb : M.IsPrivateTo b x)
    (za : M.Y.Adj z a) (zb : M.Y.Adj z b) (ne : a ≠ b) : 3/4 ≤ price P z x := by
  have t := whole_halves C h.s.iso.1 (center_neighbor hz).2 {a,b} (by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨da.1,za,.inl pa⟩
    · exact ⟨db.1,zb,.inl pb⟩)
  rw [card_pair ne] at t
  have y : (6:ℚ) ≤ centerHalves C z x := by exact_mod_cast t
  linarith only [y,(high_price P x z high).1]

lemma Case.safe_price (h : Case P x nc) (hz : z ∈ neighbors M x)
    (ra : Run C x u w A) (sa : Safe M x r s A)
    (a) (ha : a ∈ A) (za : M.Y.Adj z a)
    (b) (hb : b ∈ A) (zb : M.Y.Adj z b) (ne : a ≠ b) :
    4 ≤ M.demand z ∧ 3/4 ≤ price P z x := by
  have g := sa.bound z hz (fun e => (sa.miss a ha).1 (e ▸ za)) (fun e => (sa.miss a ha).2 (e ▸ za))
  have k := one_lt_card.mpr (show ∃ a ∈ A.filter (M.Y.Adj z), ∃ b ∈ A.filter (M.Y.Adj z), a ≠ b
    from ⟨a,mem_filter.mpr ⟨ha,za⟩,b,mem_filter.mpr ⟨hb,zb⟩,ne⟩)
  have high : 4 ≤ M.demand z := by omega
  exact ⟨high,h.high_pair hz high (ra.sub _ ha) (ra.sub _ hb) (sa.priv _ ha)
    (sa.priv _ hb) za zb ne⟩

lemma Case.all_private (h : Case P x nc) (hz : z ∈ neighbors M x)
    (high : 4 ≤ M.demand z) (n : K.card = 3) (sub : ∀ u ∈ K, DX M x u)
    (priv : ∀ u ∈ K, M.IsPrivateTo u x) (all : ∀ u ∈ K, M.Y.Adj z u) :
    1 ≤ price P z x := by
  have t := whole_halves C h.s.iso.1 (center_neighbor hz).2 K
    (fun u hu => ⟨(sub _ hu).1,all _ hu,.inl (priv _ hu)⟩)
  rw [n] at t
  have y : (8:ℚ) ≤ centerHalves C z x := by exact_mod_cast t
  linarith only [y,(high_price P x z high).1]



lemma Run.test (ra : Run C x z t A) (n : A.card = 3)
    (nc : ¬ M.Y.IsClique (A : Set M.Vert)) :
    ∃ a b c, A = {a,b,c} ∧ a ∈ flanks C x z ∧ c ∈ flanks C x t ∧ Trial M x b a c := by
  obtain ⟨a,b,c,rfl,ac,f,g,ab,bc⟩ := ra.triple n
  have miss : ¬ M.Y.Adj a c := fun h => nc (by simp [ab,bc,h])
  exact ⟨a,b,c,rfl,f,g,ra.sub _ (by simp),(ra.sub _ (by simp)).2,
    (ra.sub _ (by simp)).2,ab.symm,bc,ac,miss⟩

lemma Case.protect (h : Case P x nc) (pay : 4/3 ≤ ∑ z ∈ neighbors M x, price P z x)
    (ra : Run C x z t A) (rb : Run C x u w B) (a : A.card = 3) (b : B.card = 3)
    (big : 5 ≤ (A ∪ B).card) (nc : ¬ M.Y.IsClique (A : Set M.Vert)) :
    ∃ r s, Safe M x r s B := by
  obtain ⟨r,d,s,eq,_,_,e⟩ := ra.test a nc
  obtain ⟨dj,miss⟩ := ra.sep rb h.s.iso.1 big
  have hd : d ∈ A := by simp [eq]
  exact ⟨r,s,e.safe h pay rb b (Finset.disjoint_left.mp dj hd) (miss _ hd)⟩

lemma Case.safe_full (h : Case P x nc) (hz : z ∈ neighbors M x)
    (ra : Run C x u w A) (a : A.card = 3) (sa : Safe M x r s A)
    (all : ∀ y ∈ A, M.Y.Adj z y) : 1 ≤ price P z x := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by omega)
  have g := sa.bound z hz (fun e => (sa.miss y hy).1 (e ▸ all _ hy))
    (fun e => (sa.miss y hy).2 (e ▸ all _ hy))
  rw [filter_true_of_mem all,a] at g
  exact h.all_private hz (by omega) a ra.sub sa.priv all




end SplitZero
end EarthMoon.OwnerAccounts
