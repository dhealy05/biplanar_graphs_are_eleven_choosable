import EarthMoon.Allocation.ClosedPrices
import EarthMoon.Allocation.SplitPositive

/-!
# Two nonadjacent doubles seen by all three adjacent centers

After merging the doubles with exemptions on the three centers and the
owner, the opposite triangle retains positive charges. The eighteen
distinct active contacts include at least fifteen exterior ones.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x z a b : M.Vert} {i : Fin 2} {K : Finset M.Vert}

namespace SplitPositive

private lemma Case.contacts (h : Case P x)
    (half : ∀ z ∈ neighbors M x, 1/2 ≤ price P z x)
    (L : Finset M.Vert) (big : 15 ≤ L.card)
    (e : ∀ z ∈ L, M.IsCenterVert z ∧ ¬M.Y.Adj x z ∧
      ∃ i, M.IsDoubleVert i ∧ M.IsPrivateTo i x ∧ M.Y.Adj i z) :
    False := by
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
  have direct := sum_le_sum half
  rw [sum_const,nsmul_eq_mul,h.n] at direct
  have n : (15:ℚ) ≤ L.card := by exact_mod_cast big
  linarith only [pay,l,lt,direct,n]

lemma Case.no_charged (h : Case P x)
    (half : ∀ z ∈ neighbors M x, 1/2 ≤ price P z x)
    (k : K.card = 3) (sub : ∀ w ∈ K, DX M x w) (cl : M.Y.IsClique (K : Set M.Vert))
    (R : ProperChargedRestriction M) (size : 9 ≤ R.fVerts.card) (hh : R.H ≤ 13)
    (inherited : ∀ w : R.FVert, R.cDemand w ≤ M.demand w.val)
    (unit : ∀ w ∈ K, ∃ hw : w ∈ R.fVerts,
      R.IsCUnit ⟨w,hw⟩ ∧ 1 ≤ R.charge ⟨w,hw⟩) : False := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < K.card by omega)
  have p := h.priv k sub cl
  obtain ⟨ma,ua,qa⟩ := unit a ha
  obtain ⟨mb,ub,_⟩ := unit b hb
  obtain ⟨mc,uc,_⟩ := unit c hc
  let U : R.FVert := ⟨a,ma⟩
  let W : R.FVert := ⟨b,mb⟩
  let Y : R.FVert := ⟨c,mc⟩
  rcases (unrestricted_claw_and_triangle_dichotomy M R).2 hh size U W Y ua ub uc
    (cl ha hb ab) (cl hb hc bc) (cl ha hc ac) with
    ⟨zero,_⟩|⟨_,A,B,F,_,_,_,_,_,_,_,_,_,dj1,dj2,dj3,_,_,_,_,_,_,ea,eb,ec,ca,cb,cc⟩
  · have : (1:ℕ) ≤ 0 := qa.trans zero.le
    omega
  let T := (A ∪ B ∪ F).filter (fun u => 3 ≤ R.cDemand u)
  let L := T.image Subtype.val \ neighbors M x
  have n : 18 ≤ T.card := by
    unfold T
    rw [filter_union,card_union_of_disjoint ((Finset.disjoint_union_left.mpr ⟨dj3,dj2⟩).mono
      (filter_subset ..) (filter_subset ..)),filter_union,
      card_union_of_disjoint (dj1.mono (filter_subset ..) (filter_subset ..))]
    omega
  apply h.contacts half L
  · refine le_trans ?_ (le_card_sdiff (neighbors M x) (T.image Subtype.val))
    rw [card_image_of_injective _ Subtype.val_injective,h.n]
    omega
  intro y hy
  obtain ⟨u,ne⟩ := mem_sdiff.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp u
  obtain ⟨hw,g⟩ := mem_filter.mp hw
  have dw := g.trans (inherited w)
  refine ⟨dw,fun e => ne (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dw⟩,e⟩),?_⟩
  rcases mem_union.mp hw with u|u
  · rcases mem_union.mp u with hA|hB
    · exact ⟨a,(sub _ ha).1,p _ ha,(ea w hA).2⟩
    · exact ⟨b,(sub _ hb).1,p _ hb,(eb w hB).2⟩
  exact ⟨c,(sub _ hc).1,p _ hc,(ec w u).2⟩

end SplitPositive

lemma Short.no_universal (s : Short P x) (n : (neighbors M x).card = 3)
    (g : M.load x = 1) (m : Minimum M x)
    (cl : M.Y.IsClique (neighbors M x : Set M.Vert))
    (link : IsFullDoubleTriangleLink C x (1-i) K)
    (da : DX M x a) (db : DX M x b)
    (ea : (C.layerGraph i).Adj x a) (eb : (C.layerGraph i).Adj x b)
    (ne : a ≠ b) (miss : ¬ M.Y.Adj a b)
    (all : ∀ z ∈ neighbors M x, M.Y.Adj z a ∧ M.Y.Adj z b) : False := by
  have h : SplitPositive.Case P x := ⟨s,n,m,g⟩
  have half (z) (hz : z ∈ neighbors M x) : 1/2 ≤ price P z x := by
    by_contra! q
    exact miss (s.poor_clique (mem_filter.mpr ⟨hz,q⟩)
      ⟨da.2,(all _ hz).1⟩ ⟨db.2,(all _ hz).2⟩ ne)
  let E := insert x (neighbors M x)
  have card : E.card = 4 := by
    unfold E
    rw [card_insert_of_notMem (by simp [neighbors]),n]
  have clique : M.Y.IsClique (E : Set M.Vert) := by
    intro u hu v hv uv
    rcases mem_insert.mp hu with rfl|hu
    · exact (center_neighbor ((mem_insert.mp hv).resolve_left uv.symm)).2
    rcases mem_insert.mp hv with rfl|hv
    · exact (center_neighbor hu).2.symm
    exact cl hu hv uv
  have edges (u) (hu : u ∈ E) : M.Y.Adj a u ∧ M.Y.Adj b u := by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨da.2.symm,db.2.symm⟩
    exact ⟨(all _ hu).1.symm,(all _ hu).2.symm⟩
  obtain ⟨R,mem,size,hh,q,d⟩ := h.restrict da.2 db.2 ne miss E (mem_insert_self ..)
    (by omega) clique edges
  have sub (w) (hw : w ∈ K) : DX M x w :=
    ⟨(link.2.2.1 _ hw).1,C.subY _ ((link.2.1 _).mpr hw)⟩
  apply h.no_charged half link.1 sub link.2.2.2 R size (by omega)
  · intro w
    rw [d]
    split_ifs <;> omega
  intro w hw
  obtain ⟨dw,xw⟩ := sub _ hw
  have away (v) (xv : (C.layerGraph i).Adj x v) : w ≠ v := by
    rintro rfl
    have k := (link.2.1 _).mpr hw
    have off := SimpleGraph.disjoint_left.mp C.layers_disjoint x w
    fin_cases i
    · exact off xv k
    · exact off k xv
  have mw := (mem w).mpr ⟨xw.ne',away _ ea,away _ eb⟩
  have ew : w ∉ E := by
    intro e
    have c : 3 ≤ M.demand w := (center_neighbor ((mem_insert.mp e).resolve_left xw.ne')).1
    change M.demand w = 2 at dw
    omega
  refine ⟨mw,?_,?_⟩
  · unfold ProperChargedRestriction.IsCUnit
    rw [d]
    simp [show M.demand w = 2 from dw,xw,ew]
  · have k := q ⟨w,mw⟩ ew
    have l := m w xw
    exact le_trans (g ▸ l) (le_trans (Nat.le_add_right _ _) k)

end EarthMoon.OwnerAccounts
