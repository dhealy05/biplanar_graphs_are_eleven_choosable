import EarthMoon.Polynomial.Base
import EarthMoon.Local.ExcessTwelveThirteen
import EarthMoon.Local.LowerNeighbor
import EarthMoon.Local.DoubleComponents

/-!
# Unrestricted Claw Dichotomy, Charged Doubles, and Low-Center Common Pairs

Main declarations:
- `EarthMoon.unrestricted_claw_and_triangle_dichotomy`
- `EarthMoon.charged_residual_double_at_most_three_units`
- `EarthMoon.attached_leaf_zero_charge_and_low_common_pair`
-/

namespace EarthMoon

open SimpleGraph
attribute [local instance] Classical.propDecidable

namespace Branch
open Finset
-- Local names for the checked residual graph and polynomial lemmas. The
-- upstream files use legacy imports, so these bindings are scoped here.
run_cmd do
  for name in [`gval, `factor_one, `annihilate, `minimal, `qeq, `q, `light, `cliqueBound, `degIn_card, `deg_card, `degIn_univ, `deg_induced, `degIn_sdiff, `sum_degIn, `twice_edges_le, `diff_edges, `diff_pot, `pot, `map_pay, `map_edges, `mapIso, `minimal_budget, `transfer_failure, `fail_cast, `small_budget, `orient, `survives_of_not_fails, `transport_survival, `clique_edges, `qdiff, `delta, `total, `one, `erase, `Failed, `initial, `witness, `parabola, `floor12, `lower, `bound, `start, `pairFail, `twoDeg, `mono, `touch, `Closed, `spread, `obstruction, `pairBound, `chargeAfter, `delete, `size, `gap, `dense, `side, `sideSize, `compareQ, `heavy, `triple, `avoid, `allNbr, `someOther, `inClique, `fourClique, `omit_spokes, `Tight, `triLocal, `noFour, `Linked, `squarePay, `squareRow, `noEight, `marked] do
    let full := Lean.mkPrivateNameCore `EarthMoon.Local.ExcessTwelveThirteen (`EarthMoon.Residual ++ name)
    Lean.Elab.Command.modifyScope fun s => { s with openDecls := .explicit name full :: s.openDecls }
  let full := Lean.mkPrivateNameCore `EarthMoon.Local.ExcessTwelveThirteen `EarthMoon.Residual.erase
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := .explicit `erasePot full :: s.openDecls }
  for name in [`overInsert, `over, `boost] do
    let full := Lean.mkPrivateNameCore `EarthMoon.Local.LowerNeighbor (`EarthMoon ++ name)
    Lean.Elab.Command.modifyScope fun s => { s with openDecls := .explicit name full :: s.openDecls }
  for name in [`single_pot, `peel, `tight_restriction, `violation] do
    let full := Lean.mkPrivateNameCore `EarthMoon.Local.DoubleComponents (`EarthMoon ++ name)
    Lean.Elab.Command.modifyScope fun s => { s with openDecls := .explicit name full :: s.openDecls }

variable {V : Type*} [Fintype V] {D : SimpleGraph V}
  {M : LoadedMinFailure D} (R : ProperChargedRestriction M)

set_option maxHeartbeats 800000


private theorem markPair {S : Finset R.FVert} (hs : 1 ≤ S.card) (hp : ∀ i ∈ S, q R S i ≤ 10)
    {u r s : R.FVert} (hu : u ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hc : R.IsCUnit u) (hur : R.F.Adj u r) (hus : R.F.Adj u s)
    (hne : r ≠ s) (hna : ¬R.F.Adj r s) (hle : q R S r + q R S s ≤ 10 + q R S u) :
    (∀ i ∈ (S \ {r,s}).erase u, q R (S \ {r,s}) i ≤ 10) →
    Failed R ((S \ {r,s}).erase u) (q R (S \ {r,s})) := by
  intro ok
  classical
  let G := R.F.induce (S : Set R.FVert)
  let a (v : S) := 10 - q R S v.val
  let v : S := ⟨u,hu⟩
  let x : S := ⟨r,hr⟩
  let y : S := ⟨s,ht⟩
  have he (i : S) : (deg G i : ℤ) - a i = R.cDemand i.val := by
    change (deg (R.F.induce (S : Set R.FVert)) i : ℤ) - ((10 - q R S i.val : ℕ) : ℤ) = _
    rw [deg_induced]
    have := qeq R S i.val
    have := hp _ i.2
    omega
  have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
  have hn := pairFail G a (initial R hs hp)
    v x y ((he v).trans hc) hur hus hxy hna (by
      change 10 - q R S u ≤ 10 - q R S r + (10 - q R S s)
      have := hp _ hu
      omega)
  let B : Set S := (↑({v} : Finset S) : Set S)ᶜ
  let xx : B := ⟨x,by simp [B,x,v,hur.ne.symm]⟩
  let yy : B := ⟨y,by simp [B,y,v,hus.ne.symm]⟩
  let I : Finset B := {xx,yy}
  let T := (S \ {r,s}).erase u
  let C := (↑I : Set B)ᶜ
  have mem (i : B) : i ∈ C ↔ i.val.val ≠ r ∧ i.val.val ≠ s := by
    simp only [C,I,Set.mem_compl_iff,mem_coe,mem_insert,mem_singleton,not_or]
    exact and_congr (not_congr ⟨fun h => congrArg (fun z : B => z.val.val) h,fun h => Subtype.ext (Subtype.ext h)⟩) (not_congr ⟨fun h => congrArg (fun z : B => z.val.val) h,fun h => Subtype.ext (Subtype.ext h)⟩)
  let e : R.F.induce (T : Set R.FVert) ≃g (G.induce B).induce C := by
    refine RelIso.mk (Equiv.ofBijective (fun i : T => ?_) ?_) ?_
    · have h := mem_erase.mp i.2
      have h' := mem_sdiff.mp h.2
      let j : B := ⟨⟨i.val,h'.1⟩,by simp [B,v,h.1]⟩
      exact ⟨j,(mem j).mpr (by simpa [j] using h'.2)⟩
    · constructor
      · intro i j hij
        exact Subtype.ext (congrArg (fun z : C => z.val.val.val) hij)
      · intro i
        have h : i.val.val.val ≠ u := by
          exact fun h => i.val.property (mem_singleton.mpr (Subtype.ext h))
        exact ⟨⟨i.val.val.val,mem_erase.mpr ⟨h,mem_sdiff.mpr
          ⟨i.val.val.property,by simpa using (mem i.val).mp i.property⟩⟩⟩,rfl⟩
    · exact Iff.rfl
  by_contra h
  apply hn
  exact transport_survival (a := fun i : T => ((10 - q R (S \ {r,s}) i.val : ℕ) : ℤ)) (b := fun z : C => (a z.val.val : ℤ) - degIn (G.induce B) I z.val) e (by
    intro i
    have hsub : ({r,s} : Finset R.FVert) ⊆ S := insert_subset hr (singleton_subset_iff.mpr ht)
    change _ = (a (e i).val.val : ℤ) - (degIn (G.induce B) {xx,yy} (e i).val : ℤ)
    rw [twoDeg _ (show xx ≠ yy from fun h => hxy (congrArg Subtype.val h)),qdiff R hsub]
    change _ = ((10 - q R S i.val : ℕ) : ℤ) - ((if R.F.Adj r i.val then 1 else 0) +
      (if R.F.Adj s i.val then 1 else 0) : ℕ)
    rw [twoDeg _ hne]
    have hcap := ok _ i.property
    rw [qdiff R hsub,twoDeg _ hne] at hcap
    omega
    ) (survives_of_not_fails h)


private theorem markOne {S E : Finset R.FVert} {v : R.FVert} {p : R.FVert → ℕ}
    (hf : Failed R S p) (hp : ∀ i ∈ S, p i ≤ 10)
    (ok : ∀ i ∈ S, chargeAfter R p v E i ≤ 10) (hv : v ∈ S)
    (hsmall : E.card ≤ 2) (he : R.F.IsClique (E : Set R.FVert))
    (hle : ∀ i ∈ E, R.F.Adj v i ∧ p v < p i) :
    Failed R (S.erase v) (chargeAfter R p v E) := by
  classical
  let G := R.F.induce (S : Set R.FVert)
  let a (i : S) := 10 - p i.val
  let x : S := ⟨v,hv⟩
  let W : Set S := {i | i ≠ x}
  let K := univ.filter (fun i : W => i.val.val ∈ E)
  let b (i : W) := 10 - chargeAfter R p v E i.val.val
  have hcard : K.card ≤ 2 := by
    apply le_trans _ hsmall
    exact card_le_card_of_injOn (fun i : W => i.val.val)
      (fun i hi => (mem_filter.mp hi).2) (fun i _ j _ eq => Subtype.ext (Subtype.ext eq))
  have hcl : (G.induce W).IsClique (K : Set W) := by
    intro i hi j hj ne
    exact he (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (fun h => ne (Subtype.ext (Subtype.ext h)))
  have hdel := omit_spokes G a x W (fun _ => Iff.rfl) hf K hcard hcl (by
    intro i hi
    obtain ⟨adj,le⟩ := hle _ (mem_filter.mp hi).2
    have := hp _ i.val.property
    exact ⟨adj,show 10 - p i.val.val < 10 - p v by omega⟩) b (by
      intro i
      change 10 - p i.val.val = b i + if R.F.Adj v i.val.val ∧ i ∉ K then 1 else 0
      simp only [b,K,mem_filter,mem_univ,true_and,chargeAfter]
      have := hp _ i.val.property
      have hcap := ok _ i.val.property
      unfold chargeAfter at hcap
      split_ifs at * <;> omega)
  let g : G.induce W ≃g R.F.induce (↑(S.erase v) : Set R.FVert) := {
    toFun := fun i => ⟨i.val.val,mem_erase.mpr
      ⟨fun e => i.property (Subtype.ext e),i.val.property⟩⟩
    invFun := fun j => ⟨⟨j.val,(mem_erase.mp j.property).2⟩,
      fun h => (mem_erase.mp j.property).1 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact transfer_failure g (fun _ => rfl) (fail_cast hdel)



private lemma qErase {S : Finset R.FVert} {r : R.FVert} (hr : r ∈ S) (i : R.FVert) :
    q R (S.erase r) i = q R S i + if R.F.Adj r i then 1 else 0 := by
  rw [← sdiff_singleton_eq_erase, qdiff R (singleton_subset_iff.mpr hr),degIn_card,
    filter_singleton,adj_comm (u := i) (v := r)]
  split <;> simp

private lemma release {U T W : Finset R.FVert} {p : R.FVert → ℕ}
    (hl : Linked R U) (cu : ∀ i ∈ U, R.IsCUnit i) (sub : U ⊆ T)
    (hwt : W ⊆ T) (hf : Failed R W p)
    (hp : ∀ i ∈ W, p i ≤ q R T i) (ho : ∀ i ∈ W, i ∉ U → p i ≤ 9)
    {u : R.FVert} (hu : u ∈ U) (hr : u ∈ W → p u < q R T u) :
    ∃ A ⊆ T, U ⊆ A ∧ R.piPot A + 12 ≤ R.piPot T := by
  obtain ⟨L,hm,hmin⟩ := (W.powerset.filter fun L => Failed R L p).exists_min_image
    Finset.card ⟨W,by simp [hf]⟩
  obtain ⟨ls,fl⟩ := mem_filter.mp hm
  have lw := mem_powerset.mp ls
  have lt := lw.trans hwt
  have pos (i) (hi : i ∈ L) : 11 ≤ degIn R.F L i + p i := by
    by_contra! bad
    have ff := peel R.F L i hi p fl (by omega)
    exact (card_erase_lt_of_mem hi).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans lw),ff⟩))
  have bd (i) (hi : i ∈ U) (il : i ∈ L) :
      p i = q R T i ∧ degIn R.F (T \ L) i = 0 := by
    have := pos i il
    have := hp i (lw il)
    have := qeq R T i
    have := degIn_sdiff R.F lt i
    have : R.cDemand i = 1 := cu i hi
    omega
  have ub : u ∈ T \ L := mem_sdiff.mpr ⟨sub hu,fun h =>
    (hr (lw h)).ne (bd u hu h).1⟩
  have us := hl _ _ hu ub (by
    intro i _ ib j hj e
    exact mem_sdiff.mpr ⟨sub hj,fun jl => by
      have := touch R ib e.symm
      have := (bd _ hj jl).2
      omega⟩)
  obtain ⟨A,ha,B,hb,tab,_,le,_⟩ := obstruction R lt fl (fun i hi =>
    ⟨ho i (lw hi) (fun h => (mem_sdiff.mp (us h)).2 hi), hp i (lw hi)⟩)
  exact ⟨A,ha,(us.trans tab).trans hb,le⟩

private lemma capUnit {U T : Finset R.FVert} (sub : U ⊆ T)
    (cu : ∀ i ∈ U, R.IsCUnit i) (nbr : ∀ i ∈ U, ∃ j ∈ U, R.F.Adj i j)
    {i} (hi : i ∈ U) : q R T i ≤ 10 := by
  obtain ⟨j,hj,e⟩ := nbr i hi
  have := touch R (sub hj) e
  have := qeq R T i
  have : R.cDemand i = 1 := cu _ hi
  omega

private structure Block (U S : Finset R.FVert) : Prop where
  sub : U ⊆ S
  link : Linked R U
  unit : ∀ i ∈ U, R.IsCUnit i
  nbr : ∀ i ∈ U, ∃ j ∈ U, R.F.Adj i j
  off : ∀ i ∈ S, i ∉ U → q R S i ≤ 6

private lemma Block.cap {U S : Finset R.FVert} (b : Block R U S) :
    ∀ i ∈ S, q R S i ≤ 10 := by
  intro i hi
  by_cases h : i ∈ U
  · exact capUnit R b.sub b.unit b.nbr h
  exact (b.off _ hi h).trans (by decide)

private lemma singleTest {U S : Finset R.FVert}
    (sub : U ⊆ S) (hl : Linked R U) (cu : ∀ i ∈ U, R.IsCUnit i)
    (nbr : ∀ i ∈ U, ∃ j ∈ U, R.F.Adj i j)
    (cap : ∀ i ∈ S, q R S i ≤ 10) {u r : R.FVert}
    (hu : u ∈ U) (hr : r ∈ S) (rn : r ∉ U)
    (out : ∀ i ∈ S, i ∉ U → i ≠ r → q R S i ≤ 8)
    (ur : R.F.Adj u r) (lt : q R S r < q R S u) :
    ∃ A ⊆ S.erase r, U ⊆ A ∧ R.piPot A + 6 + q R S r ≤ R.piPot S := by
  have sub' : U ⊆ S.erase r := fun i hi => mem_erase.mpr
    ⟨fun e => rn (e ▸ hi),sub hi⟩
  let p := chargeAfter R (q R S) r {u}
  have le (i) : p i ≤ q R (S.erase r) i := by
    rw [qErase R hr]
    unfold p chargeAfter
    split_ifs <;> first | omega | tauto
  have small (i) (hi : i ∈ S.erase r) (hn : i ∉ U) : p i ≤ 9 := by
    have := out i (mem_erase.mp hi).2 hn (mem_erase.mp hi).1
    unfold p chargeAfter
    split <;> omega
  have hf := markOne R (E := {u}) (initial R (card_pos.mpr ⟨r,hr⟩) cap) cap (by
    intro i hi
    by_cases eq : i = r
    · subst i; simpa [chargeAfter] using cap r hr
    by_cases inn : i ∈ U
    · exact (le i).trans (capUnit R sub' cu nbr inn)
    exact (small i (mem_erase.mpr ⟨eq,hi⟩) inn).trans (by decide))
    hr (by simp) (by simp) (by simpa using And.intro ur.symm lt)
  obtain ⟨A,ha,us,h⟩ := release R hl cu sub' (Subset.refl _) hf (fun i _ => le i)
    small hu (by simp [qErase R hr,chargeAfter,ur.symm])
  rw [erasePot R S r hr] at h
  exact ⟨A,ha,us,by omega⟩

private lemma pairTest {U S : Finset R.FVert} (b : Block R U S)
    {u r s : R.FVert} (hu : u ∈ U) (hr : r ∈ side R S U u) (ht : s ∈ side R S U u)
    (ne : r ≠ s) (na : ¬R.F.Adj r s) (le : q R S r + q R S s ≤ 10 + q R S u) :
    ∃ A ⊆ S \ {r,s}, U ⊆ A ∧ R.piPot A + q R S r + q R S s ≤ R.piPot S := by
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨ht,ut⟩ := mem_filter.mp ht
  obtain ⟨hr,rn⟩ := mem_sdiff.mp hr
  obtain ⟨ht,tn⟩ := mem_sdiff.mp ht
  have hsub : ({r,s} : Finset R.FVert) ⊆ S := insert_subset hr (singleton_subset_iff.mpr ht)
  have sub := avoid R b.sub rn tn
  have sm (i) (hi : i ∈ S \ {r,s}) (hn : i ∉ U) : q R (S \ {r,s}) i ≤ 9 := by
    have := b.off i (mem_sdiff.mp hi).1 hn
    rw [qdiff R hsub,twoDeg _ ne]
    split_ifs <;> omega
  have hf := markPair R (card_pos.mpr ⟨r,hr⟩) (Block.cap R b) (b.sub hu) hr ht
    (b.unit _ hu) ur ut ne na le (by
      intro i hi
      by_cases h : i ∈ U
      · exact capUnit R sub b.unit b.nbr h
      exact (sm _ (mem_erase.mp hi).2 h).trans (by decide))
  obtain ⟨A,ha,us,h⟩ := release R b.link b.unit sub (erase_subset _ _) hf
    (fun _ _ => le_rfl) (fun i hi => sm _ (mem_erase.mp hi).2) hu (by simp)
  have hd := delta R hsub
  simp [ne] at hd
  exact ⟨A,ha,us,by omega⟩

open MvPolynomial

set_option maxHeartbeats 6000000 in
private lemma fanRow2 {A : Type*} (a b c d : A)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) :
    ∃ t : A →₀ ℕ, ( (X a - X c) * (X a - X d) * (X b - X c) * (X b - X d) * (X c - X d) : MvPolynomial A ℚ).coeff t ≠ 0 ∧ 1 ≤ t a ∧ 1 ≤ t b ∧ 2 ≤ t c ∧ 1 ≤ t d := by
  classical
  have eq (m n : A →₀ ℕ) : m = n ↔ m a = n a ∧ m b = n b ∧ m c = n c ∧ m d = n d := by
    constructor
    · rintro rfl; simp
    · rintro ⟨ha,hb,hc,hd⟩
      ext i
      rcases all i with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 2 + Finsupp.single d 1,?_,by simp [ab,ab.symm,ac,ac.symm,ad,ad.symm,bc,bc.symm,bd,bd.symm,cd,cd.symm]⟩
  simp only [mul_sub,sub_mul,X,monomial_mul_monomial,
    AddMonoidAlgebra.coeff_sub_apply,coeff_monomial]
  norm_num [eq,Finsupp.single_apply,ab,ab.symm,ac,ac.symm,ad,ad.symm,bc,bc.symm,bd,bd.symm,cd,cd.symm]

set_option maxHeartbeats 2400000 in
private lemma fanPay2 {A : Type*} [Fintype A] (G : SimpleGraph A) (a b c d : A)
    (ab : a ≠ b) (abn : ¬G.Adj a b)
    (ac : G.Adj a c) (ad : G.Adj a d) (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) (all : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (ω : EdgeOrientation G) :
    ∃ t : A →₀ ℕ, (graphPolynomial G ω).coeff t ≠ 0 ∧ 1 ≤ t a ∧ 1 ≤ t b ∧ 2 ≤ t c ∧ 1 ≤ t d := by
  classical
  let p (e : G.edgeSet) : MvPolynomial A ℚ :=
    X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  have sign (x y : A) (h : G.Adj x y) : ∃ z : ℚ, z ≠ 0 ∧
      p ⟨s(x,y),h⟩ = C z * (X x - X y) := by
    have he : s((ω.chooseDart ⟨s(x,y),h⟩).fst,(ω.chooseDart ⟨s(x,y),h⟩).snd) = s(x,y) :=
      ω.edge_eq _
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨1,one_ne_zero,by simp [p,h₁,h₂]⟩
    · exact ⟨-1,by simp,by simp [p,h₁,h₂]⟩
  have sub (x y : G.edgeSet) : x = y ↔ x.val = y.val := Subtype.ext_iff
  have he : (univ : Finset G.edgeSet) =
      {⟨s(a,c),ac⟩,⟨s(a,d),ad⟩,⟨s(b,c),bc⟩,⟨s(b,d),bd⟩,⟨s(c,d),cd⟩} := by
    ext i
    obtain ⟨i,hi⟩ := i
    induction i using Sym2.ind with
    | _ x y =>
      have hh : G.Adj x y := hi
      have hne := hh.ne
      simp only [mem_univ,true_iff,mem_insert,mem_singleton,sub,Sym2.eq_iff]
      have := all x
      have := all y
      grind [Adj.symm]
  obtain ⟨z0,h0,e0⟩ := sign a c ac
  obtain ⟨z1,h1,e1⟩ := sign a d ad
  obtain ⟨z2,h2,e2⟩ := sign b c bc
  obtain ⟨z3,h3,e3⟩ := sign b d bd
  obtain ⟨z4,h4,e4⟩ := sign c d cd
  obtain ⟨t,hn,ht⟩ := fanRow2 a b c d ab ac.ne ad.ne bc.ne bd.ne cd.ne all
  refine ⟨t,?_,ht⟩
  change (∏ e, p e).coeff t ≠ 0
  rw [he,prod_insert,prod_insert,prod_insert,prod_insert,prod_singleton,e0,e1,e2,e3,e4]
  · have hm ( y0 y1 y2 y3 y4 : MvPolynomial A ℚ) : C z0 * y0 * (C z1 * y1 * (C z2 * y2 * (C z3 * y3 * (C z4 * y4)))) =
        C (z0*z1*z2*z3*z4) * (y0*y1*y2*y3*y4) := by
      simp only [map_mul]
      ac_rfl
    rw [hm,coeff_C_mul]
    exact mul_ne_zero (by simp [h0,h1,h2,h3,h4]) hn
  all_goals simp [sub,ab,ac.ne,ac.ne.symm,ad.ne,bc.ne,bc.ne.symm,bd.ne,bd.ne.symm,cd.ne,cd.ne.symm]

private lemma fan2 (a b c d : R.FVert)
    (ab : a ≠ b) (abn : ¬R.F.Adj a b)
    (ac : R.F.Adj a c) (ad : R.F.Adj a d) (bc : R.F.Adj b c) (bd : R.F.Adj b d) (cd : R.F.Adj c d)
    (ua : R.IsCUnit a) (ub : R.IsCUnit b) (ud : R.IsCUnit d) :
    3 ≤ R.cDemand c := by
  by_contra! h
  let U : Finset R.FVert := {a,b,c,d}
  let ia : U := ⟨a,by simp [U]⟩
  let ib : U := ⟨b,by simp [U]⟩
  let ic : U := ⟨c,by simp [U]⟩
  let id : U := ⟨d,by simp [U]⟩
  apply R.nonpaying U
  refine ⟨⟨a,ia.property⟩,fun ω => ?_⟩
  have all (i : U) : i = ia ∨ i = ib ∨ i = ic ∨ i = id := by
    have hi := i.property
    simp only [U,mem_insert,mem_singleton] at hi
    exact hi.imp Subtype.ext (fun h => h.imp Subtype.ext (fun k => k.imp Subtype.ext Subtype.ext))
  obtain ⟨t,hn,ta,tb,tc,td⟩ := fanPay2 (R.F.induce (U : Set R.FVert))
    ia ib ic id (fun h => ab (congrArg Subtype.val h)) abn ac ad bc bd cd all ω
  refine ⟨t,hn,fun i => ?_⟩
  change R.cDemand i.val ≤ _
  change R.cDemand a = 1 at ua
  change R.cDemand b = 1 at ub
  change R.cDemand d = 1 at ud
  
  rcases all i with rfl|rfl|rfl|rfl <;> simp only [ia,ib,ic,id] at * <;> omega


set_option maxHeartbeats 6000000 in
private lemma fanRow3 {A : Type*} (a b e c d : A)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (ec : e ≠ c) (ed : e ≠ d) (cd : c ≠ d)
    (all : ∀ i, i = a ∨ i = b ∨ i = e ∨ i = c ∨ i = d) :
    ∃ t : A →₀ ℕ, ( (X a - X c) * (X a - X d) * (X b - X c) * (X b - X d) * (X e - X c) * (X e - X d) * (X c - X d) : MvPolynomial A ℚ).coeff t ≠ 0 ∧ 1 ≤ t a ∧ 1 ≤ t b ∧ 1 ≤ t e ∧ 3 ≤ t c ∧ 1 ≤ t d := by
  classical
  have eq (m n : A →₀ ℕ) : m = n ↔ m a = n a ∧ m b = n b ∧ m e = n e ∧ m c = n c ∧ m d = n d := by
    constructor
    · rintro rfl; simp
    · rintro ⟨ha,hb,he,hc,hd⟩
      ext i
      rcases all i with rfl|rfl|rfl|rfl|rfl <;> assumption
  refine ⟨Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single e 1 + Finsupp.single c 3 + Finsupp.single d 1,?_,by simp [ab,ab.symm,ae,ae.symm,be,be.symm,ac,ac.symm,ad,ad.symm,bc,bc.symm,bd,bd.symm,ec,ec.symm,ed,ed.symm,cd,cd.symm]⟩
  simp only [mul_sub,sub_mul,X,monomial_mul_monomial,
    AddMonoidAlgebra.coeff_sub_apply,coeff_monomial]
  norm_num [eq,Finsupp.single_apply,ab,ab.symm,ae,ae.symm,be,be.symm,ac,ac.symm,ad,ad.symm,bc,bc.symm,bd,bd.symm,ec,ec.symm,ed,ed.symm,cd,cd.symm]

set_option maxHeartbeats 2400000 in
private lemma fanPay3 {A : Type*} [Fintype A] (G : SimpleGraph A) (a b e c d : A)
    (ab : a ≠ b) (abn : ¬G.Adj a b) (ae : a ≠ e) (aen : ¬G.Adj a e) (be : b ≠ e) (ben : ¬G.Adj b e)
    (ac : G.Adj a c) (ad : G.Adj a d) (bc : G.Adj b c) (bd : G.Adj b d) (ec : G.Adj e c) (ed : G.Adj e d) (cd : G.Adj c d) (all : ∀ i, i = a ∨ i = b ∨ i = e ∨ i = c ∨ i = d)
    (ω : EdgeOrientation G) :
    ∃ t : A →₀ ℕ, (graphPolynomial G ω).coeff t ≠ 0 ∧ 1 ≤ t a ∧ 1 ≤ t b ∧ 1 ≤ t e ∧ 3 ≤ t c ∧ 1 ≤ t d := by
  classical
  let p (e : G.edgeSet) : MvPolynomial A ℚ :=
    X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  have sign (x y : A) (h : G.Adj x y) : ∃ z : ℚ, z ≠ 0 ∧
      p ⟨s(x,y),h⟩ = C z * (X x - X y) := by
    have he : s((ω.chooseDart ⟨s(x,y),h⟩).fst,(ω.chooseDart ⟨s(x,y),h⟩).snd) = s(x,y) :=
      ω.edge_eq _
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨1,one_ne_zero,by simp [p,h₁,h₂]⟩
    · exact ⟨-1,by simp,by simp [p,h₁,h₂]⟩
  have sub (x y : G.edgeSet) : x = y ↔ x.val = y.val := Subtype.ext_iff
  have he : (univ : Finset G.edgeSet) =
      {⟨s(a,c),ac⟩,⟨s(a,d),ad⟩,⟨s(b,c),bc⟩,⟨s(b,d),bd⟩,⟨s(e,c),ec⟩,⟨s(e,d),ed⟩,⟨s(c,d),cd⟩} := by
    ext i
    obtain ⟨i,hi⟩ := i
    induction i using Sym2.ind with
    | _ x y =>
      have hh : G.Adj x y := hi
      have hne := hh.ne
      simp only [mem_univ,true_iff,mem_insert,mem_singleton,sub,Sym2.eq_iff]
      have := all x
      have := all y
      grind [Adj.symm]
  obtain ⟨z0,h0,e0⟩ := sign a c ac
  obtain ⟨z1,h1,e1⟩ := sign a d ad
  obtain ⟨z2,h2,e2⟩ := sign b c bc
  obtain ⟨z3,h3,e3⟩ := sign b d bd
  obtain ⟨z4,h4,e4⟩ := sign e c ec
  obtain ⟨z5,h5,e5⟩ := sign e d ed
  obtain ⟨z6,h6,e6⟩ := sign c d cd
  obtain ⟨t,hn,ht⟩ := fanRow3 a b e c d ab ae be ac.ne ad.ne bc.ne bd.ne ec.ne ed.ne cd.ne all
  refine ⟨t,?_,ht⟩
  change (∏ e, p e).coeff t ≠ 0
  rw [he,prod_insert,prod_insert,prod_insert,prod_insert,prod_insert,prod_insert,prod_singleton,e0,e1,e2,e3,e4,e5,e6]
  · have hm ( y0 y1 y2 y3 y4 y5 y6 : MvPolynomial A ℚ) : C z0 * y0 * (C z1 * y1 * (C z2 * y2 * (C z3 * y3 * (C z4 * y4 * (C z5 * y5 * (C z6 * y6)))))) =
        C (z0*z1*z2*z3*z4*z5*z6) * (y0*y1*y2*y3*y4*y5*y6) := by
      simp only [map_mul]
      ac_rfl
    rw [hm,coeff_C_mul]
    exact mul_ne_zero (by simp [h0,h1,h2,h3,h4,h5,h6]) hn
  all_goals simp [sub,ab,ae,be,ac.ne,ac.ne.symm,ad.ne,bc.ne,bc.ne.symm,bd.ne,bd.ne.symm,ec.ne,ec.ne.symm,ed.ne,ed.ne.symm,cd.ne,cd.ne.symm]

private lemma fan3 (a b e c d : R.FVert)
    (ab : a ≠ b) (abn : ¬R.F.Adj a b) (ae : a ≠ e) (aen : ¬R.F.Adj a e) (be : b ≠ e) (ben : ¬R.F.Adj b e)
    (ac : R.F.Adj a c) (ad : R.F.Adj a d) (bc : R.F.Adj b c) (bd : R.F.Adj b d) (ec : R.F.Adj e c) (ed : R.F.Adj e d) (cd : R.F.Adj c d)
    (ua : R.IsCUnit a) (ub : R.IsCUnit b) (ue : R.IsCUnit e) (ud : R.IsCUnit d) :
    4 ≤ R.cDemand c := by
  by_contra! h
  let U : Finset R.FVert := {a,b,e,c,d}
  let ia : U := ⟨a,by simp [U]⟩
  let ib : U := ⟨b,by simp [U]⟩
  let ie : U := ⟨e,by simp [U]⟩
  let ic : U := ⟨c,by simp [U]⟩
  let id : U := ⟨d,by simp [U]⟩
  apply R.nonpaying U
  refine ⟨⟨a,ia.property⟩,fun ω => ?_⟩
  have all (i : U) : i = ia ∨ i = ib ∨ i = ie ∨ i = ic ∨ i = id := by
    have hi := i.property
    simp only [U,mem_insert,mem_singleton] at hi
    exact hi.imp Subtype.ext (fun h => h.imp Subtype.ext (fun k => k.imp Subtype.ext (fun l => l.imp Subtype.ext Subtype.ext)))
  obtain ⟨t,hn,ta,tb,te,tc,td⟩ := fanPay3 (R.F.induce (U : Set R.FVert))
    ia ib ie ic id (fun h => ab (congrArg Subtype.val h)) abn (fun h => ae (congrArg Subtype.val h)) aen (fun h => be (congrArg Subtype.val h)) ben ac ad bc bd ec ed cd all ω
  refine ⟨t,hn,fun i => ?_⟩
  change R.cDemand i.val ≤ _
  change R.cDemand a = 1 at ua
  change R.cDemand b = 1 at ub
  change R.cDemand e = 1 at ue
  change R.cDemand d = 1 at ud
  
  rcases all i with rfl|rfl|rfl|rfl|rfl <;> simp only [ia,ib,ie,ic,id] at * <;> omega


private structure Small (U S : Finset R.FVert) : Prop where
  sub : U ⊆ S
  lt : U.card < S.card
  top : R.piPot S ≤ R.piPot U + 1
  min : ∀ T ⊆ S, U ⊆ T → U.card < T.card → T.card < S.card → R.piPot S < R.piPot T

private lemma chooseSmall {U W : Finset R.FVert} (h : U ⊆ W) (l : U.card < W.card)
    (hp : R.piPot W ≤ R.piPot U + 1) :
    ∃ S ⊆ W, Small R U S ∧ R.piPot S ≤ R.piPot W := by
  let P (S : Finset R.FVert) := U ⊆ S ∧ U.card < S.card ∧ R.piPot S ≤ R.piPot W
  obtain ⟨S,hs,hm⟩ := (W.powerset.filter P).exists_min_image Finset.card
    ⟨W,mem_filter.mpr ⟨mem_powerset_self _,h,l,le_rfl⟩⟩
  obtain ⟨hw,hu,lt,le⟩ := mem_filter.mp hs
  have sw := mem_powerset.mp hw
  exact ⟨S,sw,⟨hu,lt,le.trans hp,fun T ht ut a b => lt_of_not_ge fun hn =>
    b.not_ge (hm T (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans sw),ut,a,hn.trans le⟩))⟩,le⟩

private lemma Small.off {U S : Finset R.FVert} (h : Small R U S)
    {i} (hi : i ∈ S) (hn : i ∉ U) :
    q R S i ≤ 7 ∧ (U.card + 1 < S.card → q R S i ≤ 5) := by
  have sub : U ⊆ S.erase i := fun j hj => mem_erase.mpr ⟨fun e => hn (e ▸ hj),h.sub hj⟩
  have hc := card_erase_of_mem hi
  have he := erasePot R S i hi
  have hl := h.lt
  by_cases lt : U.card + 1 < S.card
  · have := h.min _ (erase_subset _ _) sub (by omega) (by omega)
    omega
  rw [← eq_of_subset_of_card_le sub (by omega)] at he
  have := h.top
  omega

private lemma Small.floor {U S A : Finset R.FVert} (h : Small R U S)
    (ha : A ⊆ S) (ua : U ⊆ A) (l : A.card < S.card) : R.piPot S ≤ R.piPot A + 1 := by
  by_cases lt : U.card < A.card
  · have := h.min _ ha ua lt l
    omega
  rw [← eq_of_subset_of_card_le ua (by omega)]
  exact h.top

private lemma Small.cap {U S : Finset R.FVert} (h : Small R U S)
    (cu : ∀ i ∈ U, R.IsCUnit i) (nbr : ∀ i ∈ U, ∃ j ∈ U, R.F.Adj i j) :
    ∀ i ∈ S, q R S i ≤ 10 := by
  intro i hi
  by_cases hn : i ∈ U
  · exact capUnit R h.sub cu nbr hn
  exact (Small.off R h hi hn).1.trans (by decide)

private lemma outside {U S : Finset R.FVert} (h : Small R U S)
    (hl : Linked R U) (cu : ∀ i ∈ U, R.IsCUnit i)
    (nbr : ∀ i ∈ U, ∃ j ∈ U, R.F.Adj i j)
    {u} (hu : u ∈ U) (pos : 0 < q R S u) :
    let K := insert u (side R S U u)
    K ⊆ S ∧ R.F.IsClique (K : Set R.FVert) ∧ (∀ i ∈ K, q R S u ≤ q R S i) ∧
    K.card + degIn R.F U u + q R S u = 12 ∧ U.erase u ⊆ S \ K := by
  intro K
  have ge (i) (hi : i ∈ side R S U u) : q R S u ≤ q R S i := by
    obtain ⟨hi,ui⟩ := mem_filter.mp hi
    obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
    by_contra! lt
    obtain ⟨A,ha,ua,hp⟩ := singleTest R h.sub hl cu nbr (Small.cap R h cu nbr)
      hu hi ni (fun j hj jn _ => (Small.off R h hj jn).1.trans (by decide)) ui lt
    have := Small.floor R h (ha.trans (erase_subset _ _)) ua
      (lt_of_le_of_lt (card_le_card ha) (card_erase_lt_of_mem hi))
    omega
  have cl : R.F.IsClique (side R S U u : Set R.FVert) := by
    intro r hr s hs ne
    by_contra na
    have rr := mem_sdiff.mp (mem_filter.mp hr).1
    have ss := mem_sdiff.mp (mem_filter.mp hs).1
    have sub := avoid R h.sub rr.2 ss.2
    have lt := card_le_card sub
    rw [card_sdiff_of_subset (insert_subset rr.1 (singleton_subset_iff.mpr ss.1)),
      card_pair ne] at lt
    have hc := card_le_card (insert_subset rr.1 (singleton_subset_iff.mpr ss.1))
    rw [card_pair ne] at hc
    have l : U.card + 1 < S.card := by have := h.lt; omega
    have five i hi ni := (Small.off R h (i := i) hi ni).2 l
    have b : Block R U S := ⟨h.sub,hl,cu,nbr,fun i hi ni => (five i hi ni).trans (by decide)⟩
    obtain ⟨A,ha,ua,hp⟩ := pairTest R b hu hr hs ne na
      (by have := five _ rr.1 rr.2; have := five _ ss.1 ss.2; omega)
    have := Small.floor R h (ha.trans sdiff_subset) ua (card_lt_card
      ⟨ha.trans sdiff_subset,fun e => (mem_sdiff.mp (ha (e rr.1))).2 (mem_insert_self ..)⟩)
    have := ge _ hr
    have := ge _ hs
    omega
  refine ⟨insert_subset (h.sub hu) (fun i hi => (mem_sdiff.mp (mem_filter.mp hi).1).1),
    ?_,?_,?_,?_⟩
  · intro i hi j hj ne
    rcases mem_insert.mp hi with a|a <;> rcases mem_insert.mp hj with b|b
    · exact (ne (a.trans b.symm)).elim
    · subst i; exact (mem_filter.mp b).2
    · subst j; exact (mem_filter.mp a).2.symm
    · exact cl a b ne
  · intro i hi
    rcases mem_insert.mp hi with a|a
    · rw [a]
    exact ge _ a
  · unfold K
    rw [card_insert_of_notMem (fun h => (mem_filter.mp h).2.ne rfl)]
    have := sideSize R h.sub (cu _ hu)
    omega
  · intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    refine mem_sdiff.mpr ⟨h.sub hi,fun hn => ?_⟩
    exact (mem_sdiff.mp (mem_filter.mp ((mem_insert.mp hn).resolve_left ne)).1).2 hi

private structure Star (z : R.FVert) (L : Finset R.FVert) : Prop where
  center : R.IsCUnit z
  unit : ∀ i ∈ L, R.IsCUnit i
  adj : ∀ i ∈ L, R.F.Adj z i
  ind : ∀ i ∈ L, ∀ j ∈ L, ¬ R.F.Adj i j

private lemma Star.out {z L} (h : Star R z L) : z ∉ L := fun hz => (h.adj z hz).ne rfl

private lemma Star.degLeaf {z L} (h : Star R z L) {i} (hi : i ∈ L) :
    degIn R.F (insert z L) i = 1 := by
  rw [degIn_card,filter_insert,ite_eq_left (h.adj _ hi).symm,
    filter_eq_empty_iff.mpr (h.ind _ hi)]
  simp

private lemma Star.degCenter {z L} (h : Star R z L) : degIn R.F (insert z L) z = L.card := by
  rw [degIn_card,filter_insert,ite_eq_right (by simp),filter_true_of_mem h.adj]

private lemma Star.erase {z L} (h : Star R z L) (i) : Star R z (L.erase i) :=
  ⟨h.center,fun _ hi => h.unit _ (mem_erase.mp hi).2,fun _ hi => h.adj _ (mem_erase.mp hi).2,
   fun _ hi _ hj => h.ind _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2⟩

private lemma Star.props {z L} (h : Star R z L) (ne : L.Nonempty) :
    Linked R (insert z L) ∧ (∀ i ∈ insert z L, R.IsCUnit i) ∧
    (∀ i ∈ insert z L, ∃ j ∈ insert z L, R.F.Adj i j) := by
  refine ⟨?_,?_,?_⟩
  · intro B i hi ib hc
    have zb : z ∈ B := by
      rcases mem_insert.mp hi with rfl|hi
      · exact ib
      exact hc i (mem_insert_of_mem hi) ib z (mem_insert_self ..) (h.adj _ hi).symm
    exact insert_subset zb (fun j hj =>
      hc z (mem_insert_self ..) zb j (mem_insert_of_mem hj) (h.adj _ hj))
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact h.center
    exact h.unit _ hi
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · obtain ⟨j,hj⟩ := ne
      exact ⟨j,mem_insert_of_mem hj,h.adj _ hj⟩
    exact ⟨z,mem_insert_self ..,(h.adj _ hi).symm⟩

private lemma Star.pot {z L} (h : Star R z L) :
    R.piPot (insert z L) = 5 + 4 * (L.card : ℤ) := by
  have hn := Star.out R h
  have hs := sum_degIn R.F (insert z L)
  rw [sum_insert hn,Star.degCenter R h,sum_congr rfl (g := fun _ => 1)
    (fun i hi => Star.degLeaf R h hi),sum_const,smul_eq_mul] at hs
  unfold ProperChargedRestriction.piPot
  rw [card_insert_of_notMem hn,sum_insert hn,show R.cDemand z = 1 from h.center,
    sum_congr rfl (g := fun _ => (1 : ℤ)) (fun i hi => h.unit i hi),sum_const,nsmul_eq_mul]
  omega


private lemma qMono {S T : Finset R.FVert} (h : T ⊆ S) (i) : q R S i ≤ q R T i := by
  have := mono R h i
  have := qeq R T i
  have := qeq R S i
  omega

private lemma strictContact {S T : Finset R.FVert} (h : T ⊆ S) {i j} (hi : i ∈ S)
    (hn : i ∉ T) (e : R.F.Adj i j) : q R S j < q R T j := by
  have h' : T ⊆ S.erase i := fun k hk => mem_erase.mpr ⟨fun eq => hn (eq ▸ hk),h hk⟩
  have := qMono R h' j
  rw [qErase R hi,ite_eq_left e] at this
  omega

private lemma leafSize {S K : Finset R.FVert} {g : ℕ}
    (sub : K ⊆ S) (cl : R.F.IsClique (K : Set R.FVert))
    (le : ∀ i ∈ K, g ≤ q R S i) (card : K.card + g = 11) (ng : g ≤ 10) :
    R.piPot (S \ K) + 4 ≤ R.piPot S ∧
      (R.piPot S ≤ R.piPot (S \ K) + 5 → g ≤ 7 → g = 3) := by
  have hb := cliqueBound R K cl
  have he := heavy R sub cl le
  have hmin : 1 ≤ K.card := by omega
  interval_cases K.card <;> norm_num [Nat.choose] at he <;> omega

private lemma starDemand {z L} (h : Star R z L)
    (num : L.card = 2 ∨ L.card = 3)
    {s} (sz : R.F.Adj s z) (sl : ∀ i ∈ L, R.F.Adj i s) :
    (L.card : ℤ) + 1 ≤ R.cDemand s := by
  rcases num with ht|ht
  · rw [ht]
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp ht
    have ha : a ∈ ({a,b} : Finset R.FVert) := by simp
    have hb : b ∈ ({a,b} : Finset R.FVert) := by simp
    exact fan2 R a b s z ne (h.ind _ ha _ hb) (sl _ ha) (h.adj _ ha).symm
      (sl _ hb) (h.adj _ hb).symm sz (h.unit _ ha) (h.unit _ hb) h.center
  rw [ht]
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp ht
  have ha : a ∈ ({a,b,c} : Finset R.FVert) := by simp
  have hb : b ∈ ({a,b,c} : Finset R.FVert) := by simp
  have hc : c ∈ ({a,b,c} : Finset R.FVert) := by simp
  exact fan3 R a b c s z ab (h.ind _ ha _ hb) ac (h.ind _ ha _ hc) bc (h.ind _ hb _ hc)
    (sl _ ha) (h.adj _ ha).symm (sl _ hb) (h.adj _ hb).symm (sl _ hc) (h.adj _ hc).symm
    sz (h.unit _ ha) (h.unit _ hb) (h.unit _ hc) h.center

private lemma starStep {z L S} (h : Star R z L)
    (num : L.card = 2 ∨ L.card = 3) (m : Small R (insert z L) S)
    (prev : ∀ i ∈ L, ∀ W : Finset R.FVert, insert z (L.erase i) ⊆ W →
      i ∉ W → L.card < W.card → R.piPot W ≤ 2 + 4 * L.card → q R W z = 0) :
    ∀ i ∈ insert z L, q R S i = 0 := by
  let U := insert z L
  have hu : U.card = L.card + 1 := card_insert_of_notMem (Star.out R h)
  have sub : U ⊆ S := m.sub
  have top := m.top
  rw [Star.pot R h] at top
  have lt : U.card < S.card := m.lt
  obtain ⟨hl,cu,nbr⟩ := Star.props R h (card_pos.mp (by omega))
  have cap := Small.cap R m cu nbr
  have zm : z ∈ U := mem_insert_self ..
  have base (i) (hi : i ∈ L) (W : Finset R.FVert) (ws : W ⊆ S)
      (uw : U.erase i ⊆ W) (ni : i ∉ W) :
      1 + 4 * (L.card : ℤ) ≤ R.piPot W ∧
      (R.piPot W ≤ 2 + 4 * L.card → W = U.erase i) := by
    have ei : U.erase i = insert z (L.erase i) := erase_insert_of_ne (h.adj _ hi).ne
    have ci : (U.erase i).card = L.card := by rw [card_erase_of_mem (mem_insert_of_mem hi),hu]; omega
    have eq (hh : R.piPot W ≤ 2 + 4 * L.card) : W = U.erase i := by
      apply Eq.symm
      apply eq_of_subset_of_card_le uw
      by_contra! bad
      have ze := prev i hi W (ei ▸ uw) ni (by omega) hh
      have := strictContact R ws (sub (mem_insert_of_mem hi)) ni (h.adj _ hi).symm
      omega
    refine ⟨?_,eq⟩
    by_contra! bad
    rw [eq (by omega),ei,Star.pot R (Star.erase R h i),card_erase_of_mem hi] at bad
    omega
  have cmp (i) (hi : i ∈ L) : q R S z ≤ q R S i := by
    by_contra! bad
    have e := h.adj _ hi
    have ei : U.erase i = insert z (L.erase i) := erase_insert_of_ne e.ne
    have ci : (L.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
    obtain ⟨ll,uu,nn⟩ := Star.props R (Star.erase R h i) ci
    rw [← ei] at ll uu nn
    have im : i ∈ U := mem_insert_of_mem hi
    obtain ⟨A,ha,ua,hp⟩ := singleTest R ((erase_subset i U).trans sub) ll uu nn cap
      (mem_erase.mpr ⟨e.ne,zm⟩) (sub im) (notMem_erase _ _) (by
        intro j hj jn ne
        exact (Small.off R m hj (fun h => jn (mem_erase.mpr ⟨ne,h⟩))).1.trans (by decide)) e bad
    have := (base i hi A (ha.trans (erase_subset _ _)) ua (fun h => (mem_erase.mp (ha h)).1 rfl)).1
    omega
  have leaf (i) (hi : i ∈ L) (pos : 0 < q R S i) :
      q R S i = 3 ∧ (S \ U).card = 7 ∧ (∀ j ∈ S \ U, R.F.Adj i j) ∧
      ∀ j ∈ S \ U, 3 ≤ q R S j ∧
        ∀ k ∈ S \ U, k ≠ j → q R S j + q R S k ≤ 7 := by
    let K := insert i (side R S U i)
    have im : i ∈ U := mem_insert_of_mem hi
    obtain ⟨ks,cl,le,hk,rem⟩ := outside R m hl cu nbr im pos
    change K ⊆ S at ks
    change R.F.IsClique (K : Set R.FVert) at cl
    rw [Star.degLeaf R h hi] at hk
    have eq : K.card + q R S i = 11 := by change K.card + 1 + _ = _ at hk; omega
    have lo := leafSize R ks cl le eq (cap i (sub im))
    have bb := base i hi (S \ K) sdiff_subset rem (fun h => (mem_sdiff.mp h).2 (mem_insert_self ..))
    have ek : S \ K = U.erase i := bb.2 (by have := lo.1; omega)
    have mem (j) (hj : j ∈ S \ U) : j ∈ K := by
      by_contra bad
      have hh : j ∈ S \ K := mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,bad⟩
      rw [ek] at hh
      exact (mem_sdiff.mp hj).2 (mem_erase.mp hh).2
    have cs := card_sdiff_of_subset sub
    have ck := card_sdiff_of_subset ks
    rw [ek,card_erase_of_mem im] at ck
    have ex : 0 < (S \ U).card := by omega
    obtain ⟨j,hj⟩ := card_pos.mp ex
    have g := lo.2 (by omega) ((le _ (mem j hj)).trans (Small.off R m
      (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2).1)
    have kb := card_le_card ks
    have k8 : K.card = 8 := by omega
    refine ⟨g,by omega,fun j hj => cl (mem_insert_self ..) (mem j hj)
      (fun e => (mem_sdiff.mp hj).2 (e ▸ im)),?_⟩
    intro j hj
    refine ⟨g ▸ le _ (mem _ hj),?_⟩
    intro k hk ne
    have sub2 : ({k,j} : Finset R.FVert) ⊆ K :=
      insert_subset (mem k hk) (singleton_subset_iff.mpr (mem j hj))
    have hs := sum_le_sum (s := K \ {k,j}) (f := fun _ => 3) (g := q R S)
      (fun v hv => g ▸ le _ (mem_sdiff.mp hv).1)
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub2,k8,card_pair ne] at hs
    have hd := delta R ks
    rw [clique_edges _ _ cl,← Nat.cast_sum,← sum_sdiff sub2,sum_insert (by simp [ne]),
      sum_singleton,k8,show Nat.choose 8 2 = 28 by decide] at hd
    omega
  have zero (i) (hi : i ∈ L) : q R S i = 0 := by
    by_contra! bad
    obtain ⟨g,seven,_,le⟩ := leaf i hi (by omega)
    have all (k) (hk : k ∈ L) : ∀ j ∈ S \ U, R.F.Adj k j := by
      have hc := sideSize R sub (h.unit _ hk)
      rw [Star.degLeaf R h hk] at hc
      have hb : (side R S U k).card ≤ 7 := (card_le_card (filter_subset _ _)).trans_eq seven
      exact (leaf k hk (by omega)).2.2.1
    have hz := cmp i hi
    have hc := sideSize R sub h.center
    rw [Star.degCenter R h] at hc
    obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp (show 1 < (side R S U z).card by omega)
    have big (s) (hs : s ∈ side R S U z) : 4 ≤ q R S s := by
      obtain ⟨sm,sz⟩ := mem_filter.mp hs
      have := starDemand R h num sz.symm (fun i hi => all i hi s sm)
      have := qeq R S s
      have := card_le_card (show S.filter (R.F.Adj s) ⊆ S.erase s from fun j hj =>
        mem_erase.mpr ⟨(mem_filter.mp hj).2.ne.symm,(mem_filter.mp hj).1⟩)
      rw [← degIn_card,card_erase_of_mem (mem_sdiff.mp sm).1] at this
      rw [card_sdiff_of_subset sub] at seven
      omega
    have := big j hj
    have := big k hk
    have := (le _ (mem_filter.mp hj).1).2 k (mem_filter.mp hk).1 ne.symm
    omega
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < L.card by omega)
    exact Nat.eq_zero_of_le_zero ((cmp _ hj).trans_eq (zero _ hj))
  exact zero i hi


private lemma starZero {z L W} (h : Star R z L) (num : L.card = 2 ∨ L.card = 3)
    (sub : insert z L ⊆ W) (lt : L.card + 1 < W.card)
    (top : R.piPot W ≤ 6 + 4 * L.card) :
    ∀ i ∈ insert z L, q R W i = 0 := by
  have path {Y A} (p : Star R z Y) (n : Y.card = 2) (a : insert z Y ⊆ A)
      (l : 3 < A.card) (t : R.piPot A ≤ 14) : ∀ i ∈ insert z Y, q R A i = 0 := by
    obtain ⟨S,sa,m,_⟩ := chooseSmall R a (by rw [card_insert_of_notMem (Star.out R p),n]; omega)
      (by rw [Star.pot R p,n]; omega)
    have he := starStep R p (.inl n) m (by
      intro i _ B _ _ gt le
      have := floor12 R (U := B) (by omega)
      omega)
    intro i hi
    exact Nat.eq_zero_of_le_zero ((qMono R sa i).trans_eq (he i hi))
  rcases num with n|n
  · exact path h n sub (by omega) (by omega)
  obtain ⟨S,sw,m,_⟩ := chooseSmall R sub (by rw [card_insert_of_notMem (Star.out R h)]; omega)
    (by rw [Star.pot R h]; omega)
  have he := starStep R h (.inr n) m (by
    intro i hi B b _ gt le
    exact path (Star.erase R h i) (by rw [card_erase_of_mem hi,n]) b (by omega) (by omega)
      z (mem_insert_self ..))
  intro i hi
  exact Nat.eq_zero_of_le_zero ((qMono R sw i).trans_eq (he i hi))

private lemma clawZero (hh : R.H ≤ 18) (hn : 5 ≤ R.fVerts.card)
    {z a b c : R.FVert} (nd : [z,a,b,c].Nodup)
    (cz : R.IsCUnit z) (ca : R.IsCUnit a) (cb : R.IsCUnit b) (cc : R.IsCUnit c)
    (za : R.F.Adj z a) (zb : R.F.Adj z b) (zc : R.F.Adj z c)
    (ab : ¬ R.F.Adj a b) (bc : ¬ R.F.Adj b c) (ac : ¬ R.F.Adj a c) :
    R.charge z = 0 ∧ R.charge a = 0 ∧ R.charge b = 0 ∧ R.charge c = 0 := by
  simp at nd
  let L : Finset R.FVert := {a,b,c}
  have n : L.card = 3 := by simp [L,nd.2.1.1,nd.2.1.2,nd.2.2]
  have h : Star R z L := by
    refine ⟨cz,?_,?_,?_⟩
    · simp [L,ca,cb,cc]
    · simp [L,za,zb,zc]
    simp [L,ab,bc,ac,show ¬R.F.Adj b a from fun h => ab h.symm,
      show ¬R.F.Adj c a from fun h => ac h.symm,show ¬R.F.Adj c b from fun h => bc h.symm]
  have ze := starZero R h (.inr n) (subset_univ _) (by rw [size]; omega)
    (by rw [total]; omega)
  simp [L] at ze
  exact ⟨(allNbr R ze.1).1,(allNbr R ze.2.1).1,(allNbr R ze.2.2.1).1,(allNbr R ze.2.2.2).1⟩


private lemma core {T : Finset R.FVert} {p : R.FVert → ℕ}
    (hf : Failed R T p) (hp : ∀ i ∈ T, p i ≤ 9 ∧ p i ≤ q R T i) :
    ∃ W ⊆ T, (∀ i ∈ W, 11 ≤ degIn R.F W i + p i) ∧
      (∃ Z ⊆ W, 12 + 6 * Z.card ≤ inducedEdges R.F Z + ∑ i ∈ Z, p i) ∧
      ∃ (J : ProperChargedRestriction M) (f : W → J.FVert),
        J.fVerts.card = W.card ∧
        J.H = (inducedEdges R.F W : ℤ) + (∑ i ∈ W, (p i : ℤ)) - 6 * W.card ∧
        (∀ i j, J.F.Adj (f i) (f j) ↔ R.F.Adj i.val j.val) ∧
        Function.Injective f ∧ (∀ i, J.charge (f i) = p i.val) ∧
        ∀ i, J.cDemand (f i) = (degIn R.F W i.val : ℤ) + p i.val - 10 := by
  classical
  obtain ⟨W,hw,hmin⟩ := (T.powerset.filter fun U => Failed R U p).exists_min_image
    Finset.card ⟨T,by simp [hf]⟩
  obtain ⟨hs,hfw⟩ := mem_filter.mp hw
  have hwt := mem_powerset.mp hs
  let G := R.F.induce (W : Set R.FVert)
  let e : G ↪g R.F := Embedding.induce _
  let a (i : W) := 10 - p i.val
  have surv (U : Finset W) (hu : U.card < Fintype.card W) :
      GraphCapSurvivesInt (G.induce (U : Set W)) (fun i => (a i.val : ℤ)) := by
    apply survives_of_not_fails
    intro hu'
    have hsub : U.map e.toEmbedding ⊆ W := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.property
    have hh := hmin (U.map e.toEmbedding) (mem_filter.mpr
      ⟨mem_powerset.mpr (hsub.trans hwt),transfer_failure (mapIso e U)
        (fun _ => rfl) (fail_cast hu')⟩)
    rw [card_map] at hh
    rw [Fintype.card_coe] at hu
    omega
  have hh := (reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨hfw,surv⟩
  let g : R.F ↪g M.Y := Embedding.induce _
  let B := W.map g.toEmbedding
  let f : G ≃g M.Y.induce (B : Set M.Vert) := mapIso g W
  let b (i : B) := p (f.symm i).val
  have de (i : W) : deg (M.Y.induce (B : Set M.Vert)) (f i) = degIn R.F W i.val :=
    (Nat.card_congr (f.mapNeighborSet i)).symm.trans (deg_induced R.F W i)
  have be (i : W) : b (f i) = p i.val := by simp [b]
  have dem (i : B) : (deg (M.Y.induce (B : Set M.Vert)) i : ℤ) + b i - 10 =
      (deg G (f.symm i) : ℤ) - a (f.symm i) := by
    have hd : deg G (f.symm i) = deg (M.Y.induce (B : Set M.Vert)) i :=
      (Nat.card_congr (f.symm.mapNeighborSet i)).symm
    rw [hd]
    have := (hp _ (hwt (f.symm i).property)).1
    unfold a b
    omega
  have bc : B.card = W.card := card_map _
  let J : ProperChargedRestriction M := {
    fVerts := B
    proper := by
      rw [bc]
      exact (card_le_univ W).trans_lt ((show Fintype.card R.FVert = R.fVerts.card from
        Fintype.card_coe _).trans_lt R.proper)
    charge := b
    charge_le_ten := fun i => ((hp _ (hwt (f.symm i).2)).1).trans (by decide)
    charge_le_deg_loss := by
      intro j
      obtain ⟨i,rfl⟩ := f.surjective j
      rw [de,be]
      change _ ≤ deg D i.val.val.val
      have := (hp _ (hwt i.property)).2
      have := qeq R T i.val
      have := mono R hwt i.val
      have hl : R.charge i.val + deg R.F i.val ≤ deg D i.val.val.val := R.charge_le_deg_loss _
      unfold ProperChargedRestriction.cDemand at *
      omega
    pos_demands := fun i => (dem i).symm ▸ hh.1 (f.symm i)
    nonpaying := by
      intro A hA
      simp_rw [dem] at hA
      exact hh.2 _ (map_pay (c := fun i => (deg G i : ℤ) - a i) f.symm.toEmbedding hA) }
  have eq (i : W) : J.cDemand (f i) = (degIn R.F W i.val : ℤ) + p i.val - 10 := by
    change (deg (M.Y.induce (B : Set M.Vert)) (f i) : ℤ) + b (f i) - 10 = _
    rw [de,be]
  obtain ⟨A,ha,_,Z,hz,viol⟩ := witness R hfw (fun i hi =>
    ⟨(hp _ (hwt hi)).1,(hp _ (hwt hi)).2.trans (qMono R hwt i)⟩)
  refine ⟨W,hwt,?_,⟨Z,hz.trans ha,viol⟩,J,f,bc,?_,fun _ _ => f.map_rel_iff,f.injective,be,eq⟩
  · intro i hi
    have h : 1 ≤ J.cDemand (f ⟨i,hi⟩) := J.pos_demands _
    rw [eq] at h
    dsimp at h
    omega
  · have he : numEdges J.F = inducedEdges R.F W := map_edges g W
    have sm : (∑ i : J.FVert, (J.charge i : ℤ)) = ∑ i ∈ W, (p i : ℤ) := by
      rw [← sum_attach W (fun i => (p i : ℤ))]
      exact Fintype.sum_equiv f.toEquiv.symm _ _ (fun _ => rfl)
    unfold ProperChargedRestriction.H
    rw [he,sm,show J.fVerts.card = W.card from bc]


private lemma rejectClaw {z L T F} {p : R.FVert → ℕ}
    (l3 : L.card = 3) (zi : ∀ i ∈ L, R.F.Adj z i)
    (ind : ∀ i ∈ L, ∀ j ∈ L, ¬R.F.Adj i j)
    (us : insert z L ⊆ F) (ft : F ⊆ T) (fail : Failed R F p)
    (cap : ∀ i ∈ F, p i ≤ 8 ∧ p i ≤ q R T i)
    (pos : 0 < p z ∨ ∃ i ∈ L, 0 < p i) (dem : ∀ i ∈ insert z L, degIn R.F F i + p i = 11)
    (hi : R.piPot T ≤ 22)
    (lo : ∀ B ⊆ F, R.piPot T + p z ≤ R.piPot (T \ B) + 18 + q R T z) : False := by
  obtain ⟨W,wf,good,⟨Z,zw,bad⟩,J,f,card,H,edges,inj,charge,demand⟩ :=
    core R fail (fun i hi =>
      ⟨(cap _ hi).1.trans (by decide),(cap _ hi).2.trans (qMono R ft i)⟩)
  have le (B) (bf : B ⊆ F) :
      (inducedEdges R.F B : ℤ) + (∑ i ∈ B, (p i : ℤ)) - 6 * B.card ≤
      R.piPot T - R.piPot (T \ B) := by
    have h := delta R (bf.trans ft)
    have := sum_le_sum (s := B) (f := p) (g := q R T) (fun i hi => (cap _ (bf hi)).2)
    rw [← Nat.cast_sum] at h ⊢
    omega
  let U := insert z L
  have zu : z ∈ U := mem_insert_self ..
  have step (i) (iu : i ∈ U) (iw : i ∈ W) : J.cDemand (f ⟨i,iw⟩) = 1 ∧
      ∀ j ∈ U, R.F.Adj i j → j ∈ W := by
    have := dem i iu
    have := good i iw
    have := degIn_sdiff R.F wf i
    constructor
    · rw [demand]; dsimp; omega
    intro j ju ij
    by_contra n
    have := touch R (mem_sdiff.mpr ⟨us ju,n⟩) ij
    omega
  have wz : z ∈ W := by
    by_contra n
    have uw : U ⊆ T \ Z := by
      intro i iu
      refine mem_sdiff.mpr ⟨ft (us iu),fun iz => ?_⟩
      have iw := zw iz
      rcases mem_insert.mp iu with rfl|il
      · contradiction
      exact n ((step i (mem_insert_of_mem il) iw).2 _ zu (zi _ il).symm)
    have h := card_le_card uw
    rw [show U = insert z L from rfl,card_insert_of_notMem (fun hz => (zi _ hz).ne rfl),l3] at h
    have := floor12 R (U := T \ Z) (by omega)
    have hh := le Z (zw.trans wf)
    rw [← Nat.cast_sum] at hh
    omega
  have hJ : J.H ≤ 18 := by
    have h := delta R (wf.trans ft)
    have e := sum_le_sum (s := W.erase z) (f := p) (g := q R T)
      (fun i hi => (cap _ (wf (mem_erase.mp hi).2)).2)
    have ep := add_sum_erase W p wz
    have eq := add_sum_erase W (q R T) wz
    have := lo W wf
    rw [← Nat.cast_sum] at H h
    omega
  have uw : U ⊆ W := insert_subset wz
    (fun i il => (step z zu wz).2 i (mem_insert_of_mem il) (zi _ il))
  have l4 := card_le_card uw
  rw [show U = insert z L from rfl,card_insert_of_notMem (fun hz => (zi _ hz).ne rfl),l3] at l4
  have hsize : 5 ≤ J.fVerts.card := by
    by_contra! small
    have eq := eq_of_subset_of_card_le uw (by
      rw [show U = insert z L from rfl,card_insert_of_notMem (fun hz => (zi _ hz).ne rfl),l3]
      omega)
    obtain ⟨i,il⟩ := card_pos.mp (show 0 < L.card by omega)
    have iw := uw (mem_insert_of_mem il)
    have g := good i iw
    rw [← eq,degIn_card,show U = insert z L from rfl,filter_insert,
      ite_eq_left (zi i il).symm,filter_eq_empty_iff.mpr (ind i il)] at g
    simp at g
    have := (cap i (wf iw)).1
    omega
  let v (i : R.FVert) (hu : i ∈ U) := f ⟨i,uw hu⟩
  have ne {i j} (iu : i ∈ U) (ju : j ∈ U) (h : i ≠ j) : v i iu ≠ v j ju :=
    fun e => h (congrArg Subtype.val (inj e))
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp l3
  have al : a ∈ L := by simp [eq]
  have bl : b ∈ L := by simp [eq]
  have cl : c ∈ L := by simp [eq]
  have au : a ∈ U := mem_insert_of_mem al
  have bu : b ∈ U := mem_insert_of_mem bl
  have cu : c ∈ U := mem_insert_of_mem cl
  have zero := clawZero J hJ hsize (z := v z zu) (a := v a au) (b := v b bu) (c := v c cu)
    (by simp [ne zu au (zi _ al).ne,ne zu bu (zi _ bl).ne,ne zu cu (zi _ cl).ne,
      ne au bu ab,ne au cu ac,ne bu cu bc])
    (step _ zu (uw zu)).1 (step _ au (uw au)).1 (step _ bu (uw bu)).1 (step _ cu (uw cu)).1
    ((edges _ _).mpr (zi _ al)) ((edges _ _).mpr (zi _ bl)) ((edges _ _).mpr (zi _ cl))
    (fun h => ind _ al _ bl ((edges _ _).mp h)) (fun h => ind _ bl _ cl ((edges _ _).mp h))
    (fun h => ind _ al _ cl ((edges _ _).mp h))
  rcases pos with h|⟨j,hj,pj⟩
  · exact h.ne ((charge _).symm.trans zero.1).symm
  simp only [eq,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact pj.ne ((charge _).symm.trans zero.2.1).symm
  · exact pj.ne ((charge _).symm.trans zero.2.2.1).symm
  · exact pj.ne ((charge _).symm.trans zero.2.2.2).symm

private lemma six {S : Finset R.FVert} (n : 4 ≤ S.card) (hh : R.piPot S = 12)
    {i} (hi : i ∈ S) : q R S i ≤ 6 := by
  have h := floor12 R (U := S.erase i) (by rw [card_erase_of_mem hi]; omega)
  rw [erasePot R S i hi] at h
  omega

private lemma positive {z L S} (l3 : L.card = 3) (hs : insert z L ⊆ S)
    (hh : R.piPot S = 12) (cz : R.IsCDouble z) (pos : 0 < q R S z)
    (units : ∀ j ∈ L, R.IsCUnit j) (adj : ∀ j ∈ L, R.F.Adj z j)
    (ind : ∀ i ∈ L, ∀ j ∈ L, ¬R.F.Adj i j)
    {i} (hi : i ∈ S) (ni : i ∉ L) (zi : R.F.Adj z i) : q R S z ≤ q R S i := by
  by_contra! bad
  have n := card_le_card hs
  rw [card_insert_of_notMem (fun h => (adj z h).ne rfl),l3] at n
  let T := S.erase i
  let p := chargeAfter R (q R S) i {z}
  have cap j hj := six R n hh (i := j) hj
  have low (j) (hj : j ∈ S) : p j ≤ 7 := by
    have := cap j hj
    unfold p chargeAfter
    split <;> omega
  have hf := markOne R (E := {z}) (initial R (by omega : 1 ≤ S.card)
    (fun j hj => (cap j hj).trans (by decide))) (fun j hj => (cap j hj).trans (by decide))
    (fun j hj => (low j hj).trans (by decide)) hi (by simp) (by simp)
    (by simpa using And.intro zi.symm (show q R S i < q R S z by omega))
  have hsub : insert z L ⊆ T := fun j hj => mem_erase.mpr
    ⟨fun eq => by subst j; simp [zi.ne.symm,ni] at hj,hs hj⟩
  have ht : R.piPot T ≤ 18 := by unfold T; rw [erasePot R S i hi]; omega
  apply rejectClaw R (p := p) l3 adj ind hsub (Subset.refl T) hf _ _ _ (by omega) _
  · intro j hj
    refine ⟨(low _ (mem_erase.mp hj).2).trans (by decide),?_⟩
    unfold T p chargeAfter
    rw [qErase R hi]
    split_ifs <;> first | omega | tauto
  · left; simpa [p,chargeAfter] using pos
  · intro j hj
    have he := qeq R T j
    unfold T at he ⊢
    rw [qErase R hi] at he
    unfold p chargeAfter
    rcases mem_insert.mp hj with rfl|jl
    · change R.cDemand j = 2 at cz
      simp [zi.symm] at he ⊢
      omega
    have : R.cDemand j = 1 := units _ jl
    simp [show j ≠ z from (adj _ jl).ne.symm]
    split_ifs at * <;> omega
  · intro B _
    have hz : p z ≤ q R T z := by
      unfold T p chargeAfter; rw [qErase R hi]; simp [zi.symm]
    have := parabola R (T \ B)
    by_cases gt : 3 ≤ (T \ B).card
    · have := floor12 R gt; omega
    have lt : (T \ B).card ≤ 2 := by omega
    interval_cases (T \ B).card <;> norm_num at this <;> omega


private lemma fourImpossible {z L S y} (l3 : L.card = 3)
    (h : Tight R (insert y (insert z L)) S 12)
    (cz : R.IsCDouble z) (pos : 0 < q R S z) (ny : y ∉ L)
    (cy : R.IsCUnit y) (zy : R.F.Adj z y)
    (units : ∀ j ∈ L, R.IsCUnit j) (adj : ∀ j ∈ L, R.F.Adj z j)
    (ind : ∀ i ∈ L, ∀ j ∈ L, ¬R.F.Adj i j)
    (miss : ∀ i ∈ L, ¬ R.F.Adj y i) : False := by
  obtain ⟨hsub,hlarge,htop,hstrict⟩ := h
  let U := insert z L
  have zn : z ∉ L := fun hz => (adj _ hz).ne rfl
  have yn : y ∉ U := by simp [U,ny,zy.ne.symm]
  have us : U ⊆ S := (insert_subset_iff.mp hsub).2
  have ys : y ∈ S := (insert_subset_iff.mp hsub).1
  have hh : R.piPot S = 12 := le_antisymm htop (floor12 R (by have := hlarge; omega))
  have py := pos.trans_le (positive R l3 us hh cz pos units adj ind ys ny zy)
  have cap i hi := six R hlarge hh (i := i) hi
  have off (i) (hi : i ∈ S) (ni : i ∉ insert y U) : q R S i ≤ 5 := by
    have hn := card_le_card hsub
    rw [card_insert_of_notMem yn,card_insert_of_notMem zn,l3] at hn
    have lt := hstrict (S.erase i) (fun j hj => mem_erase.mpr
      ⟨fun e => ni (e ▸ hj),hsub hj⟩) (by rw [card_erase_of_mem hi]; omega)
      (card_erase_lt_of_mem hi)
    rw [erasePot R S i hi] at lt
    omega
  have reject (T : Finset R.FVert) (sub : insert y U ⊆ T)
      (ts : T ⊆ S) (top : R.piPot T ≤ 22)
      (bd : ∀ i ∈ T, q R T i ≤ 8) (fail : Failed R (T.erase y) (q R T)) : False := by
    have yt := (insert_subset_iff.mp sub).1
    have ut := (insert_subset_iff.mp sub).2
    have uf : U ⊆ T.erase y := fun i hi => mem_erase.mpr ⟨fun e => yn (e ▸ hi),ut hi⟩
    apply rejectClaw R l3 adj ind uf (erase_subset _ _) fail
      (fun i hi => ⟨bd _ (mem_erase.mp hi).2,le_rfl⟩) (.inl (pos.trans_le (qMono R ts z))) _ top
    · intro B bf
      have := (lower R (T \ B)).1 ⟨y,mem_sdiff.mpr ⟨yt,fun hy => (mem_erase.mp (bf hy)).1 rfl⟩⟩
      omega
    intro i hi
    have he := qeq R (T.erase y) i
    rw [qErase R yt] at he
    rcases mem_insert.mp hi with rfl|il
    · change R.cDemand i = 2 at cz
      rw [ite_eq_left zy.symm] at he
      omega
    have : R.cDemand i = 1 := units _ il
    rw [ite_eq_right (miss i il)] at he
    omega
  let A := side R S (insert y U) y
  have ge (i) (hi : i ∈ A) : q R S y ≤ q R S i := by
    obtain ⟨hi,yi⟩ := mem_filter.mp hi
    obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
    by_contra! lt
    let p := chargeAfter R (q R S) i {y}
    have ff := markOne R (E := {y}) (start R hlarge (by omega : R.piPot S ≤ 13))
      (fun j hj => (cap _ hj).trans (by decide)) (by
        intro j hj; have := cap j hj; unfold chargeAfter; split <;> omega)
      hi (by simp) (by simp) (by simpa using And.intro yi.symm lt)
    have sub : insert y U ⊆ S.erase i := fun j hj => mem_erase.mpr
      ⟨fun e => ni (e ▸ hj),hsub hj⟩
    apply reject _ sub (erase_subset _ _) (by rw [erasePot R S i hi]; omega)
      (fun j hj => by
        rw [qErase R hi]; have := cap j (mem_erase.mp hj).2; split <;> omega)
    have yf := mem_erase.mpr ⟨yi.ne,ys⟩
    have peeled := peel R.F _ y yf p ff (by
      have he := qeq R (S.erase i) y
      rw [qErase R hi,ite_eq_left yi.symm,show R.cDemand y = 1 from cy] at he
      simp [p,chargeAfter]; omega)
    unfold Failed
    convert! peeled using 1
    funext j
    have ne := (mem_erase.mp j.property).1
    simp [qErase R hi,p,chargeAfter,ne]
  have cl : R.F.IsClique (A : Set R.FVert) := by
    intro r hr s hs ne
    by_contra na
    have pr := ge _ hr
    have ps := ge _ hs
    obtain ⟨hr,yr⟩ := mem_filter.mp hr
    obtain ⟨hs,ys'⟩ := mem_filter.mp hs
    obtain ⟨hr,nr⟩ := mem_sdiff.mp hr
    obtain ⟨hs,ns⟩ := mem_sdiff.mp hs
    have := off _ hr nr
    have := off _ hs ns
    have sub := avoid R hsub nr ns
    have marks : ({r,s} : Finset R.FVert) ⊆ S := insert_subset hr (singleton_subset_iff.mpr hs)
    have bd (i) (hi : i ∈ S \ {r,s}) : q R (S \ {r,s}) i ≤ 8 := by
      rw [qdiff R marks,twoDeg _ ne]
      have := cap i (mem_sdiff.mp hi).1
      split_ifs <;> omega
    apply reject _ sub sdiff_subset _ bd
      (markPair R (by have := hlarge; omega : 1 ≤ S.card)
        (fun j hj => (cap _ hj).trans (by decide)) ys hr hs cy yr ys' ne na
        (by omega) (fun j hj => (bd _ (mem_erase.mp hj).2).trans (by decide)))
    have hd := delta R marks
    simp [ne] at hd
    omega
  let K := insert y A
  have ks : K ⊆ S := insert_subset ys (fun i hi => (mem_sdiff.mp (mem_filter.mp hi).1).1)
  have ck : R.F.IsClique (K : Set R.FVert) := by
    intro i hi j hj ne
    rcases mem_insert.mp hi with a|a <;> rcases mem_insert.mp hj with b|b
    · exact (ne (a.trans b.symm)).elim
    · subst i; exact (mem_filter.mp b).2
    · subst j; exact (mem_filter.mp a).2.symm
    · exact cl a b ne
  have le (i) (hi : i ∈ K) : q R S y ≤ q R S i := by
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    exact ge _ hi
  have hd : degIn R.F (insert y U) y = 1 := by
    rw [degIn_card,filter_insert,ite_eq_right (by simp)]
    unfold U
    rw [filter_insert,ite_eq_left zy.symm,filter_eq_empty_iff.mpr miss]
    simp
  have hc : K.card + q R S y = 11 := by
    have := sideSize R hsub cy
    rw [hd] at this
    change A.card + 1 + _ = _ at this
    unfold K
    rw [card_insert_of_notMem (fun h => (mem_filter.mp h).2.ne rfl)]
    omega
  have lo := (leafSize R ks ck le hc ((cap _ ys).trans (by decide))).1
  have sub : U ⊆ S \ K := by
    intro i hi
    refine mem_sdiff.mpr ⟨us hi,fun hn => ?_⟩
    rcases mem_insert.mp hn with rfl|ha
    · contradiction
    exact (mem_sdiff.mp (mem_filter.mp ha).1).2 (mem_insert_of_mem hi)
  have n := card_le_card sub
  rw [show U = insert z L from rfl,card_insert_of_notMem zn,l3] at n
  have := floor12 R (U := S \ K) (by omega)
  omega

private lemma qUniv (i) : q R univ i = R.charge i := by
  unfold q; rw [degIn_univ]; omega

private lemma doubleBound (z : R.FVert) (hh : R.H = 12)
    (cz : R.IsCDouble z) (pos : 0 < R.charge z) :
    let L := R.cUnits.filter (R.F.Adj z)
    L.card ≤ 3 ∧ (L.card = 3 → ∀ i, R.F.Adj z i → i ∉ L → R.charge z ≤ R.charge i) := by
  intro L
  have unit (i) (hi : i ∈ L) : R.IsCUnit i := (mem_filter.mp (mem_filter.mp hi).1).2
  have adj (i) (hi : i ∈ L) := (mem_filter.mp hi).2
  have ind (i) (hi : i ∈ L) (j) (hj : j ∈ L) :=
    (excess_twelve_unit_cliques_and_double_indep M R hh).2 _ _ _ cz (unit _ hi) (unit _ hj)
      (adj _ hi) (adj _ hj)
  constructor
  · by_contra! bad
    obtain ⟨B,bl,b4⟩ := exists_subset_card_eq (show 4 ≤ L.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
    let A := B.erase y
    have n : A.card = 3 := by unfold A; rw [card_erase_of_mem hy,b4]
    have al : A ⊆ L := (erase_subset _ _).trans bl
    have hcard := (card_le_univ B).trans_eq (show Fintype.card R.FVert = R.fVerts.card from
      Fintype.card_coe _)
    obtain ⟨S,h⟩ := minimal R (U := insert y (insert z A)) (by omega) hh.le
    have qz := qMono R (subset_univ S) z
    rw [qUniv] at qz
    exact fourImpossible R n h cz (by omega) (notMem_erase _ _) (unit _ (bl hy)) (adj _ (bl hy))
      (fun _ hi => unit _ (al hi)) (fun _ hi => adj _ (al hi))
      (fun _ hi _ hj => ind _ (al hi) _ (al hj)) (fun _ hi => ind _ (bl hy) _ (al hi))
  · intro n i zi ni
    rw [← qUniv,← qUniv]
    exact positive R n (subset_univ _) ((total R).trans hh) cz (by rwa [qUniv]) unit adj ind
      (mem_univ _) ni zi


private lemma lowerCase (M : LoadedMinFailure D) (x i z : M.Vert)
    (hx : M.IsIsolatedUnit x) (xi : M.Y.Adj x i) (lt : M.load i < M.load x)
    (hz : M.IsLowCenter z) (ne : z ≠ i) (xz : M.Y.Adj x z)
    (pos : 0 < M.load z ∨ M.Y.Adj z i) :
    M.unitDeg z + (univ.filter fun w : M.Vert =>
      w ≠ i ∧ M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w).card ≤ 4 := by
  classical
  obtain ⟨n,_,top,bd,_,_,floor,tel⟩ :=
    (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  let T := (univ : Finset M.Vert).erase i
  let S := T.erase x
  let p := boost M M.load i
  have cap (j) : p j ≤ 6 := by
    have := (bd j).2.2
    unfold p boost
    split <;> omega
  have mt j : j ∈ T ↔ j ≠ i := by simp [T]
  have ms j : j ∈ S ↔ j ≠ x ∧ j ≠ i := by simp [S,mt]
  have xt := (mt x).mpr xi.ne
  have count : (univ : Finset M.Vert).card = M.verts.card := by rw [card_univ,Fintype.card_coe]
  have sn : S.card = M.verts.card - 2 := by
    unfold S
    rw [card_erase_of_mem xt]
    unfold T
    rw [card_erase_of_mem (mem_univ _),count]; omega
  have dv j : degIn M.Y T j + (if M.Y.Adj i j then 1 else 0) = deg M.Y j := by
    have h := degIn_sdiff M.Y (subset_univ ({i} : Finset M.Vert)) j
    rw [sdiff_singleton_eq_erase,degIn_univ,degIn_card M.Y {i},filter_singleton,
      adj_comm (u := j) (v := i)] at h
    split_ifs at * <;> simpa [T] using h
  have dem j : (degIn M.Y S j : ℤ) + p j - 10 =
      M.demand j - if M.Y.Adj x j then 1 else 0 := by
    have h := degIn_sdiff M.Y (singleton_subset_iff.mpr xt) j
    rw [sdiff_singleton_eq_erase,degIn_card M.Y {x},filter_singleton,
      adj_comm (u := j) (v := x)] at h
    have := dv j
    unfold S p boost LoadedMinFailure.demand
    split_ifs at * <;> simp only [card_singleton,card_empty] at * <;> omega
  let a (v : T) := 10 - (p v.val - if v.val = x then 1 else 0)
  have ff := omit_spokes M.Y (fun v => 10 - M.load v) i (T : Set M.Vert)
    mt M.fails_loaded_caps {⟨x,xt⟩} (by simp) (by simp) (by
      simp only [mem_singleton,forall_eq]
      exact ⟨xi.symm,by have := (bd x).2.2; omega⟩) a (by
        intro j
        have := (bd j.val).2.2
        simp only [a,p,boost,mem_singleton ,show j = (⟨x,xt⟩ : T) ↔ j.val = x from Subtype.ext_iff]
        by_cases e : j.val = x
        · simp [e,xi.symm]
        simp only [e,ite_false,not_false_eq_true,and_true]
        split <;> omega)
  have fs : GraphCapFails (M.Y.induce (S : Set M.Vert)) (fun v => 10 - p v.val) := by
    have h := peel M.Y T x xt (fun j => p j - if j = x then 1 else 0) ff (by
      have := dv x
      have he : (deg M.Y x : ℤ) + M.load x - 10 = 1 := hx.1
      simp [p,boost,xi.symm] at this ⊢
      omega)
    convert! h using 1
    funext j
    simp [((ms _).mp j.property).1]
  have val (Z : Finset M.Vert) (zs : Z ⊆ S) :
      over M p Z = M.excess + 6 - M.load i - M.potential (univ \ insert i Z) := by
    have h := overInsert M M.load Z i (fun hi => ((ms i).mp (zs hi)).2 rfl)
    have e : over M M.load (insert i Z) = _ := tel (insert i Z)
    unfold p
    omega
  obtain ⟨J,js,cj⟩ := tight_restriction M S p (by omega) (by
    intro j _
    have := dem j
    have h : M.load j + deg M.Y j ≤ deg D j.val := M.load_le_deg_loss _
    unfold LoadedMinFailure.demand at *
    split at * <;> omega) (fun j _ => (cap j).trans (by decide)) fs (by
      intro Z zs ltZ
      by_cases small : Z.card < 3
      · exact small_budget M.Y p Z (fun j _ => (cap j).trans (by decide)) small
      have ct := card_sdiff_of_subset (subset_univ (insert i Z))
      rw [card_insert_of_notMem (fun hi => ((ms i).mp (zs hi)).2 rfl),count] at ct
      have h := floor (univ \ insert i Z) (card_pos.mp (by omega)) (by omega)
      have e := val Z zs
      unfold over at e
      rw [← Nat.cast_sum] at e
      unfold excessCapK at *
      omega)
  have jh : J.H = 12 := by
    have he : J.H = over M p S := by
      unfold ProperChargedRestriction.H over
      simp_rw [cj]
      change (inducedEdges M.Y J.fVerts : ℤ) + (∑ v : ↥J.fVerts, (p v.val : ℤ)) - _ = _
      have sm : (∑ v : ↥J.fVerts, (p v.val : ℤ)) = ∑ v ∈ J.fVerts, (p v : ℤ) :=
        sum_attach J.fVerts (fun v => (p v : ℤ))
      rw [sm,js]
    have e := val S (Subset.refl _)
    have eq : univ \ insert i S = {x} := by
      ext j
      simp [ms]
      grind
    rw [eq,single_pot M hx.1] at e
    have hl := floor12 J (U := univ) (by rw [size,js,sn]; omega)
    rw [total] at hl
    omega
  have mem j : j ∈ J.fVerts ↔ j ≠ x ∧ j ≠ i := js ▸ ms j
  have jd (j : J.FVert) : J.cDemand j = M.demand j.val - if M.Y.Adj x j.val then 1 else 0 := by
    change (deg (M.Y.induce (J.fVerts : Set M.Vert)) j : ℤ) + J.charge j - 10 = _
    rw [deg_induced,cj,show degIn M.Y J.fVerts j.val = degIn M.Y S j.val from congrArg (fun A => degIn M.Y A j.val) js]
    exact dem _
  let v : J.FVert := ⟨z,(mem z).mpr ⟨xz.ne.symm,ne⟩⟩
  have cz : J.IsCDouble v := by
    unfold ProperChargedRestriction.IsCDouble
    rw [jd,show v.val = z from rfl,ite_eq_left xz,show M.demand z = 3 from hz]; decide
  have pv : 0 < J.charge v := by
    rw [cj]
    change 0 < M.load z + if M.Y.Adj i z then 1 else 0
    rcases pos with h|h
    · omega
    rw [ite_eq_left h.symm]; omega
  let L := NFinset M.Y z ∩ M.units
  let B := univ.filter fun w : M.Vert =>
      w ≠ i ∧ M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w
  have lm (j) : j ∈ L ↔ M.Y.Adj z j ∧ M.IsUnitVert j := by
    simp [L,NFinset,LoadedMinFailure.units]
  have xl := (lm x).mpr ⟨xz.symm,hx.1⟩
  have dis : Disjoint (L.erase x) B := by
    refine disjoint_left.mpr fun j hj bj => ?_
    have h : M.demand j = 1 := ((lm j).mp (mem_erase.mp hj).2).2
    have h' : M.demand j = 2 := (mem_filter.mp bj).2.2.1
    omega
  let f : J.FVert ↪ M.Vert := Function.Embedding.subtype _
  have hsub : L.erase x ∪ B ⊆ (J.cUnits.filter (J.F.Adj v)).map f := by
    intro j hj
    have hh : j ∈ J.fVerts ∧ M.Y.Adj z j ∧ M.demand j - (if M.Y.Adj x j then 1 else 0) = 1 := by
      rcases mem_union.mp hj with h|h
      · obtain ⟨jn,jl⟩ := mem_erase.mp h
        obtain ⟨zj,uj⟩ := (lm j).mp jl
        have nj := hx.2 j uj
        exact ⟨(mem j).mpr ⟨jn,fun eq => nj (eq.symm ▸ xi)⟩,zj,by simp [nj,show M.demand j = 1 from uj]⟩
      obtain ⟨ji,dj,zj,xj⟩ := (mem_filter.mp h).2
      exact ⟨(mem j).mpr ⟨xj.ne.symm,ji⟩,zj,by rw [ite_eq_left xj,show M.demand j = 2 from dj]; decide⟩
    exact mem_map.mpr ⟨⟨j,hh.1⟩,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(jd _).trans hh.2.2⟩,hh.2.1⟩,rfl⟩
  have h := card_le_card hsub
  rw [card_union_of_disjoint dis,card_erase_of_mem xl,card_map] at h
  have le := (doubleBound J v jh cz pv).1
  change L.card + B.card ≤ 4
  omega


section Duplicate
variable {A B : Type*} [Fintype A] [Fintype B]

private lemma duplicate {K : Type*} [CommRing K] [Algebra ℚ K] (x y t P : K)
    (hx : x ^ 9 = 0) (hy : y ^ 9 = 0) (ht : t ^ 9 = 0)
    (h : (∑ i ∈ range 9, x ^ i * y ^ (8-i)) * ((x-t) * (y-t) * P) = 0) :
    (x ^ 8 * y ^ 8) * ((y-t) * P) = 0 := by
  let D := ∑ i ∈ range 9, x ^ i * y ^ (8-i)
  have hd : D * (x-y) = 0 := by
    unfold D
    rw [geom_sum₂_mul,hx,hy,sub_self]
  let E := D * ((y-t) * P)
  have h1 : (x-t) * E = 0 := by unfold E; convert! h using 1; ring
  have h2 : x * E = t * E := sub_eq_zero.mp (by rw [← sub_mul]; exact h1)
  have pow (i : ℕ) : t ^ i * E = x ^ i * E := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ,mul_assoc,mul_assoc (x^i),← h2,mul_left_comm,ih,mul_left_comm]
  have eq : (∑ i ∈ range 9, x ^ i * t ^ (8-i)) * E = (9 : K) * (x ^ 8 * E) := by
    rw [sum_mul,sum_congr rfl (g := fun _ => x ^ 8 * E) (by
      intro i hi
      rw [mul_assoc,pow,← mul_assoc,← pow_add,Nat.add_sub_of_le (by have := mem_range.mp hi; omega)])]
    simp [nsmul_eq_mul]
  have h3 : (9 : K) * (x ^ 8 * E) = 0 := by
    rw [← eq,show E = (y-t) * (D * P) by unfold E; ring,
      show (y-t) * (D * P) = (x-t) * (D * P) by rw [← sub_eq_zero,show (y-t) * (D * P) - (x-t) * (D * P) = -(D * (x-y)) * P by ring,hd,neg_zero,zero_mul],
      ← mul_assoc,geom_sum₂_mul,hx,ht,sub_self,zero_mul]
  have h4 : x ^ 8 * E = 0 := by
    have inv : algebraMap ℚ K (1/9) * 9 = 1 := by
      rw [← map_ofNat (algebraMap ℚ K) 9,← map_mul]
      norm_num
    rw [← one_mul (x ^ 8 * E),← inv,mul_assoc,h3,mul_zero]
  have mul : x ^ 8 * D = x ^ 8 * y ^ 8 := by
    unfold D
    rw [mul_sum,sum_eq_single_of_mem 0 (by simp)]
    · simp
    intro i _ ne
    rw [← mul_assoc,← pow_add,pow_eq_zero_of_le (by omega : 9 ≤ 8+i) hx,zero_mul]
  unfold E at h4
  rwa [← mul_assoc,mul] at h4

private lemma vanishProd {K I : Type*} [CommRing K] (x w : K) (hx : w * x = 0)
    (z : I → K) (S : Finset I) :
    w * (∏ i ∈ S, (x - z i)) = w * ∏ i ∈ S, -z i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha,prod_insert ha,← mul_assoc,mul_sub,hx,zero_sub,← mul_neg,
      mul_right_comm,ih,mul_right_comm,mul_assoc]


private lemma dupDetect (G : SimpleGraph A) (J : SimpleGraph B) (e : J ↪g G)
    (a : A → ℕ) (b : B → ℕ) (x y : A) (t : B)
    (ne : x ≠ y) (na : ¬G.Adj x y) (ex : ∀ i, e i ≠ x) (ey : ∀ i, e i ≠ y)
    (full : ∀ i, i ≠ x → i ≠ y → ∃ j, e j = i)
    (xt : G.Adj x (e t)) (yt : G.Adj y (e t))
    (ax : a x = 8) (ay : a y = 8) (at' : a (e t) ≤ 8)
    (hb : ∀ i, a (e i) = b i + (if G.Adj x (e i) ∧ i ≠ t then 1 else 0) +
      (if G.Adj y (e i) then 1 else 0))
    (hf : ∀ ω : EdgeOrientation G,
      (∑ i ∈ range 9, X x ^ i * X y ^ (8-i)) * graphPolynomial G ω ∈ cappedIdeal a) :
    GraphCapFails J b := by
  classical
  let I := cappedIdeal a
  let K := MvPolynomial A ℚ ⧸ I
  let alg : Algebra ℚ K := ((Ideal.Quotient.mk I).comp MvPolynomial.C).toAlgebra
  let z (i : A) := Ideal.Quotient.mk I (X i)
  have hz i : z i ^ (a i + 1) = 0 := by
    unfold z
    rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i,rfl⟩
  have hx : z x ^ 9 = 0 := by simpa [ax] using hz x
  have hy : z y ^ 9 = 0 := by simpa [ay] using hz y
  have ht : z (e t) ^ 9 = 0 := pow_eq_zero_of_le (by omega : a (e t) + 1 ≤ 9) (hz _)
  let W : Set A := {i | i ≠ x}
  let Y : W := ⟨y,ne.symm⟩
  let g : G.induce W ↪g G := Embedding.induce W
  let k : J ↪g G.induce W := {
    toFun := fun i => ⟨e i,ex i⟩
    inj' := fun _ _ h => e.injective (congrArg Subtype.val h)
    map_rel_iff' := e.map_rel_iff }
  let N (v : A) := univ.filter fun i => G.Adj v (e i)
  let P (v : A) (S : Finset B) := ∏ i ∈ S, (z v - z (e i))
  let L := (N x).erase t
  let w := z x ^ 8 * z y ^ 8
  have wx : w * z x = 0 := by unfold w; rw [mul_right_comm,← pow_succ,hx,zero_mul]
  have wy : w * z y = 0 := by unfold w; rw [mul_assoc,← pow_succ,hy,mul_zero]
  intro ω u hu
  obtain ⟨ω₁,h₁⟩ := factor_one k Y (fun i h => ey i (congrArg Subtype.val h))
    (fun i hi => by
      obtain ⟨j,hj⟩ := full i.val i.property (fun h => hi (Subtype.ext h))
      exact ⟨j,Subtype.ext hj⟩) ω (z ∘ g)
  obtain ⟨ω₂,h₂⟩ := factor_one g x (fun i => i.property)
    (fun i hi => ⟨⟨i,hi⟩,rfl⟩) ω₁ z
  have eq : (∏ j ∈ univ.filter (fun j => G.Adj x (g j)), (z x - z (g j))) = P x (N x) := by
    symm
    apply prod_bij (fun i _ => k i)
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => k.injective h
    · intro i hi
      have adj := (mem_filter.mp hi).2
      obtain ⟨j,hj⟩ := full i.val i.property (fun h => na (h ▸ (show G.Adj x i.val from adj)))
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [hj]; exact adj⟩,Subtype.ext hj⟩
    · exact fun _ _ => rfl
  rw [eq,h₁] at h₂
  let Q := gval ω (z ∘ e)
  change gval ω₂ z = P x (N x) * (P y (N y) * Q) at h₂
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hf ω₂)
  simp only [graphPolynomial,_root_.map_mul,_root_.map_sum,_root_.map_pow,
    _root_.map_prod,_root_.map_sub] at h
  change (∑ i ∈ range 9, z x ^ i * z y ^ (8-i)) * gval ω₂ z = 0 at h
  have px : P x (N x) = (z x - z (e t)) * P x L :=
    (mul_prod_erase (N x) (fun j => z x - z (e j)) (show t ∈ N x from mem_filter.mpr ⟨mem_univ _,xt⟩)).symm
  have py : P y (N y) = (z y - z (e t)) * P y ((N y).erase t) :=
    (mul_prod_erase (N y) (fun j => z y - z (e j)) (show t ∈ N y from mem_filter.mpr ⟨mem_univ _,yt⟩)).symm
  have temp := duplicate (z x) (z y) (z (e t)) (P x L * (P y ((N y).erase t) * Q))
    hx hy ht (by rw [h₂,px,py] at h; convert! h using 1; ring)
  have zero : w * (P x L * (P y (N y) * Q)) = 0 := by
    rw [py]; unfold w; convert! temp using 1; ring
  let Z := z ∘ e
  have r1 : w * P x L = w * ∏ i ∈ L, -Z i := vanishProd _ _ wx Z _
  have r2 : w * P y (N y) = w * ∏ i ∈ N y, -Z i := vanishProd _ _ wy Z _
  rw [← mul_assoc,r1,mul_right_comm,← mul_assoc,r2,Finset.prod_neg Z,Finset.prod_neg Z] at zero
  have v : w * ((∏ i ∈ L, Z i) * (∏ i ∈ N y, Z i)) * Q = 0 := by
    apply ((IsUnit.neg isUnit_one).pow L.card).mul_right_eq_zero.mp
    apply ((IsUnit.neg isUnit_one).pow (N y).card).mul_right_eq_zero.mp
    convert! zero using 1; ring
  let shift (S : Finset B) : A →₀ ℕ := ∑ i ∈ S, Finsupp.single (e i) 1
  let d := Finsupp.single x 8 + Finsupp.single y 8 + (shift L + shift (N y))
  have tag (S : Finset B) i : shift S (e i) = if i ∈ S then 1 else 0 := by
    simp [shift,Finsupp.single_apply,e.injective.eq_iff]
  have cap : ∀ i, (d + u.mapDomain e) i ≤ a i := by
    intro i
    by_cases xi : i = x
    · subst i
      rw [add_apply,Finsupp.mapDomain_of_notMem_range u x (by rintro ⟨j,rfl⟩; exact ex j rfl)]
      simp [d,shift,ne,ex,ax]
    by_cases yi : i = y
    · subst i
      rw [add_apply,Finsupp.mapDomain_of_notMem_range u y (by rintro ⟨j,rfl⟩; exact ey j rfl)]
      simp [d,shift,ne.symm,ey,ay]
    obtain ⟨j,rfl⟩ := full i xi yi
    rw [add_apply,Finsupp.mapDomain_apply_of_injective e.injective,hb]
    simp only [d,add_apply,Finsupp.single_apply,xi,yi,ite_false,tag,L,N,
      mem_erase,mem_filter,mem_univ,true_and]
    have := hu j
    split_ifs <;> first | omega | tauto
  have mem : monomial d (1 : ℚ) * MvPolynomial.rename e (graphPolynomial J ω) ∈ cappedIdeal a := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have eq (S : Finset B) : monomial (shift S) (1 : ℚ) = ∏ i ∈ S, X (e i) :=
      monomial_sum_one _ _
    have hm : monomial d (1 : ℚ) = (X x ^ 8 * X y ^ 8) *
        ((∏ i ∈ L, X (e i)) * (∏ i ∈ N y, X (e i))) := by
      rw [← eq,← eq]
      simp only [X,monomial_pow,monomial_mul_monomial,one_pow,mul_one]
      congr 2
      unfold d
      ext i; simp [Finsupp.single_apply]
    rw [hm]
    simp only [graphPolynomial,_root_.map_prod,_root_.map_sub,_root_.map_mul,_root_.map_pow,
      rename_X]
    exact v
  have res := (capFails_iff_coeff_zero.2.1 _ _).mp mem _ cap
  rwa [coeff_monomial_mul,one_mul,coeff_rename_mapDomain e e.injective] at res

end Duplicate

private lemma markDup {S : Finset R.FVert} (hs : 4 ≤ S.card) (hp : R.piPot S ≤ 13)
    {u r s t : R.FVert} (hu : u ∈ S) (hr : r ∈ S) (ht : s ∈ S)
    (hc : R.IsCUnit u) (ur : R.F.Adj u r) (us : R.F.Adj u s)
    (ne : r ≠ s) (na : ¬R.F.Adj r s)
    (tm : t ∈ S) (tu : t ≠ u) (rt : R.F.Adj r t) (st : R.F.Adj s t)
    (qu : q R S u = 2) (qr : q R S r = 2) (qs : q R S s = 2) (qt : 2 ≤ q R S t) :
    Failed R ((S \ {r,s}).erase u) (fun i => q R (S \ {r,s}) i - if i = t then 1 else 0) := by
  let G := R.F.induce (S : Set R.FVert)
  let a (v : S) := 10 - q R S v.val
  let v : S := ⟨u,hu⟩
  let W : Set S := {i | i ≠ v}
  let x : W := ⟨⟨r,hr⟩,fun h => ur.ne.symm (congrArg Subtype.val h)⟩
  let y : W := ⟨⟨s,ht⟩,fun h => us.ne.symm (congrArg Subtype.val h)⟩
  have xy : x ≠ y := fun h => ne (congrArg (fun z : W => z.val.val) h)
  let B := (S \ {r,s}).erase u
  let w : B := ⟨t,by simp [B,tu,tm,rt.ne.symm,st.ne.symm]⟩
  let e : R.F.induce (B : Set R.FVert) ↪g G.induce W := {
    toFun := fun i => ⟨⟨i.val,(mem_sdiff.mp (mem_erase.mp i.property).2).1⟩,
      fun h => (mem_erase.mp i.property).1 (congrArg Subtype.val h)⟩
    inj' := fun _ _ h => Subtype.ext (congrArg (fun z : W => z.val.val) h)
    map_rel_iff' := Iff.rfl }
  have hv : (deg G v : ℤ) - a v = 1 := by
    change (deg (R.F.induce (S : Set R.FVert)) v : ℤ) - ((10 - q R S u : ℕ) : ℤ) = _
    rw [deg_induced]
    have eq := qeq R S u
    rw [show R.cDemand u = 1 from hc] at eq
    change (degIn R.F S u : ℤ) - _ = _
    omega
  refine dupDetect (G.induce W) _ e (fun j => a j.val) _ x y w xy na ?_ ?_ ?_ rt st
    (by change 10 - q R S r = 8; omega) (by change 10 - q R S s = 8; omega)
    (by change 10 - q R S t ≤ 8; omega) ?_ ?_
  · intro j
    have h := (mem_sdiff.mp (mem_erase.mp j.property).2).2
    exact fun eq => h (mem_insert.mpr (.inl (congrArg (fun z : W => z.val.val) eq)))
  · intro j
    have h := (mem_sdiff.mp (mem_erase.mp j.property).2).2
    exact fun eq => h (mem_insert_of_mem (mem_singleton.mpr (congrArg (fun z : W => z.val.val) eq)))
  · intro j jx jy
    have ju : j.val.val ≠ u := fun h => j.property (Subtype.ext h)
    exact ⟨⟨j.val.val,mem_erase.mpr ⟨ju,mem_sdiff.mpr ⟨j.val.property,by
      simp only [mem_insert,mem_singleton]
      rintro (h|h)
      · exact jx (Subtype.ext (Subtype.ext h))
      exact jy (Subtype.ext (Subtype.ext h))⟩⟩⟩,rfl⟩
  · intro i
    simp only [show i ≠ w ↔ i.val ≠ t from not_congr Subtype.ext_iff]
    change 10 - q R S i.val = (10 - (q R (S \ {r,s}) i.val - if i.val = t then 1 else 0)) +
      (if R.F.Adj r i.val ∧ i.val ≠ t then 1 else 0) + (if R.F.Adj s i.val then 1 else 0)
    rw [qdiff R (insert_subset hr (singleton_subset_iff.mpr ht)),twoDeg _ ne]
    have := bound R hs hp (mem_sdiff.mp (mem_erase.mp i.property).2).1
    by_cases eq : i.val = t
    · rw [eq] at this ⊢; simp [rt,st]; omega
    simp [eq]
    split_ifs <;> omega
  · intro ω
    have h := annihilate G a v hv W (fun _ => Iff.rfl) (start R hs hp) ω x y xy ur us
    rw [show a v = 8 by change 10 - q R S u = 8; omega] at h
    exact h


private structure Tri (U : Finset R.FVert) : Prop where
  n : U.card = 3
  cu : ∀ i ∈ U, R.IsCUnit i
  cl : R.F.IsClique (U : Set R.FVert)

private lemma Tri.pot {U} (t : Tri R U) : R.piPot U = 12 := by
  unfold ProperChargedRestriction.piPot
  rw [sum_congr rfl (g := fun _ => (1 : ℤ)) (fun i hi => t.cu _ hi),
    sum_const,clique_edges _ _ t.cl,t.n]
  decide

private lemma Tri.link {U} (t : Tri R U) : Linked R U := by
  intro B u hu ub step i hi
  by_cases e : u = i
  · rwa [← e]
  exact step _ hu ub _ hi (t.cl hu hi e)

private lemma Tri.nbr {U} (t : Tri R U) (i) (hi : i ∈ U) :
    ∃ j ∈ U, R.F.Adj i j := by
  obtain ⟨j,hj,ne⟩ := someOther R (by rw [t.n]; decide : 2 ≤ U.card) hi
  exact ⟨j,hj,t.cl hi hj ne⟩

private lemma Tri.count {U S} (t : Tri R U) (sub : U ⊆ S) {i} (hi : i ∈ U) :
    (side R S U i).card + q R S i = 9 := by
  have h := sideSize R sub (t.cu _ hi)
  rw [inClique R t.cl hi,t.n] at h
  omega

private lemma triLarge {U S} (t : Tri R U) (m : Small R U S)
    (hn : 9 ≤ R.fVerts.card) (hh : R.H ≤ 13) : 9 ≤ S.card := by
  have n := t.n
  have p := m.top
  rw [Tri.pot R t] at p
  have h4 : 4 ≤ S.card := by have := m.lt; omega
  by_contra! bad
  have h8 : S.card = 8 := by have := (lower R S).2.2.2 h4; omega
  obtain ⟨_,_,c⟩ := dense R (.inr h8) p
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
  have := bound R h4 p (m.sub hi)
  have := Tri.count R t m.sub hi
  have low : 2 ≤ (side R S U i).card := by omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp low
  obtain ⟨j,hj,cj⟩ : ∃ j ∈ side R S U i, R.IsCUnit j := by
    by_cases ca : R.IsCUnit a
    · exact ⟨a,ha,ca⟩
    exact ⟨b,hb,(c _ (mem_sdiff.mp (mem_filter.mp ha).1).1 ca).2 _
      (mem_erase.mpr ⟨ne.symm,(mem_sdiff.mp (mem_filter.mp hb).1).1⟩)⟩
  obtain ⟨hjs,ij⟩ := mem_filter.mp hj
  exact noFour R hn hh (insert j U)
    (by rw [card_insert_of_notMem (mem_sdiff.mp hjs).2,n])
    (by
      intro B v hv vb step
      have us : U ⊆ insert j U := subset_insert _ _
      have ib : i ∈ B := by
        rcases mem_insert.mp hv with rfl|hv
        · exact step _ (mem_insert_self ..) vb _ (us hi) ij.symm
        exact Tri.link R t B v hv vb (fun a ha ab b hb => step a (us ha) ab b (us hb)) hi
      exact insert_subset (step _ (us hi) ib _ (mem_insert_self ..) ij)
        (Tri.link R t B i hi ib (fun a ha ab b hb => step a (us ha) ab b (us hb))))
    (by simpa [cj] using t.cu)

private structure Frame (U S : Finset R.FVert)  : Prop extends Tri R U, Small R U S where
  large : 9 ≤ S.card

private lemma Frame.top13 {U S} (f : Frame R U S) : R.piPot S ≤ 13 := by
  have := f.top
  rw [Tri.pot R f.toTri] at this
  exact this

private lemma Frame.out {U S} (f : Frame R U S) {i} (hi : i ∈ S) (ni : i ∉ U) :
    q R S i ≤ 5 := (Small.off R f.toSmall hi ni).2 (by have := f.n; have := f.large; omega)

private lemma Frame.equal {U S} (f : Frame R U S) {i j} (hi : i ∈ U) (hj : j ∈ U) :
    q R S i = q R S j := by
  have le (i j) (hi : i ∈ U) (hj : j ∈ U) : q R S i ≤ q R S j := by
    by_cases ne : i = j
    · rw [ne]
    obtain ⟨k,hk,ik⟩ := someOther R (show 2 ≤ (U.erase j).card by rw [card_erase_of_mem hj,f.n])
      (mem_erase.mpr ⟨ne,hi⟩)
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    exact compareQ R (by have := f.large; omega) (Frame.top13 R f) (f.sub hi) (f.sub hk)
      (f.sub hj) (f.cu _ hi) (f.cu _ hk) (f.cl hi hk ik) (f.cl hi hj ne) kj
  exact le_antisymm (le _ _ hi hj) (le _ _ hj hi)

private lemma Frame.zero {U S} (f : Frame R U S) {i} (hi : i ∈ U) (z : q R S i = 0) :
    (∀ j ∈ U, R.charge j = 0) ∧
    ∀ s ∉ U, 1 + ((U.filter (R.F.Adj s)).card : ℤ) ≤ R.cDemand s := by
  have ze (j) (hj : j ∈ U) := (Frame.equal R f hj hi).trans z
  refine ⟨fun j hj => (allNbr R (ze _ hj)).1,?_⟩
  intro s sn
  by_cases ss : s ∈ S
  · have cnt := Tri.count R f.toTri f.sub hi
    have n : 8 ≤ ((side R S U i).erase s).card := by
      by_cases h : s ∈ side R S U i
      · rw [card_erase_of_mem h]; omega
      rw [erase_eq_of_notMem h]; omega
    obtain ⟨r,hr,w,hw,ne,na⟩ := gap R n (fun j hj => (mem_filter.mp (mem_erase.mp hj).2).2)
    obtain ⟨rs,hr⟩ := mem_erase.mp hr
    obtain ⟨ws,hw⟩ := mem_erase.mp hw
    obtain ⟨hr,ir⟩ := mem_filter.mp hr
    obtain ⟨hw,iw⟩ := mem_filter.mp hw
    obtain ⟨hr,rn⟩ := mem_sdiff.mp hr
    obtain ⟨hw,wn⟩ := mem_sdiff.mp hw
    have := Frame.out R f hr rn
    have := Frame.out R f hw wn
    obtain ⟨A,ha,B,hb,ib,hc,hp⟩ := pairBound R (by have := f.large; omega)
      (Frame.top13 R f) (f.sub hi) hr hw (f.cu _ hi) ir iw ne na (by omega)
    have ub := Tri.link R f.toTri B i hi ib (fun a _ ab b bh =>
      spread R hc ab (avoid R f.sub rn wn bh) (f.cu b bh))
    have ua := ub.trans hb
    have eq : U = A := by
      apply eq_of_subset_of_card_le ua
      by_contra! gt
      have lt : A.card < S.card := card_lt_card ⟨ha.trans sdiff_subset,
        fun h => (mem_sdiff.mp (ha (h hr))).2 (mem_insert_self ..)⟩
      have := f.min A (ha.trans sdiff_subset) ua gt lt
      omega
    have eq' := eq_of_subset_of_card_le ub (by rw [eq]; exact card_le_card hb)
    rw [← eq'] at hc
    have h := hc s (by simp [ss,rs.symm,ws.symm]) sn
    rw [degIn_card] at h
    omega
  have h : U.filter (R.F.Adj s) = ∅ :=
    filter_eq_empty_iff.mpr (fun j hj e => ss ((allNbr R (ze j hj)).2 _ e.symm))
  rw [h,card_empty,Nat.cast_zero,add_zero]
  exact R.pos_demands _


private structure Charged (U S : Finset R.FVert) : Prop extends Frame R U S where
  pos : ∀ i ∈ U, 0 < q R S i

private lemma sideMem {S U : Finset R.FVert} {i x} (hx : x ∈ side R S U i) :
    x ∈ S ∧ x ∉ U ∧ R.F.Adj i x := by
  obtain ⟨h,e⟩ := mem_filter.mp hx
  exact ⟨(mem_sdiff.mp h).1,(mem_sdiff.mp h).2,e⟩

private lemma Charged.shape {U S} (f : Charged R U S) {i} (hi : i ∈ U) :
    2 ≤ q R S i ∧ q R S i ≤ 3 ∧ R.F.IsClique (side R S U i : Set R.FVert) ∧
    ∀ x ∈ side R S U i, q R S i ≤ q R S x := by
  let A := side R S U i
  let K := insert i A
  obtain ⟨ks,cl,le,card,rem⟩ := outside R f.toSmall (Tri.link R f.toTri) f.cu
    (Tri.nbr R f.toTri) hi (f.pos _ hi)
  change K ⊆ S at ks
  change R.F.IsClique (K : Set R.FVert) at cl
  rw [inClique R f.cl hi,f.n] at card
  change K.card + (3-1) + q R S i = 12 at card
  have hk := cliqueBound R K cl
  refine ⟨by omega,?_,fun _ ha _ hb => cl (mem_insert_of_mem ha) (mem_insert_of_mem hb),
    fun _ hx => le _ (mem_insert_of_mem hx)⟩
  have hs := f.large
  have top := Frame.top13 R f.toFrame
  have := bound R (by omega) top (f.sub hi)
  have cnt := Tri.count R f.toTri f.sub hi
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (side R S U i).card by omega)
  obtain ⟨xs,xn,_⟩ := sideMem R hx
  have := (le x (mem_insert_of_mem hx)).trans (Frame.out R f.toFrame xs xn)
  by_contra! bad
  have pot := floor12 R (U := S \ K) (by rw [card_sdiff_of_subset ks]; omega)
  have he := heavy R ks cl le
  have h : K.card = 5 ∨ K.card = 6 := by omega
  rcases h with h|h <;> rw [h] at he <;> norm_num [Nat.choose] at he <;> omega

private lemma Charged.diff {U S} (f : Charged R U S) {i j x}
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (hx : x ∈ side R S U i) (na : ¬R.F.Adj j x) :
    q R S i = 2 ∧ q R S x = 2 ∧ R.piPot S = 13 := by
  obtain ⟨xs,xn,ix⟩ := sideMem R hx
  have h4 : 4 ≤ S.card := by have := f.large; omega
  have top := Frame.top13 R f.toFrame
  obtain ⟨lo,up,_,le⟩ := Charged.shape R f hi
  have eq := Frame.equal R f.toFrame hi hj
  have := Frame.out R f.toFrame xs xn
  obtain ⟨A,ha,B,hb,ib,hc,hp⟩ := pairBound R h4 top (f.sub hi) (f.sub hj) xs (f.cu _ hi)
    (f.cl hi hj ne) ix (fun e => xn (e ▸ hj)) na (by omega)
  have sub : U.erase j ⊆ B := by
    intro k hk
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    by_cases e : i = k
    · rwa [← e]
    exact spread R hc ib (mem_sdiff.mpr ⟨f.sub hk,by
      simp [kj,show k ≠ x by rintro rfl; contradiction]⟩) (f.cu _ hk) (f.cl hi hk e)
  have n := card_le_card (sub.trans hb)
  rw [card_erase_of_mem hj,f.n] at n
  have := (lower R A).2.1 n
  have := le x hx
  omega

private lemma Charged.two {U S} (f : Charged R U S) {i} (hi : i ∈ U) :
    q R S i = 2 ∧ R.piPot S = 13 := by
  by_contra no
  obtain ⟨_,up,cl,_⟩ := Charged.shape R f hi
  let A := side R S U i
  have all (j) (hj : j ∈ U) (x) (hx : x ∈ A) : R.F.Adj j x := by
    by_cases e : i = j
    · subst j; exact (sideMem R hx).2.2
    by_contra na
    obtain ⟨a,_,b⟩ := Charged.diff R f hi hj e hx na
    exact no ⟨a,b⟩
  have cc : R.F.IsClique (↑(U ∪ A) : Set R.FVert) := by
    intro a ha b hb ne
    rcases mem_union.mp ha with a'|a' <;> rcases mem_union.mp hb with b'|b'
    · exact f.cl a' b' ne
    · exact all _ a' _ b'
    · exact (all _ b' _ a').symm
    exact cl a' b' ne
  have hk := cliqueBound R _ cc
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ ha hb => (sideMem R hb).2.1 ha),f.n] at hk
  have : (side R S U i).card + q R S i = 9 := Tri.count R f.toTri f.sub hi
  omega

private lemma Charged.seven {U S} (f : Charged R U S) {i} (hi : i ∈ U) :
    (side R S U i).card = 7 := by
  have := Tri.count R f.toTri f.sub hi
  have := (Charged.two R f hi).1
  omega

private lemma Charged.pick {U S} (f : Charged R U S) {i j} (hi : i ∈ U) (hj : j ∈ U)
    (ne : i ≠ j) : ∃ x ∈ side R S U i, ¬R.F.Adj j x := by
  by_contra! all
  let A := side R S U i
  have cl := (Charged.shape R f hi).2.2.1
  have cc : R.F.IsClique (↑(insert j (insert i A)) : Set R.FVert) := by
    intro a ha b hb h
    simp only [mem_coe,mem_insert] at ha hb
    have ij := f.cl hi hj ne
    rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb <;>
      first | exact (h rfl).elim | exact ij | exact ij.symm | exact all _ hb |
        exact (all _ ha).symm | exact (sideMem R hb).2.2 | exact (sideMem R ha).2.2.symm |
        exact cl ha hb h
  have nn (k) (hk : k ∈ U) : k ∉ A := fun h => (sideMem R h).2.1 hk
  have h := cliqueBound R _ cc
  rw [card_insert_of_notMem (by simp [ne.symm,nn _ hj]),card_insert_of_notMem (nn _ hi),
    show A.card = 7 from Charged.seven R f hi] at h
  omega


private lemma Charged.sep {U S} (f : Charged R U S) {i j x}
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (hx : x ∈ side R S U i) (na : ¬R.F.Adj j x)
    {y} (hy : y ∈ side R S U j) : ¬ R.F.Adj x y := by
  intro xy
  obtain ⟨xs,xn,ix⟩ := sideMem R hx
  obtain ⟨ys,yn,jy⟩ := sideMem R hy
  have nx : j ≠ x := by rintro rfl; contradiction
  have h4 : 4 ≤ S.card := by have := f.large; omega
  have hp := Frame.top13 R f.toFrame
  obtain ⟨qi,qx,top⟩ := Charged.diff R f hi hj ne hx na
  have qj := (Charged.two R f hj).1
  have qy := ((Charged.shape R f hj).2.2.2 y hy)
  have hf := markDup R h4 hp (f.sub hi) (f.sub hj) xs (f.cu _ hi) (f.cl hi hj ne) ix nx na
    ys (by rintro rfl; contradiction) jy xy qi qj qx (by omega)
  have marks := insert_subset (f.sub hj) (singleton_subset_iff.mpr xs)
  let T := S \ {j,x}
  have d := delta R marks
  simp [nx,qj,qx] at d
  have up : R.piPot T ≤ 21 := by unfold T; omega
  obtain ⟨A,ha,B,hb,ib,hc,le,out,_⟩ := obstruction R (erase_subset _ _) hf (by
    intro k hk
    have := bound R h4 hp (mem_sdiff.mp (mem_erase.mp hk).2).1
    rw [qdiff R marks,twoDeg _ nx]
    split_ifs <;> omega)
  have im : i ∈ B := ib (by simp [f.sub hi,ne,ix.ne])
  have sub : U.erase j ⊆ A := by
    intro k hk
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    apply hb
    by_cases e : i = k
    · rwa [← e]
    exact spread R hc im (mem_sdiff.mpr ⟨f.sub hk,by
      simp [kj,show k ≠ x by rintro rfl; contradiction]⟩) (f.cu _ hk) (f.cl hi hk e)
  have n : (U.erase j).card = 2 := by rw [card_erase_of_mem hj,f.n]
  have size := card_le_card sub
  have := (lower R A).2.1 (by omega)
  have := (lower R A).2.2.1
  unfold T at up
  have eq := eq_of_subset_of_card_le sub (by omega)
  have ya := out y (by simp [ys,jy.ne.symm,xy.ne.symm]) (by
    simp [qdiff R marks,twoDeg _ nx,jy,xy]) (by omega)
  rw [← eq] at ya
  exact yn (mem_erase.mp ya).2

private lemma Charged.separate {U S} (f : Charged R U S) {i j}
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) :
    Disjoint (side R S U i) (side R S U j) ∧
    IsAnticomplete R.F (side R S U i : Set R.FVert) (side R S U j : Set R.FVert) := by
  have dis : Disjoint (side R S U i) (side R S U j) := by
    obtain ⟨x,hx,na⟩ := Charged.pick R f hi hj ne
    refine disjoint_left.mpr fun y yi yj => Charged.sep R f hi hj ne hx na yj ?_
    exact (Charged.shape R f hi).2.2.1 hx yi (fun e => na (e.symm ▸ (sideMem R yj).2.2))
  refine ⟨dis,fun x hx y hy => Charged.sep R f hi hj ne hx ?_ hy⟩
  exact fun jx => disjoint_left.mp dis hx (mem_filter.mpr ⟨(mem_filter.mp hx).1,jx⟩)

private lemma Charged.six {U S} (f : Charged R U S) {i} (hi : i ∈ U) :
    6 ≤ ((side R S U i).filter fun v => 3 ≤ R.cDemand v).card := by
  obtain ⟨j,hj,ij⟩ := someOther R (show 2 ≤ U.card by rw [f.n]; decide) hi
  obtain ⟨k,hk,jk⟩ := someOther R (show 2 ≤ (U.erase i).card by rw [card_erase_of_mem hi,f.n])
    (mem_erase.mpr ⟨ij.symm,hj⟩)
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  obtain ⟨x,hx,na⟩ := Charged.pick R f hj hk jk
  obtain ⟨xs,xn,jx⟩ := sideMem R hx
  have kx : k ≠ x := by rintro rfl; contradiction
  have h4 : 4 ≤ S.card := by have := f.large; omega
  have hp := Frame.top13 R f.toFrame
  obtain ⟨qj,qx,top⟩ := Charged.diff R f hj hk jk hx na
  have qk := (Charged.two R f hk).1
  have hf := marked R h4 hp (f.sub hj) (f.sub hk) xs (f.cu _ hj) (f.cl hj hk jk) jx kx na (by omega)
  have marks := insert_subset (f.sub hk) (singleton_subset_iff.mpr xs)
  let T := S \ {k,x}
  have d := delta R marks
  have ed : inducedEdges R.F {k,x} = 0 := by
    have hd := sum_degIn R.F {k,x}
    simp [twoDeg R.F kx,kx,na,show ¬R.F.Adj x k from fun e => na e.symm] at hd
    omega
  simp [kx,qk,qx,ed] at d
  have pt : R.piPot T = 21 := by unfold T; omega
  have jt : j ∈ T := by simp [T,f.sub hj,jk,jx.ne]
  have it : i ∈ T := by simp [T,f.sub hi,ki.symm,show i ≠ x by rintro rfl; contradiction]
  obtain ⟨W,wf,good,⟨Z,zw,bad⟩,J,g,card,H,edges,inj,charge,demand⟩ :=
    core R hf (fun a ha => by
      have := bound R h4 hp (mem_sdiff.mp (mem_erase.mp ha).2).1
      refine ⟨?_,qMono R (erase_subset _ _) _⟩
      rw [qdiff R marks,twoDeg _ kx]
      split_ifs <;> omega)
  have wt : W ⊆ T := wf.trans (erase_subset _ _)
  have jw : j ∉ W := fun e => (mem_erase.mp (wf e)).1 rfl
  have iw : i ∉ W := by
    intro h
    have hh : 11 ≤ degIn R.F W i + q R T i := good i h
    have := degIn_sdiff R.F wt i
    have := touch R (mem_sdiff.mpr ⟨jt,jw⟩) (f.cl hi hj ij)
    have := qeq R T i
    have : R.cDemand i = 1 := f.cu _ hi
    omega
  have sub : ({i,j} : Finset R.FVert) ⊆ T \ W :=
    insert_subset (mem_sdiff.mpr ⟨it,iw⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨jt,jw⟩))
  have zt := zw.trans wt
  have zz := delta R zt
  rw [← Nat.cast_sum] at zz
  change 12 + 6 * Z.card ≤ inducedEdges R.F Z + ∑ v ∈ Z, q R T v at bad
  have hsub := sub.trans (sdiff_subset_sdiff (Subset.refl _) zw)
  have n := card_le_card hsub
  rw [card_pair ij] at n
  have := (lower R (T \ Z)).2.1 n
  have := (lower R (T \ Z)).2.2.1
  have eq := eq_of_subset_of_card_le hsub (by rw [card_pair ij]; omega)
  have eqw := Subset.antisymm sub ((sdiff_subset_sdiff (Subset.refl T) zw).trans eq.ge)
  have sz : 9 ≤ J.fVerts.card := by
    have h1 := Charged.seven R f hi
    have h2 := Charged.seven R f hj
    have c := card_le_card (show side R S U i ∪ side R S U j ⊆ S from
      union_subset (fun _ h => (sideMem R h).1) (fun _ h => (sideMem R h).1))
    rw [card_union_of_disjoint (Charged.separate R f hi hj ij).1,h1,h2] at c
    have ct : T.card = S.card - 2 := by unfold T; rw [card_sdiff_of_subset marks,card_pair kx]
    have cw := card_sdiff_of_subset wt
    rw [← eqw,card_pair ij] at cw
    omega
  have jh : J.H = 12 := by
    have h := delta R wt
    rw [← eqw] at h
    rw [← eq] at zz
    change J.H = (inducedEdges R.F W : ℤ) + (∑ v ∈ W, (q R T v : ℤ)) - 6 * W.card at H
    rw [← eq] at ‹9 ≤ R.piPot (T \ Z)›
    omega
  let A := side R S U i
  have unit (y) (hy : y ∈ A) (hy' : R.cDemand y < 3) :
      ∃ v : W, v.val = y ∧ J.IsCUnit (g v) ∧ 2 ≤ J.charge (g v) := by
    obtain ⟨ys,yn,iy⟩ := sideMem R hy
    have nt : y ≠ x := fun e => disjoint_left.mp (Charged.separate R f hi hj ij).1 hy (e.symm ▸ hx)
    have yt : y ∈ T := by simp [T,ys,nt,show y ≠ k by rintro rfl; contradiction]
    have yw : y ∈ W := by
      by_contra h
      have := mem_sdiff.mpr ⟨yt,h⟩
      rw [← eqw,mem_insert,mem_singleton] at this
      rcases this with rfl|rfl <;> contradiction
    let v : W := ⟨y,yw⟩
    have qy : 2 ≤ q R T y := by
      rw [← (Charged.two R f hi).1]
      exact ((Charged.shape R f hi).2.2.2 _ hy).trans (qMono R sdiff_subset _)
    refine ⟨v,rfl,?_,by rw [charge]; exact qy⟩
    have pos : 1 ≤ J.cDemand (g v) := J.pos_demands _
    unfold ProperChargedRestriction.IsCUnit
    rw [demand] at pos ⊢
    change 1 ≤ (degIn R.F W y : ℤ) + q R T y - 10 at pos
    change (degIn R.F W y : ℤ) + q R T y - 10 = _
    have := qeq R T y
    have := degIn_sdiff R.F wt y
    have := touch R (mem_sdiff.mpr ⟨it,iw⟩) iy.symm
    omega
  have small : (A.filter (fun v => ¬3 ≤ R.cDemand v)).card ≤ 1 := by
    by_contra! gt
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp gt
    obtain ⟨ha,la⟩ := mem_filter.mp ha
    obtain ⟨hb,lb⟩ := mem_filter.mp hb
    obtain ⟨v,rfl,cv,va⟩ := unit a ha (by omega)
    obtain ⟨w,rfl,cw,_⟩ := unit b hb (by omega)
    have vw := (edges v w).mpr ((Charged.shape R f hi).2.2.1 ha hb ne)
    have := ((excess_thirteen_no_unit_k8_and_edge_charge M J sz (by omega)).2 jh).1 _ _ cv cw vw
    omega
  have cnt := card_filter_add_card_filter_not (s := A) (fun v => 3 ≤ R.cDemand v)
  rw [show A.card = 7 from Charged.seven R f hi] at cnt
  change 6 ≤ (A.filter _).card
  omega


private lemma makeTri {a b c} (ca : R.IsCUnit a) (cb : R.IsCUnit b) (cc : R.IsCUnit c)
    (ab : R.F.Adj a b) (bc : R.F.Adj b c) (ac : R.F.Adj a c) : Tri R {a,b,c} := by
  refine ⟨by simp [ab.ne,ac.ne,bc.ne],by simp [ca,cb,cc],?_⟩
  intro i hi j hj ne
  simp only [mem_coe,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | contradiction | assumption | exact ab.symm | exact ac.symm | exact bc.symm

private lemma triangle :
    (R.H ≤ 13 → 9 ≤ R.fVerts.card →
      ∀ u₁ u₂ u₃ : R.FVert,
        R.IsCUnit u₁ → R.IsCUnit u₂ → R.IsCUnit u₃ →
        R.F.Adj u₁ u₂ → R.F.Adj u₂ u₃ → R.F.Adj u₁ u₃ →
        ((R.charge u₁ = 0 ∧ R.charge u₂ = 0 ∧ R.charge u₃ = 0 ∧
          ∀ s : R.FVert, s ∉ ({u₁, u₂, u₃} : Finset R.FVert) →
            1 + (({u₁, u₂, u₃} : Finset R.FVert).filter (R.F.Adj s)).card ≤ R.cDemand s) ∨
         (∃ (X : Finset R.FVert) (A₁ A₂ A₃ : Finset R.FVert),
            ({u₁, u₂, u₃} : Finset R.FVert) ⊂ X ∧
            9 ≤ X.card ∧ R.piPot X = 13 ∧
            A₁ ⊆ X ∧ A₂ ⊆ X ∧ A₃ ⊆ X ∧
            A₁.card = 7 ∧ A₂.card = 7 ∧ A₃.card = 7 ∧
            Disjoint A₁ A₂ ∧ Disjoint A₂ A₃ ∧ Disjoint A₁ A₃ ∧
            R.F.IsClique (A₁ : Set R.FVert) ∧
            R.F.IsClique (A₂ : Set R.FVert) ∧
            R.F.IsClique (A₃ : Set R.FVert) ∧
            IsAnticomplete R.F (A₁ : Set R.FVert) (A₂ : Set R.FVert) ∧
            IsAnticomplete R.F (A₂ : Set R.FVert) (A₃ : Set R.FVert) ∧
            IsAnticomplete R.F (A₁ : Set R.FVert) (A₃ : Set R.FVert) ∧
            (∀ s ∈ A₁, s ∉ ({u₁, u₂, u₃} : Finset R.FVert) ∧ R.F.Adj u₁ s) ∧
            (∀ s ∈ A₂, s ∉ ({u₁, u₂, u₃} : Finset R.FVert) ∧ R.F.Adj u₂ s) ∧
            (∀ s ∈ A₃, s ∉ ({u₁, u₂, u₃} : Finset R.FVert) ∧ R.F.Adj u₃ s) ∧
            6 ≤ (A₁.filter (fun s => 3 ≤ R.cDemand s)).card ∧
            6 ≤ (A₂.filter (fun s => 3 ≤ R.cDemand s)).card ∧
            6 ≤ (A₃.filter (fun s => 3 ≤ R.cDemand s)).card))) := by
  intro hh hn a b c ca cb cc ab bc ac
  let U : Finset R.FVert := {a,b,c}
  have t : Tri R U := makeTri R ca cb cc ab bc ac
  have ha : a ∈ U := by simp [U]
  have hb : b ∈ U := by simp [U]
  have hc : c ∈ U := by simp [U]
  obtain ⟨S,_,m,_⟩ := chooseSmall R (subset_univ U) (by rw [size,t.n]; omega)
    (by rw [total,Tri.pot R t]; omega)
  have f : Frame R U S := ⟨t,m,triLarge R t m hn hh⟩
  by_cases he : q R S a = 0
  · obtain ⟨z,h⟩ := Frame.zero R f ha he
    exact .inl ⟨z _ ha,z _ hb,z _ hc,h⟩
  have g : Charged R U S := ⟨f,fun i hi => by rw [Frame.equal R f hi ha]; omega⟩
  have sub (i) : side R S U i ⊆ S := fun _ h => (sideMem R h).1
  have ext (i) : ∀ s ∈ side R S U i, s ∉ U ∧ R.F.Adj i s := fun _ h => (sideMem R h).2
  obtain ⟨dab,eab⟩ := Charged.separate R g ha hb ab.ne
  obtain ⟨dbc,ebc⟩ := Charged.separate R g hb hc bc.ne
  obtain ⟨dac,eac⟩ := Charged.separate R g ha hc ac.ne
  exact .inr ⟨S,side R S U a,side R S U b,side R S U c,
    ⟨f.sub,fun h => f.lt.not_ge (card_le_card h)⟩,f.large,(Charged.two R g ha).2,
    sub a,sub b,sub c,Charged.seven R g ha,Charged.seven R g hb,Charged.seven R g hc,
    dab,dbc,dac,(Charged.shape R g ha).2.2.1,(Charged.shape R g hb).2.2.1,
    (Charged.shape R g hc).2.2.1,eab,ebc,eac,ext a,ext b,ext c,
    Charged.six R g ha,Charged.six R g hb,Charged.six R g hc⟩



/-! ### Removing a residual unit triangle

In the zero-charge alternative, minimize the potential among the strict
supersets of the triangle. A nonedge on one side releases the triangle,
leaving a restriction of excess at most thirteen. A unit bridging two
nonadjacent doubles on another side survives the minimization because
at least one endpoint has charge zero.
-/

namespace TriangleRelease

variable {U S : Finset R.FVert} {a b c i j r t : R.FVert}

set_option maxHeartbeats 1000000

private structure ZeroFrame (U S : Finset R.FVert) : Prop extends Frame R U S where
  z : ∀ i ∈ U, q R S i = 0
  strict : ∀ i ∉ U, 1 + ((U.filter (R.F.Adj i)).card : ℤ) ≤ R.cDemand i

private lemma light (h : ZeroFrame R U S) (hi : i ∈ U)
    (hr : r ∈ side R S U i) (ht : t ∈ side R S U i)
    (ne : r ≠ t) (na : ¬ R.F.Adj r t) : q R S r = 0 ∨ q R S t = 0 := by
  obtain ⟨rs,rn,ir⟩ := sideMem R hr
  obtain ⟨ts,tn,it⟩ := sideMem R ht
  have := Frame.out R h.toFrame rs rn
  have := Frame.out R h.toFrame ts tn
  have n := h.large
  obtain ⟨A,_,B,hb,ib,hc,hp⟩ := pairBound R (by omega) (Frame.top13 R h.toFrame)
    (h.sub hi) rs ts (h.cu i hi) ir it ne na (by omega)
  have ub := Tri.link R h.toTri B i hi ib (fun a _ ab b bh =>
    spread R hc ab (avoid R h.sub rn tn bh) (h.cu b bh))
  have := card_le_card (ub.trans hb)
  have := h.n
  have k := floor12 R (U := A) (by omega)
  have := Frame.top13 R h.toFrame
  omega

private lemma big (h : ZeroFrame R U S) (hi : i ∈ U)
    (hr : r ∈ side R S U i) (ht : t ∈ side R S U i)
    (ne : r ≠ t) (na : ¬ R.F.Adj r t) (q0 : q R S r = 0) : 14 ≤ S.card := by
  obtain ⟨rs,rn,ir⟩ := sideMem R hr
  have ts := (sideMem R ht).1
  have c := h.strict r rn
  have := card_pos.mpr (show (U.filter (R.F.Adj r)).Nonempty from
    ⟨i,mem_filter.mpr ⟨hi,ir.symm⟩⟩)
  have d := qeq R S r
  rw [degIn_card] at d
  have st : S.filter (R.F.Adj r) ⊆ S \ {r,t} := by
    intro a ha
    obtain ⟨u,e⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨u,by simp [e.ne',show a ≠ t by rintro rfl; exact na e]⟩
  have k := card_le_card st
  rw [card_sdiff_of_subset (insert_subset rs (singleton_subset_iff.mpr ts)),card_pair ne] at k
  omega

private lemma trim (h : ZeroFrame R U S) (hj : j ∈ U)
    (hr : r ∈ side R S U j) (ht : t ∈ side R S U j)
    (ne : r ≠ t) (na : ¬ R.F.Adj r t) :
    ∃ (W : Finset R.FVert) (J : ProperChargedRestriction M) (f : W → J.FVert),
      J.H ≤ 13 ∧ 9 ≤ J.fVerts.card ∧
      W = (S \ {r,t}) \ U ∧ Function.Injective f ∧
      (∀ a b, J.F.Adj (f a) (f b) ↔ R.F.Adj a.val b.val) ∧
      ∀ a, J.cDemand (f a) = R.cDemand a.val - (degIn R.F U a.val : ℤ) := by
  let T := S \ {r,t}
  have hp := Frame.top13 R h.toFrame
  have n := h.large
  have size14 : 14 ≤ S.card := (light R h hj hr ht ne na).elim
    (big R h hj hr ht ne na) (big R h hj ht hr ne.symm (mt Adj.symm na))
  obtain ⟨rs,rn,jr⟩ := sideMem R hr
  obtain ⟨ts,tn,jt⟩ := sideMem R ht
  have pair : ({r,t} : Finset _) ⊆ S := insert_subset rs (singleton_subset_iff.mpr ts)
  have qu := Frame.out R h.toFrame rs rn
  have qv := Frame.out R h.toFrame ts tn
  have sub : U ⊆ T := avoid R h.sub rn tn
  have top : R.piPot T ≤ 25 := by
    have := delta R pair
    simp [ne,T] at this ⊢
    omega
  have fail := marked R (by omega) hp (h.sub hj) rs ts (h.cu _ hj) jr jt ne na (by omega)
  have budget (v) (hv : v ∈ T.erase j) : q R T v ≤ 9 ∧ q R T v ≤ q R (T.erase j) v := by
    refine ⟨?_,by rw [← sdiff_singleton_eq_erase,qdiff R (singleton_subset_iff.mpr (sub hj))]; omega⟩
    have vS := (mem_sdiff.mp (mem_erase.mp hv).2).1
    have : q R S v ≤ 5 := by
      by_cases m : v ∈ U
      · rw [h.z v m]; decide
      · exact Frame.out R h.toFrame vS m
    unfold T
    rw [qdiff R pair,twoDeg _ ne]
    split_ifs <;> omega
  obtain ⟨W,wf,pos,⟨Z,zw,bad⟩,J,f,card,H,edges,inj,charge,dem⟩ := core R (p := q R T) fail budget
  have wt : W ⊆ T := wf.trans (erase_subset ..)
  have ut : U ⊆ T \ W := by
    intro u hu
    refine mem_sdiff.mpr ⟨sub hu,fun uw => ?_⟩
    have uj := (mem_erase.mp (wf uw)).1
    have := touch R (mem_sdiff.mpr ⟨sub hj,fun k => (mem_erase.mp (wf k)).1 rfl⟩ :
      j ∈ T \ W) (h.cl hu hj uj)
    have := pos _ uw
    have := qeq R T u
    have := degIn_sdiff R.F wt u
    have : R.cDemand u = 1 := h.cu _ hu
    omega
  have eq : U = T \ Z := by
    have us := ut.trans (sdiff_subset_sdiff (Subset.refl T) zw)
    apply eq_of_subset_of_card_le us
    by_contra! gt
    have ss : T \ Z ⊆ S := sdiff_subset.trans sdiff_subset
    have lt : (T \ Z).card < S.card := card_lt_card ⟨ss,fun hs =>
      (mem_sdiff.mp (mem_sdiff.mp (hs rs)).1).2 (by simp)⟩
    have := h.min _ ss us gt lt
    have e := delta R (zw.trans wt)
    have d := delta R pair
    rw [← Nat.cast_sum] at e
    simp [ne] at d
    change R.piPot S - R.piPot T = _ at d
    omega
  have uw : T \ W = U := eq_of_subset_of_card_le ((sdiff_subset_sdiff
    (Subset.refl T) zw).trans eq.ge) (card_le_card ut)
  have w : W = T \ U := by rw [← uw,Finset.sdiff_sdiff_eq_self wt]
  refine ⟨W,J,f,?_,?_,w,inj,edges,?_⟩
  · have e := delta R wt
    rw [uw,Tri.pot R h.toTri] at e
    omega
  · rw [card,w,card_sdiff_of_subset sub,show T = S \ {r,t} from rfl,
      card_sdiff_of_subset pair,card_pair ne,h.n]
    omega
  intro a
  rw [dem]
  have e := degIn_sdiff R.F wt a.val
  rw [uw] at e
  have := qeq R T a.val
  omega

def Joined (U : Finset R.FVert) (a b : R.FVert) :=
  R.F.Adj a b ∨ ∃ y, y ∉ U ∧ R.IsCUnit y ∧ R.F.Adj a y ∧ R.F.Adj b y

private def Near (U : Finset R.FVert) (i v : R.FVert) :=
  v ∉ U ∧ R.F.Adj i v ∧ R.cDemand v ≤ 2

private lemma zero_four (h : ZeroFrame R U S) (hi : i ∈ U) {d : R.FVert}
    (nd : [a,b,c,d].Nodup)
    (sub : ∀ v ∈ [a,b,c,d], Near R U i v)
    (ab : Joined R U a b) (bc : Joined R U b c)
    (last : Joined R U a d ∨ Joined R U b d ∨ Joined R U c d) : False := by
  obtain ⟨j,hj,ji⟩ := exists_mem_ne (show 1 < U.card by rw [h.n]; decide) i
  have n : 8 ≤ (side R S U j).card := by
    have := Tri.count R h.toTri h.sub hj
    rw [h.z _ hj] at this
    omega
  obtain ⟨r,hr,t,ht,rt,nrt⟩ := gap R n (fun _ e => (sideMem R e).2.2)
  obtain ⟨W,J,f,hh,hn,w,inj,edges,dem⟩ := trim R h hj hr ht rt nrt
  have retained {u} (hu : Near R U i u) : u ∈ W ∧ R.cDemand u ≤ 1 + degIn R.F U u := by
    have small := hu.2.2
    have miss : ¬ R.F.Adj j u := by
      intro e
      have k := h.strict u hu.1
      have : 1 < (U.filter (R.F.Adj u)).card := one_lt_card.mpr
        ⟨j,mem_filter.mpr ⟨hj,e.symm⟩,i,mem_filter.mpr ⟨hi,hu.2.1.symm⟩,ji⟩
      omega
    have ur : u ≠ r := fun e => miss (e.symm ▸ (sideMem R hr).2.2)
    have ut : u ≠ t := fun e => miss (e.symm ▸ (sideMem R ht).2.2)
    have := touch R hi hu.2.1.symm
    rw [w]
    exact ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(allNbr R (h.z _ hi)).2 _ hu.2.1,
      by simp [ur,ut]⟩,hu.1⟩,by omega⟩
  let L := J.F.induce (J.cUnits : Set J.FVert)
  have small (v : W) (e : R.cDemand v.val ≤ 1 + degIn R.F U v.val) :
      f v ∈ J.cUnits := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have := J.pos_demands (f v)
    change 1 ≤ J.cDemand (f v) at this
    change J.cDemand (f v) = 1
    rw [dem] at this ⊢
    omega
  let g (u) (hu : Near R U i u) : {v // v ∈ J.cUnits} :=
    ⟨f ⟨u,(retained hu).1⟩,small _ (retained hu).2⟩
  have adj {a b : {v // v ∈ J.cUnits}} (e : J.F.Adj a.val b.val) :
      L.connectedComponentMk a = L.connectedComponentMk b :=
    ConnectedComponent.connectedComponentMk_eq_of_adj (G := L) e
  have sid {u} (hu : Near R U i u) : u ∈ side R S U i :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(allNbr R (h.z _ hi)).2 _ hu.2.1,hu.1⟩,hu.2.1⟩
  have reach {u v} (hu : Near R U i u) (hv : Near R U i v) (e : Joined R U u v) :
      L.connectedComponentMk (g _ hu) = L.connectedComponentMk (g _ hv) := by
    by_cases uv : u = v
    · subst v; rfl
    by_cases k : R.F.Adj u v
    · exact adj ((edges ..).mpr k)
    obtain ⟨y,yu,cy,uy,vy⟩ := e.resolve_left k
    have ys := (light R h hi (sid hu) (sid hv) uv k).elim
      (fun qu => (allNbr R qu).2 _ uy) (fun qv => (allNbr R qv).2 _ vy)
    have no : ¬R.F.Adj j y := by
      intro jy
      have := h.strict y yu
      have := card_pos.mpr (show (U.filter (R.F.Adj y)).Nonempty from
        ⟨j,mem_filter.mpr ⟨hj,jy.symm⟩⟩)
      change R.cDemand y = 1 at cy
      omega
    have yr : y ≠ r := fun e => no (e.symm ▸ (sideMem R hr).2.2)
    have yt : y ≠ t := fun e => no (e.symm ▸ (sideMem R ht).2.2)
    have yw : y ∈ W := by simp [w,ys,yr,yt,yu]
    let Y : {v // v ∈ J.cUnits} := ⟨f ⟨y,yw⟩,small ⟨y,yw⟩
      (by simp [show R.cDemand y = 1 from cy])⟩
    exact (adj (a := g _ hu) (b := Y) ((edges ..).mpr uy)).trans
      (adj (a := g _ hv) (b := Y) ((edges ..).mpr vy)).symm
  let A := g a (sub a (by simp))
  let B := g b (sub b (by simp))
  let E := g c (sub c (by simp))
  let F := g d (sub d (by simp))
  have stepB : L.connectedComponentMk A = L.connectedComponentMk B := reach (sub _ (by simp)) (sub _ (by simp)) ab
  have stepC : L.connectedComponentMk A = L.connectedComponentMk E := stepB.trans (reach (sub _ (by simp)) (sub _ (by simp)) bc)
  have stepF : L.connectedComponentMk A = L.connectedComponentMk F := by
    rcases last with e|e|e
    · exact reach (sub _ (by simp)) (sub _ (by simp)) e
    · exact stepB.trans (reach (sub _ (by simp)) (sub _ (by simp)) e)
    · exact stepC.trans (reach (sub _ (by simp)) (sub _ (by simp)) e)
  have k := (excess_thirteen_unit_component_le_three M J hn hh).1 (L.connectedComponentMk A)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at k
  have le := card_le_card (show ({A,B,E,F} : Finset _) ⊆
      univ.filter (fun u => L.connectedComponentMk u = L.connectedComponentMk A) by
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter,mem_univ,and_self,stepB.symm,stepC.symm,stepF.symm])
  have n : ({A,B,E,F} : Finset _).card = 4 := by
    simp at nd
    simp [A,B,E,F,g,inj.eq_iff,nd.1.1,nd.1.2.1,nd.1.2.2,nd.2.1.1,nd.2.1.2,nd.2.2]
  exact (by decide : ¬ 4 ≤ 3) (n ▸ le.trans k)

/-- Four linked residual doubles on one side of the triangle force three
    disjoint sets of six or more exterior contacts of demand at least three. -/
theorem four_contacts (hn : 9 ≤ R.fVerts.card) (hh : R.H ≤ 13)
    (U : Finset R.FVert) (n : U.card = 3) (cu : ∀ u ∈ U, R.IsCUnit u)
    (cl : R.F.IsClique (U : Set R.FVert))
    (i : R.FVert) (hi : i ∈ U) (a b c d : R.FVert) (nd : [a,b,c,d].Nodup)
    (sub : ∀ v ∈ [a,b,c,d], v ∉ U ∧ R.F.Adj i v ∧ R.cDemand v ≤ 2)
    (ab : Joined R U a b) (bc : Joined R U b c)
    (last : Joined R U a d ∨ Joined R U b d ∨ Joined R U c d) :
    ∃ u ∈ U, ∃ v ∈ U, ∃ w ∈ U, ∃ A B K : Finset R.FVert,
      Disjoint A B ∧ Disjoint B K ∧ Disjoint A K ∧
      (∀ y ∈ A, R.F.Adj u y) ∧ (∀ y ∈ B, R.F.Adj v y) ∧ (∀ y ∈ K, R.F.Adj w y) ∧
      6 ≤ (A.filter (fun y => 3 ≤ R.cDemand y)).card ∧
      6 ≤ (B.filter (fun y => 3 ≤ R.cDemand y)).card ∧
      6 ≤ (K.filter (fun y => 3 ≤ R.cDemand y)).card := by
  have tr : Tri R U := Tri.mk n cu cl
  obtain ⟨S,_,m,_⟩ := chooseSmall R (subset_univ U)
    (by rw [size,n]; omega) (by rw [total,Tri.pot R tr]; omega)
  have large := triLarge R tr m hn hh
  have f : Frame R U S := Frame.mk tr m large
  by_cases he : q R S i = 0
  · exact (zero_four R ⟨f,fun j hj =>
      (Frame.equal R f hj hi).trans he,(Frame.zero R f hi he).2⟩ hi nd sub ab bc last).elim
  have g : Charged R U S := Charged.mk f (fun j hj => by rw [Frame.equal R f hj hi]; omega)
  obtain ⟨u,v,w,uv,uw,vw,e⟩ := card_eq_three.mp n
  have hu : u ∈ U := by simp [e]
  have hv : v ∈ U := by simp [e]
  have hw : w ∈ U := by simp [e]
  exact ⟨u,hu,v,hv,w,hw,
    (side R S U u), (side R S U v), (side R S U w),
    (Charged.separate R g hu hv uv).1, (Charged.separate R g hv hw vw).1,
    (Charged.separate R g hu hw uw).1,
    (fun _ e => (sideMem R e).2.2), (fun _ e => (sideMem R e).2.2),
    (fun _ e => (sideMem R e).2.2),
    (Charged.six R g hu), (Charged.six R g hv), (Charged.six R g hw)⟩

end TriangleRelease

set_option maxHeartbeats 16000000 in
private lemma pawRow3 {A : Type*} (a b e c d : A)
    (ae : a ≠ e) (be : b ≠ e) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (ec : e ≠ c) (ed : e ≠ d) (cd : c ≠ d) (ab : a ≠ b)
    (all : ∀ i, i = a ∨ i = b ∨ i = e ∨ i = c ∨ i = d) :
    ∃ t : A →₀ ℕ, ( (X a - X c) * (X a - X d) * (X b - X c) * (X b - X d) * (X e - X c) * (X e - X d) * (X c - X d) * (X a - X b) : MvPolynomial A ℚ).coeff t ≠ 0 ∧ 1 ≤ t a ∧ 1 ≤ t b ∧ 1 ≤ t e ∧ 3 ≤ t c ∧ 1 ≤ t d := by
  classical
  have eq (m n : A →₀ ℕ) : m = n ↔ m a = n a ∧ m b = n b ∧ m e = n e ∧ m c = n c ∧ m d = n d := by
    constructor
    · rintro rfl; simp
    · rintro ⟨ha,hb,he,hc,hd⟩
      ext i
      rcases all i with rfl|rfl|rfl|rfl|rfl <;> assumption
  refine ⟨Finsupp.single a 2 + Finsupp.single b 1 + Finsupp.single e 1 + Finsupp.single c 3 + Finsupp.single d 1,?_,by simp [ae,ae.symm,be,be.symm,ac,ac.symm,ad,ad.symm,bc,bc.symm,bd,bd.symm,ec,ec.symm,ed,ed.symm,cd,cd.symm,ab,ab.symm]⟩
  simp only [mul_sub,sub_mul,X,monomial_mul_monomial,
    AddMonoidAlgebra.coeff_sub_apply,coeff_monomial]
  norm_num [eq,Finsupp.single_apply,ae,ae.symm,be,be.symm,ac,ac.symm,ad,ad.symm,bc,bc.symm,bd,bd.symm,ec,ec.symm,ed,ed.symm,cd,cd.symm,ab,ab.symm]

set_option maxHeartbeats 2400000 in
private lemma pawPay3 {A : Type*} [Fintype A] (G : SimpleGraph A) (a b e c d : A)
    (ae : a ≠ e) (aen : ¬G.Adj a e) (be : b ≠ e) (ben : ¬G.Adj b e)
    (ac : G.Adj a c) (ad : G.Adj a d) (bc : G.Adj b c) (bd : G.Adj b d) (ec : G.Adj e c) (ed : G.Adj e d) (cd : G.Adj c d) (ab : G.Adj a b) (all : ∀ i, i = a ∨ i = b ∨ i = e ∨ i = c ∨ i = d)
    (ω : EdgeOrientation G) :
    ∃ t : A →₀ ℕ, (graphPolynomial G ω).coeff t ≠ 0 ∧ 1 ≤ t a ∧ 1 ≤ t b ∧ 1 ≤ t e ∧ 3 ≤ t c ∧ 1 ≤ t d := by
  classical
  let p (e : G.edgeSet) : MvPolynomial A ℚ :=
    X (ω.chooseDart e).fst - X (ω.chooseDart e).snd
  have sign (x y : A) (h : G.Adj x y) : ∃ z : ℚ, z ≠ 0 ∧
      p ⟨s(x,y),h⟩ = C z * (X x - X y) := by
    have he : s((ω.chooseDart ⟨s(x,y),h⟩).fst,(ω.chooseDart ⟨s(x,y),h⟩).snd) = s(x,y) :=
      ω.edge_eq _
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨1,one_ne_zero,by simp [p,h₁,h₂]⟩
    · exact ⟨-1,by simp,by simp [p,h₁,h₂]⟩
  have sub (x y : G.edgeSet) : x = y ↔ x.val = y.val := Subtype.ext_iff
  have he : (univ : Finset G.edgeSet) =
      {⟨s(a,c),ac⟩,⟨s(a,d),ad⟩,⟨s(b,c),bc⟩,⟨s(b,d),bd⟩,⟨s(e,c),ec⟩,⟨s(e,d),ed⟩,⟨s(c,d),cd⟩,⟨s(a,b),ab⟩} := by
    ext i
    obtain ⟨i,hi⟩ := i
    induction i using Sym2.ind with
    | _ x y =>
      have hh : G.Adj x y := hi
      have hne := hh.ne
      simp only [mem_univ,true_iff,mem_insert,mem_singleton,sub,Sym2.eq_iff]
      have := all x
      have := all y
      grind [Adj.symm]
  obtain ⟨z0,h0,e0⟩ := sign a c ac
  obtain ⟨z1,h1,e1⟩ := sign a d ad
  obtain ⟨z2,h2,e2⟩ := sign b c bc
  obtain ⟨z3,h3,e3⟩ := sign b d bd
  obtain ⟨z4,h4,e4⟩ := sign e c ec
  obtain ⟨z5,h5,e5⟩ := sign e d ed
  obtain ⟨z6,h6,e6⟩ := sign c d cd
  obtain ⟨z7,h7,e7⟩ := sign a b ab
  obtain ⟨t,hn,ht⟩ := pawRow3 a b e c d ae be ac.ne ad.ne bc.ne bd.ne ec.ne ed.ne cd.ne ab.ne all
  refine ⟨t,?_,ht⟩
  change (∏ e, p e).coeff t ≠ 0
  rw [he,prod_insert,prod_insert,prod_insert,prod_insert,prod_insert,prod_insert,prod_insert,prod_singleton,e0,e1,e2,e3,e4,e5,e6,e7]
  · have hm ( y0 y1 y2 y3 y4 y5 y6 y7 : MvPolynomial A ℚ) : C z0 * y0 * (C z1 * y1 * (C z2 * y2 * (C z3 * y3 * (C z4 * y4 * (C z5 * y5 * (C z6 * y6 * (C z7 * y7))))))) =
        C (z0*z1*z2*z3*z4*z5*z6*z7) * (y0*y1*y2*y3*y4*y5*y6*y7) := by
      simp only [map_mul]
      ac_rfl
    rw [hm,coeff_C_mul]
    exact mul_ne_zero (by simp [h0,h1,h2,h3,h4,h5,h6,h7]) hn
  all_goals simp [sub,ae,ae.symm,be,be.symm,ac.ne,ac.ne.symm,ad.ne,ad.ne.symm,bc.ne,bc.ne.symm,bd.ne,bd.ne.symm,ec.ne,ec.ne.symm,ed.ne,ed.ne.symm,cd.ne,cd.ne.symm,ab.ne,ab.ne.symm]

private lemma paw3 (a b e c d : R.FVert)
    (ae : a ≠ e) (aen : ¬R.F.Adj a e) (be : b ≠ e) (ben : ¬R.F.Adj b e)
    (ac : R.F.Adj a c) (ad : R.F.Adj a d) (bc : R.F.Adj b c) (bd : R.F.Adj b d) (ec : R.F.Adj e c) (ed : R.F.Adj e d) (cd : R.F.Adj c d) (ab : R.F.Adj a b)
    (ua : R.IsCUnit a) (ub : R.IsCUnit b) (ue : R.IsCUnit e) (ud : R.IsCUnit d) :
    4 ≤ R.cDemand c := by
  by_contra! h
  let U : Finset R.FVert := {a,b,e,c,d}
  let ia : U := ⟨a,by simp [U]⟩
  let ib : U := ⟨b,by simp [U]⟩
  let ie : U := ⟨e,by simp [U]⟩
  let ic : U := ⟨c,by simp [U]⟩
  let id : U := ⟨d,by simp [U]⟩
  apply R.nonpaying U
  refine ⟨⟨a,ia.property⟩,fun ω => ?_⟩
  have all (i : U) : i = ia ∨ i = ib ∨ i = ie ∨ i = ic ∨ i = id := by
    have hi := i.property
    simp only [U,mem_insert,mem_singleton] at hi
    exact hi.imp Subtype.ext (fun h => h.imp Subtype.ext (fun k => k.imp Subtype.ext (fun l => l.imp Subtype.ext Subtype.ext)))
  obtain ⟨t,hn,ta,tb,te,tc,td⟩ := pawPay3 (R.F.induce (U : Set R.FVert))
    ia ib ie ic id (fun h => ae (congrArg Subtype.val h)) aen (fun h => be (congrArg Subtype.val h)) ben ac ad bc bd ec ed cd ab all ω
  refine ⟨t,hn,fun i => ?_⟩
  change R.cDemand i.val ≤ _
  change R.cDemand a = 1 at ua
  change R.cDemand b = 1 at ub
  change R.cDemand e = 1 at ue
  change R.cDemand d = 1 at ud
  
  rcases all i with rfl|rfl|rfl|rfl|rfl <;> simp only [ia,ib,ie,ic,id] at * <;> omega


private structure Paw (T : Finset R.FVert) (z y : R.FVert) : Prop extends Tri R T where
  zm : z ∈ T
  yn : y ∉ T
  cy : R.IsCUnit y
  touchZ : ∀ i ∈ T, R.F.Adj y i ↔ i = z
  charge : 0 < R.charge z
  nodense : ¬ ∃ S : Finset R.FVert, T ⊆ S ∧ S.card = 8 ∧
    7 ≤ (S.filter R.IsCUnit).card ∧ 27 ≤ inducedEdges R.F S

private lemma Paw.edge {T z y} (p : Paw R T z y) : R.F.Adj y z :=
  (p.touchZ _ p.zm).mpr rfl

private lemma Paw.props {T z y} (p : Paw R T z y) :
    Linked R (insert y T) ∧ (∀ i ∈ insert y T, R.IsCUnit i) ∧
      ∀ i ∈ insert y T, ∃ j ∈ insert y T, R.F.Adj i j := by
  have us : T ⊆ insert y T := subset_insert _ _
  refine ⟨?_,?_,?_⟩
  · intro B v hv vb step
    have zb : z ∈ B := by
      rcases mem_insert.mp hv with rfl|hv
      · exact step _ (mem_insert_self ..) vb _ (us p.zm) (Paw.edge R p)
      exact Tri.link R p.toTri B v hv vb (fun a ha ab b hb => step a (us ha) ab b (us hb)) p.zm
    exact insert_subset (step _ (us p.zm) zb _ (mem_insert_self ..) (Paw.edge R p).symm)
      (Tri.link R p.toTri B z p.zm zb (fun a ha ab b hb => step a (us ha) ab b (us hb)))
  · simpa [p.cy] using p.cu
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact ⟨z,us p.zm,Paw.edge R p⟩
  obtain ⟨j,hj,e⟩ := Tri.nbr R p.toTri i hi
  exact ⟨j,us hj,e⟩

private lemma Paw.degree {T z y} (p : Paw R T z y) : degIn R.F (insert y T) y = 1 := by
  have eq : (insert y T).filter (R.F.Adj y) = {z} := by
    ext i
    rw [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|hi,h⟩
      · exact (h.ne rfl).elim
      exact (p.touchZ _ hi).mp h
    rintro rfl
    exact ⟨.inr p.zm,Paw.edge R p⟩
  rw [degIn_card,eq,card_singleton]

private lemma Paw.zpos {T z y} (p : Paw R T z y) (S) : 0 < q R S z := by
  have h := qMono R (subset_univ S) z
  rw [qUniv] at h
  exact p.charge.trans_le h

private lemma Paw.extend {T z y S} (p : Paw R T z y) (s : T ⊆ S)
    (lt : T.card < S.card) (hh : R.piPot S ≤ 13) :
    R.piPot S = 13 ∧ ∀ i ∈ T, q R S i ≤ 2 := by
  obtain ⟨A,as',m,hp⟩ := chooseSmall R s lt (by rw [Tri.pot R p.toTri]; omega)
  have n := p.n
  have h4 : 4 ≤ A.card := by have := m.lt; omega
  have h9 : 9 ≤ A.card := by
    by_contra! bad
    have h8 : A.card = 8 := by have := (lower R A).2.2.2 h4; omega
    have cnt := sum_le_sum (s := A) (g := R.cDemand)
      (f := fun j => 2 - if R.IsCUnit j then 1 else 0) (by
        intro i _
        have h : 1 ≤ R.cDemand i := R.pos_demands i
        unfold ProperChargedRestriction.IsCUnit; split <;> omega)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at cnt
    change (A.card : ℤ) * 2 - ((A.filter R.IsCUnit).card : ℤ) * 1 ≤ ∑ j ∈ A, R.cDemand j at cnt
    have := card_filter_le A R.IsCUnit
    have := hp.trans hh
    have edge := twice_edges_le R.F A
    rw [h8] at edge
    unfold ProperChargedRestriction.piPot at this
    exact p.nodense ⟨A,m.sub,h8,by omega,by omega⟩
  have f : Frame R T A := ⟨p.toTri,m,h9⟩
  have g : Charged R T A := ⟨f,fun i hi => by
    rw [Frame.equal R f hi p.zm]; exact Paw.zpos R p A⟩
  have := (Charged.two R g p.zm).2
  exact ⟨by omega,fun i hi => (qMono R as' i).trans_eq (Charged.two R g hi).1⟩

private lemma Paw.none {T z y S} (p : Paw R T z y) (s : insert y T ⊆ S)
    (zero : (side R S (insert y T) y).card = 0) : 16 ≤ R.piPot S := by
  have h := sideSize R s p.cy
  rw [Paw.degree R p] at h
  have e := erasePot R S y ((insert_subset_iff.mp s).1)
  have sub : T ⊆ S.erase y := fun j hj =>
    mem_erase.mpr ⟨fun eq => p.yn (eq ▸ hj),s (mem_insert_of_mem hj)⟩
  have n := card_le_card sub
  rw [p.n] at n
  have := floor12 R n
  omega

private structure WithLeaf (T S : Finset R.FVert) (z y : R.FVert) : Prop extends Paw R T z y where
  sub : insert y T ⊆ S
  top : R.piPot S ≤ 17
  ext : (side R S (insert y T) y).Nonempty
  min : ∀ A ⊆ S, insert y T ⊆ A → A.card < S.card →
    (side R A (insert y T) y).Nonempty → 17 < R.piPot A

private lemma WithLeaf.test {T S z y} (f : WithLeaf R T S z y) :
    (∀ i ∈ S, i ∉ insert y T → q R S i ≤ 5) ∧ q R S z ≤ q R S y ∧
    ∀ i ∈ insert y T, ∀ j ∈ side R S (insert y T) i, q R S i ≤ q R S j := by
  let U := insert y T
  obtain ⟨hl,cu,nbr⟩ := Paw.props R f.toPaw
  have sub := f.sub
  have top := f.top
  have bound (i) (hi : i ∈ S) (ni : i ∉ U) :
      q R S i ≤ 7 ∧ (5 < q R S i → (side R S U y).card ≤ 1) := by
    have sub' : U ⊆ S.erase i := fun j hj => mem_erase.mpr
      ⟨fun e => ni (e ▸ hj),sub hj⟩
    have h := erasePot R S i hi
    by_cases ex : (side R (S.erase i) U y).Nonempty
    · have := f.min _ (erase_subset _ _) sub' (card_erase_lt_of_mem hi) ex
      omega
    have := Paw.none R f.toPaw sub' (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ex))
    refine ⟨by omega,fun _ => card_le_one.mpr ?_⟩
    have eq (j) (hj : j ∈ side R S U y) : j = i := by
      obtain ⟨js,jn,yj⟩ := sideMem R hj
      by_contra ne
      exact ex ⟨j,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,js⟩,jn⟩,yj⟩⟩
    exact fun j hj k hk => (eq _ hj).trans (eq _ hk).symm
  have cap (i) (hi : i ∈ S) : q R S i ≤ 10 := by
    by_cases inn : i ∈ U
    · exact capUnit R sub cu nbr inn
    exact (bound _ hi inn).1.trans (by decide)
  have ge (i) (hi : i ∈ U) (j) (hj : j ∈ side R S U i) : q R S i ≤ q R S j := by
    obtain ⟨js,jn,ij⟩ := sideMem R hj
    by_contra! lt
    obtain ⟨A,ha,ua,hp⟩ := singleTest R sub hl cu nbr cap hi js jn
      (fun _ hs hn _ => (bound _ hs hn).1.trans (by decide)) ij lt
    have n := card_le_card ua
    rw [card_insert_of_notMem f.yn,f.n] at n
    have := floor12 R (U := A) (by omega)
    omega
  refine ⟨?_,?_,ge⟩
  · intro i hi ni
    by_contra! bad
    have hc := (bound _ hi ni).2 bad
    obtain ⟨j,hj⟩ := f.ext
    have := ge y (mem_insert_self ..) j hj
    have := (bound _ (sideMem R hj).1 (sideMem R hj).2.1).1
    have size := sideSize R sub f.cy
    rw [Paw.degree R f.toPaw] at size
    unfold U at hc
    omega
  by_contra! lt
  obtain ⟨A,_,ta,hp⟩ := singleTest R (insert_subset_iff.mp sub).2 (Tri.link R f.toTri)
    f.cu (Tri.nbr R f.toTri) cap f.zm (insert_subset_iff.mp sub).1 f.yn
    (fun _ hs hn ne => (bound _ hs (by simp [U,hn,ne])).1.trans (by decide))
    (Paw.edge R f.toPaw).symm lt
  have := floor12 R (U := A) (by rw [← f.n]; exact card_le_card ta)
  omega


private lemma WithLeaf.clique {T S z y} (f : WithLeaf R T S z y)
    {i} (hi : i ∈ insert y T) (pos : 0 < q R S i) :
    R.F.IsClique (side R S (insert y T) i : Set R.FVert) := by
  obtain ⟨hl,cu,nbr⟩ := Paw.props R f.toPaw
  obtain ⟨off,_,ge⟩ := WithLeaf.test R f
  have b : Block R (insert y T) S :=
    ⟨f.sub,hl,cu,nbr,fun _ hs hn => (off _ hs hn).trans (by decide)⟩
  intro a ha c hc ne
  by_contra na
  have pa := ge _ hi _ ha
  have pc := ge _ hi _ hc
  obtain ⟨as',an,_⟩ := sideMem R ha
  obtain ⟨cs,cn,_⟩ := sideMem R hc
  obtain ⟨A,am,ua,hp⟩ := pairTest R b hi ha hc ne na (by
    have := off a as' an; have := off c cs cn; omega)
  have top := f.top
  by_cases ex : (side R A (insert y T) y).Nonempty
  · have := f.min _ (am.trans sdiff_subset) ua
      (card_lt_card ⟨am.trans sdiff_subset,fun h => (mem_sdiff.mp (am (h as'))).2
        (mem_insert_self ..)⟩) ex
    omega
  have := Paw.none R f.toPaw ua (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ex))
  omega

private lemma WithLeaf.leaf {T S z y} (f : WithLeaf R T S z y) :
    let U := insert y T
    let A := side R S U y
    let K := insert y A
    q R S y = 3 ∧ A.card = 7 ∧ T ⊆ S \ K ∧ K ⊆ S ∧ R.piPot (S \ K) ≤ 13 ∧
    (∀ i ∈ A, 3 ≤ q R S i ∧ q R S i ≤ 4 ∧
      ∀ j ∈ A, j ≠ i → q R S i + q R S j ≤ 7) ∧
    (13 ≤ R.piPot (S \ K) → ∀ i ∈ A, q R S i = 3) := by
  intro U A K
  obtain ⟨off,cmp,ge⟩ := WithLeaf.test R f
  have ym : y ∈ U := mem_insert_self ..
  have pos := (Paw.zpos R f.toPaw S).trans_le cmp
  have cl := WithLeaf.clique R f ym pos
  have ks : K ⊆ S := insert_subset (f.sub ym) (fun _ hi => (sideMem R hi).1)
  have ck : R.F.IsClique (K : Set R.FVert) := by
    intro i hi j hj ne
    rcases mem_insert.mp hi with a|a <;> rcases mem_insert.mp hj with b|b
    · exact (ne (a.trans b.symm)).elim
    · subst i; exact (mem_filter.mp b).2
    · subst j; exact (mem_filter.mp a).2.symm
    exact cl a b ne
  have le (i) (hi : i ∈ K) : q R S y ≤ q R S i := by
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    exact ge _ ym _ hi
  have eq := sideSize R f.sub f.cy
  rw [Paw.degree R f.toPaw] at eq
  change A.card + 1 + _ = _ at eq
  have nk : K.card = A.card + 1 := card_insert_of_notMem (fun h => (mem_filter.mp h).2.ne rfl)
  have sub : T ⊆ S \ K := by
    intro i hi
    have iu : i ∈ U := mem_insert_of_mem hi
    refine mem_sdiff.mpr ⟨f.sub iu,fun hn => ?_⟩
    rcases mem_insert.mp hn with rfl|ha
    · exact f.yn hi
    exact (sideMem R ha).2.1 iu
  obtain ⟨j,hj⟩ := f.ext
  have up := (ge _ ym _ hj).trans (off _ (sideMem R hj).1 (sideMem R hj).2.1)
  have lp := floor12 R (U := S \ K) (by rw [← f.n]; exact card_le_card sub)
  have top := f.top
  obtain ⟨high,g⟩ := leafSize R ks ck le (by omega) (by omega)
  have gy := g (by omega) (by omega)
  have k8 : K.card = 8 := by omega
  have hd := delta R ks
  rw [clique_edges _ _ ck,k8,← Nat.cast_sum,show Nat.choose 8 2 = 28 by decide] at hd
  have one (i) (hi : i ∈ A) : q R S i + R.piPot (S \ K) ≤ 16 := by
    have im : i ∈ K := mem_insert_of_mem hi
    have sm := sum_le_sum (s := K.erase i) (f := fun _ => 3) (g := q R S)
      (fun _ h => gy ▸ le _ (mem_erase.mp h).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem im,k8] at sm
    have := add_sum_erase K (q R S) im
    omega
  refine ⟨gy,by omega,sub,ks,by omega,?_,?_⟩
  · intro i hi
    refine ⟨gy ▸ ge _ ym i hi,by have := one i hi; omega,?_⟩
    intro k hk ne
    have sub2 : ({k,i} : Finset R.FVert) ⊆ K :=
      insert_subset (mem_insert_of_mem hk) (singleton_subset_iff.mpr (mem_insert_of_mem hi))
    have hs := sum_le_sum (s := K \ {k,i}) (f := fun _ => 3) (g := q R S)
      (fun v hv => gy ▸ le _ (mem_sdiff.mp hv).1)
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub2,k8,card_pair ne] at hs
    rw [← sum_sdiff sub2,sum_insert (by simp [ne]),sum_singleton] at hd
    omega
  intro _ i hi
  have := ge _ ym i hi
  have := one i hi
  omega

private lemma WithLeaf.low {z a b y S} (f : WithLeaf R {z,a,b} S z y)
    (ab : R.F.Adj a b) (za : R.F.Adj z a) (zb : R.F.Adj z b) :
    2 ≤ q R S a ∧ 2 ≤ q R S b := by
  let T : Finset R.FVert := {z,a,b}
  let U := insert y T
  obtain ⟨off,_,_⟩ := WithLeaf.test R f
  obtain ⟨hl,cu,nbr⟩ := Paw.props R f.toPaw
  have bl : Block R U S := ⟨f.sub,hl,cu,nbr,fun _ hs hn => (off _ hs hn).trans (by decide)⟩
  have cy := f.cy
  have cz := f.cu z f.zm
  have top := f.top
  have test (i j) (hi : i ∈ T) (hj : j ∈ T) (zi : R.F.Adj z i)
      (zj : R.F.Adj z j) (ij : R.F.Adj i j) : 2 ≤ q R S i := by
    have iy : i ≠ y := fun e => f.yn (e ▸ hi)
    have jy : j ≠ y := fun e => f.yn (e ▸ hj)
    have yi : ¬ R.F.Adj y i := fun e => zi.ne ((f.touchZ _ hi).mp e).symm
    have im : i ∈ U := mem_insert_of_mem hi
    have sub : ({z,y,j} : Finset R.FVert) ⊆ S :=
      insert_subset (f.sub (mem_insert_of_mem f.zm)) (insert_subset (f.sub (mem_insert_self ..))
        (singleton_subset_iff.mpr (f.sub (mem_insert_of_mem hj))))
    have pos : 0 < q R S i := by
      by_contra! bad
      have zy := (Paw.edge R f.toPaw).symm
      have h : Star R z {y,j} := by
        have yj : ¬R.F.Adj y j := fun e => zj.ne ((f.touchZ _ hj).mp e).symm
        exact ⟨cz,by simp [cy,f.cu _ hj],by simp [zy,zj],
          by simp [yj,show ¬R.F.Adj j y from fun e => yj e.symm]⟩
      obtain ⟨l,u,n⟩ := Star.props R h (by simp)
      obtain ⟨A,_,ha,le⟩ := singleTest R sub l u n (Block.cap R bl)
        (mem_insert_self ..) (f.sub im) (by simp [zi.ne.symm,iy,ij.ne]) (by
          intro k hs kn ne
          have no : k ∉ U := by
            simp [U,T] at kn ⊢
            have : i = a ∨ i = b := by simpa [T,zi.ne.symm] using hi
            have : j = a ∨ j = b := by simpa [T,zj.ne.symm] using hj
            grind
          exact (off k hs no).trans (by decide)) zi (by have := Paw.zpos R f.toPaw S; omega)
      have hc := card_le_card ha
      rw [card_insert_of_notMem (by simp [zy.ne,zj.ne]),card_pair jy.symm] at hc
      have := floor12 R hc
      omega
    have cl := WithLeaf.clique R f im pos
    have count := sideSize R f.sub (f.cu _ hi)
    rw [degIn_card,filter_insert,ite_eq_right (show ¬R.F.Adj i y from fun e => yi e.symm),
      ← degIn_card,inClique R f.cl hi,f.n] at count
    by_contra! bad
    obtain ⟨r,hr,s,hs,ne,na⟩ := gap R
      (show 8 ≤ (side R S (insert y {z,a,b}) i).card by omega)
      (fun _ h => (sideMem R h).2.2)
    exact na (cl hr hs ne)
  exact ⟨test a b (by simp [T]) (by simp [T]) za zb ab,
    test b a (by simp [T]) (by simp [T]) zb za ab.symm⟩


private lemma commonSeven {α : Type*} [DecidableEq α] {A B C D E : Finset α}
    (a : A.card = 7) (b : 6 ≤ B.card) (c : 6 ≤ C.card) (d : 5 ≤ D.card)
    (e : E.card ≤ 1) (ba : B ⊆ A) (ca : C ⊆ A) (da : D ⊆ A) :
    ∃ v ∈ A, v ∈ B ∧ v ∈ C ∧ v ∈ D ∧ v ∉ E := by
  have h := card_union_add_card_inter B C
  have := card_le_card (union_subset ba ca)
  have := card_union_add_card_inter (B ∩ C) D
  have := card_le_card (union_subset (inter_subset_left.trans ba : B ∩ C ⊆ A) da)
  obtain ⟨v,hv⟩ := not_subset.mp (show ¬ (B ∩ C) ∩ D ⊆ E from fun sub => by
    have := card_le_card sub; omega)
  obtain ⟨hv,ve⟩ := hv
  obtain ⟨hbc,hd⟩ := mem_inter.mp hv
  obtain ⟨hb,hc⟩ := mem_inter.mp hbc
  exact ⟨v,ba hb,hb,hc,hd,ve⟩

private lemma notBare {z a b y S} (f : WithLeaf R {z,a,b} S z y)
    (ab : R.F.Adj a b) (za : R.F.Adj z a) (zb : R.F.Adj z b) :
    let T : Finset R.FVert := {z,a,b}
    let U := insert y T
    let A := side R S U y
    T.card < (S \ insert y A).card := by
  intro T U A
  let K := insert y A
  have m : WithLeaf R T S z y := f
  obtain ⟨g,seven,sub,ks,_,le,_⟩ := WithLeaf.leaf R m
  change A.card = 7 at seven
  change T ⊆ S \ K at sub
  change K ⊆ S at ks
  by_contra! bad
  have eq := eq_of_subset_of_card_le sub bad
  have same : S \ U = A := by
    ext i
    constructor
    · intro hi
      have ik : i ∈ K := by
        by_contra n
        have it : i ∈ T := eq.symm ▸ mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,n⟩
        exact (mem_sdiff.mp hi).2 (mem_insert_of_mem it)
      exact (mem_insert.mp ik).resolve_left (fun h => (mem_sdiff.mp hi).2 (by simp [U,h]))
    exact fun hi => (mem_filter.mp hi).1
  have sn : S.card = 11 := by
    have h := card_sdiff_of_subset m.sub
    rw [same,card_insert_of_notMem m.yn,m.n] at h
    omega
  let E := A.filter (fun i => 3 < q R S i)
  have small : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,a⟩ := mem_filter.mp hi
    obtain ⟨hj,b⟩ := mem_filter.mp hj
    by_contra ne
    have := (le i hi).2.2 j hj (Ne.symm ne)
    omega
  obtain ⟨_,cmp,ge⟩ := WithLeaf.test R m
  have top := f.top
  have zy := (Paw.edge R m.toPaw).symm
  have subset (i) : side R S U i ⊆ A :=
    fun _ hi => same ▸ (mem_filter.mp hi).1
  have bound (i j) (hi : i ∈ T) (hj : j ∈ T) (zi : R.F.Adj z i)
      (zj : R.F.Adj z j) (ij : R.F.Adj i j) : 6 ≤ (side R S U i).card := by
    have yi : ¬ R.F.Adj y i := fun h => zi.ne ((m.touchZ _ hi).mp h).symm
    have yj : ¬ R.F.Adj y j := fun h => zj.ne ((m.touchZ _ hj).mp h).symm
    have cnt := sideSize R m.sub (m.cu _ hi)
    rw [degIn_card,filter_insert,ite_eq_right (show ¬R.F.Adj i y from fun e => yi e.symm),
      ← degIn_card,inClique R m.cl hi,m.n] at cnt
    change (side R S U i).card + _ + _ = _ at cnt
    by_contra! low
    have ssub : side R S U i ⊆ E := fun v hv => mem_filter.mpr ⟨subset _ hv,
      lt_of_lt_of_le (by omega : 3 < q R S i) (ge _ (mem_insert_of_mem hi) _ hv)⟩
    have := card_le_card ssub
    have empty : (side R S U i).card = 0 := by
      by_contra n
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (side R S U i).card by omega)
      have := (ge _ (mem_insert_of_mem hi) _ hv).trans (le v (subset _ hv)).2.1
      omega
    have is' := m.sub (mem_insert_of_mem hi)
    have jy : j ≠ y := fun h => m.yn (h ▸ hj)
    have iy : i ≠ y := fun h => m.yn (h ▸ hi)
    have h : Star R z {y,j} :=
      ⟨m.cu _ m.zm,by simp [m.cy,m.cu _ hj],by simp [zy,zj],
        by simp [yj,show ¬R.F.Adj j y from fun e => yj e.symm]⟩
    have ss : ({z,y,j} : Finset R.FVert) ⊆ S.erase i :=
      insert_subset (mem_erase.mpr ⟨zi.ne,m.sub (mem_insert_of_mem m.zm)⟩)
        (insert_subset (mem_erase.mpr ⟨iy.symm,m.sub (mem_insert_self ..)⟩)
          (singleton_subset_iff.mpr (mem_erase.mpr ⟨ij.ne.symm,m.sub (mem_insert_of_mem hj)⟩)))
    have n := card_pair jy.symm
    have e := starZero R h (.inl n) ss (by rw [card_erase_of_mem is',n,sn]; decide)
      (by rw [erasePot R S i is',n]; omega) z (mem_insert_self ..)
    exact (Paw.zpos R m.toPaw _).ne e.symm
  have ha : a ∈ T := by simp [T]
  have hb : b ∈ T := by simp [T]
  have zcnt := sideSize R m.sub (m.cu _ m.zm)
  rw [degIn_card,filter_insert,ite_eq_left zy,
    card_insert_of_notMem (fun h => m.yn (mem_filter.mp h).1),
    ← degIn_card,inClique R m.cl m.zm,m.n] at zcnt
  change (side R S U z).card + _ + _ = _ at zcnt
  obtain ⟨v,hv,va,vb,vz,vn⟩ := commonSeven seven (bound a b ha hb za zb ab)
    (bound b a hb ha zb za ab.symm) (show 5 ≤ (side R S U z).card by omega)
    small (subset a) (subset b) (subset z)
  have qv : q R S v ≤ 3 := le_of_not_gt (fun h => vn (mem_filter.mpr ⟨hv,h⟩))
  have av := (mem_filter.mp va).2
  have bv := (mem_filter.mp vb).2
  have zv := (mem_filter.mp vz).2
  have ay : a ≠ y := fun e => m.yn (e ▸ ha)
  have by' : b ≠ y := fun e => m.yn (e ▸ hb)
  have := paw3 R a b y v z ay (fun e => za.ne ((m.touchZ _ ha).mp e.symm).symm)
    by' (fun e => zb.ne ((m.touchZ _ hb).mp e.symm).symm)
    av za.symm bv zb.symm (mem_filter.mp hv).2 zy.symm zv.symm ab
    (m.cu _ ha) (m.cu _ hb) m.cy (m.cu _ m.zm)
  have := qeq R S v
  have h := card_le_card (show S.filter (R.F.Adj v) ⊆ S.erase v from fun _ h =>
    mem_erase.mpr ⟨(mem_filter.mp h).2.ne.symm,(mem_filter.mp h).1⟩)
  rw [← degIn_card,card_erase_of_mem (sideMem R hv).1] at h
  omega


private lemma highCharge (h : R.H ≤ 13) (bd : ∀ i, R.charge i ≤ 7)
    {i j} (ci : R.IsCUnit i) (ij : R.F.Adj i j)
    (qj : R.charge j = 3) (qi : R.charge i = 4) : False := by
  have top := (total R).trans_le h
  have cap (x) (_ : x ∈ (univ : Finset R.FVert)) : q R univ x ≤ 9 := by
    rw [qUniv]; exact (bd x).trans (by decide)
  have ff := delete R (E := {i}) (initial R (card_pos.mpr ⟨i,mem_univ _⟩)
    (fun x hx => (cap x hx).trans (by decide))) cap (mem_univ j) (by simp) (by simp)
    (by simp only [mem_singleton,forall_eq,qUniv]; exact ⟨ij.symm,by omega⟩)
  obtain ⟨A,ha,B,hb,_,_,le,_,root⟩ := obstruction R (Subset.refl _) ff (fun k hk => by
    rw [qErase R (mem_univ j)]
    unfold chargeAfter
    rw [qUniv]
    have := bd k
    split_ifs <;> first | omega | tauto)
  have ib := root i (mem_erase.mpr ⟨ij.ne,mem_univ _⟩)
    (by rw [qErase R (mem_univ j)]; simp [chargeAfter,ij.symm]) ci
  have := (lower R A).1 ⟨i,hb ib⟩
  rw [erasePot R _ _ (mem_univ j),qUniv] at le
  omega

private lemma finishLeaf {z a b y S} (f : WithLeaf R {z,a,b} S z y)
    (ab : R.F.Adj a b) (za : R.F.Adj z a) (zb : R.F.Adj z b) : False := by
  let T : Finset R.FVert := {z,a,b}
  let U := insert y T
  let A := side R S U y
  let K := insert y A
  have m : WithLeaf R T S z y := f
  obtain ⟨gy,_,sub,ks,hp,_,reg⟩ := WithLeaf.leaf R m
  change T ⊆ S \ K at sub
  have lt : T.card < (S \ K).card := notBare R f ab za zb
  obtain ⟨eq,le⟩ := Paw.extend R m.toPaw sub lt hp
  have yz := Paw.edge R m.toPaw
  have zm := m.sub (mem_insert_of_mem m.zm)
  have ym := m.sub (mem_insert_self ..)
  have am : a ∈ T := by simp [T]
  have bm : b ∈ T := by simp [T]
  have as' := m.sub (mem_insert_of_mem am)
  have bs := m.sub (mem_insert_of_mem bm)
  have qz := Paw.zpos R m.toPaw S
  have zy : S \ K ⊆ S.erase y := fun _ h => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp h).2 (by simp [K,e]),(mem_sdiff.mp h).1⟩
  have vz := (qMono R zy z).trans (le z m.zm)
  rw [qErase R ym,ite_eq_left yz] at vz
  obtain ⟨s,hs⟩ := m.ext
  have qs := reg eq.ge s hs
  obtain ⟨sm,sn,ys⟩ := sideMem R hs
  have zs : ¬ R.F.Adj z s := by
    intro h
    have := strictContact R zy (mem_erase.mpr ⟨ys.ne.symm,sm⟩)
      (fun hs' => (mem_sdiff.mp hs').2 (mem_insert_of_mem hs)) h.symm
    rw [qErase R ym,ite_eq_left yz] at this
    have := le z m.zm
    omega
  obtain ⟨qa,qb⟩ := WithLeaf.low R f ab za zb
  have small (i) (hi : i ∈ S) : q R S i ≤ 5 := by
    by_cases e : i = y
    · subst i; omega
    by_cases h : i ∈ T
    · exact ((qMono R (sdiff_subset : S \ K ⊆ S) i).trans (le _ h)).trans (by decide)
    exact (WithLeaf.test R m).1 i hi (by simp [e,h])
  let P := S.erase z
  let p := chargeAfter R (q R S) z {a}
  have hf := delete R (E := {a}) (initial R (card_pos.mpr ⟨z,zm⟩)
    (fun i hi => (small i hi).trans (by decide))) (fun i hi => (small i hi).trans (by decide))
    zm (by simp) (by simp) (by simp only [mem_singleton,forall_eq]; exact ⟨za,by omega⟩)
  have cap (i) (hi : i ∈ P) : p i ≤ 6 ∧ p i ≤ q R P i := by
    have := small i (mem_erase.mp hi).2
    unfold p P chargeAfter
    rw [qErase R zm]
    split_ifs <;> first | omega | tauto
  obtain ⟨W,wp,good,⟨Z,zw,bad⟩,J,g,card,H,edges,inj,charge,demand⟩ :=
    core R (T := P) (p := p) hf (fun i hi => ⟨(cap i hi).1.trans (by decide),(cap i hi).2⟩)
  have ap : a ∈ P := mem_erase.mpr ⟨za.ne.symm,as'⟩
  have bp : b ∈ P := mem_erase.mpr ⟨zb.ne.symm,bs⟩
  have aw : a ∉ W := by
    intro h
    have := good _ h
    have := mono R wp a
    have he := qeq R P a
    rw [show R.cDemand a = 1 from m.cu _ am] at he
    unfold P at he
    rw [qErase R zm,ite_eq_left za] at he
    have pa : p a = q R S a := by simp [p,chargeAfter]
    unfold P at *
    omega
  have bw : b ∉ W := by
    intro h
    have := good _ h
    have := (cap b bp).2
    have := degIn_sdiff R.F wp b
    have := touch R (mem_sdiff.mpr ⟨ap,aw⟩) ab.symm
    have he := qeq R P b
    rw [show R.cDemand b = 1 from m.cu _ bm] at he
    omega
  have pw : ({a,b} : Finset R.FVert) ⊆ P \ W :=
    insert_subset (mem_sdiff.mpr ⟨ap,aw⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨bp,bw⟩))
  have pz := pw.trans (sdiff_subset_sdiff (Subset.refl _) zw)
  have pot : R.piPot P ≤ 22 := by unfold P; rw [erasePot R S z zm]; have := m.top; omega
  have upper (B) (bs : B ⊆ P) :
      (inducedEdges R.F B : ℤ) + (∑ i ∈ B, (p i : ℤ)) - 6 * B.card ≤
        22 - R.piPot (P \ B) := by
    have := sum_le_sum (s := B) (f := p) (g := q R P) (fun i hi => (cap _ (bs hi)).2)
    have h := delta R bs
    rw [← Nat.cast_sum] at h ⊢
    omega
  have comp : ({a,b} : Finset R.FVert) = P \ Z := by
    have h := upper Z (zw.trans wp)
    rw [← Nat.cast_sum] at h
    have := (lower R (P \ Z)).2.2.1
    exact eq_of_subset_of_card_le pz (by rw [card_pair ab.ne]; omega)
  have pw' := Subset.antisymm pw ((sdiff_subset_sdiff (Subset.refl P) zw).trans comp.ge)
  have jh : J.H ≤ 13 := by
    have := upper W wp
    have := (lower R (P \ W)).2.1 (by rw [← pw',card_pair ab.ne])
    omega
  have jcap (i : J.FVert) : J.charge i ≤ 7 := by
    have sur : Function.Surjective g := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,card]⟩ |>.2
    obtain ⟨j,rfl⟩ := sur i
    rw [charge]
    exact (cap _ (wp j.property)).1.trans (by decide)
  have ya : y ≠ a := fun e => m.yn (e.symm ▸ am)
  have yb : y ≠ b := fun e => m.yn (e.symm ▸ bm)
  have yw : y ∈ W := by
    by_contra n
    have h : y ∈ P \ W := mem_sdiff.mpr ⟨mem_erase.mpr ⟨yz.ne,ym⟩,n⟩
    simp [← pw',ya,yb] at h
  have sw : s ∈ W := by
    by_contra n
    have sz : s ≠ z := fun e => sn (mem_insert_of_mem (e.symm ▸ m.zm))
    have h : s ∈ P \ W := mem_sdiff.mpr ⟨mem_erase.mpr ⟨sz,sm⟩,n⟩
    rw [← pw',mem_insert,mem_singleton] at h
    exact sn (mem_insert_of_mem (by rcases h with rfl|rfl; exact am; exact bm))
  have py : p y = 4 := by simp [p,chargeAfter,gy,yz.symm,ya]
  have ps : p s = 3 := by simp [p,chargeAfter,qs,zs]
  apply highCharge J jh jcap (i := g ⟨y,yw⟩) (j := g ⟨s,sw⟩) _
    ((edges _ _).mpr ys) ((charge _).trans ps) ((charge _).trans py)
  unfold ProperChargedRestriction.IsCUnit
  rw [demand]
  change (degIn R.F W y : ℤ) + p y - 10 = 1
  have d := degIn_sdiff R.F wp y
  have ay : ¬R.F.Adj a y := fun e => za.ne ((m.touchZ _ am).mp e.symm).symm
  have by' : ¬R.F.Adj b y := fun e => zb.ne ((m.touchZ _ bm).mp e.symm).symm
  rw [← pw',twoDeg _ ab.ne,ite_eq_right ay,ite_eq_right by'] at d
  have h := qeq R P y
  rw [show R.cDemand y = 1 from m.cy] at h
  unfold P at d h
  rw [qErase R zm,ite_eq_left yz.symm] at h
  omega


private lemma attached (z a b y : R.FVert) (hh : R.H ≤ 17)
    (nd : [z,a,b,y].Nodup)
    (cz : R.IsCUnit z) (ca : R.IsCUnit a) (cb : R.IsCUnit b) (cy : R.IsCUnit y)
    (za : R.F.Adj z a) (zb : R.F.Adj z b) (ab : R.F.Adj a b)
    (zy : R.F.Adj z y) (ay : ¬R.F.Adj a y) (by' : ¬R.F.Adj b y)
    (ext : ∃ w, w ∉ ({z,a,b,y} : Finset R.FVert) ∧ R.F.Adj y w)
    (no : ¬∃ S, ({z,a,b} : Finset R.FVert) ⊆ S ∧ S.card = 8 ∧
      7 ≤ (S.filter R.IsCUnit).card ∧ 27 ≤ inducedEdges R.F S) : R.charge z = 0 := by
  by_contra! pos
  let T : Finset R.FVert := {z,a,b}
  let U := insert y T
  simp at nd
  have p : Paw R T z y := by
    refine ⟨makeTri R cz ca cb za ab zb,by simp [T],?_,cy,?_,by omega,no⟩
    · simp [T,zy.ne.symm,Ne.symm nd.2.1.2,Ne.symm nd.2.2]
    · simp [T,zy.symm,za.ne.symm,zb.ne.symm,show ¬R.F.Adj y a from fun e => ay e.symm,
        show ¬R.F.Adj y b from fun e => by' e.symm]
  obtain ⟨w,wn,yw⟩ := ext
  have nw : w ∉ U := by simp [U,T] at wn ⊢; tauto
  let P (S : Finset R.FVert) := U ⊆ S ∧ R.piPot S ≤ 17 ∧ (side R S U y).Nonempty
  have init : P univ := ⟨subset_univ _,(total R).trans_le hh,
    ⟨w,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,nw⟩,yw⟩⟩⟩
  obtain ⟨S,hs,min⟩ := (univ.filter P).exists_min_image Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  obtain ⟨sub,top,ex⟩ := (mem_filter.mp hs).2
  exact finishLeaf R ⟨p,sub,top,ex,fun A _ a lt h => lt_of_not_ge (fun le =>
    lt.not_ge (min A (mem_filter.mpr ⟨mem_univ _,a,le,h⟩)))⟩ ab za zb

run_cmd do
  for name in [`high_budget, `restriction, `deg_mon] do
    let full := Lean.mkPrivateNameCore `EarthMoon.Local.DoubleComponents (`EarthMoon ++ name)
    Lean.Elab.Command.modifyScope fun s => { s with openDecls := .explicit name full :: s.openDecls }


private lemma twoSuppress {K : Type*} [CommRing K] (r s x z E : K) {a b : ℕ}
    (ha : a ≤ 10) (hb : b ≤ 10) (hab : 10 ≤ a+b)
    (hr : r ^ (a+1) = 0) (hs : s ^ (b+1) = 0)
    (hx : x ^ 11 = 0) (hz : z ^ 11 = 0)
    (h : (r-x)*(r-z)*((s-x)*(s-z)*(x-z)*E) = 0) :
    (r^a*s^b)*((s-x)*(s-z)*(x-z)*E) = 0 := by
  let P : Polynomial K := ∑ i ∈ range 11, Polynomial.X ^ i * Polynomial.C (s^(10-i))
  have val (v : K) : P.eval v = ∑ i ∈ range 11, v ^ i * s ^ (10-i) := by
    simp [P,Polynomial.eval_finsetSum]
  let F := (s-x)*(s-z)*(x-z)*E
  have annih (v : K) (hv : v ^ 11 = 0) : P.eval v * (s-v) = 0 := by
    rw [val,← neg_sub v, mul_neg,geom_sum₂_mul,hv,
      pow_eq_zero_of_le (by omega : b+1 ≤ 11) hs,sub_self,neg_zero]
  have d : Polynomial.X - Polynomial.C x ∣ P - Polynomial.C (P.eval x) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  obtain ⟨Q,hQ⟩ := d
  have eq (v : K) : P.eval v - P.eval x = (v-x)*Q.eval v := by
    simpa using congrArg (Polynomial.eval v) hQ
  have dd : Polynomial.X - Polynomial.C z ∣ Q - Polynomial.C (Q.eval z) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  obtain ⟨T,hT⟩ := dd
  have e : Q.eval r - Q.eval z = (r-z)*T.eval r := by
    simpa using congrArg (Polynomial.eval r) hT
  have zero : P.eval r * F = 0 := by
    have aux : Q.eval z * F = 0 := by
      unfold F
      rw [show Q.eval z * ((s-x)*(s-z)*(x-z)*E) =
        -((z-x)*Q.eval z)*(s-x)*(s-z)*E by ring,← eq]
      rw [show -(P.eval z - P.eval x)*(s-x)*(s-z)*E =
        -(P.eval z*(s-z))*(s-x)*E + P.eval x*(s-x)*(s-z)*E by ring, annih z hz, annih x hx]
      ring
    have xf : P.eval x * F = 0 := by
      unfold F
      rw [← mul_assoc,← mul_assoc,← mul_assoc,annih x hx]; ring
    change (r-x)*(r-z)*F = 0 at h
    rw [show P.eval r = (r-x)*Q.eval r + P.eval x from (sub_eq_iff_eq_add.mp (eq r)),
      sub_eq_iff_eq_add.mp e,show ((r-x)*((r-z)*T.eval r + Q.eval z)+P.eval x)*F =
        ((r-x)*(r-z)*F)*T.eval r + (r-x)*(Q.eval z*F) + P.eval x*F by ring,h,aux,xf]
    ring
  have top : s^(a+b-10) * P.eval r = r^a*s^b := by
    rw [val,mul_sum,sum_eq_single_of_mem a (mem_range.mpr (by omega))]
    · rw [mul_left_comm,← pow_add,show a+b-10+(10-a)=b by omega]
    intro i _ ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [mul_left_comm,← pow_add,pow_eq_zero_of_le (by omega : b+1 ≤ a+b-10+(10-i)) hs,mul_zero]
    rw [pow_eq_zero_of_le gt hr,zero_mul,mul_zero]
  rw [← top,mul_assoc,zero,mul_zero]

section
variable {A B : Type*} [Fintype A] [Fintype B]
private lemma suppressDetect (G : SimpleGraph A) (J : SimpleGraph B) (e : J ↪g G)
    (a : A → ℕ) (b : B → ℕ) (x y : A) (t : B)
    (ne : x ≠ y) (na : ¬G.Adj x y) (ex : ∀ i, e i ≠ x) (ey : ∀ i, e i ≠ y)
    (full : ∀ i, i ≠ x → i ≠ y → ∃ j, e j = i)
    (xt : G.Adj x (e t)) (yt : G.Adj y (e t))
    (v : B) (xv : G.Adj x (e v)) (yv : G.Adj y (e v)) (tv : J.Adj t v)
    (bd : ∀ i, a i ≤ 10) (ab : 10 ≤ a x + a y)
    (hb : ∀ i, a (e i) = b i + (if G.Adj x (e i) ∧ i ≠ t ∧ i ≠ v then 1 else 0) +
      (if G.Adj y (e i) then 1 else 0))
    (hf : GraphCapFails G a) :
    GraphCapFails J b := by
  classical
  let I := cappedIdeal a
  let K := MvPolynomial A ℚ ⧸ I
  let alg : Algebra ℚ K := ((Ideal.Quotient.mk I).comp MvPolynomial.C).toAlgebra
  let z (i : A) := Ideal.Quotient.mk I (X i)
  have hz i : z i ^ (a i + 1) = 0 := by
    unfold z
    rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i,rfl⟩
  let W : Set A := {i | i ≠ x}
  let Y : W := ⟨y,ne.symm⟩
  let g : G.induce W ↪g G := Embedding.induce W
  let k : J ↪g G.induce W := {
    toFun := fun i => ⟨e i,ex i⟩
    inj' := fun _ _ h => e.injective (congrArg Subtype.val h)
    map_rel_iff' := e.map_rel_iff }
  let N (v : A) := univ.filter fun i => G.Adj v (e i)
  let P (v : A) (S : Finset B) := ∏ i ∈ S, (z v - z (e i))
  let L := ((N x).erase t).erase v
  let w := z x ^ a x * z y ^ a y
  have wx : w * z x = 0 := by unfold w; rw [mul_right_comm,← pow_succ,hz,zero_mul]
  have wy : w * z y = 0 := by unfold w; rw [mul_assoc,← pow_succ,hz,mul_zero]
  intro ω u hu
  obtain ⟨ω₁,h₁⟩ := factor_one k Y (fun i h => ey i (congrArg Subtype.val h))
    (fun i hi => by
      obtain ⟨j,hj⟩ := full i.val i.property (fun h => hi (Subtype.ext h))
      exact ⟨j,Subtype.ext hj⟩) ω (z ∘ g)
  obtain ⟨ω₂,h₂⟩ := factor_one g x (fun i => i.property)
    (fun i hi => ⟨⟨i,hi⟩,rfl⟩) ω₁ z
  have eq : (∏ j ∈ univ.filter (fun j => G.Adj x (g j)), (z x - z (g j))) = P x (N x) := by
    symm
    apply prod_bij (fun i _ => k i)
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => k.injective h
    · intro i hi
      have adj := (mem_filter.mp hi).2
      obtain ⟨j,hj⟩ := full i.val i.property (fun h => na (h ▸ (show G.Adj x i.val from adj)))
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [hj]; exact adj⟩,Subtype.ext hj⟩
    · exact fun _ _ => rfl
  rw [eq,h₁] at h₂
  let Q := gval ω (z ∘ e)
  change gval ω₂ z = P x (N x) * (P y (N y) * Q) at h₂
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr ((capFails_iff_coeff_zero.2.1 _ _).mpr (hf ω₂))
  simp only [graphPolynomial,_root_.map_prod,_root_.map_sub] at h
  change gval ω₂ z = 0 at h
  have dvd : z (e t) - z (e v) ∣ Q := by
    let d : J.edgeSet := ⟨s(t,v),tv⟩
    have he : s((ω.chooseDart d).fst,(ω.chooseDart d).snd) = s(t,v) := ω.edge_eq d
    unfold Q gval
    rw [← mul_prod_erase _ _ (mem_univ d)]
    apply dvd_mul_of_dvd_left
    rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2]; exact dvd_refl _
    rw [h1,h2]
    exact ⟨-1,by simp; ring⟩
  obtain ⟨Q',dq⟩ := dvd
  have fac (i) (it : G.Adj i (e t)) (iv : G.Adj i (e v)) :
      P i (N i) = (z i - z (e t))*((z i - z (e v))*P i (((N i).erase t).erase v)) := by
    unfold P
    rw [mul_prod_erase _ (fun j => z i - z (e j)) (show v ∈ (N i).erase t from mem_erase.mpr
      ⟨tv.ne.symm,mem_filter.mpr ⟨mem_univ _,iv⟩⟩),
      mul_prod_erase _ (fun j => z i - z (e j)) (show t ∈ N i from mem_filter.mpr ⟨mem_univ _,it⟩)]
  have temp := twoSuppress (z x) (z y) (z (e t)) (z (e v))
    (P x L * P y (((N y).erase t).erase v) * Q') (bd x) (bd y) ab (hz x) (hz y)
    (pow_eq_zero_of_le (Nat.succ_le_succ (bd _)) (hz _))
    (pow_eq_zero_of_le (Nat.succ_le_succ (bd _)) (hz _)) (by
      rw [h₂,fac x xt xv,fac y yt yv,dq] at h
      unfold L
      convert! h using 1; ring)
  have zero : w * (P x L * (P y (N y) * Q)) = 0 := by
    rw [fac y yt yv,dq]; unfold w; convert! temp using 1; ring
  let Z := z ∘ e
  have r1 : w * P x L = w * ∏ i ∈ L, -Z i := vanishProd _ _ wx Z _
  have r2 : w * P y (N y) = w * ∏ i ∈ N y, -Z i := vanishProd _ _ wy Z _
  rw [← mul_assoc,r1,mul_right_comm,← mul_assoc,r2,Finset.prod_neg Z,Finset.prod_neg Z] at zero
  have v : w * ((∏ i ∈ L, Z i) * (∏ i ∈ N y, Z i)) * Q = 0 := by
    apply ((IsUnit.neg isUnit_one).pow L.card).mul_right_eq_zero.mp
    apply ((IsUnit.neg isUnit_one).pow (N y).card).mul_right_eq_zero.mp
    convert! zero using 1; ring
  let shift (S : Finset B) : A →₀ ℕ := ∑ i ∈ S, Finsupp.single (e i) 1
  let d := Finsupp.single x (a x) + Finsupp.single y (a y) + (shift L + shift (N y))
  have tag (S : Finset B) i : shift S (e i) = if i ∈ S then 1 else 0 := by
    simp [shift,Finsupp.single_apply,e.injective.eq_iff]
  have cap : ∀ i, (d + u.mapDomain e) i ≤ a i := by
    intro i
    by_cases xi : i = x
    · subst i
      rw [add_apply,Finsupp.mapDomain_of_notMem_range u x (by rintro ⟨j,rfl⟩; exact ex j rfl)]
      simp [d,shift,ne,ex]
    by_cases yi : i = y
    · subst i
      rw [add_apply,Finsupp.mapDomain_of_notMem_range u y (by rintro ⟨j,rfl⟩; exact ey j rfl)]
      simp [d,shift,ne.symm,ey]
    obtain ⟨j,rfl⟩ := full i xi yi
    rw [add_apply,Finsupp.mapDomain_apply_of_injective e.injective,hb]
    simp only [d,add_apply,Finsupp.single_apply,xi,yi,ite_false,tag,L,N,
      mem_erase,mem_filter,mem_univ,true_and]
    have := hu j
    split_ifs <;> first | omega | tauto
  have mem : monomial d (1 : ℚ) * MvPolynomial.rename e (graphPolynomial J ω) ∈ cappedIdeal a := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have eq (S : Finset B) : monomial (shift S) (1 : ℚ) = ∏ i ∈ S, X (e i) :=
      monomial_sum_one _ _
    have hm : monomial d (1 : ℚ) = (X x ^ a x * X y ^ a y) *
        ((∏ i ∈ L, X (e i)) * (∏ i ∈ N y, X (e i))) := by
      rw [← eq,← eq]
      simp only [X,monomial_pow,monomial_mul_monomial,one_pow,mul_one]
      congr 2
      unfold d
      ext i; simp [Finsupp.single_apply]
    rw [hm]
    simp only [graphPolynomial,_root_.map_prod,_root_.map_sub,_root_.map_mul,_root_.map_pow,
      rename_X]
    exact v
  have res := (capFails_iff_coeff_zero.2.1 _ _).mp mem _ cap
  rwa [coeff_monomial_mul,one_mul,coeff_rename_mapDomain e e.injective] at res

end


private lemma commonCore (M : LoadedMinFailure D) {x z r s : M.Vert}
    (ux : M.IsUnitVert x) (xz : M.Y.Adj x z)
    (rs : r ≠ s) (na : ¬M.Y.Adj r s) (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (zr : M.Y.Adj z r) (zs : M.Y.Adj z s) :
    let S := (univ \ ({r,s} : Finset M.Vert)).erase x
    ∃ J : ProperChargedRestriction M, J.fVerts ⊆ S ∧ S.card ≤ J.fVerts.card + 1 ∧
      (∀ i : J.FVert, J.charge i =
        M.load i.val + degIn M.Y {r,s} i.val - (if i.val = z then 1 else 0)) ∧
      (∀ i : J.FVert, J.charge i ≤ 7) ∧
      ∀ i : J.FVert, J.cDemand i =
        M.demand i.val - (if i.val = z then 1 else 0) -
        (degIn M.Y (S \ J.fVerts) i.val : ℤ) - (if M.Y.Adj x i.val then 1 else 0) := by
  classical
  intro S
  let B : Finset M.Vert := {r,s}
  let T := univ \ B
  let p i := M.load i + degIn M.Y B i - (if i = x ∨ i = z then 1 else 0)
  have xt : x ∈ T := by simp [T,B,xr.ne,xs.ne]
  have zt : z ∈ T := by simp [T,B,zr.ne,zs.ne]
  have hd i := degIn_sdiff M.Y (subset_univ B) i
  simp only [degIn_univ] at hd
  have fl i := (((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).2.2.2.1 i).2.2
  have low i : p i ≤ 7 := by
    unfold p B; rw [twoDeg _ rs]; have := fl i; split_ifs <;> omega
  have fail : GraphCapFails (M.Y.induce (T : Set M.Vert)) (fun i => 10 - p i.val) := by
    let e : M.Y.induce (T : Set M.Vert) ↪g M.Y := Embedding.induce _
    let u : (T : Set M.Vert) := ⟨x,xt⟩
    let v : (T : Set M.Vert) := ⟨z,zt⟩
    have skips (i : T) : i.val ≠ r ∧ i.val ≠ s := by simpa [T,B] using i.property
    refine suppressDetect M.Y _ e (fun i => 10 - M.load i) _ r s u rs na
      (fun i => (skips i).1) (fun i => (skips i).2)
      (fun i ir is' => ⟨⟨i,by simp [T,B,ir,is']⟩,rfl⟩)
      xr.symm xs.symm v zr.symm zs.symm xz (by intro i; omega)
      (by have := fl r; have := fl s; omega) ?_ M.fails_loaded_caps
    intro i
    simp only [show e i = i.val from rfl]
    have := fl i.val
    unfold p B
    rw [twoDeg _ rs]
    by_cases ix : i.val = x
    · have eq : i = u := Subtype.ext ix
      have := fl x; simp [eq,u,xr.symm,xs.symm]; omega
    by_cases iz : i.val = z
    · have eq : i = v := Subtype.ext iz
      have := fl z; simp [eq,v,zr.symm,zs.symm]; omega
    have iu : i ≠ u := fun e => ix (congrArg Subtype.val e)
    have iv : i ≠ v := fun e => iz (congrArg Subtype.val e)
    simp only [ix,iz, false_or, ite_false, Nat.sub_zero]
    split_ifs <;> first | omega | tauto
  have fs := peel M.Y T x xt p fail (by
    have : (deg M.Y x : ℤ) + M.load x - 10 = 1 := ux
    have d := hd x
    change degIn M.Y T x + _ = _ at d
    unfold p
    rw [ite_eq_left (Or.inl rfl)]
    unfold B at *
    rw [twoDeg _ rs,ite_eq_left xr.symm,ite_eq_left xs.symm] at d ⊢
    omega)
  let bad (W : Finset M.Vert) := GraphCapFails (M.Y.induce (W : Set M.Vert)) (fun i => 10 - p i.val)
  obtain ⟨W,hw,hmin⟩ := (S.powerset.filter bad).exists_min_image Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fs⟩⟩
  have ws := mem_powerset.mp (mem_filter.mp hw).1
  have wt : W ⊆ T := ws.trans (erase_subset _ _)
  have n : W.card < M.verts.card := by
    have := card_le_card ws
    have := card_le_univ T
    rw [show Fintype.card M.Vert = M.verts.card from Fintype.card_coe _] at this
    have eq : S.card = T.card - 1 := card_erase_of_mem xt
    have := card_pos.mpr (show T.Nonempty from ⟨x,xt⟩)
    omega
  have deg (i) (hi : i ∈ W) : p i + degIn M.Y W i ≤ EarthMoon.deg D i.val := by
    have := deg_mon M.Y wt i
    have l : M.load i + EarthMoon.deg M.Y i ≤ EarthMoon.deg D i.val := M.load_le_deg_loss i
    have d : degIn M.Y T i + degIn M.Y B i = _ := hd i
    unfold p
    omega
  have budget (Z) (zw : Z ⊆ W) (lt : Z.card + 2 < T.card) :
      inducedEdges M.Y Z + ∑ i ∈ Z, p i ≤ 6 * Z.card + excessCapK Z.card := by
    have zt' := zw.trans wt
    have dis : Disjoint Z B := disjoint_left.mpr fun i hi => (mem_sdiff.mp (zt' hi)).2
    refine le_trans (Nat.add_le_add_left (sum_le_sum (s := Z)
      (fun i _ => show p i ≤ M.load i + degIn M.Y B i from Nat.sub_le _ _)) _) ?_
    exact high_budget M (T \ Z) B (by rw [card_sdiff_of_subset zt']; omega)
      (by simp [B,rs]) Z dis (by
        apply Finset.disjoint_left.mpr
        intro i hi h
        exact (mem_union.mp h).elim (mem_sdiff.mp hi).2 (mem_sdiff.mp (mem_sdiff.mp hi).1).2)
  have card : T.card ≤ W.card + 2 := by
    by_contra! lt
    have surv := (restriction M (H := M.Y.induce (W : Set M.Vert)) (Function.Embedding.subtype _)
      (fun _ _ => Iff.rfl) (by change Fintype.card W < _; rw [Fintype.card_coe]; exact n) p
      (fun i => by rw [deg_induced]; exact deg i.val i.property) (by
        intro Z hz
        have zw : Z ⊆ W := by
          intro i hi; obtain ⟨j,rfl⟩ := hz i hi; exact j.property
        exact budget _ zw (by have := card_le_card zw; omega))).2
    obtain ⟨u,hu,ne⟩ := surv.2 (orient _)
    exact ne ((mem_filter.mp hw).2 _ u (fun i => Int.ofNat_le.mp (hu i)))
  let G := M.Y.induce (W : Set M.Vert)
  let e : G ↪g M.Y := Embedding.induce _
  let a (i : W) := 10 - p i.val
  have surv (U : Finset W) (hu : U.card < Fintype.card W) :
      GraphCapSurvivesInt (G.induce (U : Set W)) (fun i => (a i.val : ℤ)) := by
    apply survives_of_not_fails
    intro hu'
    have sub : U.map e.toEmbedding ⊆ W := by
      intro i hi; obtain ⟨j,_,rfl⟩ := mem_map.mp hi; exact j.property
    have hh := hmin (U.map e.toEmbedding) (mem_filter.mpr
      ⟨mem_powerset.mpr (sub.trans ws),transfer_failure (mapIso e U)
        (fun _ => rfl) (fail_cast hu')⟩)
    rw [card_map] at hh
    rw [Fintype.card_coe] at hu
    omega
  have hh := (reciprocal_reversal_and_cut_gluing G).2.2.1 a ⟨(mem_filter.mp hw).2,surv⟩
  have dem (i : W) : (EarthMoon.deg G i : ℤ) + p i.val - 10 =
      (EarthMoon.deg G i : ℤ) - a i := by have := low i.val; unfold a; omega
  let J : ProperChargedRestriction M := {
    fVerts := W
    proper := n
    charge := fun i => p i.val
    charge_le_ten := fun i => (low _).trans (by decide)
    charge_le_deg_loss := by intro i; rw [deg_induced]; exact deg _ i.property
    pos_demands := fun i => (dem i).symm ▸ hh.1 i
    nonpaying := by
      intro U h
      change PaysDemands G U (fun i : W => (EarthMoon.deg G i : ℤ) + p i.val - 10) at h
      simp_rw [dem] at h
      exact hh.2 U h }
  have pc (i : J.FVert) : J.charge i = M.load i.val + degIn M.Y B i.val -
      (if i.val = z then 1 else 0) := by
    change p i.val = _
    simp [p,(mem_erase.mp (ws i.property)).1]
  refine ⟨J,ws,?_,pc,fun i => low _,?_⟩
  · change (T.erase x).card ≤ W.card + 1
    rw [card_erase_of_mem xt]; omega
  intro i
  change (EarthMoon.deg (M.Y.induce (W : Set M.Vert)) i : ℤ) + J.charge i - 10 = _
  rw [deg_induced,pc]
  have d : degIn M.Y T i.val + degIn M.Y B i.val = _ := hd i.val
  have d' := degIn_sdiff M.Y ws i.val
  have d'' := degIn_sdiff M.Y (singleton_subset_iff.mpr xt) i.val
  rw [sdiff_singleton_eq_erase,degIn_card M.Y {x},filter_singleton] at d''
  change degIn M.Y S i.val + _ = _ at d''
  change _ = ((EarthMoon.deg M.Y i.val : ℤ) + M.load i.val - 10) - _ -
      (degIn M.Y (S \ W) i.val : ℤ) - _
  by_cases iz : i.val = z
  · have dne : 1 ≤ degIn M.Y B i.val := by
      rw [iz]; unfold B; rw [twoDeg _ rs,ite_eq_left zr.symm]; omega
    simp only [iz,ite_true,xz,xz.symm,card_singleton] at *
    omega
  simp only [ite_eq_right iz]
  by_cases h : M.Y.Adj x i.val
  · simp only [h.symm,ite_true,card_singleton] at d''
    rw [ite_eq_left h]; omega
  simp only [show ¬ M.Y.Adj i.val x from fun e => h e.symm,ite_false,card_empty] at d''
  rw [ite_eq_right h]; omega




private lemma sparse (z : R.FVert) (cz : R.IsCUnit z)
    (cap : ∀ K : Finset R.FVert, (∀ i ∈ K, R.IsCUnit i ∧ R.F.Adj z i) →
      R.F.IsClique (K : Set _) → K.card ≤ 3)
    (S : Finset R.FVert) (zs : z ∈ S) (n : S.card = 8)
    (u : 7 ≤ (S.filter R.IsCUnit).card) (e : 27 ≤ inducedEdges R.F S) : False := by
  have cut (i) (hi : i ∈ S) (T : Finset R.FVert) (ts : T ⊆ S) :
      T.card ≤ (T.filter (R.F.Adj i)).card + 2 := by
    have h := diff_edges R.F (singleton_subset_iff.mpr hi)
    rw [sum_singleton,degIn_card] at h
    have d := twice_edges_le R.F (S \ {i})
    rw [sdiff_singleton_eq_erase,card_erase_of_mem hi,n] at d
    have := card_filter_add_card_filter_not (s := S) (R.F.Adj i)
    have := card_filter_add_card_filter_not (s := T) (R.F.Adj i)
    have le := card_le_card (filter_subset_filter (fun j => ¬R.F.Adj i j) ts)
    rw [sdiff_singleton_eq_erase] at h
    omega
  let K := (S.filter R.IsCUnit).filter (R.F.Adj z)
  have ks := (filter_subset (R.F.Adj z) (S.filter R.IsCUnit)).trans (filter_subset _ _)
  have k5 : 5 ≤ K.card := by have := cut z zs _ (filter_subset R.IsCUnit S); unfold K; omega
  have ku (i) (hi : i ∈ K) : R.IsCUnit i ∧ R.F.Adj z i :=
    ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩
  apply k5.not_gt
  apply lt_of_le_of_lt (cap K ku _) (by decide)
  intro a ha b hb ne
  by_contra na
  have c := cut a (ks ha) K ks
  have d := cut b (ks hb) _ ((filter_subset (R.F.Adj a) K).trans ks)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((K.filter (R.F.Adj a)).filter (R.F.Adj b)).card by omega)
  obtain ⟨h,bi⟩ := mem_filter.mp hi
  obtain ⟨ik,ai⟩ := mem_filter.mp h
  have l := fan2 R a b i z ne na ai (ku _ ha).2.symm bi (ku _ hb).2.symm
    (ku _ ik).2.symm (ku _ ha).1 (ku _ hb).1 cz
  have : R.cDemand i = 1 := (ku _ ik).1; omega

private lemma forcedClique (hh : R.H ≤ 17) (n : 5 ≤ R.fVerts.card)
    (bd : ∀ i, R.charge i ≤ 7) (z : R.FVert) (cz : R.IsCUnit z) (pos : 0 < R.charge z)
    (cap : R.H > 14 → ∀ K : Finset R.FVert, (∀ i ∈ K, R.IsCUnit i ∧ R.F.Adj z i) →
      R.F.IsClique (K : Set _) → K.card ≤ 3)
    (a b c : R.FVert) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ca : R.IsCUnit a) (cb : R.IsCUnit b) (cc : R.IsCUnit c)
    (za : R.F.Adj z a) (zb : R.F.Adj z b) (zc : R.F.Adj z c) : R.F.Adj a b := by
  by_contra na
  have gt : 14 < R.H := by
    by_contra! h
    have p : Star R z {a,b} := by
      refine ⟨cz,by simp [ca,cb],by simp [za,zb],?_⟩
      simp [na,show ¬R.F.Adj b a from fun h => na h.symm]
    have ze := starZero R p (.inl (card_pair ab)) (subset_univ _)
      (by rw [size,card_pair ab]; omega) (by rw [total,card_pair ab]; omega) z (mem_insert_self ..)
    rw [qUniv] at ze
    omega
  have paw {i j y} (ci : R.IsCUnit i) (cj : R.IsCUnit j) (cy : R.IsCUnit y)
      (zi : R.F.Adj z i) (zj : R.F.Adj z j) (zy : R.F.Adj z y)
      (iy : i ≠ y) (jy : j ≠ y) (ij : R.F.Adj i j)
      (ni : ¬R.F.Adj i y) (nj : ¬R.F.Adj j y) : False := by
    apply pos.ne'
    apply attached R z i j y hh (by simp [zi.ne,zj.ne,zy.ne,ij.ne,iy,jy])
      cz ci cj cy zi zj ij zy ni nj
    · by_contra! no
      have inc : (univ.filter (R.F.Adj y)) ⊆ ({z} : Finset R.FVert) := by
        intro w hw
        have yw := (mem_filter.mp hw).2
        by_contra wn
        apply no w _ yw
        simp [show w ≠ z from fun e => wn (mem_singleton.mpr e),show w ≠ i by rintro rfl; exact ni yw.symm,
          show w ≠ j by rintro rfl; exact nj yw.symm,yw.ne.symm]
      have h := card_le_card inc
      rw [← degIn_card,degIn_univ,card_singleton] at h
      have : (deg R.F y : ℤ) + R.charge y - 10 = 1 := cy
      have := bd y; omega
    rintro ⟨S,sub,h,u,e⟩
    exact sparse R z cz (cap gt) S (sub (by simp)) h u e
  by_cases e : R.F.Adj a c
  · by_cases f : R.F.Adj b c
    · have := fan2 R a b c z ab na e za.symm f zb.symm zc.symm ca cb cz
      change R.cDemand c = 1 at cc; omega
    exact paw ca cc cb za zc zb ab bc.symm e na (fun h => f h.symm)
  by_cases f : R.F.Adj b c
  · exact paw cb cc ca zb zc za ab.symm ac.symm f (fun h => na h.symm) (fun h => e h.symm)
  exact pos.ne' (clawZero R (by omega) n (by simp [za.ne,zb.ne,zc.ne,ab,ac,bc])
    cz ca cb cc za zb zc na f e).1


private lemma excessAfter (M : LoadedMinFailure D) (J : ProperChargedRestriction M)
    (x z r s : M.Vert) (ux : M.IsUnitVert x) (rs : r ≠ s) (_na : ¬M.Y.Adj r s)
    (xr : M.Y.Adj x r) (xs : M.Y.Adj x s) (zr : M.Y.Adj z r) (zs : M.Y.Adj z s)
    (zj : z ∈ J.fVerts)
    (sub : J.fVerts ⊆ (univ \ ({r,s} : Finset M.Vert)).erase x)
    (ch : ∀ i : J.FVert, J.charge i =
      M.load i.val + degIn M.Y {r,s} i.val - (if i.val = z then 1 else 0)) :
    J.H ≤ 17 ∧ (14 < J.H → J.fVerts = (univ \ ({r,s} : Finset M.Vert)).erase x) := by
  obtain ⟨_,_,top,_,_,_,floor,tel⟩ :=
    (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  let W := J.fVerts
  let p := boost M (boost M M.load r) s
  have out i (hi : i ∈ W) : i ≠ x ∧ i ≠ r ∧ i ≠ s := by simpa using sub hi
  have hr : r ∉ insert s W := by simp [rs,show r ∉ W from fun h => (out _ h).2.1 rfl]
  have hs : s ∉ W := fun h => (out _ h).2.2 rfl
  have val : J.H = over M p W - 1 := by
    have eq (i : J.FVert) : (J.charge i : ℤ) = (p i.val : ℤ) - if i.val = z then 1 else 0 := by
      rw [ch,twoDeg _ rs]; unfold p boost
      by_cases h : i.val = z
      · simp [h,zr.symm,zs.symm]
      simp [h]; omega
    unfold ProperChargedRestriction.H over
    simp_rw [eq]
    have sm : (∑ i : W, ((p i.val : ℤ) - if i.val = z then 1 else 0)) = ∑ i ∈ W, ((p i : ℤ) - if i = z then 1 else 0) := sum_attach W (fun i => (p i : ℤ) - if i = z then 1 else 0)
    change (inducedEdges M.Y W : ℤ) + (∑ i : W, ((p i.val : ℤ) - if i.val = z then 1 else 0)) - _ = _
    rw [sm,sum_sub_distrib,sum_ite_eq',ite_eq_left (show z ∈ W from zj)]; ring
  let A := univ \ insert r (insert s W)
  have ht : over M M.load (insert r (insert s W)) = M.excess - M.potential A := tel _
  rw [overInsert M M.load _ r hr,overInsert M _ _ s hs] at ht
  have le : J.H + M.potential A ≤ 22 := by unfold p at val; omega
  have xa : x ∈ A := by simp [A,xr.ne,xs.ne,show x ∉ W from fun h => (out x h).1 rfl]
  have hn : A.card < M.verts.card := by
    have t := card_sdiff_add_card_eq_card (subset_univ (insert r (insert s W)))
    rw [card_univ,Fintype.card_coe,card_insert_of_notMem hr] at t
    unfold A; omega
  have f := floor A ⟨x,xa⟩ hn
  unfold excessCapK at f
  have := card_pos.mpr (show A.Nonempty from ⟨x,xa⟩)
  by_cases small : A.card = 1
  · have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr xa) (by simp [small])
    rw [← eq,single_pot M ux] at le
    refine ⟨by omega,fun _ => Subset.antisymm sub ?_⟩
    intro i hi
    change i ∈ W
    by_contra bad
    have mem : i ∈ A := by simp [A,bad]; simp at hi; tauto
    exact (mem_erase.mp hi).1 (mem_singleton.mp (eq.symm ▸ mem))
  constructor <;> omega


private lemma lowPair (M : LoadedMinFailure D) (x z r s : M.Vert)
    (ux : M.IsUnitVert x) (lz : M.IsLowCenter z) (xz : M.Y.Adj x z)
    (nr : ¬M.IsUnitVert r) (ns : ¬M.IsUnitVert s)
    (rs : r ≠ s) (na : ¬M.Y.Adj r s) (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (zr : M.Y.Adj z r) (zs : M.Y.Adj z s) :
    (∀ y : M.Vert, M.IsUnitVert y → M.Y.Adj x y → ¬ M.Y.Adj z y) ∧
    let A : Finset M.Vert := Finset.univ.filter fun w : M.Vert =>
        w ∉ ({r, s, x} : Finset M.Vert) ∧
        ((M.IsUnitVert w ∧ M.Y.Adj z w) ∨ (M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w))
    ((∀ (J : ProperChargedRestriction M) (v : J.FVert) (f : ∀ i, i ∈ A → J.FVert),
      J.H ≤ 17 → (∀ i, J.charge i ≤ 7) → v.val = z → J.IsCUnit v → x ∉ J.fVerts →
      (∀ i : J.FVert, J.charge i =
        M.load i.val + degIn M.Y {r,s} i.val - (if i.val = z then 1 else 0)) →
      (∀ i hi, (f i hi).val = i) → (∀ i hi, J.IsCUnit (f i hi)) →
      ∀ K ⊆ A, M.Y.IsClique (K : Set M.Vert) → 3 ≤ K.card →
      K.card = 3 ∧ ∀ i ∈ K, M.IsDoubleVert i) →
      (A.card ≤ 2 ∨
        (A.card = 3 ∧ M.unitDeg z = 1 ∧ M.Y.IsClique (A : Set M.Vert) ∧
          ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w ∧ M.IsExclusiveAt z w x))) := by
  classical
  let S := (univ \ ({r,s} : Finset M.Vert)).erase x
  obtain ⟨J,sub,card,ch,bd,dem⟩ := commonCore M ux xz rs na xr xs zr zs
  have sz : 5 ≤ J.fVerts.card := by
    have := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M).1
    rw [card_erase_of_mem (by simp [xr.ne,xs.ne]),card_sdiff_of_subset (subset_univ _),
      card_pair rs,card_univ,Fintype.card_coe] at card
    omega
  have mem (i) : i ∈ S ↔ i ∉ ({r,s,x} : Finset M.Vert) := by simp [S]; tauto
  have zS : z ∈ S := by simp [S,zr.ne,zs.ne,xz.ne.symm]
  have keep (i) (hi : i ∈ S) (zi : M.Y.Adj z i)
      (low : M.demand i ≤ 1 + if M.Y.Adj x i then 1 else 0) :
      z ∈ J.fVerts ∧ i ∈ J.fVerts := by
    have next (u v : M.Vert) (hu : u ∈ J.fVerts) (hv : v ∈ S) (uv : M.Y.Adj u v)
        (h : M.demand u ≤ 1 + (if u = z then 1 else 0) + (if M.Y.Adj x u then 1 else 0)) :
        v ∈ J.fVerts := by
      have d := dem ⟨u,hu⟩
      have pos : 1 ≤ J.cDemand ⟨u,hu⟩ := J.pos_demands _
      by_contra n
      have one : 1 ≤ degIn M.Y (S \ J.fVerts) u := by
        rw [degIn_card]; exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,n⟩,uv⟩⟩
      dsimp only at d
      unfold S at one
      omega
    have zj : z ∈ J.fVerts := by
      by_contra nz
      have ni : i ∉ J.fVerts := fun ij => nz (next i z ij zS zi.symm (by simpa [zi.ne.symm]))
      have lim : (S \ J.fVerts).card ≤ 1 := by
        have := card_sdiff_add_card_eq_card sub
        change S.card ≤ _ at card
        change (S \ J.fVerts).card + _ = S.card at this
        omega
      exact zi.ne (card_le_one_iff.mp lim (mem_sdiff.mpr ⟨zS,nz⟩) (mem_sdiff.mpr ⟨hi,ni⟩))
    exact ⟨zj,next z i zj hi zi (by simp [xz,show M.demand z = 3 from lz])⟩
  have rem (i) (ui : M.IsUnitVert i) (ne : i ≠ x) : i ∈ S := by
    have ir : i ≠ r := fun eq => nr (eq ▸ ui)
    have is' : i ≠ s := fun eq => ns (eq ▸ ui)
    simp [S,ir,is',ne]
  constructor
  · intro i ui xi zi
    have ij := (keep i (rem i ui xi.ne.symm) zi (by simp [xi,show M.demand i = 1 from ui])).2
    have d := dem ⟨i,ij⟩
    have pos : 1 ≤ J.cDemand ⟨i,ij⟩ := J.pos_demands _
    simp only [xi,ite_true,zi.ne.symm,ite_false,show M.demand i = 1 from ui] at d
    omega
  intro A cl
  by_cases lt : A.card ≤ 2
  · exact .inl lt
  have info (i) (hi : i ∈ A) : M.Y.Adj z i ∧ M.demand i ≤ 1 + if M.Y.Adj x i then 1 else 0 := by
    rcases (mem_filter.mp hi).2.2 with ⟨h,g⟩|⟨h,g,k⟩
    · refine ⟨g,?_⟩; rw [show M.demand i = 1 from h]; split <;> omega
    exact ⟨g,by simp [show M.demand i = 2 from h,k]⟩
  have live i hi := keep i ((mem i).mpr (mem_filter.mp (show i ∈ A from hi)).2.1)
    (info i hi).1 (info i hi).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have zj := (live i hi).1
  let v : J.FVert := ⟨z,zj⟩
  have cv : J.IsCUnit v := by
    have h : 1 ≤ J.cDemand v := J.pos_demands _
    have d := dem v
    simp [v,xz,show M.demand z = 3 from lz] at d h
    change J.cDemand v = 1
    unfold v
    omega
  have pv : 0 < J.charge v := by
    rw [ch,twoDeg _ rs]; simp [v,zr.symm,zs.symm]
  have ex := excessAfter M J x z r s ux rs na xr xs zr zs zj sub ch
  let f (i) (hi : i ∈ A) : J.FVert := ⟨i,(live i hi).2⟩
  have cf (i) (hi : i ∈ A) : J.IsCUnit (f i hi) := by
    have d := dem (f i hi)
    have pos : 1 ≤ J.cDemand (f i hi) := J.pos_demands _
    have l := (info i hi).2
    simp only [f,(info i hi).1.ne.symm,ite_false] at d
    change J.cDemand (f i hi) = 1
    unfold f at pos ⊢
    omega
  specialize cl J v f ex.1 bd rfl cv (fun h => (mem_erase.mp (sub h)).1 rfl) ch (fun _ _ => rfl) cf
  have cap (gt : J.H > 14) (K : Finset J.FVert)
      (ku : ∀ i ∈ K, J.IsCUnit i ∧ J.F.Adj v i) (kc : J.F.IsClique (K : Set _)) :
      K.card ≤ 3 := by
    let e : J.F ↪g M.Y := Embedding.induce _
    by_contra! bad
    have ks : K.map e.toEmbedding ⊆ A := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hw
      have zu : M.Y.Adj z u.val := (ku u hu).2
      refine mem_filter.mpr ⟨mem_univ _,(mem _).mp (sub u.property),?_⟩
      have d := dem u
      rw [show S \ J.fVerts = ∅ by rw [ex.2 gt]; exact sdiff_self,degIn_card,filter_empty,card_empty,ite_eq_right zu.ne.symm,
        show J.cDemand u = 1 from (ku _ hu).1] at d
      split at d
      · exact .inr ⟨show M.demand u.val = 2 by omega,zu,by assumption⟩
      exact .inl ⟨show M.demand u.val = 1 by omega,zu⟩
    have ck : M.Y.IsClique (↑(K.map e.toEmbedding) : Set M.Vert) := by
      intro a ha b hb ne
      obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hb
      exact kc hj hk (fun h => ne (congrArg _ h))
    have := (cl _ ks ck (by rw [card_map]; omega)).1
    rw [card_map] at this; omega
  have clique : M.Y.IsClique (A : Set _) := by
    intro a ha b hb ne
    obtain ⟨c,hc,cn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a,b} : Finset M.Vert).card < A.card by rw [card_pair ne]; omega)
    simp at cn
    exact forcedClique J ex.1 sz bd v cv pv cap (f a ha) (f b hb) (f c hc)
      (fun h => ne (congrArg Subtype.val h)) (fun h => cn.1 (congrArg Subtype.val h.symm))
      (fun h => cn.2 (congrArg Subtype.val h.symm)) (cf a ha) (cf b hb) (cf c hc)
      (info a ha).1 (info b hb).1 (info c hc).1
  obtain ⟨n,dbl⟩ := cl A (Subset.refl _) clique (by omega)
  have only (w) (uw : M.IsUnitVert w) (zw : M.Y.Adj z w) : w = x := by
    by_contra ne
    have h := dbl w (mem_filter.mpr ⟨mem_univ _,(mem w).mp (rem w uw ne),.inl ⟨uw,zw⟩⟩)
    exact (by decide : (1 : ℤ) ≠ 2) ((show M.demand w = 1 from uw).symm.trans h)
  right
  refine ⟨n,?_,clique,?_⟩
  · unfold LoadedMinFailure.unitDeg
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext w
    simp only [mem_inter,mem_neighborFinset,NFinset,LoadedMinFailure.units,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => only _ h.2 h.1,by rintro rfl; exact ⟨xz.symm,ux⟩⟩
  intro w hw
  have dw := dbl _ hw
  have xw : M.Y.Adj x w := by
    rcases (mem_filter.mp hw).2.2 with ⟨uw,_⟩|⟨_,_,h⟩
    · exact False.elim ((by decide : (1 : ℤ) ≠ 2) ((show M.demand w = 1 from uw).symm.trans dw))
    exact h
  exact ⟨dw,(info w hw).1,xw,fun j uj zj => ⟨fun _ => only _ uj zj,fun eq => eq.symm ▸ xw.symm⟩⟩

run_cmd do
  for name in [`FailsOff,`one_deg,`two_deg,`bad_potential,`pot_floor,`load_five,`size_eq,`deg_compl] do
    let full := Lean.mkPrivateNameCore `EarthMoon.Local.DoubleComponents (`EarthMoon ++ name)
    Lean.Elab.Command.modifyScope fun s => { s with openDecls := .explicit name full :: s.openDecls }
  for name in [`unit_deg] do
    let full := Lean.mkPrivateNameCore `EarthMoon.Polynomial.LoadedMin (`EarthMoon ++ name)
    Lean.Elab.Command.modifyScope fun s => { s with openDecls := .explicit name full :: s.openDecls }


private lemma squeezeMarks (M : LoadedMinFailure D) (B T : Finset M.Vert)
    (p : M.Vert → ℕ) (bt : B ⊆ T) (hn : T.Nonempty) (ht : T.card ≤ 3)
    (hp : ∀ i, p i ≤ M.load i + degIn M.Y B i) (hf : FailsOff M T p) :
    ∃ A : Finset M.Vert, A.card < M.verts.card ∧ T \ B ⊆ A ∧
      M.potential A + (∑ i ∈ B, (M.load i : ℤ)) ≤ 6 * (B.card : ℤ) - 1 ∧
      ∃ U ⊆ A, T \ B ⊆ U ∧ ∀ i, i ∉ B → i ∉ U →
        (degIn M.Y U i : ℤ) + M.load i + degIn M.Y B i + 1 ≤ M.demand i + p i := by
  obtain ⟨W,Z,dis,zw,pos,n,le⟩ := violation M T p hn ht
    (fun i => (hp i).trans (Nat.add_le_add_left (deg_mon _ bt _) _)) hf
  let A := univ \ (Z ∪ B)
  have d := (dis.mono_left zw).mono_right bt
  have h := bad_potential M B Z d (le.trans (Nat.add_le_add_left (sum_le_sum (fun i _ => hp i)) _))
  -- The violating subset need not itself be minimal. Use the whole positive core
  -- for the release condition and the violating subset for the potential.
  refine ⟨A,?_,?_,?_,?_⟩
  · unfold A
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint d,card_univ,size_eq]
    have := (card_le_univ Z).trans_eq (size_eq M)
    omega
  · intro i hi
    have := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_union.mp e).elim
      (fun h => Finset.disjoint_left.mp dis (zw h) this.1) this.2⟩
  · unfold A; omega
  let U := univ \ (W ∪ B)
  refine ⟨U,sdiff_subset_sdiff (Subset.refl _) (union_subset_union zw (Subset.refl _)),?_,?_⟩
  · intro i hi
    have := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_union.mp e).elim
      (fun h => Finset.disjoint_left.mp dis h this.1) this.2⟩
  intro i ib ia
  have iw : i ∈ W := (mem_union.mp (by
    by_contra bad
    exact ia (mem_sdiff.mpr ⟨mem_univ _,bad⟩))).resolve_right ib
  have hpos := pos i iw
  have hdeg := deg_compl M.Y (W ∪ B) i
  rw [show degIn M.Y (W ∪ B) i = degIn M.Y W i + degIn M.Y B i by
    rw [degIn_card,filter_union,card_union_of_disjoint ((dis.mono_right bt).mono (filter_subset _ _) (filter_subset _ _)),
      ← degIn_card,← degIn_card]] at hdeg
  unfold U LoadedMinFailure.demand
  omega


private lemma edgeLoads (M : LoadedMinFailure D) {u v r : M.Vert}
    (hu : M.IsUnitVert u) (hv : M.IsUnitVert v) (uv : M.Y.Adj u v)
    (vr : v ≠ r) (ur : M.Y.Adj u r) : M.load u ≤ M.load r := by
  by_contra! lt
  let B : Finset M.Vert := {r}
  let p i := M.load i + degIn M.Y B i - if i = u then 1 else 0
  let W := (B : Set M.Vert)ᶜ
  let a : W := ⟨u,by simp [W,B,ur.ne]⟩
  have hf : FailsOff M B p := by
    refine omit_spokes M.Y (fun i => 10 - M.load i) r W (by simp [W,B])
      M.fails_loaded_caps {a} (by simp) (by simp) ?_ (fun i => 10 - p i.val) ?_
    · simp only [mem_singleton,forall_eq]
      exact ⟨ur.symm,by have := load_five M u; change 10 - M.load u < _; omega⟩
    intro i
    have := load_five M i.val
    simp only [p,B,degIn_card,filter_singleton,mem_singleton,show i = a ↔ i.val = u from Subtype.ext_iff,
      adj_comm (u := i.val) (v := r)]
    by_cases e : i.val = u
    · simp [e,ur.symm]
    simp [e]
    split <;> simp; omega
  obtain ⟨A,ltA,_,h,U,ua,_,good⟩ := squeezeMarks M B B p (Subset.refl _)
    (by simp [B]) (by simp [B]) (fun _ => Nat.sub_le ..) hf
  have um : u ∈ U := by
    by_contra out
    have g := good u (by simp [B,ur.ne]) out
    rw [show M.demand u = 1 from hu] at g
    have := one_deg M (show r ∈ B by simp [B]) ur
    unfold p at g; rw [ite_eq_left rfl] at g; omega
  have vm : v ∈ U := by
    by_contra out
    have g := good v (by simp [B,vr]) out
    rw [show M.demand v = 1 from hv] at g
    have := one_deg M um uv.symm
    unfold p at g; omega
  have le := card_le_card (insert_subset (ua um) (singleton_subset_iff.mpr (ua vm)))
  rw [card_pair uv.ne] at le
  have f := pot_floor M A ltA ⟨u,ua um⟩
  unfold excessCapK at f
  simp [B] at h
  omega

private lemma pairMarks (M : LoadedMinFailure D) {u r s : M.Vert}
    (hu : M.IsUnitVert u) (ur : M.Y.Adj u r) (us : M.Y.Adj u s)
    (rs : r ≠ s) (na : ¬M.Y.Adj r s) :
    FailsOff M {u,r,s} (fun i => M.load i + degIn M.Y {r,s} i) := by
  classical
  have hn := pairFail M.Y (fun i => 10 - M.load i) M.fails_loaded_caps u r s
    (by change (deg M.Y u : ℤ) + M.load u - 10 = 1 at hu; have := load_five M u; omega)
    ur us rs na (by have := load_five M r; have := load_five M s; omega)
  let B := (↑({u} : Finset M.Vert) : Set M.Vert)ᶜ
  let x : B := ⟨r,by simp [B,ur.ne.symm]⟩
  let y : B := ⟨s,by simp [B,us.ne.symm]⟩
  let I : Finset B := {x,y}
  let T := (↑({u,r,s} : Finset M.Vert) : Set M.Vert)ᶜ
  let C := (↑I : Set B)ᶜ
  have mem (i : B) : i ∈ C ↔ i.val ≠ r ∧ i.val ≠ s := by
    simp only [C,I,Set.mem_compl_iff,mem_coe,mem_insert,mem_singleton,not_or]
    exact and_congr (not_congr Subtype.ext_iff) (not_congr Subtype.ext_iff)
  have mt i : i ∈ T ↔ i ≠ u ∧ i ≠ r ∧ i ≠ s := by simp [T]
  let e : M.Y.induce T ≃g (M.Y.induce B).induce C := {
    toFun := fun i =>
      ⟨⟨i.val,by simpa [B] using ((mt _).mp i.property).1⟩,(mem _).mpr ((mt _).mp i.property).2⟩
    invFun := fun i => ⟨i.val.val,(mt _).mpr ⟨by simpa [B] using i.val.property,(mem _).mp i.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  by_contra h
  apply hn
  exact transport_survival (a := fun i : T => ((10 - (M.load i.val + degIn M.Y {r,s} i.val) : ℕ) : ℤ))
    (b := fun i : C => ((10 - M.load i.val.val : ℕ) : ℤ) - degIn (M.Y.induce B) I i.val) e (by
      intro i
      unfold I
      rw [twoDeg _ (show x ≠ y from fun h => rs (congrArg Subtype.val h)),twoDeg _ rs]
      change _ = ((10 - M.load i.val : ℕ) : ℤ) - ((if M.Y.Adj r i.val then 1 else 0) +
        (if M.Y.Adj s i.val then 1 else 0) : ℕ)
      have := load_five M i.val
      split_ifs <;> omega) (survives_of_not_fails h)

private lemma atEdge (M : LoadedMinFailure D) {u v r s : M.Vert}
    (hu : M.IsUnitVert u) (hv : M.IsUnitVert v) (uv : M.Y.Adj u v)
    (vr : v ≠ r) (vs : v ≠ s) (ur : M.Y.Adj u r) (us : M.Y.Adj u s)
    (rs : r ≠ s) (na : ¬M.Y.Adj r s) :
    M.load r + M.load s ≤ 2 ∧
    ∀ w, w ≠ r → w ≠ s → M.Y.Adj u w → M.Y.Adj v w → 3 ≤ M.demand w := by
  let B : Finset M.Vert := {r,s}
  obtain ⟨A,ltA,_,h,U,ua,t,good⟩ := squeezeMarks M B (insert u B)
    (fun i => M.load i + degIn M.Y B i) (subset_insert ..)
    (by simp) (by simp [B,rs,ur.ne,us.ne]) (fun _ => le_rfl) (pairMarks M hu ur us rs na)
  have um : u ∈ U := t (by simp [B,ur.ne,us.ne])
  have vm : v ∈ U := by
    by_contra out
    have g := good v (by simp [B,vr,vs]) out
    rw [show M.demand v = 1 from hv] at g
    have := one_deg M um uv.symm
    omega
  have le := card_le_card (insert_subset (ua um) (singleton_subset_iff.mpr (ua vm)))
  rw [card_pair uv.ne] at le
  have f := pot_floor M A ltA ⟨u,ua um⟩
  unfold excessCapK at f
  simp [B,rs] at h
  refine ⟨by omega,?_⟩
  intro w wr ws uw vw
  have wn : w ∉ U := by
    intro wm
    have k := card_le_card (insert_subset (ua wm)
      (insert_subset (ua um) (singleton_subset_iff.mpr (ua vm))))
    rw [card_insert_of_notMem (by simp [uw.ne.symm,vw.ne.symm]),card_pair uv.ne] at k
    omega
  have g := good w (by simp [B,wr,ws]) wn
  have := two_deg M um vm uv.ne uw.symm vw.symm
  omega

run_cmd do
  let full := Lean.mkPrivateNameCore `EarthMoon.Local.ExcessTwelveThirteen `EarthMoon.Rim.eightBound
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := .explicit `eightBound full :: s.openDecls }

section
variable (M : LoadedMinFailure D)

private theorem clique_bound (K : Finset M.Vert) (h : M.Y.IsClique (K : Set M.Vert)) :
    K.card ≤ 8 := by
  let e : M.Y ↪g D := Embedding.induce _
  rw [← card_map (f := e.toEmbedding)]
  apply eightBound D M.isBiplanar_D
  intro x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  exact e.map_rel_iff.mpr (h ha hb (fun h => hne (congrArg _ h)))

private theorem bigClique (C : Finset M.Vert) (hc : M.Y.IsClique (C : Set M.Vert))
    (h6 : 6 ≤ C.card) (hl : ∀ x ∈ C, 11 ≤ M.load x + C.card) :
    M.verts.card = 9 ∧ C.card = 8 := by
  have h8 := clique_bound M C hc
  obtain ⟨hn,_,upperBound,_,_,_,strict_floor,complement_eq⟩ := (loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M
  have hcard : (univ \ C).card = M.verts.card - C.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, size_eq]
  have hf := strict_floor _ (card_pos.mp (by omega : 0 < (univ \ C).card)) (by omega)
  have ht := complement_eq C
  rw [clique_edges M.Y C hc, ← Nat.cast_sum] at ht
  have hsum : C.card * (11 - C.card) ≤ ∑ v ∈ C, M.load v := by
    have he : ∑ _ ∈ C, (11 - C.card) = C.card * (11 - C.card) := by simp
    rw [← he]
    exact sum_le_sum fun v hv => Nat.sub_le_iff_le_add.mpr (hl v hv)

  unfold excessCapK at hf
  generalize C.card = n at *
  interval_cases n <;> norm_num only [Nat.choose] at ht <;> omega

private theorem bigEnd {u v : M.Vert} (hu : M.IsUnitVert u) (hv : M.IsUnitVert v)
    (h : M.Y.Adj u v) (hl : 2 ≤ M.load u) :
    M.verts.card = 9 ∧ M.Y.IsUniversal u ∧
      M.Y.IsClique (↑(insert u ((M.Y.neighborFinset u).erase v)) : Set M.Vert) := by
  let N := M.Y.neighborFinset u
  let C := insert u (N.erase v)
  have hmem (x : M.Vert) : x ∈ N.erase v ↔ x ≠ v ∧ M.Y.Adj u x := by
    simp [N]
  have hmono (x : M.Vert) (hx : x ∈ N.erase v) : M.load u ≤ M.load x :=
    edgeLoads M hu hv h ((hmem x).mp hx).1.symm ((hmem x).mp hx).2
  have hc : M.Y.IsClique (C : Set M.Vert) := by
    rw [show C = insert u (N.erase v) from rfl, coe_insert, isClique_insert]
    refine ⟨?_, fun x hx _ => ((hmem x).mp hx).2⟩
    intro x hx y hy hne
    have hpx := hmono x hx
    have hpy := hmono y hy
    obtain ⟨xv,hx'⟩ := (hmem x).mp hx
    obtain ⟨yv,hy'⟩ := (hmem y).mp hy
    by_contra hn
    have hh := (atEdge M hu hv h xv.symm yv.symm hx' hy' hne hn).1
    omega
  have hcard : C.card = N.card := by
    rw [show C = insert u (N.erase v) from rfl, card_insert_of_notMem (by simp [hmem])]
    exact card_erase_add_one ((mem_neighborFinset _ _ _).mpr h)
  have hd : N.card + M.load u = 11 := unit_deg M hu
  have := load_five M u
  obtain ⟨hn,he⟩ := bigClique M C hc (by omega) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · omega
    · have := hmono x hx'
      omega)
  refine ⟨hn, (M.Y.degree_eq_card_sub_one u).mp ?_, hc⟩
  rw [size_eq, ← card_neighborFinset_eq_degree]
  change N.card = _
  omega

-- A heavy endpoint would be universal on nine vertices. Its mate would then
-- also be heavy, completing the eight-vertex clique to a forbidden K₉.
private theorem smallEnd {u v : M.Vert} (hu : M.IsUnitVert u) (hv : M.IsUnitVert v)
    (h : M.Y.Adj u v) : M.load u ≤ 1 := by
  by_contra! hl
  obtain ⟨hn,hun,hc⟩ := bigEnd M hu hv h hl
  have hdeg := unit_deg M hv
  have hvlt := M.Y.degree_lt_card_verts v
  rw [← card_neighborFinset_eq_degree, size_eq] at hvlt
  have hvun := (bigEnd M hv hu h.symm (by omega)).2.1
  have ht : M.Y.IsClique (↑(univ : Finset M.Vert) : Set M.Vert) := by
    intro x _ y _ hne
    by_cases hx : x = v
    · subst x; exact hvun hne
    by_cases hy : y = v
    · subst y; exact (hvun hne.symm).symm
    have hmem (z : M.Vert) (hz : z ≠ v) :
        z ∈ insert u ((M.Y.neighborFinset u).erase v) := by
      by_cases hzu : z = u
      · exact mem_insert.mpr (Or.inl hzu)
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hz, (mem_neighborFinset _ _ _).mpr
        (hun (Ne.symm hzu))⟩))
    exact hc (hmem x hx) (hmem y hy) hne
  have he := clique_bound M univ ht
  rw [card_univ, size_eq] at he
  omega

private lemma noMixed {u v w : M.Vert} (hu : M.IsUnitVert u) (hv : M.IsUnitVert v)
    (h : M.Y.Adj u v) (g : M.Y.Adj u w) (vw : M.Y.Adj v w) (hw : M.demand w ≤ 2) : False := by
  let N := M.Y.neighborFinset u
  let S := (N.erase v).erase w
  have hc : M.Y.IsClique (↑(insert u S) : Set M.Vert) := by
    rw [coe_insert,isClique_insert]
    simp only [mem_coe,S,N,mem_erase,mem_neighborFinset]
    refine ⟨?_,fun i hi _ => hi.2.2⟩
    intro r hr s hs ne
    simp only [mem_coe,mem_erase,mem_neighborFinset] at hr hs
    by_contra na
    have := (atEdge M hu hv h hr.2.1.symm hs.2.1.symm hr.2.2 hs.2.2 ne na).2
      w hr.1.symm hs.1.symm g vw
    omega
  have h8 := clique_bound M _ hc
  have hv' : v ∈ N := (mem_neighborFinset _ _ _).mpr h
  have hw' : w ∈ N.erase v := mem_erase.mpr ⟨vw.ne.symm, (mem_neighborFinset _ _ _).mpr g⟩
  rw [card_insert_of_notMem (by simp [S,N])] at h8
  unfold S at h8
  rw [card_erase_of_mem hw', card_erase_of_mem hv'] at h8
  have hd : N.card + M.load u = 11 := unit_deg M hu
  have := smallEnd M hu hv h
  omega
end
private lemma oneSuppress {K : Type*} [CommRing K] (r s x E : K) {a b l : ℕ}
    (ha : a ≤ l) (hb : b ≤ l) (hab : l ≤ a+b)
    (hr : r ^ (a+1) = 0) (hs : s ^ (b+1) = 0)
    (hx : x ^ (l+1) = 0)
    (h : (r-x)*((s-x)*E) = 0) :
    (r^a*s^b)*((s-x)*E) = 0 := by
  let P : Polynomial K := ∑ i ∈ range (l+1), Polynomial.X ^ i * Polynomial.C (s^(l-i))
  have val (v : K) : P.eval v = ∑ i ∈ range (l+1), v ^ i * s ^ (l-i) := by
    simp [P,Polynomial.eval_finsetSum]
  let F := (s-x)*E
  have annih (v : K) (hv : v ^ (l+1) = 0) : P.eval v * (s-v) = 0 := by
    have geo := geom_sum₂_mul v s (l+1)
    rw [Nat.add_sub_cancel] at geo
    rw [val,← neg_sub v, mul_neg,geo,hv,
      pow_eq_zero_of_le (by omega : b+1 ≤ (l+1)) hs,sub_self,neg_zero]
  have d : Polynomial.X - Polynomial.C x ∣ P - Polynomial.C (P.eval x) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  obtain ⟨Q,hQ⟩ := d
  have eq (v : K) : P.eval v - P.eval x = (v-x)*Q.eval v := by
    simpa using congrArg (Polynomial.eval v) hQ
  have zero : P.eval r * F = 0 := by
    have xf : P.eval x * F = 0 := by unfold F; rw [← mul_assoc,annih x hx,zero_mul]
    change (r-x)*F = 0 at h
    rw [sub_eq_iff_eq_add.mp (eq r),add_mul,mul_right_comm,h,zero_mul,xf,add_zero]
  have top : s^(a+b-l) * P.eval r = r^a*s^b := by
    rw [val,mul_sum,sum_eq_single_of_mem a (mem_range.mpr (by omega))]
    · rw [mul_left_comm,← pow_add,show a+b-l+(l-a)=b by omega]
    intro i _ ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [mul_left_comm,← pow_add,pow_eq_zero_of_le (by omega : b+1 ≤ a+b-l+(l-i)) hs,mul_zero]
    rw [pow_eq_zero_of_le gt hr,zero_mul,mul_zero]
  rw [← top,mul_assoc,zero,mul_zero]

section
variable {A B : Type*} [Fintype A] [Fintype B]
private lemma oneDetect (G : SimpleGraph A) (J : SimpleGraph B) (e : J ↪g G)
    (a : A → ℕ) (b : B → ℕ) (x y : A) (t : B)
    (ne : x ≠ y) (na : ¬G.Adj x y) (ex : ∀ i, e i ≠ x) (ey : ∀ i, e i ≠ y)
    (full : ∀ i, i ≠ x → i ≠ y → ∃ j, e j = i)
    (xt : G.Adj x (e t)) (yt : G.Adj y (e t))
    (l : ℕ) (bx : a x ≤ l) (by' : a y ≤ l) (bt : a (e t) ≤ l) (ab : l ≤ a x + a y)
    (hb : ∀ i, a (e i) = b i + (if G.Adj x (e i) ∧ i ≠ t then 1 else 0) +
      (if G.Adj y (e i) then 1 else 0))
    (hf : GraphCapFails G a) :
    GraphCapFails J b := by
  classical
  let I := cappedIdeal a
  let K := MvPolynomial A ℚ ⧸ I
  let alg : Algebra ℚ K := ((Ideal.Quotient.mk I).comp MvPolynomial.C).toAlgebra
  let z (i : A) := Ideal.Quotient.mk I (X i)
  have hz i : z i ^ (a i + 1) = 0 := by
    unfold z
    rw [← _root_.map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i,rfl⟩
  let W : Set A := {i | i ≠ x}
  let Y : W := ⟨y,ne.symm⟩
  let g : G.induce W ↪g G := Embedding.induce W
  let k : J ↪g G.induce W := {
    toFun := fun i => ⟨e i,ex i⟩
    inj' := fun _ _ h => e.injective (congrArg Subtype.val h)
    map_rel_iff' := e.map_rel_iff }
  let N (v : A) := univ.filter fun i => G.Adj v (e i)
  let P (v : A) (S : Finset B) := ∏ i ∈ S, (z v - z (e i))
  let L := (N x).erase t
  let w := z x ^ a x * z y ^ a y
  have wx : w * z x = 0 := by unfold w; rw [mul_right_comm,← pow_succ,hz,zero_mul]
  have wy : w * z y = 0 := by unfold w; rw [mul_assoc,← pow_succ,hz,mul_zero]
  intro ω u hu
  obtain ⟨ω₁,h₁⟩ := factor_one k Y (fun i h => ey i (congrArg Subtype.val h))
    (fun i hi => by
      obtain ⟨j,hj⟩ := full i.val i.property (fun h => hi (Subtype.ext h))
      exact ⟨j,Subtype.ext hj⟩) ω (z ∘ g)
  obtain ⟨ω₂,h₂⟩ := factor_one g x (fun i => i.property)
    (fun i hi => ⟨⟨i,hi⟩,rfl⟩) ω₁ z
  have eq : (∏ j ∈ univ.filter (fun j => G.Adj x (g j)), (z x - z (g j))) = P x (N x) := by
    symm
    apply prod_bij (fun i _ => k i)
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => k.injective h
    · intro i hi
      have adj := (mem_filter.mp hi).2
      obtain ⟨j,hj⟩ := full i.val i.property (fun h => na (h ▸ (show G.Adj x i.val from adj)))
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [hj]; exact adj⟩,Subtype.ext hj⟩
    · exact fun _ _ => rfl
  rw [eq,h₁] at h₂
  let Q := gval ω (z ∘ e)
  change gval ω₂ z = P x (N x) * (P y (N y) * Q) at h₂
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr ((capFails_iff_coeff_zero.2.1 _ _).mpr (hf ω₂))
  simp only [graphPolynomial,_root_.map_prod,_root_.map_sub] at h
  change gval ω₂ z = 0 at h
  have fac (i) (it : G.Adj i (e t)) :
      P i (N i) = (z i - z (e t))*P i ((N i).erase t) :=
    (mul_prod_erase _ (fun j => z i - z (e j)) (show t ∈ N i from mem_filter.mpr ⟨mem_univ _,it⟩)).symm
  have temp := oneSuppress (z x) (z y) (z (e t))
    (P x L * P y ((N y).erase t) * Q) bx by' ab (hz x) (hz y)
    (pow_eq_zero_of_le (Nat.succ_le_succ bt) (hz _)) (by
      rw [h₂,fac x xt,fac y yt] at h
      unfold L
      convert! h using 1; ring)
  have zero : w * (P x L * (P y (N y) * Q)) = 0 := by
    rw [fac y yt]; unfold w; convert! temp using 1; ring
  let Z := z ∘ e
  have r1 : w * P x L = w * ∏ i ∈ L, -Z i := vanishProd _ _ wx Z _
  have r2 : w * P y (N y) = w * ∏ i ∈ N y, -Z i := vanishProd _ _ wy Z _
  rw [← mul_assoc,r1,mul_right_comm,← mul_assoc,r2,Finset.prod_neg Z,Finset.prod_neg Z] at zero
  have v : w * ((∏ i ∈ L, Z i) * (∏ i ∈ N y, Z i)) * Q = 0 := by
    apply ((IsUnit.neg isUnit_one).pow L.card).mul_right_eq_zero.mp
    apply ((IsUnit.neg isUnit_one).pow (N y).card).mul_right_eq_zero.mp
    convert! zero using 1; ring
  let shift (S : Finset B) : A →₀ ℕ := ∑ i ∈ S, Finsupp.single (e i) 1
  let d := Finsupp.single x (a x) + Finsupp.single y (a y) + (shift L + shift (N y))
  have tag (S : Finset B) i : shift S (e i) = if i ∈ S then 1 else 0 := by
    simp [shift,Finsupp.single_apply,e.injective.eq_iff]
  have cap : ∀ i, (d + u.mapDomain e) i ≤ a i := by
    intro i
    by_cases xi : i = x
    · subst i
      rw [add_apply,Finsupp.mapDomain_of_notMem_range u x (by rintro ⟨j,rfl⟩; exact ex j rfl)]
      simp [d,shift,ne,ex]
    by_cases yi : i = y
    · subst i
      rw [add_apply,Finsupp.mapDomain_of_notMem_range u y (by rintro ⟨j,rfl⟩; exact ey j rfl)]
      simp [d,shift,ne.symm,ey]
    obtain ⟨j,rfl⟩ := full i xi yi
    rw [add_apply,Finsupp.mapDomain_apply_of_injective e.injective,hb]
    simp only [d,add_apply,Finsupp.single_apply,xi,yi,ite_false,tag,L,N,
      mem_erase,mem_filter,mem_univ,true_and]
    have := hu j
    split_ifs <;> first | omega | tauto
  have mem : monomial d (1 : ℚ) * MvPolynomial.rename e (graphPolynomial J ω) ∈ cappedIdeal a := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have eq (S : Finset B) : monomial (shift S) (1 : ℚ) = ∏ i ∈ S, X (e i) :=
      monomial_sum_one _ _
    have hm : monomial d (1 : ℚ) = (X x ^ a x * X y ^ a y) *
        ((∏ i ∈ L, X (e i)) * (∏ i ∈ N y, X (e i))) := by
      rw [← eq,← eq]
      simp only [X,monomial_pow,monomial_mul_monomial,one_pow,mul_one]
      congr 2
      unfold d
      ext i; simp [Finsupp.single_apply]
    rw [hm]
    simp only [graphPolynomial,_root_.map_prod,_root_.map_sub,_root_.map_mul,_root_.map_pow,
      rename_X]
    exact v
  have res := (capFails_iff_coeff_zero.2.1 _ _).mp mem _ cap
  rwa [coeff_monomial_mul,one_mul,coeff_rename_mapDomain e e.injective] at res

end

private lemma omitMark (M : LoadedMinFailure D) {a r : M.Vert} (ar : M.Y.Adj a r)
    (lt : M.load r < M.load a) :
    FailsOff M {r} (fun i => M.load i + degIn M.Y {r} i - if i = a then 1 else 0) := by
  classical
  let W := (↑({r} : Finset M.Vert) : Set M.Vert)ᶜ
  let t : W := ⟨a,by simp [W,ar.ne]⟩
  refine omit_spokes M.Y (fun i => 10 - M.load i) r W (by simp [W])
    M.fails_loaded_caps {t} (by simp) (by simp) ?_
    (fun i => 10 - (M.load i.val + degIn M.Y {r} i.val - if i.val = a then 1 else 0)) ?_
  · simp only [mem_singleton,forall_eq]
    exact ⟨ar.symm,by have := load_five M a; change 10 - M.load a < _; omega⟩
  intro i
  have := load_five M i.val
  simp only [degIn_card,filter_singleton,mem_singleton,show i = t ↔ i.val = a from Subtype.ext_iff,
    adj_comm (u := i.val) (v := r)]
  by_cases e : i.val = a
  · simp [e,ar.symm]
  simp [e]
  split <;> simp; omega

private lemma omitMarks (M : LoadedMinFailure D) {a r s : M.Vert} (ar : M.Y.Adj a r)
    (as' : M.Y.Adj a s) (rs : r ≠ s) (na : ¬M.Y.Adj r s) :
    FailsOff M {r,s} (fun i => M.load i + degIn M.Y {r,s} i - if i = a then 1 else 0) := by
  classical
  let T := (↑({r,s} : Finset M.Vert) : Set M.Vert)ᶜ
  let e : M.Y.induce T ↪g M.Y := Embedding.induce _
  let u : T := ⟨a,by simp [T,ar.ne,as'.ne]⟩
  have skips (i : T) : i.val ≠ r ∧ i.val ≠ s := by simpa [T] using i.property
  refine oneDetect M.Y _ e (fun i => 10 - M.load i)
    (fun i => 10 - (M.load i.val + degIn M.Y {r,s} i.val - if i.val = a then 1 else 0)) r s u rs na
    (fun i => (skips i).1) (fun i => (skips i).2)
    (fun i ir is' => ⟨⟨i,by simp [T,ir,is']⟩,rfl⟩)
    ar.symm as'.symm 10 (by omega) (by omega) (by omega) (by have := load_five M r; have := load_five M s; omega)
    ?_ M.fails_loaded_caps
  intro i
  simp only [show e i = i.val from rfl]
  rw [twoDeg _ rs]
  by_cases h : i.val = a
  · have eq : i = u := Subtype.ext h
    have := load_five M a; simp [eq,u,ar.symm,as'.symm]; omega
  have iu : i ≠ u := fun e => h (congrArg Subtype.val e)
  have := load_five M i.val
  simp only [h,ite_false,Nat.sub_zero]
  split_ifs <;> first | omega | tauto

set_option maxHeartbeats 500000 in
private lemma diamondCut (M : LoadedMinFailure D) {x y a b : M.Vert}
    (ux : M.IsUnitVert x) (uy : M.IsUnitVert y) (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (xy : x ≠ y) (na : ¬M.Y.Adj x y) (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (ya : M.Y.Adj y a) (yb : M.Y.Adj y b) (ab : M.Y.Adj a b)
    (B : Finset M.Vert) (ne : B.Nonempty) (n : B.card ≤ 2)
    (hx : x ∉ B) (hy : y ∉ B) (ha : a ∉ B) (hb : b ∉ B)
    (pos : 1 ≤ degIn M.Y B a)
    (hf : FailsOff M B (fun i => M.load i + degIn M.Y B i - if i = a then 1 else 0)) : False := by
  classical
  let T := (B : Set M.Vert)ᶜ
  let G := M.Y.induce T
  let p i := M.load i + degIn M.Y B i - if i = a then 1 else 0
  let c (i : T) := ((10 - p i.val : ℕ) : ℤ)
  let X : T := ⟨x,hx⟩
  let Y : T := ⟨y,hy⟩
  let A : T := ⟨a,ha⟩
  let C : T := ⟨b,hb⟩
  let U : Finset T := {X,Y,C,A}
  let L := (U : Set T)ᶜ
  let f : L ↪ M.Vert := (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  have loss i : degIn M.Y B i + degIn M.Y (univ \ B) i = deg M.Y i := deg_compl _ _ _
  have d (i : T) : deg G i = degIn M.Y (univ \ B) i.val := by
    apply Nat.card_congr
    exact ⟨fun j => ⟨j.val.val,mem_sdiff.mpr ⟨mem_univ _,j.val.property⟩,j.property⟩,
      fun j => ⟨⟨j.val,(mem_sdiff.mp j.property.1).2⟩,j.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  have hd (i : T) : (deg G i : ℤ) - c i = M.demand i.val - if i.val = a then 1 else 0 := by
    have := loss i.val
    have := load_five M i.val
    have lim : degIn M.Y B i.val ≤ 2 := by rw [degIn_card]; exact (card_filter_le _ _).trans n
    rw [d]
    unfold c p LoadedMinFailure.demand
    by_cases h : i.val = a
    · have : 1 ≤ degIn M.Y B i.val := h.symm ▸ pos
      rw [ite_eq_left h,ite_eq_left h]; omega
    rw [ite_eq_right h,ite_eq_right h]; omega
  have pay : PaysDemands G U (fun i => (deg G i : ℤ) - c i) := by
    let ix : U := ⟨X,by simp [U]⟩
    let iy : U := ⟨Y,by simp [U]⟩
    let ic : U := ⟨C,by simp [U]⟩
    let ia : U := ⟨A,by simp [U]⟩
    have all (i : U) : i = ix ∨ i = iy ∨ i = ic ∨ i = ia := by
      have hi := i.property
      simp only [U,mem_insert,mem_singleton] at hi
      exact hi.imp Subtype.ext (fun h => h.imp Subtype.ext (fun k => k.imp Subtype.ext Subtype.ext))
    refine ⟨⟨X,ix.property⟩,fun ω => ?_⟩
    obtain ⟨t,h,tx,ty,tc,ta⟩ := fanPay2 (G.induce (U : Set T)) ix iy ic ia
      (fun e => xy (congrArg (fun i : U => i.val.val) e)) na xb xa yb ya ab.symm all ω
    refine ⟨t,h,fun i => ?_⟩
    dsimp only
    rw [hd]
    rcases all i with rfl|rfl|rfl|rfl <;>
      simp only [ix,iy,ia,ic,X,Y,A,C,xa.ne,ya.ne,ab.ne.symm,ite_false,ite_true,
        show M.demand x = 1 from ux,show M.demand y = 1 from uy,show M.demand a = 2 from da,
        show M.demand b = 2 from db] at tx ty tc ta ⊢ <;> omega
  have fs (j : L) : f j ∉ B ∧ f j ∉ ({x,y,a,b} : Finset M.Vert) := by
    refine ⟨j.val.property,?_⟩
    intro h
    apply j.property
    simp only [mem_coe,U,mem_insert,mem_singleton] at h ⊢
    rcases h with h|h|h|h
    · exact .inl (Subtype.ext h)
    · exact .inr (.inl (Subtype.ext h))
    · exact .inr (.inr (.inr (Subtype.ext h)))
    · exact .inr (.inr (.inl (Subtype.ext h)))
  have lt : Fintype.card L < M.verts.card := by
    obtain ⟨r,hr⟩ := ne
    have t := card_lt_univ_of_notMem (s := univ.map f) (x := r) (by
      intro h; obtain ⟨j,_,rfl⟩ := mem_map.mp h; exact (fs j).1 hr)
    rwa [card_map,card_univ,size_eq] at t
  have surv := (restriction M (H := G.induce L) f (fun _ _ => Iff.rfl) lt p (by
    intro i
    have le : deg (G.induce L) i ≤ deg G i.val := by
      apply Nat.card_le_card_of_injective (fun j => ⟨j.val.val,j.property⟩)
      intro j k h
      have eq : j.val.val = k.val.val := Subtype.mk.inj h
      exact Subtype.ext (Subtype.ext eq)
    rw [d] at le
    have l : M.load (f i) + deg M.Y (f i) ≤ deg D (f i).val := M.load_le_deg_loss _
    change _ ≤ degIn M.Y (univ \ B) (f i) at le
    have := loss (f i)
    unfold p; omega) (by
      intro Z hz
      have h (i) (hi : i ∈ Z) : i ∉ B ∧ i ∉ ({x,y,a,b} : Finset M.Vert) := by
        obtain ⟨j,rfl⟩ := hz i hi
        exact fs j
      refine le_trans (Nat.add_le_add_left (sum_le_sum (s := Z)
        (fun i _ => show p i ≤ M.load i + degIn M.Y B i from Nat.sub_le _ _)) _) ?_
      apply high_budget M {x,y,a,b} B (by simp [xy,xa.ne,xb.ne,ya.ne,yb.ne,ab.ne]) n Z
        (Finset.disjoint_left.mpr (fun i hi => (h i hi).1))

      have di : Disjoint ({x,y,a,b} : Finset M.Vert) (Z ∪ B) := by
        apply Finset.disjoint_left.mpr
        intro j hj hm
        rcases mem_union.mp hm with jz|jb
        · exact (h j jz).2 hj
        simp at hj; rcases hj with rfl|rfl|rfl|rfl <;> contradiction
      exact di)).2
  have res := (reciprocal_reversal_and_cut_gluing G).2.1 c U (by convert! surv using 1) (.inr pay)
  obtain ⟨u,hu,hne⟩ := res.2 (orient _)
  have hf1 : GraphCapFails G (fun i => 10 - p i.val) := by unfold FailsOff at hf; convert! hf using 1
  exact hne (hf1 _ u (fun i => Int.ofNat_le.mp (hu i)))


private lemma diamondSide (M : LoadedMinFailure D) {x y a b : M.Vert}
    (ux : M.IsUnitVert x) (uy : M.IsUnitVert y) (da : M.IsDoubleVert a) (db : M.IsDoubleVert b)
    (xy : x ≠ y) (na : ¬M.Y.Adj x y) (xa : M.Y.Adj x a) (xb : M.Y.Adj x b)
    (ya : M.Y.Adj y a) (yb : M.Y.Adj y b) (ab : M.Y.Adj a b) :
    let P i := i ≠ x ∧ i ≠ y ∧ i ≠ b ∧ M.Y.Adj a i
    M.load a = 2 ∧ (∀ i, P i → 2 ≤ M.load i) ∧
    ∀ i j, P i → P j → i ≠ j → M.Y.Adj i j := by
  classical
  intro P
  have cut := diamondCut M ux uy da db xy na xa xb ya yb ab
  have le (i) (hi : P i) : M.load a ≤ M.load i := by
    by_contra! lt
    exact cut {i} (by simp) (by simp) (by simp [hi.1.symm]) (by simp [hi.2.1.symm])
      (by simp [hi.2.2.2.ne]) (by simp [hi.2.2.1.symm]) (one_deg M (by simp) hi.2.2.2)
      (omitMark M hi.2.2.2 lt)
  have cl (i j) (hi : P i) (hj : P j) (ne : i ≠ j) : M.Y.Adj i j := by
    by_contra bad
    exact cut {i,j} (by simp) (by rw [card_pair ne]) (by simp [hi.1.symm,hj.1.symm])
      (by simp [hi.2.1.symm,hj.2.1.symm]) (by simp [hi.2.2.2.ne,hj.2.2.2.ne])
      (by simp [hi.2.2.1.symm,hj.2.2.1.symm]) (one_deg M (by simp) hi.2.2.2)
      (omitMarks M hi.2.2.2 hj.2.2.2 ne bad)
  let N := M.Y.neighborFinset a
  let S := ((N.erase x).erase y).erase b
  let K := insert a S
  have m (i) : i ∈ S ↔ P i := by simp [S,N,P]; tauto
  have hc : M.Y.IsClique (K : Set M.Vert) := by
    rw [show K = insert a S from rfl,coe_insert,isClique_insert]
    exact ⟨fun i hi j hj => cl _ _ ((m i).mp hi) ((m j).mp hj),fun i hi _ => ((m i).mp hi).2.2.2⟩
  have n : K.card + M.load a = 10 := by
    have d : (deg M.Y a : ℤ) + M.load a - 10 = 2 := da
    have dn : N.card = deg M.Y a := by
      unfold N
      rw [card_neighborFinset_eq_degree,← card_neighborSet_eq_degree,
        ← Nat.card_eq_fintype_card]; rfl
    unfold K
    rw [card_insert_of_notMem (by simp [m,P])]
    unfold S
    rw [card_erase_of_mem (by simp [N,ab,yb.ne.symm,xb.ne.symm]),
      card_erase_of_mem (by simp [N,ya.symm,xy.symm]),card_erase_of_mem (by simp [N,xa.symm])]
    have := load_five M a
    omega
  have kn := clique_bound M K hc
  have out : ({x,y,b} : Finset M.Vert) ⊆ univ \ K := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [K,m,P,xa.ne,ya.ne,ab.ne.symm]
  have k3 := card_le_card out
  rw [card_insert_of_notMem (by simp [xy,xb.ne]), card_pair yb.ne] at k3
  have ht := ((loaded_minimum_properties D M.isBiplanar_D M.capTenFail_D).2 M)
  have lt : (univ \ K).card < M.verts.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,size_eq]
    have := ht.1
    have := load_five M a
    omega
  have f := pot_floor M _ lt (card_pos.mp (by omega))
  unfold excessCapK at f
  have h := ht.2.2.2.2.2.2.2 K
  rw [clique_edges M.Y K hc] at h
  have sm : (K.card : ℤ) * M.load a ≤ ∑ i ∈ K, (M.load i : ℤ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    exact Int.ofNat_le.mpr (le i ((m i).mp hi))
  have := ht.2.2.1
  have := load_five M a
  have ka : M.load a = 2 := by
    have lo : 5 ≤ K.card := by omega
    generalize K.card = l at *
    interval_cases l <;> norm_num only [Nat.choose,Nat.cast_ofNat,Nat.cast_succ,Nat.cast_zero] at h sm <;> omega
  exact ⟨ka,fun i hi => ka ▸ le i hi,cl⟩


private lemma fourContact {U : Finset R.FVert} (n : U.card = 4)
    (cu : ∀ i ∈ U, R.IsCUnit i) (cl : R.F.IsClique (U : Set R.FVert))
    (hh : R.H ≤ 17) (bd : ∀ i, R.charge i ≤ 7) {a z : R.FVert}
    (az : a ≠ z) (ha : a ∈ U) (hz : z ∈ U) (pz : 3 ≤ R.charge z) (pa : R.charge a ≤ 3)
    (sidecl : R.F.IsClique (↑(side R univ U a) : Set R.FVert)) : False := by
  have cap (i) : q R univ i ≤ 7 := by rw [qUniv]; exact bd _
  have tri (j) (hj : j ∈ U) : Tri R (U.erase j) :=
    ⟨by rw [card_erase_of_mem hj,n],fun _ h => cu _ (mem_erase.mp h).2,
      fun _ hi _ hk => cl (mem_erase.mp hi).2 (mem_erase.mp hk).2⟩
  have lower (i j : R.FVert) (hi : i ∈ U) (ij : R.F.Adj i j) (k) (hk : k ∈ U)
      (ik : i ≠ k) (nj : j ∉ U.erase k) : R.charge i ≤ R.charge j := by
    by_contra! lt
    have t := tri _ hk
    obtain ⟨A,_,sub,le⟩ := singleTest R (subset_univ _) (Tri.link R t) t.cu (Tri.nbr R t)
      (fun l _ => (cap l).trans (by decide)) (mem_erase.mpr ⟨ik,hi⟩) (mem_univ j) nj
      (fun l _ _ _ => (cap l).trans (by decide)) ij (by rwa [qUniv,qUniv])
    have := floor12 R ((show 3 ≤ (U.erase k).card from t.n.ge).trans (card_le_card sub))
    rw [total] at le; omega
  have qa := lower z a hz (cl hz ha az.symm) a ha az.symm (notMem_erase _ _)
  have qj (j) (hj : j ∈ U) : 3 ≤ R.charge j := by
    by_cases h : z = j
    · rwa [← h]
    exact pz.trans (lower z j hz (cl hz hj h) j hj h (notMem_erase _ _))
  let W := side R univ U a
  have all (j) (hj : j ∈ U) (i) (hi : i ∈ W) : R.F.Adj j i := by
    obtain ⟨_,ni,ai⟩ := sideMem R hi
    by_cases e : j = a
    · exact e.symm ▸ ai
    have qi := lower a i ha ai j hj (Ne.symm e) (fun h => ni (mem_erase.mp h).2)
    have t := tri j hj
    have aj := cl ha hj (Ne.symm e)
    by_contra bad
    have m : a ∈ U.erase j := mem_erase.mpr ⟨(Ne.symm e),ha⟩
    have sub := avoid R (subset_univ (U.erase j)) (notMem_erase j U)
      (show i ∉ U.erase j from fun h => ni (mem_erase.mp h).2)
    have ne : j ≠ i := fun eq => ni (eq ▸ hj)
    have sm (k) : q R (univ \ {j,i}) k ≤ 9 := by
      rw [qdiff R (subset_univ _),twoDeg _ ne]
      have := cap k; split_ifs <;> omega
    have hf := markPair R (card_pos.mpr ⟨a,mem_univ _⟩) (fun k _ => (cap k).trans (by decide))
      (mem_univ a) (mem_univ j) (mem_univ i) (cu _ ha) aj ai ne bad
      (by rw [qUniv,qUniv,qUniv]; have := bd i
          have := lower j a hj aj.symm a ha e (notMem_erase _ _); omega)
      (fun k _ => (sm k).trans (by decide))
    obtain ⟨A,_,us,h⟩ := release R (Tri.link R t) t.cu sub (erase_subset _ _) hf
      (fun _ _ => le_rfl) (fun k _ _ => sm k) m (by simp)
    have hd := delta R (subset_univ ({j,i} : Finset R.FVert))
    rw [total,sum_insert (by simp [ne]),sum_singleton,qUniv,qUniv,card_pair ne] at hd
    have := floor12 R (t.n.ge.trans (card_le_card us))
    have := qj j hj
    omega
  have big := cliqueBound R (U ∪ W) (by
    intro i hi j hj ne
    rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with g|g
    · exact cl h g ne
    · exact all i h j g
    · exact (all j g i h).symm
    exact sidecl h g ne)
  have dis : Disjoint U W := Finset.disjoint_left.mpr fun i hi h => (sideMem R h).2.1 hi
  rw [card_union_of_disjoint dis,n] at big
  have cnt := sideSize R (subset_univ U) (cu a ha)
  rw [inClique R cl ha,n,qUniv] at cnt
  unfold W at big; omega


private lemma noOneUnit {x r s : M.Vert} (ux : M.IsUnitVert x)
    (rs : r ≠ s) (na : ¬M.Y.Adj r s) (xr : M.Y.Adj x r) (xs : M.Y.Adj x s)
    (hh : R.H ≤ 17) (bd : ∀ i, R.charge i ≤ 7) (out : x ∉ R.fVerts)
    (v y a b : R.FVert) (vr : M.Y.Adj v.val r) (vs : M.Y.Adj v.val s)
    (xv : M.Y.Adj x v.val)
    (ch : ∀ i : R.FVert, R.charge i =
      M.load i.val + degIn M.Y {r,s} i.val - (if i.val = v.val then 1 else 0))
    (cv : R.IsCUnit v) (cy : R.IsCUnit y) (ca : R.IsCUnit a) (cb : R.IsCUnit b)
    (vy : R.F.Adj v y) (va : R.F.Adj v a) (vb : R.F.Adj v b)
    (ya : R.F.Adj y a) (yb : R.F.Adj y b) (ab : R.F.Adj a b)
    (uy : M.IsUnitVert y.val) (da : M.IsDoubleVert a.val) (db : M.IsDoubleVert b.val)
    (xa : M.Y.Adj x a.val) (xb : M.Y.Adj x b.val) (xy : ¬ M.Y.Adj x y.val)
    (yr : y.val ≠ r) (ys : y.val ≠ s) (br : b.val ≠ r) (bs : b.val ≠ s) : False := by
  have ne (i : R.FVert) : i.val ≠ x := fun e => out (e ▸ i.property)
  obtain ⟨p,l,c⟩ := diamondSide M ux uy da db (ne y).symm xy xa xb ya yb ab
  have h : 2 ≤ M.load v.val := l v.val ⟨ne _,(show M.Y.Adj v.val y.val from vy).ne,
    (show M.Y.Adj v.val b.val from vb).ne,va.symm⟩
  let U : Finset R.FVert := {v,y,a,b}
  have n : U.card = 4 := by simp [U,vy.ne,va.ne,vb.ne,ya.ne,yb.ne,ab.ne]
  have cu : ∀ i ∈ U, R.IsCUnit i := by simp [U,cv,cy,ca,cb]
  have cl : R.F.IsClique (U : Set R.FVert) := by
    intro i hi j hj ne
    simp only [mem_coe,U,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | apply Adj.symm; assumption
  have pv : 3 ≤ R.charge v := by
    rw [ch,twoDeg M.Y rs,ite_eq_left vr.symm,ite_eq_left vs.symm,ite_eq_left rfl]; omega
  have pa : R.charge a ≤ 3 := by
    have ha : ¬ (M.Y.Adj r a.val ∧ M.Y.Adj s a.val) :=
      fun h => na (c _ _ ⟨xr.ne.symm,yr.symm,br.symm,h.1.symm⟩
        ⟨xs.ne.symm,ys.symm,bs.symm,h.2.symm⟩ rs)
    rw [ch,twoDeg M.Y rs,p]
    split_ifs <;> first | omega | tauto
  apply fourContact R n cu cl hh bd va.ne.symm (by simp [U]) (by simp [U]) pv pa
  have ext (i) (hi : i ∈ side R univ U a) :
      i.val ≠ x ∧ i.val ≠ y.val ∧ i.val ≠ b.val ∧ M.Y.Adj a.val i.val := by
    obtain ⟨_,ni,ai⟩ := sideMem R hi
    simp [U] at ni
    exact ⟨ne _,fun e => ni.2.1 (Subtype.ext e),fun e => ni.2.2.2 (Subtype.ext e),ai⟩
  exact fun i hi j hj ij => c i.val j.val (ext i hi) (ext j hj) (fun e => ij (Subtype.ext e))



private lemma chargedPathClique {z a b : R.FVert}
    (h : Star R z {a,b}) (ab : a ≠ b) (hh : R.H = 17)
    (cap : ∀ j, R.charge j ≤ 7) (high : 4 ≤ R.charge z)
    {r s : R.FVert} (zr : R.F.Adj z r) (zs : R.F.Adj z s)
    (ra : r ≠ a) (rb : r ≠ b) (sa : s ≠ a) (sb : s ≠ b)
    (pr : 4 ≤ R.charge r) (ps : 4 ≤ R.charge s) (ne : r ≠ s) : R.F.Adj r s := by
  by_contra na
  obtain ⟨hl,cu,_⟩ := Star.props R h (by simp)
  let U : Finset R.FVert := {z,a,b}
  have sub : U ⊆ univ \ {r,s} := avoid R (subset_univ U)
    (by simp [U,zr.ne.symm,ra,rb]) (by simp [U,zs.ne.symm,sa,sb])
  have sm (j) : q R (univ \ {r,s}) j ≤ 9 := by
    rw [qdiff R (subset_univ _),qUniv,twoDeg _ ne]
    have := cap j; split_ifs <;> omega
  have fail := markPair R (card_pos.mpr ⟨z,mem_univ _⟩)
    (fun j _ => by rw [qUniv]; have := cap j; omega)
    (mem_univ z) (mem_univ r) (mem_univ s) h.center zr zs ne na
    (by rw [qUniv,qUniv,qUniv]; have := cap r; have := cap s; omega)
    (fun j _ => (sm j).trans (by decide))
  obtain ⟨A,_,ua,le⟩ := release R hl cu sub (erase_subset _ _) fail (fun _ _ => le_rfl)
    (fun j _ _ => sm j) (mem_insert_self ..) (by simp)
  have n : U.card = 3 := by
    simp [U,(h.adj a (by simp)).ne,(h.adj b (by simp)).ne,ab]
  have := floor12 R (n.ge.trans (card_le_card ua))
  have d := delta R (subset_univ ({r,s} : Finset R.FVert))
  rw [total,hh,sum_insert (by simp [ne]),sum_singleton,qUniv,qUniv,card_pair ne] at d
  omega

/-- Deleting a zero-charge unit neighbor and exempting the double preserves
the other two units. Any proper failing core would already force a charged
three-vertex path at excess at most thirteen. -/
private lemma zeroLeaf {z i a b : R.FVert} (hh : R.H = 12) (cz : R.IsCDouble z)
    (pos : 0 < R.charge z) (zi : R.F.Adj z i) (zero : R.charge i = 0)
    (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) (na : ¬ R.F.Adj a b)
    (ca : R.IsCUnit a) (cb : R.IsCUnit b) (za : R.F.Adj z a) (zb : R.F.Adj z b)
    (other : ∀ j, R.F.Adj z j → j ≠ i → j ≠ a → j ≠ b → R.charge z ≤ R.charge j) :
    R.charge z ≤ 3 ∧ ∃ (J : ProperChargedRestriction M) (v u w : J.FVert),
      J.H = 17 ∧ J.fVerts.card + 1 = R.fVerts.card ∧
      J.charge v = R.charge z ∧ Star J v {u,w} ∧ u ≠ w := by
  let T := (univ : Finset R.FVert).erase i
  let p := chargeAfter R (q R univ) i {z}
  have size4 : 4 ≤ (univ : Finset R.FVert).card := by
    have := card_le_card (subset_univ ({z,i,a,b} : Finset R.FVert))
    simpa [zi.ne,za.ne,zb.ne,ia,ib,ab] using this
  have cap j := six R size4 ((total R).trans hh) (mem_univ j)
  have low (j) : p j ≤ 7 := by
    have := cap j
    unfold p chargeAfter
    split <;> omega
  have hf := markOne R (E := {z}) (initial R (by omega : 1 ≤ (univ : Finset R.FVert).card)
    (fun j _ => (cap j).trans (by decide))) (fun j _ => (cap j).trans (by decide))
    (fun j _ => (low j).trans (by decide)) (mem_univ i) (by simp) (by simp)
    (by simpa using And.intro zi.symm (show q R univ i < q R univ z by rwa [qUniv,qUniv,zero]))
  have bound (j) : p j ≤ q R T j := by
    unfold T p chargeAfter
    rw [qErase R (mem_univ i)]
    split_ifs <;> first | omega | tauto
  obtain ⟨W,wf,good,⟨Z,zw,bad⟩,J,f,card,H,edges,inj,charge,demand⟩ :=
    core R (T := T) (p := p) hf (fun j _ => ⟨(low j).trans (by decide),bound j⟩)
  have ht : R.piPot T = 18 := by
    unfold T; rw [erasePot R univ i (mem_univ _),total,qUniv,zero,hh]; norm_num
  have few : (T \ Z).card ≤ 1 := by
    by_contra! many
    have d := delta R (zw.trans wf)
    have := (lower R (T \ Z)).2.1 many
    have := sum_le_sum (s := Z) (f := p) (g := q R T) (fun j _ => bound j)
    rw [← Nat.cast_sum] at d
    omega
  have spec (j) : (q R T j : ℤ) = p j + if j = z then (1 : ℤ) else 0 := by
    unfold T p chargeAfter
    rw [qErase R (mem_univ i)]
    by_cases e : j = z
    · subst j; simp [zi.symm]
    simp [e]
  have unit (j) (h : j = z ∨ R.IsCUnit j) : degIn R.F T j + p j = 11 := by
    have := spec j
    have := qeq R T j
    by_cases e : j = z
    · subst j; change R.cDemand z = 2 at cz; simp at *; omega
    have : R.cDemand j = 1 := h.resolve_left e
    rw [ite_eq_right e] at *; omega
  have keep (j) (jw : j ∈ W) (h : j = z ∨ R.IsCUnit j) :
      J.IsCUnit (f ⟨j,jw⟩) ∧ ∀ k ∈ T, R.F.Adj j k → k ∈ W := by
    have := good j jw
    have := degIn_sdiff R.F wf j
    have := unit j h
    constructor
    · unfold ProperChargedRestriction.IsCUnit; rw [demand]; dsimp; omega
    intro k kt jk
    by_contra kw
    have := touch R (mem_sdiff.mpr ⟨kt,kw⟩) jk
    omega
  have zt : z ∈ T := by simp [T,zi.ne]
  have at' : a ∈ T := by simp [T,ia.symm]
  have bt : b ∈ T := by simp [T,ib.symm]
  have wz : z ∈ W := by
    by_contra n
    have aw : a ∉ W := fun aw => n ((keep a aw (.inr ca)).2 z zt za.symm)
    exact za.ne (card_le_one_iff.mp few (mem_sdiff.mpr ⟨zt,fun h => n (zw h)⟩)
      (mem_sdiff.mpr ⟨at',fun h => aw (zw h)⟩))
  obtain ⟨cv,leaves⟩ := keep z wz (.inl rfl)
  have aw := leaves a at' za
  have bw := leaves b bt zb
  let v := f ⟨z,wz⟩
  let u := f ⟨a,aw⟩
  let w := f ⟨b,bw⟩
  have uw : u ≠ w := fun e => ab (congrArg Subtype.val (inj e))
  have miss : ¬ J.F.Adj u w := fun h => na ((edges _ _).mp h)
  have star : Star J v {u,w} := by
    have cu : J.IsCUnit u := (keep a aw (.inr ca)).1
    have cw : J.IsCUnit w := (keep b bw (.inr cb)).1
    have vu : J.F.Adj v u := (edges _ _).mpr za
    have vw : J.F.Adj v w := (edges _ _).mpr zb
    refine ⟨cv,by simp [cu,cw],by simp [vu,vw],?_⟩
    simp [miss,show ¬J.F.Adj w u from fun h => miss h.symm]
  have pay : J.charge v = R.charge z := by
    unfold v; rw [charge]; simpa [p,chargeAfter] using qUniv R z
  have pot := delta R wf
  rw [sum_congr rfl (g := fun j => (p j : ℤ) + if j = z then 1 else 0)
    (fun j _ => spec j),sum_add_distrib,sum_ite_eq',ite_eq_left wz] at pot
  have eq : W = T := by
    by_contra n
    have := (lower R (T \ W)).1 (sdiff_nonempty.mpr (fun h => n (Subset.antisymm wf h)))
    have sizeJ : 4 ≤ J.fVerts.card := by
      have := good z wz
      have := low z
      rw [degIn_card] at *
      have := card_filter_le W (R.F.Adj z)
      omega
    have h := starZero J star (.inl (card_pair uw)) (subset_univ _)
      (by rw [size,card_pair uw]; omega) (by rw [total,card_pair uw]; omega) v (mem_insert_self ..)
    rw [qUniv,pay] at h
    omega
  have hJ : J.H = 17 := by
    rw [eq,sdiff_self,show (⊥ : Finset R.FVert) = ∅ from rfl,
      show R.piPot ∅ = 0 by simp [ProperChargedRestriction.piPot,inducedEdges]] at pot
    rw [eq] at H
    omega
  refine ⟨?_,J,v,u,w,hJ,?_,pay,star,uw⟩
  · by_contra! high
    have ont : Function.Surjective f := by
      exact (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,card]⟩ |>.2
    have small (j) : J.charge j ≤ 7 := by
      obtain ⟨k,rfl⟩ := ont j
      rw [charge]; exact low _
    let L : Finset R.FVert := {i,a,b}
    let A := (univ \ L).filter (R.F.Adj z)
    let C := insert z A
    have ext (r) (hr : r ∈ A) :
        R.F.Adj z r ∧ r ≠ i ∧ r ≠ a ∧ r ≠ b ∧ R.charge z ≤ R.charge r := by
      obtain ⟨h,e⟩ := mem_filter.mp hr
      simp [L] at h
      exact ⟨e,h.1,h.2.1,h.2.2,other _ e h.1 h.2.1 h.2.2⟩
    have lift (r) (hr : r ∈ A) : ∃ t : W, t.val = r ∧ J.F.Adj v (f t) ∧
        f t ≠ u ∧ f t ≠ w ∧ 4 ≤ J.charge (f t) := by
      obtain ⟨zr,ri,ra,rb,le⟩ := ext r hr
      have rw' : r ∈ W := by rw [eq]; simp [T,ri]
      refine ⟨⟨r,rw'⟩,rfl,(edges _ _).mpr zr,fun e => ra (congrArg Subtype.val (inj e)),
        fun e => rb (congrArg Subtype.val (inj e)),?_⟩
      rw [charge]
      change 4 ≤ p r
      unfold p chargeAfter; rw [qUniv]; omega
    have clique : R.F.IsClique (C : Set R.FVert) := by
      intro r hr s hs ne
      rcases mem_insert.mp hr with rfl|hr <;> rcases mem_insert.mp hs with rfl|hs
      · exact (ne rfl).elim
      · exact (ext s hs).1
      · exact (ext r hr).1.symm
      obtain ⟨t,rfl,vt,tu,tw,pt⟩ := lift r hr
      obtain ⟨l,rfl,vl,lu,lw,pl⟩ := lift s hs
      exact (edges _ _).mp (chargedPathClique J star uw hJ small (by omega)
        vt vl tu tw lu lw pt pl (fun e => ne (congrArg Subtype.val (inj e))))
    have lowerC : ∀ j ∈ C, R.charge z ≤ q R univ j := by
      intro j hj; rw [qUniv]
      rcases mem_insert.mp hj with rfl|h
      · exact le_rfl
      exact (ext j h).2.2.2.2
    have ub := heavy R (subset_univ C) clique lowerC
    rw [total,hh] at ub
    have lc : L ⊆ univ \ C := by
      intro j hj
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro jc
      rcases mem_insert.mp jc with rfl|ja
      · simp [L,zi.ne,za.ne,zb.ne] at hj
      exact (mem_sdiff.mp (mem_filter.mp ja).1).2 hj
    have n : L.card = 3 := by simp [L,ia,ib,ab]
    have floorC := floor12 R (n.ge.trans (card_le_card lc))
    have sizeC : C.card + R.charge z = 10 := by
      have h := degIn_sdiff R.F (subset_univ L) z
      rw [degIn_card R.F (univ \ L),degIn_univ,degIn_card,
        filter_eq_self.mpr (show ∀ j ∈ L, R.F.Adj z j by simp [L,zi,za,zb]),n] at h
      change A.card + 3 = deg R.F z at h
      change (deg R.F z : ℤ) + R.charge z - 10 = 2 at cz
      unfold C
      rw [card_insert_of_notMem (fun h => (ext _ h).1.ne rfl)]
      omega
    have q6 := cap z
    rw [qUniv] at q6
    have : 4 ≤ C.card := by omega
    have : C.card ≤ 6 := by omega
    interval_cases C.card <;> norm_num [Nat.choose] at ub floorC <;> omega
  rw [card,eq,show T = univ.erase i from rfl,card_erase_of_mem (mem_univ _),size]
  rw [size] at size4
  omega


/-- A common double would become a third unit neighbor after exempting both
ends of the double edge. The charged unit path cannot extend in this way. -/
private lemma noReplacement {z i a b d : R.FVert} (hh : R.H = 12) (cz : R.IsCDouble z)
    (pos : 0 < R.charge z) (zi : R.F.Adj z i) (zero : R.charge i = 0)
    (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) (na : ¬ R.F.Adj a b)
    (ca : R.IsCUnit a) (cb : R.IsCUnit b) (za : R.F.Adj z a) (zb : R.F.Adj z b)
    (all : ∀ j, R.IsCUnit j → R.F.Adj z j → j = i ∨ j = a ∨ j = b)
    (zd : R.F.Adj z d) (id' : R.F.Adj i d) (cd : R.IsCDouble d)
    (pd : 0 < R.charge d) : False := by
  have ad : a ≠ d := by
    rintro rfl; exact absurd ((show R.cDemand a = 1 from ca).symm.trans cd) (by decide)
  have bd : b ≠ d := by
    rintro rfl; exact absurd ((show R.cDemand b = 1 from cb).symm.trans cd) (by decide)
  let T := (univ : Finset R.FVert).erase i
  let p := chargeAfter R (q R univ) i {z,d}
  have size4 : 4 ≤ (univ : Finset R.FVert).card := by
    have := card_le_card (subset_univ ({z,i,a,b} : Finset R.FVert))
    simpa [zi.ne,za.ne,zb.ne,ia,ib,ab] using this
  have cap j := six R size4 ((total R).trans hh) (mem_univ j)
  have low (j) : p j ≤ 7 := by
    have := cap j
    unfold p chargeAfter
    split <;> omega
  have hf := markOne R (E := {z,d}) (initial R (by omega : 1 ≤ (univ : Finset R.FVert).card)
    (fun j _ => (cap j).trans (by decide))) (fun j _ => (cap j).trans (by decide))
    (fun j _ => (low j).trans (by decide)) (mem_univ i) (by simp [zd.ne]) (by simp [zd.ne,zd])
    (by
      intro j hj; simp only [mem_insert,mem_singleton] at hj
      rw [qUniv,qUniv,zero]
      rcases hj with rfl|rfl
      · exact ⟨zi.symm,pos⟩
      exact ⟨id',pd⟩)
  have bound (j) : p j ≤ q R T j := by
    unfold T p chargeAfter
    rw [qErase R (mem_univ i)]
    split_ifs <;> first | omega | tauto
  obtain ⟨W,wf,good,⟨Z,zw,bad⟩,J,f,card,H,edges,inj,charge,demand⟩ :=
    core R (T := T) (p := p) hf (fun j _ => ⟨(low j).trans (by decide),bound j⟩)
  have ht : R.piPot T = 18 := by
    unfold T; rw [erasePot R univ i (mem_univ _),total,qUniv,zero,hh]; norm_num
  have few : (T \ Z).card ≤ 1 := by
    by_contra! many
    have d := delta R (zw.trans wf)
    have := (lower R (T \ Z)).2.1 many
    have := sum_le_sum (s := Z) (f := p) (g := q R T) (fun j _ => bound j)
    rw [← Nat.cast_sum] at d
    omega

  have spec (j) : (q R T j : ℤ) = p j + if j = z ∨ j = d then (1 : ℤ) else 0 := by
    unfold T p chargeAfter
    rw [qErase R (mem_univ i)]
    by_cases e : j = z
    · subst j; simp [zi.symm]
    by_cases g : j = d
    · subst j; simp [id']
    simp [e,g]
  have keep (j) (jw : j ∈ W) (h : R.cDemand j = 1 + if j = z ∨ j = d then 1 else 0) :
      J.IsCUnit (f ⟨j,jw⟩) ∧ ∀ k ∈ T, R.F.Adj j k → k ∈ W := by
    have := spec j
    have := qeq R T j
    have := good j jw
    have := degIn_sdiff R.F wf j
    constructor
    · unfold ProperChargedRestriction.IsCUnit; rw [demand]; dsimp; omega
    intro k kt jk
    by_contra kw
    have := touch R (mem_sdiff.mpr ⟨kt,kw⟩) jk
    omega
  have ha : R.cDemand a = 1 + if a = z ∨ a = d then 1 else 0 := by
    simp [za.ne.symm,ad,show R.cDemand a = 1 from ca]
  have hb : R.cDemand b = 1 + if b = z ∨ b = d then 1 else 0 := by
    simp [zb.ne.symm,bd,show R.cDemand b = 1 from cb]
  have zt : z ∈ T := by simp [T,zi.ne]
  have at' : a ∈ T := by simp [T,ia.symm]
  have wz : z ∈ W := by
    by_contra n
    have aw : a ∉ W := fun aw => n ((keep a aw ha).2 z zt za.symm)
    exact za.ne (card_le_one_iff.mp few (mem_sdiff.mpr ⟨zt,fun h => n (zw h)⟩)
      (mem_sdiff.mpr ⟨at',fun h => aw (zw h)⟩))
  obtain ⟨cv,leaves⟩ := keep z wz (by simp [show R.cDemand z = 2 from cz])
  have aw := leaves a at' za
  have bw := leaves b (by simp [T,ib.symm]) zb
  have dw := leaves d (by simp [T,id'.ne.symm]) zd
  have pot := delta R wf
  have gt : J.H + R.piPot (T \ W) ≤ 17 := by
    have h : (∑ j ∈ W, ((p j : ℤ) + if j = z then 1 else 0)) ≤
        ∑ j ∈ W, (q R T j : ℤ) := by
      apply sum_le_sum; intro j hj; rw [spec]; split_ifs <;> first | omega | tauto
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left wz] at h
    omega
  have outside : W ≠ T → J.H ≤ 12 := by
    intro ne
    have := (lower R (T \ W)).1 (sdiff_nonempty.mpr (fun h => ne (Subset.antisymm wf h)))
    omega
  have hJ : J.H ≤ 17 := by
    by_cases h : W = T
    · rw [h,sdiff_self,show (⊥ : Finset R.FVert) = ∅ from rfl,
        show R.piPot ∅ = 0 by simp [ProperChargedRestriction.piPot,inducedEdges]] at gt
      omega
    exact (outside h).trans (by decide)
  have sizeJ : 5 ≤ J.fVerts.card := by
    have ge := good z wz
    have := low z
    have ne : z ∉ W.filter (R.F.Adj z) := by simp
    have h := card_le_card (insert_subset wz (filter_subset (R.F.Adj z) W))
    rw [card_insert_of_notMem ne,← degIn_card] at h
    omega
  have ont : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,card]⟩ |>.2
  have small (j) : J.charge j ≤ 7 := by
    obtain ⟨k,rfl⟩ := ont j
    rw [charge]; exact low _
  let v := f ⟨z,wz⟩
  let u := f ⟨a,aw⟩
  let w := f ⟨b,bw⟩
  let y := f ⟨d,dw⟩
  have pv : 0 < J.charge v := by
    unfold v; rw [charge]; simpa [p,chargeAfter] using (show 0 < q R univ z by rwa [qUniv])
  have capK : J.H > 14 → ∀ K : Finset J.FVert, (∀ j ∈ K, J.IsCUnit j ∧ J.F.Adj v j) →
      J.F.IsClique (K : Set _) → K.card ≤ 3 := by
    intro high K ku _
    have eq : W = T := by by_contra ne; have := outside ne; omega
    have sub : K ⊆ {u,w,y} := by
      intro j hj
      obtain ⟨k,rfl⟩ := ont j
      obtain ⟨ck,e⟩ := ku _ hj
      have zk : R.F.Adj z k.val := (edges _ _).mp e
      have ki := (mem_erase.mp (wf k.property)).1
      by_cases kd : k.val = d
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (congrArg f (Subtype.ext kd))))
      have unit : R.IsCUnit k.val := by
        unfold ProperChargedRestriction.IsCUnit at ck ⊢
        rw [demand,show degIn R.F W k.val = degIn R.F T k.val from
          congrArg (fun S => degIn R.F S k.val) eq] at ck
        have h := spec k.val
        rw [ite_eq_right (not_or.mpr ⟨zk.ne.symm,kd⟩)] at h
        have := qeq R T k.val; omega
      rcases all k.val unit zk with e|e|e
      · contradiction
      · exact mem_insert.mpr (.inl (congrArg f (Subtype.ext e)))
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inl (congrArg f (Subtype.ext e)))))
    exact (card_le_card sub).trans (by
      have := card_insert_le u {w,y}; have h := card_insert_le w {y}; rw [card_singleton] at h; omega)
  apply na
  exact (edges ⟨a,aw⟩ ⟨b,bw⟩).mp (forcedClique J hJ sizeJ small v cv pv capK u w y
    (fun e => ab (congrArg Subtype.val (inj e))) (fun e => ad (congrArg Subtype.val (inj e)))
    (fun e => bd (congrArg Subtype.val (inj e))) (keep _ aw ha).1 (keep _ bw hb).1
    (keep _ dw (by simp [show R.cDemand d = 2 from cd])).1
    ((edges _ _).mpr za) ((edges _ _).mpr zb) ((edges _ _).mpr zd))


/-- Two nonadjacent common neighbors of a residual unit and double can be
merged when their caps sum to at least ten. The two remaining leaves then release. -/
private lemma commonMarks {x z r s a b : R.FVert} (hh : R.H = 12)
    (ux : R.IsCUnit x) (dz : R.IsCDouble z) (xz : R.F.Adj x z)
    (ua : R.IsCUnit a) (ub : R.IsCUnit b) (za : R.F.Adj z a) (zb : R.F.Adj z b)
    (ab : a ≠ b) (rs : r ≠ s) (na : ¬ R.F.Adj r s)
    (xr : R.F.Adj x r) (xs : R.F.Adj x s) (zr : R.F.Adj z r) (zs : R.F.Adj z s)
    (pr : 0 < R.charge r) (ps : 0 < R.charge s) : 10 < R.charge r + R.charge s := by
  classical
  by_contra! le
  have size4 : 4 ≤ (univ : Finset R.FVert).card := by
    have := card_le_card (subset_univ ({x,z,r,s} : Finset R.FVert))
    simpa [xz.ne,xr.ne,xs.ne,zr.ne,zs.ne,rs] using this
  let B : Finset R.FVert := {r,s}
  let T := univ \ B
  let p i := R.charge i + degIn R.F B i - (if i = x ∨ i = z then 1 else 0)
  have xt : x ∈ T := by simp [T,B,xr.ne,xs.ne]
  have zt : z ∈ T := by simp [T,B,zr.ne,zs.ne]
  have hd i := degIn_sdiff R.F (subset_univ B) i
  simp only [degIn_univ] at hd
  have fl (i) : R.charge i ≤ 6 := by
    rw [← qUniv]
    exact six R size4 ((total R).trans hh) (mem_univ i)
  have fails : GraphCapFails R.F (fun i => 10 - R.charge i) := by
    apply (reciprocal_reversal_and_cut_gluing R.F).2.2.2 ⟨x⟩
    have eq : (fun i => (deg R.F i : ℤ) - ((10 - R.charge i : ℕ) : ℤ)) = R.cDemand := by
      funext i
      unfold ProperChargedRestriction.cDemand
      have := fl i
      omega
    rw [eq]
    exact R.nonpaying
  have low i : p i ≤ 8 := by
    unfold p B; rw [twoDeg _ rs]; have := fl i; split_ifs <;> omega
  have fail : GraphCapFails (R.F.induce (T : Set R.FVert)) (fun i => 10 - p i.val) := by
    let e : R.F.induce (T : Set R.FVert) ↪g R.F := Embedding.induce _
    let u : (T : Set R.FVert) := ⟨x,xt⟩
    let v : (T : Set R.FVert) := ⟨z,zt⟩
    have skips (i : T) : i.val ≠ r ∧ i.val ≠ s := by simpa [T,B] using i.property
    refine suppressDetect R.F _ e (fun i => 10 - R.charge i) _ r s u rs na
      (fun i => (skips i).1) (fun i => (skips i).2)
      (fun i ir is' => ⟨⟨i,by simp [T,B,ir,is']⟩,rfl⟩)
      xr.symm xs.symm v zr.symm zs.symm xz (by intro i; omega)
      (by omega) ?_ fails
    intro i
    simp only [show e i = i.val from rfl]
    have := fl i.val
    unfold p B
    rw [twoDeg _ rs]
    by_cases ix : i.val = x
    · have eq : i = u := Subtype.ext ix
      have := fl x; simp [eq,u,xr.symm,xs.symm]; omega
    by_cases iz : i.val = z
    · have eq : i = v := Subtype.ext iz
      have := fl z; simp [eq,v,zr.symm,zs.symm]; omega
    have iu : i ≠ u := fun e => ix (congrArg Subtype.val e)
    have iv : i ≠ v := fun e => iz (congrArg Subtype.val e)
    simp only [ix,iz, false_or, ite_false, Nat.sub_zero]
    split_ifs <;> first | omega | tauto
  have fs := peel R.F T x xt p fail (by
    have : (deg R.F x : ℤ) + R.charge x - 10 = 1 := ux
    have d := hd x
    change degIn R.F T x + _ = _ at d
    unfold p
    rw [ite_eq_left (Or.inl rfl)]
    unfold B at *
    rw [twoDeg _ rs,ite_eq_left xr.symm,ite_eq_left xs.symm] at d ⊢
    omega)

  have zf := mem_erase.mpr ⟨xz.ne.symm,zt⟩
  have fz := peel R.F _ z zf p fs (by
    have : (deg R.F z : ℤ) + R.charge z - 10 = 2 := dz
    have d := hd z
    change degIn R.F T z + _ = _ at d
    have e := degIn_sdiff R.F (singleton_subset_iff.mpr xt) z
    rw [sdiff_singleton_eq_erase,degIn_card R.F {x},filter_singleton,ite_eq_left xz.symm,
      card_singleton] at e
    unfold p
    rw [ite_eq_left (Or.inr rfl)]
    unfold B at *
    rw [twoDeg _ rs,ite_eq_left zr.symm,ite_eq_left zs.symm] at d ⊢
    omega)
  have sub := (erase_subset z (T.erase x)).trans (erase_subset x T)
  obtain ⟨A,_,C,ca,gone,closed,ineq,_⟩ := obstruction R (p := p) sub fz (by
    intro j _
    refine ⟨(low j).trans (by decide),?_⟩
    unfold T p
    rw [qdiff R (subset_univ B),qUniv]
    omega)
  have zc : z ∈ C := gone (mem_sdiff.mpr ⟨zt,notMem_erase _ _⟩)
  have leaf (j) (uj : R.IsCUnit j) (zj : R.F.Adj z j) : j ∈ C := by
    apply spread R closed zc _ uj zj
    have ind := (excess_twelve_unit_cliques_and_double_indep M R hh).2 _ _ _ dz ux uj xz.symm zj
    have jr : j ≠ r := fun e => ind (e.symm ▸ xr)
    have js : j ≠ s := fun e => ind (e.symm ▸ xs)
    simp [T,B,jr,js]
  have u : ({z,a,b} : Finset R.FVert) ⊆ A := by
    exact insert_subset (ca zc) (insert_subset (ca (leaf a ua za))
      (singleton_subset_iff.mpr (ca (leaf b ub zb))))
  have n := card_le_card u
  rw [card_insert_of_notMem (by simp [za.ne,zb.ne]),card_pair ab] at n
  have := floor12 R n
  have diff := delta R (subset_univ B)
  unfold T B at ineq
  unfold B at diff
  rw [total,hh,card_pair rs,sum_insert (by simp [rs]),sum_singleton,qUniv,qUniv] at diff
  omega


/-- Merging an exterior pair at the double preserves all three leaves.
The exemption at the double lowers the excess by one more unit. -/
private lemma exteriorPair {z L S r s} (l3 : L.card = 3) (hs : insert z L ⊆ S)
    (hh : R.piPot S = 12) (cz : R.IsCDouble z) (pos : 0 < q R S z)
    (units : ∀ j ∈ L, R.IsCUnit j) (adj : ∀ j ∈ L, R.F.Adj z j)
    (ind : ∀ i ∈ L, ∀ j ∈ L, ¬R.F.Adj i j)
    (hr : r ∈ S) (nr : r ∉ L) (zr : R.F.Adj z r)
    (ht : s ∈ S) (ns : s ∉ L) (zs : R.F.Adj z s)
    (ne : r ≠ s) (na : ¬R.F.Adj r s)
    (le : q R S r + q R S s ≤ 10 + q R S z) : q R S r + q R S s ≤ 4 := by
  classical
  by_contra! high
  have n := card_le_card hs
  rw [card_insert_of_notMem (fun h => (adj z h).ne rfl),l3] at n
  have cap j hj := six R n hh (i := j) hj
  have pr := positive R l3 hs hh cz pos units adj ind hr nr zr
  have ps := positive R l3 hs hh cz pos units adj ind ht ns zs
  let T := S \ {r,s}
  have marks : ({r,s} : Finset R.FVert) ⊆ S := insert_subset hr (singleton_subset_iff.mpr ht)
  have sub : insert z L ⊆ T := avoid R hs (by simp [zr.ne.symm,nr]) (by simp [zs.ne.symm,ns])
  let p j := q R T j - if j = z then 1 else 0
  have sm (j) (hj : j ∈ T) : q R T j ≤ 8 := by
    have := cap j (mem_sdiff.mp hj).1
    unfold T; rw [qdiff R marks,twoDeg _ ne]; split_ifs <;> omega
  have fail : Failed R T p := by
    let G := R.F.induce (S : Set R.FVert)
    let e : R.F.induce (T : Set R.FVert) ↪g G := {
      toFun := fun j => ⟨j.val,(mem_sdiff.mp j.property).1⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun v : S => v.val) h)
      map_rel_iff' := Iff.rfl }
    let u : T := ⟨z,sub (mem_insert_self ..)⟩
    let x : S := ⟨r,hr⟩
    let y : S := ⟨s,ht⟩
    have skips (j : T) : j.val ≠ r ∧ j.val ≠ s := by simpa using (mem_sdiff.mp j.property).2
    refine oneDetect G _ e (fun j => 10 - q R S j.val) (fun j => 10 - p j.val)
      x y u (fun h => ne (congrArg Subtype.val h)) na
      (fun j h => (skips j).1 (congrArg Subtype.val h))
      (fun j h => (skips j).2 (congrArg Subtype.val h))
      (fun j jx jy => ⟨⟨j.val,mem_sdiff.mpr ⟨j.property,by
        simp [show j.val ≠ r from fun h => jx (Subtype.ext h),
          show j.val ≠ s from fun h => jy (Subtype.ext h)]⟩⟩,rfl⟩)
      zr.symm zs.symm (10 - q R S z) (Nat.sub_le_sub_left pr _) (Nat.sub_le_sub_left ps _)
      le_rfl (by change 10 - q R S z ≤ 10 - q R S r + (10 - q R S s)
                 have := cap z (hs (mem_insert_self ..)); omega)
      ?_ (initial R (by omega) (fun j hj => (cap j hj).trans (by decide)))
    intro j
    simp only [show (e j).val = j.val from rfl, show G.Adj x (e j) ↔ R.F.Adj r j.val from Iff.rfl,
      show G.Adj y (e j) ↔ R.F.Adj s j.val from Iff.rfl]
    have := cap j.val (mem_sdiff.mp j.property).1
    unfold p T; rw [qdiff R marks,twoDeg _ ne]
    by_cases h : j.val = z
    · have ju : j = u := Subtype.ext h
      simp [ju,u,zr.symm,zs.symm] at this ⊢; omega
    have ju : j ≠ u := fun e => h (congrArg Subtype.val e)
    simp only [h,ite_false,Nat.sub_zero]
    split_ifs <;> first | omega | tauto
  have top : R.piPot T ≤ 19 := by
    have d := delta R marks
    rw [hh,card_pair ne,sum_insert (by simp [ne]),sum_singleton] at d
    unfold T; omega
  have zq : q R T z = q R S z + 2 := by
    unfold T; rw [qdiff R marks,twoDeg _ ne,ite_eq_left zr.symm,ite_eq_left zs.symm]
  have pe : p z = q R S z + 1 := by simp [p,zq]
  apply rejectClaw R l3 adj ind sub (Subset.refl T) fail
    (fun j hj => ⟨(Nat.sub_le ..).trans (sm j hj),Nat.sub_le ..⟩) (.inl (by omega)) _ (by omega) _
  · intro j hj
    have he := qeq R T j
    rcases mem_insert.mp hj with rfl|jl
    · change R.cDemand j = 2 at cz; omega
    have : R.cDemand j = 1 := units _ jl
    simp only [p,(adj j jl).ne.symm,ite_false,Nat.sub_zero]; omega
  intro B _
  have nonneg : 0 ≤ R.piPot (T \ B) := by
    by_cases h : 3 ≤ (T \ B).card
    · exact le_trans (by decide) (floor12 R h)
    have := parabola R (T \ B)
    have h' : (T \ B).card ≤ 2 := by omega
    interval_cases (T \ B).card <;> norm_num at this <;> omega
  omega

private lemma exteriorShape {z : R.FVert} (hh : R.H = 12) (cz : R.IsCDouble z)
    (pos : 0 < R.charge z) (l3 : (R.cUnits.filter (R.F.Adj z)).card = 3) :
    let L := R.cUnits.filter (R.F.Adj z)
    ∀ r s, R.F.Adj z r → R.F.Adj z s → r ∉ L → s ∉ L → r ≠ s → ¬ R.F.Adj r s →
      R.charge r + R.charge s ≤ 4 ∨ (R.charge z = 1 ∧ R.charge r = 6 ∧ R.charge s = 6) := by
  intro L r s zr zs nr ns ne miss
  have unit (i) (hi : i ∈ L) : R.IsCUnit i := (mem_filter.mp (mem_filter.mp hi).1).2
  have adj (i) (hi : i ∈ L) := (mem_filter.mp hi).2
  have ind (i) (hi : i ∈ L) (j) (hj : j ∈ L) :=
    (excess_twelve_unit_cliques_and_double_indep M R hh).2 _ _ _ cz (unit _ hi) (unit _ hj)
      (adj _ hi) (adj _ hj)
  have top := (total R).trans hh
  by_cases le : R.charge r + R.charge s ≤ 10 + R.charge z
  · left
    simpa only [qUniv] using exteriorPair R l3 (subset_univ _) top cz (by rwa [qUniv])
      unit adj ind (mem_univ r) nr zr (mem_univ s) ns zs ne miss (by simpa only [qUniv] using le)
  have n := card_le_card (subset_univ (insert z L))
  rw [card_insert_of_notMem (fun h => (adj z h).ne rfl),show L.card = 3 from l3] at n
  have cap (j) : R.charge j ≤ 6 := by simpa only [qUniv] using six R n top (mem_univ j)
  have := cap r
  have := cap s
  omega

private lemma tightCenter {z L S} (l3 : L.card = 3) (hs : insert z L ⊆ S)
    (hh : R.piPot S = 12) (cz : R.IsCDouble z) (pz : q R S z = 3)
    (units : ∀ j ∈ L, R.IsCUnit j) (adj : ∀ j ∈ L, R.F.Adj z j)
    (ind : ∀ i ∈ L, ∀ j ∈ L, ¬R.F.Adj i j) :
    let C := insert z (side R S L z)
    C.card = 7 ∧ R.F.IsClique (C : Set R.FVert) ∧ R.piPot (S \ C) = 12 ∧
      ∀ i ∈ C, q R S i = 3 := by
  intro C
  have zn : z ∉ L := fun h => (adj z h).ne rfl
  have n := card_le_card hs
  rw [card_insert_of_notMem zn,l3] at n
  have ls := (insert_subset_iff.mp hs).2
  have ext (i) (hi : i ∈ side R S L z) : 3 ≤ q R S i := by
    obtain ⟨h,m,e⟩ := sideMem R hi
    exact pz ▸ positive R l3 hs hh cz (by omega) units adj ind h m e
  have ck : R.F.IsClique (C : Set R.FVert) := by
    intro r hr s ht ne
    rcases mem_insert.mp hr with rfl|hr <;> rcases mem_insert.mp ht with rfl|ht
    · exact (ne rfl).elim
    · exact (sideMem R ht).2.2
    · exact (sideMem R hr).2.2.symm
    obtain ⟨rh,nr,zr⟩ := sideMem R hr
    obtain ⟨sh,ns,zs⟩ := sideMem R ht
    by_contra miss
    have := six R n hh rh
    have := six R n hh sh
    have := exteriorPair R l3 hs hh cz (by omega) units adj ind rh nr zr sh ns zs ne miss (by omega)
    have := ext _ hr
    have := ext _ ht
    omega
  have sz : C.card = 7 := by
    have d := degIn_sdiff R.F ls z
    rw [degIn_card R.F (S \ L),degIn_card R.F L,
      filter_eq_self.mpr adj,l3] at d
    change (side R S L z).card + 3 = degIn R.F S z at d
    have h := qeq R S z
    change R.cDemand z = 2 at cz
    unfold C
    rw [card_insert_of_notMem (fun h => (sideMem R h).2.2.ne rfl)]
    omega
  have cs : C ⊆ S := insert_subset (hs (mem_insert_self ..)) (fun _ h => (sideMem R h).1)
  have lc : L ⊆ S \ C := by
    intro i hi
    exact mem_sdiff.mpr ⟨ls hi,fun h => (mem_insert.mp h).elim
      (fun e => zn (e ▸ hi)) (fun m => (sideMem R m).2.1 hi)⟩
  have fl := floor12 R (l3.ge.trans (card_le_card lc))
  have lo i (hi : i ∈ C) : 3 ≤ q R S i := (mem_insert.mp hi).elim
    (fun e => e.symm ▸ pz.ge) (ext _)
  have lt := heavy R cs ck lo
  rw [hh,sz] at lt
  norm_num [Nat.choose] at lt
  refine ⟨sz,ck,by omega,fun i hi => ?_⟩
  have d := delta R cs
  rw [clique_edges _ _ ck,hh,sz,← Nat.cast_sum] at d
  norm_num [Nat.choose] at d
  rw [← Nat.cast_sum] at d
  have rest := sum_le_sum (s := C.erase i) (f := fun _ => 3) (g := q R S)
    (fun j h => lo j (mem_erase.mp h).2)
  rw [sum_const,card_erase_of_mem hi,sz,smul_eq_mul] at rest
  have := sum_erase_add C (q R S) hi
  have := lo _ hi
  omega

private lemma exceptional {z r s : R.FVert} (hh : R.H = 12) (cz : R.IsCDouble z)
    (l3 : (R.cUnits.filter (R.F.Adj z)).card = 3)
    (zr : R.F.Adj z r) (zs : R.F.Adj z s) (ne : r ≠ s) (miss : ¬ R.F.Adj r s)
    (qz : R.charge z = 1) (qr : R.charge r = 6) (qs : R.charge s = 6)
    (nr : r ∉ R.cUnits.filter (R.F.Adj z)) (ns : s ∉ R.cUnits.filter (R.F.Adj z)) :
    let L := R.cUnits.filter (R.F.Adj z)
    ∀ i, R.F.Adj z i → i ∉ L → i ≠ r → i ≠ s →
      R.charge i = 1 ∧ R.F.Adj r i ∧ R.F.Adj s i := by
  intro L i zi ni ir is'
  have unit (i) (hi : i ∈ L) : R.IsCUnit i := (mem_filter.mp (mem_filter.mp hi).1).2
  have adj (i) (hi : i ∈ L) := (mem_filter.mp hi).2
  have ind (i) (hi : i ∈ L) (j) (hj : j ∈ L) :=
    (excess_twelve_unit_cliques_and_double_indep M R hh).2 _ _ _ cz (unit _ hi) (unit _ hj)
      (adj _ hi) (adj _ hj)
  have top := (total R).trans hh
  have sub : insert z L ⊆ univ \ {r,s} := avoid R (subset_univ _)
    (by simp [zr.ne.symm,nr,L]) (by simp [zs.ne.symm,ns,L])
  have ti : i ∈ univ \ ({r,s} : Finset R.FVert) := by simp [ir,is']
  have touchOther (r s : R.FVert) (zr : R.F.Adj z r) (zs : R.F.Adj z s)
      (qr : R.charge r = 6) (qs : R.charge s = 6) (rs : r ≠ s) (na : ¬ R.F.Adj r s)
      (nr : r ∉ L) (ns : s ∉ L) (ir : i ≠ r) (is' : i ≠ s) : R.F.Adj r i := by
    by_contra bad
    have hu : insert z L ⊆ univ.erase s := by
      intro j hj
      refine mem_erase.mpr ⟨fun e => ?_,mem_univ _⟩
      subst j
      simp [zs.ne.symm,ns] at hj
    have h12 : R.piPot (univ.erase s) = 12 := by
      rw [erasePot R _ _ (mem_univ _),top,qUniv,qs]; decide
    have cr : q R (univ.erase s) r = 6 := by
      rw [qErase R (mem_univ _),qUniv,qr,ite_eq_right (fun h => na h.symm)]
    have gz : q R (univ.erase s) z = 2 := by
      rw [qErase R (mem_univ _),qUniv,qz,ite_eq_left zs.symm]
    have ri : r ∈ univ.erase s := by simp [rs]
    have ii : i ∈ univ.erase s := by simp [is']
    have n := card_le_card hu
    rw [card_insert_of_notMem (fun h => (adj z h).ne rfl),show L.card = 3 from l3] at n
    have := six R n h12 ii
    have := exteriorPair R l3 hu h12 cz (by omega) unit adj ind ri nr zr ii ni zi ir.symm bad
      (by omega)
    omega
  have ri := touchOther r s zr zs qr qs ne miss nr ns ir is'
  have si := touchOther s r zs zr qs qr ne.symm (fun h => miss h.symm) ns nr is' ir
  have p : R.piPot (univ \ {r,s}) = 12 := by
    have h := delta R (subset_univ ({r,s} : Finset R.FVert))
    rw [top,card_pair ne,sum_insert (by simp [ne]),sum_singleton,qUniv,qUniv,qr,qs] at h
    have e := diff_edges R.F (singleton_subset_iff.mpr (show r ∈ ({r,s} : Finset R.FVert) by simp))
    rw [sdiff_singleton_eq_erase,erase_insert (by simp [ne]),one R r,one R s,sum_singleton,
      twoDeg _ ne] at e
    simp [show ¬ R.F.Adj s r from fun h => miss h.symm] at e
    omega
  have q3 : q R (univ \ {r,s}) z = 3 := by
    rw [qdiff R (subset_univ _),qUniv,qz,twoDeg _ ne,ite_eq_left zr.symm,ite_eq_left zs.symm]
  have cl := (tightCenter R l3 sub p cz q3 unit adj ind).2.2.2 i
    (mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ti,ni⟩,zi⟩))
  rw [qdiff R (subset_univ _),qUniv,twoDeg _ ne,ite_eq_left ri,ite_eq_left si] at cl
  exact ⟨by omega,ri,si⟩

private lemma specialRow {A : Type*} [Fintype A] (G : SimpleGraph A)
    (a : A → ℕ) (I : Finset A) (hi : G.IsIndepSet (I : Set A))
    [Fintype ↥((↑I : Set A)ᶜ)] :
    (∃ (ω : EdgeOrientation G) (α : A →₀ ℕ), (∀ j, α j ≤ a j) ∧
      (∀ t ∈ I, α t = 0) ∧ (graphPolynomial G ω).coeff α ≠ 0) ↔
    GraphCapSurvivesInt (G.induce (↑I : Set A)ᶜ)
      (fun j => (a j.val : ℤ) - degIn G I j.val) := by
  convert! capFails_iff_coeff_zero.2.2.2 G a I hi using 2

private lemma eraseSurvives {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (a p : A → ℕ) (t : A)
    (relation : ∀ j, ((10 - p j : ℕ) : ℤ) = (a j : ℤ) - degIn G {t} j)
    (hf : ¬ GraphCapFails (G.induce (↑(univ.erase t) : Set A)) (fun j => 10 - p j.val)) :
    ∃ (ω : EdgeOrientation G) (α : A →₀ ℕ), (∀ j, α j ≤ a j) ∧
      α t = 0 ∧ (graphPolynomial G ω).coeff α ≠ 0 := by
  let T := (univ : Finset A).erase t
  have he : (↑T : Set A) = (↑({t} : Finset A) : Set A)ᶜ := by
    ext; simp [T]
  let iso : G.induce (T : Set A) ≃g G.induce ((↑({t} : Finset A) : Set A)ᶜ) := {
    toFun := fun j => ⟨j.val,by rw [← he]; exact j.property⟩
    invFun := fun j => ⟨j.val,by rw [he]; exact j.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  have sur := (specialRow G a {t} (by intro i hi j hj ne; simp at hi hj; exact (ne (hi.trans hj.symm)).elim)).mpr
  obtain ⟨ω,α,ha,hzero,ne⟩ := sur (transport_survival (a := fun j : T => ((10 - p j.val : ℕ) : ℤ)) iso (by
    intro j
    change ((10 - p j.val : ℕ) : ℤ) = (a j.val : ℤ) - degIn G {t} j.val
    exact relation j.val)
    (survives_of_not_fails hf))
  exact ⟨ω,α,ha,hzero t (by simp),ne⟩

/-- Relaxing the cap at the double by one permits zero specialization at
any vertex outside the star adjacent to at least one vertex of the star. -/
private lemma relaxOutside {z t : R.FVert} (hh : R.H = 12) (cz : R.IsCDouble z)
    (pos : 0 < R.charge z) (l3 : (R.cUnits.filter (R.F.Adj z)).card = 3)
    (tz : t ≠ z) (out : t ∉ R.cUnits.filter (R.F.Adj z))
    (e : R.F.Adj z t ∨ ∃ j ∈ R.cUnits.filter (R.F.Adj z), R.F.Adj j t) :
    ∃ (ω : EdgeOrientation R.F) (α : R.FVert →₀ ℕ),
      (∀ j, α j ≤ 10 - R.charge j + if j = z then 1 else 0) ∧
      α t = 0 ∧ (graphPolynomial R.F ω).coeff α ≠ 0 := by
  let L := R.cUnits.filter (R.F.Adj z)
  have unit (i) (hi : i ∈ L) : R.IsCUnit i := (mem_filter.mp (mem_filter.mp hi).1).2
  have adj (i) (hi : i ∈ L) := (mem_filter.mp hi).2
  have ind (i) (hi : i ∈ L) (j) (hj : j ∈ L) :=
    (excess_twelve_unit_cliques_and_double_indep M R hh).2 _ _ _ cz (unit _ hi) (unit _ hj)
      (adj _ hi) (adj _ hj)
  have top := (total R).trans hh
  have n := card_le_card (subset_univ (insert z L))
  rw [card_insert_of_notMem (fun h => (adj z h).ne rfl),show L.card = 3 from l3] at n
  have cap (j) : R.charge j ≤ 6 := by simpa only [qUniv] using six R n top (mem_univ j)
  let T := (univ : Finset R.FVert).erase t
  have sub : insert z L ⊆ T := by
    intro j hj
    refine mem_erase.mpr ⟨fun h => ?_,mem_univ _⟩
    subst j
    exact (mem_insert.mp hj).elim tz out
  let p j := q R T j - if j = z then 1 else 0
  have val j : q R T j = R.charge j + if R.F.Adj t j then 1 else 0 := by
    unfold T; rw [qErase R (mem_univ _),qUniv]
  have bound : R.piPot T ≤ 18 := by
    unfold T; rw [erasePot R _ _ (mem_univ t),top]; omega
  have hf : ¬ Failed R T p := by
    intro fail
    refine rejectClaw R l3 adj ind sub (Subset.refl T) fail ?_ ?_ ?_ (by omega) ?_
    rotate_left 3
    · intro B _
      have le : p z ≤ q R T z := Nat.sub_le ..
      have := parabola R (T \ B)
      by_cases gt : 3 ≤ (T \ B).card
      · have := floor12 R gt; omega
      have lt : (T \ B).card ≤ 2 := by omega
      interval_cases (T \ B).card <;> norm_num at this <;> omega
    · intro j _
      refine ⟨?_,Nat.sub_le ..⟩
      have := cap j; unfold p; rw [val]; split_ifs <;> omega
    · rcases e with h|⟨j,hj,ej⟩
      · left; simp [p,val,h.symm,pos]
      right
      exact ⟨j,hj,by simp [p,val,ej.symm,(adj j hj).ne.symm]⟩
    intro j hj
    have d := qeq R T j
    unfold p
    rcases mem_insert.mp hj with rfl|jl
    · have := val j
      change R.cDemand j = 2 at cz
      rw [ite_eq_left rfl]; omega
    have : R.cDemand j = 1 := unit _ jl
    rw [ite_eq_right (adj j jl).ne.symm]; omega
  apply eraseSurvives R.F (fun j => 10 - R.charge j + if j = z then 1 else 0) p t _ hf
  intro j
  unfold p; rw [val,degIn_card,filter_singleton]
  have := cap j
  have boundZ : j = z → 0 < R.charge j := fun eq => eq.symm ▸ pos
  rw [adj_comm (u := j) (v := t)]
  split_ifs <;> simp only [card_singleton,card_empty] <;> first | omega | (have := boundZ (by assumption); omega)

private lemma lowerUsed {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (p : A → ℕ) (cap : ∀ j, p j ≤ 6)
    (hf : GraphCapFails G (fun j => 10 - p j))
    {z i : A} (zi : G.Adj z i) (lt : p i < p z)
    {ω : EdgeOrientation G} {α : A →₀ ℕ}
    (box : ∀ j, α j ≤ 10 - p j + if j = z then 1 else 0)
    (ne : (graphPolynomial G ω).coeff α ≠ 0) : 0 < α i := by
  let a j := 10 - p j
  let W := (↑({i} : Finset A) : Set A)ᶜ
  let u : W := ⟨z,by simp [W,zi.ne]⟩
  let b (j : W) := a j.val - if G.Adj i j.val ∧ j ≠ u then 1 else 0
  have fail : GraphCapFails (G.induce W) b := by
    refine omit_spokes G a i W (by simp [W]) hf {u} (by simp) (by simp) ?_ b ?_
    · simp only [mem_singleton,forall_eq]
      exact ⟨zi.symm,show 10 - p z < 10 - p i by have := cap z; omega⟩
    intro j
    have := cap j.val
    simp only [b,a,mem_singleton]
    split <;> omega
  by_contra! bad
  have sur := (specialRow G
    (fun j => a j + if j = z then 1 else 0) {i} (by intro x hx y hy n; simp at hx hy; exact (n (hx.trans hy.symm)).elim)).mp
    ⟨ω,α,box,by simp [show α i = 0 by omega],ne⟩
  obtain ⟨t,ht,tn⟩ := sur.2 (orient _)
  apply tn
  apply fail
  intro j
  have h := ht j
  change _ ≤ ((a j.val + if j.val = z then 1 else 0 : ℕ) : ℤ) - degIn G {i} j.val at h
  rw [degIn_card,filter_singleton,adj_comm (u := j.val) (v := i)] at h
  by_cases eq : j.val = z
  · have ju : j = u := Subtype.ext eq
    simp [ju,b,u,zi.symm] at h ⊢
    omega
  have ju : j ≠ u := fun e => eq (congrArg Subtype.val e)
  simp [eq,ju,b] at h ⊢
  split at h <;> simp_all only [card_singleton,card_empty,ite_true,ite_false] <;> omega

/-- At total exponent one on an edge, exchanging the endpoints negates the
coefficient, since the polynomial is divisible by the edge difference. -/
private lemma exchangeOne {A : Type*} [Fintype A] [DecidableEq A] {G : SimpleGraph A}
    {i t : A} (h : G.Adj i t) {ω : EdgeOrientation G} {α : A →₀ ℕ}
    (hi : α i = 1) (ht : α t = 0) (ne : (graphPolynomial G ω).coeff α ≠ 0) :
    ∃ β : A →₀ ℕ, β i = 0 ∧ β t = 1 ∧ (∀ j, j ≠ t → β j ≤ α j) ∧
      (graphPolynomial G ω).coeff β ≠ 0 := by
  classical
  have dv : X i - X t ∣ graphPolynomial G ω := by
    let e : G.edgeSet := ⟨s(i,t),h⟩
    have he : s((ω.chooseDart e).fst,(ω.chooseDart e).snd) = s(i,t) := ω.edge_eq e
    unfold graphPolynomial
    rw [← mul_prod_erase _ _ (mem_univ e)]
    apply dvd_mul_of_dvd_left
    rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    rw [a,b]
    exact ⟨-1,by ring⟩
  let δ := α - Finsupp.single i 1
  let β := δ + Finsupp.single t 1
  have bi : β i = 0 := by simp [β,δ,h.ne,hi]
  have bt : β t = 1 := by simp [β,δ,h.ne.symm,ht]
  refine ⟨β,bi,bt,?_,?_⟩
  · intro j hj
    simp [β,δ,Finsupp.single_apply,hj.symm]
  obtain ⟨P,eq⟩ := dv
  have sub : β - Finsupp.single t 1 = δ := add_tsub_cancel_right _ _
  rw [eq,sub_mul,AddMonoidAlgebra.coeff_sub_apply,coeff_X_mul',coeff_X_mul'] at ne ⊢
  simp [Finsupp.mem_support_iff,hi,ht] at ne
  simpa [Finsupp.mem_support_iff,bi,bt,sub,δ] using ne

/-- With the extra unit of capacity at the double, every exterior neighbor
of a lower-charge leaf admits a row vanishing in that neighbor's exponent.
The row uses the extra capacity and at least two powers of the leaf. -/
private lemma leafRows {z i : R.FVert} (hh : R.H = 12) (cz : R.IsCDouble z)
    (pos : 0 < R.charge z) (l3 : (R.cUnits.filter (R.F.Adj z)).card = 3)
    (ci : R.IsCUnit i) (zi : R.F.Adj z i) (lt : R.charge i < R.charge z)
    (t : R.FVert) (it : R.F.Adj i t) (tz : t ≠ z) :
    ∃ (ω : EdgeOrientation R.F) (α : R.FVert →₀ ℕ),
      (∀ j, α j ≤ 10 - R.charge j + if j = z then 1 else 0) ∧
      α t = 0 ∧ 2 ≤ α i ∧ α z = 11 - R.charge z ∧
      (graphPolynomial R.F ω).coeff α ≠ 0 := by
  let L := R.cUnits.filter (R.F.Adj z)
  have il : i ∈ L := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ci⟩,zi⟩
  have tl : t ∉ L := fun h =>
    (excess_twelve_unit_cliques_and_double_indep M R hh).2 z i t cz ci
      (mem_filter.mp (mem_filter.mp h).1).2 zi (mem_filter.mp h).2 it
  obtain ⟨ω,α,box,zero,ne⟩ := relaxOutside R hh cz pos l3 tz tl (.inr ⟨i,il,it⟩)
  have n := card_le_card (subset_univ (insert z L))
  rw [card_insert_of_notMem (fun h => ((mem_filter.mp h).2 : R.F.Adj z z).ne rfl),
    show L.card = 3 from l3] at n
  have cap (j) : R.charge j ≤ 6 := by
    simpa only [qUniv] using six R n ((total R).trans hh) (mem_univ j)
  have hf : GraphCapFails R.F (fun j => 10 - R.charge j) := by
    apply (reciprocal_reversal_and_cut_gluing R.F).2.2.2 ⟨i⟩
    have eq : (fun j => (deg R.F j : ℤ) - ((10 - R.charge j : ℕ) : ℤ)) = R.cDemand := by
      funext j
      unfold ProperChargedRestriction.cDemand
      have := cap j; omega
    rw [eq]
    exact R.nonpaying
  refine ⟨ω,α,box,zero,?_,?_,ne⟩
  · have := lowerUsed R.F R.charge cap hf zi lt box ne
    by_contra! small
    obtain ⟨β,bi,bt,le,bne⟩ := exchangeOne it (by omega : α i = 1) zero ne
    apply (lowerUsed R.F R.charge cap hf zi lt (α := β) _ bne).ne' bi
    intro j
    by_cases jt : j = t
    · subst j; have := cap t; omega
    exact (le j jt).trans (box j)
  · have bz := box z
    rw [ite_eq_left rfl] at bz
    have := cap z
    by_contra bad
    apply ne
    apply hf
    intro j
    by_cases eq : j = z
    · subst j; change α z ≤ 10 - R.charge z; omega
    simpa [eq] using box j

end Branch

/-- **Theorem: Unrestricted Residual Claw
    Zero-Charge Theorem and Charged-Triangle Eighteen-Contact Dichotomy.** -/
theorem unrestricted_claw_and_triangle_dichotomy {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) (R : ProperChargedRestriction M) :
    -- (1) Unrestricted residual claw vanishing at H <= 18, |F| >= 5:
    (R.H ≤ 18 → 5 ≤ R.fVerts.card →
      ∀ z ℓ₁ ℓ₂ ℓ₃ : R.FVert,
        ([z, ℓ₁, ℓ₂, ℓ₃] : List R.FVert).Nodup →
        R.IsCUnit z → R.IsCUnit ℓ₁ → R.IsCUnit ℓ₂ → R.IsCUnit ℓ₃ →
        R.F.Adj z ℓ₁ → R.F.Adj z ℓ₂ → R.F.Adj z ℓ₃ →
        ¬ R.F.Adj ℓ₁ ℓ₂ → ¬ R.F.Adj ℓ₂ ℓ₃ → ¬ R.F.Adj ℓ₁ ℓ₃ →
        R.charge z = 0 ∧ R.charge ℓ₁ = 0 ∧ R.charge ℓ₂ = 0 ∧ R.charge ℓ₃ = 0) ∧
    -- (2) Unrestricted charged-triangle dichotomy at H <= 13, |F| >= 9:
    (R.H ≤ 13 → 9 ≤ R.fVerts.card →
      ∀ u₁ u₂ u₃ : R.FVert,
        R.IsCUnit u₁ → R.IsCUnit u₂ → R.IsCUnit u₃ →
        R.F.Adj u₁ u₂ → R.F.Adj u₂ u₃ → R.F.Adj u₁ u₃ →
        ((R.charge u₁ = 0 ∧ R.charge u₂ = 0 ∧ R.charge u₃ = 0 ∧
          ∀ s : R.FVert, s ∉ ({u₁, u₂, u₃} : Finset R.FVert) →
            1 + (({u₁, u₂, u₃} : Finset R.FVert).filter (R.F.Adj s)).card ≤ R.cDemand s) ∨
         (∃ (X : Finset R.FVert) (A₁ A₂ A₃ : Finset R.FVert),
            ({u₁, u₂, u₃} : Finset R.FVert) ⊂ X ∧
            9 ≤ X.card ∧ R.piPot X = 13 ∧
            A₁ ⊆ X ∧ A₂ ⊆ X ∧ A₃ ⊆ X ∧
            A₁.card = 7 ∧ A₂.card = 7 ∧ A₃.card = 7 ∧
            Disjoint A₁ A₂ ∧ Disjoint A₂ A₃ ∧ Disjoint A₁ A₃ ∧
            R.F.IsClique (A₁ : Set R.FVert) ∧
            R.F.IsClique (A₂ : Set R.FVert) ∧
            R.F.IsClique (A₃ : Set R.FVert) ∧
            IsAnticomplete R.F (A₁ : Set R.FVert) (A₂ : Set R.FVert) ∧
            IsAnticomplete R.F (A₂ : Set R.FVert) (A₃ : Set R.FVert) ∧
            IsAnticomplete R.F (A₁ : Set R.FVert) (A₃ : Set R.FVert) ∧
            (∀ s ∈ A₁, s ∉ ({u₁, u₂, u₃} : Finset R.FVert) ∧ R.F.Adj u₁ s) ∧
            (∀ s ∈ A₂, s ∉ ({u₁, u₂, u₃} : Finset R.FVert) ∧ R.F.Adj u₂ s) ∧
            (∀ s ∈ A₃, s ∉ ({u₁, u₂, u₃} : Finset R.FVert) ∧ R.F.Adj u₃ s) ∧
            6 ≤ (A₁.filter (fun s => 3 ≤ R.cDemand s)).card ∧
            6 ≤ (A₂.filter (fun s => 3 ≤ R.cDemand s)).card ∧
            6 ≤ (A₃.filter (fun s => 3 ≤ R.cDemand s)).card))) := by
  constructor
  · intro hh hn z a b c
    exact Branch.clawZero R hh hn
  · exact Branch.triangle R

/-- **Lemma: A Positively Charged Residual
    Double at Excess Twelve Sees at Most Three Residual Units.** -/
theorem charged_residual_double_at_most_three_units {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    (∀ (R : ProperChargedRestriction M) (z : R.FVert),
      R.H = 12 → R.IsCDouble z → 0 < R.charge z →
      let uNbrs := R.cUnits.filter (R.F.Adj z)
      uNbrs.card ≤ 3 ∧ (uNbrs.card = 3 → ∀ i : R.FVert, i ∉ uNbrs → R.F.Adj z i → 0 < R.charge i)) ∧
    (∀ (x i z : M.Vert),
      M.IsIsolatedUnit x → M.Y.Adj x i → M.load i < M.load x →
      M.IsLowCenter z → z ≠ i → M.Y.Adj x z → (0 < M.load z ∨ M.Y.Adj z i) →
      M.unitDeg z +
        (Finset.univ.filter fun w : M.Vert =>
          w ≠ i ∧ M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w).card ≤ 4) := by
  refine ⟨?_, Branch.lowerCase M⟩
  intro R z hh hz pos L
  obtain ⟨bd, other⟩ := Branch.doubleBound R z hh hz pos
  exact ⟨bd, fun n i hi zi => pos.trans_le (other n i zi hi)⟩

/-- **Theorem: Attached-Leaf
    Zero-Charge Theorem and Unrestricted Low-Center Common-Pair Bound.** -/
theorem attached_leaf_zero_charge_and_low_common_pair {V : Type*} [Fintype V] {D : SimpleGraph V}
    (M : LoadedMinFailure D) :
    -- (1) Attached-leaf zero-charge theorem at H <= 17:
    (∀ (R : ProperChargedRestriction M) (z a b y : R.FVert),
      R.H ≤ 17 → 5 ≤ R.fVerts.card →
      ([z, a, b, y] : List R.FVert).Nodup →
      R.IsCUnit z → R.IsCUnit a → R.IsCUnit b → R.IsCUnit y →
      R.F.Adj z a → R.F.Adj z b → R.F.Adj a b →
      R.F.Adj z y → ¬ R.F.Adj a y → ¬ R.F.Adj b y →
      ({z, a, b, y} : Finset R.FVert) ⊂ Finset.univ →
      (∃ w : R.FVert, w ∉ ({z, a, b, y} : Finset R.FVert) ∧ R.F.Adj y w) →
      (¬ ∃ S : Finset R.FVert, ({z, a, b} : Finset R.FVert) ⊆ S ∧ S.card = 8 ∧
        7 ≤ (S.filter R.IsCUnit).card ∧ 27 ≤ inducedEdges R.F S) →
      R.charge z = 0) ∧
    -- (2) Unrestricted low-center common-pair bound:
    (∀ (x z r s : M.Vert),
      M.IsUnitVert x → M.IsLowCenter z → M.Y.Adj x z →
      ¬ M.IsUnitVert r → ¬ M.IsUnitVert s → r ≠ s → ¬ M.Y.Adj r s →
      M.Y.Adj x r → M.Y.Adj x s → M.Y.Adj z r → M.Y.Adj z s →
      (∀ y : M.Vert, M.IsUnitVert y → M.Y.Adj x y → ¬ M.Y.Adj z y) ∧
      let A : Finset M.Vert := Finset.univ.filter fun w : M.Vert =>
        w ∉ ({r, s, x} : Finset M.Vert) ∧
        ((M.IsUnitVert w ∧ M.Y.Adj z w) ∨ (M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w))
      (A.card ≤ 2 ∨
        (A.card = 3 ∧ M.unitDeg z = 1 ∧ M.Y.IsClique (A : Set M.Vert) ∧
          ∀ w ∈ A, M.IsDoubleVert w ∧ M.Y.Adj z w ∧ M.Y.Adj x w ∧ M.IsExclusiveAt z w x))) := by
  constructor
  · intro R z a b y hh _ nd cz ca cb cy za zb ab zy ay by' _ ex no
    exact Branch.attached R z a b y hh nd cz ca cb cy za zb ab zy ay by' ex no
  · intro x z r s ux lz xz nr ns rs na xr xs zr zs
    obtain ⟨mate,rest⟩ := Branch.lowPair M x z r s ux lz xz nr ns rs na xr xs zr zs
    refine ⟨mate,rest ?_⟩
    intro J v f hh bd vz cv out ch eq cf K sub cl n
    have info (i) (hi : i ∈ K) :
        (i ≠ r ∧ i ≠ s ∧ i ≠ x) ∧ M.Y.Adj z i ∧
        (M.IsUnitVert i ∨ M.IsDoubleVert i ∧ M.Y.Adj x i) := by
      have h := (Finset.mem_filter.mp (sub hi)).2
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
      tauto
    have small i (hi : i ∈ K) : M.demand i ≤ 2 := by
      rcases (info i hi).2.2 with h|h
      · rw [show M.demand i = 1 from h]; decide
      exact (show M.demand i = 2 from h.1).le
    have all (y) (hy : y ∈ K) : M.IsDoubleVert y ∧ M.Y.Adj x y := by
      rcases (info y hy).2.2 with uy|h
      case inr => exact h
      obtain ⟨a,ha,ay⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({y} : Finset M.Vert).card < K.card by simp; omega)
      simp at ay
      obtain ⟨b,hb,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({a,y} : Finset M.Vert).card < K.card by rw [Finset.card_pair ay]; omega)
      simp at ne
      have ya := cl hy ha (Ne.symm ay)
      have yb := cl hy hb (Ne.symm ne.2)
      have ab := cl ha hb (Ne.symm ne.1)
      rcases (info a ha).2.2 with ua|⟨da,xa⟩
      · exact (Branch.noMixed M uy ua ya yb ab (small b hb)).elim
      rcases (info b hb).2.2 with ub|⟨db,xb⟩
      · exact (Branch.noMixed M uy ub yb ya ab.symm (small a ha)).elim
      let g (i) (hi : i ∈ K) := f i (sub hi)
      have ge i hi : (g i hi).val = i := eq i (sub hi)
      have gv i hi : J.F.Adj v (g i hi) := by
        change M.Y.Adj v.val (g i hi).val
        rw [vz,ge i hi]; exact (info i hi).2.1
      have ga i j hi hj (h : M.Y.Adj i j) : J.F.Adj (g i hi) (g j hj) := by
        change M.Y.Adj (g i hi).val (g j hj).val
        rwa [ge i hi,ge j hj]
      exfalso
      apply Branch.noOneUnit J ux rs na xr xs hh bd out v (g y hy) (g a ha) (g b hb)
        (by rwa [vz]) (by rwa [vz]) (by rwa [vz]) (by rwa [vz]) cv
        (cf y (sub hy)) (cf a (sub ha)) (cf b (sub hb)) (gv y hy) (gv a ha) (gv b hb)
        (ga y a hy ha ya) (ga y b hy hb yb) (ga a b ha hb ab)
      all_goals simp only [ge]
      all_goals first | assumption | exact fun h => mate y uy h (info y hy).2.1 |
        exact (info _ hy).1.1 | exact (info _ hy).1.2.1 |
        exact (info _ hb).1.1 | exact (info _ hb).1.2.1
    refine ⟨le_antisymm ?_ n,fun i hi => (all i hi).1⟩
    exact unit_double_neighbors_clique_le_three M x ux K all cl

end EarthMoon
