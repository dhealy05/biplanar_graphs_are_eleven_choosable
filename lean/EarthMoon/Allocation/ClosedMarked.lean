import EarthMoon.Allocation.MarkedThree
import EarthMoon.Allocation.MarkedGeometry
import EarthMoon.Allocation.MarkedCore
import EarthMoon.Allocation.ClosedPrices

/-!
# Marked opposite triangles of unloaded closed units

The layer containing every center supplies at least three halves in direct
offers. For each private double of the opposite triangle, three external
contacts supply three sixteenths. When there are fewer contacts, a gap in
one of the two layers pays a full third.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x z y a b c d r t u v w : M.Vert} {i ℓ : Fin 2} {A K : Finset M.Vert}

namespace ClosedMarked
open SplitZero

structure Frame (P : PreliminaryClassification C) (x : M.Vert) (i : Fin 2) (K : Finset M.Vert) : Prop where
  s : Short P x
  n : (neighbors M x).card ≤ 4
  g : M.load x = 0
  all : ∀ z ∈ neighbors M x, (C.layerGraph i).Adj x z
  link : IsFullDoubleTriangleLink C x (1-i) K

private lemma Frame.base (h : Frame P x i K) : Case P x (neighbors M x).card :=
  ⟨h.s,rfl,⟨h.s.three,h.n⟩,h.g,h.s.no4 h.n h.g⟩

private lemma Frame.count (h : Frame P x i K) :
    (dbl C x i).card + (neighbors M x).card = 8 := by
  have other : dbl C x (1-i) = K := by
    ext a
    rw [dbl,mem_filter]
    exact ⟨fun e => (h.link.2.1 a).mp e.2,fun e =>
      ⟨mem_filter.mpr ⟨mem_univ _,(h.link.2.2.1 a e).1⟩,(h.link.2.1 a).mpr e⟩⟩
  have k := (congrArg Finset.card other).trans h.link.1
  have all : (dbl C x 0).card + (dbl C x 1).card =
    (M.doubles.filter (M.Y.Adj x)).card := split_count C x M.doubles
  have n := PoorPairs.double_count h.s.iso
  rw [h.g] at n
  unfold neighbors
  fin_cases i
  · change (dbl C x 1).card = 3 at k
    change (dbl C x 0).card + _ = _
    omega
  · change (dbl C x 0).card = 3 at k
    change (dbl C x 1).card + _ = _
    omega

private lemma Frame.basic (h : Frame P x i K) : FourZero.Basic P x :=
  ⟨h.s,h.n,h.g,h.base.no4⟩

/-- When all centers except possibly one are cheap, cutting the link at
that center leaves every double in a single run. -/
private lemma Frame.cross (h : Frame P x i K) (hz : z ∈ neighbors M x)
    (poor : ∀ u ∈ neighbors M x, u ≠ z → u ∈ cheap P x)
    (asub : A ⊆ dbl C x i) (ae : A.Nonempty) (ac : A.card ≤ 3) :
    ∃ a ∈ A, ∃ b ∈ dbl C x i, b ∉ A ∧ b ∈ flanks C x a := by
  by_contra! e
  obtain ⟨a,ha⟩ := ae
  let f (w : M.Vert) := w ∈ A ∨ w ∈ cheap P x ∧ ∃ a ∈ A, M.Y.Adj w a
  have step : ∀ u t, (C.layerGraph i).Adj x u → (C.layerGraph i).Adj x t →
      u ≠ z → t ≠ z → t ∈ flanks C x u → f u → f t := by
    intro u t _ xt _ tz ft fu
    have ut := (flank_info ft).1
    rcases h.base.kind (C.subY _ xt) with dt|ct
    · left
      rcases fu with hu|⟨cu,b,hb,ub⟩
      · exact by_contra fun n => e u hu t
          (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dt.1⟩,xt⟩) n ft
      rw [h.basic.difference cu dt (dmem (asub hb)) ut ub]
      exact hb
    right
    refine ⟨poor t ct tz,?_⟩
    rcases fu with hu|⟨cu,b,hb,ub⟩
    · exact ⟨u,hu,ut.symm⟩
    exact ⟨b,hb,h.s.poor_clique cu ⟨C.subY _ xt,ut⟩ ⟨(dmem (asub hb)).2,ub⟩
      (ne_center (dmem (asub hb)) ct)⟩
  have sub : dbl C x i ⊆ A := by
    intro b hb
    rcases walk h.s.closed z f step (mem_filter.mp (asub ha)).2 (mem_filter.mp hb).2
      (ne_center (dmem (asub ha)) hz).symm (ne_center (dmem hb) hz).symm (.inl ha) with hb'|⟨cb,_⟩
    · exact hb'
    exact (ne_center (dmem hb) (mem_filter.mp cb).1 rfl).elim
  have := card_le_card sub
  have := h.n
  have := h.count
  omega

private lemma Frame.start (h : Frame P x i K) (hz : z ∈ neighbors M x) :
    ∃ a ∈ dbl C x i, ∃ u ∈ neighbors M x, u ∈ flanks C x a := by
  by_contra! e
  have := h.n
  have := h.count
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (dbl C x i).card by omega)
  have dz : z ∈ dbl C x i := by
    refine walk h.s.closed x (· ∈ dbl C x i) ?_ (mem_filter.mp ha).2 (h.all _ hz)
      (dmem ha).2.ne' (center_neighbor hz).2.ne' ha
    intro u v _ xv _ _ f hu
    rcases h.base.kind (C.subY _ xv) with dv|cv
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dv.1⟩,xv⟩
    exact (e u hu v cv f).elim
  exact ne_center (dmem dz) hz rfl

/-- A run of four doubles is excluded, so two centers pay at least a half. -/
private lemma Frame.two (h : Frame P x i K) :
    1 < ((neighbors M x) \ cheap P x).card := by
  by_contra! e
  obtain ⟨z,hz,poor⟩ : ∃ z ∈ neighbors M x, ∀ u ∈ neighbors M x, u ≠ z → u ∈ cheap P x := by
    by_cases p : ((neighbors M x) \ cheap P x).Nonempty
    · obtain ⟨z,hz⟩ := p
      exact ⟨z,(mem_sdiff.mp hz).1,fun u hu ne => by_contra fun n =>
        ne (card_le_one.mp e u (mem_sdiff.mpr ⟨hu,n⟩) z hz)⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (neighbors M x).card by have := h.s.three; omega)
    exact ⟨z,hz,fun u hu _ => by_contra fun n => p ⟨u,mem_sdiff.mpr ⟨hu,n⟩⟩⟩
  obtain ⟨a,ha,u,hu,fu⟩ := h.start hz
  obtain ⟨v,hv,b,hb,nb,fb⟩ := h.cross hz poor (singleton_subset_iff.mpr ha)
    (singleton_nonempty _) (by simp)
  have ev := mem_singleton.mp hv
  subst v
  have ba := (notMem_singleton.mp nb)
  have sub : ({a,b} : Finset _) ⊆ dbl C x i := by simp [insert_subset_iff,ha,hb]
  obtain ⟨v,hv,c,hc,nc,fc⟩ := h.cross hz poor sub (by simp) (by rw [card_pair ba.symm]; decide)
  have last (t) (ht : t ∈ dbl C x i) (tb : t ≠ b) (ft : t ∈ flanks C x a) : False :=
    (third fu fb (ne_center (dmem hb) hu) ft).elim
      (fun e => ne_center (dmem ht) hu e.symm) tb
  simp only [mem_insert,mem_singleton,not_or] at nc
  have ev : v = b := (mem_insert.mp hv).elim
    (fun e => (last _ hc nc.2 (e ▸ fc)).elim) mem_singleton.mp
  subst v
  have sub' : ({a,b,c} : Finset _) ⊆ dbl C x i := by simp [insert_subset_iff,ha,hb,hc]
  obtain ⟨v,hv,d,hd,nd,fd⟩ := h.cross hz poor sub' (by simp)
    (by rw [card_insert_of_notMem (by simp [ba.symm,(Ne.symm nc.1)]),card_pair (Ne.symm nc.2)])
  simp only [mem_insert,mem_singleton,not_or] at nd hv
  have ev : v = c := by
    rcases hv with rfl|rfl|rfl
    · exact (last _ hd nd.2.1 fd).elim
    · exact ((third (flip.mp fb) fc (Ne.symm nc.1) fd).elim nd.1 nd.2.2).elim
    rfl
  subst v
  refine h.base.no4 i a b c d (by simp [ba.symm,(Ne.symm nc.1),(Ne.symm nc.2),(Ne.symm nd.1),
    (Ne.symm nd.2.1),(Ne.symm nd.2.2)]) ?_ fb fc fd
  intro t ht
  have dt : t ∈ dbl C x i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  exact ⟨dmem dt,(mem_filter.mp dt).2⟩

private lemma Frame.initial (h : Frame P x i K) :
    (neighbors M x).card / (3:ℚ) + 1/3 ≤ ∑ z ∈ neighbors M x, price P z x := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp h.two
  obtain ⟨ca,na⟩ := mem_sdiff.mp ha
  obtain ⟨cb,nb⟩ := mem_sdiff.mp hb
  have ap : 1/2 ≤ price P a x := le_of_not_gt fun q => na (mem_filter.mpr ⟨ca,q⟩)
  have bp : 1/2 ≤ price P b x := le_of_not_gt fun q => nb (mem_filter.mpr ⟨cb,q⟩)
  have k := sum_le_sum_of_subset_of_nonneg (f := fun z => price P z x - 1/3)
    (show ({a,b} : Finset _) ⊆ neighbors M x by simp [insert_subset_iff,ca,cb])
    (fun z hz _ => sub_nonneg.mpr (h.s.third hz))
  rw [sum_pair ab,sum_sub_distrib,sum_const,nsmul_eq_mul] at k
  linarith only [k,ap,bp]

private lemma Frame.sub (h : Frame P x i K) (u) (hu : u ∈ K) : DX M x u :=
  ⟨(h.link.2.2.1 u hu).1,C.subY _ ((h.link.2.1 u).mpr hu)⟩

def Demand (M : LoadedMinFailure D) (x : M.Vert) (K : Finset M.Vert) :=
  ∀ w ∉ K, w ≠ x → (∃ a ∈ K, M.Y.Adj w a) →
    1 + ((K.filter (M.Y.Adj w)).card : ℤ) + (if M.Y.Adj x w then 1 else 0) ≤ M.demand w

variable {R : ProperChargedRestriction M}

set_option maxHeartbeats 600000 in
private lemma Frame.residual (h : Frame P x i K) (e : Trial M x d r t)
    (n : d ∉ K) (p : ∀ u ∈ K, M.IsPrivateTo u x) (l : Leftover M x d r t R) :
    K ⊆ R.fVerts ∧
    (∀ w : R.FVert, w.val ∈ K → R.IsCUnit w) ∧
    (∀ w : R.FVert, w.val ∈ K → R.charge w = 0) ∧
    (∀ w : R.FVert, w.val ∉ K → 1 + ((K.filter (M.Y.Adj w.val)).card : ℤ) ≤ R.cDemand w) := by
  have pay : 4/3 ≤ ∑ z ∈ neighbors M x, price P z x := by
    have k : (3:ℚ) ≤ (neighbors M x).card := by exact_mod_cast h.s.three
    linarith only [k,h.initial]
  have miss := no_touch h.s.iso.1 h.link.1 h.sub h.link.2.2.2 e.dx n
  have keep (u) (hu : u ∈ K) := l.retained e (h.sub _ hu) (fun a => n (a ▸ hu)) (miss _ hu)
  have sub : K ⊆ R.fVerts := fun _ hu => (keep _ hu).choose
  have unit (w : R.FVert) (hw : w.val ∈ K) : R.IsCUnit w := (keep _ hw).choose_spec
  obtain ⟨a,ha,b,hb,c,hc,an,ac,bc⟩ := two_lt_card.mp (show 2 < K.card by rw [h.link.1]; decide)
  have eq : K = {a,b,c} := (eq_of_subset_of_card_le
    (by simp [insert_subset_iff,ha,hb,hc]) (by simp [h.link.1,an,ac,bc])).symm
  let A : R.FVert := ⟨a,sub ha⟩
  let B : R.FVert := ⟨b,sub hb⟩
  let U : R.FVert := ⟨c,sub hc⟩
  obtain ⟨qa,qb,qc,le⟩ := l.bounds h.base pay (a := A) (b := B) (c := U)
    (h.sub _ ha).1 (h.sub _ hb).1 (h.sub _ hc).1 (p _ ha) (p _ hb) (p _ hc)
    (unit _ ha) (unit _ hb) (unit _ hc) (h.link.2.2.2 ha hb an) (h.link.2.2.2 hb hc bc)
    (fun e => ac (congrArg Subtype.val e))
  refine ⟨sub,unit,?_,?_⟩
  · intro w hw
    rw [eq,mem_insert,mem_insert,mem_singleton] at hw
    rcases hw with g|g|g
    · exact (show w = A from Subtype.ext g).symm ▸ qa
    · exact (show w = B from Subtype.ext g).symm ▸ qb
    · exact (show w = U from Subtype.ext g).symm ▸ qc
  intro V hv
  have same : ({A,B,U} : Finset _).image Subtype.val = K := by simp [A,B,U,eq]
  have z : V ∉ ({A,B,U} : Finset _) := fun g => hv (same ▸ mem_image_of_mem Subtype.val g)
  have q := le V z
  have card : (({A,B,U} : Finset _).filter (R.F.Adj V)).card =
      (K.filter (M.Y.Adj V.val)).card := by
    rw [← same,filter_image,card_image_of_injective _ Subtype.val_injective]
    rfl
  rw [card] at q
  exact q

private lemma Frame.demand (h : Frame P x i K) (e : Trial M x d r t)
    (n : d ∉ K) (l : Leftover M x d r t R) (sub : K ⊆ R.fVerts)
    (zero : ∀ w : R.FVert, w.val ∈ K → R.charge w = 0)
    (le : ∀ w : R.FVert, w.val ∉ K → 1 + ((K.filter (M.Y.Adj w.val)).card : ℤ) ≤ R.cDemand w) :
    Demand M x K := by
  rintro v hv vx ⟨u,hu,vu⟩
  have off : ¬ M.Y.Adj r u ∧ ¬ M.Y.Adj t u := by
    have q := zero ⟨u,sub hu⟩ hu
    rw [l.q] at q
    dsimp only [bit] at q
    constructor <;> intro g <;> rw [ite_eq_left g] at q <;> omega
  have miss := no_touch h.s.iso.1 h.link.1 h.sub h.link.2.2.2 e.dx n
  have m := (l.mem v).mpr ⟨vx,fun k => miss _ hu (k ▸ vu),
    fun k => off.1 (k ▸ vu),fun k => off.2 (k ▸ vu)⟩
  have q := le ⟨v,m⟩ hv
  rw [l.dem] at q
  dsimp only [bit] at q
  split_ifs at q ⊢ <;> omega

/-- A direct neighbor touching the opposite triangle would see all of it.
Its demand would be at least five, which would already pay the deficit. -/
private lemma Frame.off (h : Frame P x i K)
    (p : ∀ u ∈ K, M.IsPrivateTo u x) (q : Demand M x K)
    (w) (hw : w ∈ K) (z) (hz : z ∈ neighbors M x) : ¬ M.Y.Adj w z := by
  intro wz
  have xz := (center_neighbor hz).2
  have nz : z ∉ K := fun m => ne_center (h.sub z m) hz rfl
  have whole := ((shared_double_triangle_isolated_units M x h.s.iso.1 K h.link.1
    h.sub h.link.2.2.2).1 z nz xz ⟨w,hw,wz.symm⟩).2
  have k := q z nz xz.ne' ⟨w,hw,wz.symm⟩
  rw [filter_true_of_mem whole,h.link.1,ite_eq_left xz] at k
  have l := whole_halves C h.s.iso.1 xz K (fun u hu => ⟨(h.sub u hu).1,whole u hu,.inl (p u hu)⟩)
  rw [h.link.1] at l
  have a : (8:ℚ) ≤ centerHalves C z x := by exact_mod_cast l
  have g := (high_price P x z (by omega)).2 (by omega)
  have b := h.s.bonus {z} (singleton_subset_iff.mpr hz)
  rw [sum_singleton] at b
  have n : (3:ℚ) ≤ (neighbors M x).card := by exact_mod_cast h.s.three
  linarith only [a,g,b,n]

private lemma Frame.direct (h : Frame P x i K) :
    3/2 ≤ ∑ z ∈ neighbors M x, price P z x := by
  by_cases n : (neighbors M x).card = 3
  · exact h.s.marked_three (i := i) ⟨h.s.closed,n,h.all⟩ h.g
  have k := h.initial
  rw [show (neighbors M x).card = 4 by have := h.s.three; have := h.n; omega] at k
  norm_num at k
  linarith

private lemma Frame.contacts (h : Frame P x i K)
    (p : ∀ u ∈ K, M.IsPrivateTo u x) (q : Demand M x K) :
    (∑ w ∈ K, ((M.centers.filter (M.Y.Adj w)).card : ℚ) / 16) ≤
      ∑ z ∈ M.centers \ neighbors M x, price P z x := by
  have k := sum_le_sum (s := M.centers \ neighbors M x)
    (f := fun z => ((K.filter (M.Y.Adj z)).card : ℚ) / 16)
    (g := fun z => price P z x)
    (fun z hz => price_exterior P x h.s.tri z
      (fun xz => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,xz⟩))
      (K.filter (M.Y.Adj z)) fun w hw => ⟨(h.sub w (mem_filter.mp hw).1).1,
        p w (mem_filter.mp hw).1,(mem_filter.mp hw).2.symm⟩)
  refine le_trans (le_of_eq ?_) k
  have eq (w) (hw : w ∈ K) :
      M.centers.filter (M.Y.Adj w) = (M.centers \ neighbors M x).filter (M.Y.Adj w) := by
    ext z
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun a => ⟨⟨a.1,fun m => h.off p q w hw z (mem_filter.mpr m) a.2⟩,a.2⟩, fun a => ⟨a.1.1,a.2⟩⟩
  simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
  congr 2
  simp_rw [card_filter]
  rw [sum_comm (s := M.centers \ neighbors M x)]
  refine sum_congr rfl fun w hw => ?_
  rw [← card_filter,eq w hw,card_filter]
  exact sum_congr rfl fun z _ => if_congr ⟨Adj.symm,Adj.symm⟩ rfl rfl

private lemma Frame.price (h : Frame P x i K) (W : Witnesses P)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (hd : ∀ ℓ, (sys ℓ).dDoubles = C.oppositeDoubles ℓ (G C P ℓ))
    (p : ∀ u ∈ K, M.IsPrivateTo u x) (q : Demand M x K)
    (each : ∀ w ∈ K, 3 ≤ (M.centers.filter (M.Y.Adj w)).card ∨
      ∃ ℓ, w ∈ C.oppositeDoubles ℓ (G C P ℓ)) :
    2 ≤ (∑ z ∈ M.centers, price P z x) +
      ∑ ℓ, ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x := by
  let f (w : M.Vert) (ℓ : Fin 2) := if w ∈ (sys ℓ).dDoubles then (1:ℚ)/3 else 0
  have row (w) (hw : w ∈ K) : 3/16 ≤
      ((M.centers.filter (M.Y.Adj w)).card : ℚ) / 16 + ∑ ℓ, f w ℓ := by
    have nn (ℓ) (_ : ℓ ∈ univ) : 0 ≤ f w ℓ := by unfold f; split <;> norm_num
    rcases each w hw with k|⟨ℓ,m⟩
    · exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right
        (by exact_mod_cast k) (by norm_num)) (sum_nonneg nn)
    have hd' : w ∈ (sys ℓ).dDoubles := by rw [hd]; exact m
    have a := single_le_sum nn (mem_univ ℓ)
    exact le_add_of_nonneg_of_le (by positivity) (le_trans (by simp [f,hd']; norm_num) a)
  have d (ℓ : Fin 2) :
      ∑ w ∈ K, f w ℓ ≤ ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x := by
    have sub : K.filter (· ∈ (sys ℓ).dDoubles) ⊆
        (sys ℓ).dDoubles.filter (fun w => M.IsPrivateTo w x) := by
      intro w hw
      exact mem_filter.mpr ⟨(mem_filter.mp hw).2,p w (mem_filter.mp hw).1⟩
    have t := Nat.cast_le (α := ℚ) |>.mpr (card_le_card sub)
    unfold ownerCredit f
    dsimp only [seed]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine le_add_of_nonneg_of_le ?_ (by linarith only [t])
    split <;> positivity
  have b := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,h.link.1,sum_add_distrib,sum_comm (s := K) (t := univ)] at b
  rw [← sum_sdiff (show neighbors M x ⊆ M.centers from filter_subset ..)]
  push_cast at b
  linarith only [b,h.direct,h.contacts p q,sum_le_sum (s := univ) (fun ℓ _ => d ℓ)]

private lemma Frame.joined (h : Frame P x i K) (e : Trial M x d r t)
    (l : Leftover M x d r t R) {a b : R.FVert}
    (st : LinkedAt M x a.val b.val) :
    MarkedCore.Joined R (univ.filter fun u : R.FVert => u.val ∈ K) a b := by
  rcases st with ab|⟨y,dy,yx,ay,by'⟩
  · exact .inl ab
  have ny := h.s.iso.2 y dy
  have my := (l.mem y).mpr ⟨yx,fun k => ny (k.symm ▸ e.dx.2),
    fun k => ny (k.symm ▸ e.xr),fun k => ny (k.symm ▸ e.xs)⟩
  have cy : R.IsCUnit ⟨y,my⟩ := by
    have p : 1 ≤ R.cDemand ⟨y,my⟩ := R.pos_demands _
    unfold ProperChargedRestriction.IsCUnit
    simp only [l.dem,show M.demand y = 1 from dy] at p ⊢
    omega
  refine .inr ⟨⟨y,my⟩,?_,cy,ay,by'⟩
  intro k
  exact ny (h.sub y (mem_filter.mp k).2).2

/-- Lift four exterior doubles, including any intervening units, into
the marked restriction. -/
private lemma Frame.no4 (h : Frame P x i K) (e : Trial M x d r t)
    (l : Leftover M x d r t R) (sub : K ⊆ R.fVerts)
    (unit : ∀ w : R.FVert, w.val ∈ K → R.IsCUnit w)
    (p : ∀ u ∈ K, M.IsPrivateTo u x)
    (w) (hw : w ∈ K) (a b c v : M.Vert) (nd : [a,b,c,v].Nodup)
    (bd : ∀ u ∈ [a,b,c,v], M.IsDoubleVert u ∧ M.Y.Adj w u ∧ u ∉ K)
    (ab : LinkedAt M x a b) (bc : LinkedAt M x b c) (cv : LinkedAt M x c v) : False := by
  let U := univ.filter fun u : R.FVert => u.val ∈ K
  have mu (u : R.FVert) : u ∈ U ↔ u.val ∈ K := by simp [U]
  have size : U.card = 3 := by
    rw [← h.link.1]
    exact card_bij (fun u _ => u.val) (fun u hu => (mu u).mp hu)
      (fun _ _ _ _ eq => Subtype.ext eq)
      (fun u hu => ⟨⟨u,sub hu⟩,(mu _).mpr hu,rfl⟩)
  have all := MarkedCore.no_four R l h.base (by linarith only [h.direct]) U size (fun u hu => unit u ((mu u).mp hu))
    (fun a ha b hb ne => h.link.2.2.2 ((mu a).mp ha) ((mu b).mp hb)
      (fun g => ne (Subtype.ext g))) (fun u hu =>
        ⟨(h.sub _ ((mu u).mp hu)).1,p _ ((mu u).mp hu)⟩)
    ⟨w,sub hw⟩ ((mu _).mpr hw)
  have actual (u) (hu : u ∈ [a,b,c,v]) : u ∈ R.fVerts := by
    obtain ⟨du,wu,nu⟩ := bd u hu
    have xx : u ≠ x := by
      have : M.demand u = 2 := du
      have : M.demand x = 1 := h.s.iso.1
      rintro rfl
      omega
    have nx : ¬ M.Y.Adj x u := fun xu =>
      no_touch h.s.iso.1 h.link.1 h.sub h.link.2.2.2 ⟨du,xu⟩ nu _ hw wu.symm
    exact (l.mem u).mpr ⟨xx,fun k => nx (k.symm ▸ e.dx.2),fun k => nx (k.symm ▸ e.xr),
      fun k => nx (k.symm ▸ e.xs)⟩
  let A : R.FVert := ⟨a,actual a (by simp)⟩
  let B : R.FVert := ⟨b,actual b (by simp)⟩
  let E : R.FVert := ⟨c,actual c (by simp)⟩
  let F : R.FVert := ⟨v,actual v (by simp)⟩
  refine all A B E F ?_ ?_ (h.joined e l ab) (h.joined e l bc) (.inr (.inr (h.joined e l cv)))
  · simpa using (show (List.map Subtype.val [A,B,E,F]).Nodup from nd).of_map Subtype.val
  intro u hu
  have k : u.val ∈ [a,b,c,v] := List.mem_map_of_mem (f := Subtype.val) hu
  obtain ⟨du,wu,nu⟩ := bd _ k
  refine ⟨fun g => nu ((mu u).mp g),wu,?_⟩
  rw [l.dem,show M.demand u.val = 2 from du]
  omega

private lemma Frame.single (h : Frame P x i K) (q : Demand M x K)
    (a) (ha : a ∈ K) (b) (hb : b ∈ K) (ab : a ≠ b)
    (w) (dw : M.IsDoubleVert w) (nw : w ∉ K) (aw : M.Y.Adj a w) :
    ¬ M.Y.Adj b w := by
  intro bw
  have wx : w ≠ x := by
    have : M.demand w = 2 := dw
    have : M.demand x = 1 := h.s.iso.1
    rintro rfl
    omega
  have l := q w nw wx ⟨a,ha,aw.symm⟩
  have k : 1 < (K.filter (M.Y.Adj w)).card := one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨ha,aw.symm⟩,b,mem_filter.mpr ⟨hb,bw.symm⟩,ab⟩
  change M.demand w = 2 at dw
  split_ifs at l <;> omega

private lemma exterior (w) (hw : w ∈ K) (dw : M.IsDoubleVert w)
    (unloaded : M.load w = 0) (p : M.IsPrivateTo w x) (card : K.card = 3) :
    9 ≤ ((M.doubles \ K).filter (M.Y.Adj w)).card + (M.centers.filter (M.Y.Adj w)).card := by
  let E := insert x (K.erase w)
  have sub : M.Y.neighborFinset w \ E ⊆
      (M.doubles \ K).filter (M.Y.Adj w) ∪ M.centers.filter (M.Y.Adj w) := by
    intro u hu
    obtain ⟨eu,nu⟩ := mem_sdiff.mp hu
    have wu := (mem_neighborFinset _ _ _).mp eu
    have ne : M.demand u ≠ 1 := fun du => nu (mem_insert.mpr (.inl ((p u du).mp wu)))
    have := ((Owners.bounds M).2.2 u).1
    by_cases k : M.demand u = 2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,k⟩,fun m => nu (mem_insert_of_mem (mem_erase.mpr ⟨wu.ne',m⟩))⟩,wu⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,show 3 ≤ M.demand u by omega⟩,wu⟩)
  have u := (card_le_card sub).trans (card_union_le ..)
  have v := le_card_sdiff E (M.Y.neighborFinset w)
  have c : E.card ≤ 3 := by
    refine le_trans (card_insert_le ..) ?_
    rw [card_erase_of_mem hw,card]
  rw [LoadedMinFailure.IsDoubleVert,LoadedMinFailure.demand,deg,
    Nat.card_eq_fintype_card,card_neighborSet_eq_degree,← card_neighborFinset_eq_degree] at dw
  omega

private lemma spoke_image (C : TwoLayerCompletion M) (i : Fin 2) (w : M.Vert)
    (f : M.Vert → Prop) [DecidablePred f] (A : Finset M.Vert) (h : ∀ v, f v ↔ v ∈ A) :
    ((C.spokes i w).filter (fun d => f d.snd)).card =
      (A.filter ((C.layerGraph i).Adj w)).card := by
  apply card_bij (fun d _ => d.snd)
  · intro d hd
    obtain ⟨hd,hf⟩ := mem_filter.mp hd
    obtain ⟨_,he,ha⟩ := mem_filter.mp hd
    rw [he] at ha
    exact mem_filter.mpr ⟨(h _).mp hf,ha⟩
  · intro d hd e he j
    exact Dart.ext _ _ (Prod.ext (((mem_filter.mp (mem_filter.mp hd).1).2.1).trans
      (mem_filter.mp (mem_filter.mp he).1).2.1.symm) j)
  · intro v hv
    obtain ⟨hv,ha⟩ := mem_filter.mp hv
    exact ⟨⟨(w,v),C.layer_le_tri i ha⟩,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,rfl,ha⟩,(h _).mpr hv⟩,rfl⟩

private lemma aggregate (C : TwoLayerCompletion M) (w) (hw : w ∈ K) (dw : M.IsDoubleVert w)
    (unloaded : M.load w = 0) (p : M.IsPrivateTo w x) (card : K.card = 3)
    (layer : ∀ i : Fin 2,
      let a := ((C.spokes i w).filter
        (fun d => M.IsDoubleVert d.snd ∧ d.snd ∉ K)).card
      let n := ((C.spokes i w).filter (fun d => M.IsCenterVert d.snd)).card
      (a ≤ 3 ∨ a ≤ 3 * n) ∧ (i = ℓ → a = 0 ∨ a + 3 ≤ 3 * n)) :
    3 ≤ (M.centers.filter (M.Y.Adj w)).card := by
  have k := exterior w hw dw unloaded p card
  have g (i : Fin 2) := spoke_image C i w (fun v => M.IsDoubleVert v ∧ v ∉ K)
    (M.doubles \ K) (by simp [LoadedMinFailure.doubles])
  have h (i : Fin 2) := spoke_image C i w M.IsCenterVert M.centers
    (by simp [LoadedMinFailure.centers])
  dsimp only at layer
  simp only [g,h] at layer
  have l := (layer 0).1
  have r := (layer 1).1
  have := split_count C w (M.doubles \ K)
  have := split_count C w M.centers
  by_cases y : (0:Fin 2) = ℓ
  · have := (layer 0).2 y
    omega
  have := (layer 1).2 (by omega)
  omega

end ClosedMarked

open SplitZero ClosedMarked

/-- Each member of the opposite triangle supplies at least three exterior
contacts, unless one of the two layers already credits it with a third. -/
private lemma Short.marked_geometry (s : Short P x) (link : IsFullDoubleTriangleLink C x ℓ K)
    (zero : ∀ a ∈ K, M.load a = 0) (priv : ∀ a ∈ K, M.IsPrivateTo a x)
    (single : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ d, M.IsDoubleVert d → d ∉ K →
      M.Y.Adj a d → ¬ M.Y.Adj b d)
    (no4 : ∀ w ∈ K, ∀ a b c d : M.Vert, [a,b,c,d].Nodup →
      (∀ v ∈ [a,b,c,d], M.IsDoubleVert v ∧ M.Y.Adj w v ∧ v ∉ K) →
      LinkedAt M x a b → LinkedAt M x b c → LinkedAt M x c d → False) :
    ∀ w ∈ K, 3 ≤ (M.centers.filter (M.Y.Adj w)).card ∨
      ∃ i, w ∈ C.oppositeDoubles i (G C P i) := by
  intro w hw
  by_cases req : ∃ i, w ∈ C.oppositeDoubles i (G C P i)
  · exact .inr req
  have h : MarkedGeometry.Frame P x w ℓ K :=
    ⟨s,link,priv,single,no4 w hw,hw,fun i m => req ⟨i,m⟩⟩
  exact .inl (aggregate (ℓ := ℓ) C w hw (link.2.2.1 w hw).1 (zero w hw) (priv w hw) link.1 h.layer)

theorem Short.clear_paid (s : Short P x) (W : Witnesses P) (hj : x ∉ C.setJ)
    (g : M.load x = 0) (n : (neighbors M x).card ≤ 4)
    (sys : ∀ ℓ, LayerRequestSystem C ℓ)
    (hd : ∀ ℓ, (sys ℓ).dDoubles = C.oppositeDoubles ℓ (G C P ℓ))
    (pay : (∑ z ∈ M.centers, price P z x) +
      ∑ ℓ, ownerCredit (seed P sys (reserveList P) W.sub (lists P)) ℓ x < 2) :
    ∀ i, (∀ z ∈ neighbors M x, (C.layerGraph i).Adj x z) → Clear C x i := by
  intro i all d dm xd ed r hr t ht rt
  by_contra miss
  obtain ⟨K,k⟩ := Concentrated.opposite_of_centers s.closed s.iso all
  have h : ClosedMarked.Frame P x i K := ⟨s,n,g,all,k⟩
  have nd : d ∉ K := fun l => SplitZero.diff (show i ≠ 1-i by fin_cases i <;> decide) ed
    ((k.2.1 _).mpr l)
  obtain ⟨_,priv,_⟩ := (marked_opposite_triangle_coverage C).2 x (1-i) K d r t
    (mem_filter.mpr ⟨mem_univ _,s.iso.1⟩) hj (.inr s.closed) s.three k dm nd xd rt miss
    hr.1 ht.1 hr.2 ht.2
  have e : Trial M x d r t := ⟨⟨(mem_filter.mp dm).2,xd⟩,hr.1,ht.1,hr.2,ht.2,rt,miss⟩
  obtain ⟨R,l⟩ := e.delete h.base
  obtain ⟨sub,unit,zero,le⟩ := h.residual e nd priv l
  have q := h.demand e nd l sub zero le
  have unloaded (a) (ha : a ∈ K) : M.load a = 0 := by
    have k := zero ⟨a,sub ha⟩ ha
    rw [l.q] at k
    dsimp only at k
    omega
  have four := h.no4 e l sub unit priv
  have each := s.marked_geometry k unloaded priv (h.single q) four
  exact pay.not_ge (h.price W sys hd priv q each)

end EarthMoon.OwnerAccounts
