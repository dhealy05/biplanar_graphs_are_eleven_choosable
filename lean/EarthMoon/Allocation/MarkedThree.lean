import EarthMoon.Allocation.FourZero
import EarthMoon.Allocation.FourPathPrices

/-!
# Direct offers at an unloaded concentrated three-center owner

A center below a half offer has at most one common double. It therefore
flanks a second center. The two runs separating this pair from the third
center each have at least two doubles, forcing the second center to pay
at least two thirds.
-/

namespace EarthMoon.OwnerAccounts
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {M : LoadedMinFailure D}
  {C : TwoLayerCompletion M} {P : PreliminaryClassification C}
  {x y z a b c d r u v w t : M.Vert} {i : Fin 2}

namespace FourZero
open SplitZero (ctr cmem dmem third flip ne_center)

private lemma count (s : Short P x) (h : IsConcentratedClosedTriple C x i) (g : M.load x = 0) :
    (Dbl C x i).card = 5 := by
  obtain ⟨K,k⟩ := Concentrated.opposite h s.iso
  have oth : Dbl C x (1-i) = K := by
    ext w
    rw [← k.2.1,mem_filter]
    exact ⟨And.right,fun e => ⟨mem_filter.mpr ⟨mem_univ _,(k.2.2.1 w ((k.2.1 w).mp e)).1⟩,e⟩⟩
  have n : (Dbl C x i).card + (Dbl C x (1-i)).card = (M.doubles.filter (M.Y.Adj x)).card := by
    have e := SplitZero.split_count C x M.doubles
    fin_cases i
    · exact e
    · exact (Nat.add_comm _ _).trans e
  rw [oth,k.1] at n
  have l := PoorPairs.double_count s.iso
  have := h.2.1
  omega

private lemma Three.sharing (h : Three P x i z t v)
    (cheapz : z ∈ cheap P x) (n : (Dbl C x i).card = 5) :
    2/3 ≤ price P t x ∧ 1/2 ≤ price P v x := by
  obtain ⟨a,at',fa⟩ := h.base.next h.ft
  obtain ⟨b,bz,fb⟩ := h.base.next (flip.mp h.ft)
  obtain ⟨A,subA,ca,ea,ha,sa,ra⟩ := h.trace fa at'
  obtain ⟨B,subB,cb,eb,hb,sb,rb⟩ := h.rev.trace fb bz
  have l := h.cover fa at' fb bz ha hb sa sb
  have na : a ≠ v := fun e => by rw [ea e,card_empty] at l; omega
  have nb : b ≠ v := fun e => by rw [eb e,card_empty] at l; omega
  have ia := subA (ha.resolve_left na)
  have ib := subB (hb.resolve_left nb)
  have da := dmem ia
  have db := dmem ib
  have ab : a ≠ b := by
    rintro rfl
    apply h.avoid fa at' (singleton_subset_iff.mpr ia) (mem_singleton_self _)
    intro d hd w hw
    rw [mem_singleton.mp hd] at hw
    exact (third (flip.mp fa) (flip.mp fb) (flank_info h.ft).1.ne hw).imp_right Or.inl
  constructor
  · by_contra! less
    have miss := (h.towards cheapz (cmem h.ht) h.ft da db fa fb ab less).2
    have e := ra (by omega)
    have single := e.spread (· = a) (fun d _ w hw dw da' => by
      subst d
      exact (miss _ (e.sub _ hw) dw).elim) ⟨a,ha.resolve_left na,rfl⟩
    have upper : A.card ≤ 1 := card_le_one.mpr fun y hy z hz =>
      (single _ hy).trans (single _ hz).symm
    omega
  by_contra! less
  obtain ⟨w,hw,fw⟩ := h.center_flank (mem_filter.mpr ⟨cmem h.hv,less⟩)
  have iw : w ∈ ctr C x i :=
    mem_filter.mpr ⟨(mem_filter.mp hw).1,(Five.flank_layer (mem_filter.mp h.hv).2 fw).1⟩
  rcases h.all _ iw with rfl|rfl|rfl
  · exact (third h.ft fa (ne_center da (cmem h.ht)) (flip.mp fw)).elim h.vt (ne_center da (cmem h.hv))
  · exact (third (flip.mp h.ft) fb (ne_center db (cmem h.hz)) (flip.mp fw)).elim
      h.vz (ne_center db (cmem h.hv))
  exact (flank_info fw).1.ne rfl

end FourZero

lemma Short.marked_three (s : Short P x) (h : IsConcentratedClosedTriple C x i)
    (g : M.load x = 0) : 3/2 ≤ ∑ z ∈ neighbors M x, price P z x := by
  have n : (neighbors M x).card = 3 := h.2.1
  by_cases half : ∀ z ∈ neighbors M x, 1/2 ≤ price P z x
  · have l := sum_le_sum half
    rw [sum_const,nsmul_eq_mul,n] at l
    norm_num at l
    linarith only [l]
  push Not at half
  obtain ⟨z,hz,less⟩ := half
  have le : (neighbors M x).card ≤ 4 := by omega
  have e : FourZero.Basic P x := ⟨s,le,g,s.no4 le g⟩
  have cheapz : z ∈ cheap P x := mem_filter.mpr ⟨hz,less⟩
  obtain ⟨t,ht,ft⟩ := e.center_flank cheapz
  have zt := (flank_info ft).1.ne
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (neighbors M x \ {z,t}).card by
    have k := le_card_sdiff ({z,t} : Finset _) (neighbors M x)
    rw [card_pair zt] at k
    omega)
  obtain ⟨hv,ne⟩ := mem_sdiff.mp hv
  simp only [mem_insert,mem_singleton,not_or] at ne
  have eq : ({v,z,t} : Finset _) = neighbors M x := eq_of_subset_of_card_le
    (by simp [insert_subset_iff,hv,hz,ht]) (by simp [n,ne.1,ne.2,zt])
  have inside {u} (hu : u ∈ neighbors M x) : u ∈ SplitZero.ctr C x i :=
    mem_filter.mpr ⟨(mem_filter.mp hu).1,h.2.2 u hu⟩
  have k : FourZero.Three P x i z t v := ⟨e,inside hz,inside ht,inside hv,ne.1,ne.2,ft,fun w hw => by
    have : w ∈ neighbors M x := SplitZero.cmem hw
    rw [← eq,mem_insert,mem_insert,mem_singleton] at this
    tauto⟩
  obtain ⟨tpay,vpay⟩ := k.sharing cheapz (FourZero.count s h g)
  rw [← eq,sum_insert (by simp [ne.1,ne.2]),sum_pair zt]
  linarith only [s.third hz,tpay,vpay]

end EarthMoon.OwnerAccounts
