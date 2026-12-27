import Formalizations.MeetingMADNegativeInner.NativeDyadicTail

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- One fixed first component embeds the remaining factor into an
actual Cartesian product. -/
theoremₛ fixed_left_product_le {A B H a : M.Domain}
    (ha : M.mem a A) (prod : M.IsCartesianProduct pairs H A B) :
    M.CardinalLessOrEqual pairs B H := by
  obtainₛ f,fn,edge := ⟪x ∈ B ↦ y ∈ H | kpair_sat_l(y,a,x)⟫ using pairs
  case total => exact fun x _ => (pairs).total a x
  case unique => exact fun _ _ _ _ => kpair_unique_l M Z.1
  case bound =>
    intro x y hx hy
    exact (prod y).mpr ⟨a,ha,x,hx,hy⟩
  exact ⟨f,fn,fun x y v xv yv =>
    (kpair_injective_l M ((edge x v).mp xv).2 ((edge y v).mp yv).2).2⟩

/-- The j-th first-one slice is a copy of arbitrary subsets of the
remaining bit positions after successor j. -/
theoremₛ tail_power_to_slice {w n j s T Pt P Slice : M.Domain}
    (_hw : M.IsOmega w) (_hn : M.mem n w) (hj : M.mem j n)
    (hs : M.SuccessorOf s j)
    (tail : ∀ x, M.mem x T ↔ M.mem x n ∧ ¬ M.mem x s)
    (pt : M.IsPowerSetOf Pt T) (pn : M.IsPowerSetOf P n)
    (slice : ∀ B, M.mem B Slice ↔ M.mem B P ∧ M.mem j B ∧
      ∀ i, M.mem i B → ¬ M.mem i j) :
    M.CardinalLessOrEqual pairs Pt Slice := by
  obtainₛ g,fg,edge := ⟪C ∈ Pt ↦ B ∈ Slice |
    ∀ x, x ∈ B ↔ x ∈ C ∨ x = j⟫ using pairs
  case total =>
    intro C hC
    obtainₛ B,un := ⟪C ∪ {j}⟫
    exact ⟨B,un⟩
  case unique =>
    intro C _ B B' h h'
    exact Z.1.eq_of_same_members B B' (fun x => (h x).trans (h' x).symm)
  case bound =>
    intro C B hC un
    have cT := (pt C).mp hC
    have cN : M.MemberSubset C n := fun x hx => ((tail x).mp (cT x hx)).1
    refine (slice B).mpr ⟨(pn B).mpr (fun x hx =>
      ((un x).mp hx).elim (cN x) (fun e => e.symm ▸ hj)),(un j).mpr (.inr rfl),?_⟩
    intro i hi ij
    rcases (un i).mp hi with h | e
    · exact ((tail i).mp (cT i h)).2 ((hs i).mpr (.inl ij))
    · exact KP.mem_irrefl_d kp j (e ▸ ij)
  refine ⟨g,fg,?_⟩
  intro C C' B cb c'b
  have h := ((edge C B).mp cb).2
  have h' := ((edge C' B).mp c'b).2
  have ct := (pt C).mp (fg.input_mem_of_pairMember cb)
  have c't := (pt C').mp (fg.input_mem_of_pairMember c'b)
  have nj : ¬ M.mem j C := fun hjc => ((tail j).mp (ct j hjc)).2 hs.predecessor_mem
  have nj' : ¬ M.mem j C' := fun hjc => ((tail j).mp (c't j hjc)).2 hs.predecessor_mem
  apply Z.1.eq_of_same_members C C'
  intro x
  constructor
  · intro hx
    exact ((h' x).mp ((h x).mpr (.inl hx))).resolve_right (fun e => nj (e ▸ hx))
  · intro hx
    exact ((h x).mp ((h' x).mpr (.inl hx))).resolve_right (fun e => nj' (e ▸ hx))

/-- Any actual finite mass of normalized size at most 2^(-succ j)
injects into the j-th first-one slice of the common denominator. -/
theoremₛ small_mass_into_first_slice {w n j s P J R H Slice : M.Domain}
    (hw : M.IsOmega w) (hn : M.mem n w) (hj : M.mem j n)
    (hs : M.SuccessorOf s j) (pn : M.IsPowerSetOf P n) (pj : M.IsPowerSetOf J s)
    (prod : M.IsCartesianProduct pairs H J R) (small : M.CardinalLessOrEqual pairs H P)
    (slice : ∀ B, M.mem B Slice ↔ M.mem B P ∧ M.mem j B ∧
      ∀ i, M.mem i B → ¬ M.mem i j) :
    M.CardinalLessOrEqual pairs R Slice := by
  let o := hw.isOrdinal kp
  have sub : M.MemberSubset s n := fun x hx => ((hs x).mp hx).elim
    ((o.mem hn).transitive j hj x) (fun eq => Z.1.eq_of_same_members x j eq ▸ hj)
  have jw := o.transitive n hn j hj
  obtain_dep ⟨t,ht,htw⟩ := hw.1.2 j jw
  have sw : M.mem s w := Structure.SuccessorOf.eq Z.1 hs ht ▸ htw
  obtainₛ T,tail := ⟪x ∈ n | x ∉ s⟫
  obtain_dep ⟨Pt,pt⟩ := ZF.exists_powerSet zf T
  obtain_dep ⟨W,prodW⟩ := ZF.exists_cartesianProduct zf pairs J Pt
  obtain_dep ⟨V,prodV⟩ := ZF.exists_cartesianProduct zf pairs J Slice
  have pW := power_split_injection Z sub tail pj pn pt prodW
  have ptS := tail_power_to_slice Z hw hn hj hs tail pt pn slice
  have WV := CantorMass.product Z prodW prodV (CantorMass.refl Z J) ptS
  have HV := CantorMass.trans Z small (CantorMass.trans Z pW WV)
  obtainₛ e,empty := ⟪∅[M]⟫
  have eJ : M.mem e J := (pj e).mpr (fun x hx => (empty x hx).elim)
  have rP := CantorMass.trans Z (fixed_left_product_le Z eJ prod) small
  have finP := ZF.finite_power_l zf pairs hw (show Finite_d pairs w n from ⟨n,hn,CantorMass.refl Z n⟩) pn
  obtain_dep ⟨m,hm,pM⟩ := finP
  have finR : Finite_d pairs w R := ⟨m,hm,CantorMass.trans Z rP pM⟩
  have finJ := ZF.finite_power_l zf pairs hw (show Finite_d pairs w s from ⟨s,sw,CantorMass.refl Z s⟩) pj
  exact CantorMass.divide Z hw finR finJ eJ prod prodV HV

end Formalizations.MeetingMADNegativeInner

