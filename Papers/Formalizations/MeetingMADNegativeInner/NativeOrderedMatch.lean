import Formalizations.MeetingMADNegativeInner.FiniteIncreasingEnumeration
import Formalizations.MeetingMADNegativeInner.NativeSelectiveSpacing

/-! Actual order-preserving matches of two INTERNAL finite subsets of ω. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate IncreasingMatch_d / increasingMatch_m (R S F) in M using I :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(F,R,S) ∧
    ∀ i j x y, i ∈ j → entry_sat_l(i,x,F) → entry_sat_l(j,y,F) → x ∈ y⟫

variable {w R S : M.Domain}

theorem finite_subsets_increasing_match (hw : M.IsOmega w) (Rw : M.MemberSubset R w)
    (Sw : M.MemberSubset S w) (fin : Finite_d pairs w R) (eq : M.Equinumerous pairs R S) :
    ∃ F, IncreasingMatch_d pairs R S F := by
  obtain ⟨k,kw,size⟩ := finite_ordinal_rep Z hw fin
  obtain ⟨E,eb,ei⟩ := finite_subset_increasing_bijection Z hw kw Rw size
  obtain ⟨G,gb,gi⟩ := finite_subset_increasing_bijection Z hw kw Sw (size.trans zf pairs eq)
  obtain ⟨H,hb,hinv⟩ := ZF.exists_inverseBijectionWithPairs zf pairs eb
  obtain ⟨F,ff,law⟩ := ZF.exists_compositionFunction zf pairs hb.1.1 gb.1.1
  have heq : M.IsSetBijectionFromTo pairs F R S := by
    refine ⟨⟨ff,?_⟩,?_⟩
    · intro x y z xz yz
      obtain ⟨_,i,xi,iz⟩ := (law x z).mp xz
      obtain ⟨_,j,yj,jz⟩ := (law y z).mp yz
      have e := gb.1.2 i j z iz jz
      subst j
      exact hb.1.2 x y i xi yj
    · intro z zs
      obtain ⟨i,ik,iz⟩ := gb.2 z zs
      obtain ⟨x,xr,xi⟩ := hb.2 i ik
      exact ⟨x,xr,(law x z).mpr ⟨xr,i,xi,iz⟩⟩
  refine ⟨F,heq,fun x y z v xy xz yv => ?_⟩
  obtain ⟨_,i,xi,iz⟩ := (law x z).mp xz
  obtain ⟨_,j,yj,jv⟩ := (law y v).mp yv
  have ik := hb.1.1.output_mem_of_pairMember xi
  have jk := hb.1.1.output_mem_of_pairMember yj
  have ij : M.mem i j := by
    rcases (hw.members_areOrdinals kp k kw).compare_eq_l Z.1 ik jk with e | h | h
    · subst j
      exact (KP.mem_irrefl_d kp x (hb.1.2 x y i xi yj ▸ xy)).elim
    · exact h
    · have yx := ei j i y x h ((hinv y j).mp yj) ((hinv x i).mp xi)
      have oy := hw.members_areOrdinals kp y (Rw y (hb.1.1.input_mem_of_pairMember yj))
      exact (KP.mem_irrefl_d kp y (oy.transitive x xy y yx)).elim
  exact gi i j z v ij iz jv

/-- If a finite set of required slots has cardinal at most that of a
finite packet, choose the needed subset and an increasing bijection.
The resulting range is literal, and the choice is internal. -/
theorem finite_ordered_packet_match {m P : M.Domain} (hw : M.IsOmega w)
    (Rw : M.MemberSubset R w) (Pw : M.MemberSubset P w) (hm : M.mem m w)
    (size : M.Equinumerous pairs m P) (bound : M.CardinalLessOrEqual pairs R m) :
    ∃ T F, M.MemberSubset T P ∧ IncreasingMatch_d pairs R T F := by
  obtain ⟨k,kw,eq⟩ := finite_ordinal_rep Z hw (show Finite_d pairs w R from ⟨m,hm,bound⟩)
  have ksmall : M.CardinalLessOrEqual pairs k m := by
    obtain ⟨E,e⟩ := eq
    obtain ⟨F,f⟩ := bound
    exact ZF.exists_compositionInjection zf pairs e.1 f
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 kw hm with e | lt | gt
  · subst k
    obtain ⟨F,f⟩ := finite_subsets_increasing_match Z hw Rw Pw ⟨m,hm,bound⟩
      ((eq.symm zf pairs).trans zf pairs size)
    exact ⟨P,F,fun _ h => h,f⟩
  · have no : ¬ M.CardinalLessOrEqual pairs P k := by
      intro le
      obtain ⟨E,e⟩ := size
      obtain ⟨F,f⟩ := le
      exact ZF.finite_ordinal_not_le_l pairs zf hw m hm k lt (ZF.exists_compositionInjection zf pairs e.1 f)
    obtain ⟨T,TP,eq'⟩ := bl_ordinal_packet_l pairs zf (hw.isOrdinal kp) (hw.members_areOrdinals kp k kw) Pw no
    obtain ⟨F,f⟩ := finite_subsets_increasing_match Z hw Rw (fun x hx => Pw x (TP x hx))
      ⟨m,hm,bound⟩ ((eq.symm zf pairs).trans zf pairs eq')
    exact ⟨T,F,TP,f⟩
  · exact (ZF.finite_ordinal_not_le_l pairs zf hw k kw m gt ksmall).elim

end Formalizations.MeetingMADNegativeInner
