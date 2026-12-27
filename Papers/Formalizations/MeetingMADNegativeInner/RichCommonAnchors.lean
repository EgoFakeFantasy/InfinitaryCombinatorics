import Formalizations.MeetingMADNegativeInner.RichMaskRank
import Formalizations.MeetingMADNegativeInner.NativeSelectiveSpacing
import YesMetaZFC.SetTheory.Filter.FiniteBase
import YesMetaZFC.SetTheory.Card.FiniteImage

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate PrefixMeet_d / prefixMeet_m (F n I) in M :=
  ⟪∀ i ∈ n, ∀ V, entry_sat_l(i,V,F) → I ⊆ V⟫

/-- A single actual U-member almost contained in every element of a
model-countable family of U-members. -/
theoremₛ selective_family_pseudo {w A U F : M.Domain}
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (fn : M.IsSetFunctionFromTo pairs F w U) :
    ∃ H, M.mem H U ∧ ∀ i V, Entry_d M i V F → TailSub_d M w H V := by
  have uf := sel.free.ultra
  let ρ := (Definable.nilEnv F).push F
  let φ : BinarySchema 1 := {code := closedₛ prefixMeet_m (.bound 2) (.bound 1) .newest}
  have read n I : φ.denote ρ n I ↔ PrefixMeet_d M F n I :=
    readₛ prefixMeet_sat_l M Z.1 ((ρ.push n).push I) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,gf,gLaw⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := U) (by
    intro n hn
    obtainₛ L,lf,edge := ⟪i ∈ n ↦ V ∈ U | entry_sat_l(i,V,F)⟫ using pairs
    case total =>
      intro i hi
      obtain_dep ⟨V,VU,iv⟩ := fn.2.2 i ((hw.isOrdinal kp).transitive n hn i hi)
      exact ⟨V,iv⟩
    case unique => exact fun i _ V V' h h' => fn.1.2 i V V' h h'
    case bound => exact fun i V _ h => fn.output_mem_of_pairMember h
    obtain_dep ⟨E,ran⟩ := ZF.exists_range_of_setFunction zf pairs lf.1 lf.2.1
    have le : M.IsSetFunctionFromTo pairs L n E := ⟨lf.1,lf.2.1,fun i hi => by
      obtain_dep ⟨V,_,iv⟩ := lf.2.2 i hi
      exact ⟨V,(ran V).mpr ⟨i,iv⟩,iv⟩⟩
    have sur : M.IsSetSurjectiveOnto pairs L n E := fun V hv => by
      obtain_dep ⟨i,iv⟩ := (ran V).mp hv
      exact ⟨i,lf.input_mem_of_pairMember iv,iv⟩
    have nf : Finite_d pairs w n := ⟨n,hn,CantorMass.inc Z (fun _ h => h)⟩
    have ef := ZF.finite_image_l pairs zf hw nf le sur
    have eU : M.MemberSubset E U := fun V hv => ((ran V).mp hv).elim
      (fun i iv => lf.output_mem_of_pairMember iv)
    obtain_dep ⟨I,meet⟩ := FilterZF.fi_meet_l zf w E
    have iU := FilterZF.fi_filter_finite_meet_l pairs zf hw uf.1 ef eU meet
    refine ⟨I,iU,(read n I).mpr ?_⟩
    intro i hi V iv x hx
    exact ((meet x).mp hx).2 V ((ran V).mpr ⟨i,(edge i V).mpr ⟨hi,iv⟩⟩))
  obtain_dep ⟨H,hU,diag⟩ := selective_diagonal Z hw uf sel.free.infinite sel.ramsey gf
  refine ⟨H,hU,?_⟩
  intro i V iv
  obtain_dep ⟨x,xH,ix⟩ := free_member_cofinal Z hw uf sel.free.infinite hU (fn.input_mem_of_pairMember iv)
  obtain_dep ⟨I,_,xi⟩ := gf.2.2 x (uf.1.1 H hU x xH)
  exact ⟨x,uf.1.1 H hU x xH,fun y hy xy =>
    (read x I).mp (gLaw x I xi) i ix V iv y (diag x xH y hy xy I xi)⟩

/-- Countably many native homogeneous carriers share one ground-model actor
with infinitely many common-tail anchor points and a selective set
outside it, with eventual gaps of every internal finite size. -/
theoremₛ selective_shared_anchor_actor {w A U F : M.Domain}
    (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (fam : MadFamily_d pairs w A)
    (fn : M.IsSetFunctionFromTo pairs F w U) :
    ∃ H a C J, M.mem H U ∧ M.mem a A ∧ InfiniteReal_d M w C ∧ M.mem J U ∧
      (∀ x, M.mem x C ↔ M.mem x H ∧ M.mem x a) ∧
      (∀ x, M.mem x J → M.mem x H ∧ ¬ M.mem x a) ∧
      (∀ i V, Entry_d M i V F → TailSub_d M w H V) ∧
      ∀ m, M.mem m w → ∀ lo, M.mem lo w → ∃ c, M.mem c w ∧
        (∀ x, M.mem x J → M.mem c x → GapRoom_d pairs C m lo x) ∧
        (∀ x y, M.mem x J → M.mem y J → M.mem c x → M.mem x y → GapRoom_d pairs C m x y) := by
  have uf := sel.free.ultra
  obtain_dep ⟨H,HU,tail⟩ := selective_family_pseudo Z hw sel fn
  have infH : InfiniteReal_d M w H := ⟨uf.1.1 H HU,fun i hi =>
    free_member_cofinal Z hw uf sel.free.infinite HU hi⟩
  obtain_dep ⟨a,aA,hit⟩ := fam.2.2.2 H infH
  obtainₛ C,cLaw := ⟪x ∈ H | x ∈ a⟫
  have infC : InfiniteReal_d M w C := ⟨fun x hx => infH.1 x ((cLaw x).mp hx).1,fun i hi => by
    obtain_dep ⟨x,xH,xa,ix⟩ := hit i hi
    exact ⟨x,(cLaw x).mpr ⟨xH,xa⟩,ix⟩⟩
  obtain_dep ⟨B,BU,bLaw⟩ := sel.avoids a aA
  obtain_dep ⟨V,VU,vH,vB⟩ := uf.1.2.2.2 H B HU BU
  obtainₛ Y,yLaw := ⟪x ∈ H | x ∉ C⟫
  have vy : M.MemberSubset V Y := fun x hx => (yLaw x).mpr ⟨vH x hx,
    fun xc => ((bLaw x).mp (vB x hx)).2 ((cLaw x).mp xc).2⟩
  have YU : M.mem Y U := uf.1.2.2.1 V Y VU vy
    (fun x hx => infH.1 x ((yLaw x).mp hx).1)
  obtain_dep ⟨J,JU,_,jLaw,spacing⟩ := native_selective_spacing Z hw sel YU yLaw infC
  exact ⟨H,a,C,J,HU,aA,infC,JU,cLaw,
    fun x hx => ⟨(jLaw x hx).1,fun xa => (jLaw x hx).2 ((cLaw x).mpr ⟨(jLaw x hx).1,xa⟩)⟩,
    tail,spacing⟩

#print axioms selective_family_pseudo
#print axioms selective_shared_anchor_actor
end Formalizations.MeetingMADNegativeInner
