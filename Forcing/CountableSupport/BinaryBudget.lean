import SlalomSentence
import BinaryProper

/-! A budget for the next protected level of a binary perfect tree. The thresholds are chosen internally and need not increase. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable {X H J N L K : M.Domain}

variable {D V W Y E C G d l f h z w c o Z₀ P F U g : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Level_d / level_m (p m L) in M using I :=
  ⟪∀ x ∈ L, x ∈ p ∧ Formula.satisfies_isSequenceOfLength_iff(x,m)⟫

/-- The capacity for the next front depends just on the current
height, even though the next height is not known beforehand. -/
set_predicate Thin_d / thin_m (B p n m) in M using I :=
  ⟪∀ Y P k, (∀ s, Formula.satisfies_isFunctionFromTo_iff(s,n,B) → s ∈ Y) →
    Formula.satisfies_isCartesianProduct_iff(P,Y,B) →
    Formula.satisfies_isOrdinal_iff(k) → Formula.satisfies_cardinalLessOrEqual_iff(P,k) →
    ∀ L, Level_d(p,m,L) → Formula.satisfies_cardinalLessOrEqual_iff(L,k)⟫

set_predicate Prepared_d / prepared_m (ω B p n m) in M using I :=
  ⟪raise_sat_l(ω,B,p,n,m) ∧ Thin_d(B,p,n,m)⟫

set_predicate Threshold_d / threshold_m (ω B h n d) in M using I :=
  ⟪n ⊆ d ∧ ∃ Y P, (∀ s, Formula.satisfies_isFunctionFromTo_iff(s,n,B) → s ∈ Y) ∧
    Formula.satisfies_isCartesianProduct_iff(P,Y,B) ∧
    ∀ i ∈ ω, i ∉ d → ∀ k, entry_sat_l(i,k,h) → Formula.satisfies_cardinalLessOrEqual_iff(P,k)⟫
end

theoremₛ thresholds (hw : M.IsOmega ω) (two : Two_d M B) (width : Narrow.Budget_d pairs ω h) :
    ∃ F, M.IsSetFunctionFromTo pairs F ω ω ∧ ∀ n d, Entry_d M n d F → Threshold_d pairs ω B h n d := by
  let ρ := (((Definable.nilEnv ω).push ω).push B).push h
  let φ : BinarySchema 3 := {
    code := closedₛ threshold_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n d : φ.denote ρ n d ↔ Threshold_d pairs ω B h n d :=
    readₛ threshold_sat_l pairs Z.1 ((ρ.push n).push d)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := ω) (Y := ω) (by
    intro n hn
    obtainₛ Y,space := ⟪n ⟶ B⟫ using pairs
    obtainₛ P,prod := ⟪Y × B⟫ using pairs
    have hb := two_nat Z hw two
    have fin : Finite_d pairs ω B := ⟨B,hb,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
    obtain_dep ⟨m,hm,e,inj⟩ := ZF.finite_product_l pairs zf hw
      (Narrow.finite_words Z hw hn hb space) fin prod
    obtain_dep ⟨l,hl,late⟩ := width.2 m hm
    obtain_dep ⟨d,hd,nd,ld⟩ := above_two Z hw hn hl
    have ord := hw.isOrdinal kp
    refine ⟨d,hd,(rel n d).mpr ⟨(ord.mem hd).transitive.memberSubset nd,Y,P,
      fun s => (space s).mpr,prod,?_⟩⟩
    intro i hi id k ik
    obtain_dep ⟨r,hr,ir,mr⟩ := late i hi (fun il => id ((ord.mem hd).transitive l ld i il))
    obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zf pairs ((ord.mem hr).transitive.memberSubset mr)
    exact width.1.1.1.2 i r k ir ik ▸ ZF.exists_compositionInjection zf pairs inj hf)
  exact ⟨F,fn,fun n d nd => (rel n d).mp (law n d nd)⟩

theoremₛ affordable (hw : M.IsOmega ω) (width : Narrow.Budget_d pairs ω h)
    (thin : Thin_d pairs B p n m) (budget : Threshold_d pairs ω B h n d)
    (ik : Entry_d M i k h) (late : ¬ M.mem i d) (level : Level_d pairs p m L) :
    M.CardinalLessOrEqual pairs L k := by
  obtain_dep ⟨_,Y,P,words,prod,cap⟩ := budget
  exact thin Y P k words prod ((hw.isOrdinal kp).mem (width.1.1.output_mem_of_pairMember ik))
    (cap i (width.1.1.input_mem_of_pairMember ik) late k ik) L level

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
