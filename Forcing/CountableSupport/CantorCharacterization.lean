import CantorLocal

/-! Object ZFC characterizes null sets by clopen limsup tests. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

theoremₛ characterization (hw : M.IsOmega w) (power : pow P w)
    (ff : M.IsSetFunctionFromTo pairs f w w) (large : ∀ i k, ent i k f → M.mem i k) :
    Null_d pairs w P X ↔ ∃ F, Test_d pairs w P f F ∧ Infinitely_d M w F X := by
  refine ⟨fun h => tests Z hw power h ff,?_⟩
  rintro ⟨F,t,h⟩
  refine test_null Z hw power ff large t ?_ h
  intro x hx
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨i,_,_,U,iu,xu⟩ := h x hx o ho
  exact (t.2 i U iu).1.1 x xu

variable (J : kpair_convention_l.Interpretation M) in
set_predicate ClopenTests_d / clopenTests_m () bound in M using J :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    (∃ B, book_sat_l(w,P,B) ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,w)) ∧
    (∀ X, null_sat_l(w,P,X) → ∀ f, Formula.satisfies_isFunctionFromTo_iff(f,w,w) →
      ∃ F, test_sat_l(w,P,f,F) ∧ infinitely_sat_l(w,F,X)) ∧
    ∀ f, Formula.satisfies_isFunctionFromTo_iff(f,w,w) → (∀ i k, entry_sat_l(i,k,f) → i ∈ k) →
      ∀ X, null_sat_l(w,P,X) ↔ ∃ F, test_sat_l(w,P,f,F) ∧ infinitely_sat_l(w,F,X)⟫

noncomputable def clopenTests : Sentence := ⟨clopenTests_m,clopenTests_m_freeClosed⟩

theoremₛ realizes_tests : ClopenTests_d pairs := by
  intro w P hw power
  obtain_dep ⟨B,d⟩ := book Z w P
  exact ⟨⟨B,d,countable_book Z hw power d⟩,fun X small f ff => tests Z hw power small ff,
    fun f ff large X => characterization Z hw power ff large⟩

theoremₛ derives_clopenTests : Derives ZFC clopenTests := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (clopenTests_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (realizes_tests z)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
