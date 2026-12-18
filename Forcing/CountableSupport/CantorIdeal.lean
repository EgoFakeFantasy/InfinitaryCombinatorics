import CantorUnion
import ClassicalIteration

/-! The internal null σ-ideal, its properness and the geometric limsup theorem in object ZFC. -/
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

theoremₛ countable (hw : M.IsOmega w) (power : pow P w)
    (sub : M.MemberSubset X P) (size : card X w) : Null_d pairs w P X := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,fn,read := ⟪x ∈ X ↦ A ∈ Q | ∀ y, y ∈ A ↔ y = x⟫ using pairs
  case total =>
    intro x _
    obtainₛ A,h := ⟪{x,x}⟫
    exact ⟨A,fun y => (h y).trans ⟨fun e => e.elim id id,Or.inl⟩⟩
  case unique =>
    intro x _ A B a b
    exact Z.1.eq_of_same_members _ _ fun y => (a y).trans (b y).symm
  case bound =>
    intro x A hx a
    exact (pq A).mpr (fun y hy => ((a y).mp hy).symm ▸ sub x hx)
  obtainₛ I,ran := ⟪ranₛ(f)⟫
  have ix : card I X := by
    refine ZFC.surjection_bound_l pairs Z ⟨fn.1,fn.2.1,?_⟩ ?_
    · intro x hx
      obtain_dep ⟨A,_,xa⟩ := fn.2.2 x hx
      exact ⟨A,(ran A).mpr ⟨x,xa⟩,xa⟩
    intro A ha
    obtain_dep ⟨x,xa⟩ := (ran A).mp ha
    exact ⟨x,fn.input_mem_of_pairMember xa,xa⟩
  apply countable_union Z hw power (trans Z ix size)
  · intro A ha
    obtain_dep ⟨x,xa⟩ := (ran A).mp ha
    obtain ⟨hx,h⟩ := (read x A).mp xa
    exact singleton Z hw power (sub x hx) (fun y hy => (h y).mp hy)
  intro x hx
  obtain_dep ⟨A,_,xa⟩ := fn.2.2 x hx
  exact ⟨A,(ran A).mpr ⟨x,xa⟩,(((read x A).mp xa).2 x).mpr rfl⟩

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Ideal_d / ideal_m (w P I) in M using J :=
  ⟪∀ X, X ∈ I ↔ null_sat_l(w,P,X)⟫

set_predicate Laws_d / laws_m () bound in M using J :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    ∃ I, Ideal_d(w,P,I) ∧ P ∉ I ∧
      (∀ X, X ⊆ P → Formula.satisfies_cardinalLessOrEqual_iff(X,w) → X ∈ I) ∧
      (∀ X ∈ I, ∀ Y, Y ⊆ X → Y ∈ I) ∧
      (∀ F, F ⊆ I → Formula.satisfies_cardinalLessOrEqual_iff(F,w) →
        ∀ U, Formula.satisfies_isUnion_iff(U,F) → U ∈ I) ∧
      (∀ F, (∀ i ∈ w, ∀ U V, entry_sat_l(i,U,F) → entry_sat_l(i,V,F) →
        Formula.satisfies_extensionalEq_iff_eq(U,V)) →
        (∀ i ∈ w, ∀ U, entry_sat_l(i,U,F) → open_sat_l(w,P,U) ∧
          ∀ j ∈ w, Formula.satisfies_isSuccessor_iff(j,i) → light_sat_l(w,P,j,U)) →
        ∀ X, X ⊆ P → (∀ x ∈ X, ∀ k ∈ w, tail_sat_l(w,F,k,x)) → X ∈ I)⟫
end

noncomputable def laws : Sentence := ⟨laws_m,laws_m_freeClosed⟩

theoremₛ ideal (w P : M.Domain) : ∃ I, Ideal_d pairs w P I := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ I,cut := ⟪X ∈ Q | null_sat_l(w,P,X)⟫ using pairs
  exact ⟨I,fun X => (cut X).trans ⟨And.right,fun h => ⟨(pq X).mpr h.1,h⟩⟩⟩

theoremₛ realizes : Laws_d pairs := by
  intro w P hw power
  obtain_dep ⟨I,read⟩ := ideal Z w P
  refine ⟨I,read,fun h => proper Z hw power ((read P).mp h),
    fun X sub size => (read X).mpr (countable Z hw power sub size),
    fun X hx Y sub => (read Y).mpr (null_sub Z ((read X).mp hx) sub),?_,?_⟩
  · intro F sub size U un
    exact (read U).mpr (countable_union Z hw power size (fun X hx => (read X).mp (sub X hx))
      (fun x => (un x).mp))
  intro F unique pay X sub hits
  exact (read X).mpr (limsup_null Z hw power (F := F)
    ⟨fun i U V hi => unique i hi U V,fun i U hi iu => (pay i hi U iu).1,
      fun i j U hi s hj iu => (pay i hi U iu).2 j hj s⟩ sub hits)

theoremₛ derives_laws : Derives ZFC laws := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (laws_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (realizes z)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
