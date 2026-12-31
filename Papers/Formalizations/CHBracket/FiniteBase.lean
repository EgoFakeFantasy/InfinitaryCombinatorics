import Formalizations.CHBracket.TransitiveRestriction
import Formalizations.CHBracket.CertificateInstances

/-!
# The seven fixed axioms and the two schemes in one formula

The fixed conjuncts are the original YesMetaZFC sentences, with all
quantifiers relativized to the same transitive set.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

namespace Inside

def both (s t : Sentence) : Sentence :=
  ⟨.conj s.formula t.formula,by
    simp only [Definitional.Formula.FreeClosed]
    exact ⟨s.freeClosed,t.freeClosed⟩⟩

def fixed : Sentence :=
  both Axioms.extensionality (both Axioms.emptySet (both Axioms.pairing
    (both Axioms.union (both Axioms.infinity (both Axioms.foundation Axioms.choice)))))

theorem both_iff (M : Structure.{1}) (s t : Sentence) : M.SatisfiesSentence (both s t) ↔
    M.SatisfiesSentence s ∧ M.SatisfiesSentence t := by
  rw [Object.at_env _ M.nonempty.some,Object.at_env s M.nonempty.some,
    Object.at_env t M.nonempty.some]
  exact Formula.satisfies_conj_iff _ _ _

def Live (M : Structure.{1}) (U : M.Domain) :=
  M.TransitiveSet U ∧ ∃ p : ∃ x, M.mem x U, (part M U p).SatisfiesSentence fixed

def live_m {d : ℕ} (U : Term d) : Formula 1 d :=
  .conj (Formula.isTransitive U) (.conj (Formula.existsMem U .truth) (relative fixed U))

@[simp] theorem live_m_freeClosed {d : ℕ} (U : Term d) (c : U.freeSupport = []) :
    (live_m U).FreeClosed := by
  simp only [live_m,Definitional.Formula.FreeClosed]
  exact ⟨Formula.isTransitive_freeClosed _ c,(Formula.existsMem_freeClosed _ _).mpr
    ⟨c,by simp [Definitional.Formula.FreeClosed]⟩,closed _ _ c⟩

theorem live_sat_l (M : Structure.{1}) {d : ℕ} (ρ : Env M d) (U : Term d) :
    Formula.satisfies ρ (live_m U) ↔ Live M (U.eval ρ) := by
  simp only [live_m,Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,
    Formula.satisfies_existsMem_iff,Formula.satisfies_truth_iff,and_true,Live]
  refine and_congr_right fun t => ⟨?_,?_⟩
  · rintro ⟨p,h⟩
    exact ⟨p,(sentence t fixed ρ U rfl p).mp h⟩
  rintro ⟨p,h⟩
  exact ⟨p,(sentence t fixed ρ U rfl p).mpr h⟩

end Inside

open Inside
section
variable (M : Structure.{1})

set_predicate Model_d / model_m (U) in M :=
  ⟪live_sat_l(U) ∧ (∀ x ∈ U, ∀ y ∈ U, ∃ z ∈ U, kpair_sat_l(z,x,y)) ∧ schemes_sat_l(U)⟫

end

theorem Certificate.models {S : Structure.{1}} (C : Certificate S) (s : C.M.SatisfiesSentence fixed) :
    C.M.Models Minus := by
  simp only [fixed,both_iff] at s
  obtain ⟨a,b,c,d,e,f,g⟩ := s
  refine ⟨C.ext,fun t h => ?_⟩
  cases h with
  | extensionality => exact a
  | emptySet => exact b
  | pairing => exact c
  | union => exact d
  | infinity => exact e
  | foundation => exact f
  | choice => exact g
  | separation p => exact C.separates p
  | collection p => exact C.collects p

theorem models_minus {S : Structure.{1}} (e : Extensional S)
    {U : S.Domain} (m : Model_d S U) (p : ∃ x, S.mem x U) :
    (Inside.part S U p).Models Minus := by
  obtain ⟨⟨t,_,b⟩,pairs,F,D,u,a,o,r⟩ := m
  let C : Certificate S := ⟨e,U,t,p,pairs,F,D,u,a,o,r⟩
  exact C.models b

theorem world_of_model {U : Z} (m : Model_d sets U) : ∃ W : World, W.U = U := by
  have p := m.1.2.choose
  have tr : U.IsTransitive := fun y h _ k => m.1.1 y h _ k
  have i : Nonempty ↥U := ⟨⟨_,p.choose_spec⟩⟩
  exact ⟨⟨U,tr,i,models_minus sets_ext m p⟩,rfl⟩

theorem world_fixed (W : World) : W.M.SatisfiesSentence fixed := by
  simp only [fixed,both_iff]
  exact ⟨W.theory.2 _ .extensionality,W.theory.2 _ .emptySet,W.theory.2 _ .pairing,
    W.theory.2 _ .union,W.theory.2 _ .infinity,W.theory.2 _ .foundation,W.theory.2 _ .choice⟩

end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
