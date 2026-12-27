import Formalizations.CHBracket.ForcingAgreement

/-!
# A first-order assertion that a poset forces a specified sentence

A witness consists of a nonempty carrier, a condition order on it, and
a proof that every condition forces the given sentence. No extra predicate
or symbol is added to the language.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{1}} {B R p : M.Domain} {g : M.Domain → Prop}


section
variable (t : Sentence)

set_predicate Witness_d / witnessOrder_m (B R) in M :=
  ⟪(∃ p, p ∈ B) ∧ cond_order_sat_l(B,R,B) ∧
    (∀ p ∈ B, closedForce_sat_l[t] (B,R,p))⟫

set_predicate Forceable_d / forceable_m () bound in M :=
  ⟪∃ B R, witnessOrder_sat_l[t] (B,R)⟫

def forceable : Sentence := ⟨forceable_m t,forceable_m_freeClosed t⟩

theorem forceable_iff (e : Extensional M) :
    M.SatisfiesSentence (forceable t) ↔ Forceable_d (M := M) t := by
  rw [Object.at_env _ M.nonempty.some]
  exact forceable_sat_l t e _

end

theorem Witness_d.all_generics {t : Sentence} (h : Witness_d (M := M) t B R)
    (zf : M.Models ZF) (gen : Generic_d M B R B g) :
    (extension_l M zf B R B g).SatisfiesSentence t := by
  obtain ⟨a,k⟩ := gen.inhabited
  exact (truth zf h.2.1 gen t).mp ⟨_,k,h.2.2 a (gen.proper a k).1⟩

theorem witnessed {A : Type} [CompleteBooleanAlgebra A] [Nontrivial A] {t : Sentence}
    (k : sentence A t = ⊤) : Witness_d (M := sets) t (carrier A) (order A) :=
  ⟨⟨_,(mem_label _).mpr top_ne_bot⟩,ambient_order A,(force_all_iff _).mpr k⟩

theorem forceable_of_val {A : Type} [CompleteBooleanAlgebra A] [Nontrivial A] {t : Sentence}
    (k : sentence A t = ⊤) : sets.SatisfiesSentence (forceable t) :=
  (forceable_iff t sets_ext).mpr ⟨_,_,witnessed k⟩

end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
