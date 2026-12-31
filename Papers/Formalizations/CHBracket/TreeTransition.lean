import Formalizations.CHBracket.AlternatingSteps
import Formalizations.CHBracket.AlternatingExtension
import Formalizations.CHBracket.FactorTests

/-!
# Actual Sacks successors in the alternating history

The antecedent identifies the existing row by the original recursion
rule. The entire forcing argument is over an enumerated ZFC model and
allows its naturals and its iteration length to be nonstandard.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing

theorem named_tree_transition {P : Run S κ} (count : Enumerated S)
    (d : P.Row γ B R) (h : P.Row δ D V) (succ : S.SuccessorOf δ γ)
    (step : P.TreeStep γ B R D V) :
    ∃ J₀ : Transition S γ B R D V, J₀.SacksFiber ∧ J₀.b = P.b ∧
      names (Definable.nameSchema Sacks.formula) (Definable.nilEnv P.ω) B R P.b J₀.A J₀.T J₀.t := by
  obtain ⟨A,T,t,raw,W,C,H,pool,two,code⟩ := step
  obtain ⟨nt,_,nu,_,_,_,_,_,force⟩ :=
    (Definable.decode P.z Sacks.formula _ _ _ _ _ _ _).mp raw
  have link := P.linked d h (fun i hi => (succ i).mpr (.inl hi))
  let J₀ : Transition S γ B R D V := ⟨P.z,count,P.b,A,T,t,W,C,H,(P.stable d).1,
    (P.stable h).1.order,link,nt,pool,two,code⟩
  refine ⟨J₀,?_,rfl,raw⟩
  intro U gen Q' T' vQ vT
  obtain ⟨u,vu⟩ := name_value_l (R := R) (z := B) (U := U) nu
  let η : Env (P.ext B R U) 3 := (((Definable.nilEnv Q').push T').push Q').push u
  let σ := (((Definable.nilEnv B).push T).push A).push t
  have vals : ∀ i, Qval_d S B R B U (σ.bound i) (η.bound i) :=
    Fin.cases vu (Fin.cases vQ (Fin.cases vT (fun i => Fin.elim0 i)))
  have gb := P.base d gen
  have o := (P.stable d).1.order
  have sat := (forcing_closed_truth_l (ZFC.models_zf_l P.z) o gen Sacks.formula.code.erase
    Sacks.formula.code.closed σ η vals).mp ⟨P.b,gb,force _ (gen.proper _ gb).1 (gen.proper _ gb).2⟩
  have z := preserves_zfc_l o P.z gen
  obtain ⟨w,hw,tr⟩ := (TreeFactor.formula_iff z Sacks.test η).mp sat
  obtain ⟨X,pos⟩ := BinaryTree.sacks_order z tr
  exact ⟨w,X,u,hw,pos⟩

theorem tree_transition {P : Run S κ} (count : Enumerated S)
    (d : P.Row γ B R) (h : P.Row δ D V) (succ : S.SuccessorOf δ γ)
    (step : P.TreeStep γ B R D V) :
    ∃ J₀ : Transition S γ B R D V, J₀.SacksFiber := by
  obtain ⟨J₀,f,_⟩ := named_tree_transition count d h succ step
  exact ⟨J₀,f⟩

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
