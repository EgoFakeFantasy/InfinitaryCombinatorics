import Formalizations.CHBracket.FactorTests

/-!
# A choice of one condition in each fiber

The input is a closed formula on the factor, its order, two parameters,
and an output. The same statement is obtained simultaneously in every
generic fiber through the given prefix.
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
namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀

abbrev Relation := (M : Structure.{1}) → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop

def Defines (φ : UnarySchema 4) (F : Relation) :=
  ∀ (M : Structure.{1}), Extensional M → ∀ (η : Env M 4) v, φ.denote η v ↔
    F M (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0) v

def Holds (F : Relation) (x s t z : S.Domain) :=
  ∀ U, Generic_d S B R B U → U x → ∀ Q' T' a' b' c',
    Qval_d S B R B U J₀.A Q' → Qval_d S B R B U J₀.T T' →
    Qval_d S B R B U s a' → Qval_d S B R B U t b' → Qval_d S B R B U z c' →
      F (J₀.extension U) Q' T' a' b' c'

theorem select (φ : UnarySchema 4) {F₀ : Relation} (defn : Defines φ F₀)
    (hx : S.mem x B) (hs : Name_d S B s) (ht : Name_d S B t)
    (valid : ∀ U, Generic_d S B R B U → U x → ∀ Q' T' a' b',
      Qval_d S B R B U J₀.A Q' → Qval_d S B R B U J₀.T T' →
      Qval_d S B R B U s a' → Qval_d S B R B U t b' →
      ∃ c', (J₀.extension U).mem c' Q' ∧ F₀ (J₀.extension U) Q' T' a' b' c') :
    ∃ z r, J₀.Cell x z r ∧ J₀.Holds F₀ x s t z := by
  let ρ := ((((Definable.nilEnv B).push J₀.A).push J₀.T).push s).push t
  have names : ∀ j, Name_d S B (ρ.bound j) :=
    Fin.cases ht (Fin.cases hs (Fin.cases J₀.name (Fin.cases J₀.domain_name (fun j => Fin.elim0 j))))
  have ok : ∀ U, Generic_d S B R B U → U x → ∀ η : Env (J₀.extension U) 4,
      (∀ j, Qval_d S B R B U (ρ.bound j) (η.bound j)) →
      ∃ y, (J₀.extension U).mem y (η.bound 3) ∧ φ.denote η y := by
    intro U gen gx η v
    obtain ⟨y,m,d⟩ := valid U gen gx _ _ _ _ (v 3) (v 2) (v 1) (v 0)
    exact ⟨y,m,(defn _ (extension_ext_l J₀.start.order baseZF gen) _ _).mpr d⟩
  obtain ⟨z,r,c,f⟩ := J₀.witness φ ρ 3 rfl names hx ok
  refine ⟨z,r,c,?_⟩
  intro U gen gx Q' T' a' b' c' vQ vT vs vt vz
  let η : Env (J₀.extension U) 4 := ((((Definable.nilEnv Q').push Q').push T').push a').push b'
  have vals : ∀ j, Qval_d S B R B U (ρ.bound j) (η.bound j) :=
    Fin.cases vt (Fin.cases vs (Fin.cases vT (Fin.cases vQ (fun j => Fin.elim0 j))))
  exact (defn _ (extension_ext_l J₀.start.order baseZF gen) η c').mp (f U gen gx η vals c' vz)

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
