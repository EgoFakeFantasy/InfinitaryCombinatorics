import RandomFactorReply
import RandomPositiveStep

/-! The factor criterion in every prefix extension for Miller and Laver forcing. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

/-- A property of the factor description, independent of any fixed
ground or of any particular prefix. -/
def Factor (φ : UnarySchema 2) : Prop :=
  ∀ (M : Structure.{u}) (Z : M.Models ZFC) (η : Env M 3),
    Formula.satisfies η φ.code.erase → ∀ w, M.IsOmega w →
      Cond_order_d M (η.bound 1) (η.bound 2) (η.bound 1) ∧
      Single_d (pairing Z) w (η.bound 1) (η.bound 2)

theoremₛ miller_factor : Factor.{u} Miller.formula := by
  intro N z η sat w hw
  obtain_dep ⟨a,ha,pos⟩ := (Miller.formula_iff z η).mp sat
  have eq := z.1.eq_of_same_members a w (fun i => ⟨ha.2 _ hw.1 i,hw.2 _ ha.1 i⟩)
  subst a
  exact ⟨(tree_order z hw (.inl pos)).1,miller_step z hw pos⟩

theoremₛ laver_factor : Factor.{u} Laver.formula := by
  intro N z η sat w hw
  obtain_dep ⟨a,ha,pos⟩ := (TreeFactor.formula_iff z Laver.test η).mp sat
  have eq := z.1.eq_of_same_members a w (fun i => ⟨ha.2 _ hw.1 i,hw.2 _ ha.1 i⟩)
  subst a
  exact ⟨(tree_order z hw (.inr pos)).1,laver_step z hw pos⟩

theoremₛ factor_law {φ : UnarySchema 2} {ρ : Env M 0} (factor : Factor.{u} φ)
    (row : Row_stage_d M α B R b) (gen : Generic_d M B R B Ω) (gb : Ω b)
    (raw : names (Definable.nameSchema φ) ρ B R b A T t)
    {P J : (later).Domain} (va : Qval_d M B R B Ω A P) (vt : Qval_d M B R B Ω T J)
    {o} (ho : (later).IsOmega o) :
    Cond_order_d (later) P J P ∧ Single_d (pairing (preserves_zfc_l row.order Z gen)) o P J := by
  obtain_dep ⟨s,sat⟩ := factor_in_prefix Z row gen gb raw va vt
  exact factor _ (preserves_zfc_l row.order Z gen)
    ((((Definable.nilEnv (M := later) P).push J).push P).push s) sat o ho

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
