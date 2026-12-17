import BinaryMaster
import ProperHistory
import LaverProper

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

variable (H : BinarySchema 1)

/-- Recover the order of perfect trees inside the actual factor model. -/
def Presents : Prop :=
  ∀ (N : Structure.{u}) (z : N.Models ZFC) (η : Env N 3),
    Formula.satisfies η (TreeFactor.formula H).code.erase →
    ∃ ω B b, N.IsOmega ω ∧ Order (pairing z) ω B (η.bound 0) (η.bound 1) (η.bound 2) b

theoremₛ presentation (full : TreeFactor.Full.{u} H) (spec : Presents.{u} H) :
    Definable.Presentation.{u} (TreeFactor.formula H) := by
  refine ⟨TreeFactor.description H full,?_⟩
  intro N z η sat
  obtain_dep ⟨w,B,b,hw,pos⟩ := spec N z η sat
  obtain ⟨order,top⟩ := (TreeFactor.ordered H full).valid N z η sat
  exact ⟨order,top,w,hw,proper z hw pos⟩

theoremₛ sepFactor (spec : Presents.{u} H) : SepFactor.{u} (TreeFactor.formula H) := by
  intro N z η sat
  obtain_dep ⟨w,B,b,hw,pos⟩ := spec N z η sat
  exact separative z hw pos

theoremₛ realSized (spec : Presents.{u} H) : RealSized.{u} (TreeFactor.formula H) := by
  intro N z η sat w Q k hw power _ cap
  obtain_dep ⟨a,B,b,ha,pos⟩ := spec N z η sat
  have eq := Structure.IsOmega.eq_l z.1 ha hw
  subst a
  exact size z hw pos power cap

end BinaryTree

namespace Sacks

theoremₛ presents : BinaryTree.Presents.{u} test := by
  intro N z η sat
  obtain_dep ⟨w,hw,pos⟩ := (TreeFactor.formula_iff z test η).mp sat
  obtain_dep ⟨B,order⟩ := BinaryTree.sacks_order z pos
  exact ⟨w,B,false,hw,order⟩

theoremₛ presentation : Definable.Presentation.{u} formula :=
  BinaryTree.presentation test full presents

theoremₛ derives_proper_iteration : Derives ZFC (Definable.properHistory formula) :=
  Definable.derives_proper _ presentation.projections

end Sacks

namespace Silver

theoremₛ presents : BinaryTree.Presents.{u} test := by
  intro N z η sat
  obtain_dep ⟨w,hw,pos⟩ := (TreeFactor.formula_iff z test η).mp sat
  obtain_dep ⟨B,order⟩ := BinaryTree.silver_order z pos
  exact ⟨w,B,true,hw,order⟩

theoremₛ presentation : Definable.Presentation.{u} formula :=
  BinaryTree.presentation test full presents

theoremₛ derives_proper_iteration : Derives ZFC (Definable.properHistory formula) :=
  Definable.derives_proper _ presentation.projections

end Silver

theoremₛ Laver.derives_proper_iteration : Derives ZFC (Definable.properHistory Laver.formula) :=
  Definable.derives_proper _ Laver.presentation.projections

end InfinitaryCombinatorics.CountableSupport
