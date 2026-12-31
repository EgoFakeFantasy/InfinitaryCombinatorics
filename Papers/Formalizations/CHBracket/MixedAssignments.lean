import Formalizations.CHBracket.CutCommonGeneric
import Formalizations.CHBracket.MixedContinuum

/-!
# Finite simultaneous decisions over one earlier generic

This is the Boolean and quotient part of the simultaneous extension
argument. The subsequent amalgamation of the indicated Sacks cones
requires the splitting and fusion operations of the iteration.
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

namespace Cuts
variable {w κ : S.Domain}

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
variable (π : Hom C.marking)
variable {N E I D B F U V A : S.Domain}

def Common (N E I D B : S.Domain) : Prop :=
  ∃ F, π.Labelling T.D.U N E I D B F ∧
    (∀ x i d r s U, Rd_entry_d x i I → Rd_entry_d x d D → KPair_d S d r s →
      Rd_entry_d x U F → ∀ Y G, C.Admissible Y G κ → T.M₂.Points G r → C.Enters G κ i d U) ∧
    ∀ x i U, Rd_entry_d x i I → Rd_entry_d x U F →
      ∀ Y G, C.Admissible Y G i → (∃ p, T.M₂.Points G p ∧ S.mem p U) →
        ∀ y j e V, Rd_entry_d x y E → Rd_entry_d y j I → Rd_entry_d y e D →
          Rd_entry_d y V F → C.Enters G i j e V

theorem common (t : π.Requests T.D.U N E I D B)
    (fin : Finite_d (pairing T.W.zfc) w N)
    (l : ∀ x y i j, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d y j I → S.mem i j) :
    C.Common π N E I D B := by
  obtain ⟨F,f⟩ := C.finite_assignments π t fin l
  exact ⟨F,f,fun _ _ _ _ _ _ v u b h _ _ => C.from_first π t f v u b h,
    fun _ _ _ v u _ _ => C.across π t f l v u⟩

def AllFiniteTrees : Prop :=
  ∀ N E I D B, π.Requests T.D.U N E I D B → Finite_d (pairing T.W.zfc) w N →
    (∀ x y i j, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d y j I → S.mem i j) →
      C.Common π N E I D B

theorem all_finite_trees : C.AllFiniteTrees π := fun _ _ _ _ _ => C.common π

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)

def Assignments : Prop :=
  ∀ x, Light_d (pairing A.P.z) A.length x →
    ∃ T : Cuts.Lifted M A.length A.P.ω, ∃ F, M.mem x T.W.U ∧
      Presentation (pairing A.P.z) A.length A.D A.V A.P.F T.ground.B T.ground.R T.ground.L F ∧
      (∃ V, V_d (pairing A.P.z) A.length V ∧ M.mem V T.W.U) ∧
      ∃ C : T.Tables, ∃ π : Cuts.Hom C.marking, C.AllFiniteTrees π

theorem assignments : A.Assignments := by
  intro x t
  obtain ⟨T,F,m,a,v⟩ := A.P.lifted A.ready A.last t
  obtain ⟨C⟩ := T.tables
  obtain ⟨π⟩ := C.hom
  exact ⟨T,F,m,a,v,C,π,C.all_finite_trees π⟩

end Mixed

theorem consistent_assignments (h : Consistent strongTheory) :
    ∃ (M : Structure.{1}) (A : Mixed M), M.Models strongTheory ∧ M.Models preparedTheory ∧
      GenericExtension M A.N ∧ A.N.Models common ∧ A.Assignments := by
  obtain ⟨M,A,s,t,e,r⟩ := consistent_continuum h
  exact ⟨M,A,s,t,e,r,A.assignments⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
