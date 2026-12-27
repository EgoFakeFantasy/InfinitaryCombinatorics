import Formalizations.CHBracket.FanTests

/-!
# Ground tests for all prefixes from the strongly Ramsey background

Haoxuan Ye

Only countability of the ambient ground, the mixed iteration and its
cardinal bounds enter here. The test space is fixed independently of
the coloring and of the choice of local measure.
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
namespace Last
variable {w K L V D H g F : S.Domain}

structure Base (I : kpair_convention_l.Interpretation S) (w X K L : S.Domain) : Prop where
  small : S.CardinalLessOrEqual I K w
  size : S.CardinalLessOrEqual I L X
  witness : ∃ V, S.mem V L
  families : ∀ V, S.mem V L → S.MemberSubset V K ∧ ¬ Finite_d I w V

end Last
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
open Cuts YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
variable {X Y F γ i B R : M.Domain} {Z W : A.N.Domain}
open Last
variable {K L : M.Domain} {c d a b f g y : A.N.Domain}
open Fan

theorem small_checked (s : SmallSet_d (pairing A.P.z) A.length K) : A.SmallFamily (A.e K) := by
  obtain ⟨a,b,f,r⟩ := s
  exact le_comp (ZFC.models_zf_l A.map.zfc) ⟨A.e f,image_injection_l A.e A.map.inj A.map.full r⟩
    (A.collapsed (A.mem_iff.mpr b))

theorem target_size {T z} (s : Catalogue (pairing A.P.z) A.P.ω B T K z L) :
    A.SmallFamily (A.e L) := by
  have u := ZFC.models_zf_l A.P.z
  obtain ⟨P,p⟩ := ZF.exists_powerSet u K
  apply A.small_checked
  exact SmallSet_d.subset A.P.z
    (SmallSet_d.power A.P.z A.ready.2.1 (Catalogue.small A.P.z (A.P.omega_lt A.ready.2.1) s) p)
    (fun _ m => (p _).mpr ((s.targets _).mp m).1)

theorem has_target (u : A.GroundTests L) : ∃ V, M.mem V L := by
  obtain ⟨_,_,t,⟨P⟩⟩ := A.later_sacks (A.P.omega_lt A.ready.2.1)
  obtain ⟨x,m,_⟩ := u t P P.top P.trees.top
  obtain ⟨V,k,_⟩ := (t.map.full _ _).mp m
  exact ⟨V,k⟩

theorem checked_base {T z} (s : Catalogue (pairing A.P.z) A.P.ω B T K z L) :
    Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) := by
  obtain ⟨U,l⟩ := A.has_target (A.ground_tests s)
  refine ⟨⟨A.e z,image_injection_l A.e A.map.inj A.map.full s.number⟩,
    A.target_size s,⟨_,A.mem_iff.mpr l⟩,?_⟩
  intro y m
  obtain ⟨V,k,rfl⟩ := (A.map.full _ _).mp m
  obtain ⟨d,h⟩ := (s.targets _).mp k
  have t : A.N.MemberSubset (A.e V) (A.e K) := by
    intro x b
    obtain ⟨u,p,rfl⟩ := (A.map.full _ _).mp b
    exact A.mem_iff.mpr (d u p)
  refine ⟨t,fun f => ?_⟩
  obtain ⟨W,_,g,e⟩ := Mad.Blocks.finite_pull A.P.z A.map.zfc A.e A.map.inj A.map.full
    A.P.hw A.map.nat t f
  exact h (A.map.inj e ▸ g)

theorem tests :
    ∃ K L, SmallSet_d (pairing A.P.z) A.length K ∧ A.GroundTests L ∧
      Base (pairing A.map.zfc) (A.e A.P.ω) (A.e A.P.X) (A.e K) (A.e L) := by
  obtain ⟨B,T,K,c,L,r⟩ := catalogue A.P.z A.P.hw
  exact ⟨K,L,Catalogue.small A.P.z (A.P.omega_lt A.ready.2.1) r,A.ground_tests r,A.checked_base r⟩

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
