import Formalizations.CHBracket.FrontGather

/-!
# Numbering the nodes by internal natural numbers

Haoxuan Ye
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
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}

set_predicate Decodes_d / frontDecodes_m (U V x p C) in S :=
  ⟪∃ z ∈ U, rd_entry0_sat_l(z,x,V) ∧ kpair0_sat_l(z,p,C)⟫

namespace Grades
variable (g₀ : Grades π w)

namespace Branches
variable {g₀ : Grades π w} (v₀ : g₀.Branches α a A U)

structure Numbering (_v : g₀.Branches α a A U) (N V : S.Domain) : Prop where
  fin : Finite_d (pairing π.z) w N
  sub : S.MemberSubset N w
  injection : S.IsSetInjectionFromTo (pairing π.z) V U N
  onto : ∀ x, S.mem x N → ∃ z, Rd_entry_d z x V

include v₀ in
theorem number : ∃ N V, v₀.Numbering N V := by
  have zf' := ZFC.models_zf_l π.z
  obtain ⟨n,hn,V,f,j⟩ := v₀.fin
  obtain ⟨N,r⟩ := ZF.exists_range_of_setFunction zf' (pairing π.z) f.1 f.2.1
  have s : S.MemberSubset N n := fun _ m => f.output_mem_of_pairMember ((r _).mp m).choose_spec
  have t : S.IsSetFunctionFromTo (pairing π.z) V U N := by
    refine ⟨f.1,f.2.1,?_⟩
    intro z m
    obtain ⟨x,_,e⟩ := f.2.2 _ m
    exact ⟨x,(r _).mpr ⟨_,e⟩,e⟩
  exact ⟨N,V,⟨n,hn,ZF.exists_inclusionInjection zf' _ s⟩,
    fun _ m => (v₀.hw.isOrdinal (ZF.modelsKP zf')).transitive _ hn _ (s _ m),
    ⟨t,j⟩,fun _ m => (r _).mp m⟩

namespace Numbering
variable {v₀ : g₀.Branches α a A U} (e₀ : v₀.Numbering N V)
include e₀

theorem at_node (m : S.mem x N) : ∃ p C, Decodes_d (S := S) U V x p C := by
  obtain ⟨z,e⟩ := e₀.onto _ m
  have hz := e₀.injection.1.input_mem_of_pairMember e
  obtain ⟨p,C,c⟩ := v₀.pairs _ hz
  exact ⟨p,C,z,hz,e,c⟩

theorem has_node (e : Rd_entry_d p C U) :
    ∃ x, S.mem x N ∧ Decodes_d (S := S) U V x p C := by
  obtain ⟨z,c,u⟩ := e
  obtain ⟨x,m,k'⟩ := e₀.injection.1.2.2 _ u
  exact ⟨x,m,z,u,k',c⟩

theorem unique (u : Decodes_d (S := S) U V x p C) (v : Decodes_d (S := S) U V x q D) :
    p = q ∧ C = D := by
  obtain ⟨_,_,e₁,t⟩ := u
  obtain ⟨_,_,e₂,l⟩ := v
  obtain rfl := e₀.injection.2 _ _ _ e₁ e₂
  exact kpair_injective_l S t l

omit e₀ in
theorem member (u : Decodes_d (S := S) U V x p C) : Rd_entry_d p C U :=
  let ⟨_,m,_,l⟩ := u
  ⟨_,l,m⟩

end Numbering
end Branches
end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
