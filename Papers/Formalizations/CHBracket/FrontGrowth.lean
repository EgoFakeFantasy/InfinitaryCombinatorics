import Formalizations.CHBracket.FrontLocal

/-!
# Finite expansions with a prescribed set of terminal conditions

The starting mask can be a submask of the original budget. This makes
the very same table a witness for each of its subtrees.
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
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

set_predicate Node_d / frontNode_m (k w B R L E M α a A D U p C) in S :=
  ⟪p ∈ B ∧ restrict_sat_l(k,B,R,L,α,p,a) ∧ C ⊆ A ∧ gradeMask_sat_l(w,E,C) ∧
    (Formula.satisfies_isEmpty_iff(C) → p ∈ D) ∧
    ((∃ z ∈ C, z ∈ C) → ∃ H i m n q r, peelGrade_sat_l(w,E,C,H,i,m,n) ∧
      bifurcateRows_sat_l(k,B,R,L,M,i,p,q,r) ∧ rd_entry0_sat_l(q,H,U) ∧ rd_entry0_sat_l(r,H,U))⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Expansion_d / frontExpansion_m (k w B R L E M α a A D U) in S using I :=
  ⟪finite_sat_l(w,U) ∧ (∀ z ∈ U, ∃ p C, kpair0_sat_l(z,p,C)) ∧
    ∀ p C, rd_entry0_sat_l(p,C,U) → Node_d(k,w,B,R,L,E,M,α,a,A,D,U,p,C)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Growth_d / frontGrowth_m (k w B R L E M α G A D C p) in S using I :=
  ⟪∃ a ∈ G, ∃ U, frontExpansion_sat_l(k,w,B,R,L,E,M,α,a,A,D,U) ∧ rd_entry0_sat_l(p,C,U)⟫

namespace Grades
variable (g₀ : Grades π w)

abbrev Node (α a A D U p C) :=
  Node_d (S := S) π.k w π.B π.R π.L g₀.E g₀.M α a A D U p C
abbrev Expansion (α a A D U) :=
  Expansion_d (pairing π.z) π.k w π.B π.R π.L g₀.E g₀.M α a A D U

theorem branches (hw : S.IsOmega w) (ak : S.mem α π.k) (f : g₀.Budget A)
    (b : g₀.BackOf α A) (u : g₀.Expansion α a A D U) : g₀.Branches α a A U := by
  refine ⟨hw,ak,f,b,u.1,u.2.1,?_,?_⟩
  · intro p C e
    obtain ⟨h,t,s,l,_⟩ := u.2.2 _ _ e
    exact ⟨h,t,s,l⟩
  rintro p C e ⟨z,l⟩
  exact (u.2.2 _ _ e).2.2.2.2.2 ⟨z,l,l⟩

theorem node_mono (u : g₀.Node α a A D U p C) (s : S.MemberSubset U V) :
    g₀.Node α a A D V p C := by
  obtain ⟨h,k,m,f,v,t⟩ := u
  refine ⟨h,k,m,f,v,fun x => ?_⟩
  obtain ⟨E,i,j,n,q,r,d,o,e,l⟩ := t x
  exact ⟨E,i,j,n,q,r,d,o,TailSystem.carry s e,TailSystem.carry s l⟩

end Grades

namespace TailSystem
variable (τ : TailSystem π)

abbrev Growth (g₀ : Grades π w) (A D C p) :=
  Growth_d (pairing π.z) π.k w π.B π.R π.L g₀.E g₀.M τ.α τ.G A D C p

theorem growth_tail (h : τ.Growth g₀ A D C p) : S.mem p τ.Q := by
  obtain ⟨_,g,_,t,e⟩ := h
  have v := t.2.2 _ _ e
  exact (τ.live _).mpr ⟨v.1,_,g,v.2.1⟩

theorem growth_meets (hw : S.IsOmega w) (b : g₀.Budget A) (back : g₀.BackOf τ.α A)
    (h : τ.Growth g₀ A D A r) (save : g₀.Save A p r)
    {test : S.Domain → Prop} (good : ∀ q, S.mem q D → test q) : τ.Meets g₀ p A test := by
  have m := τ.growth_tail h
  obtain ⟨a,_,U,t,e⟩ := h
  exact ⟨r,m,save,a,U,g₀.branches hw τ.cut b back t,e,
    fun _ _ x y => good _ ((t.2.2 _ _ x).2.2.2.2.1 y)⟩

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
