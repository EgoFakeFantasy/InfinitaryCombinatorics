import Formalizations.CHBracket.MixedMeasure

/-!
# One ground set above all earlier vertices

This is an internal statement in the extension. Only ground measure
sets are requested. No decision of new subsets is used.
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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate LargeSets_d / largeSets_m (κ X D) in S using I :=
  ⟪(∀ Y ∈ D, Y ⊆ κ ∧ ∃ i ∈ Y, i ∈ κ) ∧
    ∀ H B, H ⊆ D → B ⊆ κ → Formula.satisfies_cardinalLessOrEqual_iff(H,X) →
      Formula.satisfies_cardinalLessOrEqual_iff(B,X) →
      ∃ L ∈ D, (∀ Y ∈ H, L ⊆ Y) ∧ ∀ i ∈ B, ∀ j ∈ L, i ∈ j⟫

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
variable {T : Lifted M A.length A.P.ω} {B X : M.Domain} {H : A.N.Domain}

theorem common_above (h : A.Intersects T) {B : A.N.Domain}
    (s : A.N.MemberSubset H (A.e T.W.D)) (sm : A.SmallFamily H)
    (b : A.N.MemberSubset B (A.e A.length)) (sb : A.SmallFamily B) :
    ∃ L, M.mem L T.W.D ∧ (∀ Y, A.N.mem Y H → A.N.MemberSubset (A.e L) Y) ∧
      ∀ i, A.N.mem i B → ∀ j, A.N.mem j (A.e L) → A.N.mem i j := by
  obtain ⟨C,l,c⟩ := h _ s sm
  obtain ⟨β,k,u⟩ := A.small_bound b sb
  obtain ⟨Y,y,a⟩ := T.W.above k
  obtain ⟨L,t,g⟩ := T.W.intersect l y
  refine ⟨L,t,fun U v j m => c U v j ?_,fun i e j m => ?_⟩
  · obtain ⟨x,n,rfl⟩ := (A.map.full _ _).mp m
    exact A.mem_iff.mpr (((g _).mp n).1)
  obtain ⟨x,n,rfl⟩ := (A.map.full _ _).mp (u i e)
  obtain ⟨z,p,rfl⟩ := (A.map.full _ _).mp m
  exact A.mem_iff.mpr ((T.W.ord.mem ((T.W.internal _ t).2 _ p)).transitive _ (a z ((g _).mp p).2) _ n)

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)

theorem large_sets (h : t.Closed) :
    LargeSets_d (pairing A.map.zfc) (A.e A.length) (A.e A.P.X) (A.e t.T.W.D) := by
  constructor
  · intro Y y
    obtain ⟨L,l,rfl⟩ := (A.map.full _ _).mp y
    obtain ⟨i,m⟩ := t.T.W.positive l
    have k := (t.T.W.internal _ l).2
    refine ⟨fun j a => ?_,A.e i,A.mem_iff.mpr m,A.mem_iff.mpr (k _ m)⟩
    obtain ⟨x,n,rfl⟩ := (A.map.full _ _).mp a
    exact A.mem_iff.mpr (k x n)
  intro H B s b u w
  obtain ⟨L,l,g,e⟩ := A.common_above h.common s u b w
  exact ⟨_,A.mem_iff.mpr l,g,e⟩

end Setup
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
