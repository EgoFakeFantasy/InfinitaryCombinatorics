import Formalizations.CHBracket.OpenRequirements

/-!
# From dense refinements to the original generators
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
namespace Reading
open Palette
open Cuts.Reflection
variable {Q R N d C X Z' G k H s F U D L A B Y r p : S.Domain}

theorem demand (o : Poset_d (S := S) Q R) (u : S.MemberSubset N U)
    (a : Refines_d (S := S) U Q R F Y)
    (b : ∀ i p, S.mem i U → S.mem p Q →
      (Cell_d (S := S) X U i i p ↔ Rd_entry_d i p Y))
    (h : Forces_d (S := S) Q R Z' N d F C U H s) :
    Requires_d (S := S) Q R Z' N d X C U H s := by
  intro r m p l e
  obtain ⟨x,k,v,j,t,i,w,n,y,f,g,c,u',cx,hc⟩ := h _ m _ l e
  obtain ⟨z,q,zx,jz⟩ := (a _ (u _ t) _ k).2 g
  exact ⟨z,q,o.2.1 _ q _ k _ l zx v,j,t,i,w,n,y,f,
    ⟨z,q,o.1 _ q,(b j z (u _ t) q).mpr jz⟩,c,u',o.2.1 _ q _ k _ u' zx cx,hc⟩

theorem reflect {I : kpair_convention_l.Interpretation S}
    (o : Poset_d (S := S) Q R) (tr : S.TransitiveSet U)
    (s : ∀ W, S.mem W D → S.MemberSubset W U)
    (a : Refines_d (S := S) U Q R F Y)
    (b : ∀ i p, S.mem i U → S.mem p Q →
      (Cell_d (S := S) B U i i p ↔ Rd_entry_d i p Y))
    (l : Marked_d (S := S) U G X L)
    (v : ClauseReflection_d I U d A D G Q R X B C) :
    Reflect_d I U d A D Q R L F C := by
  intro N n H Z h W w p k u
  obtain ⟨j,m,c⟩ := v _ n _ _ h _ w _ k (demand o (tr _ n) a b u)
  refine ⟨j,m,fun r t => ?_⟩
  obtain ⟨x,e,i,y,a,z,f,g,r'⟩ := c r t
  exact ⟨x,e,i,y,a,z,f,(l _ (s _ w _ m) _ (tr _ n _ e)).mpr g,r'⟩

end Reading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
