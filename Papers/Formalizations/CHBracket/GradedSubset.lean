import Formalizations.CHBracket.MixedRegisters

/-!
# Restricting graded fusion to a downward closed set of states

Fusion already gives a lower bound of the first state. Thus
the very same grade relations work on a downward closed subset.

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

variable {κ X Y A B R C Q : S.Domain}
namespace Pool
open Cuts Cuts.Reading
variable {w D H V U L T W F G J E K O P N I₀ I₁ α β γ δ η ν ξ ζ
  f g h c d a b p q r s t u v x y z i j k l m n o Z₀ : S.Domain}

theorem Graded.restrict {Z : S.Models ZFC}
    (g₀ : Graded (pairing Z) w Q R) (hw : S.IsOmega w) (sub : S.MemberSubset D Q)
    (down : ∀ p, S.mem p D → ∀ q, S.mem q Q → Le_d (S := S) w R q p → S.mem q D) :
    Graded (pairing Z) w D R := by
  refine ⟨fun _ hn _ hp => g₀.refl _ hn _ (sub _ hp),
    fun _ hn _ _ _ hp hq hr => g₀.trans _ hn _ _ _ (sub _ hp) (sub _ hq) (sub _ hr),
    fun _ _ nm hm _ _ hp hq => g₀.lower _ _ nm hm _ _ (sub _ hp) (sub _ hq),?_⟩
  intro k hk F fn seq p first
  have full : S.IsSetFunctionFromTo (pairing Z) F w Q := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro n hn
    obtain ⟨x,hx,e⟩ := fn.2.2 _ hn
    exact ⟨x,sub _ hx,e⟩
  obtain ⟨o,e,ho⟩ := hw.1.1
  have hp := fn.output_mem_of_pairMember (first _ e ho)
  obtain ⟨q,hq,t,b⟩ := g₀.fuse _ hk _ full seq _ first
  exact ⟨q,down _ hp _ hq ⟨k,hk,t⟩,t,b⟩

theorem preserve_preliminary (pos : Poset_d (S := S) B V)
    (h : Preliminary_d (S := S) X B V Z₀ O p) (l : ConeAt_d (S := S) B V p q) :
    Preliminary_d (S := S) X B V Z₀ O q := by
  intro u hu r hr rq
  obtain ⟨s,hs,sr,sp⟩ := l _ hr rq
  obtain ⟨t,ht,ts,g⟩ := h _ hu _ hs sp
  exact ⟨t,ht,pos.2.1 _ ht _ hs _ hr ts sr,g⟩

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
