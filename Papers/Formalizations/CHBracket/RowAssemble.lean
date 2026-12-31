import Formalizations.CHBracket.RowLimitArm
import Formalizations.CHBracket.RowTrackUnion

/-!
# The limit step and the choice of the next row

We use the actual action recorded in the recursion. The formula for a
proper successor exposes the name of the second order. A limit action
exposes the two restricted histories needed to test the union.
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
variable {P : Run S κ}
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

namespace Kit
variable (h : Kit P B R D V K α a b u p q)
include h

theorem limit (c : P.Row i C T) (ai : S.mem α i)
    (f : S.IsRestrictionOf I F P.F i) (m : S.IsRestrictionOf I H P.G i)
    (lim : Row_limit_d I true P.ω i F H i C T) (g : Track P D V K α a b u p q i G) :
    ∃ z, Line_d I P.F K D V α a b u p q i z ∧
      ∀ j x, Entry_d S j x G → S.IsRestrictionOf I x z j := by
  have oi := P.it.1.conditions.1.mem (P.index c)
  obtain ⟨r,d,k,res⟩ := g.unite oi lim.sup
  have hr : S.mem r C := by
    refine (lim.conditions r).mpr ⟨d,countable P.z h.small k,?_⟩
    intro j X e
    obtain ⟨ji,v⟩ := (f.2 _ _).mp e
    obtain ⟨x,t⟩ := (g.dom _).mp ji
    obtain ⟨Y,y⟩ := (P.it.1.relations.2.2 j).mp (P.it.1.conditions.1.transitive _ (P.index c) _ ji)
    exact ⟨x,g.has (show P.Row j X Y from ⟨v,y⟩) t,res _ _ t⟩
  have l := final_link c h.last
  obtain ⟨x,hx,xp⟩ := l.restrict _ h.left
  obtain ⟨y,hy,yq⟩ := l.restrict _ h.right
  refine ⟨r,⟨C,x,y,c.1,hr,k,xp,yq,limit_arm h.last c m lim hx hr ?_,
    limit_arm h.last c m lim hy hr ?_,fun sub =>
      (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) α (sub _ ai)).elim⟩,res⟩
  · intro j ji
    obtain ⟨v,t⟩ := (g.dom _).mp ji
    obtain ⟨_,w,_,_,_,_,wp,_,s,_⟩ := g.line _ _ t
    exact ⟨w,v,xp.trans wp (oi.transitive.memberSubset ji),res _ _ t,s⟩
  · intro j ji
    obtain ⟨v,t⟩ := (g.dom _).mp ji
    obtain ⟨_,_,w,_,_,_,_,wq,_,s,_⟩ := g.line _ _ t
    exact ⟨w,v,yq.trans wq (oi.transitive.memberSubset ji),res _ _ t,s⟩

theorem step (hi : S.mem i P.δ) (g : Track P D V K α a b u p q i G) :
    ∃ z, Line_d I P.F K D V α a b u p q i z ∧
      ∀ j x, Entry_d S j x G → S.IsRestrictionOf I x z j := by
  obtain ⟨C,T,c⟩ := P.row hi
  have o := P.it.1.conditions.1
  rcases o.wellOrder.linear.compare i hi α (P.index h.base) with e | e | ai
  · exact h.start c (fun _ m => (e _).mp m) g
  · exact h.start c ((o.mem (P.index h.base)).transitive.memberSubset e) g
  obtain ⟨rules,pr⟩ := proper_rule P.z P.hw P.X
  obtain ⟨F,H,f,m,d,act⟩ := row_iteration_step_l (ZFC.models_zf_l P.z) P.hw rules P.it c.1 c.2
  rcases act with ⟨s,a'⟩ | lim
  · rw [row_rule_env_cons_l (env P.ω P.X) i F H P.b] at a'
    obtain ⟨j,X,Y,s',x,y,next⟩ := pr _ _ _ _ _ _ d.1 s a'
    have v : P.Row j X Y := ⟨((f.2 _ _).mp x).2,((m.2 _ _).mp y).2⟩
    exact h.advance c v s' ai next g
  · exact h.limit c ai f m lim g

end Kit
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
