import Formalizations.CHBracket.HeightTree

/-!
# Meeting both canonical sides bounds the old stem

If a tree meets each side in a perfect subtree, the stem of
the original tree splits in the meeting tree. Hence every height
bound on the latter also holds on the original tree.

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
namespace Protected
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
variable {o h l M N₀ X₀ n' m' p' q' s' t' x' y' a' b' : S.Domain}
local_alias "perfect" => BinaryTree.Perfect_d pairs w B X
local_alias "treeOrder" => BinaryTree.Order pairs w B X A T false
local_alias "len" => S.IsSequenceOfLength pairs

def tall : UnarySchema 2 where
  code := closedₛ treeTall_m (.bound 2) .newest

include Z

theoremₛ tall_iff (η : Env S 2) (v : S.Domain) : tall.denote η v ↔ Tall_d pairs (η.bound 1) v :=
  (tall.denote_iff η v).trans (treeTall_sat_l pairs Z.1 (η.push v) (.bound 2) .newest)

theoremₛ tall_pair (hw : S.IsOmega w) (f : perfect p) (hn : S.mem n w)
    (sc : S.SuccessorOf m n) (k : Pair_d pairs w B p q r) (h : High_d pairs w B n p) :
    High_d pairs w B m q ∧ High_d pairs w B m r := by
  obtain ⟨_,_,_,j,_,_,_,_,l',r'⟩ := k
  exact ⟨high_side Z hw f hn sc j l' h,high_side Z hw f hn sc j r' h⟩

theoremₛ high_meet (hw : S.IsOmega w) (f : perfect p) (g : perfect x) (h : perfect y)
    (j : Pair_d pairs w B p q r) (xq : S.MemberSubset x q) (yr : S.MemberSubset y r)
    (xz : S.MemberSubset x z) (yz : S.MemberSubset y z) (hz : High_d pairs w B n z) :
    High_d pairs w B n p := by
  obtain ⟨s,a,b,k,ha,hb,_,ne,⟨v,hv,d,c⟩,⟨u,hu,e,c'⟩⟩ := j
  have vx := contained Z hw f g c hv xq
  have uy := contained Z hw f h c' hu yr
  have sx := g.2.2.1.2 _ vx _ (f.2.2.1.1 _ k.1.1) (Fseq_end_d.subset_l pairs d)
  have sz : Split_d pairs w B z s := by
    refine ⟨xz _ sx,?_⟩
    intro i hi
    rcases digits_exhaust Z f.1 ha hb ne hi with rfl|rfl
    · exact ⟨v,xz _ vx,d⟩
    exact ⟨u,yz _ uy,e⟩
  intro t m i hi
  obtain ⟨l',p'⟩ := hz _ sz _ hi
  rcases stem_cone Z hw f k m.1 with ts|st
  · obtain rfl := k.2 _ m ts
    exact ⟨_,p'⟩
  exact ⟨_,promote st p'⟩

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
