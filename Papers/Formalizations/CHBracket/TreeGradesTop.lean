import Formalizations.CHBracket.TreeGrades

/-!
# The recursion law for protected Sacks refinements

In the actual order, the ordered pair at the first splitting node
has join equal to its parent. Any join of refinements of the two
children is their literal union. It therefore realizes the same
ordered decomposition and inherits the next grade.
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
include Z

theoremₛ union_of_join (o : treeOrder) (hx : S.mem x A) (hy : S.mem y A)
    (j : Cuts.Join_d (S := S) A T x y z) : ∀ i, S.mem i z ↔ S.mem i x ∨ S.mem i y := by
  obtainₛ r,u := ⟪x ∪ y⟫
  have hr := Blend.tree_union Z o hx hy u
  have zr := j.2 _ hr ((o.edge _ _).mpr ⟨hx,hr,fun _ m => (u _).mpr (.inl m)⟩)
    ((o.edge _ _).mpr ⟨hy,hr,fun _ m => (u _).mpr (.inr m)⟩)
  exact fun i => ⟨fun h => (u _).mp (((o.edge _ _).mp zr).2.2 _ h),fun h => h.elim
    (((o.edge _ _).mp j.1.1).2.2 i) (((o.edge _ _).mp j.1.2.1).2.2 i)⟩

theoremₛ pair_join (hw : S.IsOmega w) (o : treeOrder) (hp : S.mem p A)
    (hq : S.mem q A) (hr : S.mem r A) (j : Pair_d pairs w B p q r) :
    Cuts.Join_d (S := S) A T q r p := by
  have f := ((o.cond _).mp hp).1
  have u := cover Z hw f j
  obtain ⟨s,a,b,_,_,_,_,ne,l,k⟩ := j
  have apart : Blend.Apart_d (S := S) A T q r := fun t ht tq tr =>
    separate Z hw f ((o.cond _).mp ht).1 l k ne
      (((o.edge _ _).mp tq).2.2) (((o.edge _ _).mp tr).2.2)
  obtain ⟨z,_,join⟩ := Blend.tree_join Z hw o hq hr apart
  have v := union_of_join Z o hq hr join
  have e := Z.1.eq_of_same_members _ _ (fun i => (v i).trans (u i).symm)
  exact e ▸ join

theoremₛ ascend_join (hw : S.IsOmega w) (o : treeOrder) (hp : S.mem p A)
    (hx : S.mem x A) (hy : S.mem y A)
    (d : S.SuccessorOf n m) (j : Pair_d pairs w B p q r)
    (l : Keeps_d pairs w B m q x) (k : Keeps_d pairs w B m r y)
    (u : Cuts.Join_d (S := S) A T x y z) :
    Pair_d pairs w B z x y ∧ Keeps_d pairs w B n p z :=
  ascend Z hw ((o.cond _).mp hp).1 ((o.cond _).mp hx).1 ((o.cond _).mp hy).1 d j l k
    (union_of_join Z o hx hy u)

theoremₛ glue (hw : S.IsOmega w) (o : treeOrder) (hp : S.mem p A)
    (hx : S.mem x A) (hy : S.mem y A) (d : S.SuccessorOf n m)
    (j : Pair_d pairs w B p q r) (l : Keeps_d pairs w B m q x)
    (k : Keeps_d pairs w B m r y) :
    ∃ z, S.mem z A ∧ Cuts.Join_d (S := S) A T x y z ∧
      Pair_d pairs w B z x y ∧ Keeps_d pairs w B n p z := by
  obtainₛ z,u := ⟪x ∪ y⟫
  have hz := Blend.tree_union Z o hx hy u
  have v := ascend Z hw ((o.cond _).mp hp).1 ((o.cond _).mp hx).1 ((o.cond _).mp hy).1
    d j l k u
  exact ⟨z,hz,pair_join Z hw o hz hx hy v.1,v⟩

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
