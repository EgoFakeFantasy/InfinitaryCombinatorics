import Formalizations.CHBracket.CutJoin
import BinaryReal

/-!
# Joins and incompatible refinements in the Sacks factor

A finite union of perfect trees is perfect. If an extension of the
union has a node outside the first tree, its cone there is contained
in the second tree. This proves predensity as well as minimality.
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
open InfinitaryCombinatorics.CountableSupport.BinaryTree
local_alias "trees" => BinaryTree.Order pairs w B X A T false

include Z

theoremₛ tree_union (t : trees) (hp : S.mem p A) (hq : S.mem q A)
    (u : ∀ x, S.mem x r ↔ S.mem x p ∨ S.mem x q) : S.mem r A := by
  have f := ((t.cond p).mp hp).1
  have g := ((t.cond q).mp hq).1
  have a := f.2.2.1
  have b := g.2.2.1
  obtain ⟨o,ho,empty⟩ := f.2.2.2.1
  refine (t.cond _).mpr ⟨⟨f.1,f.2.1,⟨?_,?_⟩,
    ⟨o,(u _).mpr (.inl ho),empty⟩,?_⟩,fun h => Bool.noConfusion h⟩
  · exact fun x h => ((u x).mp h).elim (a.1 x) (b.1 x)
  · intro x hx y hy yx
    exact (u _).mpr (((u _).mp hx).imp (fun h => a.2 _ h _ hy yx) (fun h => b.2 _ h _ hy yx))
  intro x hx
  rcases (u _).mp hx with h | h
  · obtain ⟨z,hz,xz,d⟩ := f.2.2.2.2 _ h
    refine ⟨z,(u _).mpr (.inl hz),xz,?_⟩
    intro i hi
    obtain ⟨v,hv,e⟩ := d _ hi
    exact ⟨v,(u _).mpr (.inl hv),e⟩
  obtain ⟨z,hz,xz,d⟩ := g.2.2.2.2 _ h
  refine ⟨z,(u _).mpr (.inr hz),xz,?_⟩
  intro i hi
  obtain ⟨v,hv,e⟩ := d _ hi
  exact ⟨v,(u _).mpr (.inr hv),e⟩

theoremₛ tree_join (hw : S.IsOmega w) (t : trees) (hp : S.mem p A) (hq : S.mem q A)
    (apart : Apart_d (S := S) A T p q) :
    ∃ r, S.mem r A ∧ Cuts.Join_d (S := S) A T p q r := by
  obtainₛ r,u := ⟪p ∪ q⟫
  have hr := tree_union Z t hp hq u
  refine ⟨r,hr,⟨(t.edge _ _).mpr ⟨hp,hr,fun _ m => (u _).mpr (.inl m)⟩,
    (t.edge _ _).mpr ⟨hq,hr,fun _ m => (u _).mpr (.inr m)⟩,apart,?_⟩,?_⟩
  · intro x hx xr
    by_cases sub : S.MemberSubset x p
    · exact ⟨x,hx,(t.edge _ _).mpr ⟨hx,hx,fun _ m => m⟩,.inl ((t.edge _ _).mpr ⟨hx,hp,sub⟩)⟩
    obtain ⟨s,hs,no⟩ : ∃ s, S.mem s x ∧ ¬ S.mem s p := by
      exact Classical.byContradiction fun n =>
        sub (fun i hi => Classical.byContradiction fun j => n ⟨i,hi,j⟩)
    obtain ⟨y,hy,m⟩ := narrow Z hw t hx hs
    have yx : S.MemberSubset y x := fun _ j => ((m _).mp j).1
    have d := ((t.edge _ _).mp xr).2.2
    have sq := ((u _).mp (d _ hs)).resolve_left no
    have f := ((t.cond x).mp hx).1.2.2.1
    refine ⟨y,hy,(t.edge _ _).mpr ⟨hy,hx,yx⟩,.inr ((t.edge _ _).mpr ⟨hy,hq,?_⟩)⟩
    intro v hv
    rcases ((m _).mp hv).2 with vs | sv
    · exact ((t.cond q).mp hq).1.2.2.1.2 _ sq _ (f.1 _ (yx _ hv)) vs
    exact ((u _).mp (d _ (yx _ hv))).resolve_left fun j =>
      no (((t.cond p).mp hp).1.2.2.1.2 _ j _ (f.1 _ hs) sv)
  intro v hv pv qv
  exact (t.edge _ _).mpr ⟨hr,hv,fun i hi => ((u _).mp hi).elim
    (((t.edge _ _).mp pv).2.2 i) (((t.edge _ _).mp qv).2.2 i)⟩

theoremₛ tree_split (hw : S.IsOmega w) (t : trees) (hp : S.mem p A) :
    ∃ x, S.mem x A ∧ Entry_d S x p T ∧
      ∃ y, S.mem y A ∧ Entry_d S y p T ∧ Apart_d (S := S) A T x y := by
  have f := ((t.cond p).mp hp).1
  obtain ⟨o,i,_,io,bi⟩ := f.1
  obtain ⟨v,hv,_⟩ := f.2.2.2.1
  obtain ⟨z,_,_,d⟩ := f.2.2.2.2 _ hv
  obtain ⟨s,hs,_,n,vs⟩ := d o ((bi _).mpr (.inl io.predecessor_mem))
  obtain ⟨r,hr,_,m,vr⟩ := d i bi.predecessor_mem
  have eq := Structure.IsSequenceOfLength.length_eq Z.1 vs.prefix_sequence.2 vr.prefix_sequence.2
  subst m
  obtain ⟨x,hx,xp,k⟩ := fixes Z hw t hp hs vs.last_value
  obtain ⟨y,hy,yp,l⟩ := fixes Z hw t hp hr vr.last_value
  refine ⟨x,hx,xp,y,hy,yp,?_⟩
  intro a ha ax ay
  obtain ⟨u,hu,j,e⟩ := reaches Z hw t ha vs.predecessor_mem_omega
  have left := k _ (((t.edge _ _).mp ax).2.2 _ hu) _ e
  have right := l _ (((t.edge _ _).mp ay).2.2 _ hu) _ e
  exact KP.mem_irrefl_d kp i ((left.symm.trans right) ▸ io.predecessor_mem)

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
