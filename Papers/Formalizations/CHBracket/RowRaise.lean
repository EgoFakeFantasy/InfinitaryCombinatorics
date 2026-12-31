import Formalizations.CHBracket.TreeTransition
import Formalizations.CHBracket.CutJoin

/-!
# Passing a local join to a later row

When both conditions are already on the prefix row their arms are
tautological. Tail regularity then lifts minimality even against upper
bounds with nonempty tails.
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

include Z

theoremₛ raise_apart (l : Row_link_d pairs i B R D V) (hp : S.mem p B) (hq : S.mem q B)
    (f : Apart_d (S := S) B R p q) : Apart_d (S := S) D V p q := by
  intro x hx xp xq
  obtain ⟨y,hy,e⟩ := l.restrict _ hx
  exact f _ hy (l.mono _ _ _ _ hx (l.mem _ hp) e (self_restrict Z (l.rows _ hp)) xp)
    (l.mono _ _ _ _ hx (l.mem _ hq) e (self_restrict Z (l.rows _ hq)) xq)

theoremₛ raise_join (l : Row_link_d pairs i B R D V) (o : Cond_order_d S D V D)
    (hp : S.mem p B) (hq : S.mem q B) (hr : S.mem r B)
    (f : Cuts.Join_d (S := S) B R p q r) : Cuts.Join_d (S := S) D V p q r := by
  have pp := self_restrict Z (l.rows _ hp)
  have qq := self_restrict Z (l.rows _ hq)
  have rr := self_restrict Z (l.rows _ hr)
  have k : Fork B R p q r := ⟨hp,hq,hr,f.1.1,f.1.2.1,f.1.2.2.1,f.1.2.2.2⟩
  have a : Arm_d (S := S) D V p p r := ⟨(l.order _ _ hp hr).mpr k.le,fun _ _ _ t => t⟩
  have b : Arm_d (S := S) D V q q r := ⟨(l.order _ _ hq hr).mpr k.ge,fun _ _ _ t => t⟩
  have d := lift Z k l o (l.mem _ hp) (l.mem _ hq) (l.mem _ hr) pp qq rr a b
  refine ⟨⟨d.le,d.ge,d.apart,d.cover⟩,?_⟩
  intro s hs ps qs
  obtain ⟨x,hx,e⟩ := l.restrict _ hs
  have rx := f.2 _ hx (l.mono _ _ _ _ d.left hs pp e ps) (l.mono _ _ _ _ d.right hs qq e qs)
  exact least Z k l o d.left d.right d.root rr a b hs e rx ps qs

theoremₛ align (l : Row_link_d pairs i B R D V) (o : Cond_order_d S D V D)
    (hx : S.mem x B) (hy : S.mem y B) (hq : S.mem q D) (yq : S.IsRestrictionOf pairs y q i)
    (xy : Entry_d S x y R) (yx : Entry_d S y x R) :
    ∃ r, S.mem r D ∧ S.IsRestrictionOf pairs x r i ∧ Entry_d S r q V ∧ Entry_d S q r V := by
  obtain ⟨r,j⟩ := row_splice_exists_l S zf i x q
  obtain ⟨hr,rq,_⟩ := l.splice _ _ _ _ hq yq hx xy j
  have qx := o.trans _ _ _ hq (l.mem _ hy) (l.mem _ hx) (l.below _ _ hq yq)
    ((l.order _ _ hy hx).mpr yx)
  exact ⟨r,hr,⟨(l.rows _ hx).graph,row_splice_prefix_l (l.rows _ hx) j⟩,rq,
    l.splice_glb _ _ _ _ _ hq yq hx xy j hq (o.refl _ hq) qx⟩

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
