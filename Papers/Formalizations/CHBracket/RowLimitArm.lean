import Formalizations.CHBracket.RowTrackUnion

/-!
# Recovering a branch at a limit

The order on a limit row is tested on all its proper restrictions.
Testing the lower half of a branch first requires projecting the test
condition to the limit row itself.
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

theorem cut_mem (l : Row_link_d I i C T D V) (hp : S.mem p D)
    (r : S.IsRestrictionOf I x p i) : S.mem x C := by
  obtain ⟨y,hy,e⟩ := l.restrict _ hp
  exact e.eq P.z.1 r ▸ hy

theorem compare_limit (d : P.Row κ D V) (c : P.Row i C T)
    (m : S.IsRestrictionOf I H P.G i) (lim : Row_limit_d I true P.ω i F H i C T)
    (hx : S.mem x C) (hy : S.mem y C)
    (test : ∀ j, S.mem j i → ∀ v w, S.IsRestrictionOf I v x j →
      S.IsRestrictionOf I w y j → Entry_d S v w V) : Entry_d S x y V := by
  have l := final_link c d
  refine (l.order _ _ hx hy).mpr ((lim.relation _ _).mpr ⟨hx,hy,?_⟩)
  intro j R e v w vx wy
  obtain ⟨ji,r⟩ := (m.2 _ _).mp e
  have ji' := P.it.1.conditions.1.transitive _ (P.index c) _ ji
  obtain ⟨B,b⟩ := (P.it.1.conditions.2.2 _).mp ji'
  have n := final_link (show P.Row j B R from ⟨b,r⟩) d
  exact (n.order _ _ (cut_mem (P := P) n (l.mem _ hx) vx)
    (cut_mem (P := P) n (l.mem _ hy) wy)).mp (test _ ji _ _ vx wy)

theorem limit_arm (d : P.Row κ D V) (c : P.Row i C T)
    (m : S.IsRestrictionOf I H P.G i) (lim : Row_limit_d I true P.ω i F H i C T)
    (hx : S.mem x C) (hr : S.mem r C)
    (past : ∀ j, S.mem j i → ∃ v w, S.IsRestrictionOf I v x j ∧
      S.IsRestrictionOf I w r j ∧ Arm_d (S := S) D V a v w) :
    Arm_d (S := S) D V a x r := by
  have l := final_link c d
  have o := (P.stable d).1.order
  refine ⟨compare_limit d c m lim hx hr ?_,?_⟩
  · intro j ji v w vx wr
    obtain ⟨v',w',e,f,k⟩ := past _ ji
    exact e.eq P.z.1 vx ▸ f.eq P.z.1 wr ▸ k.1
  intro z hz zr za
  obtain ⟨y,hy,yz⟩ := l.restrict _ hz
  refine o.trans _ _ _ hz (l.mem _ hy) (l.mem _ hx) (l.below _ _ hz yz)
    (compare_limit d c m lim hy hx ?_)
  intro j ji t v ty vx
  have sub := (P.it.1.conditions.1.mem (P.index c)).transitive.memberSubset ji
  obtain ⟨v',w,e,wr,f⟩ := past _ ji
  have eq := e.eq P.z.1 vx
  subst v'
  obtain ⟨B,R,h⟩ := P.row (P.it.1.conditions.1.transitive _ (P.index c) _ ji)
  have k := final_link h d
  have tz := ty.comp_l yz sub
  have ht := cut_mem (P := P) k hz tz
  have hv := cut_mem (P := P) k (l.mem _ hx) vx
  have zw := o.trans _ _ _ hz (l.mem _ hr)
    (k.mem _ (cut_mem (P := P) k (l.mem _ hr) wr)) zr (k.below _ _ (l.mem _ hr) wr)
  exact (k.order _ _ ht hv).mpr (k.mono _ _ _ _ hz (k.mem _ hv) tz
    (self_restrict P.z (k.rows _ hv)) (f.2 _ hz zw za))

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
