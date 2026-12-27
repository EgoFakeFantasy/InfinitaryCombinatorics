import Formalizations.CHBracket.RowPatch

/-!
# A definable recursion invariant for two branches

We test cones at the final row, even for cuts below the fork. Thus a
limit step can use precisely the same test at every earlier index.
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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Line_d / lineRows_m (F K D V α a b u p q i r) in S using I :=
  ⟪∃ C x y, entry_sat_l(i,C,F) ∧ r ∈ C ∧ withinRows_sat_l(K,r) ∧
    Formula.satisfies_isRestriction_iff(x,p,i) ∧ Formula.satisfies_isRestriction_iff(y,q,i) ∧
    armRows_sat_l(D,V,a,x,r) ∧ armRows_sat_l(D,V,b,y,r) ∧
    (i ⊆ α → Formula.satisfies_isRestriction_iff(r,u,i))⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate More_d / moreRows_m (F K D V α a b u p q G r) in S using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,G) ∧ lineRows_sat_l(F,K,D,V,α,a,b,u,p,q,i,r) ∧
    (∀ j x, entry_sat_l(j,x,G) → Formula.satisfies_isRestriction_iff(x,r,j))⟫

include Z

theoremₛ restrict_arm (l : Row_link_d pairs i B R D V)
    (ha : S.mem a B) (hp : S.mem p B) (hr : S.mem r B)
    (f : Arm_d (S := S) D V a p r) : Arm_d (S := S) B R a p r :=
  ⟨(l.order _ _ hp hr).mp f.1,fun _ hx xr xa =>
    (l.order _ _ hx hp).mp (f.2 _ (l.mem _ hx)
      ((l.order _ _ hx hr).mpr xr) ((l.order _ _ hx ha).mpr xa))⟩

theoremₛ extend_arm (l : Row_link_d pairs i B R D V) (o : Cond_order_d S D V D)
    (ha : S.mem a B) (hp : S.mem p B) (hr : S.mem r B)
    (f : Arm_d (S := S) B R a p r) : Arm_d (S := S) D V a p r := by
  refine ⟨(l.order _ _ hp hr).mpr f.1,?_⟩
  intro x hx xr xa
  obtain ⟨y,hy,t⟩ := l.restrict _ hx
  have yr := l.mono _ _ _ _ hx (l.mem _ hr) t (self_restrict Z (l.rows _ hr)) xr
  have ya := l.mono _ _ _ _ hx (l.mem _ ha) t (self_restrict Z (l.rows _ ha)) xa
  exact o.trans _ _ _ hx (l.mem _ hy) (l.mem _ hp) (l.below _ _ hx t)
    ((l.order _ _ hy hp).mpr (f.2 _ hy yr ya))

theoremₛ first_arm (l : Row_link_d pairs i C T D V) (o : Cond_order_d S D V D)
    (ha : S.mem a D) (hu : S.mem u D) (au : Entry_d S a u V)
    (hx : S.mem x C) (hr : S.mem r C)
    (xa : S.IsRestrictionOf pairs x a i) (ru : S.IsRestrictionOf pairs r u i) :
    Arm_d (S := S) D V a x r :=
  ⟨(l.order _ _ hx hr).mpr (l.mono _ _ _ _ ha hu xa ru au),
    fun _ hy _ ya => o.trans _ _ _ hy ha (l.mem _ hx) ya (l.below _ _ ha xa)⟩

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
