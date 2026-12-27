import MorassTwoGapRefinement

/-! # Gap reflection along an upper diagram

Nonzero entrances are inclusions. The zero entrances are arbitrary.
To reflect a gap at a limit, catch just its input and a skipped point
in one last factor, and apply the earlier result on its prefix.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


namespace UpperDiagram
variable (ctx : UpperDiagram Z D N U H)
include ctx

theoremₛ limit_reflection (ln : M.IsLimitOrdinal N) (kh : M.mem k H)
    (lim : M.IsLimitOrdinal k) (prev : ∀ j, M.mem j k → ReflectiveAt_d D U j) :
    ReflectiveAt_d D U k := by
  intro i ik a A m ci l j ja x u v f g t q gap
  obtain ⟨c,C,ck⟩ := ctx.stages.1.cell kh
  have top : LimitRow Z D U H k c C := ⟨ctx.stages,ctx.ord,kh,lim,ck⟩
  have cn := ctx.bound _ kh _ _ ck
  have frame : GapFrame Z D N a c m :=
    ⟨ctx.low,ln,ctx.bound _ (ctx.ord.transitive _ kh _ ik) _ _ ci,cn,
      (ctx.stages.row kh ck).map ci l⟩
  obtain ⟨y,ty,s,sy,prior⟩ := gap
  have vn := frame.target q.1 q.2.2.2.1
  obtain ⟨tl,yl⟩ := ctx.low.bounds vn (frame.image q) ty
  obtain ⟨_,_,cv⟩ := ctx.low.cell vn
  have sl : Label_d D v s :=
    ⟨_,_,cv,(ctx.low.row vn cv).1.transitive _ (ctx.low.point vn cv yl) _ sy⟩
  have xa : Le_d x a := .inr (frame.old q)
  obtain ⟨w,b,B,p,r,cw,pi,rk,vh,ht,hs⟩ := top.catch_two ci l (frame.em.le xa q.2.2.1)
    (frame.em.le q.1 q.2.2.2.1) tl sl
  have bn := ctx.bound _ (ctx.ord.transitive _ kh _ rk.1) _ _ cw
  have last : GapFrame Z D N b c r := ⟨ctx.low,ln,bn,cn,vh.last⟩
  obtain ⟨_,_,_,left,right⟩ := vh.split_leg q
  obtain ⟨_,_,rt,r₀⟩ := last.pull_gap right ty sy prior ht hs
  obtain ⟨z,zl,zr,before⟩ := prev _ rk.1 _ pi.1 _ _ _ ci pi _ ja _ _ _ _ _ _ left r₀
  exact ⟨z,zl,vh.eq.2.1 _ _ _ _ _ xa zl left.2.2.1 zr rt,before⟩

theoremₛ reflect_step (ln : M.IsLimitOrdinal N) (entrances : GoodEntrances_d D U H)
    (kh : M.mem k H) (prev : ∀ j, M.mem j k → ReflectiveAt_d D U j) :
    ReflectiveAt_d D U k := by
  intro i ik a A f ci l
  rcases limit_or_next Z (ctx.ord.mem kh) ik with lim|⟨j,s⟩
  · exact ctx.limit_reflection ln kh lim prev _ ik _ _ _ ci l
  obtain ⟨c,C,ck⟩ := ctx.stages.1.cell kh
  have cn := ctx.bound _ kh _ _ ck
  have row := ctx.stages.row kh ck
  have ih := ctx.ord.transitive _ kh _ ik
  rcases pred_cases Z s ik with rfl|ij
  · exact (entrances _ kh _ ik s _ _ _ _ ci ck).reflective ctx.low ln
      (ctx.bound _ ih _ _ ci) cn row s ci l
  have jk := s.predecessor_mem
  have jh := ctx.ord.transitive _ kh _ jk
  obtain ⟨b,B,cj⟩ := ctx.stages.1.cell jh
  obtain ⟨g,h,m,n,q⟩ := (row.triple ij jk ci).2 _ l
  have tr : Through D a b c f g h := ⟨ctx.stages.ord ih ci,
    (ctx.stages.row jh cj).map ci m,row.map cj n,row.map ci l,q⟩
  exact tr.reflective (prev _ jk _ ij _ _ _ ci m)
    ((entrances _ kh _ jk s _ _ _ _ cj ck).reflective ctx.low ln
      (ctx.bound _ jh _ _ cj) cn row s cj n)

theoremₛ reflective (ln : M.IsLimitOrdinal N) (entrances : GoodEntrances_d D U H)
    (kh : M.mem k H) : ReflectiveAt_d D U k := by
  obtainₛ X, read := ⟪j ∈ H | ¬ ReflectiveAt_d(D,U,j)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨j,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨k,(read _).mpr ⟨kh,no⟩⟩
  obtain ⟨jh,bad⟩ := (read _).mp m
  exact bad (ctx.reflect_step ln entrances jh fun _ lj => Classical.byContradiction fun n =>
    min _ ((read _).mpr ⟨ctx.ord.transitive _ jh _ lj,n⟩) lj)

end UpperDiagram

set_predicate UpperGapLaw_d / morassTwoUpperGapLaw_m () in M :=
  ⟪∀ D N U H, Formula.satisfies_isLimitOrdinal_iff(N) → Diagram_d(D,N) →
    Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) → NarrowLevels_d(U,H,N) →
    GoodEntrances_d(D,U,H) → ∀ k ∈ H, ReflectiveAt_d(D,U,k)⟫

def upperGapLaw : Sentence := ⟨morassTwoUpperGapLaw_m,morassTwoUpperGapLaw_m_freeClosed⟩

theoremₛ upperGapLaw_models (Z : M.Models ZF) : M.SatisfiesSentence upperGapLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoUpperGapLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U H ln d oh s bound good k kh
  have ctx : UpperDiagram Z D N U H := ⟨⟨ln.1,d⟩,oh,s,bound⟩
  exact ctx.reflective ln good kh

theoremₛ upperGapLaw_derives : Derives ZF upperGapLaw :=
  of_models .extensionality fun _ => upperGapLaw_models

theoremₛ upperGapLaw_in_L_derives : Derives ZF (inL upperGapLaw) :=
  in_L _ fun _ h => upperGapLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
