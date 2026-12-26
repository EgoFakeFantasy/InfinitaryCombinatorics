import MorassTwoUpperFactors

/-! # The unique lower arrow at the first moved level

Every upper embedding starts by acting as one left branch on an
initial segment, possibly the whole domain. At a limit, take a
common factor with a map covering the level in question. The last
factor is then rigid there, so induction is needed only for the
first factor.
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


set_predicate Pivot_d / morassTwoPivot_m (D a f x y e) in M :=
  ⟪Le_d(x,a) ∧ Level_d(f,x,y) ∧ Left_d(D,x,y,e,f)⟫

set_predicate UniquePivot_d / morassTwoUniquePivot_m (D a f) in M :=
  ⟪∃ x y e, Pivot_d(D,a,f,x,y,e) ∧ Le_d(a,y) ∧ Embedding_d(D,x,y,f) ∧
    ∀ u v t, Pivot_d(D,a,f,u,v,t) → Same_d(x,u) ∧ Same_d(y,v) ∧ Same_d(e,t)⟫

namespace UpperDiagram
variable (ctx : UpperDiagram Z D N U H)
include ctx

theoremₛ progress (kh : M.mem k H) (prev : ∀ j, M.mem j k → PointStepsAt_d D U j) :
    PointStepsAt_d D U k := by
  intro i ik a A f x y ci l xa fix xy
  obtain ⟨c,C,ck⟩ := ctx.stages.1.cell kh
  have row := ctx.stages.row kh ck
  have oa := ctx.stages.ord (ctx.ord.transitive _ kh _ ik) ci
  rcases limit_or_next Z (ctx.ord.mem kh) ik with lim|⟨j,s⟩
  · have xc := xa.inside (ctx.stages.ord kh ck) (ctx.grow kh ik ci ck)
    obtain ⟨_,_,_,_,_,ct,u,h⟩ := (row.limit lim).2.1 _ xc
    obtain ⟨j,jk,_,_,g,p,q,r,m,n,w,v⟩ :=
      ctx.stages.mixed Z ctx.ord kh lim ci ct l u
    obtain ⟨_,_,cj⟩ := ctx.stages.1.cell (ctx.ord.transitive _ kh _ jk)
    have t : LimitRow Z D U H k c C := ⟨ctx.stages,ctx.ord,kh,lim,ck⟩
    exact ctx.compose_step kh ci cj ck m r l w xa fix xy (prev _ jk)
      (.inr ((t.lift ct cj u n r v).level h))
  rcases pred_cases Z s ik with rfl|ij
  · exact (row.step s ci).point_step Z oa row ci l xa fix xy
  have jk := s.predecessor_mem
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell (ctx.ord.transitive _ kh _ jk)
  obtain ⟨_,_,m,r,w⟩ := (row.triple ij jk ci).2 _ l
  exact ctx.compose_step kh ci cj ck m r l w xa fix xy (prev _ jk) (.inl s)

theoremₛ point_steps (kh : M.mem k H) : PointStepsAt_d D U k := by
  obtainₛ X, read := ⟪j ∈ H | ¬ PointStepsAt_d(D,U,j)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨j,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨k,(read _).mpr ⟨kh,no⟩⟩
  obtain ⟨jh,bad⟩ := (read _).mp m
  exact bad (ctx.progress jh fun _ lj => Classical.byContradiction fun n =>
    min _ ((read _).mpr ⟨ctx.ord.transitive _ jh _ lj,n⟩) lj)

theoremₛ first_move (kh : M.mem k H) (ci : Cell_d U i a A) (l : Leg_d U i k f)
    (xa : Le_d x a) (fix : FixLevels_d x f) (h : Level_d f x y) (xy : M.mem x y) :
    ∃ e, Pivot_d D a f x y e := by
  obtain ⟨e,t,p⟩ := (ctx.point_steps kh _ l.1 _ _ _ _ _ ci l xa fix h).arrow Z xy
  exact ⟨e,xa,h,t,ctx.full_fixed kh ci l xa fix,p⟩

theoremₛ unique_pivot (kh : M.mem k H) (ci : Cell_d U i a A) (l : Leg_d U i k f) :
    UniquePivot_d D a f := by
  obtain ⟨c,C,ck⟩ := ctx.stages.1.cell kh
  have ih := ctx.ord.transitive _ kh _ l.1
  have em := (ctx.stages.row kh ck).map ci l
  have oa := ctx.stages.ord ih ci
  have oc := ctx.stages.ord kh ck
  have an' := ctx.bound _ ih _ _ ci
  have ac := ctx.grow kh l.1 ci ck
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  have no : ¬ Level_d f a a := fun t => ir _ (em.level_eq (.inl rfl) t em.2.1.1 ▸ ac)
  obtainₛ X, read := ⟪x ∈ N | Le_d(x,a) ∧ ¬ Level_d(f,x,x)⟫
  obtain ⟨x,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨a,(read _).mpr ⟨an',.inl rfl,no⟩⟩
  obtain ⟨xn,xa,bad⟩ := (read _).mp m
  have fix : FixLevels_d x f := fun u ux => Classical.byContradiction fun n =>
    min u ((read _).mpr ⟨ctx.low.down xn ux,.inr (xa.below oa ux),n⟩) ux
  obtain ⟨y,yc,h,_⟩ := em.fn.level xa
  have ay : Le_d a y := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa (yc.ord oc) with eq|p|ya
    · exact .inl eq
    · exact .inr p
    rcases xa with rfl|xa
    · exact (ir _ ((em.level_eq (.inl rfl) h em.2.1.1) ▸ oc.transitive _ ac _ ya)).elim
    have z := (ctx.old kh ci l xa ya h).1
    exact (bad (z.symm ▸ h)).elim
  have xy : M.mem x y := by
    rcases xa.trans ay (yc.ord oc) with e|p
    · exact (bad (e.symm ▸ h)).elim
    exact p
  obtain ⟨e,q⟩ := ctx.first_move kh ci l xa fix h xy
  refine ⟨x,y,e,q,ay,em.cut oa xa h,?_⟩
  rintro u v t ⟨ua,d,p⟩
  have eq : x = u := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (xa.ord oa) (ua.ord oa) with w|xu|ux
    · exact w
    · exact (bad (p.2.1.1 _ xu)).elim
    exact (ir _ ((em.level_eq ua d (fix _ ux)) ▸ p.1.1)).elim
  subst u
  have same := em.level_eq xa h d
  subst v
  have yn := yc.inside ctx.low.ord (ctx.bound _ kh _ _ ck)
  obtain ⟨_,_,cx⟩ := ctx.low.cell xn
  obtain ⟨_,_,cy⟩ := ctx.low.cell yn
  refine ⟨rfl,rfl,graph_eq Z (ctx.low.arrow yn cx cy q.2.2.1).fn
    (ctx.low.arrow yn cx cy p.1).fn ?_⟩
  intro z r s zr zs
  have lab := (ctx.low.bounds yn q.2.2.1 zr).1
  exact em.point_eq xa lab (q.2.2.2.2 _ _ lab zr) (p.2.2 _ _ lab zs)

end UpperDiagram

end InfinitaryCombinatorics.Jensen.MorassTwo
