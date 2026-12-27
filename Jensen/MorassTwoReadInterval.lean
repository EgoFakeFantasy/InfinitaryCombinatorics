import MorassTwoUpperGaps

/-! # Reading across an interval produced by a point action

At a continuous horizontal read x ↦ y, consider a target point
above every transported predecessor of y and at most the transported y.
Gap reflection implies that the image arrow hits this point and is
continuous at its preimage.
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


set_predicate ReadsCut_d / morassTwoReadsCut_m (f x y) in M :=
  ⟪rd_entry0_sat_l(x,y,f) ∧ ¬ ArrowGap_d(f,x)⟫

set_predicate PointInterval_d / morassTwoPointInterval_m (m j y t) in M :=
  ⟪(∃ z, Point_d(m,j,y,z) ∧ Le_d(t,z)) ∧
    ∀ w ∈ y, ∀ r, Point_d(m,j,w,r) → r ∈ t⟫

theoremₛ read_interval (Z : M.Models ZF) (af : Arrow_d a b f) (oa : M.IsOrdinal a)
    (ob : M.IsOrdinal b) (xy : Rd_entry_d x y f) (ty : Le_d t y)
    (clear : ∀ u v, Rd_entry_d u v f → Le_d u x → Le_d t v → ¬ ArrowGap_d f u) :
    ∃ u, ReadsCut_d f u t := by
  obtainₛ W, read := ⟪u ∈ a | ∃ v, rd_entry0_sat_l(u,v,f) ∧ Le_d(t,v)⟫
  have m := (read x).mpr ⟨(af.fn.bound_l xy).1,y,xy,ty⟩
  obtain ⟨u,n,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨_,m⟩
  obtain ⟨ua,v,uv,tv⟩ := (read _).mp n
  have ux : Le_d u x := by
    rcases oa.compare_eq_l Z.1 ua (af.fn.bound_l xy).1 with e|l|l
    · exact .inl e
    · exact .inr l
    exact (min _ m l).elim
  have no := clear _ _ uv ux tv
  refine ⟨u,?_,no⟩
  rcases tv with rfl|l
  · exact uv
  apply False.elim
  apply no
  refine ⟨_,uv,_,l,?_⟩
  intro r ru s rs
  exact Le_d.lt_of_not_rev Z (ob.mem (af.fn.bound_l rs).2)
    ((ob.mem (af.fn.bound_l uv).2).mem l)
    fun h => min _ ((read _).mpr ⟨(af.fn.bound_l rs).1,s,rs,h⟩) ru

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ read_missing (q : SquareLeg_d D a m i j u v f g)
    (reflects : ∀ t, ArrowGap_d g t → GapPreimage_d D m i f t)
    (miss : ¬ ∃ y, Label_d D j y ∧ Point_d m j y z)
    (tz : Rd_entry_d t z g) : ReadsCut_d g t z := by
  refine ⟨tz,?_⟩
  intro gap
  obtain ⟨x,xl,xt,_⟩ := reflects _ gap
  have jn := ctx.source q.1
  obtain ⟨y,xy⟩ := ctx.low.get jn q.2.1 xl
  have yl := (ctx.low.bounds jn q.2.1 xy).2
  obtain ⟨_,_,yz,_⟩ := ctx.em.fn.point q.1 q.2.2.2.1 yl
  obtain rfl := ctx.low.value (ctx.target q.1 q.2.2.2.1) (ctx.image q)
    (ctx.lift_point q xy xt yz) tz
  exact miss ⟨y,yl,yz⟩

theoremₛ read_across (q : SquareLeg_d D a m i j u v f g)
    (reflects : ∀ t, ArrowGap_d g t → GapPreimage_d D m i f t)
    (cut : ReadsCut_d f x y) (block : PointInterval_d m j y t) :
    ∃ w, ReadsCut_d g w t := by
  have jn := ctx.source q.1
  have vn := ctx.target q.1 q.2.2.2.1
  have l := ctx.image q
  have un := ctx.low.down vn l.1
  obtain ⟨_,_,cu⟩ := ctx.low.cell un
  obtain ⟨_,_,cv⟩ := ctx.low.cell vn
  have au := (ctx.low.row un cu).1
  have av := (ctx.low.row vn cv).1
  have g' := ctx.low.arrow vn cu cv l
  have ia : Le_d i a := .inr (ctx.old q)
  obtain ⟨xl,_⟩ := ctx.low.bounds jn q.2.1 cut.1
  obtain ⟨s,_,xs,_⟩ := ctx.em.fn.point ia q.2.2.1 xl
  obtain ⟨⟨z,yz,tz⟩,prior⟩ := block
  apply read_interval Z g' au av (ctx.lift_point q cut.1 xs yz) tz
  intro r w rw' rs tw gap
  obtain ⟨d,dl,dr,h⟩ := reflects _ gap
  obtain ⟨_,_,ci⟩ := ctx.low.cell (ctx.source ia)
  have i₀ := ctx.source ia
  rcases (ctx.low.row i₀ ci).1.compare_eq_l Z.1
      (ctx.low.point i₀ ci dl) (ctx.low.point i₀ ci xl) with eq|dx|xd
  · exact cut.2 (eq ▸ h)
  · obtain ⟨_,de⟩ := ctx.low.get jn q.2.1 dl
    have el := (ctx.low.bounds jn q.2.1 de).2
    obtain ⟨_,_,ew,_⟩ := ctx.em.fn.point q.1 q.2.2.2.1 el
    obtain rfl := g'.eq (ctx.lift_point q de dr ew) rw'
    exact tw.not_lt Z (av.mem (g'.fn.bound_l rw').2)
      (prior _ ((ctx.low.strict jn q.2.1 de cut.1).mp dx) _ ew)
  exact rs.not_lt Z (au.mem (g'.fn.bound_l (ctx.lift_point q cut.1 xs yz)).1)
    (ctx.em.2.1.2.2.1 _ _ _ _ _ ia xl dl xd xs dr)

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
