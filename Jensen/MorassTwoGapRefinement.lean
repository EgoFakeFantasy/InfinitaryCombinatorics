import MorassTwoGapProducts

/-! # Refining an upper arrow together with a pair of points

At a limit the two points may lie on different levels. The common
last factor retains them both and factors the specified upper arrow.
The point comparison in that factor is absolute in both directions.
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


namespace LimitRow
variable (top : LimitRow Z D U H k c C)
include top

theoremₛ catch_two (ci : Cell_d U i a A) (l : Leg_d U i k f)
    (uc : Le_d u c) (vc : Le_d v c) (ut : Label_d D u t) (vs : Label_d D v s) :
    ∃ j b B p g, Cell_d U j b B ∧ Leg_d U i j p ∧ Leg_d U j k g ∧
      Through D a b c f p g ∧ HitPoint_d D b g u t ∧ HitPoint_d D b g v s := by
  have st := top.stages
  have lift := (st.row top.mem top.cell).limit top.lim
  obtain ⟨_,_,_,_,_,x,r,cu,lu,hu⟩ := lift.2.2.1 _ _ uc ut
  obtain ⟨_,_,_,_,_,y,w,cv,lv,hv⟩ := lift.2.2.1 _ _ vc vs
  obtain ⟨_,ok,_,_,_,_,_,po,eu,ev,s₁,s₂⟩ :=
    st.mixed Z top.ord top.mem top.lim cu cv lu lv
  obtain ⟨_,_,co⟩ := st.1.cell (top.ord.transitive _ top.mem _ ok)
  have hx := (top.lift cu co lu eu po s₁).point ⟨x,r,hu⟩
  have hy := (top.lift cv co lv ev po s₂).point ⟨y,w,hv⟩
  obtain ⟨j,jk,_,_,g,p,q,gj,pi,qo,w₁,w₂⟩ :=
    st.mixed Z top.ord top.mem top.lim ci co l po
  obtain ⟨b,B,cj⟩ := st.1.cell (top.ord.transitive _ top.mem _ jk)
  have through := top.lift co cj po qo gj w₂
  exact ⟨j,b,B,p,g,cj,pi,gj,top.lift ci cj l pi gj w₁,through.point hx,through.point hy⟩

end LimitRow

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ read_point (ia : Le_d i a) (iu : Level_d m i u)
    (hit : HitPoint_d D a m u t) : ∃ x, Label_d D i x ∧ Point_d m i x t := by
  obtain ⟨x,z,xa,l,h,p⟩ := hit
  obtain rfl := ctx.em.reflect_eq Z (ctx.low.ord.mem ctx.src) ia xa iu h
  exact ⟨z,l,p⟩

theoremₛ point_lt (ia : Le_d i a) (iu : Level_d m i u)
    (x₀ : Label_d D i x) (y₀ : Label_d D i y) (xt : Point_d m i x t) (ys : Point_d m i y s)
    (ts : M.mem t s) : M.mem x y := by
  have in' := ctx.source ia
  obtain ⟨_,_,ci⟩ := ctx.low.cell in'
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  rcases (ctx.low.row in' ci).1.compare_eq_l Z.1 (ctx.low.point in' ci x₀)
      (ctx.low.point in' ci y₀) with rfl|xy|yx
  · exact (ir _ (ctx.em.point_eq ia x₀ xt ys ▸ ts)).elim
  · exact xy
  have un := ctx.target ia iu
  obtain ⟨_,_,cu⟩ := ctx.low.cell un
  have ot := (ctx.low.row un cu).1.mem (ctx.low.point un cu (ctx.em.label ia iu x₀ xt))
  exact (ir _ (ot.transitive _ (ctx.em.2.1.2.2.1 _ _ _ _ _ ia y₀ x₀ yx ys xt) _ ts)).elim

theoremₛ pull_gap (q : SquareLeg_d D a m i j u v f g)
    (ty : Rd_entry_d t y g) (sy : M.mem s y)
    (prior : ∀ r, M.mem r t → ∀ w, Rd_entry_d r w g → M.mem w s)
    (hit : HitPoint_d D a m u t) (miss : HitPoint_d D a m v s) :
    GapPreimage_d D m i f t := by
  have ia : Le_d i a := .inr (ctx.old q)
  have jn := ctx.source q.1
  obtain ⟨x,xl,xt⟩ := ctx.read_point ia q.2.2.1 hit
  obtain ⟨z,zl,zs⟩ := ctx.read_point q.1 q.2.2.2.1 miss
  obtain ⟨w,xw⟩ := ctx.low.get jn q.2.1 xl
  have wl := (ctx.low.bounds jn q.2.1 xw).2
  obtain ⟨_,_,wy,_⟩ := ctx.em.fn.point q.1 q.2.2.2.1 wl
  obtain rfl := ctx.low.value (ctx.target q.1 q.2.2.2.1) (ctx.image q) ty (ctx.lift_point q xw xt wy)
  refine ⟨x,xl,xt,w,xw,z,ctx.point_lt q.1 q.2.2.2.1 zl wl zs wy sy,?_⟩
  intro r rx d rd
  obtain ⟨rl,dl⟩ := ctx.low.bounds jn q.2.1 rd
  obtain ⟨_,_,ru,_⟩ := ctx.em.fn.point ia q.2.2.1 rl
  obtain ⟨_,_,dv,_⟩ := ctx.em.fn.point q.1 q.2.2.2.1 dl
  exact ctx.point_lt q.1 q.2.2.2.1 dl zl dv zs
    (prior _ (ctx.em.2.1.2.2.1 _ _ _ _ _ ia rl xl rx ru xt) _ (ctx.lift_point q rd ru dv))

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
