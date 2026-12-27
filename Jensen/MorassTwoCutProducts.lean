import MorassTwoReadInterval

/-! # Factoring continuous readings

A reading of a composite at a point is continuous precisely when
both successive readings are continuous. The factorization and the
midpoint are taken from one and the same horizontal triangle.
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


namespace ReadsCut_d
variable (cut : ReadsCut_d f x y)
include cut

theoremₛ split (st : Stage Z D N) (jn : M.mem j N)
    (left : Map_d D i k l) (right : Map_d D k j r)
    (map : Map_d D i j f) (mul : Product_d l r f) :
    ∃ s, ReadsCut_d l x s ∧ ReadsCut_d r s y := by
  obtain ⟨s,p,q⟩ := st.mid jn left right map mul cut.1
  have kn := st.down jn right.1
  obtain ⟨_,_,ci⟩ := st.cell (st.down jn map.1)
  obtain ⟨_,_,ck⟩ := st.cell kn
  obtain ⟨_,_,cj⟩ := st.cell jn
  have al := st.arrow kn ci ck left
  have ar := st.arrow jn ck cj right
  have af := st.arrow jn ci cj map
  exact ⟨s,⟨p,fun g => cut.2 (g.lift_first al ar af (st.row kn ck).1 mul)⟩,
    q,fun g => cut.2 (g.lift_last al ar af mul p)⟩

theoremₛ product (next : ReadsCut_d g y z) (st : Stage Z D N) (jn : M.mem j N)
    (left : Map_d D i k f) (right : Map_d D k j g)
    (map : Map_d D i j h) (mul : Product_d f g h) : ReadsCut_d h x z := by
  refine ⟨mul _ _ _ cut.1 next.1,?_⟩
  intro gap
  have kn := st.down jn right.1
  obtain ⟨_,_,ci⟩ := st.cell (st.down jn map.1)
  obtain ⟨_,_,ck⟩ := st.cell kn
  obtain ⟨_,_,cj⟩ := st.cell jn
  exact (gap.factors Z (st.arrow kn ci ck left) (st.arrow jn ck cj right)
    (st.arrow jn ci cj map) (st.row jn cj).1 mul cut.1).elim cut.2 next.2

theoremₛ raise (st : Stage Z D N) (jn : M.mem j N) (map : Map_d D i j f)
    (ik : M.mem i k) (kj : M.mem k j) :
    ∃ r s, Map_d D k j r ∧ ReadsCut_d r s y := by
  obtain ⟨_,r,l,m,t⟩ := st.factor jn ik kj map
  obtain ⟨s,_,h⟩ := cut.split st jn l m map t
  exact ⟨r,s,m,h⟩

end ReadsCut_d

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ read_tail (q : SquareLeg_d D a m i j u v f g)
    (r : Right_d D a b c m) (ci : Le_d c i)
    (h : ReadsCut_d f x y) (xt : Point_d m i x t) (ys : Point_d m j y s) :
    ReadsCut_d g t s := by
  refine ⟨ctx.lift_point q h.1 xt ys,?_⟩
  intro gap
  obtain ⟨d,l,dt,h'⟩ := ctx.reflect_tail q r.2.2.1 ci gap
  have lab := (ctx.low.bounds (ctx.source q.1) q.2.1 h.1).1
  exact h.2 (ctx.point_inj (.inr (ctx.old q)) l lab dt xt ▸ h')

theoremₛ read_at_split (q : SquareLeg_d D a m i c i a f g)
    (r : Right_d D a b c m) (entry : Map_d D c a d) (first : First_d D c d m)
    (h : ReadsCut_d f x y) (e : ReadsCut_d d y z) : ReadsCut_d g x z := by
  have cn := ctx.source q.1
  have prod : Product_d f d g := by
    intro u v w uv vw
    obtain ⟨ul,vl⟩ := ctx.low.bounds cn q.2.1 uv
    exact ctx.lift_point q uv (r.2.1.2.1 _ q.2.1.1 _ ul) (first _ _ vl vw)
  exact h.product e ctx.low ctx.src q.2.1 entry (ctx.image q) prod

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
