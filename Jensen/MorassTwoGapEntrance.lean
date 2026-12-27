import MorassTwoGapReflection

/-! # Reflecting across the entrance of a right branch

No restriction is needed at a zero split. At a nonzero split, an
inclusion at the entrance suffices. Gaps of the induced action on
later point rows are allowed throughout.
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


set_predicate Reflective_d / morassTwoReflective_m (D a m) in M :=
  ⟪∀ j ∈ a, ∀ i u v e f t, SquareLeg_d(D,a,m,i,j,u,v,e,f) →
    ArrowGap_d(f,t) → GapPreimage_d(D,m,i,e,t)⟫

set_predicate FixedEntrance_d / morassTwoFixedEntrance_m (D c m) in M :=
  ⟪∀ i ∈ c, ∀ x, Label_d(D,c,x) → Point_d(m,c,x,x)⟫

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ at_fixed (q : SquareLeg_d D a m i j u v f g)
    (src : ∀ x, Label_d D i x → Point_d m i x x)
    (dst : ∀ y, Label_d D j y → Point_d m j y y)
    (gap : ArrowGap_d g t) (iu : i = u) : GapPreimage_d D m i f t := by
  subst u
  have vn := ctx.target q.1 q.2.2.2.1
  have jn := ctx.source q.1
  obtain ⟨y,ty,z,l,p⟩ := gap
  have lab := (ctx.low.bounds vn (ctx.image q) ty).1
  obtain ⟨_,tx⟩ := ctx.low.get jn q.2.1 lab
  have x₀ := (ctx.low.bounds jn q.2.1 tx).2
  obtain rfl := ctx.low.value vn (ctx.image q) ty (ctx.lift_point q tx (src _ lab) (dst _ x₀))
  refine ⟨t,lab,src _ lab,_,tx,z,l,?_⟩
  intro r rt w rw'
  obtain ⟨a',b'⟩ := ctx.low.bounds jn q.2.1 rw'
  exact p _ rt _ (ctx.lift_point q rw' (src _ a') (dst _ b'))

theoremₛ below_fixed (q : SquareLeg_d D a m i j u v f g)
    (fix : FixedBelow_d D c m) (oc : M.IsOrdinal c) (jc : M.mem j c) (gap : ArrowGap_d g t) :
    GapPreimage_d D m i f t := by
  have eq := ctx.em.image_eq q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    (fix.2.2 _ jc _ _ q.2.1)
  subst g
  obtain ⟨_,e,_⟩ := id gap
  have l := (ctx.low.bounds (ctx.source q.1) q.2.1 e).1
  exact ⟨t,l,fix.2.1 _ (oc.transitive _ jc _ q.2.1.1) _ l,gap⟩

theoremₛ crossing (q : SquareLeg_d D a m i j u v f g)
    (right : Right_d D a b c m) (fix : FixedEntrance_d D c m)
    (ic : M.mem i c) (cj : M.mem c j) (gap : ArrowGap_d g t) :
    GapPreimage_d D m i f t := by
  obtain ⟨_,_,_,_,l,r,mul,comp⟩ := ctx.factors q ic cj right.2.2.1.1
  have vn := ctx.target q.1 q.2.2.2.1
  have un := ctx.low.down vn (ctx.image q).1
  obtain ⟨_,_,cu⟩ := ctx.low.cell un
  obtain ⟨_,_,ca⟩ := ctx.low.cell ctx.src
  obtain ⟨_,_,cv⟩ := ctx.low.cell vn
  have al := ctx.low.arrow ctx.src cu ca (ctx.image l)
  have ar := ctx.low.arrow vn ca cv (ctx.image r)
  have ag := ctx.low.arrow vn cu cv (ctx.image q)
  obtain ⟨_,e,_⟩ := id gap
  obtain ⟨_,tz⟩ := al.get (ag.fn.bound_l e).1
  rcases gap.factors Z al ar ag (ctx.low.row vn cv).1 comp tz with left|last
  · have iu := ctx.em.level_eq (.inr (ctx.old q)) (right.2.1.1 _ ic) q.2.2.1
    exact ctx.reflect_first q l.2.1 r.2.1 mul
      (ctx.at_fixed l (right.2.1.2.1 _ ic) (fix _ ic) left iu)
  exact ctx.reflect_last q l r.2.1 mul tz
    (ctx.reflect_tail r right.2.2.1 (.inl rfl) last)

theoremₛ right (r : Right_d D a b c m) (fix : FixedEntrance_d D c m) :
    Reflective_d D a m := by
  intro j ja i u v f g t q gap
  have oa := ctx.low.ord.mem ctx.src
  have ia := ctx.old q
  rcases oa.compare_eq_l Z.1 ia r.1 with eq|ic|ci
  · exact ctx.reflect_tail q r.2.2.1 (.inl eq.symm) gap
  · rcases oa.compare_eq_l Z.1 ja r.1 with eq|jc|cj
    · subst j
      exact ctx.at_fixed q (r.2.1.2.1 _ ic) (fix _ ic) gap
        (ctx.em.level_eq (.inr ia) (r.2.1.1 _ ic) q.2.2.1)
    · exact ctx.below_fixed q r.2.1 (oa.mem r.1) jc gap
    exact ctx.crossing q r fix ic cj gap
  exact ctx.reflect_tail q r.2.2.1 (.inr ci) gap

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
