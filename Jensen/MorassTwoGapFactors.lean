import MorassTwoGapPivot
import MorassTwoCommonSuffix

/-! # Pulling a reflected gap through both factors

For the second factor a reflected break at an intermediate point
must come from the very same source point. The lifting lemma for
squares supplies this compatibility.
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


set_predicate LevelInterval_d / morassTwoLevelInterval_m (m i j u v) in M :=
  ⟪∀ w ∈ v, u ∈ w → ∃ k ∈ j, i ∈ k ∧ Level_d(m,k,w)⟫

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ reflect_first (q : SquareLeg_d D a m i j u v f g)
    (l : Map_d D i k e) (r : Map_d D k j h) (mul : Product_d e h f)
    (reflected : GapPreimage_d D m i e t) : GapPreimage_d D m i f t := by
  obtain ⟨x,xl,xt,gap⟩ := reflected
  have jn := ctx.source q.1
  have kn := ctx.low.down jn r.1
  obtain ⟨_,_,ci⟩ := ctx.low.cell (ctx.low.down kn l.1)
  obtain ⟨_,_,ck⟩ := ctx.low.cell kn
  obtain ⟨_,_,cj⟩ := ctx.low.cell jn
  exact ⟨x,xl,xt,gap.lift_first (ctx.low.arrow kn ci ck l)
    (ctx.low.arrow jn ck cj r) (ctx.low.arrow jn ci cj q.2.1) (ctx.low.row kn ck).1 mul⟩

theoremₛ reflect_last (q : SquareLeg_d D a m i j u v f g)
    (l : SquareLeg_d D a m i k u w e p) (r : Map_d D k j h) (mul : Product_d e h f)
    (tz : Rd_entry_d t z p) (reflected : GapPreimage_d D m k h z) :
    GapPreimage_d D m i f t := by
  obtain ⟨_,yl,yz,gap⟩ := reflected
  obtain ⟨x,xl,xt,xy⟩ := ctx.pull l tz yl yz
  have jn := ctx.source q.1
  have kn := ctx.low.down jn r.1
  obtain ⟨_,_,ci⟩ := ctx.low.cell (ctx.low.down kn l.2.1.1)
  obtain ⟨_,_,ck⟩ := ctx.low.cell kn
  obtain ⟨_,_,cj⟩ := ctx.low.cell jn
  exact ⟨x,xl,xt,gap.lift_last (ctx.low.arrow kn ci ck l.2.1)
    (ctx.low.arrow jn ck cj r) (ctx.low.arrow jn ci cj q.2.1) mul xy⟩

theoremₛ restrict_interval (q : SquareLeg_d D a m i j u v f g)
    (iv : LevelInterval_d m i j u v) (kj : M.mem k j)
    (kw : Level_d m k w) : LevelInterval_d m i k u w := by
  have oa := ctx.low.ord.mem ctx.src
  have ob := ctx.low.ord.mem ctx.dst
  have wv := ctx.em.2.1.2.1 _ _ _ _ kj q.1 kw q.2.2.2.1
  intro z zw uz
  obtain ⟨l,lj,il,lz⟩ := iv _ (((ctx.em.le q.1 q.2.2.2.1).ord ob).transitive _ wv _ zw) uz
  exact ⟨l,ctx.em.reflect_lt Z oa ob (.inr (q.1.below oa lj)) (.inr (q.1.below oa kj))
    lz kw zw,il,lz⟩

theoremₛ tail_interval (q : SquareLeg_d D a m i j u v f g)
    (tail : Tail_d c a b m) (ci : Le_d c i) : LevelInterval_d m i j u v := by
  have oa := ctx.low.ord.mem ctx.src
  have ob := ctx.low.ord.mem ctx.dst
  have ia : Le_d i a := .inr (ctx.old q)
  have au : Le_d a u := by
    rcases ci with rfl|l
    · exact .inl (ctx.em.level_eq ia tail.1 q.2.2.1)
    exact .inr (ctx.em.2.1.2.1 _ _ _ _ l ia tail.1 q.2.2.1)
  intro w wv uw
  have wb := (ctx.em.le q.1 q.2.2.2.1).below ob wv
  obtain ⟨k,_,ka,kw⟩ := tail.2 _ (.inr (au.inside (ob.mem wb) uw)) (.inr wb)
  exact ⟨k,ctx.em.reflect_lt Z oa ob ka q.1 kw q.2.2.2.1 wv,
    ctx.em.reflect_lt Z oa ob ia ka q.2.2.1 kw uw,kw⟩

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
