import MorassTwoFirstDifference

/-! # Reading first differences at points in the image

Naturality and injectivity in the target column reflect inequality
at a point with an antecedent. Strict increase then reflects minimality.
Only the existence of an antecedent needs a separate argument.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate DifferenceHit_d / morassTwoDifferenceHit_m (D m i t) in M :=
  ⟪∃ x, Label_d(D,i,x) ∧ Point_d(m,i,x,t)⟫

set_predicate TracksDifference_d / morassTwoTracksDifference_m (D a m) in M :=
  ⟪∀ j ∈ a, ∀ i u v f g e r t, SquareLeg_d(D,a,m,i,j,u,v,f,g) →
    SquareLeg_d(D,a,m,i,j,u,v,e,r) → FirstDifference_d(g,r,t) → DifferenceHit_d(D,m,i,t)⟫

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ differ_iff (p₀ : SquareLeg_d D a m i j u v f g)
    (p₁ : SquareLeg_d D a m i j u v e r)
    (lab : Label_d D i x) (pt : Point_d m i x t) :
    DifferAt_d g r t ↔ DifferAt_d f e x := by
  have jn := ctx.source p₀.1
  have vn := ctx.target p₀.1 p₀.2.2.2.1
  obtain ⟨y,xy⟩ := ctx.low.get jn p₀.2.1 lab
  obtain ⟨z,xz⟩ := ctx.low.get jn p₁.2.1 lab
  have yl := (ctx.low.bounds jn p₀.2.1 xy).2
  have zl := (ctx.low.bounds jn p₁.2.1 xz).2
  obtain ⟨c,_,yc,_⟩ := ctx.em.fn.point p₀.1 p₀.2.2.2.1 yl
  obtain ⟨d,_,zd,_⟩ := ctx.em.fn.point p₀.1 p₀.2.2.2.1 zl
  have tc := ctx.lift_point p₀ xy pt yc
  have td := ctx.lift_point p₁ xz pt zd
  constructor
  · rintro ⟨_,_,tk,tl,ne⟩
    obtain rfl := ctx.low.value vn (ctx.image p₀) tk tc
    obtain rfl := ctx.low.value vn (ctx.image p₁) tl td
    refine ⟨_,_,xy,xz,?_⟩
    intro eq
    subst z
    exact ne (ctx.em.point_eq p₀.1 yl yc zd)
  rintro ⟨_,_,xk,xl,ne⟩
  obtain rfl := ctx.low.value jn p₀.2.1 xk xy
  obtain rfl := ctx.low.value jn p₁.2.1 xl xz
  refine ⟨_,_,tc,td,?_⟩
  intro eq
  subst d
  exact ne (ctx.point_inj p₀.1 yl zl yc zd)

theoremₛ before (p₀ : SquareLeg_d D a m i j u v f g)
    (p₁ : SquareLeg_d D a m i j u v e r) (first : FirstDifference_d g r t)
    (lab : Label_d D i x) (pt : Point_d m i x t) : FirstDifference_d f e x := by
  refine ⟨(ctx.differ_iff p₀ p₁ lab pt).mp first.1,?_⟩
  intro y yx d
  obtain ⟨_,_,xy,_⟩ := id d
  have yl := (ctx.low.bounds (ctx.source p₀.1) p₀.2.1 xy).1
  have ia : Le_d i a := .inr (ctx.old p₀)
  obtain ⟨_,_,yh,_⟩ := ctx.em.fn.point ia p₀.2.2.1 yl
  exact first.2 _ (ctx.em.2.1.2.2.1 _ _ _ _ _ ia yl lab yx yh pt)
    ((ctx.differ_iff p₀ p₁ yl yh).mpr d)

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
