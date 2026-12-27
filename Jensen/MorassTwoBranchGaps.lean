import MorassTwoBranchHistory

/-! # Gaps survive transport between proper coordinates

An alternate horizontal map first differs at the skipped input and
takes a smaller value there. Carry both maps on the very same leg.
Their first difference supplies a gap in the image, even when the
entrance is not fixed. This gives preservation, not gap reflection.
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

theoremₛ Alternate_d.first_difference (alt : Alternate_d f e x)
    (st : Stage Z D N) (jn : M.mem j N) (p : Leg_d D i j f) (q : Leg_d D i j e) :
    FirstDifference_d f e x := by
  obtain ⟨y,xy,prev,below⟩ := alt
  obtain ⟨z,xz⟩ := st.get jn q (st.bounds jn p xy).1
  refine ⟨⟨_,_,xy,xz,?_⟩,?_⟩
  · intro eq
    subst z
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (below _ _ xz)
  rintro u ux ⟨_,_,uv,uw,ne⟩
  exact ne (st.value jn q (prev _ ux _ uv) uw)

theoremₛ GapFrame.push_gap (ctx : GapFrame Z D N a b m)
    (tracks : TracksDifference_d D a m) (ja : M.mem j a)
    (p : SquareLeg_d D a m i j u v f g)
    (pt : Point_d m i x t) (gap : ArrowGap_d f x) : ArrowGap_d g t := by
  have jn := ctx.source p.1
  have vn := ctx.target p.1 p.2.2.2.1
  obtain ⟨e,leg,alt⟩ := (alternate_iff ctx.low jn p.2.1).mp gap
  obtain ⟨r,img,h,_⟩ := ctx.em.fn.image p.1 p.2.2.1 p.2.2.2.1 leg
  have q : SquareLeg_d D a m i j u v e r := ⟨p.1,leg,p.2.2.1,p.2.2.2.1,h⟩
  obtain ⟨y,xy,_,below⟩ := id alt
  obtain ⟨lab,yl⟩ := ctx.low.bounds jn p.2.1 xy
  have first := (ctx.first_iff tracks ja p q lab pt).mp
    (alt.first_difference ctx.low jn p.2.1 leg)
  obtain ⟨_,xz⟩ := ctx.low.get jn leg lab
  have zl := (ctx.low.bounds jn leg xz).2
  obtain ⟨_,_,yc,_⟩ := ctx.em.fn.point p.1 p.2.2.2.1 yl
  obtain ⟨_,_,zd,_⟩ := ctx.em.fn.point p.1 p.2.2.2.1 zl
  have td := ctx.lift_point q xz pt zd
  refine ⟨_,ctx.lift_point p xy pt yc,_,
    ctx.em.2.1.2.2.1 _ _ _ _ _ p.1 zl yl (below _ _ xz) zd yc,?_⟩
  intro s st' w sw
  obtain ⟨z,sz⟩ := ctx.low.get vn img (ctx.low.bounds vn (ctx.image p) sw).1
  obtain rfl := Classical.byContradiction (fun ne : w ≠ z => first.2 _ st' ⟨_,_,sw,sz,ne⟩)
  exact (ctx.low.strict vn img sz td).mp st'

end InfinitaryCombinatorics.Jensen.MorassTwo
