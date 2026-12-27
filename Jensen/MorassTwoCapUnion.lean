import MorassTwoCapJoin

/-! # Covering levels, points and arrows at a limit

Three target values suffice: the source and target of a horizontal
map and the label of its moving point. A full lift that sees these
three values gives a preimage of the map. Points use just two values.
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

namespace CapRows
variable (ctx : CapRows Z D N U V H W K)
include ctx

theoremₛ three (top₀ : CapLimit Z V H k c C) (xc : Le_d x c) (yc : Le_d y c)
    (zc : Le_d z c) :
    ∃ i a A f m, Cell_d U i a A ∧ Leg_d U i k m ∧ Capped Z D N a c f c m ∧
      SeesCap M a c f x ∧ SeesCap M a c f y ∧ SeesCap M a c f z := by
  obtain ⟨_,jk⟩ := top₀.lim.2.1
  obtain ⟨_,_,cj⟩ := ctx.st.cell (ctx.st.down top₀.kh jk)
  obtain ⟨_,p,u⟩ := top₀.seen jk cj xc
  obtain ⟨_,_,_,_,_,ci,q,r,d,v,w⟩ := top₀.adjoin_two p yc zc
  have ih := ctx.st.down top₀.kh r.1
  obtain ⟨_,l,e⟩ := ctx.put_full top₀.kh ci top₀.cell r
  obtain ⟨_,ci'⟩ := ctx.cell ih ci
  exact ⟨_,_,_,_,_,ci',l,e,u.pull d (ctx.st.arrow ih cj ci q) e.cap.1
    (ctx.st.arrow top₀.kh cj top₀.cell p),v,w⟩

theoremₛ cover_levels (top₀ : CapLimit Z V H k c C) : LevelUnion_d U k c := by
  intro y yc
  obtain ⟨_,_,_,_,_,ci,l,e,⟨x,p⟩,_⟩ :=
    ctx.three top₀ (.inr yc) (.inl rfl) (.inl rfl)
  have xa := e.cap.reflect Z e.oa e.ob p .top yc
  exact ⟨_,l.1,_,_,_,ci,l,x,xa,(e.level (.inr xa)).mpr p⟩

theoremₛ cover_points (top₀ : CapLimit Z V H k c C) : PointUnion_d D U k c := by
  intro y v yc r
  have cn := ctx.bound _ top₀.kh _ _ top₀.cell
  have vy := (ctx.rows.label (yc.inside ctx.rows.ord cn)).mp r
  obtain ⟨_,_,_,_,_,ci,l,e,⟨x,p⟩,⟨u,q⟩,_⟩ :=
    ctx.three top₀ yc (vy.trans yc top₀.oc) (.inl rfl)
  have xa := e.cap.input p
  have lab := (ctx.rows.label (xa.inside ctx.rows.ord e.src)).mpr
    (e.cap.reflect_le Z e.oa e.ob q p vy)
  exact ⟨_,l.1,_,_,_,x,u,ci,l,xa,lab,(e.level xa).mpr p,(e.point xa lab).mpr q⟩

theoremₛ cover_arrows (top₀ : CapLimit Z V H k c C) : ArrowUnion_d D U k c := by
  intro u v t vc r
  have cn := ctx.bound _ top₀.kh _ _ top₀.cell
  obtain ⟨uv,z,uz,zv,d⟩ := (ctx.rows.arrow (vc.inside ctx.rows.ord cn)).mp r
  obtain ⟨_,_,_,_,_,ci,l,e,⟨x,p⟩,⟨y,q⟩,⟨w,s⟩⟩ :=
    ctx.three top₀ (.inr (vc.below top₀.oc uv)) vc (zv.trans vc top₀.oc)
  have ya := e.cap.input q
  have xy := e.cap.reflect Z e.oa e.ob p q uv
  have xw := e.cap.reflect_le Z e.oa e.ob p s uz
  have wy := e.cap.reflect_le Z e.oa e.ob s q zv
  obtain ⟨_,g⟩ := tip Z ctx.rows.ord ((e.cap.input p).inside ctx.rows.ord e.src)
    ((e.cap.input s).inside ctx.rows.ord e.src)
  have g₀ := (ctx.rows.arrow (ya.inside ctx.rows.ord e.src)).mpr ⟨xy,w,xw,wy,g⟩
  exact ⟨_,l.1,_,_,_,x,y,_,ci,l,ya,g₀,(e.level (e.cap.input p)).mpr p,
    (e.level ya).mpr q,(e.read ya g₀ g (p.proper Z (ya.below e.oa xy)) s).mpr d⟩

theoremₛ limit (top₀ : CapLimit Z V H k c C) : Limit_d D U k c := by
  refine ⟨?_,ctx.cover_levels top₀,ctx.cover_points top₀,ctx.cover_arrows top₀⟩
  intro i ik a A f g ci
  obtain ⟨_,p⟩ := ctx.old (ctx.st.down top₀.kh ik) ci
  exact ctx.join top₀ p

end CapRows

end InfinitaryCombinatorics.Jensen.MorassTwo
