import MorassTwoTwinWindow

/-! # Keeping the two actual splits of a joint extension

The critical horizontal action of a delayed split is unique. This
lets the last-split witnesses found by the construction be used with
the simultaneous embedding already chosen for the marked comparisons.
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

theoremₛ LastPivot_d.match_action (a : LastPivot_d D U i j x y d)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (m₀ : ShiftAction_d D U i x j y g) : LastPivot_d D U i j x y g := by
  obtain ⟨_,_,ik,_,l,b,f,_,_,_,ck,cj,r⟩ := id a
  obtain ⟨_,_,ci,s⟩ := m₀.1.at_rows.2.1
  have act := ctx.right_action jh ik ci ck cj l r s b f
  exact act.unique m₀ ctx jh ▸ a

theoremₛ TwinStart_d.window (first : TwinStart_d D U i j x y z r f g p h s)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (xz : M.mem x z)
    (mark : RowMark_d D z τ p) (mid : RowMark_d D r τ h)
    (last : Change_d D U j r h k w q t) (split₀ : LastPivot_d D U i j x y a)
    (split₁ : LastPivot_d D U j k r w b) : TwinWindow_d D U i k x y z w f p := by
  obtain ⟨yr,⟨_,_,ci,za⟩,⟨_,_,cj,rb⟩,m,d,u,step,_,ch,pg,mul⟩ := first
  obtain ⟨l,act,_,ch'⟩ := last
  obtain ⟨n,next⟩ := act.witness ctx kh
  have jh := ctx.ord.transitive _ kh _ next.1.1
  refine ⟨xz,j,r,m,n,d,l,yr,step,pg.1,next,split₀.match_action ctx jh step.action,
    split₁.match_action ctx kh act,?_,?_⟩
  · intro v gap
    obtain ⟨_,e,_⟩ := ch.2.2.2 _ gap
    exact ⟨_,e⟩
  intro v gap
  obtain ⟨_,e,_⟩ := ch'.2.2.2 _ gap
  obtain ⟨_,_,cz,af⟩ := mark
  obtain ⟨_,_,cr,ag⟩ := mid
  have zn := ctx.low.down (ctx.bound _ (ctx.ord.transitive _ jh _ step.1.1) _ _ ci) za
  have rn := ctx.low.down (ctx.bound _ jh _ _ cj) rb
  obtain ⟨_,a',h'⟩ := mul.middle af.fn (pg.arrow ctx.low zn rn cz cr).fn ag.fn e
  exact ⟨_,_,a',pg.2.1 _ _ ⟨_,_,cz,(af.fn.bound_l a').2⟩ h'⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
