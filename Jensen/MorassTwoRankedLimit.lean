import MorassTwoPanels

/-! # Representatives in a ranked limit

The internal rank table determines the point action at every ordinary
level map. Later representatives need no extra choice of transition.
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


set_predicate AtRow_d / morassTwoAtRow_m (R x i u v) in M :=
  ⟪∃ w T, Cell_d(R,x,w,T) ∧ AtColumn_d(T,i,u,v)⟫

structure RankedLimit (Z : M.Models ZF) (D N U V H L θ R : M.Domain) : Prop
    extends LimitProjection Z D N U V H L θ where
  cols : ColumnRows_d D U V H θ R

namespace RankedLimit
variable (ctx : RankedLimit Z D N U V H L θ R)
include ctx

theoremₛ get_row (xθ : M.mem x θ) : ∃ w T, Cell_d R x w T := ctx.cols.1.cell xθ

theoremₛ read (xθ : M.mem x θ) (c : Cell_d R x w T)
    (p₀ : AtRow_d R x i u v) : AtColumn_d T i u v := by
  obtain ⟨_,_,c',p'⟩ := p₀
  exact (ctx.cols.1.eq xθ c' c).2 ▸ p'

theoremₛ data_at (xθ : M.mem x θ) (c : Cell_d R x w T) :
    ∃ p, Ancestors_d V H x p ∧ ColumnRank_d D U p T w := ctx.cols.2 _ xθ _ _ c

theoremₛ row_ord (xθ : M.mem x θ) (c : Cell_d R x w T) : M.IsOrdinal w := by
  obtain ⟨_,_,k⟩ := ctx.data_at xθ c
  exact k.1

theoremₛ site (xθ : M.mem x θ) (h : AtRow_d R x i u v) :
    ∃ a, Edge_d V i a H x ∧ Label_d D a u := by
  obtain ⟨_,_,c,t⟩ := h
  obtain ⟨_,p,k⟩ := ctx.data_at xθ c
  obtain ⟨_,v₀,l⟩ := k.source t
  exact ⟨_,p.2 _ _ v₀,l⟩

theoremₛ source (s : Edge_d V i a H x) (h : AtRow_d R x i u v) :
    Label_d D a u := by
  obtain ⟨_,r,l⟩ := ctx.site (ctx.terminal s) h
  exact ctx.top.uniq ctx.hl r s ▸ l

theoremₛ target_mem (xθ : M.mem x θ) (c : Cell_d R x w T) (h : AtRow_d R x i u v) :
    M.mem v w := by
  obtain ⟨_,_,k⟩ := ctx.data_at xθ c
  exact k.target (ctx.read xθ c h)

theoremₛ target_label (xθ : M.mem x θ) (h : AtRow_d R x i u v) : Label_d R x v := by
  obtain ⟨_,_,c⟩ := ctx.get_row xθ
  exact ⟨_,_,c,ctx.target_mem xθ c h⟩

theoremₛ cover (xθ : M.mem x θ) (l : Label_d R x v) :
    ∃ i u, AtRow_d R x i u v := by
  obtain ⟨_,_,c,t⟩ := l
  obtain ⟨_,_,k⟩ := ctx.data_at xθ c
  obtain ⟨_,_,m⟩ := k.covers t
  exact ⟨_,_,_,_,c,m⟩

theoremₛ point (s : Edge_d V i a H x) (l : Label_d D a u) :
    ∃ v, AtRow_d R x i u v := by
  obtain ⟨_,_,c⟩ := ctx.get_row (ctx.terminal s)
  obtain ⟨_,p,k⟩ := ctx.data_at (ctx.terminal s) c
  obtain ⟨_,t⟩ := k.map (ctx.along p) (i := i) ⟨_,p.hit ctx.top ctx.hl s,l⟩
  exact ⟨_,_,_,c,t⟩

theoremₛ value (xθ : M.mem x θ) (h : AtRow_d R x i u v) (t : AtRow_d R x i u w) :
    v = w := by
  obtain ⟨_,_,c⟩ := ctx.get_row xθ
  obtain ⟨_,_,k⟩ := ctx.data_at xθ c
  exact k.single Z (ctx.read xθ c h) (ctx.read xθ c t)

theoremₛ injective (xθ : M.mem x θ) (h : AtRow_d R x i u v) (t : AtRow_d R x i w v) :
    u = w := by
  obtain ⟨_,_,c⟩ := ctx.get_row xθ
  obtain ⟨_,p,k⟩ := ctx.data_at xθ c
  exact k.injective (ctx.along p) (ctx.read xθ c h) (ctx.read xθ c t)

theoremₛ strict (xθ : M.mem x θ) (h : AtRow_d R x i u v) (t : AtRow_d R x i w z) :
    M.mem u w ↔ M.mem v z := by
  obtain ⟨_,_,c⟩ := ctx.get_row xθ
  obtain ⟨_,p,k⟩ := ctx.data_at xθ c
  exact k.strict (ctx.along p) (ctx.read xθ c h) (ctx.read xθ c t)

theoremₛ later (xθ : M.mem x θ) (h : AtRow_d R x i u v)
    (ij : M.mem i j) (jh : M.mem j H) : ∃ w, AtRow_d R x j w v := by
  obtain ⟨_,_,c,t⟩ := h
  obtain ⟨_,p,k⟩ := ctx.data_at xθ c
  obtain ⟨_,_,q⟩ := k.later (ctx.along p) t ij jh
  exact ⟨_,_,_,c,q⟩

theoremₛ follow (s : Edge_d V i a H x) (t : Edge_d V j b H x)
    (l : Leg_d U i j m) (a₀ : Level_d m a b) (d : AtRow_d R x i u v) (e : Point_d m a u w) :
    AtRow_d R x j w v := by
  have lab := ctx.source s d
  obtain ⟨_,_,c,g⟩ := d
  obtain ⟨_,p,k⟩ := ctx.data_at (ctx.terminal s) c
  exact ⟨_,_,c,k.move (ctx.along p) g
    ⟨_,_,_,p.hit ctx.top ctx.hl s,p.hit ctx.top ctx.hl t,l,a₀,lab,e⟩⟩

end RankedLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
