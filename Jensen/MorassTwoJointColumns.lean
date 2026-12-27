import MorassTwoPanelAncestor

/-! # Comparing two columns with a single old horizontal arrow

An individual ancestor need not respect the order. A common arrow at
one representative stage suffices to compare the two ancestors. Two
arrows agreeing at a common upper bound can also serve as this witness.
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

set_predicate JointAt_d / morassTwoJointAt_m (D a b u v) in M :=
  ⟪∃ e s t, Leg_d(D,a,b,e) ∧ rd_entry0_sat_l(s,u,e) ∧ rd_entry0_sat_l(t,v,e)⟫

set_predicate JointColumns_d / morassTwoJointColumns_m (D V H x y r s) in M :=
  ⟪∃ i a b u v, Rect_d(V,i,a,b,H,x,y) ∧ rd_entry0_sat_l(i,u,r) ∧
    rd_entry0_sat_l(i,v,s) ∧ JointAt_d(D,a,b,u,v)⟫

theoremₛ JointAt_d.below (u₀ : JointAt_d D a b u w) (v₀ : JointAt_d D a b v w)
    (st : Stage Z D N) (bn : M.mem b N) (uw : M.mem u w) : JointAt_d D a b u v := by
  obtain ⟨_,_,_,e,h,k⟩ := u₀
  obtain ⟨_,_,_,f',m,n⟩ := v₀
  exact ⟨_,_,_,f',(st.agree bn e f' k n).2 _ ((st.strict bn e h k).mpr uw) _ h,m⟩

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ across_order (ap : Ancestors_d V H x p) (aq : Ancestors_d V H y q)
    (ct : Column_d D U p t) (cl : Column_d D U p l)
    (cr : Column_d D U q r) (cs : Column_d D U q s)
    (one : ColumnAncestor_d D V H x y t r) (two : ColumnAncestor_d D V H x y l s)
    (joint : JointColumns_d D V H x y r s) : ColumnLt_d t l ↔ ColumnLt_d r s := by
  obtain ⟨i,a,b,u,v,sq,iu,iv,e,_,_,leg,h,k⟩ := joint
  have bn := ctx.original sq.right
  have ia := ap.hit ctx.top ctx.hl sq.left
  have src := ctx.along ap
  obtain ⟨_,cc,m⟩ := src.column ⟨_,ia,(ctx.low.bounds bn leg h).1⟩
  obtain ⟨_,cd,n⟩ := src.column ⟨_,ia,(ctx.low.bounds bn leg k).1⟩
  obtain rfl := ctx.across_unique ap aq ct cc cr one ⟨i,a,b,e,⟨sq,leg⟩,_,_,m,h,iu⟩
  obtain rfl := ctx.across_unique ap aq cl cd cs two ⟨i,a,b,e,⟨sq,leg⟩,_,_,n,k,iv⟩
  exact (src.test ct cl m n).trans
    ((ctx.low.strict bn leg h k).trans ((ctx.along aq).test cr cs iu iv).symm)

theoremₛ minimum_across (ap : Ancestors_d V H x p) (aq : Ancestors_d V H y q)
    (xy : M.mem x y) (src : ColumnMin_d D U p)
    (all : ∀ r, M.mem r X → Column_d D U q r) (ne : ∃ r, M.mem r X)
    (test : ∀ r s, M.mem r X → M.mem s X → ColumnLt_d r s → JointColumns_d D V H x y r s) :
    ∃ r, M.mem r X ∧ ∀ s, M.mem s X → ¬ ColumnLt_d s r := by
  obtain ⟨T,read⟩ := (ctx.along ap).column_set
  obtainₛ Y, add := ⟪t ∈ T | ∃ r ∈ X, ColumnAncestor_d(D,V,H,x,y,t,r)⟫
  have get₀ (r) (m : M.mem r X) : ∃ t, M.mem t Y ∧ ColumnAncestor_d D V H x y t r := by
    obtain ⟨_,c,w⟩ := ctx.column_ancestor ap aq (all _ m) xy
    exact ⟨_,(add _).mpr ⟨(read _).mpr c,r,m,w⟩,w⟩
  obtain ⟨_,m⟩ := ne
  obtain ⟨_,h,_⟩ := get₀ _ m
  have col t (a : M.mem t Y) := (read _).mp ((add _).mp a).1
  obtain ⟨_,n,min⟩ := src Y col ⟨_,h⟩
  obtain ⟨_,r,a,e⟩ := (add _).mp n
  refine ⟨r,a,?_⟩
  intro s b l
  obtain ⟨_,c,d⟩ := get₀ _ b
  exact min _ c ((ctx.across_order ap aq (col _ c) (col _ n) (all _ b) (all _ a)
    d e (test _ _ b a l)).mpr l)

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
