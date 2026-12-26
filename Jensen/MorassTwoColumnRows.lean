import MorassTwoLimitProjection

/-! # Choosing all point rows by a single replacement

All witnesses belong to the same object model. The second field
of a cell of R stores the column numbering. It does not yet store
a family of lower arrows.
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


set_predicate ColumnCell_d / morassTwoColumnCell_m (D U V H y w T) in M :=
  ⟪∃ p, Ancestors_d(V,H,y,p) ∧ ColumnRank_d(D,U,p,T,w)⟫

set_predicate ColumnRows_d / morassTwoColumnRows_m (D U V H θ R) in M :=
  ⟪Table_d(R,θ) ∧ ∀ y ∈ θ, ∀ w T, Cell_d(R,y,w,T) → ColumnCell_d(D,U,V,H,y,w,T)⟫

set_predicate AllMin_d / morassTwoAllMin_m (D U V H θ) in M :=
  ⟪∀ y ∈ θ, ∀ p, Ancestors_d(V,H,y,p) → ColumnMin_d(D,U,p)⟫

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ cell_rank (c : ColumnCell_d D U V H y w T) (m : Ancestors_d V H y p) :
    ColumnRank_d D U p T w := by
  obtain ⟨_,r,t⟩ := c
  exact r.eq m ctx.top ctx.hl ▸ t

theoremₛ same_cell (c : ColumnCell_d D U V H y w T) (d : ColumnCell_d D U V H y v S) :
    w = v ∧ T = S := by
  obtain ⟨_,r,t⟩ := c
  exact (t.unique Z (ctx.cell_rank d r)).symm

theoremₛ assemble (least : AllMin_d D U V H θ) : ∃ R, ColumnRows_d D U V H θ R := by
  let I := pairs Z
  obtainₛ X, _range, R, fn, read := ⟪y ∈ θ ↦ z | ∃ w T,
    kpair_sat_l(z,w,T) ∧ ColumnCell_d(D,U,V,H,y,w,T)⟫ using I
  case total =>
    intro y yt
    obtain ⟨p,m⟩ := ctx.path yt
    obtain ⟨T,w,t⟩ := (ctx.along m).enumerate (least _ yt _ m)
    obtain ⟨_,q⟩ := I.total w T
    exact ⟨_,w,T,q,p,m,t⟩
  case unique =>
    rintro y _ z z' ⟨_,_,q,c⟩ ⟨_,_,u,d⟩
    obtain ⟨rfl,rfl⟩ := ctx.same_cell c d
    exact kpair_unique_l M Z.1 q u
  have e {y w T} (c : Cell_d R y w T) : ColumnCell_d D U V H y w T := by
    obtain ⟨_,t,h⟩ := c
    obtain ⟨_,_,_,q,m⟩ := (read _ _).mp t
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h q
    exact m
  refine ⟨R,⟨?_,fun _ _ _ _ _ _ a b => ctx.same_cell (e a) (e b)⟩,fun _ _ _ _ => e⟩
  intro y yt
  obtain ⟨_,_,t⟩ := fn.2.2 _ yt
  obtain ⟨_,w,T,q,_⟩ := (read _ _).mp t
  exact ⟨w,T,_,t,q⟩

theoremₛ rows_iff : (∃ R, ColumnRows_d D U V H θ R) ↔ AllMin_d D U V H θ := by
  refine ⟨?_,ctx.assemble⟩
  rintro ⟨R,d,c⟩ y yt p m
  obtain ⟨_,_,cy⟩ := d.cell yt
  exact (ctx.cell_rank (c _ yt _ _ cy) m).min Z

theoremₛ rows (choice : M.Models ZFC) (hw : M.IsOmega ω) (bound : BoundedOmega_d ω H) :
    ∃ R, ColumnRows_d D U V H θ R :=
  ctx.assemble fun _ _ _ h => (ctx.along h).minimum choice hw bound

theoremₛ old (cols : ColumnRows_d D U V H θ R) (ih : M.mem i H)
    (ci : Cell_d U i a A) (xa : M.mem x a) (d : Cell_d D x w B) (c : Cell_d R x v T) :
    v = w ∧ ∀ u, Label_d D x u → AtColumn_d T i u u := by
  obtain ⟨_,m,r⟩ := cols.2 _ (ctx.lt ih ci xa) _ _ c
  exact (ctx.along m).constant_values (ctx.constant m ih ci xa) d r

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
