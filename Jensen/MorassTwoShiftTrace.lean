import MorassTwoShiftGraph

/-! # Recovering the action on the lower labels

Along an ancestor path extending the moving coordinates, every
pivot arrow has the prescribed action. The upper agreement and
composition laws therefore imply the full lower product law.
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

set_predicate Traces_d / morassTwoTraces_m (P p) in M :=
  ⟪∀ i x, rd_entry0_sat_l(i,x,P) → rd_entry0_sat_l(i,x,p)⟫

theoremₛ Climb_d.source (a : Climb_d H N J P) (Z : M.Models ZF) (oh : M.IsOrdinal H)
    (ix : Rd_entry_d i x P) (jx : Rd_entry_d j x P) : i = j := by
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) x
  rcases oh.compare_eq_l Z.1 (a.2.1 _ (a.1.fn.bound_l ix).1)
      (a.2.1 _ (a.1.fn.bound_l jx).1) with eq|ij|ji
  · exact eq
  · exact (ir ((a.1.strict ix jx).mp ij)).elim
  exact (ir ((a.1.strict jx ix).mp ji)).elim

theoremₛ ShiftArrow_d.rise (f₀ : ShiftArrow_d D U P x y f) (ctx : Along Z D N U V H p)
    (a : Climb_d H N J P) (tr : Traces_d P p)
    (ix : Rd_entry_d i x P) (jy : Rd_entry_d j y P) (uv : Rd_entry_d u v f) :
    Rise_d D U p i u j v := by
  have pt := (ctx.low.bounds (ctx.inside (tr _ _ jy)) f₀.leg uv).1
  obtain ⟨_,_,_,_,m,q,r,_,l,t⟩ := f₀
  obtain rfl := a.source Z ctx.ord ix q
  obtain rfl := a.source Z ctx.ord jy r
  exact ⟨x,y,m,tr _ _ ix,tr _ _ jy,l,t.2.1,pt,t.2.2.2.2 _ _ pt uv⟩

theoremₛ ShiftArrow_d.product (f₀ : ShiftArrow_d D U P x y f)
    (g₀ : ShiftArrow_d D U P y z g) (h₀ : ShiftArrow_d D U P x z h)
    (ctx : Along Z D N U V H p) (a : Climb_d H N J P) (tr : Traces_d P p)
    (ix : Rd_entry_d i x P) (jy : Rd_entry_d j y P) (kz : Rd_entry_d k z P) :
    Product_d f g h := by
  intro u v w uv vw
  obtain ⟨_,uy⟩ := ctx.low.get (ctx.inside (tr _ _ kz)) h₀.leg
    (ctx.low.bounds (ctx.inside (tr _ _ jy)) f₀.leg uv).1
  have r := ctx.compose (f₀.rise ctx a tr ix jy uv) (g₀.rise ctx a tr jy kz vw)
  exact ctx.rise_eq (h₀.rise ctx a tr ix kz uy) r ▸ uy

end InfinitaryCombinatorics.Jensen.MorassTwo
