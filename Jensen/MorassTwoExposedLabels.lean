import MorassTwoExposedRows

/-! # Testing the range of a limit chart

The selected terminal maps cover the whole projected width. For a
single possible jump value, the test reduces to one ancestor path.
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

set_predicate OneJumpValue_d / morassTwoOneJumpValue_m (K e) in M :=
  ⟪∀ i f, rd_entry0_sat_l(i,f,K) → ∀ x y,
    rd_entry0_sat_l(x,y,f) → ArrowGap_d(f,x) → Same_d(y,e)⟫

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ terminal_cover (arrows : LimitArrows_d V H S R K)
    (small : ∀ i f, Rd_entry_d i f K → ∀ x y, Rd_entry_d x y f → ArrowGap_d f x → M.mem y T) :
    GapCover_d V H θ T := by
  intro z zt
  obtain ⟨_,h⟩ := ctx.last
  obtain ⟨_,l⟩ := ctx.lim.2.1
  obtain ⟨i,_,_,f,x,r,t⟩ := arrows.2.2.2.2 _ ⟨_,_,h,zt⟩ _ l
  exact ⟨i,f,x,(arrows.2.1 _ _ r).2,t,small _ _ r⟩

theoremₛ guide_cover (arrows : LimitArrows_d V H S R K)
    (front : GuideFront_d V H S R G K A B)
    (ran : ∀ x y, Rd_entry_d x y B → M.mem y T) : GapCover_d V H θ T := by
  apply ctx.terminal_cover arrows
  intro i f d x y e g
  obtain ⟨z,m⟩ := front.2.2.2.1 _ _ d _ g
  exact ran _ _ ((front.2.2.1 _ _).mpr ⟨i,f,x,d,m,e⟩)

theoremₛ single_iff (ln : M.IsLimitOrdinal N) (arrows : LimitArrows_d V H S R K)
    (one : OneJumpValue_d K e) (anc : Ancestors_d V H e p) :
    AllMin_d D U V H θ ↔ ColumnMin_d D U p := by
  obtainₛ T, single := ⟪{e}⟫
  have cov : GapCover_d V H θ T :=
    ctx.terminal_cover arrows fun _ _ r _ _ a g => (single _).mpr (one _ _ r _ _ a g)
  obtain ⟨_,l⟩ := ctx.lim.2.1
  obtain ⟨_,ix⟩ := anc.1.get l
  refine ⟨fun h => h _ (ctx.at_level anc ix) _ anc,fun h => (ctx.sparse_iff ln cov).mpr ?_⟩
  intro z _ d q b
  obtain rfl := d.only Z (e := e) (fun _ => (single _).mp)
  obtain rfl := b.eq anc ctx.top ctx.hl
  exact h

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
