import MorassTwoPanelCritical
import MorassTwoKeepUpper
import MorassTwoAtlasLaw

/-! # Preserving the common initial diagram

Take the supremum of the proper upper endpoints inside the model.
Nothing requires the original lower diagram to stop exactly there.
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


namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ falls (o : OldLevel_d U H y) (xy : M.mem x y) : OldLevel_d U H x := by
  obtain ⟨i,ih,_,_,c,l⟩ := o
  exact ⟨i,ih,_,_,c,(ctx.up.ord ih c).transitive _ l _ xy⟩

theoremₛ original_end (ih : M.mem i H) (c : Cell_d U i a A) : OldLevel_d U H a := by
  obtain ⟨_,jh,ij⟩ := ctx.lim.2.2 _ ih
  obtain ⟨_,_,t⟩ := ctx.up.1.cell jh
  exact ⟨_,jh,_,_,t,(ctx.up.spans ctx.low ctx.ord ctx.bound _ jh _ ij _ _ _ _ c t).1⟩

theoremₛ old_segment : ∃ n, M.IsOrdinal n ∧
    (∀ y, M.mem y n ↔ OldLevel_d U H y) ∧ NarrowLevels_d U H n := by
  obtainₛ n, read := ⟪y ∈ N | OldLevel_d(U,H,y)⟫
  have m (y) : M.mem y n ↔ OldLevel_d U H y :=
    (read y).trans ⟨And.right,fun o => ⟨ctx.old_bound o,o⟩⟩
  refine ⟨n,?_,m,fun _ ih _ _ c => (m _).mpr (ctx.original_end ih c)⟩
  exact KP.ordinal_of_transitive_l (ZF.modelsKP Z)
    (fun _ yn _ xy => (m _).mpr (ctx.falls ((m _).mp yn) xy))
    (fun _ yn => ctx.low.ord.mem ((read _).mp yn).1)

end LimitProjection

namespace PanelLimit
variable (ctx : PanelLimit Z D N U V H L θ R E)
include ctx

theoremₛ old_stage (ord : M.IsOrdinal n) (scope : ∀ y, M.mem y n ↔ OldLevel_d U H y) :
    Stage Z E n := by
  have xt {x} (h : M.mem x n) : M.mem x θ := by
    obtain ⟨_,k,_,_,c,l⟩ := (scope _).mp h
    exact ctx.lt k c l
  refine ⟨ord,⟨fun _ m => ctx.cell (xt m),fun _ m _ _ _ _ => ctx.table.1.eq (xt m)⟩,?_⟩
  intro y yn w A c
  have o := (scope _).mp yn
  exact (ctx.low.row (ctx.old_bound o) ((ctx.previous o).mp c)).change
    fun _ xy _ _ => ctx.previous (ctx.falls o xy)

theoremₛ old_upper : Stages_d E U H := by
  obtain ⟨n,ord,scope,bd⟩ := ctx.old_segment
  exact (show LowerCopy Z D E n from
    ⟨ord,fun _ m _ _ => ctx.previous ((scope _).mp m)⟩).stages ctx.ord bd ctx.up

theoremₛ below (o : OldLevel_d U H y) (l : Le_d x y) : OldLevel_d U H x :=
  l.elim (fun e => e.symm ▸ o) (ctx.falls o)

theoremₛ previous_label (o : OldLevel_d U H y) : Label_d E y u ↔ Label_d D y u := by
  constructor <;> rintro ⟨_,_,c,m⟩
  · exact ⟨_,_,(ctx.previous o).mp c,m⟩
  exact ⟨_,_,(ctx.previous o).mpr c,m⟩

theoremₛ previous_leg (o : OldLevel_d U H y) : Leg_d E x y g ↔ Leg_d D x y g := by
  constructor <;> rintro ⟨l,_,_,c,m⟩
  · exact ⟨l,_,_,(ctx.previous o).mp c,m⟩
  exact ⟨l,_,_,(ctx.previous o).mpr c,m⟩

theoremₛ previous_crit (o : OldLevel_d U H y) (xy : M.mem x y) (c : Critical_d E x u) :
    Critical_d D x u := by
  obtain ⟨n,ord,scope,_⟩ := ctx.old_segment
  have cp : LowerCopy Z D E n := ⟨ord,fun _ m _ _ => ctx.previous ((scope _).mp m)⟩
  exact cp.back.crit ((scope _).mpr o) xy c

theoremₛ diagram_of_atlas (a₀ : Atlas_d E U A H θ) : Diagram_d E θ := by
  obtain ⟨n,ord,scope,bd⟩ := ctx.old_segment
  exact (show SourceAtlas Z E n U H A θ from
    ⟨ctx.old_stage ord scope,ctx.ord,ctx.target,bd,a₀⟩).diagram ctx.rows

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
