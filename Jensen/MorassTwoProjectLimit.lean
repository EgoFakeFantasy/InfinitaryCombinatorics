import MorassTwoLiftTerminal
import MorassTwoContinuous

/-! # Preserving the projected map families at a limit

A prescribed extension of the induced diagram accepts a terminal
row over the original upper stages. On strict levels the projected
maps are exactly the specified ordinary maps. The lower endpoint
may alternatively be supplied by the ordinary direct union.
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


theoremₛ direct_row (st : Stage Z E θ) (lim : M.IsLimitOrdinal θ) (s : M.SuccessorOf J θ) :
    ∃ F, DirectLower_d E θ F ∧ Stage Z F J := by
  obtain ⟨Y,oy,sub⟩ := label_space st
  obtainₛ w, cut := ⟪x ∈ Y | ∃ i ∈ θ, Pt_d(E,i,x)⟫
  have read x : M.mem x w ↔ ∃ i, M.mem i θ ∧ Pt_d E i x := by
    refine (cut x).trans ⟨And.right,fun a => ⟨?_,a⟩⟩
    obtain ⟨_,l,m⟩ := a
    exact sub _ l _ m
  have ow : M.IsOrdinal w := by
    refine KP.ordinal_of_transitive_l (ZF.modelsKP Z) ?_ (fun _ m => oy.mem ((cut _).mp m).1)
    intro x xw y yx
    obtain ⟨i,it,_,_,c,xu⟩ := (read x).mp xw
    exact (read y).mpr ⟨i,it,_,_,c,(st.row it c).1.transitive _ xu _ yx⟩
  have row : UnionRow Z E θ w := ⟨⟨st,lim⟩,Initial.inclusions st,ow,read⟩
  obtain ⟨A,r⟩ := row.registry
  obtain ⟨F,add⟩ := append_row Z E θ w A
  exact ⟨F,⟨w,A,add,r⟩,add.stage st (row.at_registry r).1 s⟩

theoremₛ LimitProjection.successor_view (ctx : LimitProjection Z D N U V H L θ)
    (s : M.SuccessorOf G H) : Diagram_d V G := by
  have sub {i} (h : M.mem i G) : M.mem i L := by
    rcases pred_cases Z s h with rfl|ih
    · exact ctx.hl
    exact ctx.top.down ctx.hl ih
  exact ⟨⟨fun _ h => ctx.top.cell (sub h),fun _ h => ctx.top.diag.1.2 _ (sub h)⟩,
    fun _ h => ctx.top.diag.2 _ (sub h)⟩

namespace PanelRow
variable (ctx : PanelRow Z D N U V H L θ R E A F J)
include ctx

theoremₛ top_iff (resets : ResetsAt_d V H) (bd : Space F J W K)
    (last : LastTable F U A H θ K P T) (ih : M.mem i H) (ci : Cell_d U i a B) :
    Map_d V i H f ↔ ∃ m, Leg_d T i H m ∧ LevelMap_d a θ m f := by
  constructor
  · intro u
    obtain ⟨m,mk,t,v⟩ := ctx.lift_terminal resets bd ci u
    exact ⟨m,(last.top ctx.up.1 ih ci).mpr ⟨mk,t⟩,v⟩
  rintro ⟨_,l,v⟩
  exact ctx.projected_terminal ih ci ((last.top ctx.up.1 ih ci).mp l).2 v

theoremₛ projects (resets : ResetsAt_d V H) (bd : Space F J W K)
    (last : LastTable F U A H θ K P T) (s : M.SuccessorOf G H) : Projects_d T V G := by
  refine ⟨(ctx.successor_view s).1,?_,?_⟩
  · intro j jg b B t
    rcases pred_cases Z s jg with rfl|jh
    · obtain ⟨rfl,_⟩ := (last.add.2 _ _).mp t
      exact ctx.last
    exact ctx.view.2.1 _ jh _ _ ((last.add.1 _ jh _ _).mp t)
  intro j jg i ij a B b C ci cj f
  rcases pred_cases Z s jg with rfl|jh
  · obtain ⟨rfl,_⟩ := (last.add.2 _ _).mp cj
    exact ctx.top_iff resets bd last ij ((last.add.1 _ ij _ _).mp ci)
  have ih := ctx.ord.transitive _ jh _ ij
  rw [ctx.view.2.2 _ jh _ ij _ _ _ _ ((last.add.1 _ ih _ _).mp ci)
    ((last.add.1 _ jh _ _).mp cj) f]
  exact ⟨fun ⟨_,m,l⟩ => ⟨_,(last.before jh).mpr m,l⟩,
    fun ⟨_,m,l⟩ => ⟨_,(last.before jh).mp m,l⟩⟩

end PanelRow

end InfinitaryCombinatorics.Jensen.MorassTwo
