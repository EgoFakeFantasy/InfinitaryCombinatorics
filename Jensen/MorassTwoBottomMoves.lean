import MorassTwoPaddedMove
import MorassTwoColumnGap
import MorassTwoLevelProjection

/-! # Detect cofinal resets in the upper table

A reset can be read before taking any ordinary projection. It suffices
that some upper embedding sends level zero to the old endpoint.
The test only mentions the two rows and survives copying them.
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

set_predicate BottomMove_d / morassTwoBottomMove_m (U j r) in M :=
  ⟪Formula.satisfies_isSuccessor_iff(r,j) ∧ ∃ a A e m, Cell_d(U,j,a,A) ∧
    e ∈ a ∧ Formula.satisfies_isEmpty_iff(e) ∧ Leg_d(U,j,r,m) ∧ Level_d(m,e,a)⟫

set_predicate BottomMoves_d / morassTwoBottomMoves_m (U H) in M :=
  ⟪∀ i ∈ H, ∃ j ∈ H, i ∈ j ∧ ∃ r ∈ H, BottomMove_d(U,j,r)⟫

theoremₛ BottomMove_d.copy (h : BottomMove_d U j r) (c : Copies_d H U T)
    (jh : M.mem j H) (rh : M.mem r H) : BottomMove_d T j r := by
  obtain ⟨s,a,A,e,m,u,l,z,p,q⟩ := h
  exact ⟨s,a,A,e,m,(c _ jh _ _).mpr u,l,z,c.leg rh p,q⟩

theoremₛ TowerStep_d.bottom_move (h : TowerStep_d (pairs Z) κ D N U H j a e f E K T L b m)
    (src : Tower_d (pairs Z) κ D N U H j a) (zero : ∀ x, ¬ M.mem x e) :
    BottomMove_d T j H := by
  obtain ⟨_,_,_,_,_,hj,_,⟨A,c⟩,_⟩ := src
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,rt,_⟩,_,⟨_,ext⟩,_⟩ := h
  exact ⟨hj,a,A,e,m,(ext.1.1 _ hj.predecessor_mem _ _).mpr c,rt.1,zero,
    ext.2.2.1,rt.2.2.1.1⟩

theoremₛ PaddedMove_d.bottom_move (h : PaddedMove_d (pairs Z) κ D N U H j a i s q E K T L b t)
    (src : Tower_d (pairs Z) κ D N U H j a) : BottomMove_d T j H := by
  obtain ⟨⟨_,_,_,_,z,_,_,_,step⟩,_⟩ := h
  exact step.bottom_move src z

theoremₛ Projection.reset_at (ctx : Projection Z D N U V H) (st : Stage Z V L)
    (rh : M.mem r H) (rl : M.mem r L) (move : BottomMove_d U j r) :
    Reset_d V j r := by
  obtain ⟨s,a,A,e,m,c,ea,z,p,q⟩ := move
  obtain ⟨_,v⟩ := ctx.view.2.1 _ (ctx.ord.transitive _ rh _ s.predecessor_mem) _ _ c
  obtain ⟨_,_,b⟩ := ctx.up.1.cell rh
  obtain ⟨_,w⟩ := ctx.view.2.1 _ rh _ _ b
  obtain ⟨g,h,u⟩ := ctx.put rh c w p
  exact ⟨s,a,_,v,st.rigid_pause rl s v ea (fun _ _ => z _)
    ⟨s.predecessor_mem,_,_,w,h⟩ (u.entry ((ctx.row rh w).map c p) ea q)⟩

theoremₛ Projection.resets_at (ctx : Projection Z D N U V H) (st : Stage Z V L)
    (hl : M.mem H L) (moves : BottomMoves_d U H) : ResetsAt_d V H := by
  intro i ih
  obtain ⟨j,jh,ij,r,rh,m⟩ := moves _ ih
  exact ⟨j,jh,ij,r,rh,ctx.reset_at st rh (st.down hl rh) m⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
