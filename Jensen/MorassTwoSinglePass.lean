import MorassTwoSingleLevel

/-! # Completing the projection of an open tower past its old supremum

The ordinary diagram at the limit is an output. It has a new
coordinate N and selected terminal legs whose only jump value is N.
The proof never assumes that the lower rows already form a morass
at the new height.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ShiftFront_d / morassTwoShiftFront_m (κ D N U H J P L F θ R K p) in M using I :=
  ⟪SmallStart_d(κ,D,N,U,F,H,L,θ) ∧ LimitArrows_d(F,H,J,R,K) ∧
    MotionEnd_d(F,H,N,J,P,K,θ,p)⟫

theoremₛ OpenTower_d.reset_view (op : OpenTower_d (pairs Z) κ D N U H)
    (base : Base Z ω κ) (root : Rooted_d U H) (moves : BottomMoves_d U H) :
    ∃ V, Projects_d U V H ∧ Limit Z V H ∧ NarrowLevels_d V H κ ∧ ResetsAt_d V H := by
  obtain ⟨_,lim,nk,n,d,_,up,_,cof,_⟩ := op
  have low : Stage Z D N := ⟨n.1,d⟩
  obtain ⟨V,v,diag⟩ := up.project low lim.1 cof.1 root
  have ctx : Projection Z D N U V H := ⟨low,lim.1,up,cof.1,v⟩
  have st : Limit Z V H := ⟨⟨lim.1,diag⟩,lim⟩
  have width : NarrowLevels_d V H κ := by
    intro i ih a A ci
    obtain ⟨_,c⟩ := ctx.cell ih ci
    exact base.ord.transitive _ nk _ (cof.1 _ ih _ _ c)
  have resets : ResetsAt_d V H := by
    intro i ih
    obtain ⟨j,jh,ij,r,rh,b⟩ := moves _ ih
    exact ⟨j,jh,ij,r,rh,ctx.reset_at st.toStage rh rh b⟩
  exact ⟨V,v,st,width,resets⟩

theoremₛ OpenTower_d.marked_view (op : OpenTower_d (pairs Z) κ D N U H)
    (moves : BottomMoves_d U H) (suc : M.SuccessorOf L H) (v : Projects_d U V H)
    (e : MarkedEnd_d κ V H J R L F K) (tk : M.mem θ κ) (c : ∃ B, Cell_d F H θ B) :
    SmallStart_d (pairs Z) κ D N U F H L θ := by
  obtain ⟨hk,lim,_,n,d,small,up,_,cof,light⟩ := op
  have top : ProjectionAt_d D N U F H L θ :=
    ⟨n.1,d,lim,up,cof.1,v.copy_view e.1.1.2.2.1,KP.successor_isOrdinal (ZF.modelsKP Z)
      lim.1 suc,e.1.1.2.1,suc.predecessor_mem,c⟩
  exact ⟨top,((projectionAt_iff Z).mp top).bottom_iff.mp moves,hk,tk,small,light⟩

theoremₛ OpenTower_d.shift_front (op : OpenTower_d (pairs Z) κ D N U H)
    (base : Base Z ω κ) (root : Rooted_d U H) (moves : BottomMoves_d U H)
    (motion : Shift_d U H N J P) (suc : M.SuccessorOf L H) :
    ∃ F θ R K p, ShiftFront_d (pairs Z) κ D N U H J P L F θ R K p := by
  obtain ⟨V,v,st,width,resets⟩ := op.reset_view base root moves
  obtain ⟨R,F,K,θ,p,_,e,tk,m⟩ :=
    (motion.motion v).complete st base op.1 op.2.2.2.1.1 width resets suc
  exact ⟨F,θ,R,K,p,op.marked_view moves suc v e tk m.1,e.1.2.1,m⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
