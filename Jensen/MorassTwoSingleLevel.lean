import MorassTwoSingleEnd

/-! # A single jump read on the upper embeddings

Require a level graph for each pair of chosen stages. Its domain
excludes the top of the source segment. The first moved level then
gives an actual ordinary lower arrow by the pivot theorem.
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

set_predicate ShiftLeg_d / morassTwoShiftLeg_m (U i j x y) in M :=
  ⟪∃ a A b B m f, Cell_d(U,i,a,A) ∧ Cell_d(U,j,b,B) ∧ Leg_d(U,i,j,m) ∧
    LevelMap_d(a,b,m,f) ∧ SingleGap_d(f,x,y)⟫

set_predicate Shift_d / morassTwoShift_m (U H N J P) in M :=
  ⟪Climb_d(H,N,J,P) ∧ ∀ i j x y, rd_entry0_sat_l(i,x,P) →
    rd_entry0_sat_l(j,y,P) → i ∈ j → ShiftLeg_d(U,i,j,x,y)⟫

theoremₛ ShiftLeg_d.pivot (l : ShiftLeg_d U i j x y) (ctx : UpperDiagram Z D N U H)
    (jh : M.mem j H) (xy : M.mem x y) :
    ∃ a A m d, Cell_d U i a A ∧ Leg_d U i j m ∧ Pivot_d D a m x y d := by
  obtain ⟨_,_,_,_,_,_,ci,_,leg,lev,step⟩ := l
  obtain ⟨_,p⟩ := ctx.first_move jh ci leg (.inr (lev.1.fn.bound_l step.2.1).1)
    (fun _ ux => lev.level (step.1 _ ux)) (lev.level step.2.1) xy
  exact ⟨_,_,_,_,ci,leg,p⟩

theoremₛ Shift_d.motion (h : Shift_d U H N J P) (v : Projects_d U V H) :
    SingleMotion_d V H N J P := by
  refine ⟨h.1,?_,?_⟩
  · intro i x ix
    have ih := h.1.2.1 _ (h.1.1.fn.bound_l ix).1
    obtain ⟨j,b,ij⟩ := h.1.2.2.1 _ ih
    obtain ⟨_,jy⟩ := h.1.1.get b
    obtain ⟨_,_,_,_,_,_,ci,_,_,lev,g⟩ := h.2 _ _ _ _ ix jy ij
    obtain ⟨_,c⟩ := v.2.1 _ ih _ _ ci
    exact ⟨_,_,c,(lev.1.fn.bound_l g.2.1).1⟩
  intro i a j b ij
  obtain ⟨x,ix⟩ := h.1.1.get a
  obtain ⟨y,jy⟩ := h.1.1.get b
  obtain ⟨_,_,_,_,m,f,ci,cj,leg,lev,g⟩ := h.2 _ _ _ _ ix jy ij
  exact ⟨f,(v.2.2 _ (h.1.2.1 _ b) _ ij _ _ _ _ ci cj _).mpr ⟨m,leg,lev⟩,x,y,ix,jy,g⟩

theoremₛ SingleMotion_d.shift (h : SingleMotion_d V H N J P)
    (ctx : Projection Z D N U V H) : Shift_d U H N J P := by
  refine ⟨h.1,?_⟩
  intro i j x y ix jy ij
  have a := (h.1.1.fn.bound_l ix).1
  have b := (h.1.1.fn.bound_l jy).1
  have jh := h.1.2.1 _ b
  obtain ⟨_,_,ci⟩ := ctx.up.1.cell (h.1.2.1 _ a)
  obtain ⟨_,_,cj⟩ := ctx.up.1.cell jh
  obtain ⟨_,g⟩ := h.2.2 _ a _ b ij
  obtain ⟨_,leg,lev⟩ := (ctx.view.2.2 _ jh _ ij _ _ _ _ ci cj _).mp g.1
  exact ⟨_,_,_,_,_,_,ci,cj,leg,lev,g.read h.1.1 ix jy⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
