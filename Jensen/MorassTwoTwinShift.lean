import MorassTwoTwinEnd
import MorassTwoShiftRows
import MorassTwoTwinLaw

/-! # Reading two moves on the upper diagram

The hypothesis asks for an upper leg at each pair of sites. Projecting
and lifting the level maps loses no information about this requirement.
The first coordinate still supplies ordinary horizontal pivot arrows.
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

set_predicate TwinLink_d / morassTwoTwinLink_m (U i j x y z w) in M :=
  ⟪∃ a A c C e h, Cell_d(U,i,a,A) ∧ Cell_d(U,j,c,C) ∧ Leg_d(U,i,j,e) ∧
    LevelMap_d(a,c,e,h) ∧ TwinGap_d(h,x,y,z,w)⟫

set_predicate TwinShift_d / morassTwoTwinShift_m (U H N J P Q) in M :=
  ⟪Climb_d(H,N,J,P) ∧ Arrow_d(J,N,Q) ∧ ∀ i j x y z w,
    rd_entry0_sat_l(i,x,P) → rd_entry0_sat_l(j,y,P) →
    rd_entry0_sat_l(i,z,Q) → rd_entry0_sat_l(j,w,Q) → i ∈ j →
      TwinLink_d(U,i,j,x,y,z,w)⟫

theoremₛ TwinChange_d.link (h₀ : TwinChange_d D U i j x y z w f g p q s t) :
    TwinLink_d U i j x y z w := h₀.level

theoremₛ TwinShift_d.motion (h : TwinShift_d U H N J P Q) (v : Projects_d U V H) :
    TwinMotion_d V H N J P Q := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i j x y z w ix jy iz jw ij
  obtain ⟨_,_,_,_,_,f,ci,cj,leg,l,g⟩ := h.2.2 _ _ _ _ _ _ ix jy iz jw ij
  have jh := h.1.2.1 _ (h.1.1.fn.bound_l jy).1
  exact ⟨f,(v.2.2 _ jh _ ij _ _ _ _ ci cj _).mpr ⟨_,leg,l⟩,g⟩

theoremₛ TwinMotion_d.shift (h : TwinMotion_d V H N J P Q)
    (ctx : Projection Z D N U V H) : TwinShift_d U H N J P Q := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i j x y z w ix jy iz jw ij
  have jh := h.1.2.1 _ (h.1.1.fn.bound_l jy).1
  obtain ⟨_,_,ci⟩ := ctx.up.1.cell (h.1.2.1 _ (h.1.1.fn.bound_l ix).1)
  obtain ⟨_,_,cj⟩ := ctx.up.1.cell jh
  obtain ⟨_,m,g⟩ := h.2.2 _ _ _ _ _ _ ix jy iz jw ij
  obtain ⟨_,leg,l⟩ := (ctx.view.2.2 _ jh _ ij _ _ _ _ ci cj _).mp m
  exact ⟨_,_,_,_,_,_,ci,cj,leg,l,g⟩

theoremₛ TwinShift_d.pivots (h : TwinShift_d U H N J P Q)
    (ctx : UpperDiagram Z D N U H) : PivotRun_d D U H N J P := by
  refine ⟨h.1,?_⟩
  intro i j x y ix jy ij
  obtain ⟨_,iz⟩ := h.2.1.get (h.1.1.fn.bound_l ix).1
  obtain ⟨_,jw⟩ := h.2.1.get (h.1.1.fn.bound_l jy).1
  obtain ⟨_,_,_,_,_,_,ci,_,leg,l,g⟩ := h.2.2 _ _ _ _ _ _ ix jy iz jw ij
  have jh := h.1.2.1 _ (h.1.1.fn.bound_l jy).1
  have xy := g.2.2.2.1
  obtain ⟨_,p⟩ := ctx.first_move jh ci leg (.inr (l.1.fn.bound_l xy).1)
    (fun _ ux => l.level (g.2.2.1 _ ux)) (l.level xy) ((h.1.1.strict ix jy).mp ij)
  exact ⟨_,_,_,_,ci,leg,p⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
