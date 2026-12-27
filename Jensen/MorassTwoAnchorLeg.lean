import MorassTwoMarkPasting
import MorassTwoRailLaw

/-! # Following one horizontal map from the initial pair

A fixed initial pair code and one horizontal map determine its
representative wherever the two columns are followed together.
At the initial pair the representative is the map itself.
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

set_predicate AnchorLeg_d / morassTwoAnchorLeg_m (a r D U i x z e) in M :=
  ⟪Leg_d(D,x,z,e) ∧ ∃ E V j y g w q, PairCode_d(a,E,V,j,y,g,w,q) ∧
    ((Same_d(i,j) ∧ Same_d(x,y) ∧ Same_d(z,w) ∧ Same_d(e,r)) ∨
     Rung_d(D,U,j,y,w,r,i,x,z,e))⟫

namespace AnchorLeg_d
variable (p₀ : AnchorLeg_d a r D U i x z e)
include p₀

theoremₛ unique (ctx : UpperDiagram Z D N U H) (ih : M.mem i H)
    (q₀ : AnchorLeg_d a r D U i x z d) : e = d := by
  obtain ⟨_,_,_,_,_,_,_,_,p,b⟩ := p₀
  obtain ⟨_,_,_,_,_,_,_,_,q,c⟩ := q₀
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := p.eq q
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) i
  rcases b with ⟨rfl,_,_,u⟩|v
  · rcases c with ⟨_,_,_,h⟩|⟨_,_,_,m,_⟩
    · exact Eq.trans u (Eq.symm h)
    exact (ir m.1.1).elim
  rcases c with ⟨rfl,_⟩|w
  · obtain ⟨_,_,_,m,_⟩ := v
    exact (ir m.1.1).elim
  exact v.unique ctx ih w

theoremₛ advance (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (h : Rung_d D U i x z e j y w d) : AnchorLeg_d a r D U j y w d := by
  obtain ⟨_,_,_,_,_,_,_,_,p,b⟩ := p₀
  refine ⟨h.2.1,_,_,_,_,_,_,_,p,.inr ?_⟩
  rcases b with ⟨rfl,rfl,rfl,rfl⟩|v
  · exact h
  exact v.compose h ctx jh

theoremₛ carry (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
    (rail : Rail_d U i x z j y w m) (q₀ : AnchorLeg_d a r D U j y w d) :
    Rung_d D U i x z e j y w d := by
  obtain ⟨_,h⟩ := rail.carry ctx jh p₀.1
  exact (p₀.advance ctx jh h).unique ctx jh q₀ ▸ h

theoremₛ copy (ctx : UpperDiagram Z D N U H) (ih : M.mem i H) (zn : M.mem z N)
    (low : Copies_d N D F) (up : Copies_d H U V) : AnchorLeg_d a r F V i x z e := by
  obtain ⟨leg,_,_,_,_,_,_,_,p,b⟩ := p₀
  exact ⟨low.leg zn leg,_,_,_,_,_,_,_,p,b.imp_right (fun h => h.copy ctx ih low up)⟩

end AnchorLeg_d

end InfinitaryCombinatorics.Jensen.MorassTwo
