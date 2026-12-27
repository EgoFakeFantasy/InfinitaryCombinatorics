import MorassTwoTwinWindows

/-! # Well-foundedness for the entire projected front

At the second column only jumps supported strictly above the first
terminal coordinate need colours. This discharges the two tests using
the local split data and the ordered marks on the old tower.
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

theoremₛ TwinMarked_d.minimum (marked : TwinMarked_d D N U H J P Q A B δ γ)
    (front : TwinFront_d (pairs Z) κ D N U H J P Q L V θ ξ R K p q)
    (ln : M.IsLimitOrdinal N) : AllMin_d D U V H θ := by
  obtain ⟨shift,left,right,t,th,win⟩ := marked
  obtain ⟨start,arrows,_,end₀⟩ := front
  have ctx := (projectionAt_iff Z).mp start.1
  obtain ⟨_,_,_,ap,aq,tr,sr,_⟩ := id end₀
  obtain ⟨G,c⟩ := left.codes Z shift.1.1
  obtain ⟨F,d⟩ := right.codes Z shift.2.1
  have first := left.guide (ctx.along ap) tr c shift.1.2.1 shift.1.2.2.1
  have second := right.guide (ctx.along aq) sr d shift.1.2.1 shift.1.2.2.1
  obtain ⟨_,wn⟩ := ln.2.1
  exact ctx.twin_min ln arrows end₀ first second th wn
    (win.lower (ctx.along ap) left tr c) (win.higher ctx arrows end₀ shift right d)

end InfinitaryCombinatorics.Jensen.MorassTwo
