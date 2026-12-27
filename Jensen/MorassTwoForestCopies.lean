import MorassTwoShiftWaiting
import MorassTwoForestPlan

/-! # Recovering an earlier source after unrelated branches

The last physical tower still sees every old marking. The vertex
that supplies the next comparison need not be the most recent one.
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

namespace SiteRun
variable (ctx : SiteRun Z κ B P Γ)
include ctx

theoremₛ before (p : SiteAt_d P r D U i x f) (q : SiteAt_d P l E V j y g)
    (rl : Le_d r l) : Le_d i j ∧ Keeps_d D U i E V := by
  rcases rl with rfl|rl
  · obtain ⟨rfl,rfl,rfl,_⟩ := p.eq q ctx.seq
    exact ⟨.inl rfl,Keeps_d.ident _ _ _⟩
  have a := ctx.link p q rl
  exact ⟨.inr a.1,a.2.1⟩

theoremₛ old_mark (p : SiteAt_d P r D U i x f) (q : SiteAt_d P l E V j y g)
    (rl : Le_d r l) (ok : M.IsOrdinal κ) (cr : Cell_d B r σ C) (cj : Cell_d V j b A) :
    M.mem x b ∧ RowMark_d E x σ f := by
  obtain ⟨ij,cp⟩ := ctx.before p q rl
  obtain ⟨top,_,⟨_,_,ci,xa⟩,mk⟩ := (ctx.state p).1
  obtain ⟨_,_,src,_⟩ := top.top ci
  obtain ⟨_,_,dst,_⟩ := (ctx.tower q).top cj
  have xn := (src.upper ok).low.down src.2.1.predecessor_mem xa
  have ab := (ctx.tower q).mono ij ((cp.1 _ (.inl rfl) _ _).mpr ci) cj
  exact ⟨ab.below (ok.mem dst.1) xa,(mk _ _ cr).copy (cp.copies src).1 xn⟩

end SiteRun

end InfinitaryCombinatorics.Jensen.MorassTwo
