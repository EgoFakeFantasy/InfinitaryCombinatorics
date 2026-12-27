import MorassTwoSiteLower

/-! # The internal graph of selected coordinates

A physical stage determines its abstract index, both tables and its
marked coordinate. Separate out the selected stages and then take the
function graph. Neither diagonal needs an external choice function.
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

structure SiteIndex (Z : M.Models ZF) (κ B P Γ H E N T J Y : M.Domain) : Prop
    extends SiteUnion Z κ B P Γ H E N T where
  selected : ∀ i, M.mem i J ↔ ∃ l D U x f, SiteAt_d P l D U i x f
  arrow : Arrow_d J N Y
  entry : ∀ i x, Rd_entry_d i x Y ↔ ∃ l D U f, SiteAt_d P l D U i x f

theoremₛ SiteUnion.index (ctx : SiteUnion Z κ B P Γ H E N T) :
    ∃ J Y, SiteIndex Z κ B P Γ H E N T J Y := by
  let I := pairs Z
  obtainₛ J, read := ⟪i ∈ H | ∃ l D U x f, SiteAt_d(P,l,D,U,i,x,f)⟫
  have sel i : M.mem i J ↔ ∃ l D U x f, SiteAt_d P l D U i x f := by
    refine (read _).trans ⟨And.right,fun w => ⟨?_,w⟩⟩
    obtain ⟨_,_,_,_,_,p⟩ := w
    exact ctx.inside p
  obtainₛ (point) Y, fn, hit := ⟪i ∈ J ↦ x ∈ N | ∃ l D U f, SiteAt_d(P,l,D,U,i,x,f)⟫ using I
  case value =>
    intro i ij
    obtain ⟨_,_,_,_,_,p⟩ := (sel _).mp ij
    refine ⟨_,ctx.below p,⟨_,_,_,_,p⟩,?_⟩
    rintro _ ⟨_,_,_,_,q⟩
    obtain rfl := ctx.same_time p q
    exact (p.eq q ctx.seq).2.2.2.1
  have entry i x : Rd_entry_d i x Y ↔ ∃ l D U f, SiteAt_d P l D U i x f := by
    refine (hit _ _).trans ⟨And.right,fun w => ⟨?_,w⟩⟩
    obtain ⟨_,_,_,_,p⟩ := w
    exact (sel _).mpr ⟨_,_,_,_,_,p⟩
  refine ⟨J,Y,ctx,sel,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,entry⟩
  intro i j x y ix jy
  obtain ⟨_,_,_,_,p⟩ := (entry _ _).mp ix
  obtain ⟨_,_,_,_,q⟩ := (entry _ _).mp jy
  exact ctx.order p q

end InfinitaryCombinatorics.Jensen.MorassTwo
