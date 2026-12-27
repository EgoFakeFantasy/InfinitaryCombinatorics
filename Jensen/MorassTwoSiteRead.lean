import MorassTwoSiteLimit

/-! # Reading the transfinite sequence of sites

The recursion rule reads restrictions. Transport the entries along the
restriction in both directions to recover all pairwise comparisons and
the continuity clause in the final sequence.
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

theoremₛ SiteSequence_d.read (Z : M.Models ZF) {n : Nat} {φ : BinarySchema n} {ρ : Env M n}
    (sat : ∀ R z, φ.denote ρ R z ↔ NextSite_d (pairs Z) κ B D U i x f R z)
    (run : M.IsRecursiveSequence (pairs Z) (φ.denote ρ) P Γ) :
    SiteSequence_d (pairs Z) κ B D U i x f Γ P := by
  refine ⟨run.1,?_⟩
  intro h hg
  obtain ⟨z,hz⟩ := (run.1.2.2 _).mp hg
  obtain ⟨R,r,u⟩ := run.2 _ hg _ hz
  obtain ⟨_,E,V,j,y,g,d,m,top,⟨prev,lim⟩,first⟩ := (sat _ _).mp u
  obtain rfl := d.eq Z.1 (r.isDomainOf run.1.2.2 (run.1.1.transitive _ hg))
  refine ⟨E,V,j,y,g,⟨z,hz,m⟩,top,⟨?_,?_⟩,first⟩
  · intro _ lh _ _ _ _ _ p
    exact prev _ lh _ _ _ _ _ (p.restrict r lh)
  intro oh k kj
  obtain ⟨_,lh,_,_,_,_,_,p,ka⟩ := lim oh k kj
  exact ⟨_,lh,_,_,_,_,_,p.extend r,ka⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
