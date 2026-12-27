import MorassTwoTrackRule

/-! # Reading an internal sequence of partial solutions

Each recursive choice sees only the graph below its index. Every
comparison it makes survives reading the full graph.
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

namespace EntranceRun

theoremₛ read (Z : M.Models ZF) {l : Nat} {φ : BinarySchema l} {ρ : Env M l}
    (sat : ∀ R z, φ.denote ρ R z ↔ NextTrack_d (pairs Z) κ D U j a i X s R z)
    (run : M.IsRecursiveSequence (pairs Z) (φ.denote ρ) P H) :
    EntranceRun Z κ D U j a i X s P H := by
  refine ⟨run.1,?_⟩
  intro k kh
  obtain ⟨z,kz⟩ := (run.1.2.2 _).mp kh
  obtain ⟨R,r,u⟩ := run.2 _ kh _ kz
  obtain ⟨h,F,V,c,v,d,m,top,fix,act,prev⟩ := (sat _ _).mp u
  obtain rfl := d.eq Z.1 (r.isDomainOf run.1.2.2 (run.1.1.transitive _ kh))
  refine ⟨F,V,c,v,⟨z,kz,m⟩,top,fix,act,?_⟩
  intro _ l _ _ _ _ p
  exact prev _ l _ _ _ _ (p.restrict r l)

end EntranceRun

end InfinitaryCombinatorics.Jensen.MorassTwo
