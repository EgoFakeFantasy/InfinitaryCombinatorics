import MorassTwoFoldOrder

/-! # Detecting the column order on a cofinal chain

The two minima transfer inside the model using separation. This works
without cardinal bounds, choice, or any condition on cofinality.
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

namespace Fold
variable (chain : Fold Z D N U V H p J S R)
include chain

theoremₛ column_minimum (h : CarrierMin_d D N S R) : ColumnMin_d D U p := by
  rintro A all ⟨r,ra⟩
  obtain ⟨P,paths⟩ := carriers_ex Z D N S R
  obtainₛ B, read := ⟪q ∈ P | ∃ s ∈ A, LinkedColumn_d(D,U,p,N,J,S,R,s,q)⟫
  have entry {s t} (sa : M.mem s A) (d : LinkedColumn_d D U p N J S R s t) : M.mem t B :=
    (read _).mpr ⟨(paths _).mpr d.carried,s,sa,d⟩
  obtain ⟨_,u⟩ := chain.from_column (all _ ra)
  obtain ⟨q,m,least⟩ := h B (fun _ b => (paths _).mp ((read _).mp b).1) ⟨_,entry ra u⟩
  obtain ⟨_,s,sa,a⟩ := (read q).mp m
  refine ⟨s,sa,?_⟩
  intro v va l
  obtain ⟨t,b⟩ := chain.from_column (all _ va)
  have below := (chain.comparison b a).mp l
  rcases least t (entry va b) with rfl|back
  · exact chain.line.asymm a.carried.path a.carried.path below below
  exact chain.line.asymm a.carried.path b.carried.path back below

theoremₛ minimum_iff : ColumnMin_d D U p ↔ CarrierMin_d D N S R :=
  ⟨chain.path_minimum,chain.column_minimum⟩

theoremₛ guide_iff : ColumnMin_d D U p ↔ ∃ α G, OrderGuide_d D S R α G :=
  chain.minimum_iff.trans (chain.line.gap_minimum_iff.trans chain.line.guide_iff.symm)

end Fold

end InfinitaryCombinatorics.Jensen.MorassTwo
