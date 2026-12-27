import MorassTwoChartPool

/-! # Unique canonical answers for each admissible key

The record includes both domain ordinals. Equality of two
keys forces all parameters to agree before applying the
uniqueness theorem for their interpolating graphs.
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

set_predicate ChartAnswer_d / morassTwoChartAnswer_m (u w α m z g) in M :=
  ⟪∃ σ β f t, TrackCode_d(z,σ,β,f,t) ∧ ReadyChart_d(u,α,m,σ,β,f,t) ∧
    PlacedMarks_d(u,β,w,α,m,f,t,g)⟫

theoremₛ ChartAnswer_d.key (p : ChartAnswer_d u w α m z g) :
    ChartKey_d u α m z := by
  obtain ⟨_,_,_,_,c,r,_⟩ := p
  exact ⟨_,_,_,_,c,r⟩

theoremₛ ChartAnswer_d.read (p : ChartAnswer_d u w α m z g)
    (c : TrackCode_d z σ β f t) : PlacedMarks_d u β w α m f t g := by
  obtain ⟨_,_,_,_,k,_,h⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := k.eq c
  exact h

theoremₛ ChartAnswer_d.unique (p : ChartAnswer_d u w α m z g)
    (q : ChartAnswer_d u w α m z h) (Z : M.Models ZF)
    (ou : M.IsOrdinal u) (ow : M.IsOrdinal w) (a : Arrow_d u w m) : g = h := by
  obtain ⟨_,_,_,_,c,r,e⟩ := p
  exact (r.marking Z ou).placed_unique ow a e (q.read c)

theoremₛ ChartKey_d.answer (p : ChartKey_d u α m z)
    (Z : M.Models ZF) (ou : M.IsOrdinal u) (ow : M.IsOrdinal w)
    (a : Roomy_d u w α m) : ∃ g, ChartAnswer_d u w α m z g := by
  obtain ⟨σ,β,f,t,c,r⟩ := p
  have ctx : Placing Z σ u β f t w α m :=
    ⟨r.marking Z ou,ow,r.2.2.1,a,r.2.2.2.2.2⟩
  obtain ⟨_,h⟩ := ctx.place
  exact ⟨_,σ,β,f,t,c,r,h⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
