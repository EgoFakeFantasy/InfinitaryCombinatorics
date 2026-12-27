import InfinitaryCombinatorics.Constructible.MorassTwoWideSource

/-! # Extending a tower to interpolate a prescribed order

The intermediate row has room for a complete copy of the
target above the old labels. Prescribe gaps there only at the
old anchors where the abstract embedding has a gap.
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

theoremₛ represented_cuts (Z : M.Models ZF) (data : Arrow_d u α t) : ∃ X, ExactCuts_d X t := by
  obtainₛ X, read := ⟪x ∈ u | ArrowGap_d(t,x)⟫
  refine ⟨X,fun x => ⟨fun p => ?_,fun l => ((read _).mp l).2⟩⟩
  obtain ⟨_,e,_⟩ := id p
  exact (read _).mpr ⟨(data.fn.bound_l e).1,p⟩

theoremₛ Tower_d.interpolate (src : Tower_d (pairs Z) κ D N U H h a) (base : Base Z ω κ)
    (root : Rooted_d U H) (ia : M.mem i a) (ci : Cell_d D i u A) (ak : M.mem α κ)
    (data : Arrow_d u α t) :
    ∃ E K T L k b m g, M.mem h k ∧ Tower_d (pairs Z) κ E K T L k b ∧
      Keeps_d D U h E T ∧ Interpolates_d E i b α t m g := by
  obtain ⟨X,gaps⟩ := represented_cuts Z data
  have sub : M.MemberSubset X u := by
    intro x e
    obtain ⟨_,a,_⟩ := (gaps x).mpr e
    exact (data.fn.bound_l a).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hk,last,p,ij,ci',cj,tail,leg,exact'⟩ :=
    src.shared_wide_row base root ia ci ak sub
  have same : SameGaps_d _ t := fun x => (exact' x).trans (gaps x).symm
  obtain ⟨_,_,out⟩ := order_fill (last.upper base.ord).low last.2.1.predecessor_mem ij
    ci' cj leg (base.ord.mem ak) data tail same
  exact ⟨_,_,_,_,_,_,_,_,hk,last,p,out⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
