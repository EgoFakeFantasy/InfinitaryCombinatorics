import InfinitaryCombinatorics.Constructible.MorassTwoAllEntrances
import MorassTwoInterpolationLaw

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
  obtain ⟨F,R,W,J,l,c,j,v,B,r,hl,mid,p,ij,jc,cj,tail⟩ := src.wide_row base ak ia ci
  have ci' := ((p.copies src).1 _ ((src.upper base.ord).low.down src.2.1.predecessor_mem ia)
    _ _).mpr ci
  have st := (mid.upper base.ord).low
  have jR := st.down mid.2.1.predecessor_mem jc
  have uv := st.point jR cj (width_point st jR ij ci')
  obtain ⟨X,gaps⟩ := represented_cuts Z data
  have labels : EntranceLabels_d F j X := by
    intro x mem
    obtain ⟨_,e,_⟩ := (gaps x).mpr mem
    exact ⟨_,_,cj,(st.row jR cj).1.transitive _ uv _ (data.fn.bound_l e).1⟩
  have root' := p.1.rooted root Z src.2.2.2.2.1 src.2.2.2.2.2.1.predecessor_mem mid.2.2.2.2.1
  obtain ⟨E,K,T,L,k,b,f,lk,last,q,leg,exact'⟩ := mid.arbitrary_cut_set base root' jc labels
  have cp := (q.copies mid).1
  have same : SameGaps_d f t := fun x => (exact' x).trans (gaps x).symm
  obtain ⟨m,g,out⟩ := order_fill (last.upper base.ord).low last.2.1.predecessor_mem ij
    ((cp _ (st.down jR ij) _ _).mpr ci') ((cp _ jR _ _).mpr cj) leg (base.ord.mem ak)
    data tail same
  exact ⟨E,K,T,L,k,b,m,g,(last.at_index base.ord).ord.transitive _ lk _ hl,last,
    p.compose q (mid.at_index base.ord) (.inr hl),out⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
