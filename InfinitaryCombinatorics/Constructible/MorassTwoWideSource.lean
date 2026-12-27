import InfinitaryCombinatorics.Constructible.MorassTwoAllEntrances
import MorassTwoInterpolationLaw

/-! # Prescribing gaps on a wider source

Single-chart interpolation and the common table use the
same preliminary extension. Keep its intermediate row, its
spare tail and the whole arrow on that row.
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

theoremₛ Tower_d.shared_wide_row (src : Tower_d (pairs Z) κ D N U H h a)
    (base : Base Z ω κ) (root : Rooted_d U H) (ia : M.mem i a) (ci : Cell_d D i u A)
    (ak : M.mem α κ) (sub : M.MemberSubset X u) :
    ∃ E K T L k b j v B r f, M.mem h k ∧ Tower_d (pairs Z) κ E K T L k b ∧
      Keeps_d D U h E T ∧ M.mem i j ∧ Cell_d E i u A ∧ Cell_d E j v B ∧
      TailSpace_d u α v r ∧ Map_d E j b f ∧ ExactCuts_d X f := by
  obtain ⟨F,R,W,J,l,c,j,v,B,r,hl,mid,p,ij,jc,cj,tail⟩ := src.wide_row base ak ia ci
  have ci' := ((p.copies src).1 _ ((src.upper base.ord).low.down src.2.1.predecessor_mem ia)
    _ _).mpr ci
  have st := (mid.upper base.ord).low
  have jR := st.down mid.2.1.predecessor_mem jc
  have uv := st.point jR cj (width_point st jR ij ci')
  have labels : EntranceLabels_d F j X :=
    fun _ mem => ⟨_,_,cj,(st.row jR cj).1.transitive _ uv _ (sub _ mem)⟩
  have root' := p.1.rooted root Z src.2.2.2.2.1 src.2.2.2.2.2.1.predecessor_mem mid.2.2.2.2.1
  obtain ⟨E,K,T,L,k,b,f,lk,last,q,leg,exact'⟩ := mid.arbitrary_cut_set base root' jc labels
  have cp := (q.copies mid).1
  exact ⟨E,K,T,L,k,b,j,v,B,r,f,(last.at_index base.ord).ord.transitive _ lk _ hl,last,
    p.compose q (mid.at_index base.ord) (.inr hl),ij,(cp _ (st.down jR ij) _ _).mpr ci',
    (cp _ jR _ _).mpr cj,tail,leg,exact'⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
