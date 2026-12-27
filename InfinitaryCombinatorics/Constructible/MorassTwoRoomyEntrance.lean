import InfinitaryCombinatorics.Constructible.MorassTwoWideSource
import MorassTwoRoomLaw

/-! # An entire common interval at every requested gap

First move past the old endpoint. Widen the chosen row,
prescribe exactly the requested gaps there, and return to
the original row using the fixed inclusion.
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

theoremₛ Tower_d.roomy_entrance (src : Tower_d (pairs Z) κ D N U H h a)
    (base : Base Z ω κ) (root : Rooted_d U H) (ia : Le_d i a) (ci : Cell_d D i u A)
    (ak : M.mem α κ) (sub : M.MemberSubset X u) :
    ∃ E K T L k b w m, M.mem h k ∧ Tower_d (pairs Z) κ E K T L k b ∧
      Keeps_d D U h E T ∧ RowRoom_d E i b u w α X m := by
  obtain ⟨F,R,W,J,l,c,hl,mid,p,ac⟩ := src.past_endpoint base
  have root' := p.1.rooted root Z src.2.2.2.2.1 src.2.2.2.2.2.1.predecessor_mem mid.2.2.2.2.1
  have ic := ia.inside (base.ord.mem mid.1) ac
  have ci' := ((p.copies src).1 _ ((Le_d.pred Z src.2.1).mpr ia) _ _).mpr ci
  obtain ⟨E,K,T,L,k,b,_,_,_,_,_,lk,last,q,ij,d,cj,tail,leg,exact'⟩ :=
    mid.shared_wide_row base root' ic ci' ak sub
  have st := (last.upper base.ord).low
  have bn := last.2.1.predecessor_mem
  obtain ⟨_,_,cb⟩ := st.cell bn
  obtain ⟨_,e,gaps,room⟩ := widen_gaps st bn ij d cj cb leg tail exact' sub
  exact ⟨E,K,T,L,k,b,_,_,(last.at_index base.ord).ord.transitive _ lk _ hl,last,
    p.compose q (mid.at_index base.ord) (.inr hl),e,⟨_,cb⟩,gaps,room⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
