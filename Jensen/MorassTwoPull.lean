import MorassTwoInduction

/-! # Pulling an internal right factor off a graph

The candidate preimage is restricted to the true target segment and
its rows. This is essential when the original relations have entries
outside their intended domains.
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


set_predicate PullLevel_d / morassTwoPullLevel_m (b t h i j) in M :=
  ⟪Le_d(j,b) ∧ ∃ z, Level_d(t,j,z) ∧ Level_d(h,i,z)⟫

set_predicate PullPoint_d / morassTwoPullPoint_m (D b t h i x y) in M :=
  ⟪∃ j z, PullLevel_d(b,t,h,i,j) ∧ Label_d(D,j,y) ∧ Point_d(t,j,y,z) ∧ Point_d(h,i,x,z)⟫

set_predicate PullImage_d / morassTwoPullImage_m (D b t h i j e p) in M :=
  ⟪∃ u v z, PullLevel_d(b,t,h,i,u) ∧ PullLevel_d(b,t,h,j,v) ∧
    Leg_d(D,u,v,p) ∧ Image_d(t,u,v,p,z) ∧ Image_d(h,i,j,e,z)⟫

theoremₛ Space.pull_picture (bound : Space D H W K) (Z : M.Models ZF)
    (ord : M.IsOrdinal H) (b t h : M.Domain) :
    ∃ m, M.mem m K ∧ Picture D H W m (PullLevel_d b t h)
      (PullPoint_d D b t h) (PullImage_d D b t h) := by
  let I := pairs Z
  obtainₛ L, gl, l := ⟪i, j ∈ W | PullLevel_d(b,t,h,i,j)⟫ using I
  obtainₛ P, gp, p := ⟪z, y ∈ W | ∃ i x, kpair_sat_l(z,i,x) ∧ PullPoint_d(D,b,t,h,i,x,y)⟫ using I
  obtainₛ T, gt, r := ⟪z, v ∈ W | ∃ i j e, Rd_triple_d(z,i,j,e) ∧
    PullImage_d(D,b,t,h,i,j,e,v)⟫ using I
  exact bound.plot Z ord _ _ _ ⟨L,gl.1,l⟩ ⟨P,gp.1,p⟩ ⟨T,gt.1,r⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
