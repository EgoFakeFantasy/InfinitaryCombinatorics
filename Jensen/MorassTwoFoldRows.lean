import MorassTwoExposureTest
import MorassTwoColumnMaps

/-! # Comparing a vertical path with a horizontal chain

At selected upper stages the ancestor coordinates are cofinal in the
horizontal height. Every horizontal arrow selected between them must
act on labels by the actual vertical point map.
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

set_predicate FoldRows_d / morassTwoFoldRows_m (D U H p N J S R) in M :=
  ⟪Transport_d(D,N,S,R) ∧ (∀ i ∈ J, i ∈ H) ∧
    (∀ t ∈ H, ∃ i ∈ J, t ∈ i) ∧
    (∀ i ∈ J, ∀ x, rd_entry0_sat_l(i,x,p) → x ∈ S) ∧
    (∀ t ∈ N, ∃ i ∈ J, ∃ x, rd_entry0_sat_l(i,x,p) ∧ t ∈ x) ∧
    ∀ i ∈ J, ∀ j ∈ J, i ∈ j → ∀ x y, rd_entry0_sat_l(i,x,p) →
      rd_entry0_sat_l(j,y,p) → x ∈ y ∧ ∀ f, Map_d(R,x,y,f) →
        ∀ u v, rd_entry0_sat_l(u,v,f) → Rise_d(D,U,p,i,u,j,v)⟫

set_predicate LinkedColumn_d / morassTwoLinkedColumn_m (D U p N J S R r q) in M :=
  ⟪Column_d(D,U,p,r) ∧ ∃ i ∈ J, ∃ x u, rd_entry0_sat_l(i,x,p) ∧
    rd_entry0_sat_l(i,u,r) ∧ Rider_d(D,N,S,R,x,q) ∧ rd_entry0_sat_l(x,u,q)⟫

structure Fold (Z : M.Models ZF) (D N U V H p J S R : M.Domain) : Prop where
  col : Along Z D N U V H p
  rows : FoldRows_d D U H p N J S R

namespace Fold
variable (chain : Fold Z D N U V H p J S R)
include chain

theoremₛ line : Transport Z D N S R := (transport_iff Z).mp chain.rows.1

theoremₛ sub (m : M.mem i J) : M.mem i H := chain.rows.2.1 _ m

theoremₛ mark (m : M.mem i J) (ix : Rd_entry_d i x p) : M.mem x S :=
  chain.rows.2.2.2.1 _ m _ ix

theoremₛ pair (a : M.mem i J) (b : M.mem j J) :
    ∃ k, M.mem k J ∧ M.mem i k ∧ M.mem j k := by
  obtain ⟨l,lh,il,jl⟩ := higher Z chain.col.lim (chain.sub a) (chain.sub b)
  obtain ⟨k,d,lk⟩ := chain.rows.2.2.1 _ lh
  have o := chain.col.ord.mem (chain.sub d)
  exact ⟨k,d,o.transitive _ lk _ il,o.transitive _ lk _ jl⟩

theoremₛ follow (a : M.mem i J) (b : M.mem j J) (ij : M.mem i j)
    (ix : Rd_entry_d i x p) (jy : Rd_entry_d j y p)
    (r : Rider_d D N S R x q) (xu : Rd_entry_d x u q) (yv : Rd_entry_d y v q) :
    Rider_d D N S R y q ∧ Rise_d D U p i u j v := by
  obtain ⟨xy,t⟩ := chain.rows.2.2.2.2.2 _ a _ b ij _ _ ix jy
  have sy := chain.mark b jy
  obtain ⟨_,f⟩ := chain.line.pick r.2.1 sy xy
  exact ⟨r.later chain.line sy xy,t _ f _ _ (r.2.2 _ sy _ _ _ f xu yv)⟩

end Fold

end InfinitaryCombinatorics.Jensen.MorassTwo
