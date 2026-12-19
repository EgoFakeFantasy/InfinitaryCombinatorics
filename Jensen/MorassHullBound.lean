import MorassRegularHull
import MorassPaths

/-! # Bounding hulls below κ

Regularity bounds the union of the ordinals in any small set.
Moving one step farther provides a strict bound.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ Base.bounded (base : Base Z ω κ) (m : Few_d (pairs Z) κ X) :
    ∃ b, M.mem b κ ∧ ∀ x, M.mem x κ → M.mem x X → M.mem x b := by
  obtainₛ A, cut := ⟪x ∈ X | x ∈ κ⟫
  obtainₛ U, un := ⟪⋃A⟫
  obtain ⟨_,ik,c⟩ := m.sub (fun x xa => ((cut x).mp xa).1)
  have small : Few_d (pairs Z) κ U :=
    ZFC.small_union_l (pairs Z) base.choice base.hw base.reg base.wk ik c un
      (fun x xa => few_mem Z ((cut x).mp xa).2)
  have miss : ∃ b, M.mem b κ ∧ ¬ M.mem b U := by
    apply Classical.byContradiction
    intro no
    exact (small.sub (show M.MemberSubset κ U from fun x xk =>
      Classical.byContradiction fun h => no ⟨x,xk,h⟩)).strict base.reg.isCardinal
        (ZF.exists_inclusionInjection Z (pairs Z) (sub_id _))
  obtain ⟨b,bk,n⟩ := miss
  obtain ⟨d,dk,bd⟩ := base.lim.2.2 _ bk
  refine ⟨d,dk,?_⟩
  intro x xk m
  rcases base.ord.compare_eq_l Z.1 xk bk with rfl|l|l
  · exact bd
  · exact (base.ord.mem dk).transitive _ bd _ l
  exact (n ((un b).mpr ⟨x,(cut x).mpr ⟨m,xk⟩,l⟩)).elim

set_predicate HullStep_d / hullStep_m (U B s κ p i j) in M :=
  ⟪i ∈ j ∧ ∃ X, Hull_d(U,B,s,i,p,p,X) ∧ ∀ x ∈ κ, x ∈ X → x ∈ j⟫

theoremₛ SparseBasis.step (data : SparseBasis Z ω U B W s)
    (base : Base Z ω κ) (ku : M.MemberSubset κ U)
    (pu : M.MemberSubset p U) (fin : Finite_d (pairs Z) ω p)
    (ik : M.mem i κ) : ∃ j, M.mem j κ ∧ HullStep_d U B s κ p i j := by
  obtain ⟨X,h⟩ := data.hull (sub_comp (base.ord.transitive _ ik) ku) pu pu
  obtain ⟨b,bk,u⟩ := base.bounded (data.small_hull base (few_mem Z ik) fin fin h)
  obtain ⟨j,jk,ij,bj⟩ := higher Z base.lim ik bk
  exact ⟨j,jk,ij,X,h,fun x xk m => (base.ord.mem jk).transitive _ bj _ (u x xk m)⟩

end InfinitaryCombinatorics.Jensen.Morass
