import MorassTwoSingleGap

/-! # Following one moving coordinate in an ordinary projection

The prescribed coordinates increase cofinally from a cofinal set of
stages. Only pairwise existence of the indicated level maps is assumed.
The maps compose because the single allowed jump determines each graph.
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

theoremₛ SingleGap_d.compose (p₀ : SingleGap_d f x y) (q₀ : SingleGap_d g y z)
    (Z : M.Models ZF) (af : Arrow_d a b f) (ag : Arrow_d b c g) (ah : Arrow_d a c h)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (oc : M.IsOrdinal c)
    (xy : M.mem x y) (mul : Product_d f g h) : SingleGap_d h x z := by
  refine ⟨?_,mul _ _ _ p₀.2.1 q₀.2.1,?_⟩
  · intro t tx
    exact mul _ _ _ (p₀.1 _ tx) (q₀.1 _ ((ob.mem (af.fn.bound_l p₀.2.1).2).transitive _ xy _ tx))
  intro t gap
  obtain ⟨_,e,_⟩ := id gap
  obtain ⟨_,d⟩ := af.get (ah.fn.bound_l e).1
  rcases gap.factors Z af ag ah oc mul d with k|k
  · exact p₀.2.2 _ k
  exact af.inj Z oa ((q₀.2.2 _ k) ▸ d) p₀.2.1

set_predicate Climb_d / morassTwoClimb_m (H N J P) in M :=
  ⟪Arrow_d(J,N,P) ∧ (∀ i ∈ J, i ∈ H) ∧ (∀ k ∈ H, ∃ i ∈ J, k ∈ i) ∧
    ∀ t ∈ N, ∃ i x, rd_entry0_sat_l(i,x,P) ∧ t ∈ x⟫

set_predicate MovesOne_d / morassTwoMovesOne_m (V P i j f) in M :=
  ⟪Map_d(V,i,j,f) ∧ ∃ x y, rd_entry0_sat_l(i,x,P) ∧ rd_entry0_sat_l(j,y,P) ∧
    SingleGap_d(f,x,y)⟫

set_predicate SingleMotion_d / morassTwoSingleMotion_m (V H N J P) in M :=
  ⟪Climb_d(H,N,J,P) ∧ (∀ i x, rd_entry0_sat_l(i,x,P) → Pt_d(V,i,x)) ∧
    ∀ i ∈ J, ∀ j ∈ J, i ∈ j → ∃ f, MovesOne_d(V,P,i,j,f)⟫

theoremₛ MovesOne_d.read (m : MovesOne_d V P i j f)
    (a : Arrow_d J N P) (ix : Rd_entry_d i x P) (jy : Rd_entry_d j y P) : SingleGap_d f x y := by
  obtain ⟨_,_,_,h,k,t⟩ := m
  obtain rfl := a.eq ix h
  obtain rfl := a.eq jy k
  exact t

end InfinitaryCombinatorics.Jensen.MorassTwo
