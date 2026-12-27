import MorassTwoGuideFront
import MorassTwoTransportCriterion

/-! # Simultaneous limits of moving marks

One completed row works for every admissible guide, including at countable
cofinality. The order test itself does not use choice or narrowness.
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

set_predicate MarkedEnd_d / morassTwoMarkedEnd_m (κ D θ S R J F U) in M :=
  ⟪TransportEnd_d(κ,D,θ,S,R,J,F,U) ∧
    ∀ α G, OrderGuide_d(D,S,R,α,G) → ∃ A B, GuideFront_d(F,θ,S,R,G,U,A,B)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate GuideLimit_d / morassTwoGuideLimit_m () in M using I :=
  ⟪∀ ω κ D θ S R J, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → θ ∈ κ → NarrowLevels_d(D,θ,κ) →
    Transport_d(D,θ,S,R) → RowBounds_d(D,S,R) → Formula.satisfies_isSuccessor_iff(J,θ) →
    ((∃ α G, OrderGuide_d(D,S,R,α,G)) ↔ ∃ F U, MarkedEnd_d(κ,D,θ,S,R,J,F,U))⟫

theoremₛ TransportEnd_d.marked (e : TransportEnd_d κ D θ S R J F U) (ctx : Transport Z D θ S R) :
    MarkedEnd_d κ D θ S R J F U :=
  ⟨e,fun _ _ => (e.completed ctx).mark_front⟩

theoremₛ Transport.marked_iff (ctx : Transport Z D θ S R) (base : Base Z ω κ)
    (tk : M.mem θ κ) (width : NarrowLevels_d D θ κ)
    (bounds : RowBounds_d D S R) (jt : M.SuccessorOf J θ) :
    (∃ α G, OrderGuide_d D S R α G) ↔ ∃ F U, MarkedEnd_d κ D θ S R J F U := by
  rw [ctx.guide_iff,← ctx.completion_iff base tk width bounds jt]
  exact ⟨fun ⟨_,_,e⟩ => ⟨_,_,e.marked ctx⟩,fun ⟨_,_,e⟩ => ⟨_,_,e.1⟩⟩

theoremₛ GuideFront_d.full (h : GuideFront_d F θ S R G U A B)
    (Z : M.Models ZF) (guide : OrderGuide_d D S R α G)
    (all : ∀ z, M.mem z α → ∃ i, M.mem i S ∧ ∃ x, Cell_d G i z x) : A = α := by
  apply Z.1.eq_of_same_members
  intro z
  refine (h.1 z).trans ⟨?_,all z⟩
  rintro ⟨_,m,_,p⟩
  exact (guide.2.1 _ m _ _ p).1

def guideLimit : Sentence := ⟨morassTwoGuideLimit_m,morassTwoGuideLimit_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
