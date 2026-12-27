import MorassTwoCutFront

/-! # The horizontal reflection test in ZF

The equivalences refer only to the original set of horizontal maps.
They do not assume a tower or regularity of either endpoint.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate CutFrontLaw_d / morassTwoCutFrontLaw_m () in M :=
  ⟪∀ F N c, Formula.satisfies_isOrdinal_iff(N) → Diagram_d(F,N) → c ∈ N →
    (∀ b n x y, Leg_d(F,b,c,n) → rd_entry0_sat_l(x,y,n) →
      ((∀ a m t, Leg_d(F,a,b,m) → rd_entry0_sat_l(t,x,m) →
        (SeenBound_d(F,a,b,c,y) ↔ ArrowGap_d(m,t))) ∧
       (∀ a ∈ b, ∀ v, JointCut_d(F,a,c,y,v) →
        (JointAt_d(F,b,c,v,y) ↔ ∃ u, JointCut_d(F,a,b,x,u) ∧ rd_entry0_sat_l(u,v,n))) ∧
       (Formula.satisfies_isLimitOrdinal_iff(b) →
        (PermanentGap_d(F,b,x) ↔ CofinalBounds_d(F,b,c,y))))) ∧
    ∀ b ∈ c, Formula.satisfies_isLimitOrdinal_iff(b) → ∀ y z,
      Pt_d(F,c,y) → PermanentGap_d(F,c,y) → JointCut_d(F,b,c,y,z) → CutLimit_d(F,b,c,y,z)⟫

def cutFrontLaw : Sentence := ⟨morassTwoCutFrontLaw_m,morassTwoCutFrontLaw_m_freeClosed⟩

theoremₛ cutFrontLaw_models (Z : M.Models ZF) : M.SatisfiesSentence cutFrontLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoCutFrontLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro F N c on' diag cn
  have st : Stage Z F N := ⟨on',diag⟩
  refine ⟨?_,fun _ bc lim _ _ pt gap cut => cut.continuous st cn lim bc pt gap⟩
  intro b n x y leg xy
  exact ⟨fun _ _ _ m t => seen_bound_iff st cn m leg t xy,
    fun _ ab _ cut => cut.visible_iff st cn ab leg xy,
    fun lim => permanent_iff_bounds st cn lim leg xy⟩

theoremₛ cutFrontLaw_derives : Derives ZF cutFrontLaw :=
  of_models .extensionality fun _ => cutFrontLaw_models

theoremₛ cutFrontLaw_in_L_derives : Derives ZF (inL cutFrontLaw) :=
  in_L _ fun _ h => cutFrontLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
