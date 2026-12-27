import MorassTwoRailCofinality

/-! # Internal cofinality at a permanent gap

The cut graph is an internal set of ordered pairs. The conclusion
identifies the cofinalities computed by the model.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate GapProfile_d / morassTwoGapProfile_m (F ξ y κ) in M using I :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(y) ∧ Formula.satisfies_isCofinality_iff(κ,y) ∧
    ∃ f, Formula.satisfies_isCofinalNondecreasingOrdinalSequence_iff(f,ξ,y) ∧
      ∀ i z, rd_entry0_sat_l(i,z,f) ↔ i ∈ ξ ∧ JointCut_d(F,i,ξ,y,z)⟫

set_predicate GapCofinalityLaw_d / morassTwoGapCofinalityLaw_m () in M using I :=
  ⟪∀ F N ξ y κ, Formula.satisfies_isOrdinal_iff(N) → Diagram_d(F,N) → ξ ∈ N →
    Formula.satisfies_isLimitOrdinal_iff(ξ) → Pt_d(F,ξ,y) →
    Formula.satisfies_isCofinality_iff(κ,ξ) → PermanentGap_d(F,ξ,y) →
    GapProfile_d(F,ξ,y,κ)⟫

end

def gapCofinalityLaw : Sentence :=
  ⟨morassTwoGapCofinalityLaw_m,morassTwoGapCofinalityLaw_m_freeClosed⟩

theoremₛ PermanentGap_d.profile (gap : PermanentGap_d F ξ y) (st : Stage Z F N)
    (ξn : M.mem ξ N) (lim : M.IsLimitOrdinal ξ) (pt : Pt_d F ξ y)
    (cf : M.IsCofinality (pairs Z) κ ξ) : GapProfile_d (pairs Z) F ξ y κ := by
  obtain ⟨_,seq,read⟩ := gap.cuts st ξn lim pt
  exact ⟨gap.limit st ξn lim pt,gap.cofinality st ξn lim pt cf,_,seq,read⟩

theoremₛ gapCofinalityLaw_models (Z : M.Models ZF) : M.SatisfiesSentence gapCofinalityLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoGapCofinalityLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro F N ξ y κ on' diag ξn lim pt cf gap
  exact gap.profile (show Stage Z F N from ⟨on',diag⟩) ξn lim pt cf

theoremₛ gapCofinalityLaw_derives : Derives ZF gapCofinalityLaw :=
  of_models .extensionality fun _ => gapCofinalityLaw_models

theoremₛ gapCofinalityLaw_in_L_derives : Derives ZF (inL gapCofinalityLaw) :=
  in_L _ fun _ h => gapCofinalityLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
