import MorassTwoStages
import MorassBounds

/-! # One object sentence with both Hartogs successors

The parameters are `κ`, its Hartogs number `θ` and the Hartogs number
`μ` of `θ`, all in the same model. `D` has height `θ` and last row
`μ`. `U` has height `κ` and selects the endpoint `θ` of that same
lower table. Every upper family below the top has a small code set.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Low_d / morassTwoLow_m (κ D) in M :=
  ⟪∀ j ∈ κ, ∀ w A, Cell_d(D,j,w,A) → w ∈ κ⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Upper_d / morassTwoUpper_m (κ θ D U) in M using I :=
  ⟪(∃ H, Formula.satisfies_isSuccessor_iff(H,κ) ∧ Stages_d(D,U,H)) ∧
    Low_d(κ,U) ∧ (∀ j ∈ κ, Light_d(κ,U,j)) ∧ ∃ A, Cell_d(U,κ,θ,A)⟫

set_predicate System_d / morassTwoSystem_m (κ θ μ D U) in M using I :=
  ⟪Simplified_d(θ,μ,D) ∧ Low_d(κ,D) ∧ Upper_d(κ,θ,D,U)⟫

set_predicate ExistsTwo_d / morassTwoExists_m (κ θ μ) in M using I :=
  ⟪∃ D U, System_d(κ,θ,μ,D,U)⟫

set_predicate LawTwo_d / morassTwoLaw_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ) → Formula.satisfies_isRegularCardinal_iff(κ) →
    hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) → ExistsTwo_d(κ,θ,μ)⟫

end

/-- The existence goal. -/
def statement : Sentence := ⟨morassTwoLaw_m,morassTwoLaw_m_freeClosed⟩

theoremₛ statement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence statement ↔ ∀ ω κ θ μ, M.IsOmega ω →
      M.IsUncountableCardinal (pairs Z) ω κ → M.IsRegularCardinal (pairs Z) κ →
      M.IsHartogsNumber (pairs Z) θ κ → M.IsHartogsNumber (pairs Z) μ θ →
      ExistsTwo_d (pairs Z) κ θ μ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ system_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ) :
    System_d (pairs Z) κ θ μ D U ↔
      Frame_d θ μ D ∧ Low_d κ D ∧ Upper_d (pairs Z) κ θ D U :=
  and_congr (frame_iff (base.next ht).2).symm Iff.rfl

/-- The extra low-row hypothesis bounds the *actual lower maps*
below κ, independently of the upper family bound. -/
theoremₛ System_d.light (s : System_d (pairs Z) κ θ μ D U) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (jk : M.mem j κ) :
    Light_d (pairs Z) κ D j := by
  obtain ⟨⟨h,hs,d⟩,_,_⟩ := s.1
  have o := KP.successor_isOrdinal (ZF.modelsKP Z) ht.1 hs
  have kh := o.transitive _ hs.predecessor_mem _ (base.next ht).1
  exact d.light base o (o.transitive _ kh) s.2.1 jk

end InfinitaryCombinatorics.Jensen.MorassTwo
