import SquareConstructible

/-! # Ostaszewski square in the object language

A sequence of κ unbounded subsets of θ is represented by one
relation A ⊆ κ × θ. Its ith section is read directly by membership
of an ordered pair. Both the rank map and the guessed square
graph are sets of the same model. The local implication and the
unconditional constructible-universe assertion are separate
closed sentences.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate Step_d / stepGuess_m (C x y) in M :=
  ⟪x ∈ C ∧ y ∈ C ∧ x ∈ y ∧ ∀ t ∈ C, x ∈ t → ¬ t ∈ y⟫

set_predicate Target_d / targetGuess_m (κ θ A D) in M :=
  ⟪(∀ p ∈ A, ∃ i ∈ κ, ∃ x ∈ θ, kpair0_sat_l(p,i,x)) ∧
    (∀ i ∈ κ, ∀ x ∈ θ, ∃ y ∈ θ, x ∈ y ∧ rd_entry0_sat_l(i,y,A)) ∧ Oc_club_d(θ,D)⟫

set_predicate Hits_d / hitsGuess_m (A D C r) in M :=
  ⟪∀ x y, Step_d(C,x,y) →
    (∀ i, rd_entry0_sat_l(x,i,r) → rd_entry0_sat_l(i,y,A)) ∧
    ∃ b ∈ D, x ∈ b ∧ b ∈ y⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Realizes_d / realizesGuess_m (θ F A D δ) in M using I :=
  ⟪∃ z ∈ θ, Formula.satisfies_isLimitOrdinal_iff(z) ∧
    ∃ C r, rd_entry0_sat_l(z,C,F) ∧ Or_subset_rank_d(C,δ,r) ∧ Hits_d(A,D,C,r)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Guesses_d / guesses_m (κ θ F) in M using I :=
  ⟪∀ A D, Target_d(κ,θ,A,D) → ∀ δ ∈ κ, Formula.satisfies_isLimitOrdinal_iff(δ) →
    Realizes_d(θ,F,A,D,δ)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Exists_d / existsGuess_m (κ θ) in M using I :=
  ⟪∃ F, oc_card_square_sat_l(κ,θ,F) ∧ Guesses_d(κ,θ,F)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Local_d / localGuess_m () in M using I :=
  ⟪∀ ω κ θ P, Formula.satisfies_isOmega_iff(ω) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ) → Hartogs_d(θ,κ) →
    Formula.satisfies_isPowerSet_iff(P,κ) → Formula.satisfies_equinumerous_iff(P,θ) →
    (∃ G, oc_card_square_sat_l(κ,θ,G)) → Exists_d(κ,θ)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Law_d / lawGuess_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ) → Hartogs_d(θ,κ) → Exists_d(κ,θ)⟫

def localStatement : Sentence := ⟨localGuess_m,localGuess_m_freeClosed⟩
def statement : Sentence := ⟨lawGuess_m,lawGuess_m_freeClosed⟩

theoremₛ localStatement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence localStatement ↔ ∀ ω κ θ P, M.IsOmega ω →
      M.IsUncountableCardinal (pairs Z) ω κ → M.IsHartogsNumber (pairs Z) θ κ →
      M.IsPowerSetOf P κ → M.Equinumerous (pairs Z) P θ →
      (∃ G, Oc_card_square_d (pairs Z) κ θ G) → Exists_d (pairs Z) κ θ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := localGuess_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ statement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence statement ↔ ∀ ω κ θ, M.IsOmega ω →
      M.IsUncountableCardinal (pairs Z) ω κ → M.IsHartogsNumber (pairs Z) θ κ →
      Exists_d (pairs Z) κ θ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := lawGuess_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
