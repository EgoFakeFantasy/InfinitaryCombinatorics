import InfinitaryCombinatorics.Forcing.SmallSplitting
import InfinitaryCombinatorics.Forcing.MadValues
import InfinitaryCombinatorics.Forcing.IndependentValues
import InfinitaryCombinatorics.Forcing.UltraValues

/-! Joint single-step calculations. The three maximality arguments
here use a global enumeration of subset names, available by ccc. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal


def FamilyValues (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal) :=
  MADValue B κ ∧ UltraValue B κ ∧ Independent.IndependenceValue B κ

theorem CCC.families_ch {P : Type} [Preorder P] [Nonempty P] (cc : CCC P)
    (small : #P ≤ 𝔠) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : FamilyValues (Completion P) ℵ₁ := by
  have r := (cc.properOnClub.splitting_ch small ch).1
  have le : #P + 1 ≤ 𝔠 :=
    (add_le_add small one_le_aleph0).trans_eq continuum_add_aleph0
  have cnt : #(Completion P) ≤ 𝔠 :=
    cc.size.trans ((power_le_power_right le).trans_eq continuum_power_aleph0)
  have sub := (count_sequences cnt continuum_power_aleph0).trans_eq ch
  exact ⟨cc.mad_ch small ch,ultraValue_of_reaping r sub,
    Independent.value_of_reaping r aleph0_lt_aleph_one sub⟩

/-- Applies to both Hechler (≤) and eventually different (≠) forcing. -/
theorem Stem.invariants_ch (R : ℕ → ℕ → Prop) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BaireSlalomValues (Completion (Stem.Poset R)) ℵ₁ ∧
    SplittingValues (Completion (Stem.Poset R)) ℵ₁ ∧
    FamilyValues (Completion (Stem.Poset R)) ℵ₁ := by
  have cc := (Stem.sigmaCentered R).sigmaLinked.knaster.ccc
  exact ⟨Stem.slalom_ch R ch,cc.properOnClub.splitting_ch (Stem.size R) ch,
    cc.families_ch (Stem.size R) ch⟩
end InfinitaryCombinatorics.Forcing
