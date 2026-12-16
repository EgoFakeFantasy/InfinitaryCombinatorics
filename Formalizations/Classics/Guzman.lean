import Formalizations.Classics.Intervals
import InfinitaryCombinatorics.MAD.PlusExtension

/-!
# Guzmán's ⁺-Ramsey MAD family

Theorem 23 of O. Guzmán, *There is a ⁺-Ramsey MAD family*
(https://arxiv.org/abs/1810.08763). Discharge 𝔰 ≤ 𝔡 with the existing
interval proof. The small-𝔞 and large-𝔞 branches need not give the
same size. In particular no unconditional complete separability follows.
-/
namespace InfinitaryCombinatorics.Formalizations.Classics.Guzman
open Set Cardinal MADTheory

theorem plus_ramsey_mad : ∃ A : Set (Set ℕ), MAD A ∧ PlusRamsey A :=
  PlusRamsey.of_s_le_d Classics.splitting_le_dominating

theorem extend_countable {D : Set (Set ℕ)}
    (sa : _root_.R0.splittingNumber ≤ almostDisjointnessNumber)
    (ha : _root_.R0.AlmostDisjoint D) (hc : D.Countable) :
    ∃ A, D ⊆ A ∧ MAD A ∧ #A = 𝔠 ∧ CompletelySeparable A ∧ PlusRamsey A :=
  PlusRamsey.extension Classics.splitting_le_dominating sa ha hc

theorem in_tall_ideal (sa : _root_.R0.splittingNumber ≤ almostDisjointnessNumber)
    {I : SetIdeal ℕ} (hi : I.Tall) :
    ∃ A : Set (Set ℕ), (∀ a ∈ A, I.Small (· ∈ a)) ∧ MAD A ∧ #A = 𝔠 ∧
      CompletelySeparable A ∧ PlusRamsey A :=
  PlusRamsey.in_tall_ideal Classics.splitting_le_dominating sa hi

end InfinitaryCombinatorics.Formalizations.Classics.Guzman
