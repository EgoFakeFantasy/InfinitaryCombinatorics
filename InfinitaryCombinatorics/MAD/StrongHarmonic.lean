import InfinitaryCombinatorics.MAD.StrongInside
import InfinitaryCombinatorics.Forcing.RandomHarmonic
import InfinitaryCombinatorics.MAD.Katetov

/-!
# A completely separable, strongly tight MAD destroyed by random forcing

Brendle–Guzmán–Hrušák–Raghavan, *Combinatorial properties of MAD
families*, Proposition 50. Use the stronger row bound to weaken CH to
𝔟 = 𝔠 in the construction; then give the CH specialization explicitly.
The obstruction to being Laflamme is the harmonic ideal itself.
-/
namespace InfinitaryCombinatorics.MADTheory
open Forcing Set Cardinal Invariants SetIdeal
open Random.Harmonic (ideal name)

theorem strong_harmonic_extension {A : Set (Set ℕ)}
    (h : boundingNumber = 𝔠) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠)
    (small : SmallFamily ideal A) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧ StrongMembers D ∧
      StronglyTight (generatedIdeal D) ∧
      (∀ s : Set ℕ, InIdeal D s → ideal.Small (· ∈ s)) ∧
      InfiniteName name ∧ (⨅ a : D, finiteOn name a.val) = ⊤ := by
  obtain ⟨D,sub,mem,mad,size,cs,strong,hit⟩ := strong_extension_inside
    Random.Harmonic.tall (summable_pIdeal _) h ha hc small
  refine ⟨D,sub,mad,size,cs,hit,strong,
    generated_below_of_small Random.Harmonic.admissible mem,Random.Harmonic.infinite,?_⟩
  exact top_unique (le_iInf fun a => (Random.Harmonic.avoid (mem a.val a.property)).ge)

/-- The CH case of Proposition 50, keeping the same Boolean name and
exhibiting an admissible Fσ ideal containing the entire generated ideal. -/
theorem strong_random_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ D : Set (Set ℕ), MAD D ∧ StronglyTight (generatedIdeal D) ∧
      (∀ a ∈ D, ideal.Small (· ∈ a)) ∧ InfiniteName name ∧
      (⨅ a : D, finiteOn name a.val) = ⊤ ∧
      ∃ J : SetIdeal ℕ, Admissible J ∧
        (∃ F : ℕ → Set (ℕ → Bool), (∀ n, IsClosed (F n)) ∧ codes J = ⋃ n, F n) ∧
        ∀ s : Set ℕ, InIdeal D s → J.Small (· ∈ s) := by
  have bc : boundingNumber = 𝔠 :=
    le_antisymm (bounding_le_dominating.trans dominating_le_continuum)
      (ch.le.trans (aleph_one_le_iff.mpr aleph0_lt_boundingNumber))
  obtain ⟨A,ha,c,small⟩ := seed_inside Random.Harmonic.tall
  obtain ⟨D,_,mad,_,_,_,strong,below,inf,avoid⟩ := strong_harmonic_extension bc ha
    ((le_aleph0_iff_set_countable.mpr c).trans_lt aleph0_lt_continuum) small
  exact ⟨D,mad,strong,fun a mem => below _ (inIdeal_of_mem mem),inf,avoid,ideal,
    Random.Harmonic.admissible,Random.Harmonic.fsigma,below⟩

end InfinitaryCombinatorics.MADTheory
