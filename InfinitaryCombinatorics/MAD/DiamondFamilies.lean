import InfinitaryCombinatorics.MAD.DiamondSequence
import InfinitaryCombinatorics.Forcing.RandomMad
import InfinitaryCombinatorics.Forcing.MadMillerCohen
import InfinitaryCombinatorics.MAD.SacksTight
import InfinitaryCombinatorics.MAD.Katetov

/-!
# The two conclusions of BGHR Theorem 44

No continuum hypothesis is used. The two diamond assumptions are
different and each proof starts with the prescribed countably infinite
AD family. The last result applies three single-forcing tests to
the same witness; it is not a preservation theorem for iterations.
-/

namespace InfinitaryCombinatorics.MADTheory.Parametrized

open Set SetIdeal Cardinal Forcing MeasureTheory

variable {A : Set (Set ℕ)}

theorem ss_extension (h : DiamondB) (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = ℵ₁ ∧ AlmostStronglySeparable D ∧ SS D := by
  obtain ⟨D,sub,ad,sz,done⟩ := prepare h ha hc
  have ss := almostStronglySeparable_implies_SS done.often
  have mad := ss.mad ad
  exact ⟨D,sub,mad,exact_size mad sz,done.often,ss⟩

theorem raving_extension (h : DiamondD) (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = ℵ₁ ∧ Raving (generatedIdeal D) ∧ SS D := by
  obtain ⟨D,sub,ad,sz,done⟩ := prepare h ha hc
  have ss := ss_iff_generated.mpr (done.eventually.shelahSteprans (generated_admissible ad))
  have mad := ss.mad ad
  exact ⟨D,sub,mad,exact_size mad sz,done.eventually,ss⟩

theorem ss_mad (h : DiamondB) :
    ∃ D : Set (Set ℕ), MAD D ∧ #D = ℵ₁ ∧ AlmostStronglySeparable D ∧ SS D := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨D,_,hd⟩ := ss_extension h ha hc
  exact ⟨D,hd⟩

theorem raving_mad (h : DiamondD) :
    ∃ D, MAD D ∧ #D = ℵ₁ ∧ Raving (generatedIdeal D) ∧ SS D := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨D,_,hd⟩ := raving_extension h ha hc
  exact ⟨D,hd⟩

def Survives (A : Set (Set ℕ)) (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  ∀ (v : ℕ → B) (p : B), p ≤ infiniteValue v → (∀ a ∈ A, p ≤ finiteOn v a) → p = ⊥

theorem preserved_nonseparable (h : DiamondB) (ne : ℵ₁ < (𝔠 : Cardinal.{0})) :
    ∃ D, MAD D ∧ #D = ℵ₁ ∧ SS D ∧ ¬ CompletelySeparable D ∧
      Survives D Sacks.Algebra ∧ Survives D MadMiller.Algebra ∧
      ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ],
        Survives D (Completion (Random.Poset μ)) := by
  obtain ⟨D,mad,sz,_,ss⟩ := ss_mad h
  have t := ss.tight mad.1
  refine ⟨D,mad,sz,ss,fun sep => ne.ne (sz.symm.trans sep.card),
    fun _ _ => Sacks.mad_below t,fun _ _ => MadMiller.of_cohen
      (fun _ hw => Cohen.preserves_mad t hw),?_⟩
  intro X _ μ _ v p
  exact Random.mad_below_of_ss ss

end InfinitaryCombinatorics.MADTheory.Parametrized
