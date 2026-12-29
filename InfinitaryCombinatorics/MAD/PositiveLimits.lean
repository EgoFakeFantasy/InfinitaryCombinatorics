import InfinitaryCombinatorics.MAD.ModuloNetConvergence
import InfinitaryCombinatorics.MAD.FiniteNetImages

/-!
# Two sufficient conditions for positive convergence

At a specified point the realization needs no compactness. Countable
compactness supplies a positive cluster point. For compact spaces with
countable ultrafilter approximation the base can be any P⁺ ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Topology

variable {X : Type*} [TopologicalSpace X] {C : ℕ → Set ℕ}
    {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Y : Set ℕ} {u : ℕ → X} {x : X}

theorem ADMod.positive_limit_compact [CompactSpace X]
    (ha : ADMod J A) (hj : Admissible J) (hp : PositivePseudointersections J)
    (h : CountableUltraApprox X) (pos : Positive (generatedMod J A) Y) (u : ℕ → X) :
    ∃ x, ConvergesInside (generatedMod J A) u Y x := by
  have proper : (generatedMod J A).IsProper :=
    fun sm => pos ((generatedMod J A).subset_small sm fun _ _ => trivial)
  obtain ⟨Z,sub,large,x,conv⟩ := positive_converges_compact (generatedMod_admissible hj proper)
    (ha.generatedMod_pPlus hj hp) h pos u
  exact ⟨x,Z,sub,large,conv⟩

theorem ADMod.width_converges_iff (ha : ADMod (blockWidth C) A)
    (h : CountableUltraApprox X ∨ CountableFiniteNetSelection X) :
    ConvergesInside (generatedMod (blockWidth C) A) u Y x ↔
      ∀ V ∈ 𝓝 x, Positive (generatedMod (blockWidth C) A) (Y ∩ u ⁻¹' V) := by
  constructor
  · intro conv
    have proper : (generatedMod (blockWidth C) A).IsProper := by
      obtain ⟨Z,_,pos,_⟩ := conv
      exact fun sm => pos ((generatedMod (blockWidth C) A).subset_small sm (fun _ _ => trivial))
    have base : (blockWidth C).IsProper :=
      fun sm => proper (le_generatedMod (blockWidth C) A _ sm)
    exact conv.cluster (generatedMod_admissible (blockWidth_admissible base) proper)
  intro cluster
  rcases h with ultr | net
  · have proper : (generatedMod (blockWidth C) A).IsProper :=
      fun sm => cluster univ Filter.univ_mem ((generatedMod (blockWidth C) A).subset_small sm fun _ _ => trivial)
    have base : (blockWidth C).IsProper :=
      fun sm => proper (le_generatedMod (blockWidth C) A _ sm)
    have hj := blockWidth_admissible base
    exact positive_converges_of_cluster (generatedMod_admissible hj proper)
      (ha.generatedMod_pPlus hj (blockWidth_fsigma_any C).positivePseudointersections) ultr cluster
  exact net.indexed.realize_cluster ha cluster

theorem ADMod.width_positive_limit [CountablyCompactSpace X]
    (ha : ADMod (blockWidth C) A) (h : CountableUltraApprox X ∨ CountableFiniteNetSelection X)
    (pos : Positive (generatedMod (blockWidth C) A) Y) (u : ℕ → X) :
    ∃ x, ConvergesInside (generatedMod (blockWidth C) A) u Y x := by
  have base : ∀ B ⊆ Y, Positive (blockWidth C) B →
      ∃ x, ∀ V ∈ 𝓝 x, Positive (blockWidth C) (B ∩ u ⁻¹' V) := by
    intro B _ hit
    exact h.elim (fun a => blockWidth_cluster a hit u) (fun b => b.indexed.blockWidth_cluster hit u)
  obtain ⟨x,cluster⟩ := ha.generatedMod_cluster pos u base
  exact ⟨x,(ha.width_converges_iff h).mpr cluster⟩

end InfinitaryCombinatorics.MADTheory
