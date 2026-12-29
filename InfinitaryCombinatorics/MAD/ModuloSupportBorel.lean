import InfinitaryCombinatorics.MAD.ModuloSupport
import InfinitaryCombinatorics.MAD.Laflamme
import Mathlib.Topology.GDelta.Basic

/-!
# Parameter sets for finite supports

Intersecting a Cantor code with a fixed subset of ℕ is continuous.
Consequently a positive trace is a Gδ test. On the generated ideal,
containment of the support in a prescribed finite family is a single
smallness test and hence admits a countable closed cover.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
universe u
variable {P : Type u} [TopologicalSpace P] {d : P → ℕ → Bool}
  {J : SetIdeal ℕ} {A F : Set (Set ℕ)} {a : Set ℕ}

theorem small_trace_isFσ (hj : FSigma J) (hd : Continuous d) (a : Set ℕ) :
    ∃ C : ℕ → Set P, (∀ n, IsClosed (C n)) ∧
      {p | J.Small (· ∈ ({n | d p n = true} ∩ a : Set ℕ))} = ⋃ n, C n := by
  classical
  let g (p : P) (n : ℕ) := if n ∈ a then d p n else false
  have hg : Continuous g := by
    apply continuous_pi
    intro n
    by_cases hn : n ∈ a
    · simp only [g,ite_eq_left hn]
      exact (continuous_apply n).comp hd
    · simp only [g,ite_eq_right hn]
      exact continuous_const
  have eq (p : P) : (fun n => g p n = true) = (· ∈ ({n | d p n = true} ∩ a : Set ℕ)) := by
    funext n
    by_cases hn : n ∈ a <;> simp [g,hn]
  obtain ⟨C,hC,he⟩ := hj
  refine ⟨fun n => g ⁻¹' C n,fun n => (hC n).preimage hg,?_⟩
  rw [← preimage_iUnion,← he]
  ext p
  change J.Small (· ∈ ({n | d p n = true} ∩ a : Set ℕ)) ↔ J.Small (fun n => g p n = true)
  rw [eq]

/-- The hit test needs neither almost disjointness nor smallness of the values. -/
theorem supportMod_hit_isGδ (hj : FSigma J) (hd : Continuous d) (ha : a ∈ A) :
    IsGδ {p | a ∈ supportMod J A {n | d p n = true}} := by
  obtain ⟨C,hC,he⟩ := small_trace_isFσ hj hd a
  have eq : {p | a ∈ supportMod J A {n | d p n = true}} =
      {p | J.Small (· ∈ ({n | d p n = true} ∩ a : Set ℕ))}ᶜ := by
    ext p
    exact ⟨fun h => h.2,fun h => ⟨ha,h⟩⟩
  rw [eq,he,compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n => (hC n).isOpen_compl

theorem ADMod.supportMod_subset_isFσ (ha : ADMod J A) (hj : FSigma J) (hd : Continuous d)
    (hs : ∀ p, (generatedMod J A).Small (fun n => d p n = true))
    (hf : F.Finite) (hFA : F ⊆ A) :
    ∃ C : ℕ → Set P, (∀ n, IsClosed (C n)) ∧
      {p | supportMod J A {n | d p n = true} ⊆ F} = ⋃ n, C n := by
  obtain ⟨C,hC,he⟩ := small_trace_isFσ hj hd (⋃₀ F)ᶜ
  refine ⟨C,hC,?_⟩
  rw [← he]
  ext p
  exact ha.supportMod_subset_iff (s := {n | d p n = true}) (hs p) hf hFA

end InfinitaryCombinatorics.MADTheory
