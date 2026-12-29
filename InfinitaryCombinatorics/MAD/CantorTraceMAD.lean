import InfinitaryCombinatorics.MAD.ExactTraceCoding
import InfinitaryCombinatorics.MAD.Analytic

/-!
# Cantor embeddings for maximal families and their hitting subfamilies

Apply the finite block construction with the relative Cantor topology
on an arbitrary family of sets. The family need not be definable.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
variable {J : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
  {A H : Set (Set ℕ)} {Z : Set ℕ}

theorem ADMod.traceCode_of_hits (ha : ADMod J A) (h : BlockPresentation J C B)
    (hj : Admissible J) (hz : Positive (generatedMod J A) Z)
    (hs : ∀ s ∈ H, (generatedMod J A).Small (· ∈ (s ∩ Z : Set ℕ)))
    (hit : ∀ W ⊆ Z, Positive (generatedMod J A) W → ∃ s ∈ H, Positive J (W ∩ s)) :
    ∃ V Φ, TraceCode J A Z H V Φ := by
  classical
  let D (p : adCodes H) := {i | p.val i = true}
  have eq : range D = H := by
    refine Subset.antisymm (range_subset_iff.mpr fun p => p.property) ?_
    intro s mem
    let b (i : ℕ) := decide (i ∈ s)
    have read : {i | b i = true} = s := by ext; simp [b]
    have hb : b ∈ adCodes H := by
      change {i | b i = true} ∈ H
      rwa [read]
    exact ⟨⟨b,hb⟩,read⟩
  have op (i) : IsClopen {p | i ∈ D p} :=
    (isClopen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply (A := fun _ : ℕ => Bool) i).comp continuous_subtypeVal)
  rw [← eq] at hit hs ⊢
  refine ha.traceCode_of_clopen h hj hz op (fun p => hs _ (mem_range_self p)) ?_
  intro W sub pos
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := hit W sub pos
  exact ⟨p,hp⟩

/-- A maximal family supplies the hitting property on the whole domain. -/
theorem MaximalMod.traceCode (ha : MaximalMod J A) (hi : A.Infinite)
    (h : BlockPresentation J C B) (hj : Admissible J) :
    ∃ V Φ, TraceCode J A univ A V Φ := by
  have hz : Positive (generatedMod J A) univ := ha.1.generatedMod_proper hi
  refine ha.1.traceCode_of_hits h hj hz ?_ ?_
  · intro s hs
    rw [inter_univ]
    exact generatedMod_mem J hs
  exact fun W _ pos => ha.2 W (fun sm => pos (le_generatedMod J A _ sm))

/-- Recover the original family and its entire ideal on exactly the
finite inputs of one Cantor embedding. -/
theorem MaximalMod.cantor_test (ha : MaximalMod J A) (hi : A.Infinite)
    (h : BlockPresentation J C B) (hj : Admissible J) :
    ∃ Φ : (ℕ → Bool) → ℕ → Bool, Continuous Φ ∧ Function.Injective Φ ∧
      ∀ b : ℕ → Bool,
        ({i | Φ b i = true} ∈ A ↔ {k | b k = true}.Finite) ∧
        ((generatedMod J A).Small (fun i => Φ b i = true) ↔ {k | b k = true}.Finite) := by
  obtain ⟨_,Φ,code⟩ := ha.traceCode hi h hj
  refine ⟨Φ,code.continuous,code.injective,?_⟩
  intro b
  have test := code.small_iff_finite
    (fun s hs => by rw [inter_univ]; exact generatedMod_mem J hs) Subset.rfl ha.1 b
  rw [inter_univ] at test
  exact ⟨⟨fun m => test.mp (generatedMod_mem J m),code.member b⟩,test⟩

theorem cantor_test_of_mad (ha : MAD A) :
    ∃ Φ : (ℕ → Bool) → ℕ → Bool, Continuous Φ ∧ Function.Injective Φ ∧
      ∀ b : ℕ → Bool,
        (Φ b ∈ adCodes A ↔ {k | b k = true}.Finite) ∧
        (InIdeal A {i | Φ b i = true} ↔ {k | b k = true}.Finite) := by
  obtain ⟨hi,hm⟩ := (mad_iff_maximalMod A).mp ha
  have hj : Admissible (PcfProject.Ideal.finiteSet ℕ) :=
    ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  have test := hm.cantor_test hi finiteSet_presentation hj
  rw [generatedMod_fin] at test
  exact test

end InfinitaryCombinatorics.MADTheory
