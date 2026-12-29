import InfinitaryCombinatorics.MAD.JointPositiveTraces
import InfinitaryCombinatorics.MAD.ActiveGenerators

/-!
# Simultaneous refinement with prescribed generators to avoid

Different targets use different Fσ ideals. Keep each trace positive
even in its full generated ideal, while meeting each member of a
small specified subfamily only finitely.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants

variable {I : Type} {J : I → SetIdeal ℕ} {Y : I → Set ℕ}
    {A B : Set (Set ℕ)} {X : Set ℕ}

theorem joint_orthogonal (ha : ADFamily A)
    (sub : B ⊆ A) (sb : #B < pseudoIntersectionNumber)
    (si : #I < pseudoIntersectionNumber) (ad : ∀ i, Admissible (J i))
    (fs : ∀ i, FSigma (J i))
    (pos : ∀ i, Positive (generatedMod (J i) A) (Y i ∩ X)) :
    ∃ Z ⊆ X, (∀ a ∈ B, (Z ∩ a).Finite) ∧
      ∀ i, Positive (generatedMod (J i) A) (Y i ∩ Z) := by
  let T (a : B) := a.valᶜ
  let D (i) := {a ∈ A | Positive (J i) a}
  have center (i) (s : Set B) (fin : s.Finite) :
      Positive (generatedMod (J i) (D i)) (Y i ∩ id ⁻¹' {k ∈ X | ∀ a ∈ s, k ∈ T a}) := by
    unfold D
    rw [generatedMod_active]
    let K := generatedMod (J i) A
    have small := (K.finset_small_iff fin.toFinset (fun (a : B) x => x ∈ a.val)).mpr
      fun a _ => generatedMod_mem _ (sub a.property)
    intro sm
    apply pos i
    apply K.subset_small (K.union_small small sm)
    intro x h
    by_cases mem : ∃ a ∈ fin.toFinset, x ∈ a.val
    · exact Or.inl mem
    exact Or.inr ⟨h.1,h.2,fun a m z => mem ⟨a,fin.mem_toFinset.mpr m,z⟩⟩
  obtain ⟨Z,inc,thin,live⟩ := joint_positive_traces (T := T) (p := fun _ => id)
    (Y := Y) (X := X) si sb ad fs (fun i => adMod_active (ad i) ha) center
  refine ⟨Z,inc,fun a m => (thin ⟨a,m⟩).subset fun _ h => ⟨h.1,fun n => n h.2⟩,fun i => ?_⟩
  rw [← generatedMod_active (J i) A]
  exact live i

end InfinitaryCombinatorics.MADTheory
