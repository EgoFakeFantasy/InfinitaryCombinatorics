import Formalizations.CHBracket.HostPairing

/-!
# A critical point without full sequence closure

The domain and codomain are transitive. Only sets in the source
are eligible to be large. Elementarity and separation evaluate a
definable subset at the seed κ in the target.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

structure CriticalSeed (W : World) (κ : Cardinal.{0}) where
  base : K κ ∈ W.U
  V : World
  e : Elementary W V
  fixed : ∀ i : Stage κ, e.j (idx i) = idx i
  moves : K κ ∈ e.j (K κ)
  preserves : ∀ x : Z, x ⊆ K κ → (x ∈ W.U ↔ x ∈ V.U)

namespace CriticalSeed
variable {W : World} (C : CriticalSeed W κ) {n : ℕ}

include C in
theorem src (i : Stage κ) : idx i ∈ W.U := World.down C.base (entry i)
theorem dst : K κ ∈ C.V.U := World.down (C.e.maps C.base) C.moves

def large : Set (Set (Stage κ)) :=
  {A | subsetCode A ∈ W.U ∧ K κ ∈ C.e.j (subsetCode A)}

theorem value (p : Test (n+1)) (ρ : Fin n → Z) (h : ∀ i, ρ i ∈ W.U)
    (A : Set (Stage κ)) (eq : ∀ i, p.eval W (Fin.cons (idx i) ρ) ↔ i ∈ A) :
    A ∈ C.large ↔ p.eval C.V (Fin.cons (K κ) (C.e.j ∘ ρ)) := by
  have a := World.section_of C.base p ρ h A eq
  have b (x : Z) : x ∈ subsetCode A ↔ x ∈ K κ ∧ p.eval W (Fin.cons x ρ) := by
    refine ⟨fun t => ⟨code_subset _ t,?_⟩,fun t => ?_⟩
    · obtain ⟨i,rfl⟩ := entries.mp (code_subset _ t)
      exact (eq i).mpr (mem_code.mp t)
    obtain ⟨i,rfl⟩ := entries.mp t.1
    exact mem_code.mpr ((eq i).mp t.2)
  exact ⟨fun t => ((C.e.image p ρ h C.base a b _).mp t.2).2,
    fun t => ⟨a,(C.e.image p ρ h C.base a b _).mpr ⟨C.moves,t⟩⟩⟩

theorem proper : ∅ ∉ C.large :=
  fun t => ((C.value (.neg (.eq 0 0)) ![] (fun i => Fin.elim0 i) ∅
    (fun _ => iff_of_false (fun h => h rfl) id)).mp t) rfl

theorem total : Set.univ ∈ C.large := by
  change subsetCode _ ∈ W.U ∧ K κ ∈ C.e.j (subsetCode _)
  rw [code_all]
  exact ⟨C.base,C.moves⟩

theorem upward {A B} (a : A ∈ C.large) (b : subsetCode B ∈ W.U) (s : A ⊆ B) :
    B ∈ C.large := by
  have t : ∀ x ∈ C.e.j (subsetCode A), x ∈ C.e.j (subsetCode B) := by
    refine (C.e.iff (.allIn 0 (.mem 0 2)) ![subsetCode A,subsetCode B]
      (by intro k;fin_cases k <;> [exact a.1;exact b])).mp ?_
    intro x m
    obtain ⟨i,rfl⟩ := entries.mp (code_subset A m)
    exact mem_code.mpr (s (mem_code.mp m))
  exact ⟨b,t _ a.2⟩

theorem inter {A B} (a : A ∈ C.large) (b : B ∈ C.large) : A ∩ B ∈ C.large :=
  (C.value (.both (.mem 0 1) (.mem 0 2)) ![subsetCode A,subsetCode B]
    (by intro k;fin_cases k <;> [exact a.1;exact b.1]) (A ∩ B)
    (fun _ => and_congr mem_code mem_code)).mpr ⟨a.2,b.2⟩

theorem ultra (A) (a : subsetCode A ∈ W.U) : A ∈ C.large ∨ Aᶜ ∈ C.large := by
  by_cases y : K κ ∈ C.e.j (subsetCode A)
  · exact .inl ⟨a,y⟩
  exact .inr ((C.value (.neg (.mem 0 1)) ![subsetCode A]
    (by intro k;fin_cases k;exact a) Aᶜ (fun _ => not_congr mem_code)).mpr y)

theorem free (i : Stage κ) : {i} ∉ C.large := by
  intro h
  have t : K κ = C.e.j (idx i) :=
    (C.value (.eq 0 1) ![idx i] (by intro k;fin_cases k;exact C.src i)
      {i} (fun _ => idx_inj.eq_iff)).mp h
  rw [C.fixed] at t
  exact ZFSet.mem_irrefl _ (t.symm ▸ entry i : K κ ∈ K κ)

end CriticalSeed

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
