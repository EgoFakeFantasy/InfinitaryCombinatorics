import InfinitaryCombinatorics.Forcing.MadBranchDestruction
import InfinitaryCombinatorics.MAD.LaflammeBranch
import InfinitaryCombinatorics.MAD.WeakTightBranch

/-!
# Two CH families destroyed by every real-adding forcing

The family built for each separation contains all the old branch
members. No general implication from weak tightness or the Laflamme
property to destruction is asserted.
-/
namespace InfinitaryCombinatorics.Forcing.BranchCodes
open Set Cardinal MADTheory MADTheory.BranchFans
open Sacks (Destroys)

private theorem transfer {R : Set (Set ℕ) → Prop}
    (h : ∃ A, MAD A ∧ R A ∧ seed ⊆ A ∧ branches ⊆ A) :
    ∃ A, MAD A ∧ #A = 𝔠 ∧ R A ∧ ¬ PlusRamsey A ∧
      ∀ (B : Type) [CompleteBooleanAlgebra B] (p : B),
        Destroys (generatedIdeal A) p ↔ AddsReal p := by
  obtain ⟨A,ha,hR,hs,hb⟩ := h
  exact ⟨A,ha,size_eq hb,hR,not_ramsey ha.1.2 hs hb,fun _ _ _ => destroys_iff ha hb⟩

theorem laflamme (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, MAD A ∧ #A = 𝔠 ∧ Laflamme A ∧ ¬ PlusRamsey A ∧
      ∀ (B : Type) [CompleteBooleanAlgebra B] (p : B),
        Destroys (generatedIdeal A) p ↔ AddsReal p :=
  transfer (laflamme_ch ch)

theorem weakly_tight (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, MAD A ∧ #A = 𝔠 ∧ WeaklyTight A ∧ ¬ PlusRamsey A ∧
      ∀ (B : Type) [CompleteBooleanAlgebra B] (p : B),
        Destroys (generatedIdeal A) p ↔ AddsReal p :=
  transfer (weakly_tight_ch ch)

end InfinitaryCombinatorics.Forcing.BranchCodes
