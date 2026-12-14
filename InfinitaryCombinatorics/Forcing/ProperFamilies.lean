import InfinitaryCombinatorics.Forcing.LocalUltra
import InfinitaryCombinatorics.Forcing.StemValues
import InfinitaryCombinatorics.Forcing.MillerValues
import InfinitaryCombinatorics.Forcing.MathiasValues

/-! Local schedules for the three maximality arguments. A single
master-condition counting theorem treats arbitrary subsets, infinite
subsets and members of a chosen ultrafilter base separately. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

theorem ProperOnClub.families_ch {P : Type} [Preorder P] [Nonempty P]
    (proper : ProperOnClub P) (size : #P ≤ 𝔠) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    FamilyValues (Completion P) ℵ₁ := by
  have schedule (D : (ℕ → Completion P) → Prop) (ne : ∃ v, D v) :
      SubsetSchedule D ℵ₁ := by
    have cover := proper.localCover size (fun x : ℕ → Completion P => x) D
    rw [ch] at cover
    exact cover.schedule ne
  have b := (proper.baire_slalom_ch size ch).1.1
  have r := (proper.splitting_ch size ch).1
  obtain ⟨F,hF⟩ := exists_ultraBase (Completion P)
  exact ⟨mad_of_bounding_scheduled b aleph0_lt_aleph_one
      (schedule InfiniteName ⟨⊤,fun k => top_unique (le_iSup_of_le k (le_iSup_of_le le_rfl le_rfl))⟩),
    ultraValue_of_small_base r (hF.thin aleph0_lt_aleph_one.le (schedule (· ∈ F) hF.1.1)),
    Independent.value_of_schedule r aleph0_lt_aleph_one (schedule _ ⟨⊤,trivial⟩)⟩

theorem MadMiller.families_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    FamilyValues MadMiller.Algebra ℵ₁ :=
  MadMiller.properOnClub.families_ch MadMiller.size ch

theorem Mathias.families_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    FamilyValues (Completion Mathias.Poset) ℵ₁ :=
  Mathias.properOnClub.families_ch Mathias.size ch

end InfinitaryCombinatorics.Forcing
