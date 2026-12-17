import InfinitaryCombinatorics.Forcing.Boolean.RandomComparisons
import InfinitaryCombinatorics.Forcing.Boolean.PredictionModels
import InfinitaryCombinatorics.Forcing.Boolean.FamilyModels
import InfinitaryCombinatorics.Forcing.Boolean.FamilySteps
import InfinitaryCombinatorics.Forcing.Boolean.DifferenceModels

/-! All sentences of each theory are verified on one completion.
In particular, the random product retains the first two comparisons,
while the new continuum strictly exceeds the dominating number. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants StemIteration

theorem random_prediction_preserved :
    Consistent (YesMetaZFC.SetTheory.Theory.insert randomPredict groundBD) := by
  obtain ⟨I,nt,h⟩ := random_prediction_realized
  exact consistent_insert (random_bd_top (Random.Product.prob I)) (h.trans_ne top_ne_bot)

theorem hechler_joint :
    Consistent (YesMetaZFC.SetTheory.Theory.insert largeFamilies
      (YesMetaZFC.SetTheory.Theory.insert largeIndep ZFC)) := by
  obtain ⟨C,c,v,b,mad⟩ := hechler_values (isRegular_succ aleph0_lt_continuum.le)
    (aleph0_lt_continuum.trans (Order.lt_succ _)) next_continuum
  have big := aleph_one_le_continuum.trans_lt (Order.lt_succ (𝔠 : Cardinal.{0}))
  exact consistent_insert (insert_top (stem_indep C big next_continuum c v) (zfc_top _))
    ((large_families_top C big next_continuum c v b mad).trans_ne top_ne_bot)

theorem cohen_prediction_mad (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert cohenPredict
      (YesMetaZFC.SetTheory.Theory.insert smallFamilies ZFC)) := by
  obtain ⟨I,size,big,nt,_⟩ := Cohen.separation
  have pow : #I ^ ℵ₀ = #I := by
    rw [size,← power_mul,mul_eq_max aleph0_lt_aleph_one.le le_rfl,max_eq_left aleph0_lt_aleph_one.le]
  exact consistent_insert (insert_top (cohen_families_top ch big pow) (zfc_top _))
    ((cohen_prediction_top big pow).trans_ne top_ne_bot)

def stepTheory : YesMetaZFC.SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert chFamilies
    (YesMetaZFC.SetTheory.Theory.insert omegaCH
      (YesMetaZFC.SetTheory.Theory.insert chDiff ZFC))

theorem proper_step_theory (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    {P : Type} [Preorder P] [Nonempty P] (proper : ProperOnClub P) (size : #P ≤ 𝔠) :
    ∀ t, stepTheory t → sentence (Completion P) t = ⊤ :=
  insert_top (proper_families ch proper size)
    (insert_top (proper_omega ch proper size)
      (insert_top (proper_difference ch proper size) (zfc_top _)))

theorem step_consistent (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : Consistent stepTheory :=
  consistent_below (top_ne_bot (α := MadMiller.Algebra))
    fun t ht => (proper_step_theory ch MadMiller.properOnClub MadMiller.size t ht).ge

end InfinitaryCombinatorics.Forcing.Boolean
