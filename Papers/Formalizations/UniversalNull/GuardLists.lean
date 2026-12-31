import Formalizations.UniversalNull.GuardPositive
import Formalizations.UniversalNull.TagEnumeration

/-! Lists of length the ground continuum cover all pairs of guard indices.
The range of the array is no bigger than its index set even in the quotient. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

theorem guard_lists : ∃ g : GuardIndex → Set ℕ → GuardIndex, PairLists g := by
  have r := isRegular_succ (aleph0_le_continuum : ℵ₀ ≤ (𝔠 : Cardinal.{0}))
  have a : Order.cof GuardIndex = Order.succ 𝔠 := (Ordinal.cof_toType _).trans r.cof_ord
  have step (b : GuardIndex) : ∃ f : Set ℕ → GuardIndex, ∀ i ≤ b, ∃ n, f n = i := by
    have q : #(Iic b) < Order.cof GuardIndex := by
      simpa only [lift_id] using PcfProject.smallInitialSegments_ord_toType_of_isRegular r b
    have m : #(Iic b) ≤ #(Set ℕ) := (Order.lt_succ_iff.mp (q.trans_eq a)).trans_eq mk_set_nat.symm
    obtain ⟨e⟩ := (show Nonempty (Iic b ↪ Set ℕ) from m)
    refine ⟨Function.extend e (fun i => i.val) (fun _ => b),fun i k => ?_⟩
    exact ⟨e ⟨i,k⟩,e.injective.extend_apply _ _ _⟩
  choose f k using step
  refine ⟨f,fun x y => ?_⟩
  rcases le_total x y with a|a
  · obtain ⟨i,b⟩ := k y x a
    exact ⟨i,.inr b⟩
  obtain ⟨i,b⟩ := k x y a
  exact ⟨i,.inl b⟩

variable {B : Type u} [CompleteBooleanAlgebra B] {J : Type}

theorem PositiveArray.internal (h : PositiveArray B J) (U : Viewer B) :
    ∃ X, U.model.MemberSubset X (U.proj (powerName B)) ∧
      U.model.CardinalLessOrEqual U.modelPair X (U.proj (labelsName B J)) ∧
      ¬ U.outer (U.proj (haarName B)) X := by
  obtain ⟨f,g⟩ := h
  let A := RealFamily.union (oneReal ∘ f)
  have s := A.archive_sub U
  refine ⟨_,s,?_,?_⟩
  · refine size_by_relation U.models_zfc (F := U.proj (indexedName (oneReal ∘ f))) ?_
      (fun i k x m y n => oneReal_functional f U i k x (s x m) y (s y n))
    intro x m
    obtain ⟨a,rfl⟩ := U.all_bitSets (s x m)
    apply (union_point J (indexedName (oneReal ∘ f)) U a).mp
    rw [familyRows_indexed]
    exact m
  apply under_not_of_bottom (outer_visible (haarName B) A.archive) _ U U.top
  intro v p
  refine g A v (fun j => ?_) ((haar_outer_value _ _).mp p)
  exact le_iSup_of_le j (show v ≤ sameBits (f j) (f j) by rw [sameBits_refl]; exact le_top)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
