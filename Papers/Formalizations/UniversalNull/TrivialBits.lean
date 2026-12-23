import Formalizations.UniversalNull.OrdinaryIdeals
import Formalizations.UniversalNull.IndexedSeparation

/-! On the two-element algebra every bit sequence and every subset of
Cantor space have a name, and all names are recovered exactly. -/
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

def truthStone : Point Prop := BoundedLatticeHom.id _

theorem point_prop (x : Point Prop) (p : Prop) : x p ↔ p := by
  by_cases a : p
  · rw [show p = ⊤ from propext (iff_true_intro a),TopHomClass.map_top]
  rw [show p = ⊥ from propext (iff_false_intro a),BotHomClass.map_bot]

def truthBits : (ℕ → Prop) ≃ Bits where
  toFun x := pointName x truthStone
  invFun := plainBits Prop
  left_inv x := by
    funext i
    simp [plainBits,pointName_bit,point_prop]
  right_inv := plainBits_point truthStone

theorem plain_window (x : ℕ → Prop) (W : Window) : inWindow x W ↔ truthBits x ∈ W := by
  rw [← point_prop truthStone (inWindow x W)]
  change truthStone ∈ traceSet (inWindow x W) ↔ _
  rw [trace_window]
  rfl

theorem plain_agree {x y : ℕ → Prop} (h : sameBits x y) : x = y := by
  have e : (⊤ : Prop) ≤ sameBits x y := fun _ => h
  funext n
  simpa using le_sameBits.mp e n

def plainSet (A : RealFamily Prop) : Set Bits := {x | A.val (truthBits.symm x)}

def plainName (X : Set Bits) : RealFamily Prop where
  val x := truthBits x ∈ X
  change _ _ h := (plain_agree h.1) ▸ h.2

theorem plainSet_plainName (X : Set Bits) : plainSet (plainName X) = X := by
  ext x
  change truthBits (truthBits.symm x) ∈ X ↔ _
  rw [Equiv.apply_symm_apply]

theorem plainName_plainSet (A : RealFamily Prop) : plainName (plainSet A) = A := by
  apply RealFamily.extensional
  intro x
  change A.val (truthBits.symm (truthBits x)) = _
  rw [Equiv.symm_apply_apply]

theorem plain_union {J : Type} (X : J → RealFamily Prop) :
    plainSet (RealFamily.union X) = ⋃ j, plainSet (X j) := by
  ext x
  simp [plainSet,RealFamily.union]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
