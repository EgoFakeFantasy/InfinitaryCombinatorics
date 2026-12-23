import Formalizations.UniversalNull.Growth
import Formalizations.UniversalNull.SmallIntersection
import Formalizations.UniversalNull.TagEnumeration
import Formalizations.UniversalNull.CardinalConclusion

/-! One name per candidate upper bound. The totality test need only hold
on the piece where the given code is selected. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

variable {P T : Viewer B → Prop} {v a b : B} {I : Type*} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}
open Relative

theorem oneReal_cut (x : ℕ → B) (v : B) : (oneReal x).CutNull v := by
  apply (allLaws_value _ _).mp
  intro U _
  apply subsingleton_laws U.models_zfc U.windows U.has_cells ((oneReal x).archive_sub U)
  have h (y) (l : U.model.mem y (U.proj (oneReal x).archive)) :
      y = U.proj (bitSet x) := by
    obtain ⟨r,rfl⟩ := U.all_bitSets ((oneReal x).archive_sub U y l)
    rw [U.eq,bitSet_eq]
    exact ((oneReal x).archive_point U r).mp l
  exact fun y hy z hz => (h y hy).trans (h z hz).symm

theorem set_small_union {Y : Set ℕ → RealFamily SetAlgebra}
    {b : SetAlgebra} {A : RealFamily SetAlgebra} (f : CoverIndex → ℕ → SetAlgebra)
    (k : ∀ i, (Y i).NullAt (WindowBound.constant SetAlgebra cantorHaar) b)
    (small : ∀ y, b ⊓ A.val y ≤ ⨆ i, sameBits y (f i))
    (covered : ∀ y, b ⊓ A.val y ≤ (RealFamily.union Y).val y) :
    A.NullAt (WindowBound.constant SetAlgebra cantorHaar) b :=
  set_small_intersection (X := oneReal ∘ f) (fun i => oneReal_cut (f i) b) k small covered

def Digits.major (d : Digits B) : RealFamily B :=
  RealFamily.diff {
    val := fun x => ⨅ j : ℕ, ⨆ n, x (Nat.pair j n)
    change := fun x y => by
      have k := le_sameBits.mp (le_refl (sameBits x y))
      simp only [inf_iInf,inf_iSup_eq,k]
      exact iInf_mono fun j => iSup_mono fun n => inf_le_right
  } {
    val := d.jump
    change := fun x y =>
      (d.jump_agree (le_sameBits.mp (le_refl (sameBits x y)))).le.trans inf_le_right
  }

theorem Digits.major_iff (d : Digits B) (x : ℕ → B) :
    v ≤ d.major.val x ↔ Growth d v x := by
  change v ≤ (⨅ j : ℕ, ⨆ n, x (Nat.pair j n)) ⊓ (d.jump x)ᶜ ↔ _
  rw [le_inf_iff,le_iInf_iff,le_compl_iff_disjoint_right,disjoint_iff]
  rfl

def DomList (F : I → ℕ → B) (v : B) :=
  ∀ d : Digits B, v ≤ ⨆ i, d.major.val (F i)

def NoDom (M : Type*) [CompleteBooleanAlgebra M] (K : Type*) :=
  ∀ (F : K → ℕ → M) (v : M), (∀ d : Digits M, v ≤ ⨆ i, d.major.val (F i)) → v = ⊥

theorem DomList.witness {F : I → ℕ → B} (h : DomList F v) (d : Digits B) :
    ∃ x, v ≤ (RealFamily.union (oneReal ∘ F)).val x ∧ Growth d v x := by
  let A := RealFamily.union (oneReal ∘ F)
  let C := A.intersect d.major
  have k : v ≤ ⨆ x, C.val x := by
    refine (h d).trans (iSup_le fun i => le_iSup_of_le (F i) (le_inf ?_ le_rfl))
    apply le_iSup_of_le i
    exact le_sameBits.mpr fun _ => rfl
  obtain ⟨x,l⟩ := C.maximum k
  exact ⟨x,l.trans inf_le_left,(d.major_iff x).mp (l.trans inf_le_right)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
