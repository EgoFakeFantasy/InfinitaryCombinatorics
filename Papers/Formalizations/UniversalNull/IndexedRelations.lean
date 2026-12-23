import Formalizations.UniversalNull.ArchivedSets

/-! Every indexed family has a binary name. Conversely a single
arbitrary relation in the quotient reads as a full family, including
the truth of its union at mixed indices. -/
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

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

def indexedName (X : J → RealFamily B) : Name B :=
  .mk (J × (ℕ → B)) (fun i => namePair (letter B i.1) (bitSet i.2))
    (fun i => (X i.1).val i.2)

def rowName (F : Name B) (i : Name B) : RealFamily B where
  val x := edgeValue F i (bitSet x)
  change x y := by
    apply Boolean.le_of_points
    intro U h
    rw [U.inf,← bitSet_eq,← U.eq,edge_read] at h
    apply (edge_read F i (bitSet y) U).mpr
    rw [← h.1]
    exact h.2

theorem row_indexed (X : J → RealFamily B) (j : J) :
    rowName (indexedName X) (letter B j) = X j := by
  apply RealFamily.extensional
  intro x
  let f (i : J × (ℕ → B)) := namePair (letter B i.1) (bitSet i.2)
  let w (i : J × (ℕ → B)) := (X i.1).val i.2
  suffices h : ∀ U : Viewer B, ∀ i k, U.proj (f i) = U.proj (f k) →
      U.holds (w i) → U.holds (w k) from mem_written f w h (j,x)
  rintro U ⟨i,y⟩ ⟨k,z⟩ e t
  obtain ⟨g,a⟩ := (proj_pair_iff U _ _ _ _).mp e
  have ik : i = k := letter_inj U g
  subst k
  rw [U.eq,bitSet_eq] at a
  exact U.mono ((U.inf _ _).mpr ⟨a,t⟩) ((X i).change y z)

def familyRows (J : Type) (F : Name B) : J → RealFamily B := fun j => rowName F (letter B j)

theorem familyRows_indexed (X : J → RealFamily B) :
    familyRows J (indexedName X) = X := funext fun j => row_indexed X j

def labelsName (B : Type u) [CompleteBooleanAlgebra B] (J : Type) : Name B :=
  packet (letter B : J → Name B)

theorem row_point (F i : Name B) (U : Viewer B) (x : ℕ → B) :
    U.model.mem (U.proj (bitSet x)) (U.proj (rowName F i).archive) ↔
    EdgeRel_d U.model (U.proj F) (U.proj i) (U.proj (bitSet x)) :=
  ((rowName F i).archive_point U x).trans (edge_read _ _ _ U)

theorem union_point (J : Type) (F : Name B) (U : Viewer B) (x : ℕ → B) :
    U.model.mem (U.proj (bitSet x)) (U.proj (RealFamily.union (familyRows J F)).archive) ↔
    ∃ i, U.model.mem i (U.proj (labelsName B J)) ∧
      EdgeRel_d U.model (U.proj F) i (U.proj (bitSet x)) := by
  rw [RealFamily.archive_point]
  exact compute_packet_ex (letter B : J → Name B) (fun i => (familyRows J F i).val x)
    (R := fun V i => EdgeRel_d V.model (V.proj F) i (V.proj (bitSet x)))
    (fun i => Visible.edge _ _ _) (fun i => edge_read _ _ _) U

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
