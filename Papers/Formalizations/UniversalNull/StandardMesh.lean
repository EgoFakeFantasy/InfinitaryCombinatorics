import Formalizations.UniversalNull.ModelAdditivity
import Formalizations.UniversalNull.SumOfErrors
import Formalizations.UniversalNull.ValuePositive

/-! In a standard world the ordered semiring of meshes is just the
natural numbers. Read the repository's UnitReal digits on this scale.
The interval consistency tests are supplied by Mesh.coherent and
Mesh.real_of_bounds. -/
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

open Samples YesMetaZFC.SetTheory.Internal

variable (V : StandardWorld.{u})

abbrev StandardWorld.grid := Mesh V.zfc V.windows.1

theorem StandardWorld.grid_val (n : ℕ) : (n : V.grid).val = V.nat n := by
  have k : Num_d (M := V.model) n (n : V.grid).val := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact Mesh.empty
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ⟨_,ih,Mesh.succ _⟩
  exact num_unique_l V.extensional k (V.number n)

theorem StandardWorld.grid_all (i : V.grid) : ∃ n : ℕ, i = n := by
  obtain ⟨n,g⟩ := V.ordinary_nat i.mem
  exact ⟨n,Mesh.ext (g.trans (V.grid_val n).symm)⟩

abbrev StandardWorld.unitCode (a : V.model.Domain) := UnitReal_d V.pairing V.w a

variable {V} {a : V.model.Domain}

def StandardWorld.unitCode.digit (h : V.unitCode a) (n : ℕ) : ℕ :=
  (V.grid_all (Mesh.digit h n)).choose

theorem StandardWorld.unitCode.digit_eq (h : V.unitCode a) (n : ℕ) :
    Mesh.digit h n = (h.digit n : V.grid) := (V.grid_all (Mesh.digit h n)).choose_spec

theorem StandardWorld.unitCode.entry (h : V.unitCode a) (n : ℕ) :
    Entry_d V.model (V.nat n) (V.nat (h.digit n)) a := by
  rw [← V.grid_val,← V.grid_val,← h.digit_eq]
  exact Mesh.digit_entry h _

theorem StandardWorld.unitCode.cap (h : V.unitCode a) (n : ℕ) :
    h.digit n ≤ n := by
  have g := Mesh.digit_le h (n : V.grid)
  rw [h.digit_eq] at g
  exact_mod_cast g

theorem StandardWorld.unitCode.compare (h : V.unitCode a) (n m : ℕ) :
    h.digit n * m ≤ (h.digit m + 1) * n := by
  have g := Mesh.coherent h (n : V.grid) (m : V.grid)
  rw [h.digit_eq,h.digit_eq] at g
  exact_mod_cast g

theorem StandardWorld.unitCode.read_entry (h : V.unitCode a) {i j}
    (m : Entry_d V.model i j a) :
    ∃ n, i = V.nat n ∧ j = V.nat (h.digit n) := by
  obtain ⟨n,rfl⟩ := V.ordinary_nat (h.1.input_mem_of_pairMember m)
  exact ⟨n,rfl,h.1.1.2 _ _ _ m (h.entry n)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
