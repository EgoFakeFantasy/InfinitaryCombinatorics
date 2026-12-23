import Formalizations.UniversalNull.ScaleIteration

/-! Every scale witness of the two-element interpretation is an
ordered copy of the additive rationals with its designated positive unit. -/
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

variable {U : StandardWorld.{u}}

variable (r : Ruler U)

def Ruler.rat (q : ℚ) : r.Entry :=
  (UnitFraction.of_denominator r.denominators q).choose

theorem Ruler.rat_spec (q : ℚ) : UnitFraction r.unit q (r.rat q) :=
  (UnitFraction.of_denominator r.denominators q).choose_spec

theorem Ruler.rat_lt (p q : ℚ) : r.rat p < r.rat q ↔ p < q :=
  (r.rat_spec p).lt r.unit_pos (r.rat_spec q)

theorem Ruler.rat_injective : Function.Injective r.rat :=
  (show StrictMono r.rat from fun _ _ e => (r.rat_lt _ _).mpr e).injective

theorem Ruler.rat_surjective : Function.Surjective r.rat := by
  intro x
  obtain ⟨q,h⟩ := r.represents x
  exact ⟨q,(r.rat_spec q).unique r.unit_pos h⟩

def Ruler.calibration : ℚ ≃o r.Entry :=
  ⟨Equiv.ofBijective r.rat ⟨r.rat_injective,r.rat_surjective⟩,
    fun {_ _} => (show StrictMono r.rat from fun _ _ e => (r.rat_lt _ _).mpr e).le_iff_le⟩

theorem Ruler.rat_zero : r.rat 0 = 0 :=
  (r.rat_spec 0).unique r.unit_pos ⟨1,0,one_pos,by simp,by simp⟩

theorem Ruler.rat_one : r.rat 1 = r.unit :=
  (r.rat_spec 1).unique r.unit_pos ⟨1,1,one_pos,rfl,by simp⟩

theorem Ruler.rat_add (p q : ℚ) : r.rat (p + q) = r.rat p + r.rat q :=
  (r.rat_spec (p+q)).unique r.unit_pos ((r.rat_spec p).add (r.rat_spec q))

def Ruler.num (q : ℚ) := (r.rat q).val

theorem Ruler.num_mem (q : ℚ) : U.model.mem (r.num q) r.D := (r.rat q).mem

theorem Ruler.num_all {x} (h : U.model.mem x r.D) : ∃ q, x = r.num q := by
  obtain ⟨q,e⟩ := r.rat_surjective ⟨x,h⟩
  exact ⟨q,(congrArg Ruler.Entry.val e).symm⟩

theorem Ruler.num_inj : Function.Injective r.num :=
  (Ruler.Entry.inj r).comp r.rat_injective

theorem Ruler.num_zero : r.num 0 = r.z := by rw [Ruler.num,r.rat_zero]; rfl

theorem Ruler.num_one : r.num 1 = r.o := by rw [Ruler.num,r.rat_one]; rfl

theorem Ruler.num_lt (p q : ℚ) : EdgeRel_d U.model r.L (r.num p) (r.num q) ↔ p < q :=
  r.rat_lt p q

theorem Ruler.num_sum (p q t : ℚ) :
    TernaryRel_d U.model r.A (r.num p) (r.num q) (r.num t) ↔ p + q = t := by
  rw [Ruler.num,Ruler.num,Ruler.num,r.sum_value,← r.rat_add,r.rat_injective.eq_iff]
  exact eq_comm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
