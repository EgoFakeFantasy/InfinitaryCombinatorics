import Formalizations.UniversalNull.ScaleCarrier

/-! The ternary addition graph and the strict order on the decoded
scale make it an ordered abelian group, with no ring assumption. -/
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

theorem Ruler.plus_zero (x : r.Entry) : x + 0 = x :=
  ((r.sum_value x 0 x).mp (r.sum.2.1 _ x.mem)).symm

theorem Ruler.plus_comm (x y : r.Entry) : x + y = y + x :=
  (r.sum_value y x _).mp (r.sum.2.2.2 _ x.mem _ y.mem _ (x+y).mem (r.add_spec x y))

theorem Ruler.plus_assoc (x y z : r.Entry) : x + y + z = x + (y + z) :=
  (r.sum_value x (y+z) _).mp (r.assoc _ x.mem _ y.mem _ z.mem _ (x+y).mem _ (y+z).mem
    _ (x+y+z).mem (r.add_spec x y) (r.add_spec y z) (r.add_spec (x+y) z))

theorem Ruler.plus_neg (x : r.Entry) : x + -x = 0 :=
  ((r.sum_value x (-x) 0).mp (r.sum.2.2.1 _ x.mem).choose_spec.2).symm

instance : AddCommGroup r.Entry where
  add_assoc := r.plus_assoc
  add_comm := r.plus_comm
  add_zero := r.plus_zero
  zero_add x := (r.plus_comm 0 x).trans (r.plus_zero x)
  neg_add_cancel x := (r.plus_comm (-x) x).trans (r.plus_neg x)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : IsOrderedAddMonoid r.Entry where
  add_le_add_left x y h z := by
    rcases h.eq_or_lt with e|l
    · exact (congrArg (· + z) e).le
    exact le_of_lt (show x + z < y + z from r.shift _ x.mem _ y.mem _ z.mem
      _ (x+z).mem _ (y+z).mem (r.add_spec x z) (r.add_spec y z) l)

theorem Ruler.less_value (x y : r.Entry) :
    EdgeRel_d U.model r.L x.val y.val ↔ x < y := Iff.rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
