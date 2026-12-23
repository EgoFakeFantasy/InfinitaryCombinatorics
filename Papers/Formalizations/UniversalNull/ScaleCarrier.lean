import Formalizations.UniversalNull.UnitFractions
import Formalizations.UniversalNull.FiniteRows

/-! Decode an arbitrary witness of the scale axioms in a model with
standard natural numbers. The carrier and both operations come from that witness. -/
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

structure Ruler (U : StandardWorld.{u}) where
  D : U.model.Domain
  L : U.model.Domain
  A : U.model.Domain
  z : U.model.Domain
  o : U.model.Domain
  d : U.model.Domain
  spec : Scale_d U.model U.w D L A z o d

structure Ruler.Entry (r : Ruler U) where
  val : U.model.Domain
  mem : U.model.mem val r.D

variable (r : Ruler U)

theorem Ruler.Entry.inj : Function.Injective (Ruler.Entry.val (r := r)) := by
  rintro ⟨x,h⟩ ⟨y,k⟩ e
  cases (show x = y from e)
  rfl

theorem Ruler.order : ScaleOrder_d U.model r.D r.L := r.spec.2.2.2.1

theorem Ruler.sum : ScaleSum_d U.model r.D r.A r.z := r.spec.2.2.2.2.1

theorem Ruler.assoc : ScaleAssoc_d U.model r.D r.A := r.spec.2.2.2.2.2.1

theorem Ruler.shift : ScaleShift_d U.model r.D r.L r.A := r.spec.2.2.2.2.2.2.1

theorem Ruler.half : HalfScale_d U.model U.w r.D r.A r.o r.d :=
  r.spec.2.2.2.2.2.2.2.2.1

theorem Ruler.recips : Reciprocals_d U.model U.w r.D r.A r.z r.o :=
  r.spec.2.2.2.2.2.2.2.2.2.1

theorem Ruler.fractions : Fractions_d U.model U.w r.D r.A r.z r.o :=
  r.spec.2.2.2.2.2.2.2.2.2.2

def Ruler.before (x y : r.Entry) := EdgeRel_d U.model r.L x.val y.val

instance : IsStrictTotalOrder r.Entry r.before where
  irrefl x := r.order.1 _ x.mem
  trans x y z := r.order.2.2 _ x.mem _ y.mem _ z.mem
  toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {x y} =>
    (r.order.2.1 _ x.mem _ y.mem).imp_right
      (Or.imp_left fun e => Ruler.Entry.inj r (U.extensional.eq_of_same_members _ _ e))

open Classical in
instance : LinearOrder r.Entry := linearOrderOfSTO r.before

instance : Zero r.Entry := ⟨⟨r.z,r.spec.1⟩⟩

def Ruler.unit : r.Entry := ⟨r.o,r.spec.2.1⟩

theorem Ruler.unit_pos : 0 < r.unit := r.spec.2.2.1

instance : Add r.Entry where
  add x y :=
    let h := r.sum.1 _ x.mem _ y.mem
    ⟨h.choose,h.choose_spec.1⟩

instance : Neg r.Entry where
  neg x :=
    let h := r.sum.2.2.1 _ x.mem
    ⟨h.choose,h.choose_spec.1⟩

theorem Ruler.sum_value (x y z : r.Entry) :
    TernaryRel_d U.model r.A x.val y.val z.val ↔ z = x + y :=
  ((r.sum.1 _ x.mem _ y.mem).choose_spec.2 _ z.mem).trans
    ⟨fun h => Ruler.Entry.inj r (U.extensional.eq_of_same_members _ _ h),
     fun h => by rw [h]; intro; rfl⟩

theorem Ruler.add_spec (x y : r.Entry) :
    TernaryRel_d U.model r.A x.val y.val (x + y).val := (r.sum_value x y _).mpr rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
