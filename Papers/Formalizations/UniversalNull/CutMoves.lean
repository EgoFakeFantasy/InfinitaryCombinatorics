import Formalizations.UniversalNull.CutMark

/-! Local changes with fixed list positions. The two lower maps in a
square commute with projection by the orbit formula. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

variable {s : CutLaw} {L : Type u} {P Q T : CutMark s L}

theorem CutMap.correct (m : CutMap P Q) (y : P.Y) :
    project Q.lower (m.arrow.y y) = m.base (project P.lower y) := by
  apply Q.inj
  rw [← m.comm,← orbit_projection Q.lower Q.act.act Q.act.unit Q.act.mul Q.fixed,
    ← orbit_projection P.lower P.act.act P.act.unit P.act.mul P.fixed,_root_.map_iSup]
  exact iSup_congr fun g => (m.arrow.base_act g y).symm

variable (P : CutMark s L)

section Fixed

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ]

def CutMark.random : CutMark s L where
  X := Extension γ P.X
  Y := Extension γ P.Y
  A := withInput γ P.A
  U := withInput γ P.U
  lower := rebase γ P.lower
  inj := rebase_inj _ _ P.inj
  frame := P.frame.addFixed γ
  data := P.data.addFixed γ
  fixed v := (rebase_fixed γ P.frame.baseAct.map P.lower P.fixed v).trans
    (forall_congr' fun g => (present γ P.Y).injective.eq_iff)
  list r := (P.list r).up (extend γ P.X)
  digits := P.digits.up (extend γ P.Y)
  tests h := (P.tests h).random γ

def CutMark.randomMap : CutMap P (P.random γ) where
  base := extend γ P.X
  arrow := P.frame.fixedArrow γ
  preserve := P.data.fixed_preserves γ
  comm _ := rfl
  list _ := rfl
  code := rfl

end Fixed

section Product
variable {R W : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    (r : ProductRoot P.frame R W) {x : CompleteLatticeHom R P.X}
    (c : Columns x r.w) (e : ∀ z, P.lower (x z) = r.y z)

def CutMark.product : CutMark s L where
  X := ProductBA x r.w
  Y := r.newY
  A := r.newA
  U := r.newU
  lower := carry c r.baseCol P.lower P.inj e
  inj := carry_inj _ _ _ P.inj e
  frame := r.frame
  data := r.data P.data
  fixed := carry_fixed c r.baseCol P.lower P.inj e r.newBaseAct P.fixed
  list t := (P.list t).up c.left
  digits := P.digits.up r.baseCol.left
  tests h := (P.tests h).product c r.baseCol P.inj e

def CutMark.productMap : CutMap P (P.product r c e) where
  base := c.left
  arrow := r.arrow
  preserve := r.preserves P.data
  comm z := (carry_left c r.baseCol P.lower P.inj e z).symm
  list _ := rfl
  code := rfl

end Product

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
