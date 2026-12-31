import Formalizations.UniversalNull.InsertionPath
import Formalizations.UniversalNull.GroveData
import Formalizations.UniversalNull.CutMark

/-! Both types of mark at birth, and activation at a mark that has
no null obligations. The child endpoint and its fixed algebra are kept
distinct from the base of the old mark. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

variable {s : CutLaw} {L : Type u} {P Q T : CutMark s L}

variable {R H : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra H]

def Digits.zero (R : Type u) [CompleteBooleanAlgebra R] : Digits R where
  val _ n := if n = 0 then ⊤ else ⊥
  total _ := top_unique (le_iSup_of_le 0 (by simp))
  sep _ n m h := by
    by_cases e : n = 0
    · simp [e,show m ≠ 0 from fun a => h (e.trans a.symm)]
    simp [e]

def CutMark.listing (s : CutLaw) (p : L → BoundedHull R) : CutMark s L where
  X := R
  Y := GroveBA (extend s.a R)
  A := pinAlgs (extend s.a R)
  U := tupleAlgs (extend s.a R)
  lower := Grove.base (extend s.a R)
  inj := Grove.base_inj _ (extend_inj s.a)
  frame := groveFrame _ (extend_inj s.a) s.b s.a s.hb s.ha
  data := Classical.choice (grove_data _ (extend_inj s.a) s.b s.a s.hb s.ha
    (fullProbability s.a R))
  fixed := Grove.fixed_iff _
  list := p
  digits := (bound_birth s.a s.ha p).choose
  tests _ := (bound_birth s.a s.ha p).choose_spec

theorem CutMark.listing_over (s : CutLaw) (p : L → BoundedHull R) :
    Nonempty (Over (CutMark.listing s p).lower) :=
  grove_probability _ (extend_inj s.a) (fullProbability s.a R)

variable (s : CutLaw) (f : CompleteLatticeHom R H) (hi : Function.Injective f) (p : Over f)

def CutMark.install : CutMark s (ULift.{u} Empty) where
  X := R
  Y := GroveBA f
  A := pinAlgs f
  U := tupleAlgs f
  lower := Grove.base f
  inj := Grove.base_inj f hi
  frame := groveFrame f hi s.b s.a s.hb s.ha
  data := Classical.choice (grove_data f hi s.b s.a s.hb s.ha p)
  fixed := Grove.fixed_iff _
  list r := isEmptyElim r
  digits := Digits.zero _
  tests h := h.elim fun r => isEmptyElim r

variable {s} (P : CutMark s L) [IsEmpty L]

def CutMark.activate : CutMark s L where
  X := P.A Unit
  Y := P.frame.activation.newY
  A := P.frame.activation.newA
  U := P.frame.activation.newU
  lower := P.frame.activation.baseCol.right
  inj := P.frame.activation.baseCol.injR
  frame := P.frame.activation.frame
  data := P.data.activate
  fixed := P.frame.activation_fixed
  list := fun r => isEmptyElim r
  digits := P.digits.up P.frame.activateArrow.y
  tests h := h.elim fun r => isEmptyElim r

def CutMark.activateMap : CutMap P P.activate where
  base := (P.frame.ground Unit).comp P.lower
  arrow := P.frame.activateArrow
  preserve := P.data.activation_preserves
  comm x := P.frame.activate_fixed _ (fun g => P.stable g x)
  list := fun r => isEmptyElim r
  code := rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
