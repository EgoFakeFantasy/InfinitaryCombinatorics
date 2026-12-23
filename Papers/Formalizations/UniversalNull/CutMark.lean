import Formalizations.UniversalNull.BoundTests

/-! Uniform local objects for ordered diagrams. A mark carries the
whole sampler including at a null operation: the relative forest with
a random natural label supplies both structures. A mark used for
activation has an empty promise list. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

structure CutLaw where
  b : Measure Bool
  a : Measure ℕ
  [pb : IsProbabilityMeasure b]
  [pa : IsProbabilityMeasure a]
  hb : ∀ i, 0 < b {i}
  ha : ∀ i, 0 < a {i}

attribute [instance] CutLaw.pb CutLaw.pa

structure CutMark (s : CutLaw) (L : Type u) where
  X : Type u
  Y : Type u
  [cx : CompleteBooleanAlgebra X]
  [cy : CompleteBooleanAlgebra Y]
  A : ∀ F : Type, [PinSet F] → Type u
  U : ∀ F : Type, [PinSet F] → Type u
  [ca : ∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
  [cu : ∀ F [PinSet F], CompleteBooleanAlgebra (U F)]
  lower : CompleteLatticeHom X Y
  inj : Function.Injective lower
  frame : SamplerFrame s.b s.a s.hb s.ha Y A U
  data : SamplerData frame
  fixed : ∀ v, v ∈ range lower ↔ ∀ g, frame.baseAct.map g v = v
  list : L → BoundedHull X
  digits : Digits Y
  tests : Nonempty L → BoundTests lower list digits

attribute [instance] CutMark.cx CutMark.cy CutMark.ca CutMark.cu

variable {s : CutLaw} {L : Type u} {P Q T : CutMark s L}

def CutMark.act (P : CutMark s L) : FixedAction Move P.lower :=
  ⟨P.frame.baseAct.map,P.frame.baseAct.one,P.frame.baseAct.mul,P.fixed⟩

theorem CutMark.stable (P : CutMark s L) (g : Move) (x : P.X) :
    P.frame.baseAct.map g (P.lower x) = P.lower x :=
  (P.fixed _).mp (mem_range_self x) g

theorem CutMark.points (P : CutMark s L) (x : ℕ → P.X) :
    P.lower (⨆ r, (P.list r).shell.belongs x) ≤
      ⨆ r, ((P.list r).bound.up P.lower).limsup P.digits (P.lower ∘ x) := by
  rcases isEmpty_or_nonempty L with e|e
  · rw [iSup_of_empty,iSup_of_empty,BotHomClass.map_bot]
  exact (P.tests e).points x

structure CutMap (P Q : CutMark s L) where
  base : CompleteLatticeHom P.X Q.X
  arrow : FrameArrow P.frame Q.frame
  preserve : arrow.Preserves P.data Q.data
  comm : ∀ x, arrow.y (P.lower x) = Q.lower (base x)
  list : ∀ r, (P.list r).up base = Q.list r
  code : P.digits.up arrow.y = Q.digits

theorem CutMap.inj (m : CutMap P Q) : Function.Injective m.base := by
  intro x y eq
  apply P.inj
  apply m.arrow.base_inj
  rw [m.comm,m.comm,eq]

def CutMap.ident (P : CutMark s L) : CutMap P P :=
  ⟨CompleteLatticeHom.id _,FrameArrow.ident P.frame,FrameArrow.preserve_id _,fun _ => rfl,
    fun _ => rfl,rfl⟩

def CutMap.thenMap (m : CutMap P Q) (n : CutMap Q T) : CutMap P T where
  base := n.base.comp m.base
  arrow := m.arrow.thenMap n.arrow
  preserve := m.preserve.trans n.preserve
  comm x := (congrArg n.arrow.y (m.comm x)).trans (n.comm _)
  list r := (congrArg (fun p => BoundedHull.up p n.base) (m.list r)).trans (n.list r)
  code := (congrArg (fun d => Digits.up d n.arrow.y) m.code).trans n.code

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
