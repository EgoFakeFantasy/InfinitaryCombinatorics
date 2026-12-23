import Formalizations.UniversalNull.CategoryEvent

/-! Lift an action to the whole category algebra by inverse images. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    [BaireSpace X] [BaireSpace Y] [BaireSpace Z]


structure SpaceAction (X : Type u) [TopologicalSpace X] where
  run : Move → X → X
  one : ∀ x, run 1 x = x
  mul : ∀ g h x, run g (run h x) = run (g*h) x
  cont : ∀ g, Continuous (run g)

variable (s : SpaceAction X)

theorem SpaceAction.op (g : Move) : IsOpenMap (s.run g) :=
  IsOpenMap.of_inverse (s.cont g⁻¹) (fun x => by rw [s.mul,mul_inv_cancel,s.one])
    (fun x => by rw [s.mul,inv_mul_cancel,s.one])

def SpaceAction.go (g : Move) : OpenArrow X X := ⟨s.run g⁻¹,s.cont _,s.op _⟩

theorem SpaceAction.unit (x : CatBA X) : (s.go 1).up x = x := by
  obtain ⟨_,h,rfl⟩ := region_rep x
  rw [OpenArrow.up_open]
  apply region_eq
  ext z
  simp [go,s.one]

theorem SpaceAction.prod (g h : Move) (x : CatBA X) :
    (s.go g).up ((s.go h).up x) = (s.go (g*h)).up x := by
  obtain ⟨_,k,rfl⟩ := region_rep x
  rw [OpenArrow.up_open,OpenArrow.up_open,OpenArrow.up_open]
  apply region_eq
  ext z
  simp [go,s.mul]

def SpaceAction.act : Dynamics (CatBA X) where
  map g := {
    toFun := (s.go g).up
    invFun := (s.go g⁻¹).up
    left_inv := fun x => (s.prod g⁻¹ g x).trans (by rw [inv_mul_cancel,s.unit])
    right_inv := fun x => (s.prod g g⁻¹ x).trans (by rw [mul_inv_cancel,s.unit])
    map_rel_iff' := by
      intro x y
      change (s.go g).up x ≤ (s.go g).up y ↔ x ≤ y
      refine ⟨fun h => ?_,fun h => OrderHomClass.mono _ h⟩
      have l := OrderHomClass.mono (s.go g⁻¹).up h
      rwa [s.prod,s.prod,inv_mul_cancel,s.unit,s.unit] at l }
  one := s.unit
  mul := s.prod

theorem SpaceAction.map_open (g : Move) {U : Set X} (h : IsOpen U) :
    s.act.map g (region h) = region (h.preimage (s.cont g⁻¹)) := rfl

theorem SpaceAction.comm (t : SpaceAction Y) (d : OpenArrow X Y)
    (e : ∀ g x, d.map (s.run g x) = t.run g (d.map x)) (g : Move) (y : CatBA Y) :
    s.act.map g (d.up y) = d.up (t.act.map g y) := by
  obtain ⟨_,h,rfl⟩ := region_rep y
  rw [OpenArrow.up_open,s.map_open,t.map_open,OpenArrow.up_open]
  apply region_eq
  ext z
  simp [e]


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
