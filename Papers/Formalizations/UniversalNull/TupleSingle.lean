import Formalizations.UniversalNull.GroveNaturality

/-! The one-coordinate forcing is the original complete algebra over
the given prefix. This includes every element, and fixes the specified
prefix embedding on the nose. -/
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


def openHomeo (e : X ≃ₜ Y) : OpenArrow X Y := ⟨e,e.continuous,e.isOpenMap⟩

def catHomeo (e : X ≃ₜ Y) : CatBA Y ≃o CatBA X where
  toFun := (openHomeo e).up
  invFun := (openHomeo e.symm).up
  left_inv := by
    intro x
    obtain ⟨_,h,rfl⟩ := region_rep x
    rw [OpenArrow.up_open,OpenArrow.up_open]
    apply region_eq
    ext z
    simp [openHomeo]
  right_inv := by
    intro x
    obtain ⟨_,h,rfl⟩ := region_rep x
    rw [OpenArrow.up_open,OpenArrow.up_open]
    apply region_eq
    ext z
    simp [openHomeo]
  map_rel_iff' := by
    intro x y
    change (openHomeo e).up x ≤ (openHomeo e).up y ↔ x ≤ y
    rw [← inf_eq_left,← InfHomClass.map_inf,
      ((openHomeo e).inj e.surjective).eq_iff,inf_eq_left]


open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)


def singletonFibre : FibrePoint f Unit ≃ₜ Point T where
  toFun x := x.slot ()
  invFun z := ⟨rootOf f z,fun _ => z,fun _ => rfl⟩
  left_inv z := FibrePoint.raw_inj f (Prod.ext (z.agree ()) (funext fun i => by cases i; rfl))
  right_inv _ := rfl
  continuous_toFun := FibrePoint.slot_cont f ()
  continuous_invFun := FibrePoint.cont f (rootOf_cont f) (fun _ => continuous_id)

def tupleSingle : T ≃o TupleBA f Unit := (catStone T).trans (catHomeo (singletonFibre f))

theorem tupleSingle_trace (t : T) :
    tupleSingle f t = region ((trace_open t).preimage (FibrePoint.slot_cont f ())) := rfl

theorem tupleSingle_over (r : R) : tupleSingle f (f r) = tupleBase f Unit r := by
  rw [tupleSingle_trace]
  change _ = region ((trace_open r).preimage (FibrePoint.root_cont f))
  apply region_eq
  ext z
  change rootOf f (z.slot ()) r ↔ z.root r
  rw [z.agree]

def oneFibreRow (R : Type u) [CompleteBooleanAlgebra R] (t : T) : FibreRow R T Unit :=
  ⟨⊤,fun _ => stoneLabel t⟩

theorem tupleSingle_val (t : T) : tupleSingle f t = (oneFibreRow R t).val f := by
  rw [tupleSingle_trace,FibreRow.val]
  apply region_eq
  ext z
  exact ⟨fun h => ⟨by simp [oneFibreRow],fun i => by cases i; exact h⟩,fun k => k.2 ()⟩

variable (hi : Function.Injective f)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

theorem groveJ_single (t : T) :
    sections (inputs b a Unit) (Grove f) (groveJ f hi b a hb ha Unit (tupleSingle f t)) =
      event _ _ ((oneFibreRow R t).meas f) := by rw [tupleSingle_val,groveJ_read]


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
