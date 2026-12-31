import Formalizations.UniversalNull.MarkedDiagram

/-! A commuting square whose two change-of-coordinates maps are
onto transports every strictly positive state. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

open MeasurableSpace Synchronous
variable {Z : Type u} [CompleteBooleanAlgebra Z]

theorem Endpoint.reflect (b : Endpoint Q Q') (x y) :
    b.map x ≤ b.map y ↔ x ≤ y := by
  rw [← inf_eq_left,← InfHomClass.map_inf,b.inj.eq_iff,inf_eq_left]

def Endpoint.orderIso (b : Endpoint Q Q') (h : Function.Surjective b.map) : Q ≃o Q' :=
  OrderIso.ofSurjective ⟨⟨b.map,b.inj⟩,fun {x y} => b.reflect x y⟩ h

theorem Endpoint.iso_project (f : Endpoint Q R) (g : Endpoint Q' W)
    (a : Endpoint Q Q') (b : Endpoint R W) (ha : Function.Surjective a.map)
    (e : ∀ x, b.map (f.map x) = g.map (a.map x)) (y : R) :
    project g.map (b.map y) = a.map (project f.map y) := by
  have t (z : Q') : project g.map (b.map y) ≤ z ↔ a.map (project f.map y) ≤ z := by
    obtain ⟨v,rfl⟩ := ha z
    rw [project_le,← e,b.reflect,a.reflect,project_le]
  exact le_antisymm ((t _).mpr le_rfl) ((t _).mp le_rfl)

theorem Endpoint.isomorphic (f : Endpoint Q R) (g : Endpoint Q' W)
    (a : Endpoint Q Q') (b : Endpoint R W) (ha : Function.Surjective a.map)
    (hb : Function.Surjective b.map) (e : ∀ x, b.map (f.map x) = g.map (a.map x)) :
    f.Lifts g a b := by
  have k := f.iso_project g a b ha e
  refine ⟨f.inj,g.inj,a.inj,b.inj,e,k,?_⟩
  intro p
  let c := (asComplete (b.orderIso hb).symm).toBoundedLatticeHom
  have eq (z : R) : c (b.map z) = z := (b.orderIso hb).symm_apply_apply z
  let d := stonePull a.map.toBoundedLatticeHom
  let q (x : Point Q') (z : W) := p.val (d x) (c z)
  have h : StrictName (project g.map) q := by
    refine ⟨fun x => (p.property.charge (d x)).pull c,fun z =>
      readable_pull _ _ (Relative.proj_gc a.map) (p.property.read (c z)),?_⟩
    intro z
    obtain ⟨y,rfl⟩ := hb z
    change ∀ᶠ x in residual (Point Q'), 0 < p.val (d x) (c (b.map y)) ↔
      x (project g.map (b.map y))
    rw [k,eq]
    exact (residual_pull _ _ (Relative.proj_gc a.map)).eventually (p.property.support y)
  exact ⟨⟨q,h⟩,fun z => Eventually.of_forall fun x =>
    congrArg (p.val (d x)) (eq z)⟩

theorem Endpoint.iso_absolute (a : Endpoint Q R) (h : Function.Surjective a.map)
    (c : Charged Q) : Absolute a.map :=
  absolute_of_over c a.inj (Classical.choice (Over.of_bijective a.map ⟨a.inj,h⟩))


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
