import Formalizations.UniversalNull.EndpointSquares

/-! Both arrows of an insertion agree at the old lower cut. This includes
all earlier lower algebras. Any path whose lower algebra stays put has
a square preserving arbitrary strictly positive probability names. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp
variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {A U : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]

open Relative
variable {H T L : Type u} [CompleteBooleanAlgebra H] [CompleteBooleanAlgebra T]
    [CompleteBooleanAlgebra L] (S : SamplerFrame b a hb ha Y A U)

def SamplerFrame.fixedRoot : ProductRoot S (FixedBA S.baseAct) (FixedBA S.baseAct) where
  y := fixedIn S.baseAct
  w := CompleteLatticeHom.id _
  iy := fixedIn_inj _
  iw := Function.injective_id
  fix := fixedIn_fixed _

theorem SamplerFrame.activate_fixed (x : Y) (fix : ∀ g, S.baseAct.map g x = x) :
    S.activateArrow.y x = S.activation.baseCol.right (S.ground Unit x) := by
  obtain ⟨v,rfl⟩ := (fixedIn_range S.baseAct x).mpr fix
  have eq := S.activation_agrees (S.fixedRoot.uMap Unit v)
  rw [S.fixedRoot.sample,S.fixedRoot.pin] at eq
  exact eq

variable (i : Endpoint Y H)

theorem Endpoint.agreement (x : Y) (fix : ∀ g, S.baseAct.map g x = x) :
    i.old S (i.map x) = i.inserted S (S.ground Unit x) := by
  rw [(i.square S).comm,S.activate_fixed x fix,i.link_right]

theorem Endpoint.prefix_agreement (f : CompleteLatticeHom T Y)
    (fix : ∀ g t, S.baseAct.map g (f t) = f t) :
    (i.old S).comp (i.map.comp f) = (i.inserted S).comp ((S.ground Unit).comp f) :=
  CompleteLatticeHom.ext fun t => i.agreement S (f t) (fun g => fix g t)

variable {S} (D : SamplerData S)
include D in
theorem Endpoint.before (f : CompleteLatticeHom T H) (fi : Function.Injective f) :
    PathSquare f ((i.old S).comp f) (CompleteLatticeHom.id _) (i.old S) := by
  obtain ⟨p⟩ := i.old_strict D
  exact PathSquare.fixed_lower fi (i.old_inj S) p

include D in
theorem Endpoint.replacement (p : Over i.map) (f : CompleteLatticeHom T (A Unit))
    (fi : Function.Injective f) :
    PathSquare f ((i.inserted S).comp f) (CompleteLatticeHom.id _) (i.inserted S) := by
  obtain ⟨q⟩ := i.inserted_strict D p
  exact PathSquare.fixed_lower fi (i.cols S).injR q

include D in
theorem Endpoint.paths (p : Over i.map) :
    Nonempty (Over (i.link S)) ∧ Nonempty (Over (i.old S)) ∧
    Nonempty (Over (i.inserted S)) ∧
    PathSquare i.map (i.link S) S.activateArrow.y (i.old S) :=
  ⟨(i.square S).over p,i.old_strict D,i.inserted_strict D p,i.square S⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
