import Formalizations.UniversalNull.PathQuotients
import Formalizations.UniversalNull.SamplerActivation

/-! A path endpoint above a mark. Insertion uses the presentation
(star H) ×_U A at every endpoint, with actual full random sections. -/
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

structure Endpoint (Y H : Type u) [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra H] where
  map : CompleteLatticeHom Y H
  inj : Function.Injective map

variable (i : Endpoint Y H) (j : Endpoint Y T) (l : Endpoint Y L)

def Endpoint.sample := (rebase (inputs b a Unit) i.map).comp (S.sample Unit)

theorem Endpoint.sample_inj : Function.Injective (i.sample S) :=
  (rebase_inj _ _ i.inj).comp (S.sample_inj Unit)

def Endpoint.cols := Classical.choice
  (columns (i.sample S) (S.pinned Unit) (i.sample_inj S) (S.pinned_inj Unit))

abbrev Endpoint.expanded := ProductBA (i.sample S) (S.pinned Unit)

def Endpoint.old := (i.cols S).left.comp (extend (inputs b a Unit) H)

def Endpoint.inserted := (i.cols S).right

def Endpoint.link : CompleteLatticeHom S.activation.newY (i.expanded S) :=
  carry S.activation.baseCol (i.cols S) (rebase _ i.map) (rebase_inj _ _ i.inj) (fun _ => rfl)

theorem Endpoint.old_inj : Function.Injective (i.old S) :=
  (i.cols S).injL.comp (extend_inj _)

theorem Endpoint.link_inj : Function.Injective (i.link S) :=
  carry_inj S.activation.baseCol (i.cols S) (rebase _ i.map) (rebase_inj _ _ i.inj) (fun _ => rfl)

theorem Endpoint.link_left (v : Extension (inputs b a Unit) Y) :
    i.link S (S.activation.baseCol.left v) = (i.cols S).left (rebase _ i.map v) :=
  carry_left S.activation.baseCol (i.cols S) (rebase _ i.map) (rebase_inj _ _ i.inj)
    (fun _ => rfl) v

theorem Endpoint.link_right (v : A Unit) :
    i.link S (S.activation.baseCol.right v) = i.inserted S v :=
  carry_right S.activation.baseCol (i.cols S) (rebase _ i.map) (rebase_inj _ _ i.inj)
    (fun _ => rfl) v

theorem Endpoint.identified (v : U Unit) :
    (i.cols S).left (rebase _ i.map (S.sample Unit v)) = i.inserted S (S.pinned Unit v) :=
  (i.cols S).comm (i.sample_inj S) v

theorem Endpoint.square :
    PathSquare i.map (i.link S) S.activateArrow.y (i.old S) :=
  (PathSquare.random (inputs b a Unit) i.inj).trans
    (PathSquare.product S.activation.baseCol (i.cols S) (rebase_inj _ _ i.inj) (fun _ => rfl))

variable {S} (D : SamplerData S)
include D in
theorem Endpoint.old_strict : Nonempty (Over (i.old S)) := by
  obtain ⟨p⟩ := D.activation_strict.1
  obtain ⟨q⟩ := enlarge_factor S.activation.baseCol (i.cols S) (S.sample_inj Unit)
    (i.sample_inj S) (rebase _ i.map) (fun _ => rfl) p
  exact ⟨(fullProbability _ _).follow q⟩

include D in
theorem Endpoint.inserted_strict (p : Over i.map) : Nonempty (Over (i.inserted S)) := by
  obtain ⟨q⟩ := D.activation_strict.2
  obtain ⟨r⟩ := (i.square S).over p
  have e : (i.link S).comp S.activation.baseCol.right = i.inserted S :=
    CompleteLatticeHom.ext (i.link_right S)
  rw [← e]
  exact ⟨q.follow r⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
