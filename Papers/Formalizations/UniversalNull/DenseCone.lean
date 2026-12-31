import Formalizations.UniversalNull.PathEndpoints

/-! A concrete completion of a Boolean chain, possibly obtained
from a larger index set. Each pair of marks in a growing diagram
has its own common tail. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

variable {κ : Type u} [LinearOrder κ] {B C : κ → Type u}
    [∀ i, CompleteBooleanAlgebra (B i)] [∀ i, CompleteBooleanAlgebra (C i)]
    {E : BooleanChain B} {F : BooleanChain C}
    {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

structure DenseCone (E : BooleanChain B) (M : Type u) [CompleteBooleanAlgebra M] where
  inc : ∀ i, CompleteLatticeHom (B i) M
  inj : ∀ i, Function.Injective (inc i)
  comp : ∀ {i j} (h : i ≤ j), (inc j).comp (E.step h) = inc i
  dense : ∀ x, x ≠ ⊥ → ∃ i v, inc i v ≠ ⊥ ∧ inc i v ≤ x

def BooleanChain.coneAtEnd (E : BooleanChain B) : DenseCone E E.limit :=
  ⟨E.into,E.into_inj,fun h => E.into_step h,E.dense⟩

variable (a : DenseCone E M)

theorem DenseCone.eq_old {i j} (h : i ≤ j) (x : B i) :
    a.inc j (E.step h x) = a.inc i x :=
  DFunLike.congr_fun (a.comp h) x

theorem DenseCone.tail (i : κ) (v : M) (n : v ≠ ⊥) :
    ∃ j : Set.Ici i, ∃ x, a.inc j.val x ≠ ⊥ ∧ a.inc j.val x ≤ v := by
  obtain ⟨j,x,p,t⟩ := a.dense v n
  refine ⟨⟨max i j,le_max_left _ _⟩,E.step (le_max_right i j) x,?_⟩
  rw [a.eq_old]
  exact ⟨p,t⟩

theorem DenseCone.to_end :
    ∃ f : M ≃o E.limit, ∀ i x, f (a.inc i x) = E.into i x :=
  union_iso a.inc E.into a.inj E.into_inj (fun _ _ h x =>
    ⟨E.step h x,a.eq_old h x,E.into_old h x⟩) a.dense E.dense

def DenseCone.iso := a.to_end.choose

theorem DenseCone.forward (i) (x : B i) : a.iso (a.inc i x) = E.into i x :=
  a.to_end.choose_spec i x

theorem DenseCone.reverse (i) (x : B i) : a.iso.symm (E.into i x) = a.inc i x :=
  a.iso.symm_apply_eq.mpr (a.forward i x).symm

def DenseCone.edge (i) : Endpoint (B i) M := ⟨a.inc i,a.inj i⟩

theorem DenseCone.ext {f g : Endpoint M N}
    (e : ∀ i, (a.edge i).thenMap f = (a.edge i).thenMap g) : f = g :=
  Endpoint.ext fun x => DFunLike.congr_fun
    (union_ext a.inc a.dense f.map g.map (fun i y => congrArg (fun t => t.map y) (e i))) x


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
