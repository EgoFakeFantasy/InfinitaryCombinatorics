import Formalizations.UniversalNull.ExpandedEndpoint

/-! Inclusions above a mark, also inside a retained child, are
transported functorially. Every old state extends, and the paths agree
on arbitrary joint events of the normalized product. -/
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
variable {i : Endpoint Y H} {j : Endpoint Y T} {l : Endpoint Y L}

structure EndpointMap (i : Endpoint Y H) (j : Endpoint Y T) where
  map : CompleteLatticeHom H T
  inj : Function.Injective map
  eq : ∀ y, map (i.map y) = j.map y

variable (e : EndpointMap i j) (r : EndpointMap j l)

def EndpointMap.comp : EndpointMap i l where
  map := r.map.comp e.map
  inj := r.inj.comp e.inj
  eq y := by rw [CompleteLatticeHom.comp_apply,e.eq,r.eq]

theorem EndpointMap.ext {e r : EndpointMap i j} (h : ∀ y, e.map y = r.map y) : e = r := by
  cases e
  cases r
  congr
  exact CompleteLatticeHom.ext h

theorem EndpointMap.rebase_eq (v : Extension (inputs b a Unit) Y) :
    rebase (inputs b a Unit) e.map (rebase _ i.map v) = rebase _ j.map v := by
  rw [rebase_comp,show e.map.comp i.map = j.map from CompleteLatticeHom.ext e.eq]

theorem EndpointMap.sample_eq (x : U Unit) :
    rebase (inputs b a Unit) e.map (i.sample S x) = j.sample S x :=
  e.rebase_eq _

def EndpointMap.up := carry (i.cols S) (j.cols S) (rebase _ e.map) (rebase_inj _ _ e.inj)
  (e.sample_eq S)

theorem EndpointMap.square : PathSquare e.map (e.up S) (i.old S) (j.old S) :=
  (PathSquare.random (inputs b a Unit) e.inj).trans
    (PathSquare.product (i.cols S) (j.cols S) (rebase_inj _ _ e.inj) (e.sample_eq S))

theorem EndpointMap.left (x : Extension (inputs b a Unit) H) :
    e.up S ((i.cols S).left x) = (j.cols S).left (rebase _ e.map x) :=
  carry_left _ _ _ (rebase_inj _ _ e.inj) (e.sample_eq S) _

theorem EndpointMap.right (x : A Unit) :
    e.up S ((i.cols S).right x) = (j.cols S).right x :=
  carry_right _ _ _ (rebase_inj _ _ e.inj) (e.sample_eq S) _

theorem EndpointMap.link : (e.up S).comp (i.link S) = j.link S := by
  apply rectangle_ext S.activation.baseCol
  · intro z
    rw [CompleteLatticeHom.comp_apply,i.link_left,e.left,e.rebase_eq,j.link_left]
  intro w
  rw [CompleteLatticeHom.comp_apply,i.link_right,j.link_right]
  exact e.right S w

theorem EndpointMap.comp_up : (e.comp r).up S = (r.up S).comp (e.up S) := by
  apply rectangle_ext (i.cols S)
  · intro z
    rw [CompleteLatticeHom.comp_apply,left,e.left,r.left,rebase_comp]
    rfl
  intro w
  rw [CompleteLatticeHom.comp_apply,right,e.right,r.right]

theorem EndpointMap.compare {Q : Type u} [CompleteBooleanAlgebra Q]
    {m : Endpoint Y Q} (v : EndpointMap i m) (t : EndpointMap m l)
    (eq : ∀ z, r.map (e.map z) = t.map (v.map z)) (x : i.expanded S) :
    r.up S (e.up S x) = t.up S (v.up S x) := by
  have h : e.comp r = v.comp t := EndpointMap.ext eq
  have g := congrArg (fun f : EndpointMap i l => f.up S) h
  rw [comp_up,comp_up] at g
  exact DFunLike.congr_fun g x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
