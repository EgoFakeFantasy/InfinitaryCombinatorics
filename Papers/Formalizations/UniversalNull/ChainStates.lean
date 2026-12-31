import Formalizations.UniversalNull.ChainProbability
import Formalizations.UniversalNull.SamplerChain

/-! The four families of states at the same completion. The target for
the reverse state is the full final random algebra. -/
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

variable {κ : Type u} [Preorder κ]
    {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : κ → Type u} [∀ j, CompleteBooleanAlgebra (Y j)]
    {A U : κ → ∀ F : Type, [PinSet F] → Type u}
    [∀ j F [PinSet F], CompleteBooleanAlgebra (A j F)]
    [∀ j F [PinSet F], CompleteBooleanAlgebra (U j F)]
variable {S : ∀ j, SamplerFrame b a hb ha (Y j) (A j) (U j)}
    {D : ∀ j, SamplerData (S j)} (P : SamplerChain S D)
variable [IsDirectedOrder κ]
variable [Nonempty κ]

theorem SamplerChain.ground_exists (F : Type) [PinSet F] :
    ∃ q : Over (P.ground F).induced, ∀ i, Coherent ((P.aChain F).into i)
      (P.yChain.into i) ((D i).groundProb F).val q.val :=
  (P.ground F).probability (fun i => (D i).groundProb F) (fun h => (P.preserve h).ground F)

theorem SamplerChain.pos_exists [PinSet I] [PinSet J] (f : I ↪ J) :
    ∃ q : Over (P.position f).induced, ∀ i, Coherent ((P.aChain J).into i)
      ((P.aChain I).into i) ((D i).posProb f).val q.val :=
  (P.position f).probability (fun i => (D i).posProb f) (fun h => (P.preserve h).position f)

theorem SamplerChain.forward_exists (C : Table) :
    ∃ q : StateName P.endY (P.endA (Fin C.n)), ∀ i,
      Coherent (P.yChain.into i) ((P.aChain (Fin C.n)).into i) ((D i).forward C).val q.val :=
  P.yChain.state (fun i => (D i).forward C) (P.aChain (Fin C.n)).into
    (fun h => ⟨_,(P.aChain _).into_step h,(P.preserve h).forward C⟩)

def SamplerChain.bInto (i : κ) := rebase (inputs b a Unit) (P.yChain.into i)

theorem SamplerChain.reverse_exists :
    ∃ q : StateName (P.endA Unit) (Extension (inputs b a Unit) P.endY), ∀ i,
      Coherent ((P.aChain Unit).into i) (P.bInto i) (D i).reverse.val q.val := by
  apply (P.aChain Unit).state (fun i => (D i).reverse) P.bInto
  intro i j h
  refine ⟨rebase _ (P.yChain.step h),?_,(P.preserve h).reverse⟩
  apply CompleteLatticeHom.ext
  intro v
  rw [CompleteLatticeHom.comp_apply,bInto,bInto,rebase_comp,P.yChain.into_step]

def SamplerChain.forward (C : Table) := (P.forward_exists C).choose

def SamplerChain.reverse := P.reverse_exists.choose

include P in
theorem SamplerChain.shift_eq (i j : κ) : (D i).shift = (D j).shift := by
  obtain ⟨k,h,l⟩ := exists_ge_ge i j
  exact (P.preserve h).shift.trans (P.preserve l).shift.symm

theorem SamplerChain.possible :
    ForwardPossible (law b a) (fun C v => (P.forward C).supp v ≠ ⊥) := by
  intro v nv L reg ε pos
  obtain ⟨i,z,n,l⟩ := P.yChain.dense_ne v nv
  obtain ⟨C,m,h⟩ := (D i).possible z n L reg ε pos
  exact ⟨C,m,limit_active P.yChain.into (P.aChain (Fin C.n)).into
    (fun j => ((D j).forward C).strict) (P.forward C).strict
    (P.forward_exists C).choose_spec (P.aChain (Fin C.n)).into_inj i z l h⟩

theorem SamplerChain.hit (x : P.endA Unit) (n : x ≠ ⊥) :
    ∃ g, P.reverse.supp ((P.aAct Unit).act.map g x) ≠ ⊥ := by
  obtain ⟨i,z,nz,l⟩ := (P.aChain Unit).dense_ne x n
  obtain ⟨g,h⟩ := (D i).hit z nz
  have le := ((P.aAct Unit).act.map g).monotone l
  rw [← (P.aAct Unit).dense.comm] at le
  exact ⟨g,limit_active (P.aChain Unit).into P.bInto (fun j => (D j).reverse.strict)
    P.reverse.strict P.reverse_exists.choose_spec
    (fun j => rebase_inj _ _ (P.yChain.into_inj j)) i _ le h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
