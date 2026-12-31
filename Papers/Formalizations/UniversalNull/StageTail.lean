import Formalizations.UniversalNull.PathContinuity
import Formalizations.UniversalNull.DenseCone

/-! Restricting to stages after the appearance of finitely many
marks does not alter a completion, and preserves continuity. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

variable {κ τ σ : Type u} [LinearOrder κ] [LinearOrder τ] [LinearOrder σ]
    {B : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)]

structure StageTail (τ κ : Type u) [LinearOrder τ] [LinearOrder κ] where
  index : τ → κ
  mono : StrictMono index
  upper : ∀ i j, index i ≤ j → ∃ k, index k = j

variable (E : BooleanChain B) (f : StageTail τ κ)

def BooleanChain.onTail : BooleanChain (fun i => B (f.index i)) where
  step h := E.step (f.mono.monotone h)
  inj h := E.inj _
  self _ := E.self _
  comp _ _ := E.comp _ _

def BooleanChain.coneTail [Nonempty τ] : DenseCone (E.onTail f) E.limit where
  inc i := E.into (f.index i)
  inj _ := E.into_inj _
  comp _ := E.into_step _
  dense x n := by
    obtain ⟨j,y,p,t⟩ := E.dense x n
    let i := Classical.arbitrary τ
    obtain ⟨k,e⟩ := f.upper i _ (le_max_left (f.index i) j)
    have h : j ≤ f.index k := (le_max_right _ _).trans_eq e.symm
    refine ⟨k,E.step h y,?_⟩
    rw [E.into_old]
    exact ⟨p,t⟩

theorem BooleanChain.tail_cont (h : E.Continuous) : (E.onTail f).Continuous := by
  rintro i ⟨o,oi⟩ lim v n
  have l (j) (ji : j < f.index i) : ∃ k, j < k ∧ k < f.index i := by
    rcases lt_or_ge j (f.index o) with t|t
    · exact ⟨_,t,f.mono oi⟩
    obtain ⟨a,rfl⟩ := f.upper o j t
    obtain ⟨k,x,y⟩ := lim a (f.mono.lt_iff_lt.mp ji)
    exact ⟨_,f.mono x,f.mono y⟩
  obtain ⟨j,x,m,t⟩ := h.tail (f.mono oi) l v n
  obtain ⟨k,e⟩ := f.upper o j.val j.property.1
  have ki := f.mono.lt_iff_lt.mp (e.trans_lt j.property.2)
  have r : j.val ≤ f.index k := e.ge
  refine ⟨k,ki,E.step r x,?_⟩
  change E.step (f.mono.monotone ki.le) (E.step r x) ≠ ⊥ ∧
    E.step (f.mono.monotone ki.le) (E.step r x) ≤ _
  rw [E.step_step]
  exact ⟨m,t⟩

theorem BooleanChain.tail_ext [Nonempty τ]
    {M : Type u} [CompleteBooleanAlgebra M] {a b : Endpoint E.limit M}
    (e : ∀ i, ((E.coneAtEnd).edge (f.index i)).thenMap a =
      ((E.coneAtEnd).edge (f.index i)).thenMap b) : a = b :=
  (E.coneTail f).ext e


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
