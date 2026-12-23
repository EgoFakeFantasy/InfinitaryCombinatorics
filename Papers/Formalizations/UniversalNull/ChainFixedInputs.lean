import Formalizations.UniversalNull.ChainFixed

/-! Exact fixed readings at the direct limit with arbitrary finite
additional input sets. The dense fixed rectangles result is used here. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {κ : Type u} [Preorder κ] {B C : κ → Type u}
    [∀ j, CompleteBooleanAlgebra (B j)] [∀ j, CompleteBooleanAlgebra (C j)]
variable [IsDirectedOrder κ]
open KeyFiltration DiagonalDensity
variable (E : BooleanChain B) (F : BooleanChain C) (X : ChainAction F)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ t, 0 < b {t}) (ha : ∀ t, 0 < a {t}) {I : Type} [Fintype I]

theorem BooleanChain.onto_inputs (comp : ∀ j, Compresses (law b a) (X.atStage j))
    (p : ∀ i, CompleteLatticeHom (B i) (Extension (inputs b a I) (C i)))
    (inj : ∀ i, Function.Injective (p i))
    (eq : ∀ {i j} (h : i ≤ j) z, rebase _ (F.step h) (p i z) = p j (E.step h z))
    (fixed : ∀ i v, v ∈ range (p i) ↔
      ∀ g, ((X.atStage i).append (tupleMotion b a hb ha I)).map g v = v) :
    ∃ u : CompleteLatticeHom E.limit (Extension (inputs b a I) F.limit), Function.Injective u ∧
      (∀ i z, u (E.into i z) = rebase _ (F.into i) (p i z)) ∧
      (∀ v, v ∈ range u ↔ ∀ g, (X.act.append (tupleMotion b a hb ha I)).map g v = v) := by
  apply E.onto_fixed _ (fun i => (rebase _ (F.into i)).comp (p i))
    (fun i => (rebase_inj _ _ (F.into_inj i)).comp (inj i))
  · intro i j h z
    simp only [CompleteLatticeHom.comp_apply,← eq h,rebase_comp,F.into_step]
  · intro i z g
    rw [CompleteLatticeHom.comp_apply,append_natural _ _ X.act _ (fun h y =>
      (X.dense.comm i h y).symm),(fixed i _).mp (mem_range_self z) g]
  intro v n hv
  obtain ⟨i,z,hz,nz,l⟩ := finite_limit_density b a hb ha X.dense comp v n hv
  obtain ⟨w,rfl⟩ := (fixed i z).mpr hz
  exact ⟨i,w,nz,l⟩

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

theorem BooleanChain.factor_fixed (α : Dynamics N)
    (u : CompleteLatticeHom M N) (inj : Function.Injective u)
    (fixed : ∀ x, x ∈ range u ↔ ∀ g, α.map g x = x)
    (p : CompleteLatticeHom E.limit N) (stable : ∀ i x, p (E.into i x) ∈ range u) :
    ∃ r : CompleteLatticeHom E.limit M, ∀ x, u (r x) = p x := by
  have sub (v : E.limit) : p v ∈ range u := by
    apply (fixed _).mpr
    intro g
    have e : (asComplete (α.map g)).comp p = p := E.ext_limit _ _ (by
      intro i z
      exact (fixed _).mp (stable i z) g)
    exact DFunLike.congr_fun e v
  exact ⟨factorColumn p u inj sub,factor_comm p u inj sub⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
