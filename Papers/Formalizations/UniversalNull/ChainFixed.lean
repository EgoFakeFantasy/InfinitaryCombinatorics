import Formalizations.UniversalNull.ChainAction

/-! Extend a family onto a fixed algebra using density restricted to
the fixed events. No density of newly added full random sections enters. -/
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

variable (E : BooleanChain B) {M : Type u} [CompleteBooleanAlgebra M]

theorem BooleanChain.onto_fixed (α : Dynamics M) (e : ∀ i, CompleteLatticeHom (B i) M)
    (inj : ∀ i, Function.Injective (e i))
    (eq : ∀ {i j} (h : i ≤ j) z, e j (E.step h z) = e i z)
    (stable : ∀ i z g, α.map g (e i z) = e i z)
    (dense : ∀ v, v ≠ ⊥ → (∀ g, α.map g v = v) → ∃ i z, e i z ≠ ⊥ ∧ e i z ≤ v) :
    ∃ u : CompleteLatticeHom E.limit M, Function.Injective u ∧
      (∀ i z, u (E.into i z) = e i z) ∧ (∀ v, v ∈ range u ↔ ∀ g, α.map g v = v) := by
  let l := fun p : Σ i, B i => E.into p.1 p.2
  let r := fun p : Σ i, B i => e p.1 p.2
  have sl : ∀ x, spanned l x := by
    apply span_of_dense
    intro x n
    obtain ⟨i,z,h,k⟩ := E.dense x n
    exact ⟨⟨i,z⟩,h,k⟩
  have sr := invariant_span r α (fun p => stable p.1 p.2) (by
    intro v n h
    obtain ⟨i,z,k,t⟩ := dense v n h
    exact ⟨⟨i,z⟩,k,t⟩)
  have compare (p q : Σ i, B i) : Disjoint (r p) (r q) ↔ Disjoint (l p) (l q) :=
    nested_comparison E.into e E.into_inj inj
      (fun _ _ h z => ⟨_,E.into_old h z,eq h z⟩) p.1 q.1 p.2 q.2
  obtain ⟨f,hf,s,ran⟩ := fixed_compare l r α.map sl (fun p => stable p.1 p.2) sr compare
  obtain ⟨u,hu,_⟩ := fixed_column α.map α.one α.mul f s ran
  refine ⟨u,fun x y h => f.injective (by rwa [hu,hu] at h),?_,?_⟩
  · intro i z
    exact (hu _).trans (hf ⟨i,z⟩)
  intro x
  rw [show ⇑u = ⇑f from funext hu]
  exact ran x

variable (F : BooleanChain C) (X : ChainAction F)

theorem BooleanChain.onto_ground (p : ∀ i, CompleteLatticeHom (B i) (C i))
    (inj : ∀ i, Function.Injective (p i))
    (eq : ∀ {i j} (h : i ≤ j) z, F.step h (p i z) = p j (E.step h z))
    (fixed : ∀ i v, v ∈ range (p i) ↔ ∀ g, (X.atStage i).map g v = v) :
    ∃ u : CompleteLatticeHom E.limit F.limit, Function.Injective u ∧
      (∀ i z, u (E.into i z) = F.into i (p i z)) ∧
      (∀ v, v ∈ range u ↔ ∀ g, X.act.map g v = v) := by
  apply E.onto_fixed X.act (fun i => (F.into i).comp (p i))
    (fun i => (F.into_inj i).comp (inj i))
  · intro i j h z
    rw [CompleteLatticeHom.comp_apply,← eq,F.into_old]; rfl
  · intro i z g
    rw [CompleteLatticeHom.comp_apply,← X.dense.comm,(fixed i _).mp (mem_range_self z) g]
  intro v n hv
  obtain ⟨i,z,nz,l⟩ := F.dense v n
  refine ⟨i,project (p i) z,fun e => nz (bot_unique
    ((OrderHomClass.mono (F.into i) (le_map_project (p i) z)).trans_eq e)),?_⟩
  rw [CompleteLatticeHom.comp_apply,← orbit_projection (p i) _ (X.atStage i).one
    (X.atStage i).mul (fixed i),_root_.map_iSup]
  apply iSup_le
  intro g
  rw [X.dense.comm]
  exact ((X.act.map g).monotone l).trans_eq (hv g)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
