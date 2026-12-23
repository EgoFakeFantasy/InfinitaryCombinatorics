import Formalizations.UniversalNull.ChainMap
import Formalizations.UniversalNull.SplitExchange

/-! Compatible actions on the completion. All elements of the completion,
including new limit events, satisfy the group law. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {κ : Type u} [Preorder κ] {B C : κ → Type u}
    [∀ j, CompleteBooleanAlgebra (B j)] [∀ j, CompleteBooleanAlgebra (C j)]

open KeyFiltration DiagonalDensity

structure ChainAction (E : BooleanChain B) where
  atStage : ∀ i, Dynamics (B i)
  comm : ∀ {i j} (h : i ≤ j) g x,
    E.step h ((atStage i).map g x) = (atStage j).map g (E.step h x)

variable [IsDirectedOrder κ] {E : BooleanChain B} (X : ChainAction E)

theorem ChainAction.extend_exists (g : Move) :
    ∃ e : E.limit ≃o E.limit,
      ∀ i x, e (E.into i x) = E.into i ((X.atStage i).map g x) := by
  refine union_iso E.into (fun i => (E.into i).comp (asComplete ((X.atStage i).map g)))
    E.into_inj (fun i => (E.into_inj i).comp ((X.atStage i).map g).injective)
    ?_ E.dense ?_
  · intro i j h x
    refine ⟨E.step h x,E.into_old h x,?_⟩
    simp only [CompleteLatticeHom.comp_apply,asComplete_apply,← X.comm,E.into_old]
  intro v n
  obtain ⟨i,x,nx,l⟩ := E.dense v n
  obtain ⟨t,rfl⟩ := ((X.atStage i).map g).surjective x
  exact ⟨i,t,nx,l⟩

def ChainAction.perm (g : Move) := (X.extend_exists g).choose

theorem ChainAction.perm_old (g : Move) (i : κ) (x : B i) :
    X.perm g (E.into i x) = E.into i ((X.atStage i).map g x) :=
  (X.extend_exists g).choose_spec i x

def ChainAction.act : Dynamics E.limit where
  map := X.perm
  one v := by
    have eq : asComplete (X.perm 1) = CompleteLatticeHom.id _ := E.ext_limit _ _ (by
      intro i z
      rw [asComplete_apply,X.perm_old,(X.atStage i).one,CompleteLatticeHom.id_apply])
    exact DFunLike.congr_fun eq v
  mul g h v := by
    have eq : (asComplete (X.perm g)).comp (asComplete (X.perm h)) =
        asComplete (X.perm (g*h)) := E.ext_limit _ _ (by
      intro i z
      simp only [CompleteLatticeHom.comp_apply,asComplete_apply,perm_old,Dynamics.mul])
    exact DFunLike.congr_fun eq v

theorem ChainAction.dense : DenseUnion E.into X.atStage X.act where
  inj := E.into_inj
  comm i g z := (X.perm_old g i z).symm
  nested i j h := ⟨E.step h,E.into_step h⟩
  dense := E.dense_ne

theorem ChainAction.compress (μ : Measure Input) [IsProbabilityMeasure μ]
    (h : ∀ i, Compresses μ (X.atStage i)) : Compresses μ X.act :=
  compression_limit μ _ _ _ E.into_inj X.dense.comm E.dense_ne h

variable {F : BooleanChain C} (Y : ChainAction F) (d : ChainMap E F)
theorem ChainAction.natural (eq : ∀ i g z,
    (Y.atStage i).map g (d.atStage i z) = d.atStage i ((X.atStage i).map g z))
    (g : Move) (v : E.limit) : Y.act.map g (d.induced v) = d.induced (X.act.map g v) := by
  have h : (asComplete (Y.act.map g)).comp d.induced =
      d.induced.comp (asComplete (X.act.map g)) := E.ext_limit _ _ (by
    intro i x
    simp only [CompleteLatticeHom.comp_apply,asComplete_apply,d.induced_old,← Y.dense.comm,
      ← X.dense.comm,eq])
  exact DFunLike.congr_fun h v

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
