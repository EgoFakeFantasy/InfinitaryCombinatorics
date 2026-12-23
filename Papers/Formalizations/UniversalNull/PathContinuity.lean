import Formalizations.UniversalNull.ContinuousChoice
import Formalizations.UniversalNull.StrictPathSquare

/-! Interpolation of strict probabilities on every nonempty interval
ending at a limit of the system. Allow arbitrary starting stages. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {κ : Type u} [LinearOrder κ]
variable {B C : κ → Type u}
    [∀ j, CompleteBooleanAlgebra (B j)] [∀ j, CompleteBooleanAlgebra (C j)]
    {E : BooleanChain B} {F : BooleanChain C} (d : ChainMap E F)

def BooleanChain.Continuous (E : BooleanChain B) : Prop :=
  ∀ i, (∃ k, k < i) → (∀ j, j < i → ∃ k, j < k ∧ k < i) →
    ∀ v : B i, v ≠ ⊥ → ∃ j, ∃ h : j < i, ∃ x, E.step h.le x ≠ ⊥ ∧ E.step h.le x ≤ v

theorem BooleanChain.Continuous.tail (h : E.Continuous) {s i : κ} (si : s < i)
    (lim : ∀ j, j < i → ∃ k, j < k ∧ k < i)
    (v : B i) (n : v ≠ ⊥) :
    ∃ j : Set.Ico s i, ∃ x, E.step j.property.2.le x ≠ ⊥ ∧ E.step j.property.2.le x ≤ v := by
  obtain ⟨j,ji,x,m,l⟩ := h i ⟨s,si⟩ lim v n
  let k : Set.Ico s i := ⟨max s j,le_max_left _ _,max_lt si ji⟩
  refine ⟨k,E.step (le_max_right s j) x,?_⟩
  rw [E.step_step]
  exact ⟨m,l⟩

def ChainMap.Respects : Prop :=
  ∀ {i j} (h : i ≤ j), PathSquare (d.atStage i) (d.atStage j) (E.step h) (F.step h)

theorem ChainMap.same {i : κ} (p : Over (d.atStage i)) :
    Coherent (F.step (le_refl i)) (E.step (le_refl i)) p.val p.val := by
  rw [show F.step (le_refl i) = CompleteLatticeHom.id _ from CompleteLatticeHom.ext (F.self i),
      show E.step (le_refl i) = CompleteLatticeHom.id _ from CompleteLatticeHom.ext (E.self i)]
  exact fun _ => Eventually.of_forall fun _ => rfl

theorem ChainMap.interpolate {I : Set κ} [Nonempty I]
    {M H : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra H]
    (f : CompleteLatticeHom M H)
    (l : ∀ i : I, CompleteLatticeHom (B i.val) M)
    (k : ∀ i : I, CompleteLatticeHom (C i.val) H)
    (ki : ∀ i, Function.Injective (k i))
    (ls : ∀ {i j : I} (h : i ≤ j), (l j).comp (E.step h) = l i)
    (ks : ∀ {i j : I} (h : i ≤ j), (k j).comp (F.step h) = k i)
    (comm : ∀ i x, f (l i x) = k i (d.atStage i.val x))
    (corr : ∀ i y, project f (k i y) = l i (project (d.atStage i.val) y))
    (dm : ∀ v, v ≠ ⊥ → ∃ i x, l i x ≠ ⊥ ∧ l i x ≤ v)
    (dh : ∀ v, v ≠ ⊥ → ∃ i x, k i x ≠ ⊥ ∧ k i x ≤ v)
    (p : ∀ i : I, Over (d.atStage i.val))
    (co : ∀ {i j : I} (h : i ≤ j), Coherent (F.step h) (E.step h) (p i).val (p j).val) :
    ∃ q : Over f, ∀ i, Coherent (k i) (l i) (p i).val q.val := by
  obtain ⟨q,hq,old⟩ := strict_name_limit (ι := I) (N := fun i => B i.val)
    (H := fun i => C i.val) f (fun i => d.atStage i.val) l k ki comm corr dm dh
    (fun i => (p i).val) (fun i => (p i).property) (fun i j h x =>
      ⟨F.step h x,DFunLike.congr_fun (ks h) x,pull_coherent (co h) _ _ (ls h) x⟩)
  exact ⟨⟨q,hq⟩,old⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
