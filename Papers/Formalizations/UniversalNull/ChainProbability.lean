import Formalizations.UniversalNull.ChainMap
import Formalizations.UniversalNull.SamplerArrow

/-! Extension of designated quotient probabilities at the actual
completion, and extension of a family of state names to any coherent
target. The latter need not be a direct limit. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {κ : Type u} [Preorder κ] {B C : κ → Type u}
    [∀ j, CompleteBooleanAlgebra (B j)] [∀ j, CompleteBooleanAlgebra (C j)]
variable [IsDirectedOrder κ] {E : BooleanChain B} {F : BooleanChain C}

variable [Nonempty κ]

theorem pull_coherent {A A' M M' N : Type u}
    [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra A']
    [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra M'] [CompleteBooleanAlgebra N]
    {a : CompleteLatticeHom A A'} {e : CompleteLatticeHom M M'}
    {p : Point M → A → ℝ≥0∞} {q : Point M' → A' → ℝ≥0∞}
    (h : Coherent a e p q) (l : CompleteLatticeHom M N) (r : CompleteLatticeHom M' N)
    (eq : r.comp e = l) (x : A) :
    ∀ᶠ z in residual (Point N), q (stonePull r.toBoundedLatticeHom z) (a x) =
      p (stonePull l.toBoundedLatticeHom z) x := by
  rw [← eq]
  exact (residual_pull r.toBoundedLatticeHom _ (Relative.proj_gc r)).eventually (h x)

theorem ChainMap.probability (d : ChainMap E F) (p : ∀ i, Over (d.atStage i))
    (co : ∀ {i j} (h : i ≤ j), Coherent (F.step h) (E.step h) (p i).val (p j).val) :
    ∃ q : Over d.induced, ∀ i, Coherent (F.into i) (E.into i) (p i).val q.val := by
  obtain ⟨q,hq,old⟩ := strict_name_limit d.induced d.atStage E.into F.into F.into_inj
    d.induced_old d.induced_project E.dense F.dense (fun i => (p i).val)
    (fun i => (p i).property) (fun i j h x =>
      ⟨F.step h x,F.into_old h x,pull_coherent (co h) _ _ (E.into_step h) x⟩)
  exact ⟨⟨q,hq⟩,old⟩

theorem BooleanChain.state {M : Type u} [CompleteBooleanAlgebra M]
    (E : BooleanChain B) (p : ∀ i, StateName (B i) (C i))
    (l : ∀ i, CompleteLatticeHom (C i) M)
    (co : ∀ {i j} (h : i ≤ j), ∃ f : CompleteLatticeHom (C i) (C j),
      (l j).comp f = l i ∧ Coherent (E.step h) f (p i).val (p j).val) :
    ∃ q : StateName E.limit M, ∀ i, Coherent (E.into i) (l i) (p i).val q.val := by
  obtain ⟨s,q,hq,old,_⟩ := limit_state E.into l E.into_inj (fun i => (p i).strict)
    (fun i j h x => by
      obtain ⟨f,eq,c⟩ := co h
      exact ⟨E.step h x,E.into_old h x,pull_coherent c _ _ eq x⟩)
  exact ⟨⟨s,q,hq,Classical.choice hq.integral⟩,old⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
