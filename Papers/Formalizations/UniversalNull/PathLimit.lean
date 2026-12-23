import Formalizations.UniversalNull.PathThread

/-! Direct limits of state-preserving path squares. No designated
probability data on the path are needed. -/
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

theorem BooleanChain.final_tail (E : BooleanChain B) (s : κ)
    (v : E.limit) (n : v ≠ ⊥) :
    ∃ i : Set.Ici s, ∃ x, E.into i.val x ≠ ⊥ ∧ E.into i.val x ≤ v := by
  obtain ⟨j,x,m,l⟩ := E.dense v n
  refine ⟨⟨max s j,le_max_left _ _⟩,E.step (le_max_right s j) x,?_⟩
  rw [E.into_old]
  exact ⟨m,l⟩

theorem ChainMap.path_limit [WellFoundedLT κ] (r : d.Respects)
    (e : E.Continuous) (f : F.Continuous) (s : κ) :
    PathSquare (d.atStage s) d.induced (E.into s) (F.into s) := by
  refine ⟨d.inj s,d.induced_inj,E.into_inj s,F.into_inj s,
    fun x => (d.induced_old s x).symm,d.induced_project s,?_⟩
  intro p
  obtain ⟨t,ts,co⟩ := d.thread r e f s p
  letI : Nonempty (Set.Ici s) := ⟨⟨s,le_rfl⟩⟩
  obtain ⟨q,hq⟩ := d.interpolate (I := Set.Ici s) d.induced
    (fun i => E.into i.val) (fun i => F.into i.val) (fun i => F.into_inj i.val)
    (fun h => E.into_step h) (fun h => F.into_step h)
    (fun i => d.induced_old i.val) (fun i => d.induced_project i.val)
    (E.final_tail s) (F.final_tail s) (fun i => t i.val i.property)
    (fun {i j} h => co i.val i.property j.val h)
  exact ⟨q,ts ▸ (show Coherent (F.into s) (E.into s) (t s le_rfl).val q.val
    from hq ⟨s,le_rfl⟩)⟩

theorem ChainMap.strict_limit [WellFoundedLT κ] (r : d.Respects)
    (e : E.Continuous) (f : F.Continuous) (s : κ) (p : Over (d.atStage s)) :
    Nonempty (Over d.induced) :=
  (d.path_limit r e f s).over p

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
