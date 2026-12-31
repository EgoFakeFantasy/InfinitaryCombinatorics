import Formalizations.UniversalNull.DenseCone
import Formalizations.UniversalNull.PathThread

/-! Transport a system of projections and lifting squares to arbitrary
concrete completions. Only the common tail is needed for a path. -/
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

variable (d : ChainMap E F) (a : DenseCone E M) (b : DenseCone F N)

def ChainMap.across : Endpoint M N where
  map := (asComplete b.iso.symm).comp (d.induced.comp (asComplete a.iso))
  inj := b.iso.symm.injective.comp (d.induced_inj.comp a.iso.injective)

theorem ChainMap.across_apply (i) (x : B i) :
    (d.across a b).map (a.inc i x) = b.inc i (d.atStage i x) := by
  simp only [across,CompleteLatticeHom.comp_apply,asComplete_apply,a.forward,
    induced_old,b.reverse]

theorem ChainMap.across_project (i) (y : C i) :
    project (d.across a b).map (b.inc i y) = a.inc i (project (d.atStage i) y) := by
  apply eq_of_forall_ge_iff
  intro x
  rw [project_le,← a.iso.le_iff_le,a.forward,← d.induced_project,project_le]
  change b.inc i y ≤ b.iso.symm (d.induced (a.iso x)) ↔ _
  rw [← b.iso.le_iff_le,b.forward,b.iso.apply_symm_apply]

theorem ChainMap.across_path [WellFoundedLT κ] (r : d.Respects)
    (e : E.Continuous) (f : F.Continuous) (s : κ) :
    PathSquare (d.atStage s) (d.across a b).map (a.inc s) (b.inc s) := by
  refine ⟨d.inj s,(d.across a b).inj,a.inj s,b.inj s,
    fun x => (d.across_apply a b s x).symm,d.across_project a b s,?_⟩
  intro p
  obtain ⟨t,ts,co⟩ := d.thread r e f s p
  letI : Nonempty (Set.Ici s) := ⟨⟨s,le_rfl⟩⟩
  obtain ⟨q,hq⟩ := d.interpolate (I := Set.Ici s) (d.across a b).map
    (fun i => a.inc i.val) (fun i => b.inc i.val) (fun i => b.inj i.val)
    (fun h => a.comp h) (fun h => b.comp h)
    (fun i => d.across_apply a b i.val) (fun i => d.across_project a b i.val)
    (a.tail s) (b.tail s) (fun i => t i.val i.property)
    (fun {i j} h => co i.val i.property j.val h)
  exact ⟨q,ts ▸ (show Coherent (b.inc s) (a.inc s) (t s le_rfl).val q.val
    from hq ⟨s,le_rfl⟩)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
