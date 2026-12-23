import Formalizations.UniversalNull.PathLimit

/-! A path with an unchanged lower algebra. This includes the
absolute probability requirement. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {κ : Type u} [LinearOrder κ]
variable {M : Type u} [CompleteBooleanAlgebra M]
    {C : κ → Type u} [∀ j, CompleteBooleanAlgebra (C j)]
    (F : BooleanChain C) (e : ∀ j, CompleteLatticeHom M (C j))
    (r : ∀ {i j} (h : i ≤ j), PathSquare (e i) (e j) (CompleteLatticeHom.id M) (F.step h))

def BooleanChain.flat (κ : Type u) [LinearOrder κ] (M : Type u) [CompleteBooleanAlgebra M] :
    BooleanChain (fun _ : κ => M) where
  step _ := CompleteLatticeHom.id _
  inj _ := Function.injective_id
  self _ _ := rfl
  comp _ _ := rfl

theorem BooleanChain.flat_continuous : (BooleanChain.flat κ M).Continuous := by
  rintro i ⟨j,h⟩ _ v n
  exact ⟨j,h,v,n,le_rfl⟩

def BooleanChain.column : ChainMap (BooleanChain.flat κ M) F where
  atStage := e
  inj i := (r (le_refl i)).src
  comm h := (r h).comm
  correct h := (r h).correct

include r

theorem BooleanChain.fixed_path [WellFoundedLT κ] (f : F.Continuous) (s : κ) :
    PathSquare (e s) ((F.into s).comp (e s)) (CompleteLatticeHom.id M) (F.into s) := by
  let E := BooleanChain.flat κ M
  let d := F.column e r
  have g : (F.into s).comp (e s) = d.induced.comp (E.into s) :=
    CompleteLatticeHom.ext fun x => (d.induced_old s x).symm
  have tr {j} (h : s ≤ j) : E.into j = E.into s :=
    CompleteLatticeHom.ext fun x => E.into_old h x
  have comm {j} (h : s ≤ j) (x) :
      ((F.into s).comp (e s)) x = F.into j (e j x) := by
    rw [g,← tr h]
    exact d.induced_old j x
  have corr {j} (h : s ≤ j) (z) :
      project ((F.into s).comp (e s)) (F.into j z) = project (e j) z := by
    rw [g,project_comp,d.induced_project,← tr h,project_map _ (E.into_inj _)]
    rfl
  have i := (r (le_refl s)).src
  refine ⟨i,(F.into_inj s).comp i,Function.injective_id,F.into_inj s,fun _ => rfl,
    corr le_rfl,?_⟩
  intro p
  obtain ⟨t,ts,co⟩ := d.thread (fun h => r h) BooleanChain.flat_continuous f s p
  letI : Nonempty (Set.Ici s) := ⟨⟨s,le_rfl⟩⟩
  obtain ⟨q,hq⟩ := d.interpolate (I := Set.Ici s) ((F.into s).comp (e s))
    (fun _ => CompleteLatticeHom.id _) (fun i => F.into i.val) (fun i => F.into_inj i.val)
    (fun _ => rfl) (fun h => F.into_step h)
    (fun i => comm i.property) (fun i => corr i.property)
    (fun x n => ⟨⟨s,le_rfl⟩,x,n,le_rfl⟩) (F.final_tail s) (fun i => t i.val i.property)
    (fun {i j} h => co i.val i.property j.val h)
  exact ⟨q,ts ▸ (show Coherent (F.into s) (CompleteLatticeHom.id M) (t s le_rfl).val q.val
    from hq ⟨s,le_rfl⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
