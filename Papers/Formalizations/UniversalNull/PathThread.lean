import Formalizations.UniversalNull.PathContinuity

/-! Coherent extension of an arbitrary initial quotient probability.
Use the state-preserving square at a successor and simultaneous
interpolation on both directed unions at a limit. -/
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

theorem ChainMap.thread [WellFoundedLT κ] (r : d.Respects)
    (e : E.Continuous) (f : F.Continuous) (s : κ) (p : Over (d.atStage s)) :
    ∃ t : ∀ i, s ≤ i → Over (d.atStage i), t s le_rfl = p ∧
      ∀ i (si : s ≤ i) j (ij : i ≤ j),
        Coherent (F.step ij) (E.step ij) (t i si).val (t j (si.trans ij)).val := by
  classical
  let R {i j : κ} (h : i < j) (x : Over (d.atStage i)) (y : Over (d.atStage j)) :=
    Coherent (F.step h.le) (E.step h.le) x.val y.val
  suffices k : ∃ t : ∀ i, s ≤ i → Over (d.atStage i), t s le_rfl = p ∧
      ∀ i (si : s ≤ i) j (ij : i < j), R ij (t i si) (t j (si.trans ij.le)) by
    obtain ⟨t,h,u⟩ := k
    refine ⟨t,h,fun i si j ij => ?_⟩
    rcases ij.eq_or_lt with eq|lt
    · subst j; exact d.same _
    exact u i si j lt
  apply choose_thread (W := fun i => Over (d.atStage i)) R s p (fun _ h => (r h).over p)
  intro i si x old
  by_cases lim : ∀ j, j < i → ∃ k, j < k ∧ k < i
  · letI : Nonempty (Set.Ico s i) := ⟨⟨s,le_rfl,si⟩⟩
    obtain ⟨q,hq⟩ := d.interpolate (I := Set.Ico s i) (d.atStage i)
      (fun j => E.step j.property.2.le) (fun j => F.step j.property.2.le)
      (fun j => F.inj _) (fun h => E.comp h _) (fun h => F.comp h _)
      (fun j z => (d.comm j.property.2.le z).symm) (fun j => d.correct j.property.2.le)
      (e.tail si lim) (f.tail si lim) (fun j => x j.val j.property.2 j.property.1)
      (by
        intro j k h
        rcases h.eq_or_lt with eq|lt
        · subst k; exact d.same _
        exact old j.val j.property.2 j.property.1 k.val lt k.property.2)
    exact ⟨q,fun j h l => hq ⟨j,l,h⟩⟩
  push Not at lim
  obtain ⟨k,ki,top⟩ := lim
  have last (j) (hj : j < i) : j ≤ k := le_of_not_gt fun lt => (top j lt).not_gt hj
  have sk := last s si
  obtain ⟨q,hq⟩ := (r ki.le).lift (x k ki sk)
  refine ⟨q,fun j hj sj => ?_⟩
  rcases (last j hj).eq_or_lt with eq|lt
  · subst j; exact hq
  have m := Coherent.trans (old j hj sj k lt ki) hq
  rw [F.comp,E.comp] at m
  exact m

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
