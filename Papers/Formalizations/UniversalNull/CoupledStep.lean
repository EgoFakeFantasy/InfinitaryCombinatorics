import Formalizations.UniversalNull.CoupledBase
import Formalizations.UniversalNull.DirectedSqueeze

/-! Transport over an arbitrary extra probability space by factoring
joint measurable sets through the paired sigma algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Set Filter
open scoped ENNReal
universe u v

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {L : Filter X} {K : Filter Y} [CountableInterFilter L] [CountableInterFilter K]
    (e : events L ≃o events K)

namespace Coupled
variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def l (p : X × Ω) : Coupled e × Ω := (left p.1,p.2)
def r (p : Y × Ω) : Coupled e × Ω := (right p.1,p.2)

theorem ml : Measurable (l e (Ω := Ω)) :=
  ((left_meas e).comp measurable_fst).prodMk measurable_snd

theorem mr : Measurable (r e (Ω := Ω)) :=
  ((right_meas e).comp measurable_fst).prodMk measurable_snd

theorem left_lift (S : Set (X × Ω)) (ms : MeasurableSet S) :
    ∃ T, MeasurableSet T ∧ l e ⁻¹' T = S := by
  change MeasurableSet[(space.prod m).comap (Prod.map (left (e := e)) id)] S
  rw [MeasurableSpace.comap_prodMap,left_induces,MeasurableSpace.comap_id]
  exact ms

theorem right_lift (S : Set (Y × Ω)) (ms : MeasurableSet S) :
    ∃ T, MeasurableSet T ∧ r e ⁻¹' T = S := by
  change MeasurableSet[(space.prod m).comap (Prod.map (right (e := e)) id)] S
  rw [MeasurableSpace.comap_prodMap,right_induces,MeasurableSpace.comap_id]
  exact ms

def lhs {S : Set (Coupled e × Ω)} (ms : MeasurableSet S) :=
  event (L.curry (ae μ)) _ (ml e ms)

def rhs {S : Set (Coupled e × Ω)} (ms : MeasurableSet S) :=
  event (K.curry (ae μ)) _ (mr e ms)

theorem event_full {T : Type*} [MeasurableSpace T] (F : Filter T) {s : Set T} (ms : MeasurableSet s) :
      (∀ᶠ x in F, x ∈ s) ↔ event F _ ms = ⊤ :=
    ⟨fun h => top_unique ((event_le F (hs := MeasurableSet.univ)).mpr
      (h.mono fun _ k _ => k)),fun h =>
        ((event_le F (hs := MeasurableSet.univ)).mp h.ge).mono fun _ k => k trivial⟩

theorem same {S : Set (Coupled e)} (mS : MeasurableSet S) :
    (∀ᶠ x in L, left x ∈ S) ↔ ∀ᶠ y in K, right y ∈ S := by
  have h : Matches e (left ⁻¹' S) (right ⁻¹' S) := mS
  exact (event_full L h.ml).trans ((show event L _ h.ml = ⊤ ↔ event K _ h.mr = ⊤ from by
    rw [← h.eq,← TopHomClass.map_top e,e.injective.eq_iff]).trans (event_full K h.mr).symm)

theorem compare {S T : Set (Coupled e × Ω)} (ms : MeasurableSet S) (mt : MeasurableSet T) :
    lhs e μ ms ≤ lhs e μ mt ↔ rhs e μ ms ≤ rhs e μ mt := by
  let D := {p : Coupled e | ∀ᵐ w ∂μ, (p,w) ∈ S → (p,w) ∈ T}
  have md : MeasurableSet D := by
    have eq : D = {p | μ (fibre (S \ T) p) = 0} := by
      ext p
      apply Iff.trans _ compl_mem_ae_iff
      change (∀ᵐ w ∂μ, (p,w) ∈ S → (p,w) ∈ T) ↔ (∀ᵐ w ∂μ, w ∉ fibre (S \ T) p)
      apply eventually_congr
      exact Eventually.of_forall fun w => show ((p,w) ∈ S → (p,w) ∈ T) ↔
        ¬ ((p,w) ∈ S ∧ (p,w) ∉ T) from by tauto
    rw [eq]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := μ) (ms.diff mt)) measurable_const
  unfold lhs rhs
  rw [event_le,event_le,eventually_curry_iff,eventually_curry_iff]
  exact same e md

theorem step_exists :
    ∃ f : events (L.curry (ae μ)) ≃o events (K.curry (ae μ)),
      ∀ S (ms : MeasurableSet S), f (lhs e μ ms) = rhs e μ ms := by
  have rep (a : events (L.curry (ae μ))) :
      ∃ S, ∃ ms : MeasurableSet S, lhs e μ ms = a := by
    obtain ⟨E,m,rfl⟩ := event_rep _ a
    obtain ⟨S,ms,rfl⟩ := left_lift e E m
    exact ⟨_,ms,rfl⟩
  choose S m eq using rep
  let f := fun a => rhs e μ (m a)
  have ord (a b) : f a ≤ f b ↔ a ≤ b := by
    unfold f
    rw [← compare,eq,eq]
  have read (T) (mt : MeasurableSet T) : f (lhs e μ mt) = rhs e μ mt := by
    let a := lhs e μ mt
    exact le_antisymm ((compare e μ (m a) mt).mp (eq a).le)
      ((compare e μ mt (m a)).mp (eq a).ge)
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨E,me,rfl⟩ := event_rep _ b
    obtain ⟨T,mt,rfl⟩ := right_lift e E me
    exact ⟨_,read T mt⟩
  exact ⟨OrderIso.ofSurjective ⟨⟨f,fun a b h => le_antisymm ((ord a b).mp h.le)
    ((ord b a).mp h.ge)⟩,ord _ _⟩ onto,read⟩

def step := (step_exists e μ).choose

theorem step_read {S} (m : MeasurableSet S) : step e μ (lhs e μ m) = rhs e μ m :=
  (step_exists e μ).choose_spec _ _

end Coupled

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
