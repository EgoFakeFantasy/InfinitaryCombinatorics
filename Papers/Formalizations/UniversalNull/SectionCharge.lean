import Formalizations.UniversalNull.ProjectedSupport
import Formalizations.UniversalNull.DirectedSqueeze
import Mathlib.Probability.ConditionalProbability

/-! Evaluate a full random-section algebra along a single ultrafilter.
Only the section identities for the individual Boolean events are needed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set SamplerState
open scoped ENNReal Topology

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

set_option maxHeartbeats 550000 in
theorem section_at {L : Filter X} {μ : Measure Ω} (F : Ultrafilter X)
    (fine : (F : Filter X) ≤ L) (ν : Measure Ω) [IsProbabilityMeasure ν] (ac : ν ≪ μ) :
    ∃ q : events (L.curry (ae μ)) → ℝ≥0∞, Charge q ∧
      ∀ E (me : MeasurableSet E), Tendsto (fun x => ν (fibre E x)) (F : Filter X)
        (𝓝 (q (event _ E me))) := by
  choose V m e using fun a : events (L.curry (ae μ)) => event_rep _ a
  let q (a : events (L.curry (ae μ))) := (F.map fun x => ν (fibre (V a) x)).lim
  have cv (E : Set (X × Ω)) (me : MeasurableSet E) :
      Tendsto (fun x => ν (fibre E x)) (F : Filter X) (𝓝 (q (event _ E me))) := by
    let a := event (L.curry (ae μ)) E me
    have h : Tendsto (fun x => ν (fibre (V a) x)) (F : Filter X) (𝓝 (q a)) :=
      Ultrafilter.le_nhds_lim _
    apply h.congr'
    apply Eventually.filter_mono fine
    filter_upwards [eventually_curry_iff.mp ((event_le _).mp (e a).le),
      eventually_curry_iff.mp ((event_le _).mp (e a).ge)] with x l r
    apply measure_congr
    apply ac.ae_le
    exact eventuallyEqSet_iff.mpr ((l.and r).mono fun _ k => ⟨k.1,k.2⟩)
  have zero : q ⊥ = 0 := tendsto_nhds_unique (cv _ MeasurableSet.empty)
    (tendsto_const_nhds.congr fun x => by simp [fibre])
  have one : q ⊤ = 1 := tendsto_nhds_unique (cv _ MeasurableSet.univ)
    (tendsto_const_nhds.congr fun x => by simp [fibre])
  refine ⟨q,⟨zero,one,?_⟩,cv⟩
  intro a b dis
  obtain ⟨S,ms,rfl⟩ := event_rep _ a
  obtain ⟨T,mt,rfl⟩ := event_rep _ b
  have mUnion (x : X) : ν (fibre S x) + ν (fibre T x) =
      ν (fibre (S ∪ T) x) + ν (fibre (S ∩ T) x) :=
    (measure_union_add_inter (μ := ν) (s := fibre S x)
      (show MeasurableSet (fibre T x) from mt.preimage measurable_prodMk_left)).symm
  have eq := tendsto_nhds_unique ((cv _ (ms.union mt)).add (cv _ (ms.inter mt)))
    (((cv S ms).add (cv T mt)).congr mUnion)
  change q (event _ S ms ⊔ event _ T mt) + q (event _ S ms ⊓ event _ T mt) = _ at eq
  rwa [dis,zero,add_zero] at eq

variable [TopologicalSpace X] [BaireSpace X] [BorelSpace X]
    {W : Type*} [BooleanAlgebra W]

theorem state_filters (ρ : BoundedLatticeHom (events (residual X)) W) :
    ∃ F : Point W → Ultrafilter X, (∀ x, (F x : Filter X) ≤ residual X) ∧
      ∀ x : Point W, ∀ s (ms : MeasurableSet s), s ∈ F x ↔ x (ρ (event _ s ms)) := by
  obtain ⟨f,hf⟩ := lift_borel (X := X)
  let F (x : Point W) := pointFilter (x.comp (ρ.comp f))
  have eq (x : Point W) (s) (ms : MeasurableSet s) : s ∈ F x ↔ x (ρ (event _ s ms)) := by
    change x (ρ (f s)) ↔ _
    rw [hf s ms]
  refine ⟨F,fun x s hs => ?_,eq⟩
  obtain ⟨t,sub,gt,dt⟩ := mem_residual.mp hs
  have e : event (residual X) t gt.measurableSet = ⊤ :=
    top_unique ((event_le _ (hs := MeasurableSet.univ)).mpr
      ((show ∀ᶠ y in residual X, y ∈ t from residual_of_dense_Gδ gt dt).mono fun _ h _ => h))
  apply mem_of_superset _ sub
  apply (eq x _ gt.measurableSet).mpr
  simp [e]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
