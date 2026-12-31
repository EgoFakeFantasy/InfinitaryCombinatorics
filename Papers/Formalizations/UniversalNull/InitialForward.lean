import Formalizations.UniversalNull.ForwardTests
import Formalizations.UniversalNull.PinMassMeasurable

/-! The initial forward identity on the whole completion. Every choice
of pins, additional inputs, test box and event uses the same state. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp
variable [Nonempty Z] [CompactSpace Z] {F : Type} [Fintype I] [Fintype J]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {e : ForestBA Z ≃o events (residual (World Z))}
    {α : Dynamics (ForestBA Z)}
    {i : CompleteLatticeHom (RowBA Z (I ⊕ J)) (Extension (inputs b a (I ⊕ J)) (ForestBA Z))}
    {j : CompleteLatticeHom (RowBA Z J) (Extension (inputs b a J) (ForestBA Z))}
    {V : CompleteLatticeHom (RowBA Z (F ⊕ J)) (Extension (inputs b a J) (MountBA Z F))}
    {c : F → Cell} (s : Installed Z (law b a) c) (f : I ↪ F)

variable (rep : ∀ p, e (cone p) = opens p)

include rep in
theorem mounted_value (U : Reading (readBack e)) (p : Rows Z I) (q : Rows Z J)
    (w : Mounted Z F) (x : Point (MountBA Z F)) (hx : x (cone w))
    (H : Set (J → Input)) (r : ℝ≥0∞)
    (val : ∀ v ∈ w.1.val, ∀ z : F → Z, (∀ i, z i ∈ (w.2.val i).val) →
      inputs b a J {y | y ∈ H ∧ (∀ i, z (f i) ∈ (p.val i).val) ∧ reads v y q.val} = r) :
    (cutOp (labelCol Z F (rowsMap f (cone p)))).run
      ((along (groundCol Z F).toBoundedLatticeHom).run
        (U.value (fun v => inputs b a J {y | y ∈ H ∧ reads v y q.val}))) x = r := by
  rw [← mount_cone w,InfHomClass.map_inf] at hx
  obtain ⟨z,hz,eq⟩ := pin_values f p w.2 (stonePull (labelCol Z F).toBoundedLatticeHom x) hx.2
  let m := fun v : World Z => inputs b a J {y | y ∈ H ∧ reads v y q.val}
  change (traceSet (labelCol Z F (rowsMap f (cone p)))).indicator
    (fun y => U.value m (stonePull (groundCol Z F).toBoundedLatticeHom y)) x = r
  by_cases yes : x ∈ traceSet (labelCol Z F (rowsMap f (cone p)))
  · rw [indicator_of_mem yes]
    have h := eq.mp yes
    have old : stonePull (groundCol Z F).toBoundedLatticeHom x
        (readBack e (event _ w.1.val w.1.property.1.measurableSet)) := by
      change x (groundCol Z F (e.symm (opens w.1)))
      rw [← rep,e.symm_apply_apply]
      exact hx.1
    apply value_of_mem U _ old
    intro v hv
    simpa [m,h] using val v hv z hz
  rw [indicator_of_notMem yes]
  have h := mt eq.mpr yes
  obtain ⟨v,hv⟩ := w.1.property.2
  simpa [h] using val v hv z hz

variable (hi : Sampling b a hb ha e α i) (hj : Sampling b a hb ha e α j)
    (hv : ReadsOn b a hb ha α j V) (D : NameIntegral (booleanState (installHom s e)))

set_option maxHeartbeats 650000 in
include rep hi hj hv in
theorem forward_rows (p : Rows Z I) (q : Rows Z J) (u : J → Cell) :
    D.massOp.run (massAt ((pinLaw b (c ∘ f)).prod (inputs b a J)) (univ ×ˢ rectangle u)
      (pinImage b a hb ha (c ∘ f) J s.d _ (i (cone (sumRow p q))))) =
    massAt (inputs b a J) (rectangle u)
      (V (rowsMap (f.sumMap (Function.Embedding.refl J)) (cone (sumRow p q)))) := by
  obtain ⟨U⟩ := reading_exists (readBack e)
  refine cone_values ?_ ?_ ?_
  · exact D.cont _
  · exact integrate_cont _ _ _ _
  intro w
  obtain ⟨K,hK,sub,rest⟩ := compact_keys (c ∘ f) s.d u
  obtain ⟨v,le,r,law,pre⟩ := s.forward_mass (sumRow p q).val (pinLaw b (c ∘ f)) (inputs b a J)
    f (pin_full _ _) (rectangle u) (pinTest I J) hK sub rest w
  refine ⟨v,le,fun x hx => ?_⟩
  rw [eval_mass,pin_mass_read b a hb ha s f hi U p q (rectangle_meas u),
    mounted_mass b a hb ha f hj hv U p q (rectangle_meas u)]
  refine Eq.trans ?_ (mounted_value b a f rep U p q v x hx (rectangle u) r law).symm
  apply installed_value s U x
    (pinMass_meas s (sumRow p q).val _ _ (rectangle_meas u) (pinTest I J))
  exact fun S m h => (trace_le _ _).mpr ((pre S m).mpr h) hx

include rep hi hj hv in
theorem forward_identity (u : J → Cell) (x : RowBA Z (I ⊕ J)) :
    D.massOp.run (massAt ((pinLaw b (c ∘ f)).prod (inputs b a J)) (univ ×ˢ rectangle u)
      (pinImage b a hb ha (c ∘ f) J s.d _ (i x))) =
    massAt (inputs b a J) (rectangle u)
      (V (rowsMap (f.sumMap (Function.Embedding.refl J)) x)) :=
  row_identity D ((pinImage b a hb ha (c ∘ f) J s.d _).comp i).toBoundedLatticeHom
    (V.comp (rowsMap (f.sumMap (Function.Embedding.refl J)))) (univ ×ˢ rectangle u)
    (rectangle_meas u) (fun p q => forward_rows b a hb ha s f rep hi hj hv D p q u) x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
