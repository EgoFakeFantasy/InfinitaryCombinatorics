import Formalizations.UniversalNull.PresentationMaps
import Formalizations.UniversalNull.OpenPresentation
import Formalizations.UniversalNull.DirectedFixedInputs

/-! Direct sampling in the recomputed random extension of the forcing
completion of the forest. This uses one base action for all finite tuples. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {ι : Type} [Fintype ι]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable (e : ForestBA Z ≃o events (residual (World Z)))
    (rep : ∀ p, e (cone p) = opens p) (α : Dynamics (ForestBA Z))
    (act : ∀ g p, α.map g (cone p) = cone (moveOpen g p))

include rep act in
theorem sample_action (v : Extension (inputs b a ι) (ForestBA Z)) (g : Move) :
    onSpace e (inputs b a ι) ((α.append (tupleMotion b a hb ha ι)).map g v) =
      diagonalIso b a hb ha g⁻¹ (onSpace e (inputs b a ι) v) := by
  let s := tupleMotion b a hb ha ι
  let i := CompleteLatticeHom.OrderIso.toCompleteLatticeHom (α.map g)
  have h := onSpace_change e e i (continuous_move (Z := Z) g⁻¹).measurable
    (tendsto_residual_of_isOpenMap (continuous_move g⁻¹) (open_move g⁻¹))
    (forest_action e rep α act g) (s.meas g) (s.ns g) v
  exact h

variable [CompactSpace Z] [Nonempty Z]

structure Sampling (j : CompleteLatticeHom (Completion (Rows Z ι))
    (Extension (inputs b a ι) (ForestBA Z))) : Prop where
  inj : Function.Injective j
  cone_eq : ∀ p, onSpace e (inputs b a ι) (j (cone p)) = sampleVal b a p.val
  fixed : ∀ v, v ∈ range j ↔ ∀ g, (α.append (tupleMotion b a hb ha ι)).map g v = v

set_option maxHeartbeats 680000 in
include rep act in
theorem initial_sampling (ι : Type) [Fintype ι] :
    ∃ j, Sampling (ι := ι) b a hb ha e α j := by
  let := sectionBA (Z := Z) (inputs b a ι) (rectangle_pos b a hb ha)
  obtain ⟨f,h,s,r⟩ := product_fixed (Z := Z) (ι := ι) b a hb ha
  obtain ⟨i,eq,_⟩ := fixed_column (fun g : Move => diagonalIso b a hb ha g⁻¹)
    (fun x => by rw [inv_one,diag_unit]) (diag_mul b a hb ha) f s (by
      intro v
      rw [r]
      refine ⟨fun hv g => hv _,fun hv g => ?_⟩
      simpa using hv g⁻¹)
  let u := onSpace e (inputs b a ι)
  let j := (CompleteLatticeHom.OrderIso.toCompleteLatticeHom u.symm).comp i
  have val (x) : u (j x) = f x := (u.apply_symm_apply (i x)).trans (eq x)
  refine ⟨j,fun _ _ h => f.injective (by rw [← val,← val,h]),
    fun p => (val _).trans (h p),?_⟩
  intro v
  have ran : v ∈ range j ↔ u v ∈ range f := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,(val x).symm⟩
    rintro ⟨x,hx⟩
    exact ⟨x,u.injective ((val x).trans hx)⟩
  rw [ran,r]
  refine ⟨fun hv g => u.injective ((sample_action b a hb ha e rep α act v g).trans (hv _)),
    fun hv g => ?_⟩
  have t := sample_action b a hb ha e rep α act v g⁻¹
  rw [hv,inv_inv] at t
  exact t.symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
