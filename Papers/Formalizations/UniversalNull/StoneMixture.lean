import Formalizations.UniversalNull.RelativeStrict
import Formalizations.UniversalNull.QuotientTruth

/-! Countable mixtures of state names with the exact Boolean support. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set MeasureTheory Filter SamplerState
open scoped ENNReal

variable {W A I : Type*} [CompleteBooleanAlgebra W] [BooleanAlgebra A]

theorem local_residual {P : Point W → Prop} (h : localTruth P) :
    ∀ᶠ x in residual (Point W), P x := by
  apply mem_of_superset (residual_of_dense_open (isOpen_interior (s := {x | P x})) ?_)
    interior_subset
  rw [dense_iff_inter_open]
  intro V op ne
  obtain ⟨x,hx⟩ := ne
  obtain ⟨b,hb,sub⟩ := op x hx
  have nz : b ≠ ⊥ := by
    intro e
    simp [traceSet,e] at hb
  obtain ⟨c,hc,le,yes⟩ := h b nz
  obtain ⟨y,hy⟩ := point_of_pos hc
  have mem : y ∈ interior {x | P x} :=
    interior_maximal (fun z hz => yes z hz) (trace_open c) hy
  exact ⟨y,sub ((trace_le c b).mpr le hy),mem⟩

theorem strict_bit (f : BoundedLatticeHom A W) :
    StrictName f (fun x : Point W => bitCharge (x.comp f)) := by
  classical
  refine ⟨fun _ => bit_charge _,fun a => ?_,fun a => ?_⟩
  · refine ⟨(traceSet (f a)).indicator (fun _ => 1),
      measurable_const.indicator (trace_open _).measurableSet,?_⟩
    exact Eventually.of_forall fun x => by
      by_cases h : x (f a) <;> simp [bitCharge,traceSet,h]
  exact Eventually.of_forall fun x => by
    by_cases h : x (f a) <;> simp [bitCharge,h]

variable [Countable I] [Nonempty I]

theorem strict_mixture (r : I → A → W) (p : I → Point W → A → ℝ≥0∞)
    (hp : ∀ i, StrictName (r i) (p i)) (R : A → W)
    (join : ∀ a, (⨆ i, r i a) = R a) :
    ∃ q, StrictName R q := by
  obtain ⟨w,hw,sum⟩ := countable_weights I
  let q (x : Point W) (a : A) := ∑' i, w i * p i x a
  refine ⟨q,fun x => mix w sum (fun i => p i x) (fun i => (hp i).charge x),fun a => ?_,fun a => ?_⟩
  · choose g m e using fun i => (hp i).read a
    refine ⟨fun x => ∑' i, w i * g i x,
      Measurable.tsum (fun i => measurable_const.mul (m i)),?_⟩
    filter_upwards [eventually_countable_forall.mpr e] with x hx
    exact tsum_congr fun i => congrArg (w i * ·) (hx i)
  filter_upwards [eventually_countable_forall.mpr (fun i => (hp i).support a),
    local_residual (local_join (fun i => r i a))] with x hx h
  rw [← join,h]
  exact (mix_positive w hw (fun i => p i x) a).trans (exists_congr hx)

theorem strict_family (f : I → BoundedLatticeHom A W) (R : A → W)
    (join : ∀ a, (⨆ i, f i a) = R a) : ∃ q, StrictName R q :=
  strict_mixture (fun i => f i) _ (fun i => strict_bit (f i)) R join

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
