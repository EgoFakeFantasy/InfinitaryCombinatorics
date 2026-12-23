import Formalizations.UniversalNull.StoneReading

/-! Exact supports of lifted joint Borel functions. A positive threshold
may depend on the point, so only a countable union of tests is used. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {X M : Type*} [MeasurableSpace X] [CompleteBooleanAlgebra M]
    {L : Filter X} {ρ : BoundedLatticeHom (events L) M} (U : Reading ρ)

theorem Reading.closed {f : X → ℝ≥0∞} {s : Set X} (ms : MeasurableSet s)
    {t : Set ℝ≥0∞} (ct : IsClosed t) (h : ∀ᶠ x in L, x ∈ s → f x ∈ t)
    (y : Point M) (hy : y (ρ (event _ s ms))) : U.value f y ∈ t := by
  apply ct.mem_of_tendsto (U.cv f y)
  filter_upwards [(U.test y s ms).mpr hy,h.filter_mono (U.fine y)] with x hx ex
  exact ex hx

theorem Reading.positive [CountableInterFilter L] (surj : Function.Surjective ρ)
    (refl : ∀ a b, ρ a ≤ ρ b → a ≤ b) {f : X → ℝ≥0∞} (mf : Measurable f) :
    ∀ᶠ y in residual (Point M), 0 < U.value f y ↔
      y (ρ (event _ {x | 0 < f x} (measurableSet_lt measurable_const mf))) := by
  obtain ⟨b,hb⟩ := trace_rep _ (measurableSet_lt measurable_const (U.continuous f).measurable)
  obtain ⟨a,rfl⟩ := surj b
  obtain ⟨s,ms,rfl⟩ := event_rep L a
  have cut (r : ℝ≥0∞) : MeasurableSet {x | r < f x} := measurableSet_lt measurable_const mf
  let d (r : ℝ≥0∞) := event L _ (cut r)
  have up : ρ (event _ s ms) ≤ ρ (d 0) := by
    apply (trace_residual_le _ _).mp
    filter_upwards [hb] with y hy
    intro k
    by_contra no
    have off : y (ρ (event _ _ (cut 0).compl)) := by
      change y (ρ (d 0)ᶜ)
      rw [map_compl',map_compl']
      exact no
    have zero : U.value f y ≤ 0 := U.closed (cut 0).compl (isClosed_Iic (a := 0))
      (Eventually.of_forall fun x h => show f x ≤ 0 from not_lt.mp h) y off
    exact (show 0 < U.value f y from hy.mp k).not_ge zero
  have lower (r : ℝ≥0∞) (hr : 0 < r) : ∀ᶠ x in L, r < f x → x ∈ s := by
    apply (event_le L (hs := cut r) (ht := ms)).mp
    apply refl
    apply (trace_residual_le _ _).mp
    filter_upwards [hb] with y hy
    intro k
    apply hy.mpr
    exact hr.trans_le (show r ≤ U.value f y from U.closed (cut r) (isClosed_Ici (a := r))
      (Eventually.of_forall fun x h => show r ≤ f x from le_of_lt h) y k)
  have lo : d 0 ≤ event _ s ms := by
    obtain ⟨D,c,dens⟩ := TopologicalSpace.exists_countable_dense ℝ≥0∞
    let : Countable D := c.to_subtype
    have e (r : D) : ∀ᶠ x in L, 0 < r.val → r.val < f x → x ∈ s := by
      by_cases h : 0 < r.val
      · exact (lower r.val h).mono fun _ g _ => g
      exact Eventually.of_forall fun _ k => (h k).elim
    apply (event_le L (hs := cut 0)).mpr
    filter_upwards [eventually_countable_forall.mpr e] with x ex
    intro hx
    obtain ⟨r,mem,hr,lt⟩ := dens.exists_between (show 0 < f x from hx)
    exact ex ⟨r,mem⟩ hr lt
  rw [show ρ (event _ _ (cut 0)) = ρ (event _ s ms) from
    le_antisymm (OrderHomClass.mono ρ lo) up]
  exact hb.mono fun _ e => e.symm


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
