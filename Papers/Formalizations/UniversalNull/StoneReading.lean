import Formalizations.UniversalNull.EventReading
import Formalizations.UniversalNull.StrictName

/-! Continuous representatives of real-valued Boolean names. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M : Type*} [CompleteBooleanAlgebra M]

def truthInv (M : Type*) [CompleteBooleanAlgebra M] :
    BoundedLatticeHom (events (residual (Point M))) M :=
  .ofClass (stoneTruth M).symm

theorem inv_trace (a : M) :
    truthInv M (event _ (traceSet a) (trace_open a).measurableSet) = a :=
  (stoneTruth M).symm_apply_apply a

variable (U : Reading (truthInv M))

theorem Reading.trace_mem (x : Point M) (a : M) :
    traceSet a ∈ U.filters x ↔ x a := by
  rw [U.test _ _ (trace_open a).measurableSet,inv_trace]

theorem Reading.fix (s : Set (Point M)) (ms : MeasurableSet s) :
    ∀ᶠ x in residual (Point M), s ∈ U.filters x ↔ x ∈ s := by
  let a := truthInv M (event _ s ms)
  have e : event (residual (Point M)) (traceSet a) (trace_open a).measurableSet =
      event _ s ms := (stoneTruth M).apply_symm_apply _
  filter_upwards [(event_le _).mp e.le,(event_le _).mp e.ge] with x h k
  rw [U.test x s ms]
  exact ⟨h,k⟩

theorem Reading.realize {f : Point M → ℝ≥0∞} (hf : Readable f) :
    U.value f =ᶠ[residual (Point M)] f :=
  smooth_eq U.filters U.fix hf

theorem Reading.hom (r : ℝ≥0∞) (nr : r ≠ ∞) (f : Point M → ℝ≥0∞) (x : Point M) :
    U.value (fun y => r * f y) x = r * U.value f x :=
  tendsto_nhds_unique (U.cv _ x)
    (ENNReal.Tendsto.const_mul (U.cv f x) (Or.inr nr))

theorem Reading.cont_charge {A : Type*} [BooleanAlgebra A]
    (p : Point M → A → ℝ≥0∞) (hp : ∀ x, Charge (p x)) (x : Point M) :
    Charge (fun a => U.value (fun y => p y a) x) :=
  U.charge _ (Eventually.of_forall fun y => (hp y).1)
    (Eventually.of_forall fun y => (hp y).2.1)
    (fun _ _ d => Eventually.of_forall fun y => (hp y).2.2 _ _ d) x

variable {A : Type*} [BooleanAlgebra A] {r : A → M} {p : Point M → A → ℝ≥0∞}

theorem StrictName.realize (h : StrictName r p) :
    ∃ q, StrictName r q ∧ (∀ a, Continuous (fun x => q x a)) ∧
      ∀ a, ∀ᶠ x in residual (Point M), q x a = p x a := by
  obtain ⟨F⟩ := reading_exists (truthInv M)
  have eq := fun a => F.realize (h.read a)
  refine ⟨fun x a => F.value (fun y => p y a) x,
    ⟨F.cont_charge p h.charge,fun a => ⟨_,(F.continuous _).measurable,EventuallyEq.rfl⟩,?_⟩,
    fun a => F.continuous _,eq⟩
  intro a
  filter_upwards [eq a,h.support a] with x ex hx
  exact (show F.value _ x = p x a from ex) ▸ hx

theorem clopen_eq {f : Point M → ℝ≥0∞} (hc : Continuous f)
    {a : M} {r : ℝ≥0∞} (h : ∀ᶠ x in residual (Point M), x a → f x = r) :
    ∀ x : Point M, x a → f x = r := by
  intro x hx
  by_contra no
  obtain ⟨y,⟨hy,ne⟩,eq⟩ := (dense_of_mem_residual h).inter_open_nonempty _
    ((trace_open a).inter (isOpen_ne_fun hc continuous_const)) ⟨x,hx,no⟩
  exact ne (eq hy)

theorem StrictName.off (h : StrictName r p) (hc : ∀ a, Continuous (fun x => p x a))
    (a : A) (x : Point M) (nx : ¬ x (r a)) : p x a = 0 := by
  apply clopen_eq (hc a) (a := (r a)ᶜ) _ x (by rw [map_compl']; exact nx)
  filter_upwards [h.support a] with y hy
  rw [map_compl']
  exact fun k => nonpos_iff_eq_zero.mp (not_lt.mp (fun g => k (hy.mp g)))

theorem StrictName.pin (h : StrictName r p) (hc : ∀ a, Continuous (fun x => p x a))
    (f : BoundedLatticeHom M A) (adj : GaloisConnection r f) (a : M) :
    (fun y => p y (f a)) = (traceSet a).indicator (fun _ => 1) := by
  funext x
  by_cases hx : x a
  · rw [indicator_of_mem (show x ∈ traceSet a from hx)]
    exact clopen_eq (hc _) (h.truth f adj a) x hx
  rw [indicator_of_notMem (show x ∉ traceSet a from hx)]
  exact h.off hc _ _ fun h' => hx ((trace_le _ _).mpr (adj.l_u_le a) h')


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
