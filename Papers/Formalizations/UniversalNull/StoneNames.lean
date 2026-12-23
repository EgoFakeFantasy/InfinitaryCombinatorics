import Mathlib.Topology.Baire.LocallyCompactRegular
import Formalizations.UniversalNull.StoneLabels
import Formalizations.UniversalNull.ProjectedSupport

/-! In the Stone space of a complete algebra, residual truth has exactly
the original Boolean values. No countability of the algebra is needed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set SamplerState
open scoped ENNReal

variable {W : Type*} [CompleteBooleanAlgebra W]

scoped instance traceMeasurable (W : Type*) [CompleteBooleanAlgebra W] :
    MeasurableSpace (Point W) := borel _

scoped instance traceBorel (W : Type*) [CompleteBooleanAlgebra W] :
    BorelSpace (Point W) := ⟨rfl⟩

scoped instance traceT2 (W : Type*) [CompleteBooleanAlgebra W] : T2Space (Point W) where
  t2 := by
    intro x y ne
    have sep : ∃ a, x a ∧ ¬ y a := by
      by_contra! h
      apply ne
      ext a
      refine ⟨h a,fun hy => ?_⟩
      by_contra no
      have z := h aᶜ (by rw [map_compl']; exact no)
      rw [map_compl'] at z
      exact z hy
    obtain ⟨a,hx,hy⟩ := sep
    exact ⟨_,_,trace_open a,(stoneLabel a).property.isClosed.isOpen_compl,hx,hy,
      disjoint_compl_right⟩

theorem trace_residual_le (a b : W) :
    (∀ᶠ x in residual (Point W), x a → x b) ↔ a ≤ b := by
  refine ⟨fun h => (trace_le a b).mp ?_,fun h => Eventually.of_forall fun _ k => (trace_le a b).mpr h k⟩
  intro x hx
  by_contra no
  obtain ⟨y,⟨ha,hb⟩,hy⟩ := (dense_of_mem_residual h).inter_open_nonempty _
    ((trace_open a).inter (stoneLabel b).property.isClosed.isOpen_compl) ⟨x,hx,no⟩
  exact hb (hy ha)

theorem trace_rep (s : Set (Point W)) (hs : MeasurableSet s) :
    ∃ a : W, ∀ᶠ x in residual (Point W), x a ↔ x ∈ s := by
  obtain ⟨U,op,e⟩ := hs.residualEq_isOpen
  let S := {a : W | traceSet a ⊆ U}
  refine ⟨sSup S,?_⟩
  filter_upwards [e,closure_residualEq op.isLocallyClosed] with x hx cx
  constructor
  · intro h
    apply hx.mpr
    apply cx.mp
    by_contra out
    have co : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨b,hb,sub⟩ := co x out
    have bound : sSup S ≤ bᶜ := by
      apply sSup_le
      intro a ha
      apply (trace_le _ _).mp
      intro y hy
      change y bᶜ
      rw [map_compl']
      exact fun k => sub k (subset_closure (ha hy))
    have bad := (show x bᶜ from (trace_le _ _).mpr bound h)
    rw [map_compl'] at bad
    exact bad hb
  intro h
  obtain ⟨a,ha,le⟩ := op x (hx.mp h)
  exact (trace_le a (sSup S)).mpr (le_sSup le) ha

def traceEvent (a : W) := event (residual (Point W)) _ (trace_open a).measurableSet

def stoneTruth (W : Type*) [CompleteBooleanAlgebra W] : W ≃o events (residual (Point W)) :=
  OrderIso.ofSurjective
    (⟨⟨traceEvent,fun a b h => le_antisymm ((trace_residual_le a b).mp h.le)
      ((trace_residual_le b a).mp h.ge)⟩,trace_residual_le _ _⟩ : W ↪o _) (by
        intro p
        obtain ⟨s,m,rfl⟩ := event_rep _ p
        obtain ⟨a,e⟩ := trace_rep s m
        exact ⟨a,le_antisymm (e.mono fun _ h => h.mp) (e.mono fun _ h => h.mpr)⟩)

theorem pos_stone {p : Point W → ℝ≥0∞} {a : W} :
    PosRead p (stoneTruth W a) ↔ ∀ᶠ x in residual (Point W), 0 < p x ↔ x a := by
  constructor
  · rintro ⟨s,m,e,h⟩
    change event _ s m = traceEvent a at e
    filter_upwards [h,(event_le _).mp e.le,(event_le _).mp e.ge] with x hx u v
    exact hx.trans ⟨u,v⟩
  exact fun h => ⟨_,(trace_open a).measurableSet,rfl,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
