import Formalizations.UniversalNull.MountedPoints
import Formalizations.UniversalNull.RowInjections

/-! The single slot is the given complete algebra, including its zero.
Identify both copies at once, without changing the relative product. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

variable (T : Type u) [CompleteBooleanAlgebra T]

def unitTest (t : T) : RowBA (Point T) Unit :=
  rowCone (fun _ => stoneIso T t)

theorem unitTest_compat (t u : T) :
    unitTest T t ⊓ unitTest T u ≠ ⊥ ↔ t ⊓ u ≠ ⊥ := by
  rw [unitTest,unitTest,row_compat]
  constructor
  · intro h z
    have k : (traceSet t ∩ traceSet u).Nonempty := h ()
    rw [← trace_inf,z] at k
    simp [traceSet] at k
  intro h _
  obtain ⟨x,hx⟩ := point_of_pos h
  exact ⟨x,(trace_inf t u ▸ (show x ∈ traceSet (t ⊓ u) from hx) :
    x ∈ traceSet t ∩ traceSet u)⟩

theorem unitTest_span (x : RowBA (Point T) Unit) : spanned (unitTest T) x := by
  apply span_of_dense
  intro y ny
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ ny
  have eq : unitTest T (labelVal (p.val ())) = cone p := by
    unfold unitTest labelVal
    rw [OrderIso.apply_symm_apply]
    exact row_eq p
  exact ⟨labelVal (p.val ()),by rw [eq]; exact cone_pos p,eq.le.trans le⟩

theorem unit_exists : ∃ e : T ≃o RowBA (Point T) Unit, ∀ t, e t = unitTest T t := by
  obtain ⟨f,h,_,r⟩ := fixed_compare (id : T → T) (unitTest T)
    (fun _ : Unit => OrderIso.refl _) (span_of_dense fun t ht => ⟨t,ht,le_rfl⟩)
    (fun _ _ => rfl) (fun x _ => unitTest_span T x) (by
      intro t u
      rw [disjoint_iff,disjoint_iff]
      exact not_iff_not.mp (unitTest_compat T t u))
  exact ⟨OrderIso.ofSurjective f (fun x => (r x).mpr (fun _ => rfl)),h⟩

def singleRow : T ≃o RowBA (Point T) Unit := (unit_exists T).choose

theorem singleRow_eq (t : T) : singleRow T t = rowCone (fun _ => stoneIso T t) :=
  (unit_exists T).choose_spec t

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


variable [Nonempty (Point T)] {e : ForestBA (Point T) ≃o events (residual (World (Point T)))}
    {α : Dynamics (ForestBA (Point T))}
    {j : CompleteLatticeHom (RowBA (Point T) Unit)
      (Extension (inputs b a Unit) (ForestBA (Point T)))}

theorem single_sample (s : Sampling b a hb ha e α j) (t : T) :
    onSpace e (inputs b a Unit) (j (singleRow T t)) =
      sampleVal b a (fun _ : Unit => stoneIso T t) := by
  by_cases ht : t = ⊥
  · subst t
    rw [BotHomClass.map_bot,BotHomClass.map_bot,BotHomClass.map_bot]
    symm
    apply le_bot_iff.mp
    change event _ _ (measurable_reads (fun _ : Unit => stoneIso T ⊥)) ≤ event _ _ MeasurableSet.empty
    rw [event_le]
    apply Eventually.of_forall
    rintro ⟨w,z⟩ hz
    obtain ⟨c,h,m⟩ := hz ()
    have e : (w.val (z ())) ⊥ := m _ h
    simp at e
  obtain ⟨z,hz⟩ := point_of_pos ht
  let p : Rows (Point T) Unit := ⟨fun _ => stoneIso T t,fun _ => ⟨z,hz⟩⟩
  rw [singleRow_eq,show rowCone (fun _ : Unit => stoneIso T t) = cone p from row_eq p]
  exact s.cone_eq p

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
