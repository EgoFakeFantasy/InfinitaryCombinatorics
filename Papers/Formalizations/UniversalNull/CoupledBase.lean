import Formalizations.UniversalNull.RandomEvents

/-! Transfer a complete event isomorphism through a random coordinate.
The disjoint union of the two bases carries the sigma algebra of pairs
on which the given isomorphism agrees. Both inclusions induce the full
original sigma algebras. No pointwise inverse between bases is required. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Set Filter SamplerState
open scoped ENNReal
universe u v

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {L : Filter X} {K : Filter Y} [CountableInterFilter L] [CountableInterFilter K]
    (e : events L ≃o events K)

theorem union_le {s : ℕ → Set X} (m : ∀ n, MeasurableSet (s n)) (a : events L) :
    event L (⋃ n, s n) (MeasurableSet.iUnion m) ≤ a ↔ ∀ n, event L _ (m n) ≤ a := by
  obtain ⟨t,mt,rfl⟩ := event_rep _ a
  constructor
  · exact fun h n => (event_le _).mpr (((event_le _).mp h).mono
      fun _ k hx => k (mem_iUnion.mpr ⟨n,hx⟩))
  intro h
  apply (event_le _).mpr
  filter_upwards [eventually_countable_forall.mpr (fun n => (event_le _).mp (h n))] with x hx
  intro k
  obtain ⟨n,hn⟩ := mem_iUnion.mp k
  exact hx n hn

structure Matches (s : Set X) (t : Set Y) : Prop where
  ml : MeasurableSet s
  mr : MeasurableSet t
  eq : e (event L s ml) = event K t mr

variable {e}

omit [CountableInterFilter L] [CountableInterFilter K] in
theorem Matches.symm {s : Set X} {t : Set Y} (h : Matches e s t) : Matches e.symm t s :=
  ⟨h.mr,h.ml,e.symm_apply_eq.mpr h.eq.symm⟩

theorem Matches.unions {s : ℕ → Set X} {t : ℕ → Set Y} (h : ∀ n, Matches e (s n) (t n)) :
    Matches e (⋃ n, s n) (⋃ n, t n) := by
  refine ⟨MeasurableSet.iUnion fun n => (h n).ml,MeasurableSet.iUnion fun n => (h n).mr,?_⟩
  have l (a : events K) :
      e (event L (⋃ n, s n) (MeasurableSet.iUnion fun n => (h n).ml)) ≤ a ↔
        event K (⋃ n, t n) (MeasurableSet.iUnion fun n => (h n).mr) ≤ a := by
    rw [← e.le_symm_apply,union_le (fun n => (h n).ml),union_le (fun n => (h n).mr)]
    exact forall_congr' fun n => by rw [e.le_symm_apply,(h n).eq]
  exact le_antisymm ((l _).mpr le_rfl) ((l _).mp le_rfl)

variable (e)

inductive Coupled (e : events L ≃o events K) where
  | left (x : X)
  | right (y : Y)

namespace Coupled
variable {e}

instance space : MeasurableSpace (Coupled e) where
  MeasurableSet' S := Matches e (left ⁻¹' S) (right ⁻¹' S)
  measurableSet_empty := ⟨MeasurableSet.empty,MeasurableSet.empty,BotHomClass.map_bot e⟩
  measurableSet_compl S h := by
    refine ⟨h.ml.compl,h.mr.compl,?_⟩
    change e (event _ _ h.ml)ᶜ = (event _ _ h.mr)ᶜ
    rw [map_compl',h.eq]
  measurableSet_iUnion S h := by
    rw [preimage_iUnion,preimage_iUnion]
    exact Matches.unions h

def glue (s : Set X) (t : Set Y) : Set (Coupled e) :=
  {p | match p with
    | left x => x ∈ s
    | right y => y ∈ t}

variable (e)

theorem left_meas : Measurable (left (e := e)) := fun _ h => h.ml
theorem right_meas : Measurable (right (e := e)) := fun _ h => h.mr

theorem left_induces : (space (e := e)).comap left = mX := by
  apply le_antisymm (left_meas e).comap_le
  intro s ms
  obtain ⟨t,mt,eq⟩ := event_rep _ (e (event _ s ms))
  exact ⟨glue s t,show Matches e s t from ⟨ms,mt,eq.symm⟩,rfl⟩

theorem right_induces : (space (e := e)).comap right = mY := by
  apply le_antisymm (right_meas e).comap_le
  intro t mt
  obtain ⟨s,ms,eq⟩ := event_rep _ (e.symm (event _ t mt))
  exact ⟨glue s t,show Matches e s t from ⟨ms,mt,e.eq_symm_apply.mp eq⟩,rfl⟩

end Coupled

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
