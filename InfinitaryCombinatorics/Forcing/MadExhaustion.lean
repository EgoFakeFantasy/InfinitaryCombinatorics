import InfinitaryCombinatorics.Forcing.RandomReadReal
import InfinitaryCombinatorics.Forcing.IdealNames
import InfinitaryCombinatorics.MAD.NoPEnvelope

/-!
# An exhaustive submeasure from a real name

For a sequence of measurable sets Eᵢ in a finite measure algebra put
φ(a) = μ(⋃ i ∈ a, Eᵢ). The exhaustive ideal is exactly the ideal
of sets on which the associated real name has only finitely many hits.
The events may be completely dependent. The Boolean statement keeps
the same condition on every coordinate.
-/
namespace InfinitaryCombinatorics.Forcing.Random.Hits
open Set SetIdeal MeasureTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] (μ : Measure X) (E : ℕ → Set X)

def eventUnion (s : Set ℕ) := ⋃ i ∈ s, E i
def recur (s : Set ℕ) := ⋂ n : ℕ, eventUnion E (s \ Iio n)
noncomputable def weight (s : Set ℕ) := μ (eventUnion E s)

omit [MeasurableSpace X] in
theorem monotone : Monotone (eventUnion E) := by
  intro s t h x e
  obtain ⟨i,m,u⟩ := mem_iUnion₂.mp e
  exact mem_iUnion₂.mpr ⟨i,h m,u⟩

theorem is_submeasure [IsFiniteMeasure μ] : IsSubmeasure (weight μ E) where
  empty := by simp [weight,eventUnion]
  mono := fun _ _ h => measure_mono (monotone E h)
  union := by
    intro a b
    refine (measure_mono ?_).trans (measure_union_le (eventUnion E a) (eventUnion E b))
    intro x h
    obtain ⟨i,m|m,u⟩ := mem_iUnion₂.mp h
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,m,u⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨i,m,u⟩)
  singleton := fun _ => measure_ne_top μ _

theorem lower_sc : LowerSC (weight μ E) := by
  intro s r h
  let f (n : ℕ) := eventUnion E (s ∩ Iio n)
  have mono : Monotone f := fun _ _ g => monotone E fun _ k => ⟨k.1,lt_of_lt_of_le k.2 g⟩
  have eq : eventUnion E s = ⋃ n, f n := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => monotone E inter_subset_left)
    intro x h
    obtain ⟨i,u,v⟩ := mem_iUnion₂.mp h
    exact mem_iUnion.mpr ⟨i+1,mem_iUnion₂.mpr ⟨i,⟨u,Nat.lt_succ_self _⟩,v⟩⟩
  rw [weight,eq,mono.measure_iUnion]
  exact iSup_le fun n => h _ inter_subset_left ((finite_lt_nat n).subset inter_subset_right)

variable {E} (meas : ∀ i, MeasurableSet (E i))
include meas

theorem measurable_union (s : Set ℕ) : MeasurableSet (eventUnion E s) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => meas i

theorem measurable_recur (s : Set ℕ) : MeasurableSet (recur E s) :=
  MeasurableSet.iInter fun _ => measurable_union meas _

theorem exh_iff [IsFiniteMeasure μ] (s : Set ℕ) :
    (is_submeasure μ E).exh.Small (· ∈ s) ↔ μ (recur E s) = 0 := by
  have anti : Antitone (fun n : ℕ => eventUnion E (s \ Iio n)) :=
    fun _ _ l => monotone E fun _ e => ⟨e.1,fun t => e.2 (lt_of_lt_of_le t l)⟩
  rw [recur,anti.measure_iInter (fun _ => (measurable_union meas _).nullMeasurableSet)
    ⟨0,measure_ne_top μ _⟩]
  constructor
  · intro h
    by_contra nz
    obtain ⟨r,p,q⟩ := exists_between (pos_of_ne_zero nz)
    obtain ⟨n,b⟩ := h r p
    exact q.not_ge ((iInf_le _ n).trans b)
  intro z r hr
  obtain ⟨n,b⟩ := iInf_lt_iff.mp (z.trans_lt hr)
  exact ⟨n,b.le⟩

theorem value_recur {p : Completion (Poset μ)} {v : ℕ → Completion (Poset μ)}
    (ve : ∀ i, value μ (E i) = p ⊓ v i) (s : Set ℕ) :
    value μ (recur E s) = p ⊓ meetValue v s := by
  have eq (n : ℕ) : value μ (eventUnion E (s \ Iio n)) =
      p ⊓ ⨆ i ≥ n, (v ⊓ checkSubset _ s) i := by
    have bot : value μ ∅ = ⊥ := (value_bot MeasurableSet.empty).mpr measure_empty
    rw [eventUnion,value_union (fun i => MeasurableSet.iUnion fun _ => meas i)]
    refine Eq.trans ?_ (inf_iSup_eq p _).symm
    refine iSup_congr fun i => ?_
    by_cases k : n ≤ i <;> by_cases l : i ∈ s <;>
      simp [ve,k,l,checkSubset,not_lt,bot]
    · exact congrArg (fun x => p ⊓ x) (inf_top_eq (v i)).symm
    exact (inf_bot_eq p).symm.trans (congrArg (fun x => p ⊓ x) (inf_bot_eq (v i)).symm)
  rw [recur,Product.value_iInter (fun _ => measurable_union meas _)]
  simp_rw [eq]
  change (⨅ n : ℕ, p ⊓ ⨆ i ≥ n, (v ⊓ checkSubset _ s) i) =
    p ⊓ ⨅ n : ℕ, ⨆ i ≥ n, (v ⊓ checkSubset _ s) i
  exact le_antisymm (le_inf ((iInf_le _ 0).trans inf_le_left)
    (le_iInf fun n => (iInf_le _ n).trans inf_le_right))
    (le_iInf fun n => inf_le_inf_left _ (iInf_le _ n))

end InfinitaryCombinatorics.Forcing.Random.Hits
