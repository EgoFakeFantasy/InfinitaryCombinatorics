import InfinitaryCombinatorics.MAD.TraceReductions
import InfinitaryCombinatorics.MAD.SacksTraceKB

/-!
# A uniform finite-to-one map into each positive Sacks trace

The Sacks part of Chodounský–Guzmán, Proposition 19. A perfect
injection into the set of infinite visits, not just into the closure
of the cylinders, supplies the continuous map. The conclusion concerns
the whole trace on finite words; it imposes no admissibility assumption
on another ideal reducing to that trace.
-/
namespace InfinitaryCombinatorics.Forcing.Sacks
open Set SetIdeal

def countableBranches : SetIdeal Space where
  Small s := Set.Countable {x | s x}
  empty_small := countable_empty
  subset_small := by
    intro s t hs ht
    exact hs.mono (fun _ h => ht _ h)
  union_small := by
    intro s t hs ht
    exact hs.union ht

theorem trace_as_visits : trace = VisitTrace.ideal countableBranches := rfl

/-- In particular, this is a map on the full word space, simultaneously
handling all small preimages on a prescribed positive target. -/
theorem uniform_kb {W : Set (List Bool)} (pos : Positive trace W) :
    KatetovBlass (trace.localize W.Mem) trace := by
  obtain ⟨f,sub,hf,inj⟩ := perfect_injection (visits_measurable W) pos
  rw [trace_as_visits]
  exact VisitTrace.reduce_finite (VisitTrace.reads_of_continuous hf)
    (fun x => sub (mem_range_self x)) (fun _ h => Set.Countable.preimage h inj)

theorem uniform_kb_iff {X : Type} {I : SetIdeal X} {W : Set (List Bool)}
    (pos : Positive trace W) :
    KatetovBlass I (trace.localize W.Mem) ↔ KatetovBlass I trace := by
  refine ⟨fun h => h.trans (uniform_kb pos),fun h => h.trans ?_⟩
  exact ⟨id,fun _ e => e,fun _ e => trace.subset_small e (fun _ q => q.1)⟩

end InfinitaryCombinatorics.Forcing.Sacks
