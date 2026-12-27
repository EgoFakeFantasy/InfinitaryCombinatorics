import Formalizations.MeetingMADBoundary.FirstExit
import InfinitaryCombinatorics.MAD.SacksNewReal

namespace Formalizations.MeetingMADBoundary
open Set Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Invariants
open InfinitaryCombinatorics.MADTheory InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.Forcing

/-- The native Boolean-name receiver: one ground injection whose branch
visits to each actor form a singleton at most gives a single infinite
orthogonal name below every fresh binary real. -/
theorem unique_visits_destroys {E : Set (Set ℕ)}
    {p : List Bool → ℕ} (hp : Function.Injective p)
    (h : ∀ e ∈ E, (Sacks.visits (p ⁻¹' e)).Subsingleton)
    {B : Type} [CompleteBooleanAlgebra B] {v : ℕ → Bool → B} {q : B}
    (hv : PartitionName v) (fresh : Sacks.Fresh v q) :
    Sacks.Destroys (generatedIdeal E) q := by
  have hinf : q ≤ infiniteValue (Sacks.reports v p) :=
    Sacks.reports_infinite hv fresh (fun m => by
      apply Sacks.trace_small.mpr
      apply Set.countable_empty.mono
      intro x hx
      have hf : {n : ℕ | p (PiNat.res x n) ∈ Iio m}.Finite :=
        (finite_Iio m).preimage (branch_map_inj hp x).injOn
      exact (no_visits_of_finite_hits hf hx).elim)
  have hfin : ∀ e ∈ E, q ≤ finiteOn (Sacks.reports v p) e := fun e he =>
    Sacks.reports_finite hv fresh (Sacks.trace_small.mpr (h e he).countable)
  exact ⟨Sacks.reports v p,hinf,fun a ha => finiteOn_ideal ha hfin⟩

theorem actual_fork_destroys {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : Set (Set ℕ)} (ha : ADFamily E) (T : ActualForkTree α E)
    (h : ∀ s, #(T.cohort s) < boundingNumber)
    {B : Type} [CompleteBooleanAlgebra B] {v : ℕ → Bool → B} {q : B}
    (hv : PartitionName v) (fresh : Sacks.Fresh v q) :
    Sacks.Destroys (generatedIdeal E) q := by
  obtain ⟨p,hp,_,hu⟩ := actual_fork_unique_visits ha T h
  exact unique_visits_destroys hp hu hv fresh

/-- Full native all-real-adding destruction, not a forcing-extension
assertion taken as an extra premise. -/
theorem actual_fork_by_new_real {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : Set (Set ℕ)} (ha : ADFamily E) (T : ActualForkTree α E)
    (h : ∀ s, #(T.cohort s) < boundingNumber) :
    Sacks.ByNewReal (generatedIdeal E) := by
  intro B _ _ v hv hf
  exact actual_fork_destroys ha T h hv (fun x => by simp [hf x])

/-- Equivalent native Sacks-trace Katětov reduction. -/
theorem actual_fork_sacks_trace {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : Set (Set ℕ)} (ha : ADFamily E) (T : ActualForkTree α E)
    (h : ∀ s, #(T.cohort s) < boundingNumber) :
    Katetov (generatedIdeal E) Sacks.trace := by
  have hj : Admissible (generatedIdeal E) := ⟨
    fun h => T.positive [] (h.mono (subset_univ _)),
    fun x => inIdeal_of_finite E (finite_singleton x)⟩
  exact (Sacks.new_real_iff_trace hj).mp (actual_fork_by_new_real ha T h)

end Formalizations.MeetingMADBoundary
