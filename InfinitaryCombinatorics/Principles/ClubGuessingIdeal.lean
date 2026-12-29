import InfinitaryCombinatorics.Principles.ClubTests
import InfinitaryCombinatorics.Principles.ClubGuessing

/-!
# The ideal of failures of full club guessing

A set of indices is small if a single club avoids being guessed in full
by any of its rows. This uses containment of the entire row, with no
initial segment discarded. The ideal extends NS for cofinal rows and is
closed under unions of size below the ambient cofinality. It is never
normal on a positive restriction.
-/
namespace InfinitaryCombinatorics
open Set Cardinal SetIdeal
universe u

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

omit [LinearOrder X] [WellFoundedLT X] in
theorem fullRow_mono (C : X → Set X) (δ : X) :
    Monotone (fun E : Set X => C δ ⊆ E) :=
  fun _ _ sub h => h.trans sub

def clubGuessIdeal (hc : Order.cof X ≠ ℵ₀) (S : Set X) (C : X → Set X) : SetIdeal X :=
  clubTestIdeal hc S (fullRow_mono C)

namespace clubGuessIdeal
variable (hc : Order.cof X ≠ ℵ₀) {S T : Set X} {C : X → Set X}

theorem complete (S : Set X) (C : X → Set X) :
    CompleteBelow (clubGuessIdeal hc S C) (Order.cof X) :=
  clubTestIdeal.complete hc (fullRow_mono C) S

theorem localize (S T : Set X) (C : X → Set X) :
    (clubGuessIdeal hc S C).localize (· ∈ T) = clubGuessIdeal hc (S ∩ T) C :=
  clubTestIdeal.localize hc (fullRow_mono C) S T

theorem positive_iff_hits :
    Positive (clubGuessIdeal hc S C) T ↔
      ∀ E, IsClub E → ∃ δ ∈ S ∩ T, C δ ⊆ E :=
  clubTestIdeal.positive_iff_hits hc (fullRow_mono C)

variable (cof : ∀ δ ∈ S, δ ∈ PcfProject.StrictLimitPoints (C δ))

omit [WellFoundedLT X] in
include cof in
theorem closed_target :
    ∀ δ ∈ S, ∀ E, IsClub E → C δ ⊆ E → δ ∈ E :=
  fun δ hδ _ hE sub => PcfProject.strictLimitPoints_subset_of_dirSupClosed hE.dirSupClosed
    (PcfProject.strictLimitPoints_mono sub (cof δ hδ))

include cof in
theorem positive_iff_stationary :
    Positive (clubGuessIdeal hc S C) T ↔
      ∀ E, IsClub E → Stationary {δ ∈ S ∩ T | C δ ⊆ E} :=
  clubTestIdeal.positive_iff_stationary hc (fullRow_mono C) (closed_target cof)

include cof in
theorem proper_iff :
    (clubGuessIdeal hc S C).IsProper ↔
      ∀ E, IsClub E → Stationary {δ ∈ S | C δ ⊆ E} :=
  clubTestIdeal.proper_iff hc (fullRow_mono C) (closed_target cof)

include cof in
theorem contains_nonstationary (ht : PcfProject.Nonstationary T) :
    (clubGuessIdeal hc S C).Small (· ∈ T) :=
  clubTestIdeal.contains_nonstationary hc (fullRow_mono C) (closed_target cof) ht

/-- Each incidence set is small, as a tail past the specified point
misses all rows containing that point. -/
theorem incidence_small [NoMaxOrder X] (S : Set X) (C : X → Set X) (i : X) :
    (clubGuessIdeal hc S C).Small (fun δ => i ∈ C δ) := by
  obtain ⟨j,hj⟩ := exists_gt i
  exact ⟨Ici j,PcfProject.isClub_Ici j,fun _ _ sub h => hj.not_ge (sub h)⟩

include cof in
theorem not_normal_local [NoMaxOrder X] (ht : Positive (clubGuessIdeal hc S C) T) :
    ¬ SetIdeal.Normal ((clubGuessIdeal hc S C).localize (· ∈ T)) := by
  intro normal
  have sm := normal (fun i => {δ | i ∈ C δ}) (fun i =>
    (clubGuessIdeal hc S C).subset_small (incidence_small hc S C i) (fun _ h => h.1))
  obtain ⟨E,hE,avoid⟩ := sm
  obtain ⟨δ,⟨hδ,ht'⟩,sub⟩ := (positive_iff_hits hc).mp ht E hE
  obtain ⟨a,ha⟩ := (cof δ hδ).1
  obtain ⟨i,hi,_,l⟩ := (cof δ hδ).2 a ha
  exact avoid δ hδ sub ⟨⟨i,l,hi⟩,ht'⟩

include cof in
theorem not_normal [NoMaxOrder X] (hp : (clubGuessIdeal hc S C).IsProper) :
    ¬ SetIdeal.Normal (clubGuessIdeal hc S C) := by
  intro normal
  apply not_normal_local hc (T := univ) cof hp
  intro f hf
  exact (clubGuessIdeal hc S C).subset_small
    (normal f (fun i => (clubGuessIdeal hc S C).subset_small (hf i) (fun _ h => ⟨h,trivial⟩)))
    (fun _ h => h.1)

end clubGuessIdeal
end InfinitaryCombinatorics
