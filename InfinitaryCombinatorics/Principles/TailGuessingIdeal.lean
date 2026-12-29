import InfinitaryCombinatorics.Principles.ClubGuessingIdeal

/-!
# Guessing after dropping a bounded initial segment

In the tail version the cutoff is strictly below the index and may depend
on the row and the target club. Diagonal intersection gives normality.
Every positive set for this ideal contains a positive subset on which one
fixed point occurs in every row, preventing full guessing.
-/
namespace InfinitaryCombinatorics
open Set Cardinal SetIdeal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

def TailGuesses (C : X → Set X) (δ : X) (E : Set X) : Prop :=
  ∃ a < δ, ∀ x ∈ C δ, a < x → x ∈ E

omit [WellFoundedLT X] in
theorem tailRow_mono (C : X → Set X) (δ : X) : Monotone (TailGuesses C δ) := by
  rintro E D sub ⟨a,ha,h⟩
  exact ⟨a,ha,fun x hx l => sub (h x hx l)⟩

def tailGuessIdeal (hc : Order.cof X ≠ ℵ₀) (S : Set X) (C : X → Set X) : SetIdeal X :=
  clubTestIdeal hc S (tailRow_mono C)

namespace tailGuessIdeal
variable (hc : Order.cof X ≠ ℵ₀) {S T : Set X} {C : X → Set X}

theorem complete (S : Set X) (C : X → Set X) :
    CompleteBelow (tailGuessIdeal hc S C) (Order.cof X) :=
  clubTestIdeal.complete hc (tailRow_mono C) S

theorem localize (S T : Set X) (C : X → Set X) :
    (tailGuessIdeal hc S C).localize (· ∈ T) = tailGuessIdeal hc (S ∩ T) C :=
  clubTestIdeal.localize hc (tailRow_mono C) S T

theorem normal (small : ∀ x : X, #(Iic x) < Order.cof X) (S : Set X) (C : X → Set X) :
    SetIdeal.Normal (tailGuessIdeal hc S C) := by
  intro f hf
  change ∀ i, ∃ E, IsClub E ∧ ∀ δ ∈ S, TailGuesses C δ E → δ ∉ f i at hf
  choose E hE avoid using hf
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc
    (alpha := X) (fun x => Cardinal.lift_lt.mpr (small x))
  refine ⟨_,diag E hE,?_⟩
  rintro δ hδ ⟨a,ha,h⟩ ⟨i,hi,hm⟩
  refine avoid i δ hδ ?_ hm
  refine ⟨max a i,max_lt ha hi,fun x hx l => ?_⟩
  exact h x hx ((le_max_left _ _).trans_lt l) i ((le_max_right _ _).trans_lt l)

variable (cof : ∀ δ ∈ S, δ ∈ PcfProject.StrictLimitPoints (C δ))

omit [WellFoundedLT X] in
include cof in
theorem closed_target :
    ∀ δ ∈ S, ∀ E, IsClub E → TailGuesses C δ E → δ ∈ E := by
  rintro δ hδ E hE ⟨a,ha,h⟩
  refine PcfProject.strictLimitPoints_subset_of_dirSupClosed hE.dirSupClosed ⟨⟨a,ha⟩,?_⟩
  intro b hb
  obtain ⟨x,hx,l,r⟩ := (cof δ hδ).2 _ (max_lt ha hb)
  exact ⟨x,h x hx ((le_max_left _ _).trans_lt l),(le_max_right _ _).trans_lt l,r⟩

include cof in
theorem positive_iff_stationary :
    Positive (tailGuessIdeal hc S C) T ↔
      ∀ E, IsClub E → Stationary {δ ∈ S ∩ T | TailGuesses C δ E} :=
  clubTestIdeal.positive_iff_stationary hc (tailRow_mono C) (closed_target cof)

include cof in
theorem proper_iff :
    (tailGuessIdeal hc S C).IsProper ↔
      ∀ E, IsClub E → Stationary {δ ∈ S | TailGuesses C δ E} :=
  clubTestIdeal.proper_iff hc (tailRow_mono C) (closed_target cof)

include cof in
theorem contains_nonstationary (ht : PcfProject.Nonstationary T) :
    (tailGuessIdeal hc S C).Small (· ∈ T) :=
  clubTestIdeal.contains_nonstationary hc (tailRow_mono C) (closed_target cof) ht

include cof in
theorem small_full {A : X → Prop} (h : (tailGuessIdeal hc S C).Small A) :
    (clubGuessIdeal hc S C).Small A := by
  obtain ⟨E,hE,avoid⟩ := h
  refine ⟨E,hE,fun δ hδ sub => avoid δ hδ ?_⟩
  obtain ⟨a,ha⟩ := (cof δ hδ).1
  exact ⟨a,ha,fun _ h _ => sub h⟩

include cof in
theorem separate [NoMaxOrder X] (small : ∀ x : X, #(Iic x) < Order.cof X)
    (ht : Positive (tailGuessIdeal hc S C) T) :
    ∃ i : X, Positive (tailGuessIdeal hc S C) {δ ∈ T | i ∈ C δ} ∧
      (clubGuessIdeal hc S C).Small (fun δ => δ ∈ T ∧ i ∈ C δ) := by
  by_contra bad
  have sm (i : X) : (tailGuessIdeal hc S C).Small (fun δ => δ ∈ T ∧ i ∈ C δ) :=
    of_not_not fun hp => bad ⟨i,hp,(clubGuessIdeal hc S C).subset_small
      (clubGuessIdeal.incidence_small hc S C i) (fun _ h => h.2)⟩
  obtain ⟨E,hE,avoid⟩ := normal hc small S C (fun i => {δ ∈ T | i ∈ C δ}) sm
  obtain ⟨δ,⟨hδ,ht'⟩,hit⟩ := (clubTestIdeal.positive_iff_hits hc (tailRow_mono C)).mp ht E hE
  obtain ⟨a,ha⟩ := (cof δ hδ).1
  obtain ⟨i,hi,_,l⟩ := (cof δ hδ).2 a ha
  exact avoid δ hδ hit ⟨i,l,ht',hi⟩

end tailGuessIdeal
end InfinitaryCombinatorics
