import InfinitaryCombinatorics.Principles.ClubGapSelection
import InfinitaryCombinatorics.Principles.ClubSuccessors

/-!
# Shelah's weak club guessing at a direct successor

For regular uncountable κ and regular τ > κ, each stationary subset
of the points of cofinality κ in τ admits a single sequence of clubs
with stationarily many successful successor entries on stationarily
many rows, for every target club. In particular τ may be κ⁺.

For τ = κ⁺ this is Theorem 2.1 of Dániel Soukup and Lajos Soukup,
*Club guessing for dummies*, arXiv:1003.4670.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal
universe u
variable {X K : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder K] [WellFoundedLT K] {κ τ : Cardinal.{u}} {δ : X}

variable [SuccOrder K]

/-- Test the successor positions of a fixed enumeration. -/
def SuccessorHits (f : K → X) (E : Set X) : Prop :=
  Stationary {i | f (Order.succ i) ∈ E}

omit [LinearOrder X] [WellFoundedLT X] [WellFoundedLT K] in
theorem SuccessorHits.mono {f : K → X} {D E : Set X}
    (h : SuccessorHits f D) (le : D ⊆ E) : SuccessorHits f E :=
  Stationary.mono h (fun _ h => le h)

/-- Both occurrences of stationarity concern the same enumerations. -/
structure GuessesSuccessors (S : Set X) (f : X → K → X) : Prop where
  rows : ∀ δ ∈ S, ClubEnumeration δ (f δ)
  guesses : ∀ E, IsClub E → Stationary {δ ∈ S | SuccessorHits (f δ) E}

namespace GuessesSuccessors
variable {S : Set X} {f : X → K → X}

omit [WellFoundedLT K] in
/-- Fewer than cf(X) targets are met at the same stationary set of
successor indices on each of the successful rows. -/
theorem simultaneous (guess : GuessesSuccessors S f) (hc : Order.cof X ≠ ℵ₀)
    {I : Type u} (small : #I < Order.cof X) (E : I → Set X) (hE : ∀ i, IsClub (E i)) :
    Stationary {δ ∈ S | Stationary {j | ∀ i, f δ (Order.succ j) ∈ E i}} := by
  apply (guess.guesses _ (IsClub.iInter hc (Cardinal.lift_lt.mpr small) hE)).mono
  exact fun _ hδ => ⟨hδ.1,Stationary.mono hδ.2 (fun _ h => mem_iInter.mp h)⟩

omit [WellFoundedLT K] in
theorem of_hits [NoMaxOrder K] (hc : Order.cof X ≠ ℵ₀)
    (hf : ∀ δ ∈ S, ClubEnumeration δ (f δ))
    (hit : ∀ E, IsClub E → ∃ δ ∈ S, SuccessorHits (f δ) E) :
    GuessesSuccessors S f := by
  refine ⟨hf,fun E hE D hD => ?_⟩
  obtain ⟨δ,hδ,h⟩ := hit _ (hE.inter hc hD)
  exact ⟨δ,⟨hδ,h.mono inter_subset_left⟩,
    PcfProject.strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed
      ((hf δ hδ).successor_hit_limit (h.mono inter_subset_right))⟩

end GuessesSuccessors

/-- Shelah's successor-hit conclusion, uniformly for κ < τ regular. -/
theorem shelah_weak_club_guessing (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (ht : τ.IsRegular) (lt : κ < τ) {S : Set (Point τ)}
    (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) κ) :
    ∃ f : Point τ → Point κ → Point τ, GuessesSuccessors S f := by
  classical
  have : Nonempty (Point τ) := point_nonempty ht
  have : NoMaxOrder (Point κ) := Cardinal.noMaxOrder hk.aleph0_le
  have ck : Order.cof (Point κ) = κ := (cof_toType _).trans hk.cof_ord
  have ct : Order.cof (Point τ) = τ := (cof_toType _).trans ht.cof_ord
  have hx := (hu.trans lt).trans_eq ct.symm
  obtain ⟨g,hg,hits⟩ := WeakClubGuessing.open_gaps hk hu ht lt hs hS
  obtain ⟨p,hp,chosen⟩ :=
    WeakClubGuessing.stationary_choices (hu.trans_eq ck.symm) hx hg hits
  choose! f hf eq using fun δ (hδ : δ ∈ S) =>
    (hg δ hδ).replace_successors (hp δ hδ)
  refine ⟨f,GuessesSuccessors.of_hits hx.ne' hf ?_⟩
  intro E hE
  obtain ⟨δ,hδ,hit⟩ := chosen E hE
  exact ⟨δ,hδ,hit.mono fun i hi => by
    change f δ (Order.succ i) ∈ E
    rwa [eq δ hδ i]⟩

/-- The direct successor needs no gap above κ⁺. -/
theorem weak_club_guessing_succ (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {S : Set (Point (Order.succ κ))} (hs : Stationary S)
    (hS : S ⊆ CofinalityPoints (Point (Order.succ κ)) κ) :
    ∃ f : Point (Order.succ κ) → Point κ → Point (Order.succ κ), GuessesSuccessors S f :=
  shelah_weak_club_guessing hk hu (isRegular_succ hu.le) (Order.lt_succ κ) hs hS

end InfinitaryCombinatorics
