import InfinitaryCombinatorics.Principles.StationaryRefinement
import InfinitaryCombinatorics.Principles.PartitionedSuccessorGuessing

/-!
# One successor-guessing sequence on overlapping stationary domains

The prescribed domains need only be stationary in the cofinality
band. First refine them disjointly, then choose the enumerations.
Every domain retains a full ambient family of disjoint guessing cells.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal
universe u
variable {κ τ : Cardinal.{u}} {ι : Type u}

/-- This works at τ = κ⁺, including for κ many prescribed domains. -/
theorem shelah_overlapping_successor_guessing (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (ht : τ.IsRegular) (gap : κ < τ) (few : #ι < τ) {S : ι → Set (Point τ)}
    (hs : ∀ i, Stationary (S i))
    (band : ∀ i, S i ⊆ CofinalityPoints (Point τ) κ) :
    ∃ (f : Point τ → Point κ → Point τ) (p : ι × Point τ → Set (Point τ)),
      (∀ δ ∈ CofinalityPoints (Point τ) κ, ClubEnumeration δ (f δ)) ∧
      (∀ i, GuessesSuccessors (S i) f) ∧ (∀ r, p r ⊆ S r.1) ∧
      Pairwise (fun r t => Disjoint (p r) (p t)) ∧ ∀ r, GuessesSuccessors (p r) f := by
  classical
  have : Nonempty (Point τ) := point_nonempty ht
  obtain ⟨p,sub,apart,stat⟩ := Stationary.disjoint_refinement ht (hu.trans gap) gap few hs
    (fun i _ h => (band i h).2.le)
  choose g guess using fun r => shelah_weak_club_guessing hk hu ht gap (stat r)
    ((sub r).trans (band r.1))
  choose! base ok using fun δ (hδ : δ ∈ CofinalityPoints (Point τ) κ) =>
    ClubEnumeration.of_cofinality hu.le hδ
  let f (δ : Point τ) := if h : ∃ r, δ ∈ p r then g h.choose δ else base δ
  have eq (r) (δ) (hδ : δ ∈ p r) : f δ = g r δ := by
    have h : ∃ r, δ ∈ p r := ⟨r,hδ⟩
    have same : h.choose = r := by
      by_contra ne
      exact disjoint_left.mp (apart ne) h.choose_spec hδ
    simp only [f,dite_eq_left h,same]
  have rows (δ) (hδ : δ ∈ CofinalityPoints (Point τ) κ) : ClubEnumeration δ (f δ) := by
    by_cases h : ∃ r, δ ∈ p r
    · obtain ⟨r,hr⟩ := h
      rw [eq r δ hr]
      exact (guess r).rows δ hr
    rw [show f δ = base δ from dite_eq_right h]
    exact ok δ hδ
  have cells (r) : GuessesSuccessors (p r) f := by
    refine ⟨fun δ hδ => rows _ (band r.1 (sub r hδ)),fun E hE => ?_⟩
    apply ((guess r).guesses E hE).mono
    rintro δ ⟨hδ,hit⟩
    exact ⟨hδ,by rwa [eq r δ hδ]⟩
  refine ⟨f,p,rows,?_,sub,apart,cells⟩
  intro i
  refine ⟨fun δ hδ => rows _ (band i hδ),fun E hE => ?_⟩
  let a := Classical.choice (point_nonempty ht)
  exact ((cells (i,a)).guesses E hE).mono fun _ h => ⟨sub _ h.1,h.2⟩

end InfinitaryCombinatorics
