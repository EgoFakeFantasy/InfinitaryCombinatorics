import Formalizations.MeetingMAD.GrammarHull
import InfinitaryCombinatorics.Filters.Summable

namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal

/-- A genuine structural boundary of the square/hull transfer class:
no tall P-ideal containing the finite sets is Katětov-below the square.
The proof uses actual internal directedness, finite-fiber pruning, and
tallness, not a named source-specific nonreduction. -/
theorem no_tall_pIdeal_below_square (J : SetIdeal ℕ)
    (fin : ∀ U : Set ℕ, U.Finite → J.Small (· ∈ U))
    (tall : Tall J) (pideal : PIdeal J) : ¬Katetov J squareIdeal := by
  rintro ⟨f,hf⟩
  have hsmall (x : ℕ) : squareIdeal.Small (fun p => f p ∈ ({x} : Set ℕ)) :=
    hf _ (fin _ (finite_singleton _))
  obtain ⟨R,_,hR,hfin⟩ := square_map_finite_fibers f univ squareIdeal_proper hsmall
  let F : Set (Set ℕ) := {U | J.Small (· ∈ U)}
  let G := (fun U : Set ℕ => squarePull R f U) '' F
  have hGsmall : ∀ A ∈ G, squareIdeal.Small (· ∈ A) := by
    rintro _ ⟨U,hU,rfl⟩
    exact squareIdeal.subset_small (hf U hU) (fun p hp => hp.2)
  have hG : ActualDirected G := by
    intro a ha
    choose u hu he using ha
    obtain ⟨W,hW,hup⟩ := pideal u hu
    refine ⟨squarePull R f W,⟨W,hW,rfl⟩,fun n => ?_⟩
    rw [← he n]
    exact (hfin (u n \ W) (hup n)).subset (fun p hp =>
      ⟨hp.1.1,hp.1.2,fun h => hp.2 ⟨hp.1.1,h⟩⟩)
  obtain ⟨T,hT,hpos,horth⟩ := actual_square_robust_escape R hR G hG hGsmall
  have hinf : (f '' T).Infinite := by
    intro h
    apply hpos
    exact square_finite_small _ ((hfin (f '' T) h).subset (fun p hp => ⟨hT hp,p,hp,rfl⟩))
  obtain ⟨U,hU,hUinf,hUs⟩ := tall (f '' T) hinf
  have hhit := horth (squarePull R f U) ⟨U,hUs,rfl⟩
  apply hUinf
  apply (hhit.image f).subset
  intro x hx
  obtain ⟨p,hp,heq⟩ := hU hx
  exact ⟨p,⟨hp,hT hp,by change f p ∈ U; rwa [heq]⟩,heq⟩

theorem no_tall_pIdeal_actual_square_hull (J : SetIdeal ℕ)
    (fin : ∀ U : Set ℕ, U.Finite → J.Small (· ∈ U))
    (tall : Tall J) (pideal : PIdeal J) : ¬∃ H : SetIdeal ℕ, SquareHullWitness J H :=
  fun h => no_tall_pIdeal_below_square J fin tall pideal ((katetov_square_iff_actual_hull J fin).2 h)

end Formalizations.MeetingMAD