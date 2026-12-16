import InfinitaryCombinatorics.PCF.TerminalSquareLocal

/-!
# Stationarily many actual high laws can be placed at countable cofinality
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

theorem stationary_countable_square (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hC : IsClub C) (hs : PcfProject.Stationary {i | SquareTall k C i}) :
    PcfProject.Stationary {i | SquareTall k C i ∧ Order.cof (Iio i) = ℵ₀} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  intro A hA
  have hE := hA.inter hcf (strictLimitPoints_isClub hcf hC.isCofinal)
  obtain ⟨i,hi,ha⟩ := hs _ (strictLimitPoints_isClub hcf hE.isCofinal)
  rcases (aleph0_le_cof_initial ha).eq_or_lt with heq|hgt
  · exact ⟨i,⟨hi,heq.symm⟩,(strictLimitPoints_subset_of_dirSupClosed hE.dirSupClosed ha).1⟩
  obtain ⟨D,hD,hh⟩ := SquareTall.local_club hi hu hk hg hc hgt
  obtain ⟨j,hj,hD',hE'⟩ := countable_stations_reflect hgt _
    (hD.inter hgt.ne' (initial_club_at_accumulation hE ha))
  exact ⟨j.val,⟨hh _ hD' hE'.2,hj⟩,hE'.1⟩

theorem SquareTall.monotone (h : SquareTall k C i) (hs : C ⊆ E) : SquareTall k E i := by
  obtain ⟨τ,hτ,hU⟩ := h
  exact ⟨τ,hτ,hU.mono hs⟩

end InfinitaryCombinatorics.PCF
