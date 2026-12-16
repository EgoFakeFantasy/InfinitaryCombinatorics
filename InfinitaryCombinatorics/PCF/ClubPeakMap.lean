import InfinitaryCombinatorics.PCF.ClubPressure

/-!
# Scores are regular, progressive, and monotone on nonempty restrictions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

structure ClubPeakMap (P : Point δ → Set (Ideal (Point δ))) (b : Point δ → Cardinal.{u})
    (f : Set (Point δ) → Point δ → Cardinal.{u}) : Prop where
  valid : ∀ D, ClubReading (f D)
  greatest : ∀ D i, i ∈ clubSites P D → IsGreatest (ClubScores b (clubWindow P D i)) (f D i)

variable {f : Set (Point δ) → Point δ → Cardinal.{u}}

theorem ClubPeakMap.mono (w : ClubPeakMap P b f) (h : T ⊆ D) (ht : i ∈ clubSites P T) :
    f T i ≤ f D i := by
  obtain ⟨U,hU,hτ⟩ := (w.greatest T i ht).1
  have hm := clubWindow_mono h hU
  exact (w.greatest D i ⟨U,hm⟩).2 ⟨U,hm,hτ⟩

theorem ClubReading.high (h : ClubReading b) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame b U) (length τ)) : #(Point δ) < τ := by
  obtain ⟨B,hB⟩ := jech_9_5 h.regular h.prog
  have hh := (hB.readout_iff h.regular h.prog h.prog hu.1 id).mp ht
  by_contra hn
  exact hu.1.not_eventually_of_forall_not
    (fun j hj => hn ((h.prog j).trans_le ((hB.generates _).le h.regular hj))) hh.1

theorem ClubPressure.peaks (v : ClubPressure E P) (h : ClubReading b) :
    ∃ f, ClubPeakMap P b f := by
  classical
  have aux (D : Set (Point δ)) (i : Point δ) : ∃ τ : Cardinal.{u},
      τ.IsRegular ∧ #(Point δ) < τ ∧
      (i ∈ clubSites P D → IsGreatest (ClubScores b (clubWindow P D i)) τ) := by
    by_cases hi : i ∈ clubSites P D
    · obtain ⟨τ,hm⟩ := v.top h hi
      obtain ⟨U,hU,ht⟩ := hm.1
      have hu := (v.cut _ _ hU.1).ultra
      exact ⟨τ,true_length_regular h.regular hu.1 ht,h.high hu ht,fun _ => hm⟩
    exact ⟨b i,h.regular i,h.prog i,fun h' => (hi h').elim⟩
  choose f hr hp hf using aux
  exact ⟨f,fun D => ⟨hr D,hp D⟩,hf⟩

end InfinitaryCombinatorics.PCF
