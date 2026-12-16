import InfinitaryCombinatorics.PCF.ClubStabilize

/-!
# Scoring one more actual product retains the full club-survival property
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem ClubPressure.score (v : ClubPressure E P) (h : ClubReading b)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ (s : Point δ → Cardinal.{u}) (Q : Point δ → Set (Ideal (Point δ))),
      ClubReading s ∧ ClubPressure E Q ∧ (∀ i, Q i ⊆ P i) ∧
      ∀ i U, U ∈ Q i → HasTrueCofinality (frame b U) (length (s i)) := by
  obtain ⟨f,hf⟩ := v.peaks h
  obtain ⟨D,_,hs⟩ := hf.stable v hd hu
  let Q (i : Point δ) := {U ∈ clubWindow P D i |
    HasTrueCofinality (frame b U) (length (f D i))}
  have hv (i) (U) (hm : U ∈ Q i) := v.cut i U hm.1.1
  refine ⟨f D,Q,hf.valid D,⟨hv,?_,?_⟩,fun _ _ hm => hm.1.1,fun _ _ hm => hm.2⟩
  · intro i U hc
    exact ⟨v.window (hc.enlarge fun _ hh => hh.1),
      h.closed hc (fun _ hh => (hv _ _ hh).ultra) fun _ hh => hh.2⟩
  intro T ht
  refine stationary_mono ?_ (hs T ht)
  rintro i ⟨hi,he⟩
  obtain ⟨U,hm,hw⟩ := (hf.greatest _ i hi).1
  rw [he] at hw
  exact ⟨U,⟨clubWindow_mono inter_subset_left hm,hw⟩,
    U.eventually_mono hm.2 fun _ h' => h'.2⟩

end InfinitaryCombinatorics.PCF
