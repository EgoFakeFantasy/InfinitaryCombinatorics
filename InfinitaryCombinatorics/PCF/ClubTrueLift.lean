import InfinitaryCombinatorics.PCF.ClubStressUnion

/-!
# Transfer true cofinalities through an explicit sum with an almost-everywhere inner profile
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubReading.sum (h : ClubReading k) (hb : ClubReading b)
    (hu : U.IsUltrafilterDual) {Y : Point δ → Ideal (Point δ)}
    (hy : ∀ i, (Y i).IsUltrafilterDual)
    (he : U.Eventually fun i => HasTrueCofinality (frame k (Y i)) (length (b i)))
    (ht : HasTrueCofinality (frame b U) (length τ)) :
    HasTrueCofinality (frame k (U.fubini Y)) (length τ) := by
  choose z hz h' using fun i => h.realize (hy i)
  have hh : U.Eventually fun i => b i = z i :=
    U.eventually_mono he fun i hi => unique_tcf _ hi (h' i)
  exact fubini_tcf h.regular h.prog Y hy h' hu
    (tcf_of_eventual_eq hb.regular hz hu.1 (true_length_regular hb.regular hu.1 ht) hh ht)

/-- Each finite-stage solution extends any prescribed club and sees
the prescribed stationary source. The incoming ultrafilter need not
be normal. -/
theorem ClubPressure.lift (v : ClubPressure E P) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hU : U.IsUltrafilterDual) (hle : (pressureIdeal P hd hu).Le U) (hD : IsClub D) :
    ∃ Y : Point δ → Ideal (Point δ), (∀ i, (Y i).IsUltrafilterDual) ∧
      U.Eventually (fun i => Y i ∈ P i) ∧ (U.fubini Y).Eventually (E ∩ D : Set _) := by
  classical
  have aux (i : Point δ) : ∃ V : Ideal (Point δ), V.IsUltrafilterDual ∧
      (i ∈ clubStress P D → V ∈ clubWindow P D i) := by
    by_cases hi : i ∈ clubStress P D
    · obtain ⟨V,hV⟩ := hi.2
      exact ⟨V,(v.cut _ _ hV.1).ultra,fun _ => hV⟩
    exact ⟨U,hU,fun hh => (hi hh).elim⟩
  choose Y hY h' using aux
  have hs : U.Eventually (clubStress P D) := hle _ (pressureIdeal.stress P hd hu hD)
  refine ⟨Y,hY,U.eventually_mono hs (fun i hi => (h' i hi).1),?_⟩
  apply (Ideal.fubini_eventually_iff U Y _).mpr
  apply U.eventually_mono hs
  intro i hi
  have hl := h' i hi
  exact (Y i).eventually_mono ((Y i).eventually_and (v.cut _ _ hl.1).sites hl.2)
    fun _ hx => ⟨hx.1.1,hx.2⟩

end InfinitaryCombinatorics.PCF
