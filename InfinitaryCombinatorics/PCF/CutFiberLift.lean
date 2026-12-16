import InfinitaryCombinatorics.PCF.CutFiberLaw

/-!
# Lifting any prescribed original club law without changing it
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

/-- The index consists of a cut and a genuine inner law, not merely a cut.
There is no assertion that every preassigned pair law disintegrates. -/
theorem ClubReservoir.lift_source (w : ClubReservoir E P) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hv : V.IsUltrafilterDual)
    (he : ((pointNS hd hu).localize E).Le V) :
    ∃ K : Ideal (CutFiber P), K.IsUltrafilterDual ∧ (cutFiberIdeal P hd hu).Le K ∧
      (pressureIdeal P hd hu).Le (K.pushforward CutFiber.site) ∧
      K.fubini CutFiber.law = V := by
  rw [← w.law hd hu] at he
  obtain ⟨K,hK,h,hv'⟩ := sumDemand.lift (fun x => (x.cut w.toClubPressure).ultra) hv he
  exact ⟨K,hK,h,cutFiberIdeal.site P hd hu ▸ Ideal.pushforward_mono h CutFiber.site,hv'⟩

end InfinitaryCombinatorics.PCF
