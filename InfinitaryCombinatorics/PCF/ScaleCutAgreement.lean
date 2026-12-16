import InfinitaryCombinatorics.PCF.SplitExactLanding

/-!
# Agreement of actual scale cuts on a club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

/-- Agreement simultaneously for every ordinal candidate. The club
depends on both fixed scales, but not on the endpoint. -/
theorem RowScale.club_cut_iff {L : Ideal X} {v u : Point τ → Section b}
    (p : RowScale L v) (p' : RowScale L u) (ht : τ.IsRegular) (hu : ℵ₀ < τ) :
    ∃ D : Set (Point τ), IsClub D ∧ ∀ α ∈ D, ∀ d,
      ScaleCut L v α d ↔ ScaleCut L u α d := by
  classical
  choose l hl using fun x => p'.cofinal (v x)
  choose r hr using fun x => p.cofinal (u x)
  obtain ⟨D,hD,hc⟩ := club_closed_below ht hu (fun x => max (l x) (r x))
  refine ⟨D,hD,?_⟩
  intro α hα d
  have h : Interleaved L (fun x : Iio α => ordinalRows v x.val)
      (fun y : Iio α => ordinalRows u y.val) := by
    refine ⟨fun x => ⟨⟨l x.val,(max_lt_iff.mp (hc _ hα _ x.property)).1⟩,?_⟩,
      fun y => ⟨⟨r y.val,(max_lt_iff.mp (hc _ hα _ y.property)).2⟩,?_⟩⟩
    · exact L.eventually_mono (hl x.val) fun _ z => Ordinal.ToType.mk.symm.strictMono z
    exact L.eventually_mono (hr y.val) fun _ z => Ordinal.ToType.mk.symm.strictMono z
  exact ⟨fun hv => (ExactUpper.iff_interleaved hv).mpr ⟨h.2,h.1⟩,
    fun hu => (ExactUpper.iff_interleaved hu).mpr h⟩

end InfinitaryCombinatorics.PCF
