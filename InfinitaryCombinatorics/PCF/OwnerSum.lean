import InfinitaryCombinatorics.PCF.OwnerSpectrum

/-!
# Build a fresh sum on any selected family of owner labels
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R}

/-- Select the witnessing inner laws. This constructs a sum; it says
nothing about disintegrating an externally specified ultrafilter. -/
theorem ownerSpectrum.sum (hy : ∀ l, (y l).IsRegular) (hp : ∀ j, (p j).IsRegular)
    (hJ : J.IsProper) (ht : J.Eventually fun j => p j ∈ ownerSpectrum Z q y j) :
    ∃ D : Point δ → Ideal (Point δ), (∀ j, (D j).IsUltrafilterDual) ∧
      SplitLaw J D {j | p j ∈ ownerSpectrum Z q y j} q ∧ (J.fubini D).Eventually Z ∧
      ∀ τ : Cardinal.{u}, HasTrueCofinality (frame p J) (length τ) ↔
        HasTrueCofinality (frame y (J.fubini D)) (length τ) := by
  let M := {j | p j ∈ ownerSpectrum Z q y j}
  have hh (j : Point δ) : ∃ U : Ideal (Point δ), U.IsUltrafilterDual ∧
      (j ∈ M → U.Eventually (ownerPacket Z q j) ∧
        HasTrueCofinality (frame y U) (length (p j))) := by
    by_cases hj : j ∈ M
    · obtain ⟨U,hu,hs,hu'⟩ := ownerSpectrum.realize (show p j ∈ ownerSpectrum Z q y j from hj)
      exact ⟨U,hu,fun _ => ⟨hs,hu'⟩⟩
    exact ⟨_,Ideal.excludePoint_isUltrafilterDual j,fun h => (hj h).elim⟩
  choose D hD using hh
  have hw : SplitLaw J D M q := ⟨hJ,ht,fun j _ => (hD j).1.1,
    fun j hj => (D j).eventually_mono ((hD j).2 hj).1 fun _ hl => hl.2⟩
  obtain ⟨Φ,hΦ⟩ := hw.order hp hy fun j hj => ((hD j).2 hj).2
  exact ⟨D,fun j => (hD j).1,hw,J.eventually_mono ht (fun j hj =>
    (D j).eventually_mono ((hD j).2 hj).1 fun _ hl => hl.1),
    fun _ => hΦ.tcf hJ hw.proper_flat hp hy⟩

end InfinitaryCombinatorics.PCF
