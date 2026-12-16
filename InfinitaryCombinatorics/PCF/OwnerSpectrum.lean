import InfinitaryCombinatorics.PCF.ProfileAllLanding

/-!
# PCF on each actual retained leaf cell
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

def ownerPacket (Z : Set (Point δ)) (q : Point δ → Point δ) (j : Point δ) : Set (Point δ) :=
  {l ∈ Z | q l = j}

/-- All labels on the cell, including principal ultrafilter values.
No specific choice of the original inner law is imposed. -/
def ownerSpectrum (Z : Set (Point δ)) (q : Point δ → Point δ)
    (y : Point δ → Cardinal.{u}) (j : Point δ) : Set Cardinal.{u} :=
  {τ | OnSupport y (ownerPacket Z q j) τ}

theorem ownerSpectrum.regular (hy : ∀ l, (y l).IsRegular)
    (hz : τ ∈ ownerSpectrum Z q y j) : τ.IsRegular := by
  obtain ⟨U,hu,_,ht⟩ := hz
  exact true_length_regular hy hu.1 ht

theorem ownerSpectrum.realize (hz : τ ∈ ownerSpectrum Z q y j) :
    ∃ U : Ideal (Point δ), U.IsUltrafilterDual ∧ U.Eventually (ownerPacket Z q j) ∧
      HasTrueCofinality (frame y U) (length τ) := by
  obtain ⟨U,hu,hs,ht⟩ := hz
  exact ⟨U,hu,Classical.byContradiction fun h => hs ((hu.small_iff_not_eventually _).mpr h),ht⟩

theorem ownerSpectrum.leaf (hy : ∀ l, (y l).IsRegular)
    (hz : j ∈ Z) : y j ∈ ownerSpectrum Z q y (q j) := by
  have he : (Ideal.excludePoint j).Eventually (ownerPacket Z q (q j)) :=
    (Ideal.excludePoint_eventually_iff _ _).mpr ⟨hz,rfl⟩
  exact ⟨_,Ideal.excludePoint_isUltrafilterDual j,
    fun hh => ((Ideal.excludePoint_isUltrafilterDual j).small_iff_not_eventually _).mp hh he,
    principal_tcf _ hy _⟩

theorem ownerSpectrum.congr (hy : ∀ l, (y l).IsRegular) (hy' : ∀ l, (y' l).IsRegular)
    (he : ∀ l, q l = j → y l = y' l) (hz : τ ∈ ownerSpectrum Z q y j) :
    τ ∈ ownerSpectrum Z q y' j := by
  obtain ⟨U,hu,hs,ht⟩ := ownerSpectrum.realize hz
  exact ⟨U,hu,fun hh => (hu.small_iff_not_eventually _).mp hh hs,
    tcf_of_eventual_eq hy hy' hu.1 (true_length_regular hy hu.1 ht)
      (U.eventually_mono hs fun l hl => he l hl.2) ht⟩

end InfinitaryCombinatorics.PCF
