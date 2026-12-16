import InfinitaryCombinatorics.PCF.ClubTrueLift

/-!
# One marginal law per finite list of score equations and prescribed club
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

def ClubScoreTest (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (f : ℕ → Cardinal.{u}) (n : ℕ) (D : Set (Point δ)) :
    Set (Ideal (Point δ)) :=
  {V | V.IsUltrafilterDual ∧ V.Eventually (E ∩ D : Set _) ∧
    ∀ m < n, HasTrueCofinality (frame (horizontalRow k m) V) (length (f m))}

theorem ClubScoreTower.test (w : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hU : U.IsUltrafilterDual)
    (he : (pressureIdeal (W n) hd h.uncountable).Le U)
    (ht : ∀ m < n, HasTrueCofinality (frame (s m) U) (length (f m)))
    (hD : IsClub D) : (ClubScoreTest k E f n D).Nonempty := by
  obtain ⟨Y,hy,hl,hv⟩ := (w.pressure n).lift hd h.uncountable hU he hD
  refine ⟨_,hU.fubini Y hy,hv,fun m hm => ?_⟩
  exact (h.reading m).sum (w.scores m) hU hy
    (U.eventually_mono hl fun i hi => w.reads m i (Y i) (w.nested hm i hi)) (ht m hm)

theorem ClubScoreTest.mono (hle : m ≤ n) (h : D ⊆ T) :
    ClubScoreTest k E f n D ⊆ ClubScoreTest k E f m T := by
  rintro V ⟨hv,he,ht⟩
  exact ⟨hv,V.eventually_mono he fun _ hi => ⟨hi.1,h hi.2⟩,fun _ hn => ht _ (hn.trans_le hle)⟩

end InfinitaryCombinatorics.PCF
