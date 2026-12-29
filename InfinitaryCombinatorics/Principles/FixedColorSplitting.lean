import InfinitaryCombinatorics.Principles.IdealRowSplitting
import InfinitaryCombinatorics.Principles.ColoredGuessIdeal
import InfinitaryCombinatorics.Principles.PartitionedColors

/-!
# Splitting a fixed colored guessing sequence

All cells use the same enumerations and the same coloring of positions.
Positivity is measured in the original colored guessing ideal, including
when the partition is made inside a smaller positive set of rows.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal
universe u
variable {X K I : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder K] [SuccOrder K]

/-- The row coloring in the cell interface is globally constant. -/
structure FixedColorPartition (hc : Order.cof X ≠ ℵ₀) (S T : Set X)
    (p : X → Set X) (f : X → K → X) (c : K → I) : Prop where
  partition : StationaryPartition T p
  positive : PositivePartition (coloredGuessIdeal hc S f c) T p
  cells : ColoredSuccessorCells p f (fun _ => c)
  successes : ∀ E, IsClub E → ∀ i,
    Positive (coloredGuessIdeal hc S f c) {δ ∈ p i | ColoredSuccessorHits (f δ) c E}

namespace coloredGuessIdeal
variable [Nonempty I]

theorem of_positive_partition (hc : Order.cof X ≠ ℵ₀)
    {S T : Set X} {p : X → Set X} {f : X → K → X} {c : K → I}
    (rows : ∀ δ ∈ S, ClubEnumeration δ (f δ)) (sub : T ⊆ S)
    (hp : PositivePartition (coloredGuessIdeal hc S f c) T p) :
    FixedColorPartition hc S T p f c := by
  have hits (E : Set X) (hE : IsClub E) (i : X) :
      Stationary {δ ∈ p i | ColoredSuccessorHits (f δ) c E} :=
    ((positive_iff_stationary hc (c := c) rows).mp (hp.1 i) E hE).mono fun _ h => ⟨h.1.2,h.2⟩
  have part : StationaryPartition T p :=
    ⟨fun i => (hits Set.univ IsClub.univ i).mono fun _ h => h.1,hp.2⟩
  have guess (i : X) : GuessesSuccessors (p i) f := by
    refine ⟨fun δ hδ => rows δ (sub (part.cell_subset i hδ)),fun E hE => ?_⟩
    apply (hits E hE i).mono
    intro δ hδ
    exact ⟨hδ.1,(hδ.2 (Classical.choice ‹Nonempty I›)).mono fun _ m => m.1⟩
  refine ⟨part,hp,⟨guess,fun _ => ⟨c,fun _ _ => rfl⟩,hits⟩,?_⟩
  intro E hE i small
  exact positive_successes hc (hp.1 i) hE
    ((coloredGuessIdeal hc S f c).subset_small small fun _ m => ⟨m.1.2,m.2⟩)

variable {τ : Cardinal.{u}} [WellFoundedLT K]
  {S T : Set (Point τ)} {f : Point τ → K → Point τ} {c : K → I}

theorem normal_bounded (hc : Order.cof (Point τ) ≠ ℵ₀)
    (ht : τ.IsRegular) (hk : Order.cof K ≠ ℵ₀)
    (rows : ∀ δ ∈ S, ClubEnumeration δ (f δ)) :
    SetIdeal.Normal (coloredGuessIdeal hc S f c) ∧
      ∀ a : Point τ, (coloredGuessIdeal hc S f c).Small (· ∈ Iic a) := by
  have small (x : Point τ) : #(Iic x) < Order.cof (Point τ) := by
    simpa using PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x
  have hn : SetIdeal.Normal (coloredGuessIdeal hc S f c) := normal hc (c := c) rows hk small
  have bounded (a : Point τ) : (coloredGuessIdeal hc S f c).Small (· ∈ Iic a) := by
    let : NoMaxOrder (Point τ) := Cardinal.noMaxOrder ht.aleph0_le
    obtain ⟨b,hb⟩ := exists_gt a
    apply clubTestIdeal.contains_nonstationary hc (T := Iic a)
      (coloredRow_mono f c) (closed_target (c := c) rows)
    exact ⟨Ici b,PcfProject.isClub_Ici b,fun δ hδ m => hb.not_ge ((show b ≤ δ from hδ).trans m)⟩
  exact ⟨hn,bounded⟩

/-- Split any positive subdomain using just one coordinate of the
original rows. The labels are fixed before the target club is given. -/
theorem split_fixed_colors (hc : Order.cof (Point τ) ≠ ℵ₀)
    (ht : τ.IsRegular) (hk : Order.cof K ≠ ℵ₀) (short : #K < τ)
    (rows : ∀ δ ∈ S, ClubEnumeration δ (f δ)) (sub : T ⊆ S)
    (pos : Positive (coloredGuessIdeal hc S f c) T) :
    ∃ (k : K) (label : Point τ → Point τ),
      FixedColorPartition hc S T (fun i => {δ ∈ T | label (f δ k) = i}) f c := by
  obtain ⟨hn,bounded⟩ := normal_bounded hc ht hk rows (c := c)
  have cross (δ : Point τ) (hδ : δ ∈ T) (a : Point τ) (ha : a < δ) :
      ∃ k, a ≤ f δ k ∧ f δ k < δ := by
    have row := rows δ (sub hδ)
    obtain ⟨k,high⟩ := row.above a ha
    exact ⟨k,high.le,row.below k⟩
  obtain ⟨k,_,label,_,_,hp⟩ := hn.split_short_rows ht bounded pos short f cross
  exact ⟨k,label,of_positive_partition hc rows sub hp⟩

/-- A single successful coloring on the original domain suffices. -/
theorem split_of_proper (hc : Order.cof (Point τ) ≠ ℵ₀)
    (ht : τ.IsRegular) (hk : Order.cof K ≠ ℵ₀) (short : #K < τ)
    (rows : ∀ δ ∈ S, ClubEnumeration δ (f δ))
    (proper : (coloredGuessIdeal hc S f c).IsProper) :
    ∃ (k : K) (label : Point τ → Point τ),
      FixedColorPartition hc S S (fun i => {δ ∈ S | label (f δ k) = i}) f c := by
  apply split_fixed_colors hc ht hk short rows Subset.rfl
  apply (positive_iff_stationary hc (c := c) rows).mpr
  simpa only [inter_self] using (proper_iff hc (c := c) rows).mp proper

end coloredGuessIdeal
end InfinitaryCombinatorics
