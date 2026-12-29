import InfinitaryCombinatorics.Principles.CofinalitySplitting
import InfinitaryCombinatorics.Principles.TailGuessingIdeal
import InfinitaryCombinatorics.Filters.DisjointPositive

/-!
# One club sequence guessing on every stationary cell

The partition and the club sequence are chosen before the target clubs.
On each cell the same rows guess any family of fewer than cf(X) club
targets simultaneously. Intersections of distinct rows have size below
the specified order type's cardinal, hence are finite for ω-ladders.
-/
namespace InfinitaryCombinatorics
open Set Cardinal SetIdeal PCF Ordinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ τ : Cardinal.{u}}
  {S : Set X} {p C : X → Set X}

structure PartitionedClubGuessing (S : Set X) (κ : Cardinal.{u}) (p C : X → Set X) : Prop where
  partition : StationaryPartition S p
  rows : ∀ δ ∈ S, ClubBelow (C δ) δ ∧ typeLT (C δ) = κ.ord
  guesses : ∀ i E, IsClub E → Stationary {δ ∈ p i | C δ ⊆ E}

omit [WellFoundedLT X] in
theorem StationaryPartition.cell_subset (hp : StationaryPartition S p) (i : X) :
    p i ⊆ S := by
  rw [← hp.2.2]
  exact subset_iUnion p i

theorem StationaryPartition.combine_guesses [Nonempty X] (hp : StationaryPartition S p)
    (hg : ∀ i, ClubGuessingOn (p i) κ) : ∃ C, PartitionedClubGuessing S κ p C := by
  classical
  choose F rows hit using hg
  have belongs (δ) (hδ : δ ∈ S) : ∃ i, δ ∈ p i := mem_iUnion.mp (hp.2.2.symm ▸ hδ)
  choose! colour hc using belongs
  let C (δ) := F (colour δ) δ
  refine ⟨C,hp,fun δ hδ => rows (colour δ) δ (hc δ hδ),?_⟩
  intro i E hE
  apply (hit i E hE).mono
  rintro δ ⟨hδ,sub⟩
  have he : colour δ = i := by
    by_contra ne
    exact disjoint_left.mp (hp.2.1 ne) (hc δ (hp.cell_subset i hδ)) hδ
  exact ⟨hδ,by simpa only [C,he] using sub⟩

/-- The cofinality gap is used for full guessing, not for the splitting step. -/
theorem shelah_partitioned_club_guessing (hk : κ.IsRegular) (ht : τ.IsRegular)
    (hgap : Order.succ κ < τ) {S : Set (Point τ)} (hs : Stationary S)
    (hS : S ⊆ CofinalityPoints (Point τ) κ) :
    ∃ p C, PartitionedClubGuessing S κ p C := by
  have : Nonempty (Point τ) := point_nonempty ht
  obtain ⟨p,hp⟩ := Stationary.split_bounded_cofinality hk.aleph0_le ht
    ((Order.lt_succ _).trans hgap) hs (fun _ h => (hS h).2.le)
  exact ⟨p,hp.combine_guesses fun i =>
    shelah_club_guessing hk ht hgap (hp.1 i) ((hp.cell_subset i).trans hS)⟩

/-- The smaller index cuts out a bounded initial part of the later row. -/
theorem ClubBelow.inter_small {a b : X} {A B : Set X} (ha : ClubBelow A a)
    (hb : ClubBelow B b) (ht : typeLT B = κ.ord) (l : a < b) :
    #(A ∩ B : Set X) < κ := by
  obtain ⟨y,hy,hya,_⟩ := hb.2.1.2 _ l
  let i : B := ⟨y,hy⟩
  let f : ↥(A ∩ B : Set X) → Iio i := fun x =>
    ⟨⟨x.val,x.property.2⟩,lt_trans (ha.1 x.property.1) hya⟩
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (congrArg (fun z : Iio i => z.val.val) e)
  have small : #(Iio i) < κ := lt_ord.mp ((typein_lt_type LT.lt i).trans_eq ht)
  exact (mk_le_of_injective inj).trans_lt small

namespace PartitionedClubGuessing
variable (h : PartitionedClubGuessing S κ p C)
include h

theorem intersections :
    S.Pairwise (fun a b => #(C a ∩ C b : Set X) < κ) := by
  intro a ha b hb ne
  rcases lt_or_gt_of_ne ne with l|l
  · exact (h.rows a ha).1.inter_small (h.rows b hb).1 (h.rows b hb).2 l
  rw [inter_comm]
  exact (h.rows b hb).1.inter_small (h.rows a ha).1 (h.rows a ha).2 l

theorem simultaneous (hc : Order.cof X ≠ ℵ₀) {I : Type u} (hi : #I < Order.cof X)
    (E : I → Set X) (hE : ∀ j, IsClub (E j)) (i : X) :
    Stationary {δ ∈ p i | ∀ j, C δ ⊆ E j} := by
  apply (h.guesses i _ (IsClub.iInter hc (Cardinal.lift_lt.mpr hi) hE)).mono
  exact fun _ hδ => ⟨hδ.1,fun j => hδ.2.trans (iInter_subset E j)⟩

theorem cofinal (δ) (hδ : δ ∈ S) : δ ∈ PcfProject.StrictLimitPoints (C δ) :=
  (h.rows δ hδ).1.2.1

theorem positive_full (hc : Order.cof X ≠ ℵ₀) (i : X) :
    Positive (clubGuessIdeal hc S C) (p i) := by
  apply (clubGuessIdeal.positive_iff_stationary hc h.cofinal).mpr
  intro E hE
  exact (h.guesses i E hE).mono (fun _ e => ⟨⟨h.partition.cell_subset i e.1,e.1⟩,e.2⟩)

theorem positive_tail (hc : Order.cof X ≠ ℵ₀) (i : X) :
    Positive (tailGuessIdeal hc S C) (p i) :=
  fun sm => h.positive_full hc i (tailGuessIdeal.small_full hc h.cofinal sm)

/-- Both quotients have the maximum possible cardinality. -/
theorem quotient_card (hc : Order.cof X ≠ ℵ₀) :
    #(Filter.Germ (dual (clubGuessIdeal hc S C)) Prop) = 2 ^ #X ∧
    #(Filter.Germ (dual (tailGuessIdeal hc S C)) Prop) = 2 ^ #X :=
  ⟨quotient_card_of_disjoint (h.positive_full hc) h.partition.2.1,
    quotient_card_of_disjoint (h.positive_tail hc) h.partition.2.1⟩

theorem not_saturated (hc : Order.cof X ≠ ℵ₀) :
    ¬ Saturated (clubGuessIdeal hc S C) #X ∧ ¬ Saturated (tailGuessIdeal hc S C) #X :=
  ⟨fun hsat => (lt_irrefl #X)
      (hsat p (antichainMod_of_disjoint (h.positive_full hc) h.partition.2.1)),
    fun hsat => (lt_irrefl #X)
      (hsat p (antichainMod_of_disjoint (h.positive_tail hc) h.partition.2.1))⟩

end PartitionedClubGuessing
end InfinitaryCombinatorics
