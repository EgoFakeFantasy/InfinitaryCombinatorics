import InfinitaryCombinatorics.Principles.DiamondClubGuessing

/-!
# The exact saturation threshold for the two guessing ideals

The tags of the joint sequence yield a powerset-sized family of
positive sets with bounded pairwise intersections. The same family
works for both ideals even after restricting to just one cell.
-/
namespace InfinitaryCombinatorics
open Set Cardinal SetIdeal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] [NoMaxOrder X]
  {S T : Set X} {κ : Cardinal.{u}} {p C d : X → Set X}

omit [WellFoundedLT X] [NoMaxOrder X] in
theorem SetIdeal.saturated_iff_of_positive_guesses (J : SetIdeal X)
    (bounded : ∀ y : X, J.Small (· ∈ Iic y))
    (pos : ∀ A : Set X, Positive J {δ ∈ S | d δ = A ∩ Iio δ}) (μ : Cardinal.{u}) :
    Saturated J μ ↔ 2 ^ #X < μ := by
  constructor
  · intro sat
    let f (A : Set X) := {δ ∈ S | d δ = A ∩ Iio δ}
    refine mk_set.symm.trans_lt (sat f ⟨pos,?_⟩)
    intro A B ne
    obtain ⟨y,hy⟩ := guess_overlap_bounded ne d
    exact J.subset_small (bounded y) (fun δ h => hy δ h.1.2 h.2.2)
  exact fun lt => (saturated_succ_power J).mono (Order.succ_le_iff.mpr lt)

theorem DiamondClubGuessing.saturation_iff (h : DiamondClubGuessing S κ p C d)
    (hc : Order.cof X ≠ ℵ₀) (ht : T ⊆ S) (i : X) (hi : p i ⊆ T) (μ : Cardinal.{u}) :
    (Saturated (clubGuessIdeal hc T C) μ ↔ 2 ^ #X < μ) ∧
    (Saturated (tailGuessIdeal hc T C) μ ↔ 2 ^ #X < μ) := by
  have cof := fun δ (e : δ ∈ T) => h.toPartitionedClubGuessing.cofinal δ (ht e)
  have bounded (y) : (tailGuessIdeal hc T C).Small (· ∈ Iic y) := by
    apply tailGuessIdeal.contains_nonstationary hc cof
    obtain ⟨z,hz⟩ := exists_gt y
    exact ⟨Ici z,PcfProject.isClub_Ici _,fun _ a b => hz.not_ge (a.trans b)⟩
  have pos (A : Set X) : Positive (clubGuessIdeal hc T C) {δ ∈ p i | d δ = A ∩ Iio δ} := by
    apply (clubGuessIdeal.positive_iff_hits hc).mpr
    intro E hE
    obtain ⟨δ,⟨hm,sub,eq⟩,_⟩ := h.joint i E hE A univ IsClub.univ
    exact ⟨δ,⟨hi hm,hm,eq⟩,sub⟩
  exact ⟨saturated_iff_of_positive_guesses _ (fun y => tailGuessIdeal.small_full hc cof (bounded y))
      pos μ,
    saturated_iff_of_positive_guesses _ bounded (S := p i) (d := d)
      (fun A sm => pos A (tailGuessIdeal.small_full hc cof sm)) μ⟩

end InfinitaryCombinatorics
