import InfinitaryCombinatorics.Filters.Duality
import InfinitaryCombinatorics.Partitions.Calculus

/-! A normal measure gives homogeneous sets of full size. Both the
completeness bound and uniformity of the measure are explicit. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal
universe u
variable {X K : Type u} {J : SetIdeal X} {κ : Cardinal.{u}}

theorem ultra_color (hu : J.IsUltrafilterDual) (hc : CompleteBelow J κ)
    (hk : #K < κ) (f : X → K) : ∃ k, J.Eventually (fun x => f x = k) := by
  obtain ⟨k,h⟩ := positive_fiber J hc (s := Set.univ) hu.1 f hk
  refine ⟨k, (hu.small_or_compl_small _).resolve_left ?_⟩
  exact fun hs => h (J.subset_small hs (fun _ hx => hx.2))

variable [LinearOrder X]

theorem diagonal_mem (hn : Normal J) {A : X → Set X} (h : ∀ x, A x ∈ dual J) :
    {y | ∀ x < y, y ∈ A x} ∈ dual J := by
  rw [mem_dual]
  apply J.subset_small (hn (fun x => (A x)ᶜ) (fun x => (mem_dual J _).mp (h x)))
  intro y hy
  change ¬ ∀ x < y, y ∈ A x at hy
  push Not at hy
  exact hy

theorem normal_homogeneous (hu : J.IsUltrafilterDual) (hc : CompleteBelow J κ)
    (hn : Normal J) (hk : #K < κ) (c : PairColoring X K) :
    ∃ s ∈ dual J, ∃ k, c.Monochromatic s k := by
  choose d hd using fun x => ultra_color hu hc hk (c.color x)
  obtain ⟨k,hk'⟩ := ultra_color hu hc hk d
  let A : X → Set X := fun x => {y | c.color x y = d x}
  have hdiag := diagonal_mem hn (A := A) hd
  let s := {x | d x = k} ∩ {y | ∀ x < y, y ∈ A x}
  have hm : s ∈ dual J := Filter.inter_mem
    (show {x | d x = k} ∈ dual J from hk') hdiag
  have he (x y : X) (hx : x ∈ s) (hy : y ∈ s) (hlt : x < y) : c.color x y = k :=
    (show c.color x y = d x from hy.2 x hlt).trans hx.1
  refine ⟨s,hm,k,fun x hx y hy hxy => ?_⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · exact he x y hx hy h
  · exact (c.symm _ _).trans (he y x hy hx h)

theorem normal_pairPartition (hu : J.IsUltrafilterDual) (hc : CompleteBelow J #X)
    (hn : Normal J) (hs : ∀ s : Set X, #s < #X → J.Small (· ∈ s)) (hk : #K < #X) :
    PairPartition X K #X := by
  intro c
  obtain ⟨s,hm,k,he⟩ := normal_homogeneous hu hc hn hk c
  refine ⟨s,k,le_antisymm (mk_set_le _) (le_of_not_gt ?_),he⟩
  exact fun h => hu.not_small_and_compl_small (· ∈ s) ⟨hs s h,hm⟩

end InfinitaryCombinatorics.SetIdeal
