import InfinitaryCombinatorics.Principles.ShelahGuessing.Meeting
import InfinitaryCombinatorics.Principles.ShelahGuessing.Multiples
import InfinitaryCombinatorics.Principles.ShelahGuessing.Tables

/-! # Global guessing from small meeting families

The strict gap θ < κ lets us schedule a hit below the supremum of a
κ-test by taking its first θ elements. Uncountable cofinality is used to
move to a later accumulation point still below that supremum.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal
universe u
variable {θ κ μ : Cardinal.{u}}

/-- At stages too short for a θ-test, no tables are required. -/
theorem on_initial_segments (h : ∀ ρ : Cardinal.{u}, θ ≤ ρ → ρ < μ → H θ ρ)
    (x : Point μ) :
    ∃ F : Set (Set (Point μ)), #F ≤ #(Iio x) ∧ Meets θ (Iio x) F := by
  by_cases hx : θ ≤ #(Iio x)
  · exact (h _ hx (size_below x)).on_set _ le_rfl
  refine ⟨∅,by simp,⟨by simp,?_⟩⟩
  exact fun A ha hb => (hx (hb.trans (mk_le_mk_of_subset ha))).elim

/-- All clauses of Pr, including the open-interval hit. No regularity
of μ is assumed. The target length κ may also be singular. -/
theorem pr_of_meeting (ht : ℵ₀ ≤ θ) (htk : θ < κ) (hkm : κ < μ)
    (hc : ℵ₀ < κ.ord.cof)
    (h : ∀ ρ : Cardinal.{u}, θ ≤ ρ → ρ < μ → H θ ρ) : Pr μ κ := by
  choose F hf hmeet using on_initial_segments h
  have htbs : Tables κ (multiples θ μ) F := by
    refine ⟨fun x => (hmeet x).shape,?_,?_,?_⟩
    · exact fun j _ x hx => (hf x).trans (mk_le_mk_of_subset (Iio_subset_Iio hx))
    · exact fun j _ A ha he => (hmeet j).hit A ha (htk.le.trans_eq he.symm)
    intro w hw γ hs _
    obtain ⟨x,hx,hsize⟩ := first_segment (htk.trans_eq (size_of_type hw).symm)
    have hxγ := (test_limit hw hc.le hs).1 hx
    obtain ⟨T,hT,hbig⟩ := (hmeet x).hit _ inter_subset_right hsize.ge
    exact ⟨x,hxγ,T,hT,hbig.trans
      (mk_le_mk_of_subset (inter_subset_inter_right _ inter_subset_left))⟩
  exact ⟨ht.trans htk.le,hkm,_,_,htbs.guesses hc (multiples_club ht (htk.trans hkm))
    (fun _ hj => ⟨ht.trans hj.1,hj.2⟩)⟩

end InfinitaryCombinatorics.ShelahGuessing
