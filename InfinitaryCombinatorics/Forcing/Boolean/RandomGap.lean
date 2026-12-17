import InfinitaryCombinatorics.Forcing.Boolean.Splitting
import InfinitaryCombinatorics.Forcing.RandomSeparation

/-! A closed Project sentence from the product measure algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants

theorem split_gap_top {κ μ : Cardinal} (lt : κ < μ)
    (s : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) μ) :
    sentence B splitGap = ⊤ :=
  top_unique (le_of_points fun U _ => (U.sentence_iff _).mp (U.split_gap lt s r))

theorem random_split_gap :
    Consistent (YesMetaZFC.SetTheory.Theory.insert splitGap ZFC) := by
  obtain ⟨I,size,_,nt,_,_,_,_,_,s,r⟩ := Random.Product.separation
  have lt : ℵ₁ < #I := aleph_one_le_continuum.trans_lt ((cantor _).trans_eq size.symm)
  exact zfc_consistent_insert ((split_gap_top lt s r).trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
