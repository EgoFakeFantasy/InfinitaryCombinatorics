import InfinitaryCombinatorics.MAD.AlephPlanks
import InfinitaryCombinatorics.Principles.ShelahGuessing.Global

/-! # A plank following a prescribed initial sample

Take exactly θ points of X below one of its members. The next
plank selected by the order argument has this sample in its prefix
and lies entirely below a later point of X.
-/
namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

theorem VariablePlanks.bracket {Y : Set SIndex} (P : VariablePlanks Y)
    {X : Set SIndex} (u : X ⊆ Y) (h : boundingNumber ≤ #X)
    {θ : Cardinal.{0}} (ht : θ < boundingNumber)
    (small : ∀ i ∈ P.roots, #↥(X ∩ P.slab i) < boundingNumber) :
    ∃ j ∈ P.roots, θ ≤ #↥(X ∩ Iio j) ∧ ∃ t ∈ X, ∀ y ∈ P.slab j, y < t := by
  obtain ⟨z,m,eq⟩ := ShelahGuessing.first_segment (w := X) (ht.trans_le h)
  obtain ⟨j,b,l,t⟩ := plank_after_segment P.ge P.cover P.before u h small m (eq.trans_lt ht)
  exact ⟨j,b,eq.ge.trans
    (mk_le_mk_of_subset (inter_subset_inter_right _ (Iio_subset_Iio l.le))),t⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
