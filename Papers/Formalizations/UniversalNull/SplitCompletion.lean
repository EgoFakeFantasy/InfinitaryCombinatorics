import Formalizations.UniversalNull.CodedCones
import Formalizations.UniversalNull.SetForcing
import Formalizations.UniversalNull.SplitTags
import Formalizations.UniversalNull.ProperExtension

/-! After passing to the small set of conditions, every nonzero
regular open still has two disjoint nonzero refinements. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

variable {s : CutLaw} {Ω : Type} [LinearOrder Ω]

theorem CodedJoint.split_tags (large : 𝔠 < Order.cof Ω) (x : CodedJoint s Ω) :
    ∃ y z : CodedJoint s Ω, y ≤ x ∧ z ≤ x ∧ ¬ Compatible y z := by
  obtain ⟨y,z,a,b,c⟩ := x.repr.split_tags large
  refine ⟨y.encode,z.encode,?_,?_,?_⟩
  · exact (Joint.encode_iff.mpr a).trans_eq x.encode_repr
  · exact (Joint.encode_iff.mpr b).trans_eq x.encode_repr
  rintro ⟨r,u,v⟩
  apply c
  refine ⟨r.repr,Joint.encode_iff.mp ?_,Joint.encode_iff.mp ?_⟩
  · rwa [CodedJoint.encode_repr]
  rwa [CodedJoint.encode_repr]

theorem set_splits : SplitsBelow SetAlgebra := by
  intro a ha
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 a ha
  obtain ⟨q,r,i,j,k⟩ := CodedJoint.split_tags (small_wide fairLaw).large p
  exact ⟨cone q,cone r,cone_pos q,cone_pos r,(cone_mono i).trans l,(cone_mono j).trans l,
    Classical.byContradiction fun h => k (cone_compat.mp h)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
