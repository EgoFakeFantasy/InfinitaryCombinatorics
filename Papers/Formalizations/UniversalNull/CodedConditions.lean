import Formalizations.UniversalNull.ConditionCode

/-! Use the range of the condition records as the set of codes. A
representative is needed to compare records, but any two choices give
the same comparisons with every condition. -/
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

abbrev Realized (s : CutLaw) (Ω : Type) [LinearOrder Ω] :=
  ↥(Set.range (Joint.record (s := s) (Ω := Ω)))

def CodedJoint (s : CutLaw) (Ω : Type) [LinearOrder Ω] : Type :=
  Shrink.{0} (Realized s Ω)

def realizedEquiv (s : CutLaw) (Ω : Type) [LinearOrder Ω] :
    Realized s Ω ≃ CodedJoint s Ω := equivShrink _

def Joint.encode (x : Joint s Ω) : CodedJoint s Ω :=
  realizedEquiv s Ω ⟨x.record,x,rfl⟩

def CodedJoint.repr (q : CodedJoint s Ω) : Joint s Ω :=
  ((realizedEquiv s Ω).symm q).property.choose

theorem CodedJoint.repr_spec (q : CodedJoint s Ω) :
    q.repr.record = ((realizedEquiv s Ω).symm q).val :=
  ((realizedEquiv s Ω).symm q).property.choose_spec

theorem CodedJoint.encode_repr (q : CodedJoint s Ω) : q.repr.encode = q := by
  apply (realizedEquiv s Ω).symm.injective
  unfold Joint.encode
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext q.repr_spec

theorem Joint.encode_record (x : Joint s Ω) : x.encode.repr.record = x.record := by
  rw [CodedJoint.repr_spec,Joint.encode,Equiv.symm_apply_apply]

theorem Joint.encode_lower (x : Joint s Ω) : x.encode.repr ≤ x :=
  Joint.record_le x.encode_record.symm

theorem Joint.encode_upper (x : Joint s Ω) : x ≤ x.encode.repr :=
  Joint.record_le x.encode_record

instance (s : CutLaw) (Ω : Type) [LinearOrder Ω] : Preorder (CodedJoint s Ω) :=
  Preorder.lift CodedJoint.repr

theorem Joint.encode_iff {x y : Joint s Ω} : x.encode ≤ y.encode ↔ x ≤ y :=
  ⟨fun h => x.encode_upper.trans (le_trans (show x.encode.repr ≤ y.encode.repr from h)
    y.encode_lower),fun h => x.encode_lower.trans (h.trans y.encode_upper)⟩

theorem Joint.monotone_encode : Monotone (Joint.encode (s := s) (Ω := Ω)) :=
  fun _ _ h => Joint.encode_iff.mpr h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
