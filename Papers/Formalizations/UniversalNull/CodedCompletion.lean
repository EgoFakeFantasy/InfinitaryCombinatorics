import Formalizations.UniversalNull.CodedConditions
import Mathlib.Order.Heyting.Hom

/-! Passing to records induces an isomorphism already on the lower
sets. Double pseudocomplementation then gives the same Boolean algebra. -/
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

def codedLower (s : CutLaw) (Ω : Type) [LinearOrder Ω] :
    LowerSet (Joint s Ω) ≃o LowerSet (CodedJoint s Ω) where
  toFun A := ⟨CodedJoint.repr ⁻¹' (A : Set (Joint s Ω)),fun _ _ h k => A.lower h k⟩
  invFun A := ⟨Joint.encode ⁻¹' (A : Set (CodedJoint s Ω)),fun _ _ h k =>
    A.lower (Joint.monotone_encode h) k⟩
  left_inv A := by
    ext x
    change x.encode.repr ∈ A ↔ x ∈ A
    exact ⟨fun h => A.lower x.encode_upper h,fun h => A.lower x.encode_lower h⟩
  right_inv A := by
    ext x
    change x.repr.encode ∈ A ↔ x ∈ A
    rw [CodedJoint.encode_repr]
  map_rel_iff' := by
    intro A B
    constructor
    · intro h x hx
      have m : x.encode.repr ∈ B := h (show x.encode.repr ∈ A from A.lower x.encode_lower hx)
      exact B.lower x.encode_upper m
    intro h x hx
    exact h (show x.repr ∈ A from hx)

universe v

def regularChange {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : LowerSet P ≃o LowerSet Q) : Completion P ≃o Completion Q where
  toFun a := ⟨e a.val,by
    change (e a.val)ᶜᶜ = e a.val
    rw [← map_compl,← map_compl,a.prop.eq]⟩
  invFun a := ⟨e.symm a.val,by
    change (e.symm a.val)ᶜᶜ = e.symm a.val
    rw [← map_compl,← map_compl,a.prop.eq]⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv a := Subtype.ext (e.apply_symm_apply a.val)
  map_rel_iff' := fun {x y} => e.le_iff_le (x := x.val) (y := y.val)

def codedCompletion (s : CutLaw) (Ω : Type) [LinearOrder Ω] :
    Completion (Joint s Ω) ≃o Completion (CodedJoint s Ω) :=
  regularChange (codedLower s Ω)

theorem coded_cone (x : Joint s Ω) (A : Completion (Joint s Ω)) :
    cone x.encode ≤ codedCompletion s Ω A ↔ cone x ≤ A := by
  rw [cone_le,cone_le]
  change x.encode.repr ∈ A.val ↔ x ∈ A.val
  exact ⟨fun h => A.val.lower x.encode_upper h,fun h => A.val.lower x.encode_lower h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
