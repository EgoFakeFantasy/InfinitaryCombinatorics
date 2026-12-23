import Formalizations.UniversalNull.CodedCompletion

/-! The code of a condition sends its entire cone to the corresponding
cone. In particular all joins can be tested on the small preorder. -/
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

theorem coded_cone_eq (p : Joint s Ω) :
    codedCompletion s Ω (cone p) = cone p.encode := by
  let e := codedCompletion s Ω
  apply le_antisymm
  · have h : cone p ≤ e.symm (cone p.encode) := (coded_cone p _).mp
      (by change cone p.encode ≤ e _; rw [e.apply_symm_apply])
    exact (e.monotone h).trans_eq (e.apply_symm_apply _)
  exact (coded_cone p _).mpr le_rfl

theorem coded_dense_below {J : Type*} (v : J → Completion (Joint s Ω)) (p : Joint s Ω) :
    cone p ≤ ⨆ j, v j ↔ ∀ q : CodedJoint s Ω, q ≤ p.encode →
      ∃ r ≤ q, ∃ j, cone r ≤ codedCompletion s Ω (v j) := by
  rw [← coded_cone, (codedCompletion s Ω).map_iSup, cone_le_iSup_iff]

/-- One can work entirely in the small completion even when testing
on the original diagrams. The witnesses need no prescribed colouring. -/
theorem coded_dense_test {J : Type*} (v : J → Completion (CodedJoint s Ω)) (p : Joint s Ω) :
    cone p.encode ≤ ⨆ j, v j ↔ ∀ q : Joint s Ω, q ≤ p →
      ∃ r ≤ q, ∃ j, cone r.encode ≤ v j := by
  rw [cone_le_iSup_iff]
  constructor
  · intro h q qp
    obtain ⟨a,aq,j,k⟩ := h q.encode (Joint.encode_iff.mpr qp)
    refine ⟨a.repr,Joint.encode_iff.mp ?_,j,?_⟩
    · rwa [CodedJoint.encode_repr]
    rwa [CodedJoint.encode_repr]
  intro h b bp
  obtain ⟨r,rb,j,k⟩ := h b.repr (Joint.encode_iff.mp (by rwa [CodedJoint.encode_repr]))
  exact ⟨r.encode,(Joint.encode_iff.mpr rb).trans_eq b.encode_repr,j,k⟩

theorem coded_order_iff (a b : CodedJoint s Ω) :
    a ≤ b ↔ ∃ x y : Joint s Ω, x.encode = a ∧ y.encode = b ∧ x ≤ y := by
  refine ⟨fun h => ⟨a.repr,b.repr,a.encode_repr,b.encode_repr,h⟩,?_⟩
  rintro ⟨x,y,rfl,rfl,e⟩
  exact Joint.encode_iff.mpr e

theorem palette_cone {p q : Joint s Ω} {a : RecordAlphabet s Ω}
    (ha : a ∈ p.palette.val) (hb : a ∈ q.palette.val) :
    cone p.encode = cone q.encode := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,h⟩ := hb
  have e := (recordEquiv s Ω).injective h
  exact le_antisymm (cone_mono (Joint.encode_iff.mpr (Joint.painted_le e)))
    (cone_mono (Joint.encode_iff.mpr (Joint.painted_le e.symm)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
