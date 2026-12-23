import Formalizations.UniversalNull.ModelGap
import Formalizations.UniversalNull.GenericConclusion

/-! One proper generic extension with the two internal minimum
cardinals and the two union statements. The atomless measures and
the open covers are coded in the extension itself. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.Model.Forcing

theorem Ruler.separation.at_lower_cardinal {U : StandardWorld.{u}} {r : Ruler U}
    (h : r.separation) :
    ∃ a b, U.addsAt U.haarNull a ∧ U.addsAt r.universal b ∧ U.model.mem a b ∧
      (∃ F, U.atMost F a ∧
        (∀ X, U.model.mem X F → U.model.MemberSubset X U.P ∧ U.outer cantorHaar (U.traceBits X) = 0) ∧
        0 < U.outer cantorHaar (U.unionOf F)) ∧
      ∀ F, U.atMost F a →
        (∀ X, U.model.mem X F → U.model.MemberSubset X U.P ∧ r.universal (U.traceBits X)) →
        ∀ μ : Measure Bits, IsProbabilityMeasure μ → NoAtoms μ → r.codedMeasure μ →
          U.outer μ (U.unionOf F) = 0 := by
  obtain ⟨_,a,b,lo,hi,l⟩ := h
  obtain ⟨F,s,k,p⟩ := lo.2.1
  exact ⟨a,b,lo,hi,l,⟨F,s,k,pos_iff_ne_zero.mpr p⟩,fun _ t d => hi.closure l t d⟩

theorem ReflectedGround.measure_gap (G : ReflectedGround SetAlgebra)
    {U : G.M.Domain → Prop} (g : Generic_d G.M G.D G.R G.z U) :
    measureGap (G.extension U) :=
  (measureGap_iff (G.extension_zfc g) (G.extension_wf U)).mpr
    (G.satisfies g set_cardinal_top)

theorem measure_extension :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      _root_.WellFounded (G.extension U).mem ∧
      (G.extension U).Models combinedTheory ∧
      measureGap (G.extension U) := by
  obtain ⟨G,_,_,_,U,g,_,s,w,_,z⟩ := generic_extension
  exact ⟨G,U,g,s,w,z,G.measure_gap g⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
