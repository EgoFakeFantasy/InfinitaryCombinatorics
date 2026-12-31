import Formalizations.UniversalNull.WorldUniqueness
import Formalizations.UniversalNull.MeasureConclusion
import Formalizations.UniversalNull.NaturalCodes

/-! An explicit comparison independent of the rational scale.
It holds for every generic over every reflected ground of our algebra.
Only natural-number comparison tables and open covers in the resulting
model are used to specify the null tests. -/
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

def StandardWorld.strict (U : StandardWorld.{u}) : Prop :=
  U.hasMeasure cantorHaar ∧ ∃ a b, U.addsAt U.haarNull a ∧
    U.addsAt U.nullForAll b ∧ U.model.mem a b

theorem Ruler.separation_iff {U : StandardWorld.{u}} (r : Ruler U) :
    r.separation ↔ U.strict := by
  unfold Ruler.separation StandardWorld.strict
  rw [r.coded_iff,r.universal_eq]

theorem measureGap.strict {U : StandardWorld.{u}} (h : measureGap U.model) :
    U.strict := by
  obtain ⟨V,e,r,p⟩ := h
  obtain rfl := StandardWorld.model_inj e
  exact r.separation_iff.mp p

theorem StandardWorld.strict.unions {U : StandardWorld.{u}} (h : U.strict) :
    ∃ a, U.model.IsCardinal U.pairing a ∧
      (∃ F, U.atMost F a ∧ (∀ X, U.model.mem X F →
        U.model.MemberSubset X U.P ∧ U.outer cantorHaar (U.traceBits X) = 0) ∧
        0 < U.outer cantorHaar (U.unionOf F)) ∧
      ∀ F, U.atMost F a →
        (∀ X, U.model.mem X F → U.model.MemberSubset X U.P ∧
          ∀ μ : Measure Bits, IsProbabilityMeasure μ → NoAtoms μ → U.hasMeasure μ →
            U.outer μ (U.traceBits X) = 0) →
        ∀ μ : Measure Bits, IsProbabilityMeasure μ → NoAtoms μ → U.hasMeasure μ →
          U.outer μ (U.unionOf F) = 0 := by
  obtain ⟨_,a,b,lo,hi,l⟩ := h
  obtain ⟨F,s,k,p⟩ := lo.2.1
  exact ⟨a,lo.1,⟨F,s,k,pos_iff_ne_zero.mpr p⟩,fun _ t d => hi.closure l t d⟩

theorem ReflectedGround.final_world (G : ReflectedGround SetAlgebra)
    {U : G.M.Domain → Prop} (g : Generic_d G.M G.D G.R G.z U) :
    ∃! V : StandardWorld.{2}, V.model = G.extension U ∧ V.strict := by
  obtain ⟨V,e,r,h⟩ := G.measure_gap g
  exact ⟨V,⟨e,r.separation_iff.mp h⟩,fun W k => StandardWorld.model_inj (k.1.trans e.symm)⟩

theorem final_extension :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧
      _root_.WellFounded V.model.mem ∧ V.model.Models combinedTheory ∧
      V.hasMeasure cantorHaar ∧
      ∃ a b, V.addsAt V.haarNull a ∧ V.addsAt V.nullForAll b ∧ V.model.mem a b := by
  obtain ⟨G,U,g,k,w,z,_⟩ := measure_extension
  obtain ⟨V,e,h⟩ := (G.final_world g).exists
  exact ⟨G,U,V,g,k,e,by rw [e]; exact w,by rw [e]; exact z,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
