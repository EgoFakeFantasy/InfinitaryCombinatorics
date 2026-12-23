import Formalizations.UniversalNull.ProjectCalibration
import Formalizations.UniversalNull.ReflectionTest

/-! Boolean value one and a proper generic extension for the original
Haar and Borel predicates, in the same forcing as the clopen proof.
The conclusion concerns the strict comparison itself. -/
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

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

open YesMetaZFC.Model.SmallGraph

theorem ReflectedGround.project (G : ReflectedGround SetAlgebra)
    {U : G.M.Domain → Prop} (g : Generic_d G.M G.D G.R G.z U) :
    (G.extension U).SatisfiesSentence projectGap := by
  obtain ⟨V,e,r,h⟩ := G.measure_gap g
  rw [← e]
  exact r.project_spec.mpr (r.separation_iff.mp h).2

theorem set_project_top : Boolean.sentence SetAlgebra projectGap = ⊤ :=
  (top_iff_reflected _).mpr fun G _ g => G.project g

theorem project_forcing :
    ∃ (P : Type) (r : Preorder P), (⊤ : @Completion P r) ≠ ⊥ ∧
      Boolean.sentence (@Completion P r) projectGap = ⊤ ∧
      Boolean.sentence (@Completion P r) cardinalGap = ⊤ ∧
      Boolean.sentence (@Completion P r) strictAdditivity = ⊤ :=
  ⟨SetForcing,inferInstance,set_proper,set_project_top,set_cardinal_top,set_union_top⟩

def projectTheory : YesMetaZFC.SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert projectGap ZFC

theorem project_consistency : Consistent projectTheory :=
  Boolean.zfc_consistent_insert (B := SetAlgebra) (s := projectGap) (by
    rw [set_project_top]
    exact set_proper)

theorem project_extension :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧ V.hasMeasure cantorHaar ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      (∀ X, Universal_d V.pairing V.w V.P X ↔ Laws.OuterZero_d V.pairing V.w V.P X) ∧
      ∃ κ δ a b n, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧
        CantorMass.Add_d V.pairing V.w V.P a ∧ MeasureAdd_d V.pairing V.w V.P b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.MemberSubset κ a ∧ V.model.mem a b ∧
        V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          V.nullForAll (V.unionOf F) := by
  obtain ⟨G,U,V,g,s,e,w,z,m,_,κ,δ,a,b,n,o,t,lo,hi,k,l,h,j,d,c⟩ := separation_extension
  obtain ⟨W,f,r,_⟩ := G.measure_gap g
  have he : W = V := StandardWorld.model_inj (f.trans e.symm)
  subst W
  have y : V.model.Models projectTheory := by
    refine ⟨z.1,fun σ p => ?_⟩
    rcases p with rfl | p
    · rw [e]
      exact G.project g
    exact z.2 σ p
  exact ⟨G,U,V,g,s,e,w,y,m,r.outerZero_iff,
    fun X => (r.chart_iff X).trans (r.outerZero_iff X).symm,
    κ,δ,a,b,n,o,t,lo,(r.measure_add_iff _).mpr hi,k,l,h,j,d,
    fun F q u => c F q fun X p => (r.outerZero_iff _).mp (u X p)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
