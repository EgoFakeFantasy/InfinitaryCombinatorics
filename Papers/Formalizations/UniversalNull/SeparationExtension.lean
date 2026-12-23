import Formalizations.UniversalNull.InternalBounds
import Formalizations.UniversalNull.CodedHulls

/-! The two additivities and the uniformity of Haar nullity in the
same proper generic extension. In this model all internally indexed
families of size at most aleph one pass the universal union test.
There is no claim of equality of either minimum with a successor. -/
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

theorem separation_extension :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models ZFC ∧ V.hasMeasure cantorHaar ∧
      (∀ X, V.model.MemberSubset X V.P →
        (V.nullForAll (V.traceBits X) ↔
          ∀ μ : Measure Bits, IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            ∃ H, V.codedGdelta H ∧ IsGδ H ∧ V.traceBits X ⊆ H ∧ μ H = 0)) ∧
      ∃ κ δ a b n, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧
        CantorMass.Add_d V.pairing V.w V.P a ∧ V.addsAt V.nullForAll b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.MemberSubset κ a ∧ V.model.mem a b ∧
        V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧
        ∀ F, V.atMost F κ →
          (∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) →
          V.nullForAll (V.unionOf F) := by
  obtain ⟨G,U,V,g,s,e,w,_,m,a,b,lo,hi,l⟩ := final_extension
  obtain ⟨W,t,r,_⟩ := G.measure_gap g
  have he : W = V := StandardWorld.model_inj (t.trans e.symm)
  subst W
  obtain ⟨κ,one⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing V.w
  obtain ⟨δ,two⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing κ
  obtain ⟨n,k⟩ := positive_minimum V.zfc V.windows.1 V.windows.2.1
  exact ⟨G,U,V,g,s,e,w,V.zfc,m,fun _ d => r.all_hulls d,
    κ,δ,a,b,n,one,two,(V.library_add _).mpr lo,hi,k,V.aleph_one_le one lo,l,
    V.aleph_two_le one two lo hi l,V.non_bound m hi k,
    fun _ => V.aleph_one_closed one lo hi l⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
