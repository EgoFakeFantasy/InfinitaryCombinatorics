import Formalizations.UniversalNull.HighConclusion

/-! The first uncountable bound and the large covering number are
witnessed in one well-founded model. The final implication specializes under CH. -/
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

theorem high_extension :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧ V.model.SatisfiesSentence highGap ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      ∃ κ δ η a b n c, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P a ∧ MeasureAdd_d V.pairing V.w V.P b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.IsCardinalOf V.pairing c V.P ∧ MeasureCov_d V.pairing V.w V.P c ∧
        V.model.MemberSubset κ a ∧ V.model.mem a b ∧
        V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧ V.model.MemberSubset η c ∧
        ((𝔠 : Cardinal.{0}) = ℵ₁ → a = κ) ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := by
  obtain ⟨G,U,V,g,s,e,w,z,_,eq,_,κ,δ,a,b,n,o,t,lo,hi,k,i,h,j,d,l⟩ := project_extension
  obtain ⟨W,f,r,_⟩ := G.measure_gap g
  have he : W = V := StandardWorld.model_inj (f.trans e.symm)
  subst W
  have y := G.satisfies g set_cover_window
  have u := G.high_gap g
  rw [← e] at y u
  obtain ⟨η,three⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing δ
  obtain ⟨c,hc,cov,tc⟩ := r.cover_size y o t three
  refine ⟨G,U,V,g,s,e,w,z,u,eq,κ,δ,η,a,b,n,c,o,t,three,lo,hi,k,hc,cov,i,h,j,d,tc,?_,l⟩
  intro ch
  have v := G.satisfies g (set_rows_top ch)
  rw [← e] at v
  exact V.first_minimum v o ((V.library_add _).mp lo)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
