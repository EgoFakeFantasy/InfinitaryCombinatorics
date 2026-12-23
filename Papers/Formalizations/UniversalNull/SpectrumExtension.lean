import Formalizations.UniversalNull.GenericComparison
import Formalizations.UniversalNull.SpectrumCertificate

/-! The two forms of universal nullity, the cardinal values and
both union tests hold in one proper well-founded generic extension.
Consistency is expressed for one theory containing all these sentences. -/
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


open InfinitaryCombinatorics.CountableSupport.Values

theorem full_spectrum_extension :
    ∃ (G : ReflectedGround SpectrumAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{1}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.quotientWorld U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models spectrumTheory ∧ V.model.Models projectTheory ∧
      V.model.SatisfiesSentence minimumSpectrum ∧
      V.model.SatisfiesSentence measureSeparation ∧ V.model.SatisfiesSentence separation ∧
      G.M.SatisfiesSentence spectrumAnchor ∧ (G.extension U).Models spectrumTheory ∧
      (∃ i : V.model.Domain ≃ (G.extension U).Domain,
        ∀ x y, V.model.mem x y ↔ (G.extension U).mem (i x) (i y)) ∧
      V.hasMeasure cantorHaar ∧
      (∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ →
        ((NoAtoms μ ∧ V.hasMeasure μ) ↔
          ∃ L, Laws.Law_d V.pairing V.w V.P L ∧ V.agrees μ L)) ∧
      (∀ L, Laws.Law_d V.pairing V.w V.P L →
        ∃! μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧ V.agrees μ L) ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      (∀ X, Universal_d V.pairing V.w V.P X ↔ Laws.OuterZero_d V.pairing V.w V.P X) ∧
      ∃ κ δ η, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P δ ∧
        CantorMass.Non_d V.pairing V.w V.P δ ∧
        V.model.IsCardinalOf V.pairing η V.P ∧ MeasureCov_d V.pairing V.w V.P η ∧
        CantorMass.Cof_d V.pairing V.w V.P η ∧ Boolean.DomAt_d V.pairing V.w η ∧
        V.model.mem κ δ ∧ V.model.mem δ η ∧ V.smallTrace κ δ ∧
        (∃ F, V.atMost F κ ∧
          (∀ X, V.model.mem X F → V.model.MemberSubset X V.P ∧ V.outer cantorHaar (V.traceBits X) = 0) ∧
          0 < V.outer cantorHaar (V.unionOf F)) ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := by
  obtain ⟨G⟩ := reflect_algebra SpectrumAlgebra
  obtain ⟨U,g,_⟩ := G.generic spectrum_indexed.proper
  have w := G.quotient_wf g
  obtain ⟨V,e,r,h⟩ := (measureGap_iff (preserves_zfc_l G.conditions G.zfc g) w).mpr
    (G.quotient_satisfies g spectrum_indexed.cardinal_values)
  change V.model = G.quotientWorld U at e
  have m := G.quotient_spectrum g
  have a := G.quotient_satisfies g product_minimum_top
  have b := G.quotient_satisfies g product_measure_top
  have c := G.quotient_satisfies g product_chart_top
  have same : ∃ i : V.model.Domain ≃ (G.extension U).Domain,
      ∀ x y, V.model.mem x y ↔ (G.extension U).mem (i x) (i y) := by
    rw [e]
    obtain ⟨i,h,_⟩ := G.name_evaluation g
    exact ⟨i,h⟩
  have l := G.quotient_satisfies g spectrum_slice_top
  rw [← e] at m w a b c l
  have p : V.model.Models projectTheory := ⟨m.1,fun σ t => m.2 σ (.inr (.inr (.inr t)))⟩
  exact ⟨G,U,V,g,G.strict_inclusion spectrum_splits g,e,w,m,p,a,b,c,G.spectrum_anchor,
    G.product_theory g,same,
    (r.separation_iff.mp h).1,fun μ _ => r.law_equivalence,fun _ k => r.unique_borel_law k,
    r.outerZero_iff,fun X => (r.chart_iff X).trans (r.outerZero_iff X).symm,
    r.spectrum_families a b l⟩

theorem full_spectrum_consistency : Consistent spectrumTheory := by
  obtain ⟨G,U,V,_,_,_,_,m,_⟩ := full_spectrum_extension
  exact FirstOrderSemantics.consistent_l m

theorem full_paper_consistency :
    Consistent (Values.withSentence measureSeparation) ∧
    Consistent (Values.withSentence separation) := by
  obtain ⟨G,U,V,_,_,_,_,_,_,_,a,b,_⟩ := full_spectrum_extension
  have h (σ : Sentence) (s : V.model.SatisfiesSentence σ) :
      V.model.Models (Values.withSentence σ) := by
    refine ⟨V.zfc.1,fun τ k => ?_⟩
    rcases k with z | rfl
    · exact V.zfc.2 τ z
    exact s
  exact ⟨FirstOrderSemantics.consistent_l (h _ a),FirstOrderSemantics.consistent_l (h _ b)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
