import Formalizations.UniversalNull.PaperSpectrum

/-! The older chart sentence and the all-laws sentence hold together in
one proper generic extension. The explicit null ideal test still ranges
over measures coded in the extension. -/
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
open InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values

open Laws

theorem recover_chart_statement {M : Structure.{1}} (Z : M.Models ZFC)
    (h : MeasureSeparation_d (pairing Z)) : Separation_d (pairing Z) := by
  obtain ⟨w,P,a,k,c,win,ad,⟨kc,⟨F,fk,fb⟩,min⟩,non,⟨cc,⟨G,gc,gs⟩,low⟩,ak,kc',rest⟩ := h
  obtain ⟨_,_,_,_,eq⟩ := all_probabilities Z w P win.1 win.2.1
  exact ⟨w,P,a,k,c,win,⟨ad,⟨kc,⟨F,fk,(measure_break Z eq).mpr fb⟩,
    fun i hi H s b => min i hi H s ((measure_break Z eq).mp b)⟩,non,
    ⟨cc,⟨G,gc,(measure_cover Z eq).mpr gs⟩,
      fun i hi H s b => low i hi H s ((measure_cover Z eq).mp b)⟩,ak,kc'⟩,rest⟩

theorem chart_separation_of {B : Type} [CompleteBooleanAlgebra B]
    (full : Boolean.sentence B measureSeparation = ⊤) :
    Boolean.sentence B separation = ⊤ := by
  apply top_unique
  apply Boolean.le_of_points
  intro U _
  have g := (U.sentence_iff _).mpr
    (show U.holds (Boolean.sentence B measureSeparation) by
      rw [full]; exact U.top)
  apply (U.sentence_iff _).mp
  rw [Structure.satisfiesSentence_iff] at g ⊢
  intro f
  exact (separation_sat_l U.pairs U.extensional ⟨Fin.elim0,f⟩).mpr
    (recover_chart_statement U.models_zfc ((measureSeparation_sat_l U.pairs U.extensional
      ⟨Fin.elim0,f⟩).mp (g f)))

variable (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (step : (2 : Cardinal.{0}) ^ 𝔠 = Order.succ (𝔠 : Cardinal.{0}))
include ch step

theorem set_chart_separation : Boolean.sentence SetAlgebra separation = ⊤ :=
  chart_separation_of (set_measure_separation ch step)

theorem paper_extension :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧ V.model.SatisfiesSentence minimumSpectrum ∧
      V.model.SatisfiesSentence measureSeparation ∧ V.model.SatisfiesSentence separation ∧
      (∀ X, Laws.OuterZero_d V.pairing V.w V.P X ↔
        V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X)) ∧
      ∃ κ δ η, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧ V.model.IsHartogsNumber V.pairing η δ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P δ ∧
        CantorMass.Non_d V.pairing V.w V.P δ ∧
        V.model.IsCardinalOf V.pairing η V.P ∧ MeasureCov_d V.pairing V.w V.P η ∧
        V.model.mem κ δ ∧ V.model.mem δ η ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := by
  obtain ⟨G,U,V,g,s,e,w,z,a,h,r⟩ := spectrum_extension ch step
  have b := G.satisfies g (set_measure_separation ch step)
  have d := G.satisfies g (set_chart_separation ch step)
  rw [← e] at b d
  exact ⟨G,U,V,g,s,e,w,z,a,b,d,h,r⟩

theorem joint_paper_consistency :
    Consistent (Values.withSentence measureSeparation) ∧
    Consistent (Values.withSentence separation) := by
  obtain ⟨G,U,V,_,_,_,_,_,_,b,d,_⟩ := paper_extension ch step
  have h (σ : Sentence) (s : V.model.SatisfiesSentence σ) :
      V.model.Models (Values.withSentence σ) := by
    refine ⟨V.zfc.1,fun τ k => ?_⟩
    rcases k with z | rfl
    · exact V.zfc.2 τ z
    exact s
  exact ⟨FirstOrderSemantics.consistent_l (h _ b),FirstOrderSemantics.consistent_l (h _ d)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
