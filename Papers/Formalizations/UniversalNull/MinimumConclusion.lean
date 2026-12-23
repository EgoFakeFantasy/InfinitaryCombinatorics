import Formalizations.UniversalNull.MinimumSpectrum

/-! Under the two indicated ground arithmetic hypotheses the continuum
in the extension is exactly aleph three. No arithmetic hypothesis is needed
for strict separation itself. -/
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

variable (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (step : (2 : Cardinal.{0}) ^ 𝔠 = Order.succ (𝔠 : Cardinal.{0}))

include step in
theorem cover_index_count : #CoverIndex = #GuardIndex := by
  rw [cover_size,guard_count]
  exact step

include ch step

theorem set_spectrum_top : Boolean.sentence SetAlgebra minimumSpectrum = ⊤ :=
  (top_iff_reflected _).mpr fun G _ g => G.spectrum g ch (cover_index_count step).le

theorem spectrum_consistency :
    Consistent (YesMetaZFC.SetTheory.Theory.insert minimumSpectrum ZFC) :=
  Boolean.zfc_consistent_insert (B := SetAlgebra) (s := minimumSpectrum) (by
    rw [set_spectrum_top ch step]
    exact set_proper)

theorem spectrum_extension :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ _root_.WellFounded V.model.mem ∧
      V.model.Models projectTheory ∧ V.model.SatisfiesSentence minimumSpectrum ∧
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
  obtain ⟨G,U,V,g,s,e,w,z,eq,κ,δ,η,c,o,t,d,lo,hi,k,hc,cov,l,r,f⟩ := second_extension ch
  have a := G.spectrum g ch (cover_index_count step).le
  have h := G.satisfies g (set_height_window ch (cover_index_count step).le)
  rw [← e] at a h
  have m := V.height_eq (V.height_bound h o t d) d.1 hc r
  subst c
  exact ⟨G,U,V,g,s,e,w,z,a,eq,κ,δ,η,o,t,d,lo,hi,k,hc,cov,l,
    (d.2 _ t.1).mpr (CantorMass.refl V.zfc _),f⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
