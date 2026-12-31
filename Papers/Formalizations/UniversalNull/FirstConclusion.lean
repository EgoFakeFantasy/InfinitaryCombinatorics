import Formalizations.UniversalNull.FirstMinimum
import YesMetaZFC.SetTheory.Continuum
import Formalizations.UniversalNull.ProjectConclusion

/-! With CH in the ground, the same set forcing forces Haar
additivity to equal the first uncountable cardinal. The universal
additivity is still strictly larger, with no CH assumption in the
extension. -/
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

section
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)
set_predicate FirstGap_d / firstGap_m () bound in M using J :=
  ⟪∃ w P a b, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    hartogs_sat_l(a,w) ∧ CantorMass.add_sat_l(w,P,a) ∧ measureAdd_sat_l(w,P,b) ∧ a ∈ b⟫
end

def firstGap : Sentence := ⟨firstGap_m,firstGap_m_freeClosed⟩

theorem ReflectedGround.first_gap (G : ReflectedGround SetAlgebra)
    {U : G.M.Domain → Prop} (g : Generic_d G.M G.D G.R G.z U) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    (G.extension U).SatisfiesSentence firstGap := by
  obtain ⟨V,e,r,h⟩ := G.measure_gap g
  have k := G.satisfies g (set_rows_top ch)
  rw [← e] at k ⊢
  obtain ⟨κ,m⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing V.w
  obtain ⟨_,a,b,lo,hi,l⟩ := r.separation_iff.mp h
  have d := V.first_minimum k m lo
  subst a
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (firstGap_sat_l V.pairing V.extensional ⟨Fin.elim0,f⟩).mpr
    ⟨V.w,V.P,κ,b,V.windows.1,V.windows.2.1,m,(V.library_add _).mpr lo,
      (r.measure_add_iff b).mpr hi,l⟩

theorem set_first_top (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : Boolean.sentence SetAlgebra firstGap = ⊤ :=
  (top_iff_reflected _).mpr fun G _ g => G.first_gap g ch

theorem first_consistency (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert firstGap ZFC) :=
  Boolean.zfc_consistent_insert (B := SetAlgebra) (s := firstGap) (by
    rw [set_first_top ch]
    exact set_proper)

theorem first_extension (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (G : ReflectedGround SetAlgebra) (U : G.M.Domain → Prop) (V : StandardWorld.{2}),
      Generic_d G.M G.D G.R G.z U ∧
      Set.range G.collapse ⊂ {x | Ext_l G.names U x} ∧
      V.model = G.extension U ∧ V.model.Models projectTheory ∧
      ∃ κ δ b n, V.model.IsHartogsNumber V.pairing κ V.w ∧
        V.model.IsHartogsNumber V.pairing δ κ ∧
        CantorMass.Add_d V.pairing V.w V.P κ ∧ MeasureAdd_d V.pairing V.w V.P b ∧
        CantorMass.Non_d V.pairing V.w V.P n ∧
        V.model.mem κ b ∧ V.model.MemberSubset δ b ∧ V.model.MemberSubset b n ∧
        ∀ F, V.atMost F κ → (∀ X, V.model.mem X F → Laws.OuterZero_d V.pairing V.w V.P X) →
          ∀ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ → NoAtoms μ → V.hasMeasure μ →
            V.outer μ (V.unionOf F) = 0 := by
  obtain ⟨G,U,V,g,s,e,_,z,_,_,_,κ,δ,a,b,n,o,t,lo,hi,k,_,h,j,d,c⟩ := project_extension
  have y := G.satisfies g (set_rows_top ch)
  rw [← e] at y
  have m := V.first_minimum y o ((V.library_add _).mp lo)
  subst a
  exact ⟨G,U,V,g,s,e,z,κ,δ,b,n,o,t,lo,hi,k,h,j,d,c⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
