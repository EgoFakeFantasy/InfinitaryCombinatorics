import Formalizations.UniversalNull.HighCardinal
import Formalizations.UniversalNull.FirstConclusion

/-! Both additivities and the universal covering number in the same
generic extension, with and without the extra hypothesis on the ground. -/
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
set_predicate HighGap_d / highGap_m () bound in M using J :=
  ⟪∃ w P κ δ η a b n c,
    Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    hartogs_sat_l(κ,w) ∧ hartogs_sat_l(δ,κ) ∧ hartogs_sat_l(η,δ) ∧
    CantorMass.add_sat_l(w,P,a) ∧ measureAdd_sat_l(w,P,b) ∧ CantorMass.non_sat_l(w,P,n) ∧
    Formula.satisfies_isCardinalOf_iff(c,P) ∧ measureCov_sat_l(w,P,c) ∧
    a ∈ b ∧ (∀ i ∈ b, i ∈ n) ∧ (∀ i ∈ η, i ∈ c)⟫
end

def highGap : Sentence := ⟨highGap_m,highGap_m_freeClosed⟩

theorem ReflectedGround.high_gap (G : ReflectedGround SetAlgebra)
    {U : G.M.Domain → Prop} (g : Generic_d G.M G.D G.R G.z U) :
    (G.extension U).SatisfiesSentence highGap := by
  obtain ⟨V,e,r,h⟩ := G.measure_gap g
  have y := G.satisfies g set_cover_window
  rw [← e] at y ⊢
  obtain ⟨κ,one⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing V.w
  obtain ⟨δ,two⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing κ
  obtain ⟨η,three⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing δ
  obtain ⟨c,hc,cov,tc⟩ := r.cover_size y one two three
  obtain ⟨n,k⟩ := positive_minimum V.zfc V.windows.1 V.windows.2.1
  obtain ⟨m,a,b,lo,hi,l⟩ := r.separation_iff.mp h
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (highGap_sat_l V.pairing V.extensional ⟨Fin.elim0,f⟩).mpr
    ⟨V.w,V.P,κ,δ,η,a,b,n,c,V.windows.1,V.windows.2.1,one,two,three,(V.library_add _).mpr lo,
      (r.measure_add_iff b).mpr hi,k,hc,cov,l,V.non_bound m hi k,tc⟩

theorem set_high_top : Boolean.sentence SetAlgebra highGap = ⊤ :=
  (top_iff_reflected _).mpr fun G _ g => G.high_gap g

theorem high_consistency :
    Consistent (YesMetaZFC.SetTheory.Theory.insert highGap ZFC) :=
  Boolean.zfc_consistent_insert (B := SetAlgebra) (s := highGap) (by
    rw [set_high_top]
    exact set_proper)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
