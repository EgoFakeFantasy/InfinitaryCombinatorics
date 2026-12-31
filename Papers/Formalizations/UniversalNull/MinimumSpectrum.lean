import Formalizations.UniversalNull.HeightWindow
import Formalizations.UniversalNull.SecondMinimum

/-! The strict inequality at the first possible cardinals, expressed
by a single first-order sentence over the original measure predicates. -/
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
set_predicate MinimumSpectrum_d / minimumSpectrum_m () bound in M using J :=
  ⟪∃ w P κ δ η, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    hartogs_sat_l(κ,w) ∧ hartogs_sat_l(δ,κ) ∧ hartogs_sat_l(η,δ) ∧
    CantorMass.add_sat_l(w,P,κ) ∧ measureAdd_sat_l(w,P,δ) ∧ CantorMass.non_sat_l(w,P,δ) ∧
    Formula.satisfies_isCardinalOf_iff(η,P) ∧ measureCov_sat_l(w,P,η) ∧ κ ∈ δ ∧ δ ∈ η⟫
end

def minimumSpectrum : Sentence := ⟨minimumSpectrum_m,minimumSpectrum_m_freeClosed⟩

theorem StandardWorld.height_eq (V : StandardWorld.{u}) {η c}
    (h : V.atMost V.P η) (m : V.model.IsOrdinal η)
    (k : V.model.IsCardinalOf V.pairing c V.P) (l : V.model.MemberSubset η c) : c = η := by
  have s := V.cardinal_sub k.1 m (CantorMass.trans V.zfc (V.cardinal_maps k).1 h)
  exact V.extensional.eq_of_same_members _ _ fun i => ⟨s i,l i⟩

theorem Ruler.window_spectrum {V : StandardWorld.{u}} (r : Ruler V) (h : V.strict)
    (y : V.model.SatisfiesSentence coverWindow) (j : V.model.SatisfiesSentence heightWindow)
    (s : V.model.SatisfiesSentence listedWindow) (a' : V.model.SatisfiesSentence guardWindow) :
    V.model.SatisfiesSentence minimumSpectrum := by
  obtain ⟨κ,one⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing V.w
  obtain ⟨δ,two⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing κ
  obtain ⟨η,three⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing δ
  obtain ⟨c,hc,cov,tc⟩ := r.cover_size y one two three
  obtain ⟨n,k⟩ := positive_minimum V.zfc V.windows.1 V.windows.2.1
  obtain ⟨m,a,b,lo,hi,l⟩ := h
  have f := V.first_minimum s one lo
  have t := V.second_minimum a' one two k (V.aleph_two_le one two lo hi l) (V.non_bound m hi k)
  have x := V.height_eq (V.height_bound j one two three) three.1 hc tc
  obtain ⟨u,v⟩ := t
  subst a b n c
  rw [Structure.satisfiesSentence_iff]
  intro q
  exact (minimumSpectrum_sat_l V.pairing V.extensional ⟨Fin.elim0,q⟩).mpr
    ⟨V.w,V.P,κ,δ,η,V.windows.1,V.windows.2.1,one,two,three,(V.library_add _).mpr lo,
      (r.measure_add_iff _).mpr hi,k,hc,cov,l,(three.2 _ two.1).mpr (CantorMass.refl V.zfc _)⟩

theorem ReflectedGround.spectrum (G : ReflectedGround SetAlgebra)
    {U : G.M.Domain → Prop} (g : Generic_d G.M G.D G.R G.z U)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (count : #CoverIndex ≤ #GuardIndex) :
    (G.extension U).SatisfiesSentence minimumSpectrum := by
  obtain ⟨V,e,r,h⟩ := G.measure_gap g
  have y := G.satisfies g set_cover_window
  have j := G.satisfies g (set_height_window ch count)
  have s := G.satisfies g (set_rows_top ch)
  have a' := G.satisfies g (set_guard_window ch)
  rw [← e] at y j s a' ⊢
  exact r.window_spectrum (r.separation_iff.mp h) y j s a'

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
