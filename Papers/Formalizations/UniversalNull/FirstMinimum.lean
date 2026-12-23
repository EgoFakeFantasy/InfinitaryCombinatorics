import Formalizations.UniversalNull.LabelWitness
import Formalizations.UniversalNull.ProjectConclusion

/-! The extra lists give the matching upper bound on Haar
additivity. No preservation of an externally specified ordinal is
required. Both Hartogs numbers are formed in the extension. -/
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

variable {V : StandardWorld.{u}}

theorem StandardWorld.listed_bound (V : StandardWorld.{u})
    (h : V.model.SatisfiesSentence listedWindow) {κ}
    (one : V.model.IsHartogsNumber V.pairing κ V.w) :
    ∃ H, V.atMost H κ ∧ V.breaks V.haarNull H := by
  rw [Structure.satisfiesSentence_iff] at h
  let ρ := Definable.nilEnv V.w
  obtain ⟨w,P,C,E,D,L,A,z,o,d,t,I,F,R,⟨win,g,p,f,b,_⟩,rows⟩ :=
    (listedWindow_sat_l V.model V.extensional ρ).mp (h ρ.free)
  have e := V.only_omega win.1
  subst w
  have space : P = V.P := V.extensional.eq_of_same_members _ _ fun i =>
    (win.2.1 i).trans (V.windows.2.1 i).symm
  subst P
  have empty : E = V.E := V.extensional.eq_of_empty_l win.2.2.1 V.windows.2.2.1
  subst E
  have book : C = V.C := V.extensional.eq_of_same_members _ _ fun i =>
    ⟨window_transfer V.zfc V.standard win V.windows i,
      window_transfer V.zfc V.standard V.windows win i⟩
  subst C
  let r : Ruler V := ⟨D,L,A,z,o,d,g⟩
  obtain ⟨N,K,l⟩ := collect_ideals V.zfc V.w V.P V.C V.E D L A z o d t
  obtain ⟨H,sz,k⟩ := ordinary_internal_bad V.zfc l b
  have y := (fair_cuts_iff _).mp ⟨(r.probability_test t).mp p,(r.fair_test t).mp f⟩
  exact ⟨H,CantorMass.trans V.zfc sz (rows.bound V.zfc V.windows.1 one),
    (r.represented y l).1.breaks_iff.mp k⟩

theorem StandardWorld.first_minimum (V : StandardWorld.{u}) (h : V.model.SatisfiesSentence listedWindow)
    {κ a} (one : V.model.IsHartogsNumber V.pairing κ V.w) (lo : V.addsAt V.haarNull a) :
    a = κ := by
  rcases KP.ordinal_trichotomy_l V.kp lo.1.1 one.1 with e|l|l
  · exact e
  · exact (V.haar_uncountable lo ((one.2 _ lo.1.1).mp l)).elim
  obtain ⟨H,n,k⟩ := V.listed_bound h one
  exact (lo.2.2 _ l H n k).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
