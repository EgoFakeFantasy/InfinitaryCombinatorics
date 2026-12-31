import Formalizations.UniversalNull.ModelAdditivity
import Formalizations.UniversalNull.ModelProbabilities

/-! For every externally well-founded ZFC model the sentence is
equivalent to comparison of the internal minimum cardinals, using the
actual Cantor Haar measure and every atomless Borel law coded there. -/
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

variable {U : StandardWorld.{u}}

def StandardWorld.haarNull (U : StandardWorld.{u}) (X : Set Bits) :=
  U.outer cantorHaar X = 0

def Ruler.separation (r : Ruler U) :=
  r.codedMeasure cantorHaar ∧
    ∃ a b, U.addsAt U.haarNull a ∧ U.addsAt r.universal b ∧ U.model.mem a b

def measureGap (M : Structure.{u}) : Prop :=
  ∃ U : StandardWorld.{u}, U.model = M ∧ ∃ r : Ruler U, r.separation

theorem Ruler.represented (r : Ruler U) {t N K} (e : r.cuts t = lawCuts cantorHaar)
    (g : MeasureIdeals_d U.model U.w U.P U.C U.E r.D r.L r.A r.z r.o r.d t N K) :
    U.represents N U.haarNull ∧ U.represents K r.universal :=
  ⟨fun X => (g.1 X).trans (r.outer_iff e X),
    fun X => (g.2 X).trans (r.universal_iff X)⟩

theorem Ruler.separation.satisfies {r : Ruler U} (h : r.separation) :
    U.model.SatisfiesSentence cardinalGap := by
  obtain ⟨⟨t,e⟩,a,b,lo,hi,l⟩ := h
  obtain ⟨p,m⟩ := (fair_cuts_iff _).mpr e
  obtain ⟨N,K,g⟩ := collect_ideals U.zfc U.w U.P U.C U.E r.D r.L r.A r.z r.o r.d t
  obtain ⟨i,j⟩ := r.represented e g
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (cardinalGap_sat_l U.pairing U.extensional ⟨Fin.elim0,f⟩).mpr
  exact ⟨U.w,U.P,U.C,U.E,r.D,r.L,r.A,r.z,r.o,r.d,t,N,K,a,b,U.windows,r.spec,
    (r.probability_test t).mpr p,(r.fair_test t).mpr m,g,
    i.minimum_iff.mpr lo,j.minimum_iff.mpr hi,l⟩

theorem measureGap_of_standard {M : Structure.{u}} (Z : M.Models ZFC)
    (std : ∀ w, M.IsOmega w → YesMetaZFC.SetTheory.Internal.Omega_std_d (M := M) w) :
    measureGap M ↔ M.SatisfiesSentence cardinalGap := by
  constructor
  · rintro ⟨U,rfl,r,h⟩
    exact h.satisfies
  intro h
  rw [Structure.satisfiesSentence_iff] at h
  let k := ZF.modelsKP (ZFC.models_zf_l Z)
  let J := kpair_interpretation_l M Z.1 (KP.exists_pair k)
  let ρ := Definable.nilEnv (Classical.choice M.nonempty)
  obtain ⟨w,P,C,E,D,L,A,z,o,d,t,N,K,a,b,win,s,p,f,g,lo,hi,l⟩ :=
    (cardinalGap_sat_l J Z.1 ρ).mp (h ρ.free)
  let U : StandardWorld.{u} := ⟨M,Z,w,P,C,E,win,std w win.1⟩
  let r : Ruler U := ⟨D,L,A,z,o,d,s⟩
  have e := (fair_cuts_iff _).mp ⟨(r.probability_test t).mp p,(r.fair_test t).mp f⟩
  obtain ⟨i,j⟩ := r.represented (N := N) (K := K) e g
  exact ⟨U,rfl,r,⟨t,e⟩,a,b,i.minimum_iff.mp lo,j.minimum_iff.mp hi,l⟩

theorem measureGap_iff {M : Structure.{u}} (Z : M.Models ZFC) (wf : _root_.WellFounded M.mem) :
    measureGap M ↔ M.SatisfiesSentence cardinalGap :=
  measureGap_of_standard Z fun _ hw x hx =>
    YesMetaZFC.SetTheory.Internal.std_of_acc_l (ZF.modelsKP (ZFC.models_zf_l Z)) hw
      (wf.apply x) hx

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
