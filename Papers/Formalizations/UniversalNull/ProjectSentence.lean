import Formalizations.UniversalNull.ProjectLaws
import Formalizations.UniversalNull.SeparationExtension

/-! The short first-order statement uses the original library
definitions of the two least cardinals. There is no reference here to
a new scale, a clopen presentation, a forcing or a prescribed spectrum. -/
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
set_predicate ProjectGap_d / projectGap_m () bound in M using J :=
  ⟪∃ w P a b, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    CantorMass.add_sat_l(w,P,a) ∧ measureAdd_sat_l(w,P,b) ∧ a ∈ b⟫
end

def projectGap : Sentence := ⟨projectGap_m,projectGap_m_freeClosed⟩

variable {V : StandardWorld.{u}} (r : Ruler V)

theorem StandardWorld.only_omega (V : StandardWorld.{u}) {w} (h : V.model.IsOmega w) :
    w = V.w :=
  V.extensional.eq_of_same_members _ _ fun x =>
    ⟨h.2 _ V.windows.1.1 x,V.windows.1.2 _ h.1 x⟩

theorem StandardWorld.strict_of_cardinalGap (V : StandardWorld.{u}) :
    V.model.SatisfiesSentence cardinalGap → V.strict := by
  intro h
  apply measureGap.strict
  refine (measureGap_of_standard V.zfc ?_).mpr h
  intro w hw
  rw [V.only_omega hw]
  exact V.standard

include r

theorem Ruler.project_spec :
    V.model.SatisfiesSentence projectGap ↔
      ∃ a b, V.addsAt V.haarNull a ∧ V.addsAt V.nullForAll b ∧ V.model.mem a b := by
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro h
    let ρ := Definable.nilEnv V.w
    obtain ⟨w,P,a,b,hw,p,m,n,l⟩ := (projectGap_sat_l V.pairing V.extensional ρ).mp (h ρ.free)
    obtain rfl := V.only_omega hw
    have e : P = V.P := V.extensional.eq_of_same_members P V.P fun x =>
      (p x).trans (V.windows.2.1 x).symm
    subst P
    exact ⟨a,b,(V.library_add a).mp m,(r.measure_add_iff b).mp n,l⟩
  rintro ⟨a,b,m,n,l⟩ f
  exact (projectGap_sat_l V.pairing V.extensional ⟨Fin.elim0,f⟩).mpr
    ⟨V.w,V.P,a,b,V.windows.1,V.windows.2.1,(V.library_add a).mpr m,
      (r.measure_add_iff b).mpr n,l⟩

theorem Ruler.project_iff (m : V.hasMeasure cantorHaar) :
    V.model.SatisfiesSentence projectGap ↔ V.model.SatisfiesSentence cardinalGap :=
  ⟨fun h => (r.separation_iff.mpr ⟨m,r.project_spec.mp h⟩).satisfies,
    fun h => r.project_spec.mpr (V.strict_of_cardinalGap h).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
