import Formalizations.UniversalNull.GuardLists
import Formalizations.UniversalNull.HighExtension

/-! A positive set in the extension, with two successive bounds on the
sizes of the indexing sets. The first bound uses CH in the ground. -/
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
set_predicate GuardWindow_d / guardWindow_m () bound in M using J :=
  ⟪∃ w P C E D L A z o d t I F R K S X, StrictWindow_d(w,P,C,E,D,L,A,z,o,d,t,I,F) ∧
    LabelRows_d(w,I,R) ∧ LabelRows_d(I,K,S) ∧ X ⊆ P ∧
    Formula.satisfies_cardinalLessOrEqual_iff(X,K) ∧ ¬ Outer_d(w,P,C,E,D,d,t,X)⟫
end

def guardWindow : Sentence := ⟨guardWindow_m,guardWindow_m_freeClosed⟩

theorem guard_window_of {B : Type} [CompleteBooleanAlgebra B]
    (index : IndexedSeparation B (Set ℕ))
    (first : ∀ U : Viewer B, ∃ R,
      LabelRows_d U.model (U.proj omegaPacket) (U.proj (labelsName B (Set ℕ))) R)
    (guarded : PositiveArray B GuardIndex) :
    Boolean.sentence B guardWindow = ⊤ := by
  obtain ⟨g,s⟩ := guard_lists
  apply top_unique
  apply Boolean.le_of_points
  intro U _
  apply (U.sentence_iff _).mp
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain ⟨R,v⟩ := first U
  obtain ⟨F,w⟩ := index.witness U
  obtain ⟨X,k,b,t⟩ := guarded.internal U
  exact (guardWindow_sat_l (Viewer.modelPair U) U.extensional ⟨Fin.elim0,f⟩).mpr
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,F,_,_,_,X,w,v,Viewer.pair_table U s,k,b,t⟩

theorem set_guard_window (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    Boolean.sentence SetAlgebra guardWindow = ⊤ := by
  obtain ⟨a,r⟩ := countable_rows (J := Set ℕ) (by rw [mk_set_nat,ch])
  exact guard_window_of set_indexed (fun U => ⟨_,Viewer.label_rows U r⟩) set_positive_array

theorem StandardWorld.guard_bound (V : StandardWorld.{u})
    (h : V.model.SatisfiesSentence guardWindow) {κ δ}
    (one : V.model.IsHartogsNumber V.pairing κ V.w)
    (two : V.model.IsHartogsNumber V.pairing δ κ) :
    ∃ X, V.atMost X δ ∧ CantorMass.Positive_d V.pairing V.w V.P X := by
  rw [Structure.satisfiesSentence_iff] at h
  let ρ := Definable.nilEnv V.w
  obtain ⟨w,P,C,E,D,L,A,z,o,d,t,I,F,R,K,S,X,⟨win,g,p,f,_⟩,rows,step,sub,le,out⟩ :=
    (guardWindow_sat_l V.pairing V.extensional ρ).mp (h ρ.free)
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
  have y := (fair_cuts_iff _).mp ⟨(r.probability_test t).mp p,(r.fair_test t).mp f⟩
  have ik := rows.bound V.zfc V.windows.1 one
  have kd := V.into_hartogs two
  have upper := step.bound_infinite V.zfc V.windows.1
    (two.isCardinal (ZFC.models_zf_l V.zfc) V.pairing)
    (fun a => two.not_cardinalLessOrEqual V.kp (CantorMass.trans V.zfc a ik))
    (CantorMass.trans V.zfc ik kd) (CantorMass.trans V.zfc (V.into_hartogs one) kd)
  refine ⟨X,CantorMass.trans V.zfc le upper,(CantorMass.positive_iff V.zfc).mpr ⟨sub,?_⟩⟩
  exact fun h => out ((r.outer_iff y X).mpr ((V.library_null X).mp h))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
