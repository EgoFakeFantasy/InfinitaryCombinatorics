import Formalizations.UniversalNull.RigidCovers
import Formalizations.UniversalNull.RigidLaws

/-! The two decoded predicates quantify over the full power set and
every atomless Borel probability, with ordinary outer measure. -/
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

variable {U : Viewer Prop}

variable (r : Ruler U.toWorld)

theorem Ruler.all_laws_test (X : U.model.Domain) :
    AllLaws_d U.model (U.proj omegaPacket) (U.proj (powerName Prop))
      (U.proj (clopenName Prop)) (U.proj (windowName Prop ⊥)) r.D r.L r.A r.z r.o r.d X ↔
      U.model.MemberSubset X (U.proj (powerName Prop)) ∧
      universalIdeal.Small (· ∈ U.traceBits X) := by
  apply and_congr_right
  intro s
  refine Iff.trans (b := AllCutNull (U.traceBits X)) ?_ (allCutNull_iff _)
  constructor
  · intro k T g
    obtain ⟨t,rfl⟩ := r.write_law T
    exact ((r.outer_test t X).mp (k _ ((r.probability_test t).mpr g))).2
  intro k t h
  exact (r.outer_test t X).mpr ⟨s,k _ ((r.probability_test t).mp h)⟩

def Viewer.codesIdeal (N : U.model.Domain) (L : SetIdeal Bits) :=
  ∀ X, U.model.mem X N ↔ U.model.MemberSubset X (U.proj (powerName Prop)) ∧
    L.Small (· ∈ U.traceBits X)

theorem Ruler.decoded_ideals {t N K : U.model.Domain}
    (p : Probability_d U.model (U.proj omegaPacket) (U.proj (powerName Prop))
      (U.proj (clopenName Prop)) r.D r.L r.A r.z r.o r.d t)
    (h : FairTest_d U.model (U.proj omegaPacket) (U.proj (clopenName Prop)) r.D r.d t)
    (k : MeasureIdeals_d U.model (U.proj omegaPacket) (U.proj (powerName Prop))
      (U.proj (clopenName Prop)) (U.proj (windowName Prop ⊥))
      r.D r.L r.A r.z r.o r.d t N K) :
    U.codesIdeal N haarIdeal ∧ U.codesIdeal K universalIdeal := by
  have e := (fair_cuts_iff _).mp ⟨(r.probability_test t).mp p,(r.fair_test t).mp h⟩
  refine ⟨fun X => (k.1 X).trans ?_,fun X => (k.2 X).trans (r.all_laws_test X)⟩
  have t₀ := r.outer_test t X
  exact t₀.trans (and_congr_right' (by rw [e,cutOuter_iff]; rfl))

theorem Viewer.codesIdeal.entry {L : SetIdeal Bits} {N : U.model.Domain}
    (h : U.codesIdeal N L) (A : Set Bits) : U.model.mem (U.storeSet A) N ↔ L.Small (· ∈ A) := by
  rw [h,Viewer.trace_store,and_iff_right (Viewer.store_sub U A)]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
