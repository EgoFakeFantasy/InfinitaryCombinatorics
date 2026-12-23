import Formalizations.UniversalNull.ReadCutLaws

/-! The final law can be any internal set of pairs. Under an
arbitrary condition its internal validity is exactly the residual
validity used for the analytical construction. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

def Viewer.probability (U : Viewer B) (t : U.model.Domain) :=
  Probability_d U.model (U.proj omegaPacket) (U.proj (powerName B)) (U.proj (clopenName B))
    (U.proj (rationalName B)) (U.proj (ltName B)) (U.proj (sumName B))
    (U.proj (ratName B 0)) (U.proj (ratName B 1)) (U.proj (halfName B)) t

def Viewer.fair (U : Viewer B) (t : U.model.Domain) :=
  FairTest_d U.model (U.proj omegaPacket) (U.proj (clopenName B))
    (U.proj (rationalName B)) (U.proj (halfName B)) t

theorem diffuse_test_read (t : Name B) :
    OnStone (fun U => DiffuseTest_d U.model (U.proj omegaPacket)
      (U.proj (clopenName B)) (U.proj (rationalName B)) (U.proj (halfName B)) (U.proj t))
      (fun w => ∀ j, ∃ k, ∀ W, Narrow k W → (readCuts t).profile w W (precision j)) := by
  unfold DiffuseTest_d ThinCell_d SamePrefix_d BudgetTest_d
  apply OnStone.packet_all checkNat
  · intro; visible_names
  intro j
  apply OnStone.packet_ex checkNat
  · intro; visible_names
  intro k
  read_window W
  exact (OnStone.const fun U => U.thin_iff k W).imp (OnStone.from_read (budget_read t j W))

theorem fair_test_read (t : Name B) :
    OnStone (fun U => U.fair (U.proj t))
      (fun w => ∀ j, ∀ W, Narrow j W → (readCuts t).profile w W (precision j)) := by
  unfold Viewer.fair FairTest_d ThinCell_d SamePrefix_d BudgetTest_d
  apply OnStone.packet_all checkNat
  · intro; visible_names
  intro j
  read_window W
  exact (OnStone.const fun U => U.thin_iff j W).imp (OnStone.from_read (budget_read t j W))

theorem probability_read (t : Name B) :
    OnStone (fun U => U.probability (U.proj t))
      (fun w => CutValid ((readCuts t).profile w)) := by
  unfold Viewer.probability Probability_d CutValid
  refine OnStone.conj ?_ (OnStone.conj ?_ ((sums_read t).conj (diffuse_test_read t)))
  · unfold UnitCut_d
    read_window W
    exact unit_cut_read t W
  read_rat q
  apply OnStone.iff
  · exact (cut_entry t ⊤ q).congr (fun U => by rw [U.full_window]) (fun _ => Iff.rfl)
  exact OnStone.const fun U => by rw [U.lt_iff,not_lt]

theorem probability_iff (t : Name B) (v : B) :
    Under v (fun U => U.probability (U.proj t)) ↔ (readCuts t).Valid v :=
  (probability_read t).under

def haarName (B : Type u) [CompleteBooleanAlgebra B] := (CutTable.fixed B cantorHaar).write

theorem haar_name_valid (B : Type u) [CompleteBooleanAlgebra B] :
    Under ⊤ (fun U : Viewer B => U.probability (U.proj (haarName B))) := by
  haveI : NoAtoms cantorHaar := fairLaw.diffuse
  rw [probability_iff,haarName,CutTable.read_write]
  exact CutTable.fixed_valid _ _

theorem haar_name_fair (B : Type u) [CompleteBooleanAlgebra B] :
    Under ⊤ (fun U : Viewer B => U.fair (U.proj (haarName B))) := by
  apply (fair_test_read _).under.mpr
  refine Eventually.of_forall fun w _ j W h => ?_
  rw [haarName,CutTable.read_write,CutTable.fixed_profile,lawCuts_precision]
  exact narrow_haar j W h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
