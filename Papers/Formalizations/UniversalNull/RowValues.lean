import Formalizations.UniversalNull.OuterLanguage
import Formalizations.UniversalNull.ReadProbability

/-! The membership values of a set of clopens satisfy the exact
join and budget conditions below an arbitrary Boolean condition. -/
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

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

variable {X : RealFamily B} {t S : Name B} {j : ℕ}

def readRow (S : Name B) (W : Window) := Name.mem (windowName B W) S

def writeRow (R : Window → B) := printRows (windowName B) R

theorem read_write_row (R : Window → B) : readRow (writeRow R) = R :=
  funext ((window_separated B).row R)

theorem under_given (k : Reads b P) :
    Under v (fun U => P U → T U) ↔ Under (v ⊓ b) T := by
  refine ⟨fun h U t => ?_,fun h U e g => h U ((U.inf _ _).mpr ⟨e,(k U).mpr g⟩)⟩
  obtain ⟨a,l⟩ := (U.inf _ _).mp t
  exact h U a ((k U).mp l)

theorem under_window (h : ∀ x : Name B, Visible (fun U => R U (U.proj x))) :
    Under v (fun U => ∀ x, U.model.mem x (U.proj (clopenName B)) → R U x) ↔
      ∀ W, Under v (fun U => R U (U.proj (windowName B W))) :=
  under_packet _ h

theorem under_index (h : ∀ x : Name B, Visible (fun U => R U (U.proj x))) :
    Under v (fun U => ∀ x, U.model.mem x (U.proj omegaPacket) → R U x) ↔
      ∀ n, Under v (fun U => R U (U.proj (checkNat n))) :=
  under_packet _ h

theorem under_power (h : ∀ x : Name B, Visible (fun U => R U (U.proj x))) :
    Under v (fun U => ∀ x, U.model.mem x (U.proj (powerName B)) → R U x) ↔
      ∀ x, Under v (fun U => R U (U.proj (bitSet x))) :=
  under_family _ h

macro "across_windows " x:ident : tactic => `(tactic|
  (rw [under_window (by intro; visible_names)]
   apply forall_congr'
   intro $x:ident))

theorem join_closed_value (v : B) (S : Name B) :
    Under v (fun U => JoinClosed_d U.model (U.proj (clopenName B)) (U.proj S)) ↔
      ∀ W V, v ⊓ readRow S W ⊓ readRow S V ≤ readRow S (W ⊔ V) := by
  unfold JoinClosed_d JoinCell_d
  across_windows W
  across_windows V
  rw [under_window (by intro; visible_names)]
  have e (T : Window) :
      Under v (fun U => U.model.mem (U.proj (windowName B W)) (U.proj S) →
        U.model.mem (U.proj (windowName B V)) (U.proj S) →
        U.model.mem (U.proj (windowName B T)) (U.proj S)) ↔
      v ⊓ readRow S W ⊓ readRow S V ≤ readRow S T := by
    rw [under_given (Reads.mem _ _),under_given (Reads.mem _ _),under_iff (Reads.mem _ _)]
    rfl
  refine ⟨fun h => (e _).mp fun U k => h _ U k (U.join_cell W V),fun h T U k g => ?_⟩
  have t := (U.join_iff _ _ _).mp g
  subst T
  exact (e _).mpr h U k

theorem row_small_value (v : B) (t S : Name B) (j : ℕ) :
    Under v (fun U => RowSmall_d U.model (U.proj (clopenName B))
      (U.proj (rationalName B)) (U.proj (halfName B))
      (U.proj t) (U.proj (checkNat j)) (U.proj S)) ↔
      ∀ W, v ⊓ readRow S W ≤ (readCuts t).bounds.allow j W := by
  unfold RowSmall_d BudgetTest_d
  across_windows W
  exact (under_given (Reads.mem (windowName B W) S)).trans (under_iff (budget_read t j W))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
