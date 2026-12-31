import Formalizations.UniversalNull.ProbabilityLanguage
import Formalizations.UniversalNull.ResidualReading
import Formalizations.UniversalNull.RationalNames

/-! Read and write the rational comparison tables as sets of
ordered pairs in the full name hierarchy. -/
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

variable {t : Name B}

def readCuts (f : Name B) : CutTable B where
  val W q := edgeValue f (windowName B W) (ratName B q)

def CutTable.write (s : CutTable B) : Name B :=
  gridName (windowName B) (ratName B) s.val

theorem CutTable.read_write (s : CutTable B) : readCuts s.write = s := by
  have e : (readCuts s.write).val = s.val := by
    funext W q
    exact value_unique (edge_read _ _ _)
      (grid_read (window_separated B) (SeparatedNames.letter B ℚ) s.val W q)
  cases s
  exact congrArg CutTable.mk e

theorem cut_entry (t : Name B) (W : Window) (q : ℚ) :
    OnStone (fun U => EdgeRel_d U.model (U.proj t) (U.proj (windowName B W))
      (U.proj (ratName B q))) (fun w => (readCuts t).profile w W q) :=
  OnStone.from_read (edge_read _ _ _)

theorem Viewer.precision_unique (n : ℕ) :
    ∀ U : Viewer B, ∀ r, U.model.mem r (U.proj (rationalName B)) →
      (EdgeRel_d U.model (U.proj (halfName B)) (U.proj (checkNat n)) r ↔
        r = U.proj (ratName B (precision n))) := by
  rat_view r
  intro U
  rw [U.half_iff,U.rat_eq]
  exact eq_comm

theorem budget_read (t : Name B) (n : ℕ) (W : Window) :
    Reads ((readCuts t).bounds.allow n W)
      (fun U => BudgetTest_d U.model (U.proj (rationalName B)) (U.proj (halfName B))
        (U.proj t) (U.proj (checkNat n)) (U.proj (windowName B W))) := by
  apply (edge_read t (windowName B W) (ratName B (precision n))).congr
  intro U
  refine ⟨fun h => ⟨_,Viewer.rat_in U _,(Viewer.half_iff U _ _).mpr rfl,h⟩,?_⟩
  rintro ⟨r,g,k,h⟩
  rwa [(Viewer.precision_unique n U r g).mp k] at h

theorem stone_rat {d : Point B → ℚ → Prop}
    (h : ∀ x : Name B, Visible (fun U => R U (U.proj x)))
    (g : ∀ i, OnStone (fun U => R U (U.proj (ratName B i))) (fun w => d w i)) :
    OnStone (fun U => ∀ x, U.model.mem x (U.proj (rationalName B)) → R U x)
      (fun w => ∀ i, d w i) :=
  OnStone.packet_all _ h g

theorem stone_window {d : Point B → Window → Prop}
    (h : ∀ x : Name B, Visible (fun U => R U (U.proj x)))
    (g : ∀ i, OnStone (fun U => R U (U.proj (windowName B i))) (fun w => d w i)) :
    OnStone (fun U => ∀ x, U.model.mem x (U.proj (clopenName B)) → R U x)
      (fun w => ∀ i, d w i) := by
  letI := countable_windows
  exact OnStone.packet_all _ h g

macro "read_rat " x:ident : tactic => `(tactic|
  (apply stone_rat
   · intro; visible_names
   intro $x:ident))

macro "read_window " x:ident : tactic => `(tactic|
  (apply stone_window
   · intro; visible_names
   intro $x:ident))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
