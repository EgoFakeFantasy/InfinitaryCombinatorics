import Formalizations.UniversalNull.ScaleBudgets
import Formalizations.UniversalNull.StandardCells

/-! Bounded quantification with an arbitrary scale and a standard
omega. For the two-element interpretation every external law has a
code in this scale. -/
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

variable {U : StandardWorld.{u}}

variable (P : U.model.Domain → Prop)

theorem StandardWorld.forall_nat :
    (∀ i, U.model.mem i U.w → P i) ↔ ∀ n, P (U.nat n) := by
  refine ⟨fun h n => h _ (U.check_mem n),fun h x k => ?_⟩
  obtain ⟨n,rfl⟩ := U.ordinary_nat k
  exact h n

theorem StandardWorld.exists_nat :
    (∃ i, U.model.mem i U.w ∧ P i) ↔ ∃ n, P (U.nat n) := by
  refine ⟨?_,fun ⟨n,h⟩ => ⟨_,U.check_mem n,h⟩⟩
  rintro ⟨i,k,h⟩
  obtain ⟨n,rfl⟩ := U.ordinary_nat k
  exact ⟨n,h⟩

theorem StandardWorld.forall_clopen :
    (∀ W, U.model.mem W U.C → P W) ↔
      ∀ v, P (U.win v) := by
  refine ⟨fun h v => h _ (U.win_mem v),fun h x k => ?_⟩
  obtain ⟨v,rfl⟩ := U.ordinary_window k
  exact h v

theorem Ruler.forall_num (r : Ruler U) :
    (∀ z, U.model.mem z r.D → P z) ↔ ∀ q, P (r.num q) := by
  refine ⟨fun h q => h _ (r.num_mem q),fun h x k => ?_⟩
  obtain ⟨q,rfl⟩ := r.num_all k
  exact h q

def Ruler.cuts (r : Ruler U) (t : U.model.Domain) : LawCuts :=
  fun W q => EdgeRel_d U.model t (U.win W) (r.num q)

theorem Ruler.write_law {V : Viewer Prop} (r : Ruler V.toWorld) (T : LawCuts) :
    ∃ t, r.cuts t = T := by
  let J := {w : Window × ℚ // T w.1 w.2}
  obtain ⟨t,e⟩ := V.small_edges (fun j : J => V.toWorld.win j.val.1)
    (fun j => r.num j.val.2)
  refine ⟨t,?_⟩
  funext W q
  apply propext
  refine (e _ _).trans ⟨?_,fun h => ⟨⟨(W,q),h⟩,rfl,rfl⟩⟩
  rintro ⟨⟨⟨X,p⟩,h⟩,a,b⟩
  have d : W = X := V.toWorld.win_inj a
  have k : q = p := r.num_inj b
  rwa [d,k]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
