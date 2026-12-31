import Formalizations.UniversalNull.StandardFinite
import Formalizations.UniversalNull.StandardCells

/-! Match the existing CantorMass predicates of the countable
support library. Its agreement of length n+1 is agreement through bit n. -/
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

variable (U : StandardWorld.{u})

theorem StandardWorld.agree_iff (n : ℕ) (x y : U.model.Domain) :
    CantorMass.Agree_d U.model (U.nat n) x y ↔
      restrictBits n (U.read x) = restrictBits n (U.read y) := by
  have e i : (U.model.mem (U.nat i) x ↔ U.model.mem (U.nat i) y) ↔
      U.read x i = U.read y i := by
    rw [← U.digit,← U.digit,← Bool.eq_iff_iff]
  constructor
  · intro h
    exact funext fun i => (e i.val).mp (h _ (U.lt_check i.isLt))
  intro h i a
  obtain ⟨m,b,rfl⟩ := U.check_cases a
  exact (e m).mpr (congrFun h ⟨m,b⟩)

theorem StandardWorld.window_clopen {X} (m : U.model.mem X U.C) :
    CantorMass.Clopen_d U.model U.w U.P X := by
  obtain ⟨s,i,a,g⟩ := U.windows.2.2.2.2.2.1 _ m
  obtain ⟨n,rfl⟩ := U.ordinary_nat a
  refine ⟨s,_,U.check_mem (n+1),fun x hx y hy e => ?_⟩
  have k := (U.prefix_eq n x y).mpr (mem_prefixCell.mp ((U.agree_iff _ _ _).mp e))
  exact (g _ (s _ hx) _ hy k).mp hx

theorem StandardWorld.clopen_window {X} (h : CantorMass.Clopen_d U.model U.w U.P X) :
    ∃ W, X = U.win W := by
  obtain ⟨s,n,hn,d⟩ := h
  apply U.from_determined s
  refine ⟨n,hn,fun x hx y hy e => ?_⟩
  exact ⟨fun a => d _ a _ hy e.2,fun b => d _ b _ hx (CantorMass.flip e.2)⟩

theorem StandardWorld.clopen_iff (X) :
    CantorMass.Clopen_d U.model U.w U.P X ↔ U.model.mem X U.C := by
  refine ⟨fun h => ?_,U.window_clopen⟩
  obtain ⟨W,rfl⟩ := U.clopen_window h
  exact U.win_mem W

theorem StandardWorld.win_subset (W V : Window) :
    U.model.MemberSubset (U.win W) (U.win V) ↔ W ≤ V :=
  ⟨U.win_mono,fun h i k =>
    (U.win_spec V i).mpr ((U.win_spec W i).mp k |>.imp_right fun a => h a)⟩

theorem StandardWorld.trace_subset {X Y}
    (s : U.model.MemberSubset X U.P) :
    U.traceBits X ⊆ U.traceBits Y ↔ U.model.MemberSubset X Y := by
  refine ⟨fun k i m => (U.trace_mem (s i m) Y).mp (k ⟨i,s i m,m,rfl⟩),?_⟩
  rintro k _ ⟨i,p,m,rfl⟩
  exact ⟨i,p,k i m,rfl⟩

theorem StandardWorld.win_trace {i} (m : U.model.mem i U.P) (W : Window) :
    U.read i ∈ W ↔ U.model.mem i (U.win W) :=
  (and_iff_right m).symm.trans (U.win_spec W i).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
