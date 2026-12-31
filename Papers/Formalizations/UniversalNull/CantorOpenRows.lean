import Formalizations.UniversalNull.CantorWindows
import Formalizations.UniversalNull.CodedOpen

/-! Read an internal family of clopens as an open set, and recover
all its internal points. Conversely every internal open has such a
presentation closed under binary joins. -/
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

variable {M : Structure.{u}}

theoremₛ collect_window_rows (Z : M.Models ZFC) (P C S : M.Domain) :
    ∃ I X, (∀ W, M.mem W I ↔ M.mem W C ∧ M.mem W S) ∧
      ∀ x, M.mem x X ↔ M.mem x P ∧ ∃ W, M.mem W I ∧ M.mem x W := by
  obtainₛ I,i' := ⟪W ∈ C | W ∈ S⟫
  obtainₛ X,g := ⟪x ∈ P | ∃ W ∈ I, x ∈ W⟫
  exact ⟨I,X,i',g⟩

theoremₛ subordinate_windows (Z : M.Models ZFC) (C X : M.Domain) :
    ∃ S, ∀ W, M.mem W S ↔ M.mem W C ∧ M.MemberSubset W X := by
  obtainₛ S,e := ⟪W ∈ C | W ⊆ X⟫
  exact ⟨S,e⟩

variable (U : StandardWorld.{u})

def StandardWorld.openTrace (O : Set Bits) (X : U.model.Domain) : Prop :=
  ∀ x, U.model.mem x U.P → (U.read x ∈ O ↔ U.model.mem x X)

theorem StandardWorld.read_open (S : U.model.Domain) :
    ∃ X, CantorMass.Open_d U.model U.w U.P X ∧ U.openTrace (U.openRow S) X := by
  obtain ⟨I,X,e,g⟩ := collect_window_rows U.zfc U.P U.C S
  refine ⟨X,⟨fun x h => ((g x).mp h).1,?_⟩,?_⟩
  · intro x h
    obtain ⟨_,W,k,m⟩ := (g x).mp h
    obtain ⟨n,a,b⟩ := (CantorMass.open_of_clopen
      (U.window_clopen ((e W).mp k).1)).2 x m
    exact ⟨n,a,fun y p q => (g y).mpr ⟨p,W,k,b y p q⟩⟩
  intro x h
  rw [U.open_mem,g,and_iff_right h]
  constructor
  · rintro ⟨W,m,t⟩
    exact ⟨_,(e _).mpr ⟨U.win_mem W,m⟩,(U.win_trace h _).mp t⟩
  rintro ⟨W,k,p⟩
  obtain ⟨m,t⟩ := (e W).mp k
  obtain ⟨V,rfl⟩ := U.ordinary_window m
  exact ⟨V,t,(U.win_trace h V).mpr p⟩

theorem StandardWorld.write_open {X} (g : CantorMass.Open_d U.model U.w U.P X) :
    ∃ S, U.basisRow S ∧ U.openTrace (U.openRow S) X ∧
      ∀ W, W ∈ U.traceRow S ↔ U.model.MemberSubset (U.win W) X := by
  obtain ⟨S,e⟩ := subordinate_windows U.zfc U.C X
  have m (W : Window) : W ∈ U.traceRow S ↔ U.model.MemberSubset (U.win W) X :=
    (e _).trans (and_iff_right (U.win_mem _))
  refine ⟨S,⟨(m _).mpr ?_,?_⟩,?_,m⟩
  · rw [U.empty_window]
    exact fun x h => (U.windows.2.2.1 x h).elim
  · intro W a V b
    exact (m _).mpr fun i h => (((U.join_iff _ _ _).mpr rfl i).mp h).elim
      ((m W).mp a i) ((m V).mp b i)
  intro x h
  rw [U.open_mem]
  refine ⟨fun ⟨W,a,b⟩ => (m W).mp a x ((U.win_trace h _).mp b),?_⟩
  intro k
  obtain ⟨n,a,i⟩ := g.2 _ k
  obtain ⟨W,t⟩ := CantorMass.tube U.zfc U.P n x
  obtain ⟨V,rfl⟩ := U.clopen_window (CantorMass.clopen_tube a t)
  exact ⟨V,(m V).mpr (fun y b => i _ ((t y).mp b).1 ((t y).mp b).2),
    (U.win_trace h V).mpr ((t x).mpr ⟨h,CantorMass.agree_self _ _⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
