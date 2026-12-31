import Formalizations.UniversalNull.StandardWindows

/-! A world carries no extra choice of points or measurable tests.
Its structure determines the window family and the two null tests. -/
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

variable {M : Structure.{u}} {Z : M.Models ZFC}
  {w P C E C' : M.Domain}

open YesMetaZFC.SetTheory.Internal

theorem window_transfer (Z : M.Models ZFC) (s : Omega_std_d (M := M) w)
    (u : Windows_d M w P C E) (v : Windows_d M w P C' E) :
    M.MemberSubset C C' := by
  let U : StandardWorld := ⟨M,Z,w,P,C,E,u,s⟩
  let V : StandardWorld := ⟨M,Z,w,P,C',E,v,s⟩
  have e (W : Window) : U.win W = V.win W := by
    apply Z.1.eq_of_same_members
    intro i
    exact (U.win_spec W i).trans (V.win_spec W i).symm
  intro X h
  obtain ⟨W,rfl⟩ := U.ordinary_window (T := X) h
  rw [e]
  exact V.win_mem W

theorem StandardWorld.model_inj : Function.Injective (@StandardWorld.model.{u}) := by
  rintro ⟨M,z,w,P,C,E,u,s⟩ ⟨N,t,a,B,D,F,v,b⟩ h
  change M = N at h
  subst N
  have m : w = a := z.1.eq_of_same_members w a fun x =>
    ⟨u.1.2 _ v.1.1 x,v.1.2 _ u.1.1 x⟩
  subst a
  have p : P = B := z.1.eq_of_same_members P B fun x =>
    (u.2.1 _).trans (v.2.1 _).symm
  subst B
  have r : E = F := z.1.eq_of_empty_l u.2.2.1 v.2.2.1
  subst F
  have k : C = D := z.1.eq_of_same_members C D fun x =>
    ⟨window_transfer z s u v x,window_transfer z s v u x⟩
  subst D
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
