import Formalizations.UniversalNull.PlainSubsets
import Formalizations.UniversalNull.InternalWindows

/-! Uniqueness of the real space, the family of windows and the empty
window for an arbitrary witness in the ordinary interpretation. -/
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

variable (U : Viewer Prop) {J : Type}

theorem Viewer.windows_closed {C : U.model.Domain}
    (h : Windows_d U.model (U.proj omegaPacket) (U.proj (powerName Prop)) C
      (U.proj (windowName Prop ⊥))) :
    WindowClosure (fun W => U.model.mem (U.proj (windowName Prop W)) C) := by
  obtain ⟨_,_,_,z,_,_,a,b,c⟩ := h
  refine ⟨z,?_,?_,?_⟩
  · intro n
    obtain ⟨t,m,e⟩ := a _ (U.check_mem n)
    have g := U.extensional.eq_of_same_members t _ fun y =>
      (e y).trans ((U.bit_cell n y).symm)
    exact g ▸ m
  · intro W w
    obtain ⟨t,m,e⟩ := b _ w
    have g := U.extensional.eq_of_same_members t _ fun y =>
      (e y).trans ((U.opp_cell W y).symm)
    exact g ▸ m
  intro W V w v
  obtain ⟨t,m,e⟩ := c _ w _ v
  have g := U.extensional.eq_of_same_members t _ fun y =>
    (e y).trans ((U.join_cell W V y).symm)
  exact g ▸ m

theorem Viewer.from_determined {X : U.model.Domain}
    (sub : U.model.MemberSubset X (U.proj (powerName Prop)))
    (d : Determined_d U.model (U.proj omegaPacket) (U.proj (powerName Prop)) X) :
    ∃ W, X = U.proj (windowName Prop W) := by
  obtain ⟨i,hi,g⟩ := d
  obtain ⟨n,rfl⟩ := U.ordinary_nat hi
  obtain ⟨W,_,e⟩ := (U.windows_closed U.windows).realizes (U.traceBits X) n
    (fun x y k => g _ (U.real_mem x) _ (U.real_mem y) ((U.real_prefix n x y).mpr k))
  exact ⟨W,U.trace_injective sub (U.window_sub _) (e.symm.trans (U.trace_windowName W).symm)⟩

theorem Viewer.unique_clopens {C : U.model.Domain}
    (h : Windows_d U.model (U.proj omegaPacket) (U.proj (powerName Prop)) C
      (U.proj (windowName Prop ⊥))) : C = U.proj (clopenName Prop) := by
  refine U.extensional.eq_of_same_members _ _ fun X => ⟨?_,?_⟩
  · intro a
    obtain ⟨s,d⟩ := h.2.2.2.2.2.1 X a
    obtain ⟨W,rfl⟩ := U.from_determined s d
    exact packet_in U (windowName Prop) W
  intro k
  obtain ⟨W,rfl⟩ := U.ordinary_window k
  exact (U.windows_closed h).all W

theorem Viewer.windows_rigid {w P C E : U.model.Domain} (h : Windows_d U.model w P C E) :
    w = U.proj omegaPacket ∧ P = U.proj (powerName Prop) ∧
    C = U.proj (clopenName Prop) ∧ E = U.proj (windowName Prop ⊥) := by
  have e : w = U.proj omegaPacket := U.extensional.eq_of_same_members _ _ fun x =>
    ⟨h.1.2 _ U.omega_packet.1 x,U.omega_packet.2 _ h.1.1 x⟩
  subst w
  have p : P = U.proj (powerName Prop) := U.extensional.eq_of_same_members _ _ fun x =>
    (h.2.1 x).trans (U.powerName_power x).symm
  subst P
  have z := U.extensional.eq_of_empty_l h.2.2.1 U.empty_window
  subst E
  exact ⟨rfl,rfl,U.unique_clopens h,rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
