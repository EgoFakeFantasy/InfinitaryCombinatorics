import Formalizations.UniversalNull.WindowValues

/-! All clopens are available in the model. The definition of the
basis does not quantify just over the external clopens. -/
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

theorem every_packet (f : J → Name B)
    (h : ∀ x : Name B, Visible (fun U => R U (U.proj x)))
    (t : ∀ i, ∀ U : Viewer B, R U (U.proj (f i))) (U : Viewer B) :
    ∀ x, U.model.mem x (U.proj (packet f)) → R U x :=
  (under_packet (v := ⊤) f (R := R) h).mpr (fun i V _ => t i V) U U.top

variable (U : Viewer B)

theorem Viewer.empty_window (x : U.model.Domain) :
    ¬ U.model.mem x (U.proj (windowName B ⊥)) := by
  intro a
  obtain ⟨t,rfl⟩ := U.all_bitSets (U.window_sub _ x a)
  exact (U.window_mem _ _).mp a

theorem Viewer.full_window :
    U.proj (windowName B ⊤) = U.proj (powerName B) := by
  refine U.extensional.eq_of_same_members _ _ fun x => ⟨U.window_sub ⊤ x,fun h => ?_⟩
  obtain ⟨t,rfl⟩ := U.all_bitSets h
  exact (U.window_mem _ _).mpr trivial

theorem Viewer.bit_cell (n : ℕ) :
    BitCell_d U.model (U.proj (powerName B)) (U.proj (checkNat n))
      (U.proj (windowName B (bitWindow n true))) := by
  intro x
  by_cases h : U.model.mem x (U.proj (powerName B))
  · obtain ⟨t,rfl⟩ := U.all_bitSets h
    rw [and_iff_right h,U.window_mem,U.bit_mem]
    rfl
  exact iff_of_false (fun k => h (U.window_sub _ _ k)) (fun k => h k.1)

theorem Viewer.opp_cell (W : Window) :
    OppCell_d U.model (U.proj (powerName B)) (U.proj (windowName B W))
      (U.proj (windowName B Wᶜ)) := by
  intro x
  by_cases h : U.model.mem x (U.proj (powerName B))
  · obtain ⟨t,rfl⟩ := U.all_bitSets h
    rw [and_iff_right h,U.window_mem,U.window_mem]
    rfl
  exact iff_of_false (fun k => h (U.window_sub _ _ k)) (fun k => h k.1)

theorem Viewer.windows :
    Windows_d U.model (U.proj omegaPacket) (U.proj (powerName B)) (U.proj (clopenName B))
      (U.proj (windowName B ⊥)) := by
  refine ⟨U.omega_packet,U.powerName_power,U.empty_window,packet_in U _ ⊥,?_,?_,?_,?_,?_⟩
  · rw [← U.full_window]
    exact packet_in U _ ⊤
  · exact every_packet (windowName B)
      (R := fun V W => V.model.MemberSubset W (V.proj (powerName B)) ∧
        Determined_d V.model (V.proj omegaPacket) (V.proj (powerName B)) W)
      (by intro W; unfold Determined_d SamePrefix_d; visible_names)
      (fun W V => ⟨V.window_sub W,V.determined W⟩) U
  · exact every_packet (checkNat : ℕ → Name B)
      (R := fun V n => ∃ W, V.model.mem W (V.proj (clopenName B)) ∧
        BitCell_d V.model (V.proj (powerName B)) n W)
      (by intro n; unfold BitCell_d; visible_names)
      (fun i V => ⟨_,packet_in V (windowName B) _,V.bit_cell i⟩) U
  · exact every_packet (windowName B)
      (R := fun V W => ∃ T, V.model.mem T (V.proj (clopenName B)) ∧
        OppCell_d V.model (V.proj (powerName B)) W T)
      (by intro W; unfold OppCell_d; visible_names)
      (fun W V => ⟨_,packet_in V (windowName B) _,V.opp_cell W⟩) U
  exact every_packet (windowName B)
    (R := fun V W => ∀ T, V.model.mem T (V.proj (clopenName B)) →
      ∃ S, V.model.mem S (V.proj (clopenName B)) ∧ JoinCell_d V.model W T S)
    (by intro W; unfold JoinCell_d; visible_names)
    (fun W => every_packet (windowName B)
      (R := fun V T => ∃ S, V.model.mem S (V.proj (clopenName B)) ∧
        JoinCell_d V.model (V.proj (windowName B W)) T S)
      (by intro T; unfold JoinCell_d; visible_names)
      (fun T V => ⟨_,packet_in V (windowName B) _,V.join_cell W T⟩)) U

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
