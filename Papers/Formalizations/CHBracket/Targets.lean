import Formalizations.CHBracket.ClosedLift
import Formalizations.CHBracket.Tests
import Formalizations.CHBracket.Collapse

/-!
# Dense coded targets

The same partition of the ground model assigns test sequences to
all stages of the vertex construction. Each assigned sequence can be
realized by a triangular change of tail coordinates.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

variable {M} (p : M.Star) (K : Coordinates M.Later) (L : Layout K.schedule)
  (v : OmegaOne → Tests → B κ)

def target (η : OmegaOne) (i : Stage κ) : B κ :=
  ⨆ V, v η V ⊓ within (M.label p K i) (range (L.code V))

theorem target_dense (hv : PartitionName v) (η : OmegaOne) (d : P κ) (hd : d ≤ p.base) :
    ∃ q : M.Star, q.base ≤ d ∧ q ≤ p ∧ cone q ≤ M.H (target p K L v η) := by
  have cover : cone d ≤ ⨆ V, v η V := le_top.trans_eq (hv.1 η).symm
  obtain ⟨a,ad,V,fixed⟩ := cone_le_iSup_iff.mp cover d le_rfl
  have ap := ad.trans hd
  obtain ⟨f,ch,fix,ran⟩ := (K.lift_tri (L.code_iterated V)).thin
    (U := K.support) (fun i h x => K.outside _ _ i h)
  obtain ⟨q,l,e,val⟩ := (p.rebase ap).trim K.count (f := fun _ => f)
    (ch.cont.comp continuous_snd) (fun _ => ch) (fun _ => fix)
  have sub := l.trans (rebase_le ap)
  have one : cone q ≤ M.H (fun _ => v η V) := by
    rw [M.constant_event,M.base_iff,e]
    exact fixed
  have two : cone q ≤ M.H (fun i => within (M.label p K i) (range (L.code V))) := by
    apply M.closed_label K sub (isCompact_range (L.code_cont V)).isClosed
    intro x y
    rw [lift_comp l (rebase_le ap),lift_rebase,val]
    obtain ⟨z,hz⟩ := ran (mem_range_self y)
    rw [← hz,Coordinates.lift,K.view_put]
    exact mem_range_self _
  exact ⟨q,e.le.trans ad,sub,(M.lift_and one two).trans (M.reflects.mpr
    (Eventually.of_forall fun _ => le_iSup_of_le V le_rfl))⟩

theorem target_at (hv : PartitionName v) (η : OmegaOne) (i : Stage κ) (V : Tests) :
    target p K L v η i ⊓ v η V ≤ within (M.label p K i) (range (L.code V)) := by
  rw [target,iSup_inf_eq]
  refine iSup_le fun U => ?_
  by_cases h : U = V
  · subst U
    exact inf_le_of_left_le inf_le_right
  exact le_trans (le_trans (inf_le_inf_right _ inf_le_left) (hv.2 η U V h).le) bot_le

theorem test_partition (M : MeasureAt κ) :
    ∃ v : OmegaOne → Tests → B κ, PartitionName v ∧
      ∀ V ν, (⨆ η : Ici ν, v η.val V) = ⊤ := by
  have : Countable Test := countable_tests
  have : Nonempty Tests := ⟨fun _ => ⟨fun _ => false,continuous_const⟩⟩
  have sz : #Tests < κ := M.power_small (mk_le_aleph0.trans_lt M.unc)
    (mk_le_aleph0.trans_lt M.unc)
  obtain ⟨v,h,freq⟩ := M.often sz
  refine ⟨v,h,fun V ν => top_unique ((freq V (Iio ν) (pred_countable ν)).ge.trans ?_)⟩
  exact iSup_le fun η => iSup_le fun hn =>
    le_iSup_of_le (⟨η,mem_Ici.mpr (le_of_not_gt (mt mem_Iio.mpr hn))⟩ : Ici ν) le_rfl

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
