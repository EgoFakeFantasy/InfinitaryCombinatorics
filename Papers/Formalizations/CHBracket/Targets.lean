import Formalizations.CHBracket.ClosedLift
import Formalizations.CHBracket.RowFamilies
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

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

variable {M} (p : M.Star) (K : Coordinates M.Later) (L : Layout K.schedule)
  (v : OmegaOne → Tests → B κ)

class Targets (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  names : M.Enumerates (Tests → B κ)
  targets : ∀ (F : Tests → Set Z),
    M.Allows₂ (fun (e : Tests → B κ) z => ⨆ V, e V ⊓ within z (F V))

theorem targets (M : Hull κ) [HasHulls κ] :
    ∀ᶠ N in fine M.inaccessible, N.Targets (κ := κ) := by
  have : Countable Test := countable_tests
  have sz : #Tests < κ := M.power_small (mk_le_aleph0.trans_lt M.unc)
    (mk_le_aleph0.trans_lt M.unc)
  have p : #(Set Z) < κ := by rw [mk_set]; exact M.limit.isStrongPrelimit M.z_size
  have d := M.function_size sz M.algebra_size
  have u : ∀ᶠ N in fine M.inaccessible, ∀ (F : Tests → Set Z),
      N.Allows₂ (fun (e : Tests → B κ) z => ⨆ V, e V ⊓ within z (F V)) :=
    fine_all _ (M.power_small sz p).le fun _ => fine_map₂ _ d M.signal_size _
  filter_upwards [enumerates M.inaccessible d,u] with N t a
  exact ⟨t,a⟩

variable [M.Prepared]

def target (η : OmegaOne) (i : Stage κ) : B κ :=
  ⨆ V, v η V ⊓ within (M.label p K i) (range (L.code V))

theorem target_rows [M.Basic] [M.Signals] [M.Targets] :
    M.Listed (target p K L v) :=
  ((Targets.names (M := M)).constants v).map₂
    (g := fun (e : Tests → B κ) z => ⨆ V, e V ⊓ within z (range (L.code V)))
    (M.label_good p K).repeated (Targets.targets (M := M) (fun V => range (L.code V)))

theorem target_good [M.Basic] [M.Signals] [M.Targets] (η) : M.Good (target p K L v η) :=
  (target_rows p K L v).good η

theorem target_dense [M.Basic] [M.Signals] [M.ClosedEvents] (hv : PartitionName v) (η : OmegaOne) (d : P κ) (hd : d ≤ p.base) :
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
  exact ⟨q,e.le.trans ad,sub,(M.lift_and one two).trans (M.respects
    (Eventually.of_forall fun _ => le_iSup_of_le V le_rfl))⟩

theorem target_at (hv : PartitionName v) (η : OmegaOne) (i : Stage κ) (V : Tests) :
    target p K L v η i ⊓ v η V ≤ within (M.label p K i) (range (L.code V)) := by
  rw [target,iSup_inf_eq]
  refine iSup_le fun U => ?_
  by_cases h : U = V
  · subst U
    exact inf_le_of_left_le inf_le_right
  exact le_trans (le_trans (inf_le_inf_right _ inf_le_left) (hv.2 η U V h).le) bot_le

theorem test_partition (M : Hull κ) :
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

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
