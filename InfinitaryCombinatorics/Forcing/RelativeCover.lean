import InfinitaryCombinatorics.Forcing.RelativeLinked
import InfinitaryCombinatorics.Forcing.StationaryMaster

/-! Read one digit by countably many alternatives in an intermediate
algebra. The list consists of names, not ground values. -/
namespace InfinitaryCombinatorics.Forcing
open Set

variable {A B C : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  [CompleteBooleanAlgebra C] {e : CompleteLatticeHom A B} {f : CompleteLatticeHom B C}

/-- The index and alphabet may have arbitrary cardinalities. -/
def CountableReading (e : CompleteLatticeHom A B) : Prop :=
  ∀ {I X : Type} [Nonempty X] {v : I → X → B}, PartitionName v →
    ∃ w : I × ℕ → X → A, PartitionName w ∧ ∀ i x, v i x ≤ e (⨆ n, w (i,n) x)

theorem CountableReading.comp (left : CountableReading e) (right : CountableReading f) :
    CountableReading (f.comp e) := by
  intro I X _ v hv
  obtain ⟨w,hw,hi⟩ := right hv
  obtain ⟨u,hu,lo⟩ := left hw
  let g (j : I × ℕ) := ((j.1,j.2.unpair.1),j.2.unpair.2)
  refine ⟨u ∘ g,⟨fun j => hu.1 (g j),fun j => hu.2 (g j)⟩,fun i x => ?_⟩
  apply (hi i x).trans
  apply OrderHomClass.mono f
  refine iSup_le fun n => (lo (i,n) x).trans (OrderHomClass.mono e (iSup_le fun k => ?_))
  exact le_iSup_of_le (Nat.pair n k) (by simp [g])

theorem event_of_reading {I X : Type} {v : I → X → B} {w : I × ℕ → X → A}
    (hv : PartitionName v) (hw : PartitionName w)
    (covers : ∀ i x, v i x ≤ e (⨆ k, w (i,k) x)) (i : I) (T : X → Prop) :
    e (⨅ k, event (w (i,k)) T) ≤ event (v i) T := by
  let a := ⨅ k, event (w (i,k)) T
  have eq : e a = ⨆ x, e a ⊓ v i x := by rw [← inf_iSup_eq,hv.1,inf_top_eq]
  refine eq.le.trans (iSup_le fun x => ?_)
  by_cases pos : e a ⊓ v i x = ⊥
  · exact pos.le.trans bot_le
  have nz : a ⊓ (⨆ k, w (i,k) x) ≠ ⊥ := by
    intro miss
    apply pos
    apply bot_unique
    exact (inf_le_inf_left _ (covers i x)).trans_eq
      ((map_inf e _ _).symm.trans ((congrArg e miss).trans (map_bot e)))
  rw [inf_iSup_eq] at nz
  obtain ⟨k,hk⟩ := positive_join nz
  have hit := event_of_compatible (T := T) hw hk (show a ≤ _ from iInf_le _ k)
  exact le_iSup_of_le x (le_iSup_of_le hit inf_le_right)


end InfinitaryCombinatorics.Forcing
