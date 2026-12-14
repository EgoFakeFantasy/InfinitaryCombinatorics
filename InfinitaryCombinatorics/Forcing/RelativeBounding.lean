import InfinitaryCombinatorics.Forcing.RelativeGood
import InfinitaryCombinatorics.Forcing.StageReading
import InfinitaryCombinatorics.Forcing.BoundingValues

/-! Local bounding over an intermediate algebra. Under ccc countably
many intermediate bounds suffice, so their diagonal is a global bound.
The target algebra need not have a small relative basis. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {A B C : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  [CompleteBooleanAlgebra C] {e : CompleteLatticeHom A B} {d : CompleteLatticeHom B C}
  {x y z : ℕ → ℕ → B}

theorem leStar_comp (hy : PartitionName y) :
    leStar x y ⊓ leStar y z ≤ leStar x z := by
  unfold leStar
  rw [iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => le_iSup_of_le (max i j) (le_iInf fun n => le_iInf fun hn =>
    le_iInf fun a => le_iInf fun c => le_iInf fun bad => ?_)
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra pos
  obtain ⟨b,nz⟩ := hy.possible pos n
  have ab : a ≤ b := relationValue.decide (R := (· ≤ ·)) (v := x n) (w := y n)
    nz (inf_le_left.trans (inf_le_right.trans inf_le_left)) inf_le_right
    (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
      ((iInf_le _ n).trans (iInf_le _ ((le_max_left _ _).trans hn))))))
  have bc : b ≤ c := relationValue.decide (R := (· ≤ ·)) (v := y n) (w := z n)
    nz inf_le_right (inf_le_left.trans (inf_le_right.trans inf_le_right))
    (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans
      ((iInf_le _ n).trans (iInf_le _ ((le_max_right _ _).trans hn))))))
  exact bad (ab.trans bc)

theorem lift_leStar (e : CompleteLatticeHom A B) (x y : ℕ → ℕ → A) :
    leStar (liftName e x) (liftName e y) = e (leStar x y) :=
  lift_tail (R := fun _ => (· ≤ ·)) e x y

def RelativeBounding (e : CompleteLatticeHom A B) :=
  ∀ v : ℕ → ℕ → B, PartitionName v →
    (⨆ w : ℕ → ℕ → A, ⨆ _ : PartitionName w, leStar v (liftName e w)) = ⊤

theorem OmegaBounding.relative (h : OmegaBounding B) (e : CompleteLatticeHom A B) :
    RelativeBounding e := by
  intro v hv
  have dom := h.dominating (F := univ) (fun x => ⟨x,mem_univ x,0,fun _ _ => le_rfl⟩) v hv
  refine top_unique (dom.ge.trans (iSup_le fun f => iSup_le fun _ =>
    le_iSup_of_le (checkName A f) (le_iSup_of_le (check_partition f) ?_)))
  have same : liftName e (checkName A f) = checkName B f := by
    funext n a
    by_cases l : f n = a <;> simp [liftName,checkName,l]
  rw [same]

theorem RelativeBounding.trans (h : RelativeBounding e) (g : RelativeBounding d) :
    RelativeBounding (d.comp e) := by
  intro v hv
  refine top_unique ((g v hv).ge.trans (iSup_le fun w => iSup_le fun hw => ?_))
  have total := congrArg d (h w hw)
  rw [map_top,map_iSup] at total
  calc
    leStar v (liftName d w) = leStar v (liftName d w) ⊓
        (⨆ y, d (⨆ _ : PartitionName y, leStar w (liftName e y))) := by
      rw [total,inf_top_eq]
    _ ≤ _ := by
      rw [inf_iSup_eq]
      refine iSup_le fun y => ?_
      rw [map_iSup,inf_iSup_eq]
      refine iSup_le fun hy => le_iSup_of_le y (le_iSup_of_le hy ?_)
      rw [← lift_leStar]
      exact leStar_comp (hw.liftName d)

theorem RelativeBounding.global_bound (h : RelativeBounding e)
    (cc : ChainCondition ℵ₁ B) (hv : PartitionName x) :
    ∃ w, PartitionName w ∧ leStar x (liftName e w) = ⊤ := by
  let N := {v : ℕ → ℕ → A // PartitionName v}
  obtain ⟨U,c,eq⟩ := cc.reduce (fun a : N => leStar x (liftName e a.val))
  obtain ⟨w,hw,upper⟩ := small_bounded
    (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr c))
    (fun a : U => a.val.val) (fun a => a.val.property)
  refine ⟨w,hw,top_unique ?_⟩
  have full : ⊤ ≤ ⨆ a : N, leStar x (liftName e a.val) :=
    (h x hv).ge.trans (iSup_le fun y => iSup_le fun hy => le_iSup_of_le ⟨y,hy⟩ le_rfl)
  refine (full.trans_eq eq).trans (iSup_le fun a => iSup_le fun ha => ?_)
  have top : leStar (liftName e a.val) (liftName e w) = ⊤ :=
    (lift_leStar _ _ _).trans ((congrArg e (upper ⟨a,ha⟩)).trans (map_top _))
  simpa only [top,inf_top_eq] using
    (leStar_comp (x := x) (z := liftName e w) (a.property.liftName e))

theorem RelativeBounding.good (h : RelativeBounding e) (cc : ChainCondition ℵ₁ B)
    {θ : Cardinal} (big : ℵ₀ < θ) :
    RelativeGood (D := fun _ => ℕ) (E := fun _ => ℕ) (fun _ => (· ≤ ·)) θ e := by
  intro v hv
  obtain ⟨w,hw,le⟩ := h.global_bound cc hv
  refine ⟨{w},singleton_nonempty _,?_,fun a ha => (mem_singleton_iff.mp ha).symm ▸ hw,fun y _ => ?_⟩
  · rw [mk_singleton]
    exact one_le_aleph0.trans_lt big
  have test := leStar_comp (x := liftName e y) (z := liftName e w) hv
  rw [le,inf_top_eq,lift_leStar] at test
  exact test.trans (OrderHomClass.mono e
    (le_iSup_of_le w (le_iSup_of_le (mem_singleton w) le_rfl)))


end InfinitaryCombinatorics.Forcing
