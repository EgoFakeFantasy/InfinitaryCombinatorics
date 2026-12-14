import InfinitaryCombinatorics.Forcing.Bounding
import InfinitaryCombinatorics.Forcing.Projection
import InfinitaryCombinatorics.Forcing.Preservation

/-! Exact preservation of 𝔟 and 𝔡. Under ccc, local ground bounds
give a single eventual ground bound of Boolean value one for each
name. The lower bounds below apply to arbitrary families of names. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {v : ℕ → ℕ → B}

theorem leStar_weaken (hv : PartitionName v) {x y : ℕ → ℕ} (le : EventuallyLE x y) :
    leStar v (checkName B x) ≤ leStar v (checkName B y) := by
  obtain ⟨k,hk⟩ := le
  rw [leStar_ground_right hv,leStar_ground_right hv]
  exact iSup_le fun j => le_iSup_of_le (max j k) (le_iInf fun n => le_iInf fun hn =>
    (iInf_le _ n).trans ((iInf_le _ ((le_max_left _ _).trans hn)).trans
      (belowAt_mono (hk n ((le_max_right _ _).trans hn)))))

theorem OmegaBounding.global_bound (h : OmegaBounding B) (cc : ChainCondition ℵ₁ B)
    (hv : PartitionName v) : ∃ g, leStar v (checkName B g) = ⊤ := by
  have full : (⨆ f, leStar v (checkName B f)) = ⊤ := by
    have total := h.dominating (F := univ) (fun x => ⟨x,mem_univ x,0,fun _ _ => le_rfl⟩) v hv
    simpa using total
  obtain ⟨w,l,total,dis⟩ := refine_cover _ full
  have small := cc.possible (v := fun _ : Unit => w) ⟨fun _ => total,fun _ => dis⟩ ()
  obtain ⟨g,hg⟩ := countable_functions_bounded
    (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp small))
  refine ⟨g,top_unique (total.ge.trans (iSup_le fun f => ?_))⟩
  by_cases nz : w f = ⊥
  · exact nz.le.trans bot_le
  exact (l f).trans (leStar_weaken hv (hg f nz))

/-- A positive overlap of the two comparisons already gives a ground
comparison, even if neither individual comparison is decided. -/
theorem ground_sandwich (hv : PartitionName v) {x y : ℕ → ℕ}
    (pos : leStar (checkName B x) v ⊓ leStar v (checkName B y) ≠ ⊥) :
    EventuallyLE x y := by
  rw [leStar_ground x hv,leStar_ground_right hv,inf_iSup_eq] at pos
  obtain ⟨i,hi⟩ := positive_join pos
  rw [inf_comm] at hi
  unfold rowsValue at hi
  rw [inf_iSup_eq] at hi
  obtain ⟨j,hj⟩ := positive_join hi
  refine ⟨max i j,fun n hn => ?_⟩
  obtain ⟨a,ha⟩ := hv.possible hj n
  have low : eventualTest j x n a :=
    event_of_compatible hv ha (inf_le_right.trans (iInf_le _ n))
  exact (low ((le_max_right _ _).trans hn)).trans
    (event_of_compatible (T := (· ≤ y n)) hv ha (inf_le_left.trans
      ((iInf_le _ n).trans (iInf_le _ ((le_max_left _ _).trans hn)))))

theorem OmegaBounding.bounding_value (h : OmegaBounding B) (cc : ChainCondition ℵ₁ B) :
    BoundingValue PartitionName PartitionName (leStar (B := B)) boundingNumber := by
  obtain ⟨F,hu,size⟩ := csInf_mem unboundedCardinals_nonempty
  refine ⟨⟨checkName B '' F,mk_image_le.trans size.le,?_,?_⟩,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact check_partition x
  · intro w hw
    have l : (⨅ v ∈ checkName B '' F, leStar v w) ≤ ⨅ x ∈ F, leStar (checkName B x) w :=
      le_iInf fun x => le_iInf fun hx =>
        (iInf_le _ _).trans (iInf_le _ (mem_image_of_mem _ hx))
    exact bot_unique (l.trans_eq (h.unbounded hu hw))
  intro J small f hf
  choose g hg using fun j => h.global_bound cc (hf j)
  have bound : ∃ t, ∀ x ∈ range g, EventuallyLE x t := by
    by_contra bad
    exact small.not_ge ((show boundingNumber ≤ #(range g) from
      csInf_le' ⟨range g,bad,rfl⟩).trans mk_range_le)
  obtain ⟨t,ht⟩ := bound
  exact ⟨_,check_partition t,fun j => top_unique ((hg j).ge.trans
    (leStar_weaken (hf j) (ht _ (mem_range_self j))))⟩

theorem OmegaBounding.dominating_value (h : OmegaBounding B) (cc : ChainCondition ℵ₁ B) :
    DominatingValue PartitionName PartitionName (leStar (B := B)) dominatingNumber := by
  obtain ⟨F,dom,size⟩ := exists_minimum_dominating
  refine ⟨⟨checkName B '' F,mk_image_le.trans size.le,?_,?_⟩,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact check_partition x
  · intro w hw
    exact top_unique ((h.dominating dom w hw).ge.trans (iSup_le fun x => iSup_le fun hx =>
      le_iSup_of_le _ (le_iSup_of_le (mem_image_of_mem _ hx) le_rfl)))
  intro J small f hf
  choose g hg using fun j => h.global_bound cc (hf j)
  obtain ⟨x,hx⟩ := Invariants.small_not_dominating (D := range g) (mk_range_le.trans_lt small)
  refine ⟨_,check_partition x,fun j => ?_⟩
  by_contra nz
  apply hx _ (mem_range_self j)
  apply ground_sandwich (hf j)
  rwa [hg j,inf_top_eq]

end InfinitaryCombinatorics.Forcing
