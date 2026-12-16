import InfinitaryCombinatorics.PCF.JechGenerators
import InfinitaryCombinatorics.PCF.SpectralSystems

/-!
# A prescribed list of inner labels and every outer generator

The list in the transitivity test need not consist of original coordinates.
We keep the size condition only on this inner list, and impose no size
condition on the set of outer labels. Compare the smooth systems of
Abraham–Magidor, *Cardinal Arithmetic*, §6, and Jech, *Singular cardinals
and the PCF theory*, Theorem 9.5.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {B : Cardinal.{u} → Set I} {τ : Cardinal.{u}}

/-- Require nesting for the listed inner labels against *all* outer
generators, not just the ones named on the same short list. -/
def TestsLabels {L : Type v} (a : I → Cardinal.{u})
    (B : Cardinal.{u} → Set I) (k : L → Cardinal.{u}) : Prop :=
  ∀ τ x, OnSupport a (B τ) (k x) → B (k x) ⊆ B τ

theorem jech_tests_small (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : ∀ i, #X < a i) (hb : ∀ x, Possible a (b x)) :
    ∃ B, JechSystem a B ∧ TestsLabels a B b := by
  let c := Sum.elim a b
  let p : I → I ⊕ X := Sum.inl
  obtain ⟨hc,hp',he,_⟩ := smooth_enlargement hr hp hs hb
  obtain ⟨G,hG⟩ := jech_9_5 hc hp'
  let B (τ : Cardinal.{u}) := p ⁻¹' G τ
  refine ⟨B,⟨fun τ => (hG.generates τ).comap p hc hp,
    fun τ => closed_preimage p hc hp (hG.closed τ),
    fun τ i hi => preimage_mono (hG.transitive τ (p i) hi),?_⟩,?_⟩
  · intro τ hh
    unfold B
    rw [hG.empty τ (fun ht => hh ((he τ).mp ht)),preimage_empty]
  intro τ x h
  have h' : OnSupport c (G τ) (b x) :=
    ((onSupport_image_local (τ := b x) p hc (B τ)
      (fun i _ => (mk_set_le _).trans_lt (hp i))).mpr h).mono
      (image_preimage_subset _ _)
  exact preimage_mono (hG.transitive τ (.inr x) ((hG.closed τ).subset h'))

/-- The exceptional part is counted by distinct values. In particular
the list may have the size of the least infinite factor of the product. -/
theorem jech_tests_finite_initial (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (range a ∩ Iic #X).Finite) (hb : ∀ x, Possible a (b x)) :
    ∃ B, JechSystem a B ∧ TestsLabels a B b := by
  let T := {i | #X < a i}
  let Y := {x | #X < b x}
  let c (i : T) := a i.val
  let d (x : Y) := b x.val
  have hc (x : Y) : Possible c (d x) := by
    apply (hb x.val).on_compl_small hr
    apply (belowIdeal a _).subset_small
      (finite_values_small hr hp hl (fun _ hν => hν.2.trans_lt x.property))
    exact fun _ hi => ⟨mem_range_self _,Set.mem_Iic.mpr (le_of_not_gt hi)⟩
  obtain ⟨G,hG,ht⟩ := jech_tests_small (fun i : T => hr i.val)
    (fun i => (mk_set_le T).trans_lt (hp i.val))
    (fun i => (mk_set_le Y).trans_lt i.property) hc
  obtain ⟨B,hB,hlow,hhigh⟩ := jech_extend_tail hr hp hl hG
  refine ⟨B,hB,fun τ x hx => ?_⟩
  have hτ : Possible a τ := by
    by_contra hn
    obtain ⟨U,_,h,_⟩ := hx
    rw [hB.empty τ hn] at h
    exact h U.empty_small
  rcases le_or_gt τ #X with h | h
  · rw [hlow τ hτ h]
    exact fun i hi => ((hB.generates _).le hr hi).trans
      (Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp (hB.generates τ).small _ hx))
  rw [hhigh τ hτ h] at hx ⊢
  have hx' := (onSupport_image_local (τ := b x) Subtype.val hr (G τ)
    (fun i _ => (mk_set_le _).trans_lt ((mk_set_le _).trans_lt (hp i.val)))).mp hx
  obtain ⟨i,hi⟩ := ((possible_restrict_iff (a := c) (fun i => hr i.val) _).mpr hx').lower
    (fun i => hr i.val.val)
  have hb' : #X < b x := i.val.property.trans_le hi
  rw [hhigh _ (hb x) hb']
  exact image_mono (ht τ ⟨x,hb'⟩ hx')

/-- A set of labels in the next universe. The list bound does not
apply to the outer variable of `TestsLabels`. -/
theorem jech_tests_set (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {Λ : Set Cardinal.{u}} {κ : Cardinal.{u}} (hΛ : #Λ ≤ Cardinal.lift.{u+1,u} κ)
    (hl : (range a ∩ Iic κ).Finite) (hb : ∀ ν ∈ Λ, Possible a ν) :
    ∃ B, JechSystem a B ∧ TestsLabels a B (fun ν : Λ => ν.val) := by
  have hcard : Nonempty (Λ ↪ Point κ) := by
    rw [← lift_mk_le',show #(Point κ) = κ from mk_ord_toType _,lift_id'.{u,u+1}]
    exact hΛ
  obtain ⟨p⟩ := hcard
  let X := range p
  let e : Λ ≃ X := Equiv.ofInjective p p.injective
  have hX : #X ≤ κ := (mk_set_le X).trans_eq (mk_ord_toType κ)
  obtain ⟨B,hB,h⟩ := jech_tests_finite_initial (b := fun x : X => (e.symm x).val)
    hr hp (hl.subset (inter_subset_inter_right _ (Iic_subset_Iic.mpr hX)))
    (fun x => hb _ (e.symm x).property)
  refine ⟨B,hB,fun τ x => ?_⟩
  simpa only [Equiv.symm_apply_apply] using h τ (e x)

end InfinitaryCombinatorics.PCF
