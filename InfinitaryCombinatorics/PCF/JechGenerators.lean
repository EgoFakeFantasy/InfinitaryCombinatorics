import InfinitaryCombinatorics.PCF.FullGeneratorSystem

/-!
# Closed transitive PCF generators at all labels

Jech, *Singular cardinals and the PCF theory*, Theorem 9.5, in the
original membership form. No size hypothesis on pcf(a) is made.
The supports are also closed, and the index map may repeat values.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {δ : Cardinal.{u}}

/-- Remove any finite number of low values (not low indices) before
constructing the system and put their generators back. This preserves
all the external labels, not only the values in the range of a. -/
theorem jech_extend_tail (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hl : (range a ∩ Iic δ).Finite)
    {B : Cardinal.{u} → Set {i | δ < a i}}
    (hB : JechSystem (fun i : {i | δ < a i} => a i.val) B) :
    ∃ C, JechSystem a C ∧
      (∀ τ, Possible a τ → τ ≤ δ → C τ = {i | a i ≤ τ}) ∧
      (∀ τ, Possible a τ → δ < τ → C τ = Subtype.val '' B τ) := by
  classical
  let C (τ : Cardinal.{u}) : Set I :=
    if Possible a τ then
      if δ < τ then Subtype.val '' B τ else {i | a i ≤ τ}
    else ∅
  have high (τ : Cardinal.{u}) (hτ : Possible a τ) (h : δ < τ) :
      C τ = Subtype.val '' B τ := by simp only [C,if_pos hτ,if_pos h]
  have low (τ : Cardinal.{u}) (hτ : Possible a τ) (h : τ ≤ δ) :
      C τ = {i | a i ≤ τ} := by simp only [C,if_pos hτ,if_neg h.not_gt]
  have emp (τ : Cardinal.{u}) (hτ : ¬ Possible a τ) : C τ = ∅ := if_neg hτ
  have gen (τ) : Generates a τ (C τ) := by
    by_cases hτ : Possible a τ
    · rcases le_or_gt τ δ with h | h
      · rw [low _ hτ h]
        exact initial_generator hr hp (hl.subset
          (inter_subset_inter_right _ (Iic_subset_Iic.mpr h)))
      rw [high _ hτ h]
      apply Generates.extend_support hr hp (hB.generates τ)
      exact (belowIdeal a _).subset_small
        (finite_values_small hr hp hl (fun _ hx => hx.2.trans_lt h))
        (fun _ hx => ⟨mem_range_self _,Set.mem_Iic.mpr (le_of_not_gt hx)⟩)
    rw [emp _ hτ]
    intro S
    rw [no_jump_indexed hr hτ,diff_empty]
  refine ⟨C,⟨gen,fun τ => ?_,fun τ i hi => ?_,emp⟩,low,high⟩
  · by_cases hτ : Possible a τ
    · rcases le_or_gt τ δ with h | h
      · refine Subset.antisymm ?_ (subset_pcfClosure hr _)
        intro i hi
        rw [low _ hτ h]
        exact Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp (gen τ).small _ hi)
      rw [high _ hτ h]
      exact closed_tail_image hr hp (hB.closed τ)
    rw [emp _ hτ]
    exact eq_empty_of_forall_notMem fun _ ⟨U,_,hn,_⟩ => hn U.empty_small
  by_cases hτ : Possible a τ
  · rcases le_or_gt τ δ with h | h
    · rw [low _ hτ h]
      exact fun j hj => ((gen _).le hr hj).trans ((gen _).le hr hi)
    rw [high _ hτ h] at hi ⊢
    obtain ⟨i,hi,rfl⟩ := hi
    rw [high _ (possible_coordinate a hr _) i.property]
    exact image_mono (hB.transitive τ i hi)
  rw [emp _ hτ] at hi
  exact hi.elim

/-- All labels at once. Only the original index size must be less
than each original regular factor. -/
theorem jech_9_5 (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ B, JechSystem a B := by
  let δ := Order.succ (max #I ℵ₀)
  have hd : δ.IsRegular := isRegular_succ (le_max_right _ _)
  have hi : #I < δ := Order.lt_succ_of_le (le_max_left _ _)
  have hu : ℵ₀ < δ := Order.lt_succ_of_le (le_max_right _ _)
  have hl : (range a ∩ Iic δ).Finite := by
    cases finite_or_infinite I with
    | inl hf => exact (Set.finite_range a).inter_of_left _
    | inr hinf =>
      apply (Set.finite_singleton δ).subset
      rintro _ ⟨⟨i,rfl⟩,hle⟩
      have he : δ = Order.succ #I := by simp only [δ,max_eq_left (aleph0_le_mk I)]
      exact mem_singleton_iff.mpr (le_antisymm hle (he.trans_le (Order.succ_le_of_lt (hp i))))
  let T := {i | δ < a i}
  obtain ⟨B,hB⟩ := jech_above (a := fun i : T => a i.val)
    (fun i => hr _) hd hu ((mk_set_le T).trans_lt hi) (fun i => i.property)
  obtain ⟨C,hC,_⟩ := jech_extend_tail hr hp hl hB
  exact ⟨_,hC⟩

/-- An arbitrary list can be supplied after the theorem has selected
the system. The list need not be progressive, injective or spectral. -/
theorem full_closed_smooth (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ B : Cardinal.{u} → Set I, (∀ b : X → Cardinal.{u}, SmoothOn a b (B ∘ b)) ∧
      (∀ τ, Generates a τ (B τ)) ∧ (∀ τ, pcfClosure a (B τ) = B τ) ∧
      (∀ τ, ∀ i, i ∈ B τ ↔ B (a i) ⊆ B τ) ∧ (∀ τ, ¬ Possible a τ → B τ = ∅) := by
  obtain ⟨B,h⟩ := jech_9_5 hr hp
  exact ⟨_,fun _ => h.smooth _,h.generates,h.closed,h.mem_iff hr hp,h.empty⟩

end InfinitaryCombinatorics.PCF
