import InfinitaryCombinatorics.MAD.SupportThreshold
import InfinitaryCombinatorics.MAD.ModuloPPlus
import InfinitaryCombinatorics.MAD.ModuloKatetov

/-!
# Avoiding a continuous family on a positive restriction

Only the traces on Z need to be small in the generated ideal. Each
output has a finite support there. A bound below the compact partition
number makes their union countable, so a single subset positive for the generated ideal on Z
meets every one of the outputs in a J-small set.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Z : Set ℕ} {P : Type}

theorem supportMod_mono {s t : Set ℕ} (h : s ⊆ t) :
    supportMod J A s ⊆ supportMod J A t :=
  fun _ hs => ⟨hs.1,fun ht => hs.2 (J.subset_small ht fun _ m => ⟨h m.1,m.2⟩)⟩

/-- A single diagonal for all traces. Neither topology nor maximality is
needed once the union of the supports is countable. -/
theorem ADMod.avoid_countable_support_positive (ha : ADMod J A) (hj : Admissible J)
    (hp : PositivePseudointersections J) (hz : Positive (generatedMod J A) Z)
    (D : P → Set ℕ) (small : ∀ p, (generatedMod J A).Small (· ∈ (D p ∩ Z : Set ℕ)))
    (hc : (⋃ p, supportMod J A (D p ∩ Z)).Countable) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧ (∀ p, J.Small (· ∈ (Y ∩ D p : Set ℕ))) ∧
      ∀ p, ∀ a ∈ supportMod J A (D p ∩ Z), (Y ∩ a).Finite := by
  let B := ⋃ p, supportMod J A (D p ∩ Z)
  have hB : B ⊆ A := iUnion_subset fun _ _ m => m.1
  obtain ⟨Y,y,hy,thin⟩ := refine_generated_positive_of_countable ha hj hp hz hc hB
  refine ⟨Y,y,hy,?_,fun p a m => thin a (mem_iUnion.mpr ⟨p,m⟩)⟩
  intro p
  have sub : Y ∩ D p ⊆ D p ∩ Z := fun _ m => ⟨m.2,y m.1⟩
  have cover := ha.supportMod_covers (s := Y ∩ D p)
    ((generatedMod J A).subset_small (small p) sub)
  apply J.subset_small cover
  intro n hn
  refine ⟨hn,?_⟩
  rintro ⟨a,m,_⟩
  have mem : a ∈ B := mem_iUnion.mpr ⟨p,supportMod_mono sub m⟩
  exact m.2 (hj.finite_small ((thin a mem).subset (fun _ h => ⟨h.1.1,h.2⟩)))

theorem ADMod.avoid_countable_support (ha : ADMod J A) (hj : Admissible J)
    (hp : PositivePseudointersections J) (hz : Positive (generatedMod J A) Z)
    (D : P → Set ℕ) (small : ∀ p, (generatedMod J A).Small (· ∈ (D p ∩ Z : Set ℕ)))
    (hc : (⋃ p, supportMod J A (D p ∩ Z)).Countable) :
    ∃ Y ⊆ Z, Positive J Y ∧ (∀ p, J.Small (· ∈ (Y ∩ D p : Set ℕ))) ∧
      ∀ p, ∀ a ∈ supportMod J A (D p ∩ Z), (Y ∩ a).Finite := by
  obtain ⟨Y,y,pos,thin,fin⟩ := ha.avoid_countable_support_positive hj hp hz D small hc
  exact ⟨Y,y,fun h => pos (le_generatedMod J A _ h),thin,fin⟩

/-- Coding restriction on the output side, with the same parameter space. -/
theorem continuous_trace_code [TopologicalSpace P]
    {d : P → ℕ → Bool} (hd : Continuous d) (Z : Set ℕ) :
    ∃ c : P → ℕ → Bool, Continuous c ∧
      ∀ p, {n | c p n = true} = {n | d p n = true} ∩ Z := by
  classical
  let c (p : P) (n : ℕ) := if n ∈ Z then d p n else false
  refine ⟨c,continuous_pi fun n => ?_,?_⟩
  · by_cases h : n ∈ Z
    · simp only [c,ite_eq_left h]
      exact (continuous_apply n).comp hd
    · simp only [c,ite_eq_right h]
      exact continuous_const
  intro p
  ext n
  by_cases h : n ∈ Z <;> simp [c,h]

variable [TopologicalSpace P]

theorem ADMod.compactPartitionNumber_le_total_support [PolishSpace P]
    (ha : ADMod J A) (hf : FSigma J) {d : P → ℕ → Bool} (hd : Continuous d)
    (small : ∀ p, (generatedMod J A).Small (fun n => d p n = true))
    (hu : ¬ (⋃ p, supportMod J A {n | d p n = true}).Countable) :
    compactPartitionNumber ≤ #(⋃ p, supportMod J A {n | d p n = true}) := by
  refine compactPartitionNumber_le_support _ (fun p => ha.supportMod_finite (small p)) ?_
    (fun _ h => ha.supportMod_countable_bound_isFσ hf hd small h.countable) hu
  intro a
  by_cases h : a ∈ A
  · exact supportMod_hit_isGδ hf hd h
  · simp [supportMod,h,IsGδ.empty]

theorem ADMod.avoid_polish_positive [PolishSpace P]
    (ha : ADMod J A) (hj : Admissible J) (hf : FSigma J)
    (hz : Positive (generatedMod J A) Z)
    (bound : #(supportMod J A Z) < compactPartitionNumber)
    {d : P → ℕ → Bool} (hd : Continuous d)
    (small : ∀ p, (generatedMod J A).Small (· ∈ ({n | d p n = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧ (∀ p, J.Small (· ∈ (Y ∩ {n | d p n = true} : Set ℕ))) ∧
      ∀ p, ∀ a ∈ supportMod J A ({n | d p n = true} ∩ Z), (Y ∩ a).Finite := by
  refine ha.avoid_countable_support_positive hj hf.positivePseudointersections hz
    (fun p => {n | d p n = true}) small ?_
  obtain ⟨c,hc,eq⟩ := continuous_trace_code hd Z
  have hsmall (p : P) : (generatedMod J A).Small (fun n => c p n = true) := by
    change (generatedMod J A).Small (· ∈ {n | c p n = true})
    rw [eq]
    exact small p
  simp_rw [← eq]
  by_contra many
  have sub : (⋃ p, supportMod J A {n | c p n = true}) ⊆ supportMod J A Z := by
    apply iUnion_subset
    intro p
    rw [eq]
    exact supportMod_mono inter_subset_right
  exact bound.not_ge ((ha.compactPartitionNumber_le_total_support hf hc hsmall many).trans
    (mk_le_mk_of_subset sub))

theorem ADMod.avoid_polish [PolishSpace P]
    (ha : ADMod J A) (hj : Admissible J) (hf : FSigma J)
    (hz : Positive (generatedMod J A) Z)
    (bound : #(supportMod J A Z) < compactPartitionNumber)
    {d : P → ℕ → Bool} (hd : Continuous d)
    (small : ∀ p, (generatedMod J A).Small (· ∈ ({n | d p n = true} ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive J Y ∧ (∀ p, J.Small (· ∈ (Y ∩ {n | d p n = true} : Set ℕ))) ∧
      ∀ p, ∀ a ∈ supportMod J A ({n | d p n = true} ∩ Z), (Y ∩ a).Finite := by
  obtain ⟨Y,y,pos,thin,fin⟩ := ha.avoid_polish_positive hj hf hz bound hd small
  exact ⟨Y,y,fun h => pos (le_generatedMod J A _ h),thin,fin⟩

end InfinitaryCombinatorics.MADTheory
