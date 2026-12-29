import Formalizations.KatetovMaximalMADSplitting.RightGCD
import InfinitaryCombinatorics.MAD.ColumnSplitting

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal

/-- The row condition from §3 can equivalently be represented by a mask
whose intersection with infinitely many original rows is positive.
Shrinking the mask discards exactly the newly ineligible rows. -/
def positiveRowIdeal (A : Set (Set ℕ)) (X : ℕ → Set ℕ) : SetIdeal ℕ where
  Small p := {n | ¬ InIdeal A (X n ∩ {x | p x})}.Finite
  empty_small := by
    have h : ∀ n, InIdeal A (X n ∩ {x : ℕ | False}) :=
      fun n => inIdeal_of_finite _ (finite_empty.subset (by simp))
    exact finite_empty.subset (fun n hn => False.elim (hn (h n)))
  subset_small h hs := h.subset (fun n hn hsmall =>
    hn (hsmall.mono (inter_subset_inter_right _ (fun x => hs x))))
  union_small h k := by
    apply (h.union k).subset
    intro n hn
    by_contra hh
    have h₁ := not_not.mp (not_or.mp hh).1
    have h₂ := not_not.mp (not_or.mp hh).2
    exact hn ((h₁.union h₂).mono (fun _ h => h.2.imp (fun h' => ⟨h.1,h'⟩) (fun h' => ⟨h.1,h'⟩)))

theorem positiveRowIdeal_small_of_generated {A : Set (Set ℕ)} {X : ℕ → Set ℕ} {s : Set ℕ}
    (hs : InIdeal A s) : (positiveRowIdeal A X).Small (· ∈ s) := by
  exact finite_empty.subset (fun n hn => False.elim (hn (hs.mono inter_subset_right)))

variable {P : Type} [Monoid P] (M : MapSystem P) (S : Set (Set ℕ))

theorem positive_preimage_in_range (q : P) {D : Set ℕ}
    (hD : ¬ InIdeal (ReducedFamily M S) D) (hr : D ⊆ range (M.repr q)) :
    ¬ InIdeal (ReducedFamily M S) (M.repr q ⁻¹' D) := by
  intro hsmall
  apply hD
  have hh := reducedFamily_image M S q hsmall
  rwa [image_preimage_eq_of_subset hr] at hh

theorem positive_push_image (q : P) {D : Set ℕ}
    (hp : ¬ InIdeal (ReducedFamily M S) D) :
    ¬ InIdeal (ReducedFamily M S) (M.repr q '' D) := by
  intro hsmall
  apply hp
  have hh := reducedFamily_preimage M S q hsmall
  rwa [preimage_image_eq _ (M.injective q)] at hh

theorem positive_split_active {E : Set (Set ℕ)} (hE : PositiveSplitters E)
    (hS : SeedIndependent M S) (q : P) {D : Set ℕ}
    (hD : ¬ InIdeal (ReducedFamily M S) D) (hr : D ⊆ range (M.repr q)) :
    ∃ e ∈ E, ∀ v : Bool, ¬ InIdeal (ReducedFamily M S) (D ∩ M.repr q '' side e v) := by
  obtain ⟨e,he,hsp⟩ := hE _ (reducedFamily_ad M hS) _
    (positive_preimage_in_range M S q hD hr)
  refine ⟨e,he,fun v => ?_⟩
  have hpos : ¬ InIdeal (ReducedFamily M S) ((M.repr q ⁻¹' D) ∩ side e v) := by
    cases v with
    | false => exact hsp.2
    | true => exact hsp.1
  have h := positive_push_image M S q hpos
  rw [image_inter (M.injective q),image_preimage_eq_of_subset hr] at h
  exact h

/-- Row splitting uses the already-established single-set escape; the
orthogonal-set premise is explicit here to prevent circularity. -/
theorem row_split_active {E : Set (Set ℕ)} (hE : ColumnSplitting E)
    (escape : ∀ Y, ¬ InIdeal (ReducedFamily M S) Y →
      ∃ B ⊆ Y, B.Infinite ∧ B ∈ Orthogonal (ReducedFamily M S))
    (q : P) (X : ℕ → Set ℕ) {D : Set ℕ}
    (hD : (positiveRowIdeal (ReducedFamily M S) X).Positive D)
    (hr : D ⊆ range (M.repr q)) :
    ∃ e ∈ E, ∀ v : Bool,
      (positiveRowIdeal (ReducedFamily M S) X).Positive (D ∩ M.repr q '' side e v) := by
  classical
  let G := {n | ¬ InIdeal (ReducedFamily M S) (X n ∩ D)}
  have hG : G.Infinite := by exact hD
  let f := hG.natEmbedding G
  have hpos (n : ℕ) : ¬ InIdeal (ReducedFamily M S)
      (M.repr q ⁻¹' (X (f n).val ∩ D)) :=
    positive_preimage_in_range M S q (f n).property (inter_subset_right.trans hr)
  choose B hBsub hBinf hBorth using fun n => escape _ (hpos n)
  obtain ⟨e,he,hs⟩ := hE B hBinf
  refine ⟨e,he,fun v => ?_⟩
  have hinj : Function.Injective (fun n => (f n).val) := Subtype.val_injective.comp f.injective
  apply (hs v).image hinj.injOn |>.mono
  rintro _ ⟨n,hn,rfl⟩
  have hsub : M.repr q '' (B n ∩ side e v) ⊆ X (f n).val ∩ (D ∩ M.repr q '' side e v) := by
    rintro _ ⟨k,hk,rfl⟩
    have h := hBsub n hk.1
    exact ⟨h.1,h.2,⟨k,hk.2,rfl⟩⟩
  have hp : ¬ InIdeal (ReducedFamily M S) (B n ∩ side e v) :=
    orthogonal_positive hn (fun a ha => (hBorth n a ha).subset (by
      intro k hk; exact ⟨hk.1.1,hk.2⟩))
  exact fun hs => positive_push_image M S q hp (hs.mono hsub)

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
