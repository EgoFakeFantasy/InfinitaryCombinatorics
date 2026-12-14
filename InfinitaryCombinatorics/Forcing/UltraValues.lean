import InfinitaryCombinatorics.Forcing.UltraNames
import InfinitaryCombinatorics.Forcing.CohenSplitting
import InfinitaryCombinatorics.Forcing.RandomSeparation

/-! An upper witness for 𝔲 is a directed family of forced infinite sets
which decides each subset name locally, with exact inclusion. For the
lower bound every smaller list of infinite names fails to decide one
subset on every nonzero condition, even without directedness. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {κ : Cardinal}

def UltraValue (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal) :=
  (∃ F : Set (ℕ → B), #F ≤ κ ∧ UltraBase F) ∧
  ∀ (J : Type), #J < κ → ∀ f : J → ℕ → B, (∀ j, InfiniteName (f j)) →
    ∃ s, (⨆ j, subsetValue (f j) s ⊔ subsetValue (f j) sᶜ) = ⊥

theorem subsetValue_miss (v s : ℕ → B) :
    subsetValue v s ⊓ infiniteValue (fun n => v n ⊓ (s n)ᶜ) = ⊥ := by
  refine bot_unique ((inf_le_inf_left _ (iInf_le _ 0)).trans ?_)
  rw [inf_iSup₂_eq]
  refine iSup_le fun n => iSup_le fun _ => ?_
  exact (inf_le_inf_right _ (show subsetValue v s ≤ (v n ⊓ (s n)ᶜ)ᶜ from
    iInf_le _ n)).trans compl_inf_eq_bot.le

theorem splits_no_decision {v s : ℕ → B} (h : splits v s = ⊤) :
    subsetValue v s ⊔ subsetValue v sᶜ = ⊥ := by
  have a := subsetValue_miss v s
  have b := subsetValue_miss v sᶜ
  have first : infiniteValue (fun n => v n ⊓ s n) = ⊤ := top_unique (h.ge.trans inf_le_left)
  have second : infiniteValue (fun n => v n ⊓ (s n)ᶜ) = ⊤ := top_unique (h.ge.trans inf_le_right)
  rw [second,inf_top_eq] at a
  simp only [Pi.compl_apply,compl_compl,first,inf_top_eq] at b
  rw [a,b,sup_bot_eq]

theorem ultraValue_of_small_base
    (h : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (base : ∃ F : Set (ℕ → B), #F ≤ κ ∧ UltraBase F) : UltraValue B κ := by
  refine ⟨base,fun J small f hf => ?_⟩
  obtain ⟨s,_,hs⟩ := h.2 J small f hf
  exact ⟨s,bot_unique (iSup_le fun j => (splits_no_decision (hs j)).le)⟩

theorem ultraValue_of_reaping
    (h : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (cnt : #(ℕ → B) ≤ κ) : UltraValue B κ := by
  obtain ⟨F,hF⟩ := exists_ultraBase B
  exact ultraValue_of_small_base h ⟨F,(mk_set_le F).trans cnt,hF⟩

variable {I : Type}

theorem Cohen.ultra (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    UltraValue (Cohen.Algebra I) #I :=
  ultraValue_of_reaping (Cohen.reaping big pow)
    (count_sequences (Cohen.size (aleph0_lt_aleph_one.le.trans big) pow) pow)

theorem Random.Product.ultra (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) :
    UltraValue (Random.Product.Algebra I) #I :=
  ultraValue_of_reaping (Random.Product.reaping big pow) (Random.Product.continuum big pow).2

end InfinitaryCombinatorics.Forcing
