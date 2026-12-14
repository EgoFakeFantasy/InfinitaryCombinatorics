import InfinitaryCombinatorics.Forcing.ProductProjection
import InfinitaryCombinatorics.Forcing.Counting

/-! Count Boolean names in a product even when the original posets
have many conditions with the same cone. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

theorem map_distinct_bits {A B : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (e : CompleteLatticeHom A B) {x y : ℕ → A}
    (h : (⨆ n, (x n ⊓ (y n)ᶜ) ⊔ (y n ⊓ (x n)ᶜ)) = ⊤) :
    (⨆ n, (e (x n) ⊓ (e (y n))ᶜ) ⊔ (e (y n) ⊓ (e (x n))ᶜ)) = ⊤ := by
  simpa only [map_iSup,map_sup,map_inf,map_compl',map_top] using congrArg e h

namespace Product

variable {P Q : Type} [Preorder P] [Preorder Q] [Nonempty P] [Nonempty Q]

theorem rectangle_read (cc : CCC (P × Q)) (b : Completion (P × Q)) :
    ∃ f : ℕ → Completion P × Completion Q,
      (⨆ n, (fst P Q).embed (f n).1 ⊓ (snd P Q).embed (f n).2) = b := by
  obtain ⟨A,c,_,sub,join⟩ := cc.read b
  let code (r : P × Q) := (cone r.1,cone r.2)
  obtain ⟨f,hf⟩ := ((c.image code).insert (⊥,⊥)).exists_eq_range (insert_nonempty _ _)
  refine ⟨f,le_antisymm (iSup_le fun n => ?_) ?_⟩
  · have mem : f n ∈ insert (⊥,⊥) (code '' A) := hf.symm ▸ mem_range_self n
    rcases mem with e | ⟨r,hr,e⟩
    · rw [e]
      exact inf_le_left.trans ((map_bot _).le.trans bot_le)
    rw [← e]
    exact (rectangle r.1 r.2).le.trans (sub r hr)
  refine join.le.trans (iSup_le fun r => iSup_le fun hr => ?_)
  have mem : code r ∈ range f := by
    rw [← hf]
    exact mem_insert_of_mem _ (mem_image_of_mem _ hr)
  obtain ⟨n,hn⟩ := mem
  refine le_iSup_of_le n ?_
  rw [hn]
  exact (rectangle r.1 r.2).ge

theorem size (cc : CCC (P × Q)) {κ : Cardinal} (big : ℵ₀ ≤ κ)
    (pow : κ ^ ℵ₀ = κ) (a : #(Completion P) ≤ κ) (b : #(Completion Q) ≤ κ) :
    #(Completion (P × Q)) ≤ κ := by
  have small : #(Completion P × Completion Q) ≤ κ := by
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' a b).trans_eq (mul_eq_self big)
  choose f hf using rectangle_read cc
  refine (mk_le_of_injective (f := f) ?_).trans (count_sequences small pow)
  intro x y eq
  exact (hf x).symm.trans ((congrArg (fun g : ℕ → Completion P × Completion Q =>
    ⨆ n, (fst P Q).embed (g n).1 ⊓ (snd P Q).embed (g n).2) eq).trans (hf y))

end Product


end InfinitaryCombinatorics.Forcing
