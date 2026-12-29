import InfinitaryCombinatorics.MAD.BlockSelection
import InfinitaryCombinatorics.MAD.ModuloSupport

/-!
# Only countably many generators can have bounded positive traces

For each level k there are only finitely many exceptional generators.
Otherwise separate positive pieces on countably many of them. Their union
has infinite support but still satisfies the very same level on all blocks.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal SetIdeal.BlockPresentation

variable {J : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
  {A : Set (Set ℕ)} {Z : Set ℕ} {X : Type*} {D : X → Set ℕ} {U : Set X}

theorem ADMod.countable_bounded_traces (ha : ADMod J A)
    (h : BlockPresentation J C B) (hj : Admissible J)
    (good : ∀ W ⊆ Z, Positive (generatedMod J A) W → ¬ Bounded C B D U W) :
    {a ∈ A | ∃ W ⊆ Z ∩ a, Positive J W ∧ Bounded C B D U W}.Countable := by
  let F (k : ℕ) := {a ∈ A | ∃ W ⊆ Z ∩ a, Positive J W ∧
    ∀ p ∈ U, ∀ n, B k n ((D p ∩ W) ∩ C n)}
  have fin (k : ℕ) : (F k).Finite := by
    by_contra inf
    let e : ℕ ↪ F k := Set.Infinite.natEmbedding (F k) inf
    choose T sub pos check using fun i => (e i).property.2
    obtain ⟨S,st,sp,sep⟩ := separate_block_traces h hj T pos
    have inside : (⋃ j, S j) ⊆ Z :=
      iUnion_subset fun j => (st j).trans ((sub j).trans inter_subset_left)
    have large : Positive (generatedMod J A) (⋃ j, S j) := by
      intro small
      have inj : Function.Injective (fun i => (e i).val) :=
        Subtype.val_injective.comp e.injective
      apply infinite_range_of_injective inj
      apply (ha.supportMod_finite (s := ⋃ j, S j) small).subset
      rintro _ ⟨i,rfl⟩
      exact ⟨(e i).property.1,fun t => sp i (J.subset_small t fun _ m =>
        ⟨mem_iUnion.mpr ⟨i,m⟩,(sub i (st i m)).2⟩)⟩
    apply good _ inside large
    refine ⟨k,fun p hp n => ?_⟩
    obtain ⟨i,m⟩ := sep n
    exact h.down (s := (D p ∩ ⋃ j, S j) ∩ C n) (t := (D p ∩ T i) ∩ C n)
      (fun _ t => ⟨⟨t.1.1,st i (m ⟨t.1.2,t.2⟩)⟩,t.2⟩) (check i p hp n)
  apply (countable_iUnion fun k => (fin k).countable).mono
  rintro a ⟨ma,W,sub,pos,k,hk⟩
  exact mem_iUnion.mpr ⟨k,ma,W,sub,pos,hk⟩

end InfinitaryCombinatorics.MADTheory
