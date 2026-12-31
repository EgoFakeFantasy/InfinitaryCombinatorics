import Formalizations.CHBracket.Address
import InfinitaryCombinatorics.Forcing.OrderProjection

/-!
# Boolean names for the countable partial function forcing

A column may be unassigned. The domain has a name for a countable
cover by slots. No particular countable ground set is imposed on a
condition. Values and domain are read only below the base condition.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {H I Y : Type} [Preorder H] {B : Type} [CompleteBooleanAlgebra B]

def SmallDomain (w : I → Y → B) : Prop :=
  ∃ v : ℕ → Option I → B, PartitionName v ∧ ∀ i y, w i y ≤ ⨆ n, v n (some i)

theorem small_ground {w : I → Y → B} {S : Set I} (ct : S.Countable)
    (size : ∀ i ∉ S, ∀ y, w i y = ⊥) : SmallDomain w := by
  have : Countable S := ct.to_subtype
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat S
  let z (n : ℕ) := Option.map Subtype.val (Function.partialInv f n)
  let v (n : ℕ) (i : Option I) : B := if z n = i then ⊤ else ⊥
  refine ⟨v,⟨fun n => top_unique (le_iSup_of_le (z n) (by simp [v])),?_⟩,?_⟩
  · intro n i j ne
    by_cases h : z n = i
    · simp only [v,h,ite_true,ite_eq_right ne,inf_bot_eq]
    simp [v,h]
  intro i y
  by_cases e : i ∈ S
  · refine le_iSup_of_le (f ⟨i,e⟩) ?_
    have h := Function.partialInv_left hf ⟨i,e⟩
    simp [v,z,h]
  rw [size _ e]
  exact bot_le

structure CollapseStep (H I Y : Type) [Preorder H] where
  base : H
  value : I → Y → Completion H
  below : ∀ i y, value i y ≤ cone base
  unique : ∀ i a b, a ≠ b → value i a ⊓ value i b = ⊥
  countable : SmallDomain value

namespace CollapseStep

instance : Preorder (CollapseStep H I Y) where
  le p q := p.base ≤ q.base ∧ ∀ i y, cone p.base ⊓ q.value i y ≤ p.value i y
  le_refl _ := ⟨le_rfl,fun _ _ => inf_le_right⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1,fun i y =>
    (le_inf inf_le_left ((inf_le_inf (cone_mono a.1) le_rfl).trans (b.2 i y))).trans (a.2 i y)⟩

def strengthen (p : CollapseStep H I Y) (q : H) : CollapseStep H I Y where
  base := q
  value i y := cone q ⊓ p.value i y
  below _ _ := inf_le_left
  unique i a b ne :=
    bot_unique ((inf_le_inf inf_le_right inf_le_right).trans_eq (p.unique i a b ne))
  countable := by
    obtain ⟨v,h,k⟩ := p.countable
    exact ⟨v,h,fun i a => inf_le_right.trans (k i a)⟩

theorem projection : IsProjection (base (H := H) (I := I) (Y := Y)) where
  mono _ _ h := h.1
  dense p := ⟨⟨p,fun _ _ => ⊥,fun _ _ => bot_le,fun _ _ _ _ => inf_bot_eq _,
    small_ground countable_empty (fun _ _ _ => rfl)⟩,le_rfl⟩
  lift p q h := ⟨p.strengthen q,⟨h,fun _ _ => le_rfl⟩,le_rfl⟩

end CollapseStep

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
