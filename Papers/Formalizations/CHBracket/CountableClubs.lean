import Formalizations.CHBracket.SyntaxSize

/-!
# Closing several countable sets at once

In the filter below a test can be imposed by adding countably many
elements at each step of an increasing chain. This gives a common
supply of parameters for several Boolean algebras and their names.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

universe u v
variable {W : Type u}

def Many (p : Set (Set W)) : Prop :=
  ∃ f : Set W → Set W, (∀ s : Set W, s.Countable → (f s).Countable) ∧
    ∀ a : ℕ → Set W, Monotone a → (∀ n, (a n).Countable) →
      (∀ᶠ n in atTop, f (a n) ⊆ a (n+1)) → (⋃ n, a n) ∈ p

def clubs (W : Type u) : Filter (Set W) where
  sets := {p | Many p}
  univ_sets := ⟨id,fun _ h => h,fun _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro p q ⟨f,h,t⟩ k
    exact ⟨f,h,fun a m u b => k (t a m u b)⟩
  inter_sets := by
    rintro p q ⟨f,h,t⟩ ⟨g,i,r⟩
    refine ⟨fun s => f s ∪ g s,fun s j => (h s j).union (i s j),fun a m u b => ?_⟩
    exact ⟨t a m u (b.mono fun _ k => (union_subset_iff.mp k).1),
      r a m u (b.mono fun _ k => (union_subset_iff.mp k).2)⟩

namespace clubs

instance : (clubs W).NeBot := by
  refine ⟨fun bad => ?_⟩
  have h : (∅ : Set (Set W)) ∈ clubs W := by rw [bad]; exact mem_bot
  obtain ⟨f,b,t⟩ := h
  let a : ℕ → Set W := Nat.rec ∅ fun _ s => s ∪ f s
  have m : Monotone a := monotone_nat_of_le_succ fun _ => subset_union_left
  have c : ∀ n, (a n).Countable := by
    intro n
    induction n with
    | zero => exact countable_empty
    | succ n ih => exact ih.union (b _ ih)
  exact t a m c (Eventually.of_forall fun _ => subset_union_right)

theorem small : ∀ᶠ s in clubs W, s.Countable :=
  ⟨id,fun _ h => h,fun _ _ c _ => countable_iUnion c⟩

theorem has (x : W) : ∀ᶠ s in clubs W, x ∈ s :=
  ⟨fun _ => {x},fun _ _ => countable_singleton _,fun a _ _ h => by
    obtain ⟨i,t⟩ := h.exists
    exact mem_iUnion.mpr ⟨i+1,t (mem_singleton _)⟩⟩

theorem all {I : Type v} [Countable I] {p : I → Set W → Prop}
    (h : ∀ i, ∀ᶠ s in clubs W, p i s) : ∀ᶠ s in clubs W, ∀ i, p i s := by
  change ∀ i, Many {s | p i s} at h
  unfold Many at h
  choose f b t using h
  refine ⟨fun s => ⋃ i, f i s,fun s k => countable_iUnion fun i => b i s k,?_⟩
  intro a m u l i
  exact t i a m u (l.mono fun _ k => (iUnion_subset_iff.mp k) i)

theorem tuple {I : Type v} (e : I ↪ W) {n : ℕ} {p : (Fin n → I) → Set W → Prop}
    (h : ∀ x, ∀ᶠ s in clubs W, p x s) :
    ∀ᶠ s in clubs W, ∀ x, (∀ i, e (x i) ∈ s) → p x s := by
  change ∀ x, Many {s | p x s} at h
  unfold Many at h
  choose f b t using h
  let g (s : Set W) := ⋃ x : Fin n → ↥(e ⁻¹' s), f (fun i => (x i).val) s
  refine ⟨g,fun s k => ?_,?_⟩
  · have := (k.preimage e.injective).to_subtype
    exact countable_iUnion fun _ => b _ s k
  intro a m u l x hx
  have v : ∀ᶠ j in atTop, ∀ i, e (x i) ∈ a j := eventually_all.mpr fun i => by
    obtain ⟨j,pj⟩ := mem_iUnion.mp (hx i)
    exact (eventually_ge_atTop j).mono fun _ le => m le pj
  apply t x a m u
  filter_upwards [l,v] with j k r
  exact (iUnion_subset_iff.mp k) (fun i => ⟨x i,r i⟩)

theorem each {I : Type v} (e : I ↪ W) {p : I → Set W → Prop}
    (h : ∀ x, ∀ᶠ s in clubs W, p x s) :
    ∀ᶠ s in clubs W, ∀ x, e x ∈ s → p x s := by
  have a := tuple e (n := 1) (p := fun x => p (x 0)) fun x => h (x 0)
  exact a.mono fun _ k x u => k (fun _ => x) fun _ => u

end clubs
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
