import Mathlib.Data.Fintype.Order
import InfinitaryCombinatorics.PCF.StrictHeightPad

/-!
# A strictly increasing refinement of countable prescriptions

Rank the sites injectively by naturals. For each of countably many
infinite sets, require the final graph to copy its prescription on
infinitely many sites. A gap to the next selected rank leaves room
for interpolation through *all* intermediate allowed sets.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

theorem strict_height_refinement {I : Type u}
    (r : I → ℕ) (H : ℕ → Set ℕ) (hh : ∀ i, IsCofinal (H i)) :
    ∃ b : ℕ → ℕ,
      ∀ (X : Type u) [Nonempty X] (F : X → Set I) (w : X → I → ℕ), #X ≤ ℵ₀ →
      (∀ x, ℵ₀ ≤ #(F x)) → (∀ x, Set.InjOn r (F x)) →
      (∀ x, ∀ i ∈ F x, w x i ∈ H (r i) ∧ b (r i) ≤ w x i) →
        ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, g i ∈ H i) ∧
          ∀ x, ℵ₀ ≤ #{i ∈ F x | g (r i) = w x i} := by
  classical
  obtain ⟨b,_,hp⟩ := strict_height_barrier H hh
  refine ⟨b,?_⟩
  intro X inst F w hx hf hi hw
  have hcof (x) (m : ℕ) : ∃ i ∈ F x, m ≤ r i := by
    by_contra! h
    apply infinite_coe_iff.mp (aleph0_le_mk_iff.mp (hf x))
    apply Set.Finite.of_finite_image (f := r) _ (hi x)
    apply (finite_lt_nat m).subset
    rintro _ ⟨i,ht,rfl⟩
    exact h i ht
  choose z hz hl using hcof
  letI := mk_le_aleph0_iff.mp hx
  obtain ⟨e,he⟩ := exists_surjective_nat (X × ℕ)
  let d : ℕ → I := Nat.rec (z (e 0).1 (e 0).2)
    (fun t i => z (e (t+1)).1 (max (e (t+1)).2 (w (e t).1 i + 1)))
  let s (t : ℕ) := r (d t)
  let v (t : ℕ) := w (e t).1 (d t)
  have hd (t) : d t ∈ F (e t).1 ∧ (e t).2 ≤ s t := by
    cases t with
    | zero => exact ⟨hz _ _,hl _ _⟩
    | succ t => exact ⟨hz _ _,(le_max_left _ _).trans (hl _ _)⟩
  have hv (t) : v t ∈ H (s t) ∧ b (s t) ≤ v t := hw _ _ (hd t).1
  have hgap (t) : v t < s (t+1) :=
    (le_max_right _ (v t+1)).trans (hl (e (t+1)).1 _)
  obtain ⟨g,hg,hmem,hfix⟩ := hp s v (fun t => (hv t).1) (fun t => (hv t).2) hgap
  refine ⟨g,hg,hmem,fun x => aleph0_le_mk_iff.mpr (infinite_coe_iff.mpr ?_)⟩
  intro hfin
  obtain ⟨m,hm⟩ := (hfin.image r).exists_le
  obtain ⟨t,ht⟩ := he (x,m+1)
  have h := hd t
  have h' : g (r (d t)) = w (e t).1 (d t) := hfix t
  rw [ht] at h h'
  exact not_lt_of_ge (hm _ ⟨d t,⟨h.1,h'⟩,rfl⟩) h.2

end InfinitaryCombinatorics.PCF
