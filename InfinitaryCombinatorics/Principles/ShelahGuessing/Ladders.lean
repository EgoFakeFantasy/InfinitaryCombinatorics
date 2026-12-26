import InfinitaryCombinatorics.Principles.ShelahGuessing.LocalEquiv

/-! # Stationary systems of pairwise almost disjoint ladders

Here almost disjoint means finite intersection, including for ladders
of order type ω₁. This is distinct from diamond and from the weaker
requirement of bounded intersections.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal
universe u
variable {χ : Cardinal.{u}}

def StrongADLadders (χ : Cardinal.{u}) : Prop :=
  ∃ (S : Set (Level χ)) (A : Level χ → Set (Level χ)), IsStationary S ∧
    (∀ δ ∈ S, Order.cof (Iio δ) = ℵ₁ ∧ CofinalIn (A δ) δ ∧ typeLT (A δ) = (ℵ₁ : Cardinal.{u}).ord) ∧
    ∀ γ ∈ S, ∀ δ ∈ S, γ ≠ δ → (A γ ∩ A δ).Finite

/-- The infinite traces on a fixed countable set distinguish all
ladders hit by that set. -/
theorem hit_support_bound {X : Type u} {S : Set X} {A : X → Set X}
    (ad : ∀ γ ∈ S, ∀ δ ∈ S, γ ≠ δ → (A γ ∩ A δ).Finite)
    (D : Set X) (count : #D = ℵ₀) :
    #{δ ∈ S | #(D ∩ A δ : Set X) = ℵ₀} ≤ 2 ^ (ℵ₀ : Cardinal.{u}) := by
  let B := {δ ∈ S | #(D ∩ A δ : Set X) = ℵ₀}
  let trace := fun δ : B => {x : D | x.val ∈ A δ.val}
  have inj : Function.Injective trace := by
    intro γ δ eq
    apply Subtype.ext
    by_contra ne
    have small := ad _ γ.property.1 _ δ.property.1 ne
    have sub : D ∩ A γ.val ⊆ A γ.val ∩ A δ.val := by
      intro x h
      have m : (⟨x,h.1⟩ : D) ∈ trace γ := h.2
      rw [eq] at m
      exact ⟨h.2,m⟩
    exact (small.subset sub).lt_aleph0.ne γ.property.2
  exact (mk_le_of_injective inj).trans_eq (by rw [mk_set,count])

/-- The forward implication needs only a small continuum. -/
theorem StrongADLadders.not_G (h : StrongADLadders χ) (hc : ℵ₁ ≤ χ)
    (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ) : ¬ G χ := by
  obtain ⟨S,A,stat,ladders,ad⟩ := h
  rintro ⟨D,C,count,club,hit⟩
  have inf := aleph0_lt_aleph_one.le.trans hc
  let B (i : Level χ) := {δ ∈ S | #(D i ∩ A δ : Set (Level χ)) = ℵ₀}
  obtain ⟨E,he,hcl⟩ := closure_club (isRegular_succ inf)
    (inf.trans_lt (Order.lt_succ _)) B (fun i => (hit_support_bound ad (D i) (count i)).trans_lt small)
  obtain ⟨δ,hs,hc',he'⟩ := stat (club.inter (level_cof inf) he)
  obtain ⟨cof,co,ty⟩ := ladders δ hs
  obtain ⟨i,lt,eq⟩ := hit δ hc' cof (A δ) co ty
  exact (lt_irrefl δ) (hcl δ he' i lt ⟨hs,eq⟩)

theorem StrongADLadders.not_pr (h : StrongADLadders χ) (hc : ℵ₁ ≤ χ)
    (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ) :
    ¬ Pr (Order.succ χ) ℵ₁ :=
  fun p => h.not_G hc small p.to_G

end InfinitaryCombinatorics.ShelahGuessing
