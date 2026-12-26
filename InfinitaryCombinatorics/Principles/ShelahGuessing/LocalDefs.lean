import InfinitaryCombinatorics.Principles.ShelahGuessing.Initial

/-! # Two local principles on the successor of χ

The covering principle W requires the entire covering set to be below
the target point. G requires only an infinite intersection there. For
both principles the index must be strictly below that point.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal PcfProject
universe u

abbrev Level (χ : Cardinal.{u}) := Point (Order.succ χ)

def CofinalIn {X : Type u} [LinearOrder X] (w : Set X) (γ : X) : Prop :=
  w ⊆ Iio γ ∧ γ ∈ StrictLimitPoints w

def G (χ : Cardinal.{u}) : Prop :=
  ∃ (D : Level χ → Set (Level χ)) (C : Set (Level χ)),
    (∀ x, #(D x) = ℵ₀) ∧ IsClub C ∧
    ∀ γ ∈ C, Order.cof (Iio γ) = ℵ₁ →
      ∀ w, CofinalIn w γ → typeLT w = (ℵ₁ : Cardinal.{u}).ord →
        ∃ i < γ, #(D i ∩ w : Set (Level χ)) = ℵ₀

def W (χ : Cardinal.{u}) : Prop :=
  ∃ (D : Level χ → Set (Level χ)) (C : Set (Level χ)),
    (∀ x, #(D x) = ℵ₀) ∧ IsClub C ∧
    ∀ γ ∈ C, Order.cof (Iio γ) = ℵ₁ →
      ∃ A, CofinalIn A γ ∧ ∀ B ⊆ A, #B = ℵ₀ →
        ∃ i < γ, D i ⊆ Iio γ ∧ B ⊆ D i

variable {X : Type u} [LinearOrder X] {w : Set X} {γ : X}

/-- On the indicated cofinality class, the strict-limit formulation is
equivalent to ordinary cofinality in the initial segment. -/
theorem cofinalIn_iff (hc : ℵ₀ ≤ Order.cof (Iio γ)) :
    CofinalIn w γ ↔ w ⊆ Iio γ ∧ IsCofinal {x : Iio γ | x.val ∈ w} := by
  constructor
  · rintro ⟨hs,ha⟩
    refine ⟨hs,fun x => ?_⟩
    obtain ⟨y,hy,hxy,hyγ⟩ := ha.2 x.val x.property
    exact ⟨⟨y,hyγ⟩,hy,hxy.le⟩
  rintro ⟨hs,hu⟩
  have hl := limit_of_cof hc
  refine ⟨hs,hl.1,fun x hx => ?_⟩
  obtain ⟨y,_,hxy,hyγ⟩ := hl.2 x hx
  obtain ⟨z,hz,hyz⟩ := hu ⟨y,hyγ⟩
  exact ⟨z.val,hz,hxy.trans_le hyz,z.property⟩

theorem CofinalIn.lub (h : CofinalIn w γ) : IsLUB w γ := by
  refine ⟨fun _ hx => (mem_Iio.mp (h.1 hx)).le,fun y hy => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨x,hx,hyx,_⟩ := h.2.2 y hlt
  exact hyx.not_ge (hy hx)

theorem CofinalIn.cof_le (h : CofinalIn w γ) : Order.cof (Iio γ) ≤ #w :=
  (cof_of_trace h.1 h.2).trans_le (Order.cof_le_cardinalMk _)

theorem CofinalIn.bound (h : CofinalIn w γ) {B : Set X} (hb : B ⊆ w)
    (hc : #B < Order.cof (Iio γ)) : ∃ x < γ, B ⊆ Iio x := by
  let f : B → Iio γ := fun b => ⟨b.val,h.1 (hb b.property)⟩
  have hn : ¬ IsCofinal (range f) :=
    fun hm => hc.not_ge ((Order.cof_le hm).trans mk_range_le)
  obtain ⟨x,hx⟩ := not_isCofinal_iff.mp hn
  exact ⟨x.val,x.property,fun b hm => hx _ (mem_range_self (⟨b,hm⟩ : B))⟩

end InfinitaryCombinatorics.ShelahGuessing
