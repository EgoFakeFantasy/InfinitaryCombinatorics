import InfinitaryCombinatorics.Principles.Square

/-!
# Small meeting families, local guessing and coherent lists

All sets of ordinals below μ use the same well-order `μ.ord.ToType`.
In particular a table supplied by an earlier row is literally a member of
every later row. The order type of a test set and its cardinality play
different roles.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal
universe u

abbrev Point (μ : Cardinal.{u}) := μ.ord.ToType

/-- A small family of countably infinite sets meeting every θ-set infinitely. -/
def H (θ ρ : Cardinal.{u}) : Prop :=
  ∃ F : Set (Set (Point ρ)), #F ≤ ρ ∧ (∀ h ∈ F, #h = ℵ₀) ∧
    ∀ X : Set (Point ρ), #X = θ → ∃ h ∈ F, #(h ∩ X : Set (Point ρ)) = ℵ₀

/-- The club and every row of a guessing sequence. `IsBot i` says that i is
the ordinal zero. `IsLUB w γ` records both boundedness and the actual supremum. -/
structure Guesses (μ κ : Cardinal.{u}) (E : Set (Point μ))
    (P : Point μ → Set (Set (Point μ))) : Prop where
  club : IsClub E
  multiple : ∀ j ∈ E, ℵ₀ ≤ #(Iio j) ∧ ∃ ξ : Ordinal.{u},
    typein LT.lt j = (#(Iio j)).ord * ξ
  table : ∀ j ∈ E, ∀ t ∈ P j, t ⊆ Iio j ∧ #t = ℵ₀ ∧ ∀ x ∈ t, ∃ y ∈ t, x < y
  mono : ∀ i ∈ E, ∀ j ∈ E, i < j → P i ⊆ P j
  width : ∀ j ∈ E, #(P j) < μ
  accumulation : ∀ w : Set (Point μ), typeLT w = κ.ord → ∀ γ, IsLUB w γ →
    γ ∈ PcfProject.StrictLimitPoints E →
    ∃ j ∈ PcfProject.StrictLimitPoints E, j < γ ∧
      ∃ t ∈ P j, #(w ∩ Iio j : Set (Point μ)) < κ ∧ #(t ∩ w : Set (Point μ)) = ℵ₀
  interval : ∀ i, IsBot i ∨ i ∈ E → ∀ j, IsLeast (E ∩ Ioi i) j →
    ∀ w : Set (Point μ), w ⊆ Ico i j → typeLT w = κ.ord →
      ∃ t ∈ P j, t ⊆ Ioo i j ∧ #(t ∩ w : Set (Point μ)) = ℵ₀

/-- Shelah's local guessing principle for countably infinite tables. -/
def Pr (μ κ : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ κ ∧ κ < μ ∧ ∃ E P, Guesses μ κ E P

/-- Lists need only capture the proper accumulation traces of one suitable
club at each point of cofinality ω₁. No coherence condition is imposed on
the individual entries of the lists. -/
def CoherentLists (χ : Cardinal.{u}) : Prop :=
  ∃ F : Point (Order.succ χ) → Set (Set (Point (Order.succ χ))),
    (∀ x ∈ PcfProject.StrictLimitPoints univ,
      #(F x) ≤ χ ∧ ∀ B ∈ F x, ClubBelow B x ∧ typeLT B ≤ χ.ord) ∧
    ∀ z : Point (Order.succ χ), Order.cof (Iio z) = ℵ₁ →
      ∃ C, ClubBelow C z ∧ typeLT C ≤ χ.ord ∧
        ∀ x < z, x ∈ PcfProject.StrictLimitPoints C → C ∩ Iio x ∈ F x

theorem limit_of_cof {X : Type u} [LinearOrder X] {z : X}
    (h : ℵ₀ ≤ Order.cof (Iio z)) : z ∈ PcfProject.StrictLimitPoints univ := by
  obtain ⟨a⟩ := Order.cof_ne_zero_iff.mp (aleph0_pos.trans_le h).ne'
  let : NoMaxOrder (Iio z) := (noTopOrder_iff_noMaxOrder _).mp
    (Order.cof_ne_one_iff.mp (one_lt_aleph0.trans_le h).ne')
  refine ⟨⟨a.val,a.property⟩, fun x hx => ?_⟩
  obtain ⟨b,hb⟩ := exists_gt (⟨x,hx⟩ : Iio z)
  exact ⟨b.val,mem_univ _,hb,b.property⟩

theorem CoherentLists.of_weakSquare {χ : Cardinal.{u}} (h : WeakSquare χ) :
    CoherentLists χ := by
  obtain ⟨F,hF,hw⟩ := h
  refine ⟨F, fun x hx => ⟨hw x hx, fun C hc =>
    ⟨((hF x hx).2 C hc).1, ((hF x hx).2 C hc).2.1⟩⟩, fun z hz => ?_⟩
  have hl := limit_of_cof (aleph0_lt_aleph_one.le.trans_eq hz.symm)
  obtain ⟨C,hC⟩ := (hF z hl).1
  exact ⟨C,(hF z hl).2 C hC⟩

end InfinitaryCombinatorics.ShelahGuessing
