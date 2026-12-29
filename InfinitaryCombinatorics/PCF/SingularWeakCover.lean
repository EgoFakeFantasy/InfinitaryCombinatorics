import InfinitaryCombinatorics.PCF.SingularSlices

/-!
# Earlier covers of one cofinal set at a successor

The cofinal set may depend on the requested point. The index and the
entire covering table are below the point. The countable covering
bound is used only at cardinals strictly below χ.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal
open ShelahGuessing (Level CofinalIn)
universe u
variable {χ : Cardinal.{u}} {E : Level χ → Level χ → Set (Level χ)}

/-- One schedule for every requested point of uncountable cofinality.
Include the truncation point as well as the length and row index in
the scheduling bound. -/
theorem weak_tables_of_slices (big : ℵ₀ < χ)
    (small : ∀ ρ < χ, ℵ₀ < ρ → countableCof ρ < Order.succ χ) (slices : NarrowSlices E) :
    ∃ (D : Level χ → Set (Level χ)) (C : Set (Level χ)),
      (∀ i, #(D i) = ℵ₀) ∧ IsClub C ∧
      ∀ γ ∈ C, ℵ₀ < Order.cof (Iio γ) → EarlyApproximation E γ →
        ∃ A, CofinalIn A γ ∧ ∀ B ⊆ A, #B = ℵ₀ →
          ∃ i < γ, D i ⊆ Iio γ ∧ B ⊆ D i := by
  have reg := isRegular_succ big.le
  have hu := big.trans (Order.lt_succ χ)
  choose P cover width using fun ζ => slices ζ
  let S (ζ : Level χ) (n : Point (ℵ₀ : Cardinal.{u})) (ξ : Level χ) :=
    ⋃ p : P ζ n, E ξ p.val.val
  choose F num sizes hit using fun ζ n ξ =>
    countable_tables_on hu (S ζ n ξ) (small _ (width ζ n ξ))
  let rows (α : Level χ) :=
    ⋃ ζ : Iic α, ⋃ ξ : Iic α, ⋃ n : Point (ℵ₀ : Cardinal.{u}),
      (fun t : Set (Level χ) => t ∩ Iio α) '' F ζ.val n ξ.val
  have few (α) : #(rows α) < Order.succ χ := by
    have top : ℵ₀ ≤ #(Level χ) := hu.le.trans_eq (mk_ord_toType _).symm
    have seg : #(Iic α) < Order.succ χ :=
      (mk_Iic_lt α (by simp [Level,ShelahGuessing.Point]) top).trans_eq (mk_ord_toType _)
    apply (card_iUnion_lt_iff_forall_of_isRegular reg seg).mpr
    intro ζ
    apply (card_iUnion_lt_iff_forall_of_isRegular reg seg).mpr
    intro ξ
    exact (card_iUnion_lt_iff_forall_of_isRegular reg
      ((mk_ord_toType ℵ₀).trans_lt hu)).mpr fun n => mk_image_le.trans_lt (num ζ.val n ξ.val)
  obtain ⟨D,C,card,club,early⟩ := ShelahGuessing.enumerate_lists reg hu rows few
  refine ⟨D,C,card,club,?_⟩
  rintro γ hγ high ⟨ζ,hζ,e,cof,approx⟩
  obtain ⟨n,A,hA,read⟩ := cofinal_slice high (cover ζ) e cof approx
  refine ⟨A,hA,?_⟩
  intro B hB eq
  obtain ⟨ξ,hξ,sub⟩ := read B hB eq
  obtain ⟨t,ht,left⟩ := hit ζ n ξ B sub eq.le
  obtain ⟨β,hβ,bd⟩ := hA.bound hB (eq.trans_lt high)
  let α := max ζ (max ξ β)
  have lt : α < γ := max_lt hζ (max_lt hξ hβ)
  have zle : ζ ≤ α := le_max_left _ _
  have xle : ξ ≤ α := (le_max_left _ _).trans (le_max_right _ _)
  have ble : β ≤ α := (le_max_right _ _).trans (le_max_right _ _)
  have inc : B ⊆ t ∩ Iio α := subset_inter left (bd.trans (Iio_subset_Iio ble))
  have full : #(t ∩ Iio α : Set (Level χ)) = ℵ₀ := le_antisymm
    ((mk_le_mk_of_subset inter_subset_left).trans (sizes ζ n ξ t ht).2)
    (eq.ge.trans (mk_le_mk_of_subset inc))
  have mem : t ∩ Iio α ∈ rows α := mem_iUnion.mpr
    ⟨⟨ζ,zle⟩,mem_iUnion.mpr ⟨⟨ξ,xle⟩,mem_iUnion.mpr ⟨n,t,ht,rfl⟩⟩⟩
  obtain ⟨i,hi,decode⟩ := early γ hγ α lt _ mem full
  refine ⟨i,hi,?_,?_⟩ <;> rw [decode]
  · exact inter_subset_right.trans (Iio_subset_Iio lt.le)
  exact inc

theorem weak_of_slices (big : ℵ₀ < χ)
    (small : ∀ ρ < χ, ℵ₀ < ρ → countableCof ρ < Order.succ χ)
    (slices : NarrowSlices E) {B : Set (Level χ)} (club : IsClub B)
    (requests : ∀ γ ∈ B, Order.cof (Iio γ) = ℵ₁ → EarlyApproximation E γ) :
    ShelahGuessing.W χ := by
  obtain ⟨D,C,card,hC,read⟩ := weak_tables_of_slices big small slices
  exact ⟨D,_,card,hC.inter (ShelahGuessing.level_cof big.le) club,fun γ hγ cf =>
    read γ hγ.1 (aleph0_lt_aleph_one.trans_eq cf.symm) (requests γ hγ.2 cf)⟩

/-- The same strictly local assumption supplies the meeting family
needed to pass from W to G and Pr. -/
theorem meeting_of_local_countableCof (big : ℵ₁ ≤ χ)
    (small : ∀ ρ < χ, ℵ₀ < ρ → countableCof ρ < Order.succ χ) :
    ShelahGuessing.H ℵ₁ χ := by
  have inf := aleph0_lt_aleph_one.le.trans big
  choose F num sizes hit using fun x : Point χ =>
    countable_tables_on (inf.trans_lt (Order.lt_succ χ)) (Iio x) (small _ (initial_small x))
  have bound : #(⋃ x, F x) ≤ χ :=
    union_size inf (mk_ord_toType _).le (fun x => Order.lt_succ_iff.mp (num x))
  refine ⟨{t ∈ ⋃ x, F x | #t = ℵ₀},(mk_le_mk_of_subset (sep_subset _ _)).trans bound,
    fun _ h => h.2,?_⟩
  intro A hA
  obtain ⟨x,_,eq⟩ := ShelahGuessing.first_segment (aleph0_lt_aleph_one.trans_eq hA.symm)
  obtain ⟨t,ht,sub⟩ := hit x _ inter_subset_right eq.le
  have card := le_antisymm (sizes x t ht).2 (eq.ge.trans (mk_le_mk_of_subset sub))
  exact ⟨t,⟨mem_iUnion.mpr ⟨x,ht⟩,card⟩,
    le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans_eq card)
      (eq.ge.trans (mk_le_mk_of_subset (subset_inter sub inter_subset_left)))⟩

theorem stationary_not_early_of_not_W (big : ℵ₀ < χ)
    (small : ∀ ρ < χ, ℵ₀ < ρ → countableCof ρ < Order.succ χ)
    (fail : ¬ ShelahGuessing.W χ) (slices : NarrowSlices E) :
    IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧ ¬ EarlyApproximation E γ} := by
  by_contra bad
  obtain ⟨B,hB,disj⟩ := not_isStationary_iff.mp bad
  apply fail
  refine weak_of_slices big small slices hB ?_
  intro γ hγ cf
  by_contra miss
  exact Set.disjoint_left.mp disj ⟨cf,miss⟩ hγ

theorem stationary_not_early_of_not_pr (big : ℵ₁ ≤ χ)
    (small : ∀ ρ < χ, ℵ₀ < ρ → countableCof ρ < Order.succ χ)
    (fail : ¬ ShelahGuessing.Pr (Order.succ χ) ℵ₁) (slices : NarrowSlices E) :
    IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧ ¬ EarlyApproximation E γ} :=
  stationary_not_early_of_not_W (aleph0_lt_aleph_one.trans_le big) small
    (fun h => fail (h.pr big (meeting_of_local_countableCof big small))) slices

end InfinitaryCombinatorics.PCF
