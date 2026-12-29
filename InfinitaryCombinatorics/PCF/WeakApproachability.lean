import InfinitaryCombinatorics.PCF.SingularWeakCover

/-!
# Approachable points support the earlier weak covering requirement

One sequence suffices for every approachable point of cofinality ℵ₁.
No extra club is needed for this pointwise conversion.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal
open ShelahGuessing (Level CofinalIn)
universe u
variable {χ : Cardinal.{u}}

/-- Keep the countably infinite entries of the approachability list
in their original positions. A bounded part of a minimal cofinal row
has at most countable size. -/
theorem weak_tables_of_approachable (inf : ℵ₀ ≤ χ) (P : Level χ → Set (Level χ)) :
    ∃ D : Level χ → Set (Level χ), (∀ i, #(D i) = ℵ₀) ∧
      ∀ γ, Order.cof (Iio γ) = ℵ₁ → Approachable P γ →
        ∃ A, CofinalIn A γ ∧ ∀ B ⊆ A, #B = ℵ₀ →
          ∃ i < γ, D i ⊆ Iio γ ∧ B ⊆ D i := by
  classical
  obtain ⟨T,size⟩ := le_mk_iff_exists_set.mp
    (show ℵ₀ ≤ #(Level χ) from (inf.trans (Order.le_succ _)).trans_eq (mk_ord_toType _).symm)
  let D (i) := if #(P i) = ℵ₀ then P i else T
  refine ⟨D,?_,?_⟩
  · intro i
    unfold D
    split
    · assumption
    exact size
  rintro γ cf ⟨A,sub,cof,ord,read⟩
  have good : CofinalIn A γ := ⟨sub,cof⟩
  refine ⟨A,good,?_⟩
  intro B below cnt
  obtain ⟨y,hy,bd⟩ := good.bound below (cnt.trans_lt (aleph0_lt_aleph_one.trans_eq cf.symm))
  obtain ⟨i,hi,eq⟩ := read y hy
  have small := lt_aleph_one_iff.mp
    (ShelahGuessing.size_cut (ord.trans (congrArg Cardinal.ord cf)) good.lub hy)
  have inc := subset_inter below bd
  have full : #(P i) = ℵ₀ := by
    rw [eq]
    exact le_antisymm small (cnt.ge.trans (mk_le_mk_of_subset inc))
  refine ⟨i,hi,?_⟩
  rw [show D i = P i from ite_eq_left full,eq]
  exact ⟨inter_subset_left.trans sub,inc⟩

theorem weak_of_approachabilitySmall (inf : ℵ₀ ≤ χ)
    (small : ApproachabilitySmall {γ : Level χ | Order.cof (Iio γ) = ℵ₁}) :
    ShelahGuessing.W χ := by
  obtain ⟨P,_,C,hC,read⟩ := small
  obtain ⟨D,card,hit⟩ := weak_tables_of_approachable inf P
  exact ⟨D,C,card,hC,fun γ hγ cf => hit γ cf (read γ hγ cf)⟩

theorem stationary_not_approachable_of_not_W (inf : ℵ₀ ≤ χ)
    (fail : ¬ ShelahGuessing.W χ) (P : Level χ → Set (Level χ)) :
    IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧ ¬ Approachable P γ} := by
  by_contra bad
  obtain ⟨C,hC,disj⟩ := not_isStationary_iff.mp bad
  obtain ⟨D,card,hit⟩ := weak_tables_of_approachable inf P
  apply fail
  refine ⟨D,C,card,hC,?_⟩
  intro γ hγ cf
  apply hit γ cf
  by_contra miss
  exact Set.disjoint_left.mp disj ⟨cf,miss⟩ hγ

end InfinitaryCombinatorics.PCF
