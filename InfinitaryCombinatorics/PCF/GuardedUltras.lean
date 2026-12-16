import InfinitaryCombinatorics.PCF.GuardedIdeal

/-!
# Testing a guarded ideal on all admissible ultrafilters
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {J L K U : Ideal X}
  {a b : X → Cardinal.{u}} {τ μ : Cardinal.{u}}

theorem guardedIdeal_small_iff {S : X → Prop} :
    (guardedIdeal J L).Small S ↔
    ∀ V : Ideal X, V.IsUltrafilterDual → J.Le V → L.Le V → V.Small S := by
  constructor
  · intro h V _ hj hl
    exact guardedIdeal_le.mpr ⟨hj,hl⟩ _ h
  intro h
  by_contra hn
  obtain ⟨V,hv,he,hS⟩ :=
    (SetIdeal.positive_iff_ultra (guardedIdeal J L) {x | S x}).mp hn
  obtain ⟨hj,hl⟩ := guardedIdeal_le.mp he
  exact (hv.small_iff_not_eventually S).mp (h V hv hj hl) hS

theorem guardedIdeal_eq_of_ultra
    (h : ∀ V : Ideal X, V.IsUltrafilterDual → J.Le V → (L.Le V ↔ K.Le V)) :
    guardedIdeal J L = guardedIdeal J K := by
  apply Ideal.ext
  intro S
  rw [guardedIdeal_small_iff,guardedIdeal_small_iff]
  constructor
  · intro hs V hv hj hk
    exact hs V hv hj ((h V hv hj).mpr hk)
  intro hs V hv hj hl
  exact hs V hv hj ((h V hv hj).mp hl)

end InfinitaryCombinatorics.PCF
