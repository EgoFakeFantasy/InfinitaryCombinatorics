import InfinitaryCombinatorics.Forcing.LongChain

/-! Countable supports at uncountable cofinality. The hypothesis on
a support is concrete: every cut past it already contains the Boolean
value of the condition. Neither the sizes of the Boolean completions
nor a chain condition on the stages are assumed. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

namespace LongLimit

variable {κ : Cardinal.{0}} {Q : Type} [Preorder Q]
  {P : κ.ord.ToType → Type} [∀ i, Preorder (P i)]
  {e : ∀ i, CompleteLatticeHom (Completion (P i)) (Completion Q)}

private theorem bound_support {X : Type} [LinearOrder X] (unc : ℵ₀ < Order.cof X)
    (s : Set X) (count : s.Countable) : ∃ x, ∀ y ∈ s, y < x := by
  by_contra! bad
  exact unc.not_ge ((Order.cof_le bad).trans (le_aleph0_iff_set_countable.mpr count))

theorem countable_support (reg : κ.IsRegular) (big : ℵ₁ < κ)
    (inj : ∀ i, Function.Injective (e i))
    (nested : Monotone (fun i => range (e i))) (size : ∀ i, #(P i) < κ)
    (last : ∀ q : Q, ∃ s : Set κ.ord.ToType, s.Countable ∧
      ∀ i, (∀ j ∈ s, j < i) → cone q ∈ range (e i))
    (early : ∀ i, ∀ p : P i, ∃ s : Set (Iio i), s.Countable ∧
      ∀ j : Iio i, (∀ k ∈ s, k < j) → e i (cone p) ∈ range (e j.val)) :
    LongLimit e := by
  have cof : Order.cof κ.ord.ToType = κ := (Ordinal.cof_toType _).trans reg.cof_ord
  refine of_small_stages reg big inj nested ?_ size ?_
  · intro b nz
    obtain ⟨_,⟨q,rfl⟩,l⟩ := cone_dense.2 b nz
    obtain ⟨s,c,hs⟩ := last q
    obtain ⟨i,h⟩ := bound_support ((aleph0_lt_aleph_one.trans big).trans_eq cof.symm) s c
    obtain ⟨a,eq⟩ := hs i h
    exact ⟨i,a,fun z => cone_pos q (eq.symm.trans z),eq.le.trans l⟩
  intro i co a nz
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 a nz
  obtain ⟨s,c,hs⟩ := early i p
  obtain ⟨j,h⟩ := bound_support (aleph0_lt_aleph_one.trans_eq co.symm) s c
  obtain ⟨b,eq⟩ := hs j h
  have pos : b ≠ ⊥ := by
    intro z
    rw [z,map_bot] at eq
    exact cone_pos p (inj i (eq.symm.trans (map_bot _).symm))
  obtain ⟨_,⟨q,rfl⟩,m⟩ := cone_dense.2 b pos
  exact ⟨j.val,j.property,q,(OrderHomClass.mono (e j.val) m).trans
    (eq.le.trans (OrderHomClass.mono (e i) l))⟩

end LongLimit
end InfinitaryCombinatorics.Forcing
