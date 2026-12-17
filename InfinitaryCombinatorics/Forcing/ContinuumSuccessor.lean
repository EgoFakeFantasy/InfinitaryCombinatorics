import InfinitaryCombinatorics.Forcing.Counting

/-! Countable powers at the successor of the continuum. Extracted from
`MdIteration` for the Hechler and eventually different presentations. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal

theorem next_continuum :
    (Order.succ (𝔠 : Cardinal.{0})) ^ ℵ₀ = Order.succ 𝔠 := by
  let κ : Cardinal.{0} := Order.succ 𝔠
  let J := κ.ord.ToType
  have sz : #J = κ := mk_ord_toType _
  have reg : κ.IsRegular := isRegular_succ aleph0_lt_continuum.le
  have unc : ℵ₀ < κ := aleph0_lt_continuum.trans (Order.lt_succ _)
  have co : Order.cof J = κ := (Ordinal.cof_toType _).trans reg.cof_ord
  let U (i : J) : Set (ℕ → J) := range fun f : ℕ → Iio i => fun n => (f n).val
  have small (i : J) : #(U i) ≤ #J := by
    have hi : #(Iio i) < κ := lt_ord.mp (Ordinal.typein_lt_self i)
    exact mk_range_le.trans ((count_sequences (Order.lt_succ_iff.mp hi) continuum_power_aleph0).trans
      ((Order.lt_succ _).le.trans_eq sz.symm))
  have cover : Set.univ ⊆ ⋃ i, U i := by
    intro f _
    have b : ∃ i, ∀ j ∈ range f, j < i := by
      by_contra! bad
      exact unc.not_ge (co.ge.trans ((Order.cof_le bad).trans (mk_range_le.trans_eq mk_nat)))
    obtain ⟨i,h⟩ := b
    exact mem_iUnion.mpr ⟨i,fun n => ⟨f n,h _ (mem_range_self n)⟩,rfl⟩
  have bound : #(Set.univ : Set (ℕ → J)) ≤ #J := (mk_le_mk_of_subset cover).trans
    ((mk_iUnion_le _).trans ((mul_le_mul_right (ciSup_le' small) _).trans_eq
      (mul_eq_self (unc.le.trans_eq sz.symm))))
  refine le_antisymm ?_ (self_le_power _ one_le_aleph0)
  simpa only [mk_univ,mk_arrow,lift_id,mk_nat,sz] using bound

end InfinitaryCombinatorics.Forcing.StemIteration
