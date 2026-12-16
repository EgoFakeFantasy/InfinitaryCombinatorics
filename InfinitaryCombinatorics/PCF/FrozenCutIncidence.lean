import InfinitaryCombinatorics.PCF.FrozenCutRead

/-!
# Synchronizing the full countable incidence vector for each label
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
/-- One threshold works for all rows simultaneously. It can depend on
the tested generator, but not on a row selector or a product ideal. -/
theorem FrozenTrace.synchronize (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (ν : Cardinal.{u}) :
    ∃ t < i, ∀ j ∈ cutSlice C i D, t < j → ∀ n : ℕ, ((j,n) ∈ G ν ↔ (i,n) ∈ G ν) := by
  obtain ⟨⟨z⟩,_⟩ := initial_limit (one_lt_aleph0.trans p.uncountable)
  have one (n : ℕ) : ∃ t : Iio i, ∀ j ∈ cutSlice C i D, t.val < j →
      (j,n) ∈ G ν → (i,n) ∈ G ν := by
    by_cases hx : (i,n) ∈ G ν
    · exact ⟨z,fun _ _ _ _ => hx⟩
    by_contra hn
    apply hx
    apply p.reflect_pair h
    refine ⟨⟨z.val,z.property⟩,fun l hl => ?_⟩
    by_contra hy
    exact hn ⟨⟨l,hl⟩,fun j hj hj' hm =>
      (hy ⟨j,⟨hj,hm⟩,hj',hj.2.choose⟩).elim⟩
  choose t ht using one
  let w (n : ULift.{u} ℕ) := t n.down
  obtain ⟨x,hx⟩ := not_isCofinal_iff.mp (show ¬ IsCofinal (range w) from
    fun h' => p.uncountable.not_ge ((Order.cof_le h').trans (mk_range_le.trans_eq (by simp))))
  refine ⟨x.val,x.property,fun j hj hj' n => ⟨?_,?_⟩⟩
  · have hn : t n < x := hx _ (mem_range_self (f := w) (ULift.up n))
    exact ht n j hj ((show (t n).val < x.val from hn).trans hj')
  exact fun hm => h.system.transitive _ _ hm (p.read j hj n)

end InfinitaryCombinatorics.PCF
