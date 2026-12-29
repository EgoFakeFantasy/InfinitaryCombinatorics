import InfinitaryCombinatorics.MAD.TriangleProduct
import InfinitaryCombinatorics.MAD.ChainUltrafilter

/-!
# Triangular products as points of the Stone–Čech remainder

The outer ultrafilter chooses columns. The inner ultrafilter reads rows
within a column. The product ideal already extends W, so its exact dual
gives a point missing every chain locus with a W-small level.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set SetIdeal Filter

private theorem dual_data (u : FreeUltra) :
    Admissible (ofFilter u.val.toFilter) ∧ (ofFilter u.val.toFilter).IsUltrafilterDual := by
  have proper : (ofFilter u.val.toFilter).IsProper := by
    rw [← dual_neBot_iff,dual_ofFilter]
    infer_instance
  refine ⟨⟨proper,fun n => ?_⟩,proper,fun p => ?_⟩
  · change ({n} : Set ℕ)ᶜ ∈ u.val
    exact Ultrafilter.compl_mem_iff_notMem.mpr fun h =>
      infinite (p := u) h (finite_singleton n)
  by_cases h : {n | p n} ∈ u.val
  · right
    change {n | ¬¬ p n} ∈ u.val
    simpa only [not_not] using h
  left
  exact Ultrafilter.compl_mem_iff_notMem.mpr h

private def productIdeal (u v : FreeUltra) : SetIdeal ℕ :=
  ((ofFilter u.val.toFilter).product (ofFilter v.val.toFilter)).pushforward Triangular.code

private theorem product_data (u v : FreeUltra) :
    Admissible (productIdeal u v) ∧ (productIdeal u v).IsUltrafilterDual ∧
      PcfProject.Ideal.Le Triangular.W (productIdeal u v) :=
  Triangular.product_extension (dual_data u).1 (dual_data v).1 (dual_data u).2 (dual_data v).2

/-- The free ultrafilter with the exact dual of the coded product as its filter. -/
def productPoint (u v : FreeUltra) : FreeUltra := by
  let J := productIdeal u v
  have adm := (product_data u v).1
  have ul := (product_data u v).2.1
  have decide (s : Set ℕ) : sᶜ ∉ dual J ↔ s ∈ dual J := by
    rw [mem_dual,compl_compl,mem_dual]
    exact ⟨fun h => (ul.small_or_compl_small (· ∈ s)).resolve_left h,
      fun h hs => ul.not_small_and_compl_small (· ∈ s) ⟨hs,h⟩⟩
  refine ⟨Ultrafilter.ofComplNotMemIff (dual J) decide,?_⟩
  change dual J ≤ atTop
  rw [← Nat.cofinite_eq_atTop]
  intro s hs
  exact adm.finite_small (a := sᶜ) hs

theorem productPoint_filter (u v : FreeUltra) :
    (productPoint u v).val.toFilter =
      dual (((ofFilter u.val.toFilter).product (ofFilter v.val.toFilter)).pushforward
        Triangular.code) := rfl

theorem mem_productPoint (u v : FreeUltra) (s : Set ℕ) :
    s ∈ (productPoint u v).val ↔ {i | {k | Nat.pair k i ∈ s} ∈ v.val} ∈ u.val := by
  change s ∈ (productPoint u v).val.toFilter ↔ _
  rw [productPoint_filter,mem_dual,Triangular.product_small_iff]
  change {i | ¬¬ ({k | ¬ Nat.pair k i ∈ sᶜ} ∈ v.val)} ∈ u.val ↔ _
  simp only [mem_compl_iff,not_not]

theorem productPoint_le_dual_W (u v : FreeUltra) :
    (productPoint u v).val.toFilter ≤ dual Triangular.W := by
  rw [productPoint_filter]
  intro s hs
  exact (product_data u v).2.2 _ ((mem_dual _ s).mp hs)

theorem productPoint_notMem_chainLocus (u v : FreeUltra) {A : ℕ → Set ℕ}
    (small : ∀ n, Triangular.W.Small (· ∈ A n)) :
    productPoint u v ∉ chainLocus A :=
  notMem_chainLocus_of_small (p := productPoint u v) (A := A) (n := 0)
    (productPoint_le_dual_W u v) (small 0)

end InfinitaryCombinatorics.FreeUltra
