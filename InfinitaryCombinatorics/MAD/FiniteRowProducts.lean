import InfinitaryCombinatorics.MAD.ProductRows

/-!
# Products of variable finite rows

One lower bound on the row lengths works before the index set,
factors, actual lengths and entries are chosen. Only the prescribed
initial segment of each finite row is used.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants Topology

variable {P : ∀ X : Type, TopologicalSpace X → Prop} {κ : Cardinal.{0}} {h l : ℕ → ℕ}

/-- The selected indices lie below l n even when the actual row is longer. -/
def SmallProductsFiniteRows (P : ∀ X : Type, TopologicalSpace X → Prop)
    (κ : Cardinal.{0}) (h l : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) (X : ι → Type) [t : ∀ i, TopologicalSpace (X i)],
    #ι < κ → (∀ i, P (X i) (t i)) →
    ∀ m : ℕ → ℕ, (∀ n, l n ≤ m n) →
    ∀ u : ∀ n, Fin (m n) → ∀ i, X i,
    ∃ (D : Set ℕ) (H : ℕ → Finset ℕ) (x : ∀ i, X i), D.Infinite ∧
      (∀ n ∈ D, ∀ j ∈ H n, j < l n) ∧
      (∀ r : ℕ, ∃ N, ∀ n ∈ D, N ≤ n → r * h n < (H n).card) ∧
      ∀ V ∈ 𝓝 x, ∃ N, ∀ n ∈ D, N ≤ n → ∀ j : Fin (m n), j.val ∈ H n → u n j ∈ V

theorem SmallProductsWideRows.finite (rows : SmallProductsWideRows P κ h l)
    (pos : ∀ n, 0 < l n) : SmallProductsFiniteRows P κ h l := by
  intro ι X t size good m len u
  let v (n j : ℕ) := if he : j < m n then u n ⟨j,he⟩ else u n ⟨0,(pos n).trans_le (len n)⟩
  obtain ⟨D,H,x,inf,sub,large,conv⟩ := rows ι X size good v
  refine ⟨D,H,x,inf,sub,large,?_⟩
  intro V hv
  obtain ⟨N,tail⟩ := conv V hv
  refine ⟨N,fun n hn ge j hj => ?_⟩
  simpa only [v,dite_eq_left j.isLt] using tail n hn ge j.val hj

theorem SmallProductsFiniteRows.wide (rows : SmallProductsFiniteRows P κ h l) :
    SmallProductsWideRows P κ h l := by
  intro ι X t size good u
  obtain ⟨D,H,x,inf,sub,large,conv⟩ :=
    rows ι X size good l (fun _ => le_rfl) (fun n j => u n j.val)
  refine ⟨D,H,x,inf,sub,large,?_⟩
  intro V hv
  obtain ⟨N,tail⟩ := conv V hv
  exact ⟨N,fun n hn ge j hj => tail n hn ge ⟨j,sub n hn j hj⟩ hj⟩

theorem small_products_seqCompact_iff_finite (gap : boundingNumber < κ.ord.cof) :
    SmallProductsSeqCompact P κ ↔
      ∀ h : ℕ → ℕ, (∀ n, 0 < h n) → ∃ l : ℕ → ℕ, (∀ n, (n+1)^2 * h n ≤ l n) ∧
        SmallProductsFiniteRows P κ h l := by
  constructor
  · intro prod h pos
    obtain ⟨l,large,rows⟩ := prod.uniform_rows gap h pos
    exact ⟨l,large,rows.finite fun n =>
      (mul_pos (pow_pos (Nat.succ_pos n) 2) (pos n)).trans_le (large n)⟩
  intro fin
  obtain ⟨l,_,rows⟩ := fin (fun _ => 1) (fun _ => Nat.zero_lt_one)
  exact rows.wide.seqCompact

end InfinitaryCombinatorics.MADTheory
