import InfinitaryCombinatorics.Bridges.Palomar.FiniteArity
import InfinitaryCombinatorics.Bridges.Atlas.Ramsey
import InfinitaryCombinatorics.Partitions.Calculus
import Mathlib.Data.Finset.Sort

/-! Finite-exponent arrows on the original vertex set. A single well-order
suffices for every arity. Sorting only occurs in the proof. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u v
variable {V : Type u} {K : Type v} {μ κ : Cardinal.{u}}

theorem FiniteArrow.ramsey [Infinite V] [Finite K] (n : ℕ) : FiniteArrow V K n ℵ₀ := by
  intro c
  obtain ⟨s,_,hi,k,hm⟩ := Atlas.infinite_ramsey (Set.infinite_univ (α := V)) n c
  obtain ⟨t,ht,he⟩ := le_mk_iff_exists_subset.mp (aleph0_le_mk_iff.mpr hi.to_subtype)
  exact ⟨t,k,he,fun a ha h => hm a ha (h.trans ht)⟩

/-- A total symmetric function can be read as a colouring of two-element sets. -/
theorem PairColoring.exists_finset (c : PairColoring V K) [Nonempty K] :
    ∃ f : Finset V → K, ∀ x y : V, ∀ _ : x ≠ y, ∀ a : Finset V,
      (↑a : Set V) = {x,y} → f a = c.color x y := by
  classical
  have ex (a : Finset V) : ∃ k : K, ∀ x y : V, x ≠ y → (↑a : Set V) = {x,y} → k = c.color x y := by
    by_cases h : a.card = 2
    · obtain ⟨p,q,_,rfl⟩ := Finset.card_eq_two.mp h
      refine ⟨c.color p q,fun x y hn he => ?_⟩
      have hx : x ∈ ({p,q} : Finset V) := show x ∈ (↑({p,q} : Finset V) : Set V) by
        rw [he]; simp
      have hy : y ∈ ({p,q} : Finset V) := show y ∈ (↑({p,q} : Finset V) : Set V) by
        rw [he]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
        first | rfl | exact c.symm _ _ | exact (hn rfl).elim
    refine ⟨Classical.arbitrary K,fun x y hn he => (h ?_).elim⟩
    exact Finset.card_eq_two.mpr ⟨x,y,hn,Finset.coe_injective (by simpa using he)⟩
  choose f hf using ex
  exact ⟨f,fun x y hn a => hf a x y hn⟩

theorem finiteArrow_two_iff [Nonempty K] : FiniteArrow V K 2 μ ↔ PairPartition V K μ := by
  classical
  constructor
  · intro h c
    obtain ⟨f,hf⟩ := c.exists_finset
    obtain ⟨s,k,hs,hm⟩ := h f
    refine ⟨s,k,hs,fun x hx y hy hn => ?_⟩
    rw [← hf x y hn {x,y} (by simp)]
    exact hm _ (Finset.card_eq_two.mpr ⟨x,y,hn,rfl⟩) (by simp [Set.insert_subset_iff,hx,hy])
  · intro h f
    let c : PairColoring V K := ⟨fun x y => f {x,y}, fun x y => congrArg f (Finset.pair_comm x y)⟩
    obtain ⟨s,k,hs,hm⟩ := h c
    refine ⟨s,k,hs,fun a ha hsub => ?_⟩
    obtain ⟨x,y,hn,rfl⟩ := Finset.card_eq_two.mp ha
    exact hm x (hsub (by simp)) y (hsub (by simp)) hn

/-- One set works simultaneously up to the given finite bound. The palette may depend on arity. -/
theorem erdosRado_simultaneous (hk : ℵ₀ ≤ κ) (N : ℕ)
    (hv : Order.succ (bethTower κ (N - 1)) ≤ #V)
    {C : ℕ → Type u} (hc : ∀ n, #(C n) ≤ κ) (c : ∀ n, Finset V → C n) :
    ∃ s : Set V, #s = Order.succ κ ∧ ∀ n, n ≤ N →
      ∃ k, ∀ a : Finset V, a.card = n → (↑a : Set V) ⊆ s → c n a = k := by
  classical
  obtain ⟨lo,wf⟩ := exists_wellFoundedLT V
  let d (n : ℕ) (t : Fin n ↪o V) := c n (Finset.univ.map t.toEmbedding)
  obtain ⟨e,he⟩ := Palomar.finiteArityHomogeneousUpTo_all κ hk N V hv C hc d
  refine ⟨range e, (mk_range_eq e e.injective).trans (mk_ord_toType _),fun n hn => ?_⟩
  by_cases h : ∃ a : Finset V, a.card = n ∧ (↑a : Set V) ⊆ range e
  · obtain ⟨a,ha,hs⟩ := h
    refine ⟨c n a,fun b hb ht => ?_⟩
    have key := he n hn (b.orderEmbOfFin hb) (a.orderEmbOfFin ha)
      (fun i => ht (b.orderEmbOfFin_mem hb i)) (fun i => hs (a.orderEmbOfFin_mem ha i))
    simpa only [d, Finset.map_orderEmbOfFin_univ] using key
  exact ⟨c n ∅,fun a ha hs => (h ⟨a,ha,hs⟩).elim⟩

theorem FiniteArrow.erdosRado {C : Type u} (hk : ℵ₀ ≤ κ) (hc : #C ≤ κ) (n : ℕ)
    (hv : Order.succ (bethTower κ n) ≤ #V) : FiniteArrow V C (n+1) (Order.succ κ) := by
  intro c
  obtain ⟨s,hs,h⟩ := erdosRado_simultaneous hk (n+1) hv (C := fun _ => C)
    (fun _ => hc) (fun _ => c)
  obtain ⟨k,hm⟩ := h (n+1) le_rfl
  exact ⟨s,k,hs,hm⟩

theorem PairPartition.erdosRado {C : Type u} [Nonempty C] (hk : ℵ₀ ≤ κ)
    (hc : #C ≤ κ) (hv : 2 ^ κ < #V) : PairPartition V C (Order.succ κ) :=
  finiteArrow_two_iff.mp (FiniteArrow.erdosRado hk hc 1 (Order.succ_le_of_lt hv))

theorem Arrow.erdosRado (hk : ℵ₀ ≤ κ) : Arrow (Order.succ (2 ^ κ)) (Order.succ κ) κ := by
  haveI : Nonempty κ.out := mk_ne_zero_iff.mp ((aleph0_pos.trans_le hk).trans_eq (mk_out κ).symm).ne'
  exact PairPartition.erdosRado hk (mk_out κ).le ((Order.lt_succ _).trans_eq (mk_out _).symm)

end InfinitaryCombinatorics
