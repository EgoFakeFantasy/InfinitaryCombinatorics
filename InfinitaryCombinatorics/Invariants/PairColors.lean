import InfinitaryCombinatorics.Bridges.Palomar.Tools

/-!
# A pair colouring against small vertex labels

Inject the predecessors of each point of κ⁺ into κ. For any vertex labelling,
a large monochromatic fibre has a column realizing unboundedly many
colours. Compare Ulrich, Lemma 3.5.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal

namespace FiniteSelection

open Palomar.Tools

variable {κ : Cardinal.{0}}

/-- Inside a set of size at least κ⁺, one column has at least κ
predecessors from the set. -/
private theorem large_column (hk : ℵ₀ ≤ κ) {B : Set (Order.succ κ).ord.ToType}
    (hb : Order.succ κ ≤ #B) :
    ∃ y ∈ B, κ ≤ #(B ∩ Iio y : Set (Order.succ κ).ord.ToType) := by
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp
    ((mk_ord_toType κ).le.trans ((Order.le_succ κ).trans hb))
  let U := fun x => Iic (f x).val
  have small (x) : #(U x) ≤ κ :=
    Order.lt_succ_iff.mp ((mk_Iic_lt (f x).val (by rw [mk_ord_toType,Ordinal.type_toType])
      (by rw [mk_ord_toType]; exact hk.trans (Order.le_succ κ))).trans_eq (mk_ord_toType _))
  have cover : #(⋃ x, U x) ≤ κ :=
    (mk_iUnion_le _).trans ((mul_le_mul' (mk_ord_toType κ).le (ciSup_le' small)).trans
      (Cardinal.mul_eq_self hk).le)
  have h : ¬ B ⊆ ⋃ x, U x := fun sub => (Order.lt_succ κ).not_ge
    (hb.trans ((mk_le_mk_of_subset sub).trans cover))
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp h
  have below (x) : (f x).val < y :=
    lt_of_not_ge fun e => ny (mem_iUnion.mpr ⟨x,e⟩)
  refine ⟨y,hy,(mk_ord_toType κ).ge.trans ?_⟩
  apply (Cardinal.le_def _ _).mpr
  exact ⟨⟨fun x => ⟨(f x).val,(f x).property,below x⟩,
    fun _ _ e => f.injective (Subtype.ext (congrArg (fun x : ↥(B ∩ Iio y) => x.val) e))⟩⟩

theorem pair_colors {I : Type} [LinearOrder I] [WellFoundedLT I]
    (hk : ℵ₀ ≤ κ) (hi : κ < #I) :
    ∃ c : I → I → κ.ord.ToType, ∀ f : I → κ.ord.ToType,
      ∃ i j, i < j ∧ f i = f j ∧ f i ≤ c i j := by
  classical
  let J := (Order.succ κ).ord.ToType
  let K := κ.ord.ToType
  have : Nonempty K := mk_ne_zero_iff.mp (by
    rw [show #K = κ from mk_ord_toType κ]
    exact (aleph0_pos.trans_le hk).ne')
  have : Nonempty J := mk_ne_zero_iff.mp (by
    rw [show #J = Order.succ κ from mk_ord_toType _]
    exact (aleph0_pos.trans_le (hk.trans (Order.le_succ _))).ne')
  have embed (j : J) : Nonempty (Iio j ↪ K) := by
    apply (Cardinal.le_def _ _).mp
    rw [show #K = κ from mk_ord_toType κ]
    exact Order.lt_succ_iff.mp ((mk_Iio_lt j (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq
      (mk_ord_toType _))
  let col (j) := Classical.choice (embed j)
  let g (i j : J) := if h : i < j then col j ⟨i,h⟩ else Classical.arbitrary K
  obtain ⟨e⟩ := exists_ordToType_embedding_of_card_ge (Order.succ_le_iff.mpr hi)
  let π : I → J := Function.invFun e
  have proj (j : J) : π (e j) = j := Function.leftInverse_invFun e.injective j
  refine ⟨fun i j => g (π i) (π j),fun f => ?_⟩
  let v (j : J) := f (e j)
  obtain ⟨k,big⟩ := exists_large_fiber_of_small_codomain hk (mk_ord_toType _).ge
    (mk_ord_toType κ).le v
  let B := v ⁻¹' {k}
  obtain ⟨j,hj,cnt⟩ := large_column hk big
  have found : ∃ i ∈ B ∩ Iio j, k ≤ g i j := by
    by_contra! miss
    have small : #(Iio k) < κ := (mk_Iio_lt k (by
      rw [mk_ord_toType,Ordinal.type_toType])).trans_eq (mk_ord_toType _)
    apply small.not_ge
    refine cnt.trans ((Cardinal.le_def _ _).mpr ⟨⟨fun i => ⟨g i j,miss i i.property⟩,?_⟩⟩)
    intro i l eq
    have eq' : g i j = g l j := congrArg Subtype.val eq
    unfold g at eq'
    rw [dite_eq_left (show i.val < j from i.property.2),dite_eq_left (show l.val < j from l.property.2)] at eq'
    exact Subtype.ext (congrArg (fun x : Iio j => x.val) ((col j).injective eq'))
  obtain ⟨i,⟨fi,ij⟩,ge⟩ := found
  have ei : f (e i) = k := fi
  have ej : f (e j) = k := hj
  exact ⟨e i,e j,e.strictMono ij,ei.trans ej.symm,by
    change f (e i) ≤ g (π (e i)) (π (e j))
    rw [proj,proj,ei]
    exact ge⟩

end FiniteSelection
end InfinitaryCombinatorics.Invariants
