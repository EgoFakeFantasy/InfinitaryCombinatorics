import InfinitaryCombinatorics.MAD.SelectorData
import Mathlib.Topology.Separation.Hausdorff

/-!
# Selectors indexed by the actual block numbers

The original tree is indexed by levels. Reindex its selections by the
infinite subset D of the original index set I. This gives the literal
product of the finite blocks over D and the trace coordinate on I.
-/

namespace InfinitaryCombinatorics.MADTheory.MarkedSelectorData
open Set Filter Topology

variable {K : Type} [TopologicalSpace K] {C : FinSequence ℕ}
    {U : Set (Set ℕ)} {I : Set ℕ} {mark : U → K} (P : MarkedSelectorData C U I mark)

def row (k : ℕ) : P.D := ⟨P.tree.n k,mem_range_self k⟩

noncomputable def rowOf (n : P.D) : ℕ :=
  (show ∃ k, P.tree.n k = n.val from n.property).choose

theorem rowOf_spec (n : P.D) : P.tree.n (P.rowOf n) = n.val :=
  (show ∃ k, P.tree.n k = n.val from n.property).choose_spec

@[simp] theorem rowOf_row (k : ℕ) : P.rowOf (P.row k) = k :=
  P.tree.mono.injective (P.rowOf_spec _)

@[simp] theorem row_rowOf (n : P.D) : P.row (P.rowOf n) = n :=
  Subtype.ext (P.rowOf_spec _)

noncomputable def selected (x : ℕ → Bool) (n : P.D) : C.block n.val :=
  ⟨P.tree.select x (P.rowOf n),by
    have h := P.tree.select_block x (P.rowOf n)
    rwa [P.rowOf_spec] at h⟩

theorem selected_mem (x : ℕ → Bool) (n : P.D) : (P.selected x n).val ∈ P.member x :=
  P.hit x (P.rowOf n)

theorem continuous_selected : Continuous P.selected := by
  refine continuous_pi fun n => ?_
  have h : Continuous (fun x => P.tree.select x (P.rowOf n)) :=
    (continuous_apply _).comp P.tree.continuous_select
  exact h.subtype_mk (fun x => (P.selected x n).property)

theorem selected_eq_finite {x y : ℕ → Bool} (ne : x ≠ y) :
    {n : P.D | P.selected x n = P.selected y n}.Finite := by
  obtain ⟨m,bound⟩ := eventually_atTop.mp (P.tree.eventually_ne ne)
  apply ((finite_Iio m).image P.row).subset
  intro n hn
  refine ⟨P.rowOf n,mem_Iio.mpr (lt_of_not_ge ?_),P.row_rowOf n⟩
  intro le
  exact bound _ le (congrArg Subtype.val (show P.selected x n = P.selected y n from hn))

theorem selected_hits (x : ℕ → Bool) (b : Set ℕ) :
    Subtype.val '' {n : P.D | (P.selected x n).val ∈ b} =
      P.tree.n '' (P.tree.select x ⁻¹' b) := by
  apply Subset.antisymm
  · rintro _ ⟨n,h,rfl⟩
    exact ⟨P.rowOf n,h,P.rowOf_spec n⟩
  rintro _ ⟨k,h,rfl⟩
  refine ⟨P.row k,?_,rfl⟩
  change P.tree.select x (P.rowOf (P.row k)) ∈ b
  rw [P.rowOf_row]
  exact h

theorem selected_image (x : ℕ → Bool) (V : Set ℕ) :
    (fun n : P.D => (P.selected x n).val) '' {n | n.val ∈ V} =
      P.tree.select x '' (P.tree.n ⁻¹' V) := by
  apply Subset.antisymm
  · rintro _ ⟨n,h,rfl⟩
    refine ⟨P.rowOf n,?_,rfl⟩
    change P.tree.n (P.rowOf n) ∈ V
    rw [P.rowOf_spec]
    exact h
  rintro _ ⟨k,h,rfl⟩
  refine ⟨P.row k,h,?_⟩
  change P.tree.select x (P.rowOf (P.row k)) = _
  rw [P.rowOf_row]

/-- The trace as an element of the product on I itself. -/
def restricted (x : ℕ → Bool) (i : I) : Bool := P.φ x i.val

theorem continuous_restricted : Continuous P.restricted :=
  continuous_pi fun i => (continuous_apply i.val).comp P.continuous_φ

theorem restricted_injective : Function.Injective P.restricted := by
  intro x y eq
  apply P.indices_injective
  ext n
  by_cases mem : n ∈ I
  · have bit : P.φ x n = P.φ y n := congrFun eq ⟨n,mem⟩
    exact iff_of_eq (congrArg (fun b => b = true) bit)
  rw [P.indices_eq,P.indices_eq]
  simp [mem]

theorem restricted_hit (x : ℕ → Bool) (i : I) :
    P.restricted x i = true ↔ (P.member x ∩ C.block i.val).Nonempty := by
  change i.val ∈ P.indices x ↔ _
  rw [P.indices_eq]
  exact ⟨fun h => h.2,fun h => ⟨i.property,h⟩⟩

/-- The point of the threefold product on the original index sets. -/
noncomputable def triple (x : ℕ → Bool) :
    (ℕ → Bool) × (I → Bool) × ((n : P.D) → C.block n.val) :=
  (P.a x,P.restricted x,P.selected x)

theorem continuous_triple : Continuous P.triple :=
  P.continuous_a.prodMk (P.continuous_restricted.prodMk P.continuous_selected)

theorem triple_injective : Function.Injective P.triple :=
  fun _ _ eq => P.injective_a (congrArg Prod.fst eq)

theorem triple_closed_embedding : IsClosedEmbedding P.triple :=
  P.continuous_triple.isClosedEmbedding P.triple_injective

end InfinitaryCombinatorics.MADTheory.MarkedSelectorData
