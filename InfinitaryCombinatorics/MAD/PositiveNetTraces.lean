import InfinitaryCombinatorics.MAD.FiniteNetConvergence
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Convergence on infinitely many positive traces

At level m a packet contains witnesses for all of the first m+1 traces.
The size bound is quadratic in the level. A single selection then retains
unbounded width on each fixed trace.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Topology
variable {X : Type*} [TopologicalSpace X]

/-- Ordinary convergence to a specified point on a positive subset of Y. -/
def ConvergesInside (J : SetIdeal ℕ) (u : ℕ → X) (Y : Set ℕ) (x : X) : Prop :=
  ∃ Z ⊆ Y, Positive J Z ∧ ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V)

theorem ConvergesInside.cluster {J : SetIdeal ℕ} {u : ℕ → X} {Y : Set ℕ} {x : X}
    (h : ConvergesInside J u Y x) (hj : Admissible J) (V : Set X) (hv : V ∈ 𝓝 x) :
    Positive J (Y ∩ u ⁻¹' V) := by
  obtain ⟨Z,sub,pos,conv⟩ := h
  intro small
  apply pos
  apply J.subset_small (J.union_small small (hj.finite_small (conv V hv)))
  exact fun i hi => (em (u i ∈ V)).imp (fun m => ⟨sub hi,m⟩) (fun m => ⟨hi,m⟩)

/-- No compactness is needed once a common limit is available on
infinitely many members of an almost disjoint family. -/
theorem BoundedFiniteNetSelection.infinite_traces {A : Set (Set ℕ)} {C : ℕ → Set ℕ}
    {u : ℕ → X} {Y : Set ℕ} {x : X} (h : BoundedFiniteNetSelection X)
    (ha : ADMod (blockWidth C) A)
    (inf : {a ∈ A | ConvergesInside (blockWidth C) u (Y ∩ a) x}.Infinite) :
    ConvergesInside (generatedMod (blockWidth C) A) u Y x := by
  let F := {a ∈ A | ConvergesInside (blockWidth C) u (Y ∩ a) x}
  let e : ℕ ↪ F := inf.natEmbedding F
  have proper : (blockWidth C).IsProper := fun sm =>
    ha.1 _ (e 0).property.1 ((blockWidth C).subset_small sm fun _ _ => trivial)
  have hj := blockWidth_admissible proper
  let P (m : ℕ) := {s : Finset ℕ | s.Nonempty ∧ s.card ≤ (m+1)*(m+1) ∧
    (s : Set ℕ) ⊆ Y ∧ ∀ i ≤ m, ∃ t : Finset ℕ, m < t.card ∧
      (t : Set ℕ) ⊆ (s : Set ℕ) ∩ (e i).val ∧ ∃ k, (t : Set ℕ) ⊆ C k}
  have bounded (m) : ∃ k : ℕ, ∀ s ∈ P m, s.Nonempty ∧ s.card ≤ k :=
    ⟨(m+1)*(m+1),fun _ hs => ⟨hs.1,hs.2.1⟩⟩
  have net : ∀ m, ∀ V ∈ 𝓝 x, ∃ s ∈ P m, (s : Set ℕ) ⊆ u ⁻¹' V := by
    intro m V hv
    choose t card sub k block using fun i =>
      exists_width_packet ((e i).property.2.cluster hj V hv) m
    let s := (Finset.range (m+1)).biUnion t
    have inc (i) (hi : i ≤ m) : (t i : Set ℕ) ⊆ (s : Set ℕ) :=
      fun _ ht => Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),ht⟩
    have inside : (s : Set ℕ) ⊆ Y ∩ u ⁻¹' V := by
      intro z hz
      obtain ⟨i,_,mem⟩ := Finset.mem_biUnion.mp hz
      exact ⟨(sub i mem).1.1,(sub i mem).2⟩
    refine ⟨s,⟨?_,?_,inside.trans inter_subset_left,?_⟩,inside.trans inter_subset_right⟩
    · obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (t 0).card by rw [card]; exact Nat.succ_pos _)
      exact ⟨z,inc 0 (Nat.zero_le m) hz⟩
    · simpa only [Finset.card_range] using Finset.card_biUnion_le_card_mul
        (Finset.range (m+1)) t (m+1) (fun i _ => (card i).le)
    · intro i hi
      refine ⟨t i,?_,fun _ hz => ⟨inc i hi hz,(sub i hz).1.2⟩,k i,block i⟩
      rw [card]
      exact Nat.lt_succ_self _
  obtain ⟨S,many,p,mem,conv⟩ := h u x P bounded net
  let Z := ⋃ m ∈ S, (p m : Set ℕ)
  refine ⟨Z,?_,?_,packet_union_converges conv⟩
  · intro z hz
    obtain ⟨m,hm,hz⟩ := mem_iUnion₂.mp hz
    exact (mem m hm).2.2.1 hz
  intro small
  have inj : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  apply infinite_range_of_injective inj
  apply (ha.supportMod_finite (s := Z) small).subset
  rintro _ ⟨i,rfl⟩
  refine ⟨(e i).property.1,positive_width_of_packets ?_⟩
  intro r
  obtain ⟨m,hm,late⟩ := many.exists_gt (max r i)
  obtain ⟨t,lt,sub,block⟩ := (mem m hm).2.2.2 i ((le_max_right _ _).trans late.le)
  exact ⟨t,((le_max_left _ _).trans late.le).trans_lt lt,
    fun _ hz => ⟨mem_iUnion₂.mpr ⟨m,hm,(sub hz).1⟩,(sub hz).2⟩,block⟩

end InfinitaryCombinatorics.MADTheory
