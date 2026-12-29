import InfinitaryCombinatorics.Invariants.CompactPartition
import InfinitaryCombinatorics.MAD.SupportDisjoint
import InfinitaryCombinatorics.MAD.SupportGapCode
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Avoiding a small family of sets by prescribing gaps

Each compact subset of Baire space has a pointwise upper bound. Fewer
than 𝔡 such bounds miss an entire upper cone for eventual domination.
The gap homeomorphism transfers this conclusion to infinite supports.
-/

namespace InfinitaryCombinatorics

open Set Cardinal

namespace Invariants

/-- Some upper cone for eventual domination avoids all the given compact
sets. They may overlap and the index type may be empty. -/
theorem exists_bound_avoiding_compacts {I : Type} (K : I → Set (ℕ → ℕ))
    (size : #I < dominatingNumber) (hc : ∀ i, IsCompact (K i)) :
    ∃ h : ℕ → ℕ, ∀ y, EventuallyLE h y → ∀ i, y ∉ K i := by
  choose g hg using fun i => bddAbove_baire_of_compact (hc i)
  obtain ⟨h,hh⟩ := small_not_dominating ((mk_range_le (f := g)).trans_lt size)
  refine ⟨h,fun y hy i hi => hh _ (mem_range_self i) ?_⟩
  exact hy.trans ⟨0,fun n _ => hg i hi n⟩

end Invariants

namespace MADTheory

open Invariants

/-- Only the infinite-support part of each set needs to be Fσ in the
ambient Cantor space. An eventual lower bound on the gaps suffices. -/
theorem exists_eventual_gap_bound_avoiding {I : Type} (C : I → Set (ℕ → Bool))
    (size : #I < dominatingNumber) (cut : ∀ i, IsFσSet (C i \ FiniteOnes)) :
    ∃ h : ℕ → ℕ, ∀ x : {x : ℕ → Bool // {n | x n = true}.Infinite},
      EventuallyLE h (supportGapHomeomorph x) → ∀ i, x.val ∉ C i := by
  choose K hc _ he using fun i => (cut i).disjoint_compacts
  let S := {x : ℕ → Bool | {n | x n = true}.Infinite}
  let D (a : I × ℕ) := (Subtype.val : S → (ℕ → Bool)) ⁻¹' K a.1 a.2
  have compact (a : I × ℕ) : IsCompact (D a) := by
    refine (Topology.IsInducing.subtypeVal (t := S)).isCompact_preimage' (hc a.1 a.2) ?_
    intro x hx
    have hit : x ∈ C a.1 \ FiniteOnes := by
      rw [he a.1]
      exact mem_iUnion.mpr ⟨a.2,hx⟩
    exact ⟨⟨x,hit.2⟩,rfl⟩
  have small : #(I × ℕ) < dominatingNumber := by
    have hd := aleph0_lt_boundingNumber.trans_le bounding_le_dominating
    rw [mk_prod,lift_id,lift_id,mk_nat]
    exact Cardinal.mul_lt_of_lt hd.le size hd
  obtain ⟨h,hh⟩ := exists_bound_avoiding_compacts (fun a => supportGapHomeomorph '' D a)
    small (fun a => (compact a).image supportGapHomeomorph.continuous)
  refine ⟨h,fun x hx i hi => ?_⟩
  have hit : x.val ∈ C i \ FiniteOnes := ⟨hi,x.property⟩
  rw [he i] at hit
  obtain ⟨n,hn⟩ := mem_iUnion.mp hit
  exact hh _ hx (i,n) ⟨x,hn,rfl⟩

/-- A family of fewer than 𝔡 Fσ sets, each meeting the finite supports
in only finitely many points, can be avoided by a single gap bound. -/
theorem exists_gap_bound_avoiding {I : Type} (C : I → Set (ℕ → Bool))
    (size : #I < dominatingNumber) (hf : ∀ i, IsFσSet (C i))
    (trace : ∀ i, (C i ∩ FiniteOnes).Finite) :
    ∃ h : ℕ → ℕ, ∀ x : {x : ℕ → Bool // {n | x n = true}.Infinite},
      (∀ n, h n ≤ supportGapHomeomorph x n) → ∀ i, x.val ∉ C i := by
  have cut (i : I) : IsFσSet (C i \ FiniteOnes) := by
    rw [← sdiff_self_inter, isFσSet_iff_isGδ_compl, Set.compl_sdiff]
    exact (trace i).isClosed.isGδ.union (isFσSet_iff_isGδ_compl.mp (hf i))
  obtain ⟨h,hh⟩ := exists_eventual_gap_bound_avoiding C size cut
  exact ⟨h,fun x hx => hh x ⟨0,fun n _ => hx n⟩⟩

end MADTheory

end InfinitaryCombinatorics
