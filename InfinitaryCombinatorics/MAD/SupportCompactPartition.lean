import InfinitaryCombinatorics.Invariants.CompactPartition
import InfinitaryCombinatorics.MAD.SupportDisjoint
import InfinitaryCombinatorics.MAD.SupportGapCode
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Compact partitions from Fσ fibers on Cantor space

If the finite supports have distinct colors, at most one point must be
removed from any color to leave only infinite supports. Split the rest of
that color into disjoint compact sets and transport them by the gap map.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set Cardinal Invariants

/-- Each color contributes at most countably many compact pieces of Baire
space. Empty pieces are allowed. -/
theorem compactPartition_of_fsigma_fibers {I : Type} (q : (ℕ → Bool) → I)
    (hf : ∀ i, IsFσSet {p | q p = i}) (inj : Set.InjOn q FiniteOnes) :
    ∃ L : I × ℕ → Set (ℕ → ℕ), (∀ a, IsCompact (L a)) ∧
      Pairwise (fun a b => Disjoint (L a) (L b)) ∧ ⋃ a, L a = Set.univ ∧
        ∀ i, {x | q x = i}.Countable → ∀ n, (L (i,n)).Countable := by
  have cut (i : I) : IsFσSet ({p | q p = i} \ FiniteOnes) := by
    have hu : ({p | q p = i} ∩ FiniteOnes).Subsingleton := by
      rintro x ⟨hx,hfx⟩ y ⟨hy,hfy⟩
      exact inj hfx hfy ((show q x = i from hx).trans (show q y = i from hy).symm)
    rw [← sdiff_self_inter, isFσSet_iff_isGδ_compl, Set.compl_sdiff]
    exact hu.finite.isClosed.isGδ.union (isFσSet_iff_isGδ_compl.mp (hf i))
  choose K hc hd he using fun i => (cut i).disjoint_compacts
  have hit {i : I} {n : ℕ} {x : ℕ → Bool} (hx : x ∈ K i n) :
      q x = i ∧ x ∉ FiniteOnes := by
    change x ∈ {p | q p = i} \ FiniteOnes
    rw [he i]
    exact mem_iUnion.mpr ⟨n,hx⟩
  let S := {x : ℕ → Bool | {n | x n = true}.Infinite}
  let D (a : I × ℕ) := (Subtype.val : S → (ℕ → Bool)) ⁻¹' K a.1 a.2
  have compact (a : I × ℕ) : IsCompact (D a) := by
    refine (Topology.IsInducing.subtypeVal (t := S)).isCompact_preimage' (hc a.1 a.2) ?_
    exact fun x hx => ⟨⟨x,(hit hx).2⟩,rfl⟩
  refine ⟨fun a => supportGapHomeomorph '' D a,
    fun a => (compact a).image supportGapHomeomorph.continuous,?_,?_,?_⟩
  · rintro ⟨i,m⟩ ⟨j,n⟩ hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    have eq := supportGapHomeomorph.injective hyx
    subst y
    change x.val ∈ K i m at hx
    change x.val ∈ K j n at hy
    have hij : i = j := (hit hx).1.symm.trans (hit hy).1
    subst j
    have hmn : m ≠ n := fun e => hne (congrArg (Prod.mk i) e)
    exact Set.disjoint_left.mp (hd i hmn) hx hy
  · apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := supportGapHomeomorph.surjective y
    have hx : x.val ∈ {p | q p = q x.val} \ FiniteOnes := ⟨rfl,x.property⟩
    rw [he (q x.val)] at hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨(q x.val,n),x,hn,rfl⟩

  · intro i count n
    have sub : D (i,n) ⊆ (Subtype.val : S → (ℕ → Bool)) ⁻¹' {p | q p = i} :=
      fun _ h => (hit h).1
    exact ((count.preimage Subtype.val_injective).mono sub).image _

/-- A coloring separating finite supports with Fσ fibers has at least
as many colors as the compact partition number. -/
theorem compactPartitionNumber_le_of_fsigma_fibers {I : Type} (q : (ℕ → Bool) → I)
    (hf : ∀ i, IsFσSet {p | q p = i}) (inj : Set.InjOn q FiniteOnes) :
    compactPartitionNumber ≤ #I := by
  obtain ⟨L,hc,hd,cov,_⟩ := compactPartition_of_fsigma_fibers q hf inj
  let bit (n i : ℕ) := decide (i = n)
  have mem (n : ℕ) : bit n ∈ FiniteOnes := by
    simp [FiniteOnes,bit]
  have one : Function.Injective (q ∘ bit) := by
    intro n m h
    have eq := congrFun (inj (mem n) (mem m) h) n
    simpa [bit] using eq
  have hI : ℵ₀ ≤ #I := mk_nat.ge.trans (mk_le_of_injective one)
  calc
    compactPartitionNumber ≤ #(I × ℕ) := compactPartitionNumber_le L hc hd cov
    _ = #I := by rw [mk_prod, lift_id, lift_id, mk_nat, mul_aleph0_eq hI]

end InfinitaryCombinatorics.MADTheory
