import InfinitaryCombinatorics.MAD.BlockWidth

/-!
# Embedding a block partition into a positive set

Unbounded width gives arbitrarily late target blocks with space for a
whole source block. Mapping each source block injectively into a distinct
target block preserves every uniform occupancy bound under pullback.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

/-- The target block for each source can be chosen strictly later than
all previous targets, even if the sizes of the source blocks fluctuate. -/
private theorem blockWidth_targets {C : ℕ → Set ℕ} (hc : ∀ n, (C n).Finite)
    {Y : Set ℕ} (hy : Positive (blockWidth C) Y) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i, (C i).encard ≤ (Y ∩ C (p i)).encard := by
  have room (i t : ℕ) : ∃ j, t < j ∧ (C i).encard ≤ (Y ∩ C j).encard := by
    let U := C i ∪ ⋃ n ∈ Iic t, C n
    have fin : U.Finite := (hc i).union ((finite_Iic t).biUnion fun n _ => hc n)
    obtain ⟨k,hk⟩ := fin.exists_encard_eq_coe
    obtain ⟨j,hj⟩ : ∃ j, (k : ENat) < (Y ∩ C j).encard := by
      by_contra! h
      exact hy ⟨k,h⟩
    have late : t < j := by
      by_contra! le
      have sub : Y ∩ C j ⊆ U := fun _ hx => Or.inr (mem_iUnion₂.mpr ⟨j,le,hx.2⟩)
      exact hj.not_ge ((encard_le_encard sub).trans hk.le)
    have sub : C i ⊆ U := subset_union_left
    exact ⟨j,late,(encard_le_encard sub).trans (hk.le.trans hj.le)⟩
  choose next later large using room
  let p : ℕ → ℕ := Nat.rec (next 0 0) fun i t => next (i + 1) t
  refine ⟨p,strictMono_nat_of_lt_succ (fun i => later (i + 1) (p i)),?_⟩
  rintro (_|i)
  · exact large 0 0
  · exact large (i + 1) (p i)

/-- Every positive restriction of a bounded-width ideal on a partition
into finite blocks admits an injective reduction of the full ideal. -/
private theorem blockWidth_embedding_of_cover {C : ℕ → Set ℕ} (hc : ∀ n, (C n).Finite)
    (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (cover : ∀ x, ∃ n, x ∈ C n) {Y : Set ℕ} (hy : Positive (blockWidth C) Y) :
    ∃ e : ℕ ↪ ℕ, (∀ i, e i ∈ Y) ∧ ∀ S : Set ℕ, (blockWidth C).Small (· ∈ S) →
      (blockWidth C).Small (· ∈ (e ⁻¹' S : Set ℕ)) := by
  obtain ⟨p,hp,room⟩ := blockWidth_targets hc hy
  choose f into inj using fun i => (hc i).exists_injOn_of_encard_le (room i)
  choose idx mem using cover
  have unique {x i j : ℕ} (hi : x ∈ C i) (hj : x ∈ C j) : i = j :=
    by_contra fun ne => disjoint_left.mp (disj ne) hi hj
  let g (x : ℕ) := f (idx x) x
  have agrees {i x : ℕ} (hx : x ∈ C i) : g x = f i x := by
    unfold g
    rw [unique (mem x) hx]
  have lands (x : ℕ) : g x ∈ Y ∩ C (p (idx x)) := into _ (mem x)
  have injective : Function.Injective g := by
    intro x y eq
    have h : g x ∈ C (p (idx y)) := by rw [eq]; exact (lands y).2
    have same := hp.injective (unique (lands x).2 h)
    have hy' : y ∈ C (idx x) := by rw [same]; exact mem y
    exact inj _ (mem x) hy' (eq.trans (agrees hy'))
  refine ⟨⟨g,injective⟩,fun i => (lands i).1,?_⟩
  rintro S ⟨k,hk⟩
  refine ⟨k,fun i => ?_⟩
  have maps : MapsTo g ((g ⁻¹' S) ∩ C i) (S ∩ C (p i)) := by
    intro x hx
    refine ⟨hx.1,?_⟩
    rw [agrees hx.2]
    exact (into i hx.2).2
  exact (encard_le_encard_of_injOn maps injective.injOn).trans (hk (p i))

/-- Add each omitted integer to the block with its own index. The
resulting occupancy differs by at most one on each block. -/
theorem complete_blockWidth {C : ℕ → Set ℕ} (hc : ∀ n, (C n).Finite)
    (disj : Pairwise (fun i j => Disjoint (C i) (C j))) :
    ∃ D : ℕ → Set ℕ, (∀ n, (D n).Finite) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      (∀ x, ∃ n, x ∈ D n) ∧ blockWidth D = blockWidth C := by
  let D (n : ℕ) := C n ∪ {x | x = n ∧ ∀ j, x ∉ C j}
  have sub (n : ℕ) : D n ⊆ C n ∪ {n} :=
    fun _ m => m.imp id (fun h => h.1)
  refine ⟨D,fun n => ((hc n).union (finite_singleton n)).subset (sub n),?_,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    rintro x (h|h) (g|g)
    · exact disjoint_left.mp (disj ne) h g
    · exact g.2 _ h
    · exact h.2 _ g
    · exact ne (h.1.symm.trans g.1)
  · intro x
    by_cases ex : ∃ n, x ∈ C n
    · obtain ⟨n,m⟩ := ex
      exact ⟨n,Or.inl m⟩
    exact ⟨x,Or.inr ⟨rfl,fun j m => ex ⟨j,m⟩⟩⟩
  apply PcfProject.Ideal.ext
  intro p
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,fun n => (encard_le_encard (inter_subset_inter Subset.rfl
      (show C n ⊆ D n from subset_union_left))).trans (hk n)⟩
  rintro ⟨k,hk⟩
  refine ⟨k+1,fun n => ?_⟩
  have inc : {x | p x} ∩ D n ⊆ ({x | p x} ∩ C n) ∪ {n} := by
    rintro x ⟨hx,h⟩
    exact (sub n h).imp (fun m => ⟨hx,m⟩) id
  apply (encard_le_encard inc).trans
  apply (encard_union_le _ _).trans
  rw [encard_singleton,Nat.cast_add,Nat.cast_one]
  exact add_le_add (hk n) le_rfl

theorem blockWidth_embedding {C : ℕ → Set ℕ} (hc : ∀ n, (C n).Finite)
    (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    {Y : Set ℕ} (hy : Positive (blockWidth C) Y) :
    ∃ e : ℕ ↪ ℕ, (∀ i, e i ∈ Y) ∧ ∀ S : Set ℕ, (blockWidth C).Small (· ∈ S) →
      (blockWidth C).Small (· ∈ (e ⁻¹' S : Set ℕ)) := by
  obtain ⟨D,hd,dh,cov,eq⟩ := complete_blockWidth hc disj
  rw [← eq] at hy ⊢
  exact blockWidth_embedding_of_cover hd dh cov hy

end InfinitaryCombinatorics.MADTheory
