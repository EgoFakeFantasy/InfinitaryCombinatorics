import InfinitaryCombinatorics.Principles.Stationary
import InfinitaryCombinatorics.Partitions.PairPartition

namespace InfinitaryCombinatorics
open Set Cardinal
universe u
open scoped Ordinal
variable {X : Type u} [LinearOrder X]

/-- An indexed partition, each piece stationary in the ambient well order. -/
def StationaryPartition (s : Set X) (p : X → Set X) : Prop :=
  (∀ i, Stationary (p i)) ∧ Pairwise (fun i j => Disjoint (p i) (p j)) ∧ ⋃ i, p i = s

/-- Complete a system of disjoint stationary subsets by putting the
remainder into a single distinguished cell. -/
theorem partition_of_disjoint [Nonempty X] {s : Set X} (p : X → Set X)
    (hs : ∀ i, Stationary (p i)) (hp : ∀ i, p i ⊆ s)
    (hd : Pairwise (fun i j => Disjoint (p i) (p j))) :
    ∃ q, StationaryPartition s q := by
  obtain ⟨a⟩ := ‹Nonempty X›
  let q : X → Set X := fun i => p i ∪ {x | i = a ∧ x ∈ s ∧ ∀ j, x ∉ p j}
  refine ⟨q, fun i => (hs i).mono subset_union_left, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x (hi | ⟨rfl, _, hi⟩) (hj | ⟨rfl, _, hj⟩)
    · exact Set.disjoint_left.mp (hd hij) hi hj
    · exact hj i hi
    · exact hi j hj
    · exact hij rfl
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi | hi⟩
      · exact hp i hi
      · exact hi.2.1
    · intro hx
      by_cases h : ∃ i, x ∈ p i
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, Or.inl hi⟩
      · exact ⟨a, Or.inr ⟨rfl, hx, fun j hj => h ⟨j, hj⟩⟩⟩

/-- Ulam matrix argument at a successor cardinal. Each column injects
its predecessors into κ. A single row works for κ⁺ many columns. -/
theorem Stationary.split_successor [WellFoundedLT X] {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ)
    (hX : typeLT X = (Order.succ κ).ord) {s : Set X} (hs : Stationary s) :
    ∃ p, StationaryPartition s p := by
  classical
  have hsize : #X = Order.succ κ := by
    simpa using congrArg Ordinal.card hX
  have hcof : Order.cof X = Order.succ κ := by
    rw [← Ordinal.cof_type, hX, (isRegular_succ hk).cof_ord]
  have hlt := hk.trans_lt (Order.lt_succ κ)
  have hc : Order.cof X ≠ ℵ₀ := by rw [hcof]; exact hlt.ne'
  have hne : Nonempty X := Cardinal.mk_ne_zero_iff.mp (by rw [hsize]; exact (aleph0_pos.trans hlt).ne')
  let Y := κ.ord.ToType
  have hy : #Y = κ := mk_ord_toType κ
  have yn : Nonempty Y := mk_ne_zero_iff.mp (by rw [hy]; exact (aleph0_pos.trans_le hk).ne')
  obtain ⟨y₀⟩ := yn
  have hinj (x : X) : Nonempty (Iio x ↪ Y) := by
    change #(Iio x) ≤ #Y
    rw [hy, ← Order.lt_succ_iff, ← hsize]
    exact mk_Iio_lt x (by rw [hsize, hX])
  let e := fun x => Classical.choice (hinj x)
  let col (i x : X) := if h : i < x then e x ⟨i, h⟩ else y₀
  have hstat (i : X) : ∃ y : Y, Stationary {x | x ∈ s ∧ i < x ∧ col i x = y} := by
    obtain ⟨j, hj⟩ : ∃ j, i < j := by
      by_contra! h
      have ht : IsCofinal ({i} : Set X) := fun x => ⟨i, rfl, h x⟩
      have ho := Order.cof_le ht
      rw [hcof, mk_singleton] at ho
      exact hlt.not_ge (ho.trans one_lt_aleph0.le)
    obtain ⟨y, h⟩ := Stationary.stationary_fiber hc (hs.inter_club (PcfProject.isClub_Ici j) hc)
      (col i) (by rw [hy, hcof]; exact Order.lt_succ _)
    exact ⟨y, h.mono fun _ hx => ⟨hx.1.1, hj.trans_le hx.1.2, hx.2⟩⟩
  choose r hr using hstat
  obtain ⟨y, hf⟩ := full_size_fiber r (by rw [hsize]; exact hlt.le)
    (by rw [hy, hsize, (isRegular_succ hk).cof_ord]; exact Order.lt_succ _)
  obtain ⟨f⟩ := Cardinal.eq.mp hf.symm
  apply partition_of_disjoint
    (fun i => {x | x ∈ s ∧ (f i).val < x ∧ col (f i).val x = r (f i).val})
    (fun i => hr (f i).val) (fun _ _ hx => hx.1)
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨_, hi, hci⟩ ⟨_, hj, hcj⟩
  have hri : r (f i).val = y := (f i).property
  have hrj : r (f j).val = y := (f j).property
  simp only [col, dif_pos hi, dif_pos hj, hri, hrj] at hci hcj
  exact hij (f.injective (Subtype.ext (congrArg (fun z : Iio x => z.val)
    ((e x).injective (hci.trans hcj.symm)))))

end InfinitaryCombinatorics
