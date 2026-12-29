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

/-- One Ulam matrix for all stationary subsets of the successor order.
The row witnessing the full number of stationary intersections may
depend on the stationary subset. -/
theorem ulam_stationary_matrix [WellFoundedLT X] {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ)
    (hX : typeLT X = (Order.succ κ).ord) :
    ∃ U : κ.ord.ToType → X → Set X,
      (∀ i, Pairwise fun a b => Disjoint (U i a) (U i b)) ∧
      ∀ s : Set X, Stationary s → ∃ i, #{j | Stationary (s ∩ U i j)} = #X := by
  classical
  have hsize : #X = Order.succ κ := by
    simpa using congrArg Ordinal.card hX
  have hcof : Order.cof X = Order.succ κ := by
    rw [← Ordinal.cof_type, hX, (isRegular_succ hk).cof_ord]
  have hlt := hk.trans_lt (Order.lt_succ κ)
  have hc : Order.cof X ≠ ℵ₀ := by rw [hcof]; exact hlt.ne'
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
  let U (y : Y) (i : X) := {x | i < x ∧ col i x = y}
  refine ⟨U,?_,?_⟩
  · intro y i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨hi,hci⟩ ⟨hj,hcj⟩
    simp only [col, dite_eq_left hi, dite_eq_left hj] at hci hcj
    exact hij (congrArg (fun z : Iio x => z.val) ((e x).injective (hci.trans hcj.symm)))
  intro s hs
  have hstat (i : X) : ∃ y : Y, Stationary (s ∩ U y i) := by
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
  refine ⟨y,le_antisymm (mk_set_le _) (hf.ge.trans (mk_le_mk_of_subset ?_))⟩
  intro j hj
  have eq : r j = y := hj
  change Stationary (s ∩ U y j)
  rw [← eq]
  exact hr j

/-- Relabel a full row of stationary intersections by X and place
the remainder into a single cell. -/
theorem Stationary.split_successor [WellFoundedLT X] {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ)
    (hX : typeLT X = (Order.succ κ).ord) {s : Set X} (hs : Stationary s) :
    ∃ p, StationaryPartition s p := by
  have hsize : #X = Order.succ κ := by simpa using congrArg Ordinal.card hX
  have hne : Nonempty X := mk_ne_zero_iff.mp
    (by rw [hsize]; exact (aleph0_pos.trans (hk.trans_lt (Order.lt_succ κ))).ne')
  obtain ⟨U,hd,hit⟩ := ulam_stationary_matrix hk hX
  obtain ⟨i,hi⟩ := hit s hs
  obtain ⟨f⟩ := Cardinal.eq.mp hi.symm
  apply partition_of_disjoint (fun j => s ∩ U i (f j).val)
    (fun j => (f j).property) (fun _ => inter_subset_left)
  intro j k h
  have ne : (f j).val ≠ (f k).val := fun e => h (f.injective (Subtype.ext e))
  exact (hd i ne).mono inter_subset_right inter_subset_right

end InfinitaryCombinatorics
