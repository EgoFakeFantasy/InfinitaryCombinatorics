import InfinitaryCombinatorics.MAD.ChainUltrafilter
import InfinitaryCombinatorics.MAD.FirstPositiveLayer

/-!
# First layers in the Stone–Čech remainder

The first layer containing a point is closed in ω*. With countably many
predecessors it is a Gδ, so the basic clopens it contains determine every
point of the layer, including its boundary.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set SetIdeal

variable {X : Type} [LinearOrder X] {D : X → Set ℕ} {i : X} {s : Set ℕ} {p : FreeUltra}

/-- A point at layer i contains D i and none of the earlier sets. -/
def layerLocus (D : X → Set ℕ) (i : X) : Set FreeUltra :=
  shadow (D i) \ ⋃ j < i, shadow (D j)

theorem mem_layerLocus :
    p ∈ layerLocus D i ↔ D i ∈ p.val ∧ ∀ j < i, D j ∉ p.val := by
  constructor
  · exact fun h => ⟨h.1,fun j lt m => h.2 (mem_iUnion₂.mpr ⟨j,lt,m⟩)⟩
  · rintro ⟨hi,prev⟩
    refine ⟨hi,fun h => ?_⟩
    obtain ⟨j,lt,hj⟩ := mem_iUnion₂.mp h
    exact prev j lt hj

theorem isClosed_layerLocus (D : X → Set ℕ) (i : X) : IsClosed (layerLocus D i) :=
  (clopen (D i)).1.sdiff (isOpen_iUnion fun j => isOpen_iUnion fun _ : j < i => (clopen (D j)).2)

theorem isGδ_layerLocus (D : X → Set ℕ) (i : X) (count : (Iio i).Countable) :
    IsGδ (layerLocus D i) := by
  rw [layerLocus,Set.sdiff_eq,compl_iUnion₂]
  exact (clopen (D i)).2.isGδ.inter
    (IsGδ.biInter_of_isOpen count (f := fun j => (shadow (D j))ᶜ)
      (fun j _ => (clopen (D j)).1.isOpen_compl))

theorem layerLocus_disjoint (D : X → Set ℕ) :
    Pairwise (fun i j => Disjoint (layerLocus D i) (layerLocus D j)) := by
  intro i j ne
  apply disjoint_left.mpr
  intro q hi hj
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact (mem_layerLocus.mp hj).2 i lt hi.1
  · exact (mem_layerLocus.mp hi).2 j gt hj.1

theorem shadow_subset_layerLocus :
    shadow s ⊆ layerLocus D i ↔ FollowsLayer D i s := by
  constructor
  · intro sub
    refine ⟨shadow_subset.mp (fun _ h => (sub h).1),fun j lt => ?_⟩
    apply not_infinite.mp
    intro inf
    obtain ⟨q,hq⟩ := nonempty_iff.mpr inf
    have hs : q ∈ shadow s := shadow_subset.mpr (almostSubset_of_subset inter_subset_left) hq
    have hj : q ∈ shadow (D j) := shadow_subset.mpr (almostSubset_of_subset inter_subset_right) hq
    exact (mem_layerLocus.mp (sub hs)).2 j lt hj
  · rintro ⟨sub,fin⟩ q hq
    refine mem_layerLocus.mpr ⟨shadow_subset.mpr sub hq,fun j lt hj => ?_⟩
    exact infinite (p := q) (A := s ∩ D j) ((q.val : Filter ℕ).inter_sets hq hj) (fin j lt)

/-- A nonempty Gδ difference contains a whole nonempty basic clopen.
Its witness can be a different point from the one first separating U and V. -/
private theorem subset_of_shadow_tests {U V : Set FreeUltra} (hg : IsGδ U) (hv : IsClosed V)
    (test : ∀ t : Set ℕ, shadow t ⊆ U → shadow t ⊆ V) : U ⊆ V := by
  intro q hq
  by_contra miss
  obtain ⟨F,op,eq⟩ := (hg.inter hv.isOpen_compl.isGδ).eq_iInter_nat
  have all : q ∈ ⋂ n, F n := by
    rw [← eq]
    exact ⟨hq,miss⟩
  choose A mem sub using fun n => local_basis (op n) (mem_iInter.mp all n)
  have ne : (chainLocus A).Nonempty := ⟨q,mem⟩
  obtain ⟨t,inf,small⟩ := chainLocus_nonempty_iff.mp ne
  have inc : shadow t ⊆ U ∩ Vᶜ := by
    rw [eq]
    exact subset_iInter fun n _ hr => sub n (shadow_subset_chainLocus.mpr small hr n)
  obtain ⟨r,hr⟩ := nonempty_iff.mpr inf
  exact (inc hr).2 (test t (inc.trans inter_subset_left) hr)

/-- Every representation of the same ideal gives the same locus. -/
theorem chainLocus_eq_layerLocus {A : ℕ → Set ℕ} (count : (Iio i).Countable)
    (repr : ∀ t, FollowsLayer D i t ↔ (chainPIdeal A).Small (· ∈ t)) :
    chainLocus A = layerLocus D i := by
  apply Subset.antisymm
  · apply subset_of_shadow_tests (isGδ_chainLocus A) (isClosed_layerLocus D i)
    exact fun t sub => shadow_subset_layerLocus.mpr ((repr t).mpr (shadow_subset_chainLocus.mp sub))
  · apply subset_of_shadow_tests (isGδ_layerLocus D i count) (isClosed_chainLocus A)
    exact fun t sub => shadow_subset_chainLocus.mpr ((repr t).mp (shadow_subset_layerLocus.mp sub))

theorem followsLayer_chainLocus (D : X → Set ℕ) (i : X) (count : (Iio i).Countable) :
    ∃ A : ℕ → Set ℕ, Antitone A ∧
      (∀ t, FollowsLayer D i t ↔ (chainPIdeal A).Small (· ∈ t)) ∧
      chainLocus A = layerLocus D i := by
  obtain ⟨A,dec,repr⟩ := followsLayer_chain D i count
  exact ⟨A,dec,repr,chainLocus_eq_layerLocus count repr⟩

end InfinitaryCombinatorics.FreeUltra
