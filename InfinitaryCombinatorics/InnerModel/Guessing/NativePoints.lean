import InfinitaryCombinatorics.InnerModel.Guessing.NativeMeeting
import InfinitaryCombinatorics.InnerModel.Guessing.Principle
import InfinitaryCombinatorics.InnerModel.Lists.ReadRows
import InfinitaryCombinatorics.Constructible.DiamondClubs

/-! # Reading test sets, initial segments and the index relation

These comparisons concern the full small-graph universe. Arbitrary
objects satisfying the stated bounds can be decoded. No named choice
of a club or of a test is fixed in advance.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open Ordinal PcfProject YesMetaZFC.SetTheory.Ideal
open ShelahGuessing
variable {μ κ θ χ : Cardinal.{u}} {α : Ordinal.{u}}

theorem omega_infinite_iff :
    V.IsInfiniteCardinal (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord)
      (ordinals.val κ.ord) ↔ ℵ₀ ≤ κ := by
  rw [ord_aleph0]
  exact ⟨fun h => by simpa only [card_omega0,card_ord] using ordinals.card_le h.2,
    ordinals.infinite⟩

theorem below_size_iff {X : Type u} {x : V.{u}.Domain} (a : Presents X x)
    (κ : Cardinal.{u}) :
    Below (pairs zf) x (ordinals.val κ.ord) ↔ #X < κ := by
  constructor
  · rintro ⟨b,m,le⟩
    obtain ⟨β,lt,rfl⟩ := (ordinals.members _ _).mp m
    have h := (a.le_iff (Presents.ordinal β)).mp le
    rw [mk_toType] at h
    exact h.trans_lt (lt_ord.mp lt)
  intro h
  exact ⟨_,ordinals.into (ord_lt_ord.mpr h),(a.bound_iff _).mpr le_rfl⟩

theorem subset_below_iff (X : Set α.ToType) (j : α.ToType) :
    V.MemberSubset (subset X) (ordinals.point j) ↔ X ⊆ Iio j := by
  constructor
  · exact fun h x hx => ordinals.point_lt.mp (h _ ((mem_subset X _).mpr ⟨x,hx,rfl⟩))
  intro h z m
  obtain ⟨x,hx,rfl⟩ := (mem_subset X _).mp m
  exact ordinals.point_lt.mpr (h hx)

theorem rank_type {X : Set α.ToType} {b r : V.{u}.Domain}
    (rank : Or_subset_rank_d (pairs zf) (subset X) b r) :
    b = ordinals.val (typeLT X) := by
  obtain ⟨β,rfl⟩ := all_ordinals rank.1
  have small := ordinals.type_le (short_of_rank zf (fun _ h => h) rank) α
  have large := ordinals.rank_bound (inOrdinal X) rank (α := typeLT X) (by rw [row_subset])
  rw [row_subset] at small
  exact congrArg ordinals.val (le_antisymm (ordinals.le.mp large) small)

theorem ofType_iff (X : Set α.ToType) (κ : Cardinal.{u}) :
    OfType (pairs zf) (subset X) (ordinals.val κ.ord) ↔ typeLT X = κ.ord := by
  constructor
  · rintro ⟨r,h⟩
    exact (ordinals.injective (rank_type h)).symm
  intro h
  obtain ⟨b,r,rank⟩ := or_subset_rank_l (pairs zf) zf (ordinals.ordinal _) (inOrdinal X)
  exact ⟨r,(rank_type rank).trans (congrArg ordinals.val h) ▸ rank⟩

theorem point_subset_iff (x : α.ToType) (A : Set α.ToType) :
    V.mem (ordinals.point x) (subset A) ↔ x ∈ A := by
  change x ∈ ordinals.row α (subset A) ↔ _
  rw [row_subset]

theorem point_zero_iff (i : α.ToType) :
    (∀ z, ¬ V.mem z (ordinals.point i)) ↔ IsBot i := by
  constructor
  · exact fun h j => le_of_not_gt fun ji => h _ (ordinals.point_lt.mpr ji)
  intro h z m
  obtain ⟨j,ji,_⟩ := ordinals.below m
  exact ji.not_ge (h j)

theorem next_iff (E : Set α.ToType) (i j : α.ToType) :
    Next (M := V) (subset E) (ordinals.point i) (ordinals.point j) ↔
      (IsBot i ∨ i ∈ E) ∧ IsLeast (E ∩ Ioi i) j := by
  constructor
  · rintro ⟨start,je,ij,h⟩
    refine ⟨(or_congr (point_zero_iff i) (point_subset_iff i E)).mp start,
      ⟨(point_subset_iff j E).mp je,ordinals.point_lt.mp ij⟩,?_⟩
    exact fun x hx => le_of_not_gt fun xj => h _ ((point_subset_iff x E).mpr hx.1)
      (ordinals.point_lt.mpr hx.2) (ordinals.point_lt.mpr xj)
  rintro ⟨start,⟨je,ij⟩,h⟩
  refine ⟨(or_congr (point_zero_iff i) (point_subset_iff i E)).mpr start,
    (point_subset_iff j E).mpr je,ordinals.point_lt.mpr ij,?_⟩
  intro z ze iz zj
  obtain ⟨x,hx,rfl⟩ := (mem_subset E _).mp ze
  exact (ordinals.point_lt.mp zj).not_ge (h ⟨hx,ordinals.point_lt.mp iz⟩)

theorem noLast_iff (T : Set α.ToType) :
    NoLast (M := V) (subset T) ↔ ∀ x ∈ T, ∃ y ∈ T, x < y := by
  constructor
  · intro h x hx
    obtain ⟨z,m,xz⟩ := h _ ((point_subset_iff x T).mpr hx)
    obtain ⟨y,hy,rfl⟩ := (mem_subset T _).mp m
    exact ⟨y,hy,ordinals.point_lt.mp xz⟩
  intro h z m
  obtain ⟨x,hx,rfl⟩ := (mem_subset T _).mp m
  obtain ⟨y,hy,xy⟩ := h x hx
  exact ⟨_,(point_subset_iff y T).mpr hy,ordinals.point_lt.mpr xy⟩

theorem table_iff (j : α.ToType) (T : Set α.ToType) :
    Table (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.point j) (subset T) ↔
      T ⊆ Iio j ∧ #T = ℵ₀ ∧ ∀ x ∈ T, ∃ y ∈ T, x < y :=
  and_congr (subset_below_iff T j) (and_congr (subset_size_iff T _) (noLast_iff T))

theorem trace_size_iff (A : Set α.ToType) (j : α.ToType) (κ : Cardinal.{u}) :
    (∃ U, (∀ z, V.mem z U ↔ V.mem z (subset A) ∧ V.mem z (ordinals.point j)) ∧
      Below (pairs zf) U (ordinals.val κ.ord)) ↔ #(A ∩ Iio j : Set α.ToType) < κ := by
  have cut := (trace_point_iff j A (A ∩ Iio j)).mpr rfl
  constructor
  · rintro ⟨U,e,h⟩
    have eq := zf.1.eq_of_same_members U _ (fun z => (e z).trans (cut z).symm)
    exact (below_size_iff (setPresentation _) κ).mp (eq ▸ h)
  exact fun h => ⟨_,cut,(below_size_iff (setPresentation _) κ).mpr h⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
