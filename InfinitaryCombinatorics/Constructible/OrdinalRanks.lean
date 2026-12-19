import InfinitaryCombinatorics.Constructible.OrdinalClubs

/-! # Absoluteness of the order-type bound

The forward implication decodes an increasing function. For the
reverse implication use the internal rank bijection. A rank longer
than the bound would embed its successor into the external row.
In particular this does not import a native function into L. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

namespace Ordinals
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)
variable {α β θ : Ordinal.{u}} {κ : Cardinal.{u}}

variable {A : M.Domain}

private theorem compare_types {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    [WellFoundedLT X] [WellFoundedLT Y] (f : X → Y) (h : StrictMono f) :
    typeLT X ≤ typeLT Y :=
  (RelEmbedding.ofMonotone (r := (· < ·)) (s := (· < ·)) f (fun _ _ l => h l)).ordinal_type_le

theorem type_le (h : Thinning.Short (E.val α) A) (θ : Ordinal.{u}) :
    typeLT (E.row θ A) ≤ α := by
  obtain ⟨F,fn,inc⟩ := h
  have get (x : E.row θ A) : ∃ y : α.ToType, Rd_entry_d (E.point x.val) (E.point y) F := by
    obtain ⟨b,m,r⟩ := fn.2.1 _ x.property
    obtain ⟨y,rfl⟩ := E.points m
    exact ⟨y,r⟩
  choose f r using get
  have mono : StrictMono f :=
    fun x y l => E.point_lt.mp (inc _ _ _ _ (E.point_lt.mpr l) (r x) (r y))
  exact (compare_types f mono).trans_eq (type_toType α)

theorem rank_bound {τ r : M.Domain} (sub : M.MemberSubset A (E.val θ))
    (rank : Or_subset_rank_d (pairs E.zf) A τ r) (h : typeLT (E.row θ A) ≤ α) :
    M.MemberSubset τ (E.val α) := by
  apply Fine.sub_of_not_lt E.zf rank.1 (E.ordinal _)
  intro m
  have s : M.MemberSubset (E.val (Order.succ α)) τ := by
    intro z k
    rcases (Fine.succ_iff E.zf (E.successor α) z).mp k with l|rfl
    · exact rank.1.transitive _ m _ l
    exact m
  have get (x : (Order.succ α).ToType) :
      ∃ y : E.row θ A, Rd_entry_d (E.point y.val) (E.point x) r := by
    obtain ⟨a,ma,t⟩ := rank.2.1.2 _ (s _ (E.point_mem x))
    obtain ⟨y,rfl⟩ := E.points (sub _ ma)
    exact ⟨⟨y,ma⟩,t⟩
  choose f b using get
  have mono : StrictMono f := by
    intro x y l
    exact E.point_lt.mp ((rank_lt_iff E.zf rank (b y) (b x)).mpr (E.point_lt.mpr l))
  exact (Order.lt_succ α).not_ge
    ((type_toType _).symm.trans_le ((compare_types f mono).trans h))

theorem short_iff (sub : M.MemberSubset A (E.val θ)) (α : Ordinal.{u}) :
    Thinning.Short (E.val α) A ↔ typeLT (E.row θ A) ≤ α := by
  refine ⟨fun h => E.type_le h θ,?_⟩
  intro b
  obtain ⟨_,_,r⟩ := or_subset_rank_l (pairs E.zf) E.zf (E.ordinal _) sub
  exact short_of_rank E.zf (E.rank_bound sub r b) r

end Ordinals

end InfinitaryCombinatorics.Constructible
