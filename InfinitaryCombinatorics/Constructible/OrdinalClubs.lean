import InfinitaryCombinatorics.Constructible.Ordinals

/-! # Transporting clubs and initial segments

Strict cofinality is read only below a given point. A row is closed
at its nonzero accumulation points, including the case of a last
point in the ambient order. -/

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

variable {A B : M.Domain} {x y : θ.ToType}

def row (θ : Ordinal.{u}) (A : M.Domain) : Set θ.ToType :=
  {x | M.mem (E.point x) A}

theorem mem_row : x ∈ E.row θ A ↔ M.mem (E.point x) A := Iff.rfl

theorem row_top (θ : Ordinal.{u}) : E.row θ (E.val θ) = Set.univ :=
  Set.eq_univ_of_forall E.point_mem

theorem nonzero (x : θ.ToType) : (∃ z, M.mem z (E.point x)) ↔ ∃ y, y < x := by
  constructor
  · rintro ⟨z,m⟩
    obtain ⟨y,k,_⟩ := E.below m
    exact ⟨y,k⟩
  rintro ⟨y,k⟩
  exact ⟨_,E.point_lt.mpr k⟩

theorem limit_iff : x ∈ PcfProject.StrictLimitPoints (E.row θ A) ↔
    (∃ z, M.mem z (E.point x)) ∧ CofinalIn A (E.point x) := by
  refine and_congr (E.nonzero x).symm ⟨?_,?_⟩
  · intro f z m
    obtain ⟨y,k,rfl⟩ := E.below m
    obtain ⟨w,wa,l,d⟩ := f y k
    exact ⟨_,E.point_lt.mpr d,wa,E.point_lt.mpr l⟩
  intro f y k
  obtain ⟨z,m,r,l⟩ := f _ (E.point_lt.mpr k)
  obtain ⟨w,d,rfl⟩ := E.below m
  exact ⟨w,r,E.point_lt.mp l,d⟩

theorem at_limit {S : M.Domain} (s : Width.Limits (E.val θ) S) (x : θ.ToType) :
    M.mem (E.point x) S ↔ x ∈ PcfProject.StrictLimitPoints (univ : Set θ.ToType) := by
  rw [s,← E.row_top θ,E.limit_iff]
  exact and_iff_right (E.point_mem x)

theorem acc_iff : Jensen.System.Acc A (E.point x) (E.point y) ↔
    y < x ∧ y ∈ PcfProject.StrictLimitPoints (E.row θ A) :=
  and_congr E.point_lt E.limit_iff.symm

theorem club_iff (s : M.MemberSubset A (E.val θ)) (x : θ.ToType)
    (lim : x ∈ PcfProject.StrictLimitPoints (univ : Set θ.ToType)) :
    ClubIn A (E.point x) ↔ ClubBelow (E.row θ A) x := by
  constructor
  · rintro ⟨sub,cof,closed⟩
    refine ⟨fun y m => E.point_lt.mp (sub _ m),
      E.limit_iff.mpr ⟨(E.nonzero x).mpr lim.1,cof⟩,?_⟩
    intro y l a
    obtain ⟨n,u⟩ := E.limit_iff.mp a
    exact closed _ (E.point_lt.mpr l) n u
  rintro ⟨sub,acc,closed⟩
  refine ⟨?_,(E.limit_iff.mp acc).2,?_⟩
  · intro z m
    obtain ⟨y,rfl⟩ := E.points (s z m)
    exact E.point_lt.mpr (sub m)
  intro z m ne cof
  obtain ⟨y,l,rfl⟩ := E.below m
  exact closed y l (E.limit_iff.mpr ⟨ne,cof⟩)

theorem trace_iff (a : M.MemberSubset A (E.val θ)) (b : M.MemberSubset B (E.val θ))
    (x : θ.ToType) : Trace A (E.point x) B ↔ E.row θ B = E.row θ A ∩ Iio x := by
  constructor
  · intro t
    ext y
    exact (t (E.point y)).trans (and_congr Iff.rfl E.point_lt)
  intro t z
  have test (y : θ.ToType) : M.mem (E.point y) B ↔
      M.mem (E.point y) A ∧ M.mem (E.point y) (E.point x) :=
    (Set.ext_iff.mp t y).trans (and_congr Iff.rfl E.point_lt.symm)
  constructor
  · intro m
    obtain ⟨y,rfl⟩ := E.points (b _ m)
    exact (test y).mp m
  intro p
  obtain ⟨y,rfl⟩ := E.points (a _ p.1)
  exact (test y).mpr p

end Ordinals

end InfinitaryCombinatorics.Constructible
