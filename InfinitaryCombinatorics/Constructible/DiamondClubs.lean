import InfinitaryCombinatorics.Constructible.OrdinalClubs
import InfinitaryCombinatorics.Principles.DiamondRelative

/-! # Clubs and stationary sets at the full height

Mathlib uses directed suprema and cofinality. At a limit height this
agrees with the internal strict-unboundedness convention. Stationarity
must still specify which clubs have codes in the model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
universe u v

namespace Ordinals
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)
variable {θ : Ordinal.{u}} {S C : M.Domain}

def HasSubset (E : Ordinals.{u,v} M) (s : Set θ.ToType) : Prop :=
  ∃ S, M.MemberSubset S (E.val θ) ∧ E.row θ S = s

theorem noMax (lim : M.IsLimitOrdinal (E.val θ)) : NoMaxOrder θ.ToType := by
  constructor
  intro x
  obtain ⟨z,m,n⟩ := lim.2.2 _ (E.point_mem x)
  obtain ⟨y,rfl⟩ := E.points m
  exact ⟨y,E.point_lt.mp n⟩

theorem closed_of_limits {X : Type u} [LinearOrder X] {s : Set X}
    (h : PcfProject.StrictLimitPoints s ⊆ s) : DirSupClosed s := by
  intro d sub ne _ a lub
  by_cases b : a ∈ d
  · exact sub b
  have lt {x} (m : x ∈ d) : x < a := (lub.1 m).lt_of_ne (fun e => b (e ▸ m))
  obtain ⟨x,m⟩ := ne
  refine h ⟨⟨x,lt m⟩,?_⟩
  intro y ya
  by_contra! no
  exact ya.not_ge (lub.2 fun z zd => le_of_not_gt fun yz => (no z (sub zd) yz).not_gt (lt zd))

theorem full_club_iff [NoMaxOrder θ.ToType] (sub : M.MemberSubset C (E.val θ)) :
    Oc_club_d (E.val θ) C ↔ IsClub (E.row θ C) := by
  rw [← Square.club_iff]
  constructor
  · rintro ⟨_,cof,closed⟩
    refine ⟨closed_of_limits ?_,?_⟩
    · intro x m
      obtain ⟨ne,u⟩ := E.limit_iff.mp m
      exact closed _ (E.point_mem x) ne u
    intro x
    obtain ⟨z,zk,zc,xz⟩ := cof _ (E.point_mem x)
    obtain ⟨y,rfl⟩ := E.points zk
    exact ⟨y,zc,(E.point_lt.mp xz).le⟩
  intro h
  refine ⟨sub,?_,?_⟩
  · intro z m
    obtain ⟨x,rfl⟩ := E.points m
    obtain ⟨y,xy⟩ := exists_gt x
    obtain ⟨w,wc,yw⟩ := h.isCofinal y
    exact ⟨_,E.point_mem w,wc,E.point_lt.mpr (xy.trans_le yw)⟩
  intro z m ne cof
  obtain ⟨x,rfl⟩ := E.points m
  exact PcfProject.strictLimitPoints_subset_of_dirSupClosed h.dirSupClosed (E.limit_iff.mpr ⟨ne,cof⟩)

theorem stationary_iff [NoMaxOrder θ.ToType] (sub : M.MemberSubset S (E.val θ)) :
    Oc_stationary_d (E.val θ) S ↔ StationaryRelative E.HasSubset (E.row θ S) := by
  constructor
  · rintro h _ ⟨C,b,rfl⟩ club
    obtain ⟨a,m,n⟩ := h.2 C ((E.full_club_iff b).mpr club)
    obtain ⟨i,rfl⟩ := E.points (sub _ m)
    exact ⟨i,m,n⟩
  intro h
  refine ⟨sub,fun C c => ?_⟩
  obtain ⟨i,m,n⟩ := h (E.row θ C) ⟨C,c.1.1,rfl⟩ ((E.full_club_iff c.1.1).mp c)
  exact ⟨E.point i,m,n⟩

end Ordinals

end InfinitaryCombinatorics.Constructible
