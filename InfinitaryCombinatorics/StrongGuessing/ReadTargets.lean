import InfinitaryCombinatorics.StrongGuessing.ReadRanks

/-! # Internal relations and native target families -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.StrongGuessing
open InfinitaryCombinatorics.Jensen.StrongGuessing

universe u v

namespace Ordinals
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)
variable {α β θ δ : Ordinal.{u}} {κ : Cardinal.{u}}
variable {A B C D F P S τ r i : M.Domain}
variable {x y z : θ.ToType}


variable {a : α.ToType → Set θ.ToType} {d : Set θ.ToType}

def RelationGraph (a : α.ToType → Set θ.ToType) (A : M.Domain) : Prop :=
  (∀ p, M.mem p A → ∃ i, M.mem i (E.val α) ∧ ∃ x, M.mem x (E.val θ) ∧ KPair_d M p i x) ∧
    ∀ i y, y ∈ a i ↔ Rd_entry_d (E.point i) (E.point y) A

def HasRelation (a : α.ToType → Set θ.ToType) : Prop := ∃ A, E.RelationGraph a A

def readRelation (α θ : Ordinal.{u}) (A : M.Domain) (i : α.ToType) :=
  {y : θ.ToType | Rd_entry_d (E.point i) (E.point y) A}

theorem target_iff [NoMaxOrder θ.ToType] (g : E.RelationGraph a A)
    (sub : M.MemberSubset D (E.val θ)) :
    Target_d (E.val α) (E.val θ) A D ↔ (∀ i, IsCofinal (a i)) ∧ IsClub (E.row θ D) := by
  constructor
  · intro h
    refine ⟨?_,(E.full_club_iff sub).mp h.2.2⟩
    intro i x
    obtain ⟨y,m,l,e⟩ := h.2.1 _ (E.point_mem i) _ (E.point_mem x)
    obtain ⟨v,rfl⟩ := E.points m
    exact ⟨v,(g.2 i v).mpr e,(E.point_lt.mp l).le⟩
  rintro ⟨co,b⟩
  refine ⟨g.1,?_,(E.full_club_iff sub).mpr b⟩
  intro i m x n
  obtain ⟨j,rfl⟩ := E.points m
  obtain ⟨t,rfl⟩ := E.points n
  obtain ⟨w,l⟩ := exists_gt t
  obtain ⟨v,b,k⟩ := co j w
  exact ⟨_,E.point_mem v,E.point_lt.mpr (l.trans_le k),(g.2 _ _).mp b⟩

def CorrectGaps (a : α.ToType → Set θ.ToType) (d c : Set θ.ToType) : Prop :=
  ∀ x y, Step c x y →
    (∀ i : α.ToType, typein LT.lt i = position c x → y ∈ a i) ∧
      ∃ b ∈ d, x < b ∧ b < y

theorem correct_iff (g : E.RelationGraph a A) (sub : M.MemberSubset C (E.val θ))
    (rank : Or_subset_rank_d (pairs E.zf) C (E.val δ) r) (lt : δ < α) :
    Hits_d A D C r ↔ CorrectGaps a (E.row θ D) (E.row θ C) := by
  constructor
  · intro h x y s
    obtain ⟨take,b,m,l,k⟩ := h _ _ ((E.step_iff sub).mpr s)
    obtain ⟨v,vy,rfl⟩ := E.below k
    refine ⟨?_,v,m,E.point_lt.mp l,vy⟩
    intro i eq
    obtain ⟨j,_,e⟩ := rank.2.1.1.1.2.2 _ s.1
    have ji : j = E.point i := (E.rank_entry sub rank e).trans (congrArg E.val eq.symm)
    exact (g.2 _ _).mpr (take _ (ji ▸ e))
  intro h x y s
  obtain ⟨t,rfl⟩ := E.points (sub _ s.1)
  obtain ⟨v,rfl⟩ := E.points (sub _ s.2.1)
  obtain ⟨take,b,m,l,k⟩ := h _ _ ((E.step_iff sub).mp s)
  refine ⟨?_,E.point b,m,E.point_lt.mpr l,E.point_lt.mpr k⟩
  intro j e
  obtain ⟨i,rfl⟩ := E.points (E.le.mpr lt.le _ (rank.2.1.1.1.output_mem_of_pairMember e))
  exact (g.2 _ _).mp (take i (E.injective (E.rank_entry sub rank e)))

end Ordinals

end InfinitaryCombinatorics.Constructible
