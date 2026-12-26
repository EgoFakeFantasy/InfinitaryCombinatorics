import InfinitaryCombinatorics.Constructible.DiamondPlusRows

/-! # Guessing targets and club sections in both directions

A fixed graph, with the same rows in either presentation, is used
throughout. The club witnessed for a target is also kept fixed.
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
variable {θ : Ordinal.{u}} {D P F : M.Domain} {d : θ.ToType → Set (Set θ.ToType)}

def familyTests (both : Prop) (θ : Ordinal.{u}) (D : M.Domain) : Prop :=
  ∀ x, M.MemberSubset x (E.val θ) → ∃ C, Oc_club_d (E.val θ) C ∧
    ∀ z, M.mem z C → ∃ A, Rd_entry_d z A D ∧ DiamondPlus.Knows_d z A x ∧
      (both → DiamondPlus.Knows_d z A C)

namespace FamilyGraph
variable {E} [NoMaxOrder θ.ToType]

theorem tests_iff (g : E.FamilyGraph d D P F) (both : Prop) :
    DiamondPlus.Families_d (pairs E.zf) (E.val θ) F D ∧ E.familyTests both θ D ↔
      GuessesFamilies both E.HasSubset E.HasWidth d := by
  rw [g.families_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro t _ ⟨x,s,rfl⟩
    obtain ⟨C,c,r⟩ := t _ s
    refine ⟨E.row θ C,⟨C,c.1.1,rfl⟩,(E.full_club_iff c.1.1).mp c,?_⟩
    intro i ic
    obtain ⟨A,e,a,b⟩ := r _ ic
    exact ⟨(g.knows_iff i e s).mp a,fun p => (g.knows_iff i e c.1.1).mp (b p)⟩
  intro t x s
  obtain ⟨_,⟨C,c,rfl⟩,hc,r⟩ := t (E.row θ x) ⟨x,s,rfl⟩
  refine ⟨C,(E.full_club_iff c).mpr hc,?_⟩
  intro z m
  obtain ⟨i,rfl⟩ := E.points (c _ m)
  obtain ⟨A,e⟩ := g.get i
  exact ⟨A,e,(g.knows_iff i e s).mpr (r i m).1,
    fun p => (g.knows_iff i e c).mpr ((r i m).2 p)⟩

theorem plus_iff (g : E.FamilyGraph d D P F) :
    DiamondPlus.Sequence_d (pairs E.zf) (E.val θ) F D ↔
      GuessesFamilies True E.HasSubset E.HasWidth d := by
  rw [← g.tests_iff]
  simp only [DiamondPlus.Sequence_d,familyTests,true_implies,Structure.MemberSubset]

theorem star_iff (g : E.FamilyGraph d D P F) :
    DiamondPlus.StarSequence_d (pairs E.zf) (E.val θ) F D ↔
      GuessesFamilies False E.HasSubset E.HasWidth d := by
  rw [← g.tests_iff]
  simp only [DiamondPlus.StarSequence_d,familyTests,false_implies,and_true,Structure.MemberSubset]

end FamilyGraph

theorem diamondPlus_iff (θ : Ordinal.{u}) [NoMaxOrder θ.ToType] :
    DiamondPlus.Exists_d (pairs E.zf) (E.val θ) ↔
      FamilyDiamondRelative True E.HasSubset E.HasFamilies (E.HasWidth (θ := θ)) := by
  constructor
  · rintro ⟨P,F,D,pow,fam,seq⟩
    have g := E.family_rows pow fam seq.1.1
    exact ⟨_,⟨D,P,F,g⟩,g.plus_iff.mp seq⟩
  rintro ⟨d,⟨D,P,F,g⟩,h⟩
  exact ⟨P,F,D,g.power,g.outer,g.plus_iff.mpr h⟩

theorem diamondStar_iff (θ : Ordinal.{u}) [NoMaxOrder θ.ToType] :
    DiamondPlus.Star_d (pairs E.zf) (E.val θ) ↔
      FamilyDiamondRelative False E.HasSubset E.HasFamilies (E.HasWidth (θ := θ)) := by
  constructor
  · rintro ⟨P,F,D,pow,fam,seq⟩
    have g := E.family_rows pow fam seq.1.1
    exact ⟨_,⟨D,P,F,g⟩,g.star_iff.mp seq⟩
  rintro ⟨d,⟨D,P,F,g⟩,h⟩
  exact ⟨P,F,D,g.power,g.outer,g.star_iff.mpr h⟩

end Ordinals

end InfinitaryCombinatorics.Constructible
