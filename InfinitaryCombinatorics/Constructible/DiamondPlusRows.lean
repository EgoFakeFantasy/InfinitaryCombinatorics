import InfinitaryCombinatorics.Constructible.DiamondRows
import InfinitaryCombinatorics.Principles.DiamondFamilies
import DiamondPlusExistence

/-! # Family graphs and their internal size bounds

Read the entries of a graph as actual families of subsets. A bound
uses an injection belonging to the same model as the family.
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
variable {θ : Ordinal.{u}} {A B C D P F x y : M.Domain} {d : θ.ToType → Set (Set θ.ToType)}

def FamilyAt (θ : Ordinal.{u}) (A : M.Domain) : Prop :=
  ∀ y, M.mem y A → M.MemberSubset y (E.val θ)

def familyRow (θ : Ordinal.{u}) (A : M.Domain) : Set (Set θ.ToType) :=
  {Y | ∃ y, M.mem y A ∧ E.row θ y = Y}

def HasWidth (i : θ.ToType) (W : Set (Set θ.ToType)) : Prop :=
  ∃ A, E.FamilyAt θ A ∧ E.familyRow θ A = W ∧
    M.CardinalLessOrEqual (pairs E.zf) A (E.point i)

theorem row_unique (h : M.MemberSubset x (E.val θ)) (k : M.MemberSubset y (E.val θ))
    (eq : E.row θ x = E.row θ y) : x = y := by
  apply E.zf.1.eq_of_same_members
  intro z
  constructor
  · intro zx
    obtain ⟨i,rfl⟩ := E.points (h _ zx)
    exact (Set.ext_iff.mp eq i).mp zx
  intro zy
  obtain ⟨i,rfl⟩ := E.points (k _ zy)
  exact (Set.ext_iff.mp eq i).mpr zy

theorem family_unique (h : E.FamilyAt θ A) (k : E.FamilyAt θ B)
    (eq : E.familyRow θ A = E.familyRow θ B) : A = B := by
  apply E.zf.1.eq_of_same_members
  intro z
  constructor
  · intro za
    obtain ⟨y,yb,t⟩ := (Set.ext_iff.mp eq (E.row θ z)).mp ⟨z,za,rfl⟩
    exact E.row_unique (k _ yb) (h _ za) t ▸ yb
  intro zb
  obtain ⟨y,ya,t⟩ := (Set.ext_iff.mp eq (E.row θ z)).mpr ⟨z,zb,rfl⟩
  exact E.row_unique (h _ ya) (k _ zb) t ▸ ya

structure FamilyGraph (d : θ.ToType → Set (Set θ.ToType)) (D P F : M.Domain) : Prop where
  power : M.IsPowerSetOf P (E.val θ)
  outer : M.IsPowerSetOf F P
  fn : Fn0_d (E.val θ) F D
  read : ∀ i : θ.ToType, ∀ A, Rd_entry_d (E.point i) A D → E.familyRow θ A = d i

def HasFamilies (d : θ.ToType → Set (Set θ.ToType)) : Prop :=
  ∃ D P F, E.FamilyGraph d D P F

def familyRows (θ : Ordinal.{u}) (D : M.Domain) (i : θ.ToType) : Set (Set θ.ToType) :=
  {Y | ∃ A, Rd_entry_d (E.point i) A D ∧ Y ∈ E.familyRow θ A}

theorem family_rows (pow : M.IsPowerSetOf P (E.val θ)) (fam : M.IsPowerSetOf F P)
    (fn : Fn0_d (E.val θ) F D) : E.FamilyGraph (E.familyRows θ D) D P F := by
  refine ⟨pow,fam,fn,?_⟩
  intro i A e
  ext y
  refine ⟨fun m => ⟨A,e,m⟩,?_⟩
  rintro ⟨B,f,h⟩
  exact Transitions.value_unique fn f e ▸ h

namespace FamilyGraph
variable {E}

theorem get (g : E.FamilyGraph d D P F) (i : θ.ToType) :
    ∃ A, Rd_entry_d (E.point i) A D := by
  obtain ⟨A,_,e⟩ := g.fn.2.1 _ (E.point_mem i)
  exact ⟨A,e⟩

theorem sub (g : E.FamilyGraph d D P F) {i A} (r : Rd_entry_d i A D) :
    E.FamilyAt θ A :=
  fun _ m => (g.power _).mp ((g.outer _).mp (g.fn.bound_l r).2 _ m)

theorem families_iff (g : E.FamilyGraph d D P F) :
    DiamondPlus.Families_d (pairs E.zf) (E.val θ) F D ↔
      ∀ i, E.HasWidth i (d i) ∧ ∀ y ∈ d i, y ⊆ Iio i := by
  constructor
  · intro a i
    obtain ⟨A,e⟩ := g.get i
    obtain ⟨le,sub⟩ := a.2 _ _ e
    refine ⟨⟨A,g.sub e,g.read _ _ e,le⟩,?_⟩
    rw [← g.read _ _ e]
    rintro _ ⟨y,m,rfl⟩ j h
    exact E.point_lt.mp (sub _ m _ h)
  intro a
  refine ⟨g.fn,?_⟩
  intro z A e
  obtain ⟨i,rfl⟩ := E.points (g.fn.bound_l e).1
  obtain ⟨⟨B,b,t,le⟩,sub⟩ := a i
  obtain rfl := E.family_unique (g.sub e) b ((g.read _ _ e).trans t.symm)
  rw [← g.read _ _ e] at sub
  refine ⟨le,?_⟩
  intro y m z h
  obtain ⟨j,rfl⟩ := E.points (g.sub e _ m _ h)
  exact E.point_lt.mpr (sub _ ⟨y,m,rfl⟩ h)

theorem knows_iff (g : E.FamilyGraph d D P F) (i : θ.ToType)
    (e : Rd_entry_d (E.point i) A D) (sub : M.MemberSubset x (E.val θ)) :
    DiamondPlus.Knows_d (E.point i) A x ↔ E.row θ x ∩ Iio i ∈ d i := by
  rw [← g.read _ _ e]
  constructor
  · rintro ⟨y,m,t⟩
    exact ⟨y,m,(E.trace_iff sub (g.sub e _ m) i).mp (fun z => (t z).trans and_comm)⟩
  rintro ⟨y,m,r⟩
  have t := (E.trace_iff sub (g.sub e _ m) i).mpr r
  exact ⟨y,m,fun z => (t z).trans and_comm⟩

end FamilyGraph
end Ordinals

end InfinitaryCombinatorics.Constructible
