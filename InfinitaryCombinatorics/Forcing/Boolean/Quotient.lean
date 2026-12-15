import InfinitaryCombinatorics.Forcing.Boolean.Point
import YesMetaZFC.Model.SetTheory.ProjectSoundness

/-! The ordinary membership model seen at a Boolean point. The domain
is a quotient of the full name hierarchy, with no countability restriction. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean.Point
open YesMetaZFC.SetTheory Definitional.Project
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] (U : Point B)

def equivalence : Setoid (Name B) where
  r x y := U.holds (Name.eqv x y)
  iseqv := by
    constructor
    · intro x
      rw [Name.refl]
      exact U.top
    · intro x y h
      rwa [Name.symm]
    · intro x y z h k
      exact U.mono ((U.inf _ _).mpr ⟨h,k⟩) (Name.trans x y z)

private theorem transfer {x y a b : Name B} (hx : U.holds (Name.eqv x y))
    (ha : U.holds (Name.eqv a b)) (h : U.holds (Name.mem x a)) :
    U.holds (Name.mem y b) := by
  rw [Name.symm] at hx
  have hy := U.mono ((U.inf _ _).mpr ⟨hx,h⟩) (Name.mem_left _ _ _)
  exact U.mono ((U.inf _ _).mpr ⟨ha,hy⟩) (Name.mem_right _ _ _)

def model : Structure where
  Domain := Quotient U.equivalence
  nonempty := ⟨Quotient.mk _ (Classical.choice inferInstance)⟩
  mem x y := Quotient.liftOn₂ x y (fun a b => U.holds (Name.mem a b)) (by
    intro a b c d h k
    exact propext ⟨U.transfer h k, U.transfer (U.equivalence.symm h) (U.equivalence.symm k)⟩)

def proj (x : Name B) : U.model.Domain := Quotient.mk U.equivalence x

theorem onto : Function.Surjective U.proj :=
  fun x => Quotient.exists_rep (s := U.equivalence) x

theorem eq (x y : Name B) : U.proj x = U.proj y ↔ U.holds (Name.eqv x y) :=
  Quotient.eq

theorem mem (x y : Name B) : U.model.mem (U.proj x) (U.proj y) ↔ U.holds (Name.mem x y) :=
  Iff.rfl

theorem subset (x y : Name B) :
    (∀ t, U.model.mem t (U.proj x) → U.model.mem t (U.proj y)) ↔
      U.holds (⨅ t, Name.mem t x ⇨ Name.mem t y) := by
  have c (s t : Name B) :
      Name.eqv s t ⊓ (Name.mem s x ⇨ Name.mem s y) ≤ (Name.mem t x ⇨ Name.mem t y) := by
    apply le_himp_iff.mpr
    refine (le_inf (inf_le_left.trans (inf_le_left.trans (Name.symm s t).le)) ?_).trans (Name.mem_left t s y)
    exact (le_inf (inf_le_left.trans inf_le_right)
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (Name.mem_left s t x))).trans
        himp_inf_le
  rw [U.meet _ c, U.onto.forall]
  simp only [mem, imp]

theorem extensional : Extensional U.model := by
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := U.onto a
  obtain ⟨y,rfl⟩ := U.onto b
  intro h
  have f := (U.subset x y).mp fun t => (h t).mp
  have g := (U.subset y x).mp fun t => (h t).mpr
  apply (U.eq x y).mpr
  apply U.mono ((U.inf _ _).mpr ⟨f,g⟩)
  exact Name.of_mem (fun t => le_himp_iff.mp (inf_le_left.trans (iInf_le _ t)))
    (fun t => le_himp_iff.mp (inf_le_right.trans (iInf_le _ t)))

end InfinitaryCombinatorics.Forcing.Boolean.Point
