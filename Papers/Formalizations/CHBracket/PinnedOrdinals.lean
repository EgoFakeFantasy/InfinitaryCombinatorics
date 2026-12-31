import InfinitaryCombinatorics.Forcing.Boolean.Reweight
import Formalizations.CHBracket.TwoSentence

/-!
# The statement with the two ground ordinals fixed

The name of the first uncountable ordinal and that of the new second
uncountable ordinal are supplied as parameters. A change of Boolean
presentation fixes both of them.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate AtCardinals_d / atCardinals_m (k c) in M using I :=
  ⟪∃ w P, background_sat_l(w,k,c,P) ∧ allFinite_sat_l(w,k,c) ∧ ¬ rainbow_sat_l(w,k,c)⟫

end

variable {A C : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra C]

def atValue (k c : Name A) : A :=
  value ⟨![k,c],fun _ => k⟩ (atCardinals_m (.bound 0) (.bound 1))

theorem readAt (k c : Name A) : Boolean.Reads (atValue k c)
    (fun U => AtCardinals_d U.pairs (U.proj k) (U.proj c)) := by
  intro U
  rw [atValue,← U.truth,atCardinals_sat_l U.pairs U.extensional]
  rfl

def exactValue (A : Type) [CompleteBooleanAlgebra A] (κ : Cardinal.{0}) : A :=
  atValue (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord)

theorem checked (f : CompleteLatticeHom A C) (x : PSet.{0}) :
    (Name.check x).reweight f = Name.check x := by
  induction x with
  | mk I g ih =>
    rw [Name.check,Name.reweight,Name.check]
    exact congrArg₂ (Name.mk I) (funext ih) (funext fun _ => map_top f)

theorem move_exact (e : A ≃o C) (κ : Cardinal.{0}) :
    e (exactValue A κ) = exactValue C κ := by
  let f := OrderIso.toCompleteLatticeHom e
  have eq (k c : Name A) :
      (Assignment.mk ![k,c] (fun _ => k)).reweight f =
        Assignment.mk ![k.reweight f,c.reweight f] (fun _ => k.reweight f) := by
    refine congrArg₂ Assignment.mk ?_ rfl
    funext i
    fin_cases i <;> rfl
  change f (exactValue A κ) = _
  unfold exactValue atValue
  rw [reweight_value f e.surjective,eq]
  simp only [ordName,checked]

theorem exact_full {κ : Cardinal.{0}} (h : exactValue A κ = ⊤) :
    sentence A fullCountermodel = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨w,P,g⟩ := (readAt (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) U).mp
    (U.mono U.top h.symm.le)
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (fullCountermodel_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
  exact ⟨w,_,_,P,g⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
