import Formalizations.CHBracket.TwoMixed
import Formalizations.CHBracket.FiniteColors

/-!
# All internal finite colourings at once

A hypothetical failure at a checked positive integer supplies a
nonzero Boolean event. On a refinement the two-colour theorem
supplies a witness, contradicting failure. The final meet treats
arbitrary elements of the internal natural numbers by fullness.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Cubical

variable {B : Type} [CompleteBooleanAlgebra B] {I : Type}

theorem thin_checked (v : I → Name B) (s : Separated v) {n : ℕ} [NeZero n]
    (two : BooleanTwo I B (Fin n)) (U : Point B) (R : U.model.Domain)
    (paint : Paint_d U.pairs (U.proj (num n)) (U.proj (family v)) R) :
    Thin_d U.pairs (U.proj (num n)) (U.proj (ordName (ℵ₁ : Cardinal).ord))
      (U.proj (family v)) R := by
  obtain ⟨R,rfl⟩ := U.onto R
  let p := paintValue (num n) (family v) R
  let t := thinValue (num n) (ordName (ℵ₁ : Cardinal).ord) (family v) R
  by_contra bad
  have h : U.holds (p ⊓ tᶜ) := (U.inf _ _).mpr
    ⟨(readPaint _ _ _ U).mpr paint,((readThin _ _ _ _).neg U).mpr bad⟩
  have nz : p ⊓ tᶜ ≠ ⊥ := fun e => U.bot (e ▸ h)
  obtain ⟨d,le,nd,w,a,b,hits⟩ := two (finiteColor v R (p ⊓ tᶜ) n inf_le_left) _ nz
  obtain ⟨V,g⟩ := Point.exists_point nd
  have fail := ((readThin (num n) _ _ R).neg V).mp (V.mono g (le.trans inf_le_right))
  exact fail ⟨_,picked_sub v w V,picked_size v w s V,_,in_num V a,_,in_num V b,
    covered v w le hits V g⟩

theorem all_finite (v : I → Name B) (s : Separated v)
    (two : ∀ n : ℕ, NeZero n → BooleanTwo I B (Fin n)) (U : Point B) :
    AllFinite_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord))
      (U.proj (family v)) := by
  refine (readAllFinite _ _ U).mp (U.mono U.top (le_iInf fun n => le_of_points fun V _ =>
    (readBound _ _ _ V).mpr ?_))
  rintro ⟨k,m⟩ R paint
  obtain ⟨i,_⟩ := (V.num_cases n _).mp m
  have : NeZero n := ⟨i.pos.ne'⟩
  exact thin_checked v s (two n this) V R paint

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
