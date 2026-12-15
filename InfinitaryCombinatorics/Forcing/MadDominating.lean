import InfinitaryCombinatorics.Forcing.FiniteSquareEscape
import InfinitaryCombinatorics.Forcing.Hechler
import InfinitaryCombinatorics.Forcing.MathiasReal
import InfinitaryCombinatorics.Forcing.MadMathiasCanjar

/-!
# Destruction applications of the square test

Chodounský–Guzmán, APAL 172 (2021), 102905, Proposition 33.
Brendle and Yatabe, *Forcing indestructibility of MAD families*,
APAL 132 (2005), p. 288: a dominating real kills each old MAD
family. Here we also compare the usual Mathias order with Mathias
forcing restricted to the dual filter of an ideal. These orders
have different destruction behaviour.
-/
namespace InfinitaryCombinatorics.Forcing.IdealEscape
open Set SetIdeal MADTheory

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {v : ℕ → ℕ → B}
  {A : Set (Set ℕ)}

/-- Only the infinite AD hypothesis is used; maximality is not
required. Different ground families may have different witnesses. -/
theorem Dominates.ad (h : Dominates p v) (ha : R0.AlmostDisjoint A) :
    MadMiller.Destroys (generatedIdeal A) p :=
  (destroyed_iff (generated_admissible ha)).mp
    ((square_iff.mpr ⟨v,h⟩).of_katetov (generated_copy_finiteSquare ha).kb.katetov)

theorem hechler (ha : R0.AlmostDisjoint A) :
    MadMiller.Destroys (generatedIdeal A) (⊤ : Completion Hechler.Poset) :=
  Dominates.ad ⟨(Hechler.dominates 0).1,fun f => (Hechler.dominates f).2.ge⟩ ha

theorem mathias (ha : R0.AlmostDisjoint A) :
    MadMiller.Destroys (generatedIdeal A) (⊤ : Mathias.Algebra) := by
  obtain ⟨v,part,dom⟩ := Mathias.dominates
  exact Dominates.ad (v := v) ⟨part,fun f => (dom f).ge⟩ ha

/-- The dual-filter order preserves Fin² below all nonzero conditions
exactly in the Menger case. Here A is an arbitrary generating family. -/
theorem menger_iff_square (proper : ¬ InIdeal A univ) :
    MengerCodes (generatedIdeal A) ↔
      ∀ q : Completion (MadMathias.Poset A univ), Destroyed finiteSquare q → q = ⊥ := by
  rw [← MadMathias.no_dominating_iff proper]
  constructor
  · intro nd q hq
    obtain ⟨x,hx,dom⟩ := square_iff.mp hq
    exact bot_unique ((le_iInf dom).trans_eq (nd x hx))
  intro pres x hx
  exact pres _ (square_iff.mpr ⟨x,hx,fun f => iInf_le _ f⟩)

/-- In the complementary case there is already a top-valued witness
for each old infinite AD family, not merely one below a condition. -/
theorem nonmenger (proper : ¬ InIdeal A univ) (h : ¬ MengerCodes (generatedIdeal A))
    {D : Set (Set ℕ)} (hd : R0.AlmostDisjoint D) :
    MadMiller.Destroys (generatedIdeal D) (⊤ : Completion (MadMathias.Poset A univ)) := by
  obtain ⟨v,hv,dom⟩ := MadMathias.adds_dominating (A := A)
    (fun sel => h ((mengerCodes_iff proper).mpr sel))
  exact Dominates.ad (v := v) ⟨hv,fun f => (dom f).ge⟩ hd

end InfinitaryCombinatorics.Forcing.IdealEscape
