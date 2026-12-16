import InfinitaryCombinatorics.PCF.ScaleBoundary

/-!
# Actual cellwise quantification on the given Fubini law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

theorem SplitLaw.cell_iff (w : SplitLaw J D E π) (P : I → X → Prop) :
    ((J.fubini D).Eventually fun x => P (π x) x) ↔
      J.Eventually fun i => (D i).Eventually (P i) := by
  constructor
  · intro h
    apply J.eventually_mono (J.eventually_and w.large
      (show J.Eventually (fun i => (D i).Eventually fun x => P (π x) x) from h))
    intro i hi
    exact (D i).eventually_mono ((D i).eventually_and (w.cells i hi.1) hi.2)
      fun x hx => hx.1 ▸ hx.2
  intro h
  apply J.eventually_mono (J.eventually_and w.large h)
  intro i hi
  apply (D i).eventually_mono ((D i).eventually_and (w.cells i hi.1) hi.2)
  rintro x ⟨hx,hp⟩
  exact (congrArg (fun y => P y x) hx).symm ▸ hp

/-- No replacement of the supplied family by independently chosen
cofinal sequences. -/
structure SplitScales (J : Ideal I) (D : I → Ideal X) (E : Set I) (π : X → I)
    {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    (s : ∀ i, Point (a i) → Section b) : Prop extends SplitLaw J D E π where
  rows : ∀ i ∈ E, RowScale (D i) (s i)

def flattenTerm (π : X → I) (s : ∀ i, Point (a i) → Section b)
    (z : Section a) : Section b := fun x => s (π x) (z (π x)) x

def flattenScale (π : X → I) (s : ∀ i, Point (a i) → Section b)
    (f : Point τ → Section a) (y : Point τ) : Section b := flattenTerm π s (f y)

end InfinitaryCombinatorics.PCF
