import InfinitaryCombinatorics.PCF.FubiniLift

/-!
# The domain of genuine indexed cut laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

abbrev CutFiber (P : Point δ → Set (Ideal (Point δ))) :=
  {x : Point δ × Ideal (Point δ) // x.2 ∈ P x.1}

def CutFiber.site (x : CutFiber P) : Point δ := x.val.1

def CutFiber.law (x : CutFiber P) : Ideal (Point δ) := x.val.2

theorem CutFiber.valid (x : CutFiber P) : x.law ∈ P x.site := x.property

theorem CutFiber.cut (x : CutFiber P) (w : ClubPressure E P) :
    CutLaw E x.site x.law := w.cut _ _ x.valid

def fiberRegion (P : Point δ → Set (Ideal (Point δ))) (D : Set (Point δ)) :
    Set (CutFiber P) := {x | x.site ∈ D ∧ x.law.Eventually D}

theorem fiberRegion.mono (h : S ⊆ D) : fiberRegion P S ⊆ fiberRegion P D :=
  fun x hx => ⟨h hx.1,x.law.eventually_mono hx.2 fun _ ht => h ht⟩

end InfinitaryCombinatorics.PCF
