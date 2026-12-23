import Formalizations.UniversalNull.PlantedChild
import Formalizations.UniversalNull.TwinSample

/-! Passage from the original template, through the sharp copy, to
the actual child of the installed mark. The pinned reading on every
Boolean element is exactly the image under this diagram arrow. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable (D : Diagram s G Q) {i : I} (h : G.First i) (g : D.Good)

def Diagram.bud := (D.sharp h).plant (D.copy_strict h g)
def Diagram.sprout := (D.sharp h).nest (D.copy_strict h g)

def Diagram.sproutMap : DiagramMap D (D.sprout h g) :=
  (D.copyMap h g).thenMap ((D.sharp h).nestMap (D.copy_strict h g) (D.copy_size h g))

theorem Diagram.sprout_extends : (D.sproutMap h g).Extends :=
  (D.copy_extends h g).trans ((D.sharp h).nest_extends (D.copy_strict h g) (D.copy_size h g))

theorem Diagram.sprout_fixes : (D.sproutMap h g).Fixes (D.firstBase h)
    ((((D.sharp h).nestBase (D.copy_strict h g)).change (D.bud h g).low).change (D.cut i).low) :=
  (D.copy_fixes h g).trans (((D.sharp h).nest_fixes (D.copy_strict h g)
    (D.copy_size h g)).change (D.cut i).low)

def Diagram.budRead (x : Q) : (D.bud h g).U Unit :=
  tupleSingle (D.sharp h).start.map ((D.copyMap h g).out.map x)

theorem Diagram.sprout_read (x : Q) :
    (D.bud h g).frame.pinned Unit (D.budRead h g x) = (D.sproutMap h g).out.map x :=
  ((D.sharp h).nest_copy (D.copy_strict h g) (D.copy_size h g)
    ((D.copyMap h g).out.map x)).symm

theorem Diagram.bud_sample (x : ℕ → Q)
    (ne : equalReal x (D.twinRight h g).out.map (D.twinLeft h g).out.map = ⊥) :
    ∃ P : CantorCode (D.bud h g).Y,
      (∀ᶠ w in residual (Point (D.bud h g).Y), NoAtoms ((bits s.b).map (P.val w))) ∧
      Tracks (D.bud h g).frame (D.budRead h g ∘ x) P ∧
      ∀ n, (D.bud h g).frame.pinned Unit (D.budRead h g (x n)) =
        (D.sproutMap h g).out.map (x n) := by
  obtain ⟨P,a,b⟩ := D.twin_sample h g x ne
  exact ⟨P,a,b,fun n => D.sprout_read h g (x n)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
