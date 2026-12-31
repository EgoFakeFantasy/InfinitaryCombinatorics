import Formalizations.UniversalNull.PetalArrows
import Formalizations.UniversalNull.BirthCode

/-! Separation on the two actual diagram arrows gives the
self-product separation used to choose a single probability.
The equality test is made on the two images of the original name. -/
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

theorem equalReal_pre {B : Type u} [CompleteBooleanAlgebra B] (x : ℕ → R)
    (a : CompleteLatticeHom R B) (l r : CompleteLatticeHom B Q) :
    equalReal (a ∘ x) l r = equalReal x (l.comp a) (r.comp a) := by
  simp only [equalReal,Function.comp_apply,map_compl',CompleteLatticeHom.comp_apply]

theorem Diagram.twin_diff (x : ℕ → Q)
    (ne : equalReal x (D.twinRight h g).out.map (D.twinLeft h g).out.map = ⊥) :
    let b := (D.sharp h).start
    let c := b.colsAt b
    equalReal ((D.copyMap h g).out.map ∘ x) c.left c.right = ⊥ := by
  dsimp only
  rw [equalReal_pre]
  exact ne

theorem Diagram.twin_sample (x : ℕ → Q)
    (ne : equalReal x (D.twinRight h g).out.map (D.twinLeft h g).out.map = ⊥) :
    let b := (D.sharp h).start
    let f := b.map
    ∃ P : CantorCode (GroveBA f),
      (∀ᶠ w in residual (Point (GroveBA f)), NoAtoms ((bits s.b).map (P.val w))) ∧
      Tracks (groveFrame f b.inj s.b s.a s.hb s.ha)
        (tupleSingle f ∘ ((D.copyMap h g).out.map ∘ x)) P := by
  let b := (D.sharp h).start
  obtain ⟨P,t⟩ := grove_tracks (b := s.b) (a := s.a) (hb := s.hb) (ha := s.ha)
    b.map b.inj ((D.copyMap h g).out.map ∘ x) (b.colsAt b) (D.twin_diff h g x ne)
  exact ⟨P,P.atomless s.b s.a s.hb s.ha,t⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
