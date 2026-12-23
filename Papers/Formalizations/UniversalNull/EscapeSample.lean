import Formalizations.UniversalNull.FreshEscape
import Formalizations.UniversalNull.PlantedSample

/-! The first copy is a lower real relative to every main cut in
the second copy. A single escape certificate therefore suffices for
the self-product test of the sampler. -/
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

variable {a b : ℕ → Q} {v : Q} {μ : Measure Bits}

variable {i j : I} {k : G.main j} (h : G.First i) (g : D.Good)

theorem Diagram.Fresh.twins (z : D.Fresh j k a) :
    equalReal a (D.twinRight h g).out.map (D.twinLeft h g).out.map = ⊥ := by
  let b := D.sharp h
  let t := b.right b.start
  let x := (D.copyMap h g).out.map ∘ a
  let V := (b.combine b).pull Sum.inr
  have e : ((V.cut j).low.thenMap (V.top j k)).map ∘ ((t.enter j).map ∘ x) =
      (D.twinLeft h g).out.map ∘ a := by
    funext n
    exact congrArg (fun m => m.map (x n)) (t.main j k)
  rw [← sameBits_equalReal,← e]
  exact z (D.twinRight h g) ((t.enter j).map ∘ x)

theorem Diagram.Fresh.sampler (z : D.Fresh j k a) :
    ∃ P : CantorCode (D.bud h g).Y,
      (∀ᶠ w in residual (Point (D.bud h g).Y), NoAtoms ((bits s.b).map (P.val w))) ∧
      Tracks (D.bud h g).frame (D.budRead h g ∘ a) P ∧
      ∀ n, (D.bud h g).frame.pinned Unit (D.budRead h g (a n)) =
        (D.sproutMap h g).out.map (a n) :=
  D.bud_sample h g a (z.twins h g)

theorem Diagram.escape_sampler (e : Nonempty (G.items j))
    (d : (D.cut j).Escape (D.top j k) v a) :
    ∃ x : ℕ → Q, (∀ n, v ⊓ x n = v ⊓ a n) ∧ ∃ P : CantorCode (D.bud h g).Y,
      (∀ᶠ w in residual (Point (D.bud h g).Y), NoAtoms ((bits s.b).map (P.val w))) ∧
      Tracks (D.bud h g).frame (D.budRead h g ∘ x) P := by
  obtain ⟨P,l,b,_⟩ := Diagram.Fresh.sampler h g (Diagram.escape_fresh e d)
  exact ⟨_,combineBits_yes _ _ _,P,l,b⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
