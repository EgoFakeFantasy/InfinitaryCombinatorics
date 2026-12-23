import Formalizations.UniversalNull.CombinePetals

/-! Change of the outer endpoint. Child endpoints are untouched.
Shrinking only uses factorization of the retained maps. -/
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

variable (D : Diagram s G Q)

variable (u : Endpoint Q Q')

def Diagram.raiseTop : Diagram s G Q' where
  cut := D.cut
  top i p := (D.top i p).thenMap u
  path := D.path
  leg := D.leg
  self := D.self
  top_eq i j p a b := congrArg (fun k => k.thenMap u) (D.top_eq i j p a b)
  path_eq := D.path_eq

theorem Diagram.raise_good (g : D.Good) (p : u.Strict) (h : #Q' ≤ 𝔠) :
    (D.raiseTop u).Good :=
  ⟨p.charge g.charged,g.terminal,h,g.small,fun i a => (g.main i a).trans p,g.seen⟩

def Diagram.raiseMap (g : D.Good) (p : u.Strict) : DiagramMap D (D.raiseTop u) :=
  ⟨u,fun _ => CutMap.ident _,fun i a => (D.top i a).keep p,
    fun e i a => (D.path e i a).self,absolute_of_over g.charged u.inj (Classical.choice p),
    fun i => PathSquare.ident (g.terminal i).seed_inj⟩

variable {D} (b : DiagramBase D R)

def DiagramBase.raiseTop : DiagramBase (D.raiseTop u) R where
  start := b.start.thenMap u
  enter := b.enter
  main i p := congrArg (fun k => k.thenMap u) (b.main i p)
  seen := b.seen

theorem DiagramBase.raise_strict (h : b.Strict) (p : u.Strict) :
    (b.raiseTop u).Strict :=
  ⟨h.main.trans p,h.ends⟩

variable (V : Diagram s G Q') (t : ∀ i p, (V.top i p).Through u)

def Diagram.shrink : Diagram s G Q where
  cut := V.cut
  top i p := (V.top i p).factor u (t i p)
  path := V.path
  leg := V.leg
  self := V.self
  top_eq i j p a b := by
    apply Endpoint.cancel (k := u)
    have eq := congrArg (V.leg i j p).thenMap
      (congrArg (V.cut j).low.thenMap ((V.top j b).factor_eq u (t j b)))
    exact (eq.trans (V.top_eq i j p a b)).trans ((V.top i a).factor_eq u (t i a)).symm
  path_eq := V.path_eq

theorem Diagram.shrink_good (h : V.Good) : (V.shrink u t).Good where
  charged := h.charged.restrict _ u.inj
  terminal := h.terminal
  size := (mk_le_of_injective u.inj).trans h.size
  small := h.small
  main i p := by
    apply Endpoint.Strict.below (b := u)
    change (((V.top i p).factor u (t i p)).thenMap u).Strict
    rw [Endpoint.factor_eq]
    exact h.main _ _
  seen := h.seen

def DiagramMap.shrink {A : Diagram s G R} (m : DiagramMap A V)
    (k : m.out.Through u) : DiagramMap A (V.shrink u t) where
  out := m.out.factor u k
  mark := m.mark
  main i p := PathSquare.shrink (m.main i p) u.inj
    (congrArg Endpoint.map ((V.top i p).factor_eq u (t i p))) (congrArg Endpoint.map
      (m.out.factor_eq u k))
  seen := m.seen
  root := PathSquare.shrink m.root u.inj (CompleteLatticeHom.ext (seed_nat u.map))
    (congrArg Endpoint.map (m.out.factor_eq u k))
  ends := m.ends

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
