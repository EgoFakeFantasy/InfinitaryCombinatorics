import Formalizations.UniversalNull.GrowingEndpoints

/-! The limit diagram. Every compatibility equation is checked
after one common stage, even for three distinct marks. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

variable {R W X Y Z H K : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    [CompleteBooleanAlgebra X] [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra Z]
    [CompleteBooleanAlgebra H] [CompleteBooleanAlgebra K]

variable {L : Type u} [CompleteBooleanAlgebra L]

theorem Endpoint.rows
    {x : Endpoint X H} {y : Endpoint Y K} {z : Endpoint Z L} {a : Endpoint R W}
    {p : Endpoint X Y} {q : Endpoint Y Z} {r : Endpoint Z R} {e : Endpoint X R}
    {f : Endpoint H K} {g : Endpoint K L} {h : Endpoint L W} {k : Endpoint H W}
    (u : x.thenMap f = p.thenMap y) (v : y.thenMap g = q.thenMap z)
    (w : z.thenMap h = r.thenMap a) (d : x.thenMap k = e.thenMap a)
    (b : p.thenMap (q.thenMap r) = e) :
    x.thenMap (f.thenMap (g.thenMap h)) = x.thenMap k :=
  (congrArg (fun t => t.thenMap (g.thenMap h)) u).trans
    ((congrArg (fun t : Endpoint Y L => p.thenMap (t.thenMap h)) v).trans
      ((congrArg (p.thenMap q).thenMap w).trans
        ((congrArg (fun t => t.thenMap a) b).trans d.symm)))


open Cardinal
variable {I κ : Type u} [LinearOrder κ] {s : CutLaw} {G : Routes I}

variable {A : Schedule κ I} {T : κ → Type u} [∀ t, CompleteBooleanAlgebra (T t)]
    {D : ∀ r, Diagram s (G.pull (A.atStage r)) (T r)}
    (E : Growing D)

theorem Growing.new_top_eq (i j) (h : G.prior i j) (a : G.main i) (b : G.main j) :
    (E.newLeg i j h).thenMap ((E.newCut j).low.thenMap (E.newTop j b)) = E.newTop i a := by
  obtain ⟨t,k⟩ := A.covers j
  apply A.eventual_ext (E.y i) t
  intro r l
  let u := A.mono l k
  exact Endpoint.rows (E.leg_old r.val i j r.property u h)
    (E.enter j ⟨r.val,u⟩).lower.symm (E.top_old r.val j u b) (E.top_old r.val i r.property a)
    ((D r.val).top_eq ⟨i,r.property⟩ ⟨j,u⟩ h a b)

theorem Growing.new_path_eq (e i j) (h : G.prior i j)
    (a : G.seen e i) (b : G.seen e j) :
    (E.newLeg i j h).thenMap ((E.newCut j).low.thenMap (E.newPath e j b)) =
      E.newPath e i a := by
  obtain ⟨t⟩ := A.common j e
  apply A.eventual_ext (E.y i) t.val
  intro r l
  let u := A.mono l t.property.1
  let v := A.mono l t.property.2
  exact Endpoint.rows (E.leg_old r.val i j r.property u h)
    (E.enter j ⟨r.val,u⟩).lower.symm (E.path_old r.val e j v u b)
    (E.path_old r.val e i v r.property a)
    ((D r.val).path_eq ⟨e,v⟩ ⟨i,r.property⟩ ⟨j,u⟩ h a b)

def Growing.limit : Diagram s G E.tops.limit where
  cut := E.newCut
  top := E.newTop
  path := E.newPath
  leg := E.newLeg
  self := E.new_self
  top_eq := E.new_top_eq
  path_eq := E.new_path_eq


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
