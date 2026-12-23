import Formalizations.UniversalNull.PathEndpoints

/-! A common factor on a diagram is functorial for complete
inclusions. The identities hold on arbitrary elements of the completed
algebras. -/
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

variable (w : Endpoint R W) (x : Endpoint R X) (y : Endpoint R Y) (z : Endpoint R Z)

abbrev Endpoint.joined (w : Endpoint R W) (x : Endpoint R X) := ProductBA x.map w.map

def Endpoint.colsAt (w : Endpoint R W) (x : Endpoint R X) : Columns x.map w.map :=
  Classical.choice (columns _ _ x.inj w.inj)

def Endpoint.leftAt : Endpoint X (w.joined x) :=
  ⟨(w.colsAt x).left,(w.colsAt x).injL⟩

def Endpoint.rightAt : Endpoint W (w.joined x) :=
  ⟨(w.colsAt x).right,(w.colsAt x).injR⟩

theorem Endpoint.meetAt : x.thenMap (w.leftAt x) = w.thenMap (w.rightAt x) :=
  Endpoint.ext ((w.colsAt x).comm x.inj)

variable (i : Endpoint X Y) (h : x.thenMap i = y)

def Endpoint.pass (w : Endpoint R W) (x : Endpoint R X) (y : Endpoint R Y)
    (i : Endpoint X Y) (h : x.thenMap i = y) : Endpoint (w.joined x) (w.joined y) :=
  ⟨carry (w.colsAt x) (w.colsAt y) i.map i.inj (fun t => congrArg (fun k => k.map t) h),
    carry_inj _ _ _ i.inj _⟩

theorem Endpoint.pass_left :
    (w.leftAt x).thenMap (w.pass x y i h) = i.thenMap (w.leftAt y) :=
  Endpoint.ext (carry_left (w.colsAt x) (w.colsAt y) i.map i.inj
    (fun t => congrArg (fun k => k.map t) h))

theorem Endpoint.pass_right :
    (w.rightAt x).thenMap (w.pass x y i h) = w.rightAt y :=
  Endpoint.ext (carry_right (w.colsAt x) (w.colsAt y) i.map i.inj
    (fun t => congrArg (fun k => k.map t) h))

theorem Endpoint.pass_square :
    i.Lifts (w.pass x y i h) (w.leftAt x) (w.leftAt y) :=
  PathSquare.product (w.colsAt x) (w.colsAt y) i.inj (fun t => congrArg (fun k => k.map t) h)

theorem Endpoint.pass_strict (p : i.Strict) : (w.pass x y i h).Strict :=
  Endpoint.lift_strict (w.pass_square x y i h) p

theorem Endpoint.join_ext {a b : Endpoint (w.joined x) H}
    (l : (w.leftAt x).thenMap a = (w.leftAt x).thenMap b)
    (r : (w.rightAt x).thenMap a = (w.rightAt x).thenMap b) : a = b :=
  Endpoint.ext (fun t => DFunLike.congr_fun (rectangle_ext (w.colsAt x) a.map b.map
    (fun u => congrArg (fun k => k.map u) l) (fun u => congrArg (fun k => k.map u) r)) t)

theorem Endpoint.pass_then (j : Endpoint Y Z) (k : y.thenMap j = z)
    (e : x.thenMap (i.thenMap j) = z) :
    (w.pass x y i h).thenMap (w.pass y z j k) = w.pass x z (i.thenMap j) e := by
  apply w.join_ext x
  · change ((w.leftAt x).thenMap (w.pass x y i h)).thenMap (w.pass y z j k) = _
    rw [pass_left,pass_left]
    exact congrArg (fun q => i.thenMap q) (w.pass_left y z j k)
  change ((w.rightAt x).thenMap (w.pass x y i h)).thenMap (w.pass y z j k) = _
  rw [pass_right,pass_right,pass_right]


theorem Endpoint.rightAt_strict (p : x.Strict) : (w.rightAt x).Strict := by
  obtain ⟨a,h,_⟩ := (w.colsAt x).toRight (Classical.choice p).property
  exact ⟨⟨a,h⟩⟩

theorem Endpoint.leftAt_strict (p : w.Strict) : (w.leftAt x).Strict := by
  obtain ⟨a,h,_⟩ := (w.colsAt x).toLeft x.inj (Classical.choice p).property
  exact ⟨⟨a,h⟩⟩

theorem Endpoint.pass_id :
    w.pass x x (Endpoint.ident X) rfl = Endpoint.ident (w.joined x) :=
  w.join_ext x (w.pass_left x x _ rfl) (w.pass_right x x _ rfl)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
