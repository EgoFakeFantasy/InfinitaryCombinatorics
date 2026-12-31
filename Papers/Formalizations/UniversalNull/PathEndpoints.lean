import Formalizations.UniversalNull.ChargedJoins
import Formalizations.UniversalNull.CutBirth

/-! Complete inclusions used in the ordered diagrams. A path is strict
when the upper algebra carries a strictly positive quotient probability
over its lower algebra. -/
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

def Endpoint.ident (X : Type u) [CompleteBooleanAlgebra X] : Endpoint X X :=
  ⟨CompleteLatticeHom.id _,Function.injective_id⟩

def Endpoint.thenMap (a : Endpoint X Y) (b : Endpoint Y Z) : Endpoint X Z :=
  ⟨b.map.comp a.map,b.inj.comp a.inj⟩

theorem Endpoint.ext {a b : Endpoint X Y} (eq : ∀ v, a.map v = b.map v) : a = b := by
  cases a; cases b
  congr
  exact CompleteLatticeHom.ext eq

theorem Endpoint.cancel {a b : Endpoint X Y} {k : Endpoint Y Z}
    (eq : a.thenMap k = b.thenMap k) : a = b :=
  Endpoint.ext fun v => k.inj (congrArg (fun f => f.map v) eq)

def Endpoint.Strict (a : Endpoint X Y) : Prop := Nonempty (Over a.map)

theorem Endpoint.strict_id (X : Type u) [CompleteBooleanAlgebra X] :
    (Endpoint.ident X).Strict :=
  Over.of_bijective _ Function.bijective_id

theorem Endpoint.Strict.trans {a : Endpoint X Y} {b : Endpoint Y Z}
    (p : a.Strict) (q : b.Strict) : (a.thenMap b).Strict :=
  ⟨(Classical.choice p).follow (Classical.choice q)⟩

theorem Endpoint.Strict.below {a : Endpoint X Y} {b : Endpoint Y Z}
    (p : (a.thenMap b).Strict) : a.Strict :=
  ⟨Over.below (Classical.choice p) b.inj⟩

theorem Endpoint.Strict.charge {a : Endpoint X Y} (p : a.Strict) (t : Charged X) :
    Charged Y := t.extend (Classical.choice p)

abbrev Endpoint.Lifts (a : Endpoint X Y) (b : Endpoint Z W)
    (i : Endpoint X Z) (j : Endpoint Y W) :=
  PathSquare a.map b.map i.map j.map

theorem Endpoint.keep (a : Endpoint X Y) {b : Endpoint Y Z} (p : b.Strict) :
    a.Lifts (a.thenMap b) (Endpoint.ident X) b :=
  PathSquare.fixed_lower a.inj b.inj (Classical.choice p)

theorem Endpoint.self (a : Endpoint X Y) :
    a.Lifts a (Endpoint.ident _) (Endpoint.ident _) := PathSquare.ident a.inj

theorem Endpoint.lift_strict {a : Endpoint X Y} {b : Endpoint Z W}
    {i : Endpoint X Z} {j : Endpoint Y W} (p : a.Lifts b i j) (q : a.Strict) : b.Strict :=
  p.over (Classical.choice q)

def Endpoint.Through (a : Endpoint X Z) (b : Endpoint Y Z) :=
  ∀ x, a.map x ∈ range b.map

def Endpoint.factor (a : Endpoint X Z) (b : Endpoint Y Z) (h : a.Through b) : Endpoint X Y :=
  ⟨factorColumn _ _ b.inj h,factor_inj _ _ b.inj h a.inj⟩

theorem Endpoint.factor_eq (a : Endpoint X Z) (b : Endpoint Y Z) (h : a.Through b) :
    (a.factor b h).thenMap b = a :=
  Endpoint.ext (factor_comm _ _ b.inj h)

theorem Endpoint.through_iff (a : Endpoint X Z) (b : Endpoint Y Z) :
    a.Through b ↔ ∃ k : Endpoint X Y, k.thenMap b = a :=
  ⟨fun h => ⟨_,a.factor_eq b h⟩,fun ⟨k,h⟩ x => ⟨k.map x,congrArg (fun f => f.map x) h⟩⟩

theorem Endpoint.Through.trans {a : Endpoint X Z} {b : Endpoint Y Z} {c : Endpoint R Z}
    (p : a.Through b) (q : b.Through c) : a.Through c := by
  intro x
  obtain ⟨y,e⟩ := p x
  rw [← e]
  exact q y

variable {s : CutLaw} {L : Type u} {P Q : CutMark s L}

def CutMark.low (P : CutMark s L) : Endpoint P.X P.Y := ⟨P.lower,P.inj⟩

def CutMark.turn (P : CutMark s L) : Endpoint P.Y (P.A Unit) :=
  ⟨P.frame.ground Unit,P.frame.ground_inj Unit⟩

theorem CutMark.turn_strict (P : CutMark s L) : P.turn.Strict :=
  ⟨P.data.groundProb Unit⟩

def CutMap.x (m : CutMap P Q) : Endpoint P.X Q.X := ⟨m.base,m.inj⟩
def CutMap.y (m : CutMap P Q) : Endpoint P.Y Q.Y := ⟨m.arrow.y,m.arrow.base_inj⟩
def CutMap.a (m : CutMap P Q) : Endpoint (P.A Unit) (Q.A Unit) :=
  ⟨m.arrow.pos Unit,m.arrow.pos_inj Unit⟩

theorem CutMap.lower (m : CutMap P Q) : P.low.thenMap m.y = m.x.thenMap Q.low :=
  Endpoint.ext m.comm

theorem CutMap.turn (m : CutMap P Q) : P.turn.thenMap m.a = m.y.thenMap Q.turn :=
  Endpoint.ext (m.arrow.ground Unit)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
