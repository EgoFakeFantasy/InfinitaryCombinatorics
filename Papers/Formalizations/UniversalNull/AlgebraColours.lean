import Formalizations.UniversalNull.CountableSelection

/-! Code a small Boolean algebra by a labelled order. Only the
carriers, operations and distinguished values are encoded. Equality
of codes supplies actual order isomorphisms, without counting Lean
types as if they formed a small type. -/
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

open MeasurableSpace Synchronous
variable {Z : Type u} [CompleteBooleanAlgebra Z]

abbrev Ink (Q : Type u) := Q ↪ Label.{u}

def Ink.make (h : #Q ≤ 𝔠) : Ink Q := Classical.choice (show #Q ≤ #Label.{u} by
  rw [label_size]; exact h)

def Ink.order (u : Ink Q) : Set (Label.{u} × Label.{u}) :=
  {v | ∃ a b : Q, u a = v.1 ∧ u b = v.2 ∧ a ≤ b}

def Ink.graph (u : Ink Q) (v : Ink R) (f : Q → R) : Set (Label.{u} × Label.{u}) :=
  {p | ∃ x, u x = p.1 ∧ v (f x) = p.2}

variable {u : Ink Q} {v : Ink R}

theorem Ink.read_order (u : Ink Q) (a b : Q) : (u a,u b) ∈ Ink.order u ↔ a ≤ b := by
  refine ⟨?_,fun h => ⟨a,b,rfl,rfl,h⟩⟩
  rintro ⟨x,y,e,k,l⟩
  exact (u.injective e) ▸ (u.injective k) ▸ l

theorem Ink.find (h : Ink.order u = Ink.order v) (x : Q) :
    ∃ y : R, v y = u x := by
  have m := (Ink.read_order u x x).mpr le_rfl
  rw [h] at m
  obtain ⟨a,_,l,_⟩ := m
  exact ⟨a,l⟩

def Ink.iso (h : Ink.order u = Ink.order v) : Q ≃o R where
  toFun x := (Ink.find h x).choose
  invFun y := (Ink.find h.symm y).choose
  left_inv x := u.injective ((Ink.find h.symm _).choose_spec.trans (Ink.find h x).choose_spec)
  right_inv y := v.injective ((Ink.find h _).choose_spec.trans (Ink.find h.symm y).choose_spec)
  map_rel_iff' := by
    intro a b
    change (Ink.find h a).choose ≤ (Ink.find h b).choose ↔ a ≤ b
    rw [← Ink.read_order v,← Ink.read_order u a b,h,
      (Ink.find h a).choose_spec,(Ink.find h b).choose_spec]

def Ink.step (h : Ink.order u = Ink.order v) : Endpoint Q R :=
  ⟨asComplete (Ink.iso h),(Ink.iso h).injective⟩

theorem Ink.onto (h : Ink.order u = Ink.order v) : Function.Surjective (Ink.step h).map :=
  (Ink.iso h).surjective

def Ink.Agrees (u : Ink Q) (v : Ink R) (f : Q → R) := ∀ x, v (f x) = u x

theorem Ink.same (h : Ink.order u = Ink.order v) : Ink.Agrees u v (Ink.step h).map :=
  fun x => (Ink.find h x).choose_spec

theorem Ink.square {u' : Ink Q'} {v' : Ink W} {f : Q → Q'} {g : R → W}
    {i : Q → R} {j : Q' → W} (a : Ink.Agrees u v i) (b : Ink.Agrees u' v' j)
    (h : Ink.graph u u' f = Ink.graph v v' g) (x : Q) : j (f x) = g (i x) := by
  have p : (u x,u' (f x)) ∈ Ink.graph u u' f := ⟨x,rfl,rfl⟩
  rw [h] at p
  obtain ⟨y,l,k⟩ := p
  have e : y = i x := v.injective (l.trans (a x).symm)
  subst y
  exact v'.injective ((b _).trans k.symm)

theorem Ink.value {i : Q → R} (a : Ink.Agrees u v i) {x : Q} {y : R}
    (e : u x = v y) : i x = y := v.injective ((a x).trans e)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
