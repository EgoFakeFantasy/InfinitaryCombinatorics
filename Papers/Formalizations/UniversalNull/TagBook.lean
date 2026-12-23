import Formalizations.UniversalNull.ArrivalAgreement

/-! Tag values name elements of the top. They may be repeated.
A surjective book makes the induced complete embedding unique
even though the auxiliary diagram maps need not be unique. -/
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

variable {Ω : Type u} [LinearOrder Ω]

structure TagBook (Ω Q : Type u) where
  dom : Set Ω
  val : Ω → Q
  small : #dom ≤ 𝔠

def TagBook.Full (b : TagBook Ω Q) := ∀ x, ∃ i ∈ b.dom, b.val i = x

def TagBook.Sound (b : TagBook Ω Q) (D : Diagram s G Q) (a : I → Ω) :=
  ∀ t ∈ b.dom, ∀ i : I, ∀ p : G.main i, t < a i → b.val t ∈ D.Low i p

def TagBook.Maps (b : TagBook Ω Q) (c : TagBook Ω Q') (w : Endpoint Q Q') :=
  ∀ i ∈ b.dom, i ∈ c.dom ∧ c.val i = w.map (b.val i)

def TagBook.up (b : TagBook Ω Q) (w : Endpoint Q Q') : TagBook Ω Q' :=
  ⟨b.dom,w.map ∘ b.val,b.small⟩

variable {b : TagBook Ω Q} {c : TagBook Ω Q'} {d : TagBook Ω Q''}
    {w : Endpoint Q Q'} {v : Endpoint Q' Q''}

theorem TagBook.Maps.ident (b : TagBook Ω Q) : b.Maps b (Endpoint.ident _) :=
  fun _ h => ⟨h,rfl⟩

theorem TagBook.Maps.up (b : TagBook Ω Q) (w : Endpoint Q Q') : b.Maps (b.up w) w :=
  fun _ h => ⟨h,rfl⟩

theorem TagBook.Maps.trans (a : b.Maps c w) (k : c.Maps d v) :
    b.Maps d (w.thenMap v) := by
  intro i h
  obtain ⟨m,q⟩ := a i h
  obtain ⟨n,r⟩ := k i m
  exact ⟨n,r.trans (congrArg v.map q)⟩

theorem TagBook.Maps.unique (h : b.Full) (a : b.Maps c w)
    {u : Endpoint Q Q'} (k : b.Maps c u) : w = u := by
  apply Endpoint.ext
  intro x
  obtain ⟨i,p,rfl⟩ := h x
  exact (a i p).2.symm.trans (k i p).2

theorem TagBook.Sound.up (a : I → Ω) (h : b.Sound D a)
    (m : DiagramMap D D') : (b.up m.out).Sound D' a :=
  fun t k i p l =>
    Diagram.Placed.low (e := RouteMap.ident G) (D := D) (V' := D') ⟨m,rfl⟩
      i p (h t k i p l)

theorem TagBook.Sound.along {J : Type u} {F : Routes J} {a : I → Ω}
    (h : b.Sound D a) (e : RouteMap F G) : b.Sound (D.along e) (a ∘ e.atMark) :=
  fun t k i p l => h t k _ (e.main i p) l

theorem TagBook.Sound.factor {a : I → Ω} (h : b.Sound D a) (p : b.Full) (i : I)
    (m : G.main i) (t : ∀ j ∈ b.dom, j < a i) : (Endpoint.ident Q).Through (D.below i m) := by
  intro x
  obtain ⟨j,k,rfl⟩ := p x
  exact h j k i m (t j k)

theorem TagBook.Maps.through {a : I → Ω} (h : c.Sound D' a) (p : b.Full)
    (r : b.Maps c w) (i : I) (m : G.main i) (t : ∀ j ∈ b.dom, j < a i) :
    w.Through (D'.below i m) := by
  intro x
  obtain ⟨j,k,rfl⟩ := p x
  rw [← (r j k).2]
  exact h j (r j k).1 i m (t j k)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
