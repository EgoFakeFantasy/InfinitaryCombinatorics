import Formalizations.UniversalNull.PreparationChain

/-! A density condition on incoming arrows, independent of the
representation of the indexing order. The local clauses supply an
actual earlier occurrence of the mark. -/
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
variable {J : Type u} {F : Routes J}

variable {S T U : MarkSupport Ω}

variable {p q r : Prep s Ω}

structure Incoming (p : Prep s Ω) where
  src : Prep s Ω
  arrow : PrepArrow src p

def Incoming.push (e : Incoming p) (m : PrepArrow p q) : Incoming q :=
  ⟨e.src,e.arrow.thenMap m⟩

variable {α : Type u} (c : α → Incoming p)

structure Exhausts (c : α → Incoming p) : Prop where
  top : ∀ z : p.Q, z ≠ ⊥ → ∃ i x, (c i).arrow.act.out.map x ≠ ⊥ ∧
    (c i).arrow.act.out.map x ≤ z
  y : ∀ j : p.support.nodes, ∀ z : (p.diagram.cut j).Y, z ≠ ⊥ →
    ∃ i, ∃ h : j.val ∈ (c i).src.support.nodes, ∃ x,
      ((c i).arrow.act.mark ⟨j.val,h⟩).y.map x ≠ ⊥ ∧
      ((c i).arrow.act.mark ⟨j.val,h⟩).y.map x ≤ z
  a : ∀ j : p.support.nodes, ∀ z : (p.diagram.cut j).A Unit, z ≠ ⊥ →
    ∃ i, ∃ h : j.val ∈ (c i).src.support.nodes, ∃ x,
      ((c i).arrow.act.mark ⟨j.val,h⟩).a.map x ≠ ⊥ ∧
      ((c i).arrow.act.mark ⟨j.val,h⟩).a.map x ≤ z

theorem Exhausts.pre {β : Type u} {c : α → Incoming p} (k : Exhausts c)
    (d : β → Incoming p) (f : α → β) (e : ∀ i, d (f i) = c i) : Exhausts d where
  top z n := by
    obtain ⟨i,x,h⟩ := k.top z n
    refine ⟨f i,?_⟩
    rw [e]; exact ⟨x,h⟩
  y j z n := by
    obtain ⟨i,h,x,r⟩ := k.y j z n
    refine ⟨f i,?_⟩
    rw [e]; exact ⟨h,x,r⟩
  a j z n := by
    obtain ⟨i,h,x,r⟩ := k.a j z n
    refine ⟨f i,?_⟩
    rw [e]; exact ⟨h,x,r⟩

variable {κ : Type u} [LinearOrder κ] {P : κ → Prep s Ω}
    (E : PrepChain P) (size : #κ ≤ 𝔠)

def PrepChain.incoming (t : κ) (r : Set.Iio t) : Incoming (P t) :=
  ⟨P r.val,E.step r.property.le⟩

def PrepChain.Continuous : Prop :=
  ∀ t, Middle t → Exhausts (E.incoming t)

theorem Schedule.lower_limit (B : Schedule κ I) {i : I} (r : B.atMark i)
    (h : Middle r) : Middle r.val := by
  obtain ⟨⟨t,p⟩,w⟩ := h
  refine ⟨⟨t.val,p⟩,fun j k => ?_⟩
  rcases lt_or_ge j t.val with l|l
  · exact ⟨t.val,l,p⟩
  obtain ⟨v,a,b⟩ := w ⟨j,B.mono l t.property⟩ k
  exact ⟨v.val,a,b⟩

theorem PrepChain.regular (h : E.Continuous) : (E.growing size).Regular where
  top t e k v n := by
    obtain ⟨r,x,a⟩ := (h t ⟨e,k⟩).top v n
    exact ⟨r.val,r.property,x,a⟩
  y i t e k v n := by
    have a := h t.val ((E.schedule size).lower_limit t ⟨e,k⟩)
    obtain ⟨r,u,x,m⟩ := a.y ⟨i.val,t.property⟩ v n
    exact ⟨⟨r.val,u⟩,r.property,x,m⟩
  a i t e k v n := by
    have a := h t.val ((E.schedule size).lower_limit t ⟨e,k⟩)
    obtain ⟨r,u,x,m⟩ := a.a ⟨i.val,t.property⟩ v n
    exact ⟨⟨r.val,u⟩,r.property,x,m⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
