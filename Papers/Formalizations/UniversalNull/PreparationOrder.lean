import Formalizations.UniversalNull.MarkSupport

/-! The tag preparation preorder for strict separation. The support
contains actual ordinal positions. Extension uses the specified
inclusion on every occurrence. No choice of arrow is built into the
order, but the action on tops is independent of all choices. -/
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

structure Prep (s : CutLaw) (Ω : Type u) [LinearOrder Ω] where
  support : MarkSupport Ω
  Q : Type u
  [alg : CompleteBooleanAlgebra Q]
  diagram : Diagram s support.graph Q
  good : diagram.Good
  tags : TagBook Ω Q
  full : tags.Full
  sound : tags.Sound diagram support.loc

attribute [instance] Prep.alg

structure PrepArrow (p q : Prep s Ω) where
  sub : p.support.sites ⊆ q.support.sites
  act : DiagramMap p.diagram (q.diagram.pull (MarkSupport.embed sub))
  tags : p.tags.Maps q.tags act.out

variable {p q r : Prep s Ω}

def PrepArrow.ident (p : Prep s Ω) : PrepArrow p p :=
  ⟨Subset.rfl,DiagramMap.ident p.diagram p.good,TagBook.Maps.ident _⟩

def PrepArrow.thenMap (a : PrepArrow p q) (b : PrepArrow q r) : PrepArrow p r :=
  ⟨a.sub.trans b.sub,a.act.thenMap (b.act.pull (MarkSupport.embed a.sub)),a.tags.trans b.tags⟩

theorem PrepArrow.unique_top (a b : PrepArrow p q) : a.act.out = b.act.out :=
  a.tags.unique p.full b.tags

instance : Preorder (Prep s Ω) where
  le q p := Nonempty (PrepArrow p q)
  le_refl p := ⟨PrepArrow.ident p⟩
  le_trans _ _ _ h k :=
    ⟨(Classical.choice k).thenMap (Classical.choice h)⟩

def Prep.arrow (h : q ≤ p) : PrepArrow p q := Classical.choice h

def Prep.up (h : q ≤ p) := (Prep.arrow h).act.out

theorem Prep.sites (h : q ≤ p) : p.support.sites ⊆ q.support.sites := (Prep.arrow h).sub

theorem Prep.tags_up (h : q ≤ p) : p.tags.Maps q.tags (Prep.up h) := (Prep.arrow h).tags

theorem Prep.up_self (p : Prep s Ω) : Prep.up (le_refl p) = Endpoint.ident p.Q :=
  PrepArrow.unique_top _ (PrepArrow.ident p)

theorem Prep.up_trans (h : q ≤ p) (k : r ≤ q) :
    (Prep.up h).thenMap (Prep.up k) = Prep.up (k.trans h) :=
  PrepArrow.unique_top ((Prep.arrow h).thenMap (Prep.arrow k)) (Prep.arrow _)

theorem Prep.extends_of_placed (a : p.support.sites ⊆ q.support.sites)
    {w : Endpoint p.Q q.Q}
    (e : p.diagram.Placed q.diagram (MarkSupport.inclusion a) w)
    (t : p.tags.Maps q.tags w) : q ≤ p := by
  obtain ⟨m,rfl⟩ := e
  exact ⟨a,m,t⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
