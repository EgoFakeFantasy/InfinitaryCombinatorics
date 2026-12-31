import Formalizations.UniversalNull.Address
import Formalizations.UniversalNull.PreparationOrder

/-! Attach actual positions to an abstract diagram. A placement
with matching positions and tags yields a genuine strengthening
with exactly the stated top embedding. -/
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

variable {K : Type u} {H : Routes K}

variable {p q r : Prep s Ω} {a : Address Ω G} {b : Address Ω F}
    {V : Diagram s F R} {e : RouteMap G F} {t : TagBook Ω Q} {z : TagBook Ω R}

theorem Address.sound (a : Address Ω G) (h : t.Sound D a.loc) :
    t.Sound (D.along a.iso.symm.go) a.support.loc := by
  have e : a.loc ∘ a.iso.symm.go.atMark = a.support.loc := by
    funext i
    exact congrArg a.support.loc (a.iso.index.apply_symm_apply i)
  exact e ▸ h.along a.iso.symm.go

def Address.install (a : Address Ω G) (D : Diagram s G Q) (g : D.Good)
    (t : TagBook Ω Q) (u : t.Full) (h : t.Sound D a.loc) : Prep s Ω :=
  ⟨a.support,Q,D.along a.iso.symm.go,g.along _,t,u,a.sound h⟩

theorem Address.restored (a : Address Ω G) (D : Diagram s G Q) :
    (D.along a.iso.symm.go).along a.iso.go = D := by
  change D.along (a.iso.go.thenMap a.iso.symm.go) = D
  rw [a.iso.cancel]
  rfl

theorem Address.into (a : Address Ω G) (g : D.Good) (u : t.Full) (h : t.Sound D a.loc) :
    D.Placed (a.install D g t u h).diagram a.iso.go (Endpoint.ident Q) :=
  Diagram.Placed.equal g _ (a.restored D).symm

theorem Prep.proper {w : Endpoint p.Q q.Q} (m : p.support.sites ⊆ q.support.sites)
    (k : p.diagram.Placed q.diagram (MarkSupport.inclusion m) w) (l : p.tags.Maps q.tags w) :
    ∃ h : q ≤ p, Prep.up h = w := by
  obtain ⟨f,rfl⟩ := k
  let d : PrepArrow p q := ⟨m,f,l⟩
  exact ⟨⟨d⟩,PrepArrow.unique_top _ d⟩

theorem Address.extension (g : D.Good) (u : t.Full) (h : t.Sound D a.loc)
    {f : RouteMap p.support.graph G} {w : Endpoint p.Q Q}
    (k : p.support.address.Matches a f) (l : p.diagram.Placed D f w)
    (r : p.tags.Maps t w) :
    ∃ d : a.install D g t u h ≤ p, (Prep.up d).map = w.map := by
  let q := a.install D g t u h
  have j : p.diagram.Placed q.diagram (MarkSupport.inclusion k.sub) w := by
    have x := l.trans (a.into g u h)
    have y : f.thenMap a.iso.go = MarkSupport.inclusion k.sub :=
      (k.1.trans a.iso.plain).eq (RouteMap.plain_pull _ _) (fun i => Subtype.ext (k.2 i))
    exact Eq.mp (congrArg (fun f' => p.diagram.Placed (D.along a.iso.symm.go) f' w) y) x
  obtain ⟨d,eq⟩ := Prep.proper (q := q) k.sub j r
  exact ⟨d,congrArg Endpoint.map eq⟩

theorem Address.unpack {f : RouteMap p.support.graph G} {w : Endpoint p.Q Q}
    (k : p.support.address.Matches a f) (l : p.diagram.Placed D f w)
    (g : D.Good) (u : t.Full) (h : t.Sound D a.loc)
    (r : p.tags.Maps t w) :
    a.install D g t u h ≤ p := (Address.extension g u h k l r).choose

theorem Address.inherited (a : Address Ω G) (g : D.Good) (u : t.Full)
    (h : t.Sound D a.loc) (j : q ≤ a.install D g t u h) :
    D.Placed q.diagram (a.iso.go.thenMap (MarkSupport.inclusion (Prep.sites j))) (Prep.up j) :=
  (a.into g u h).trans ⟨(Prep.arrow j).act,rfl⟩

theorem Address.matched_left (a : Address Ω G) (b : Address Ω F) (h : a.Before b) :
    a.Matches (a.stack b h) (RouteMap.inl G F) :=
  ⟨RouteMap.plain_left _ _,fun _ => rfl⟩

theorem Address.matched_right (a : Address Ω G) (b : Address Ω F) (h : a.Before b) :
    b.Matches (a.stack b h) (RouteMap.inr G F) :=
  ⟨RouteMap.plain_right _ _,fun _ => rfl⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
