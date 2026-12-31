import Formalizations.UniversalNull.SingleSite
import Formalizations.UniversalNull.OriginalTags
import Formalizations.UniversalNull.FreshTagRoom
import Formalizations.UniversalNull.LocalWitness
import Formalizations.UniversalNull.AddressInstall

/-! Appending a full list at an arbitrarily high actual ordinal
position. The list appearing in the new diagram is exactly the
transport of the prescribed list, for every entry. -/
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

theorem Address.installed_list (a : Address Ω G) (g : D.Good) (u : t.Full)
    (h : t.Sound D a.loc) (i : I) (j : G.main i) (r : G.items i) :
    let q := a.install D g t u h
    q.listed (a.iso.index i) (a.iso.go.main i j) (a.iso.go.items i r) =
      (D.cut i).atTop (D.top i j) r :=
  congrArg (fun L => (L.cut i).atTop (L.top i j) r) (a.restored D)

theorem Prep.high_list (large : 𝔠 < Order.cof Ω) (p : Prep s Ω) (β : Ω)
    (c : Label.{u} → BoundedHull p.Q) :
    ∃ q, ∃ h : q ≤ p, ∃ j : q.support.nodes, ∃ k : q.support.graph.main j,
      β < q.support.loc j ∧ ∃ e : Label.{u} ≃ q.support.graph.items j,
        ∀ i, q.listed j k (e i) = (c i).up (Prep.up h).map := by
  let A := p.support.address
  obtain ⟨δ,d,x,_⟩ := p.tags.fresh_mark large A.loc p.support.node_size β
  let N := Layout.nullSite δ
  have y : N.loc = fun _ => δ := funext (Layout.single_loc _ _ _ _)
  have l : A.Before N := A.before_of_lt N (fun i j => by rw [y]; exact x i)
  let B := A.stack N l
  let V := p.diagram.appendList c
  let g := p.diagram.append_good c p.good
  obtain ⟨z,f,w,m⟩ := p.diagram.add_list_tags p.good p.support.node_size
    (room_of_cof large) (a := A.loc) p.sound c δ
  have t : z.Sound V B.loc := by
    rw [show B.loc = _ from A.stack_loc N l,y]
    exact w
  let q := B.install V g z f t
  have k : p.diagram.Placed V (RouteMap.inl _ _) (p.diagram.appendMap c p.good).out :=
    ⟨p.diagram.appendMap c p.good,rfl⟩
  obtain ⟨h,u⟩ := Address.extension g f t (A.matched_left N l) k m
  let j : p.support.nodes ⊕ Option (ULift.{u} Empty) := Sum.inr none
  refine ⟨q,h,B.iso.index j,B.iso.go.main j True.intro,d,Equiv.cast (B.iso.items j),?_⟩
  intro i
  rw [u]
  exact B.installed_list g f t j True.intro i


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
