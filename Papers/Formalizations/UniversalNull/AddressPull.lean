import Formalizations.UniversalNull.CountableSelection
import Formalizations.UniversalNull.Address

/-! Reindex a diagram on a prefix and a petal, and read the
escape at the corresponding abstract petal position. -/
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

theorem CutMark.New.relist {L L' : Type u} {P : CutMark s L} {o : Endpoint P.Y Q}
    {u : Q} {x : ℕ → Q} (h : P.New o u x) {f : L' → L} (onto : Function.Surjective f) :
    (P.relist f).New o u x := by
  obtain ⟨⟨z⟩,a,h',rfl⟩ := h
  refine ⟨⟨(onto z).choose⟩,a,?_,rfl⟩
  rcases h' with ⟨p,u⟩ | d
  · exact .inl ⟨p.trans (iSup_le fun i => by
      obtain ⟨t,rfl⟩ := onto i
      exact le_iSup_of_le t le_rfl),fun i => u (f i)⟩
  · exact .inr d

theorem RouteIso.pull_new (e : RouteIso G F) {i : J} {h : F.main i} {v : R} {x : ℕ → R}
    (k : (V.cut i).New (V.top i h) v x) :
    ∃ j, e.index j = i ∧ ∃ l : G.main j,
      ((V.along e.go).cut j).New ((V.along e.go).top j l) v x := by
  obtain ⟨j,rfl⟩ := e.index.surjective i
  exact ⟨j,rfl,(e.main j).mpr h,k.relist (e.surj j)⟩

def Address.join (a : Address Ω G) (b : Address Ω F)
    (h : a.support.Pair b.support S) : RouteIso (G.stack F) S.graph :=
  (a.iso.stack b.iso).trans h.iso

theorem Address.join_mark (h : a.support.Pair b.support S) (i) :
    ((a.join b h).index i).val = Sum.elim a.mark b.mark i := by cases i <;> rfl

theorem Address.join_loc (h : a.support.Pair b.support S) :
    S.loc ∘ (a.join b h).go.atMark = Sum.elim a.loc b.loc := by
  funext i; cases i <;> rfl

theorem Address.join_sound (h : a.support.Pair b.support p.support) :
    p.tags.Sound (p.diagram.along (a.join b h).go) (Sum.elim a.loc b.loc) := by
  rw [← Address.join_loc h]
  exact p.sound.along (a.join b h).go

theorem Address.index_map (h : a.support.Pair b.support p.support)
    (l : q.support.sites ⊆ a.support.sites) :
    ∃ f : RouteMap q.support.graph G, q.support.address.Matches a f ∧
      (f.thenMap (RouteMap.inl G F)).thenMap (a.join b h).go =
        MarkSupport.inclusion (l.trans h.left) := by
  let f := (MarkSupport.inclusion l).thenMap a.iso.symm.go
  have u : f.Plain :=
    (RouteMap.plain_pull a.support.graph (MarkSupport.embed l)).trans a.iso.symm.plain
  have m : q.support.address.Matches a f :=
    ⟨u,fun i => congrArg Subtype.val (a.iso.index.apply_symm_apply (MarkSupport.embed l i))⟩
  refine ⟨f,m,?_⟩
  apply ((u.trans (RouteMap.plain_left _ _)).trans (a.join b h).plain).eq
    (RouteMap.plain_pull _ _)
  exact fun i => Subtype.ext (m.2 i)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
