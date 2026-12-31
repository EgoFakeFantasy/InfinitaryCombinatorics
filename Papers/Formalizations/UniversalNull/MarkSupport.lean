import Formalizations.UniversalNull.MarkLayout
import Formalizations.UniversalNull.BirthTags

/-! A small set of ordinal positions, each carrying one immutable
layout. Restriction of the global routes to the active occurrences
makes all later inclusions literal inclusions. -/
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

structure MarkSupport (Ω : Type u) where
  sites : Set (Position Ω)
  unique : Set.InjOn Prod.fst sites
  small : #sites ≤ 𝔠

def MarkSupport.nodes (S : MarkSupport Ω) : Set (Occurrence Ω) :=
  {i | i.1 ∈ S.sites ∧ i.1.2.includes i.2}

abbrev MarkSupport.graph (S : MarkSupport Ω) :=
  (allMarks Ω).pull (fun i : S.nodes => i.val)

def MarkSupport.loc (S : MarkSupport Ω) (i : S.nodes) := i.val.1.1

variable {S T U : MarkSupport Ω}

theorem MarkSupport.node_size (S : MarkSupport Ω) : #S.nodes ≤ 𝔠 := by
  let f : S.nodes → S.sites × Option Label.{u} :=
    fun i => (⟨i.val.1,i.property.1⟩,i.val.2)
  have u : Function.Injective f := fun _ _ e =>
    Subtype.ext (Prod.ext (congrArg (fun t => t.1.val) e) (congrArg (fun t : S.sites × Option Label.{u} => t.2) e))
  exact (mk_le_of_injective u).trans (size_prod S.small (small_option label_size.le))

theorem MarkSupport.sub {S T : MarkSupport Ω} (h : S.sites ⊆ T.sites) : S.nodes ⊆ T.nodes :=
  fun _ m => ⟨h m.1,m.2⟩

def MarkSupport.embed (h : S.sites ⊆ T.sites) : S.nodes → T.nodes :=
  fun i => ⟨i.val,MarkSupport.sub h i.property⟩

def MarkSupport.inclusion (h : S.sites ⊆ T.sites) : RouteMap S.graph T.graph :=
  T.graph.restriction (MarkSupport.embed h)

def MarkSupport.head (S : MarkSupport Ω) (i : S.sites) : S.nodes :=
  ⟨(i.val,none),i.property,True.intro⟩

theorem MarkSupport.main (S : MarkSupport Ω) (i : S.sites) : S.graph.main (S.head i) :=
  True.intro

theorem MarkSupport.heads (S : MarkSupport Ω) (i : S.nodes) (h : S.graph.main i) :
    ∃ j : S.sites, i = S.head j := by
  obtain ⟨⟨j,x⟩,k,l⟩ := i
  cases x with
  | none => exact ⟨⟨j,k⟩,rfl⟩
  | some i => exact False.elim h

theorem MarkSupport.first (S : MarkSupport Ω) (i : S.sites)
    (least : ∀ j ∈ S.sites, i.val.1 ≤ j.1) : S.graph.First (S.head i) where
  main := True.intro
  least := by
    rintro ⟨⟨j,x⟩,k,l⟩ e
    rcases (least j k).eq_or_lt with q|q
    · have a : i.val = j := S.unique i.property k q
      subst j
      cases x with
      | none => exact False.elim (e rfl)
      | some t => exact Or.inl ⟨rfl,True.intro⟩
    exact Or.inr ⟨q,True.intro⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
