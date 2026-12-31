import Formalizations.UniversalNull.SupportLayout
import Formalizations.UniversalNull.Address

/-! A mark with a given layout occupies one ordinal position
together with all occurrences of its child diagram. -/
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

variable (b : Layout.{u}) (δ : Ω) {L : Type u} (e : RouteIso G b.active)

def Layout.atSite : MarkSupport Ω where
  sites := {(δ,b)}
  unique := Set.injOn_singleton _ _
  small := (mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum

def Layout.singlePoint (e : RouteIso G b.active) :
    Option I → (b.atSite δ).nodes
  | none => ⟨((δ,b),none),rfl,True.intro⟩
  | some i => ⟨((δ,b),some (e.index i).val),rfl,(e.index i).property⟩

theorem Layout.single_bij : Function.Bijective (b.singlePoint δ e) := by
  constructor
  · rintro (_|i) (_|j) h
    · rfl
    · have k : (none : Option Label.{u}) = some (e.index j).val := congrArg (fun z => z.val.2) h
      cases k
    · have k : some (e.index i).val = (none : Option Label.{u}) := congrArg (fun z => z.val.2) h
      cases k
    exact congrArg some (e.index.injective (Subtype.ext (Option.some.inj
      (congrArg (fun z => z.val.2) h))))
  rintro ⟨⟨x,i⟩,h,m⟩
  change x = (δ,b) at h
  subst x
  cases i with
  | none => exact ⟨none,rfl⟩
  | some j =>
    obtain ⟨k,w⟩ := e.index.surjective ⟨j,m⟩
    exact ⟨some k,Subtype.ext (congrArg (fun i : b.slots => ((δ,b),some i.val)) w)⟩

theorem Layout.only_seen (i j : Option Label.{u}) :
    (allMarks Ω).seen ((δ,b),i) ((δ,b),j) ↔ b.graph.seen i j :=
  ⟨fun h => h.elim And.right (fun a => ((lt_irrefl δ) a.1).elim),fun h => Or.inl ⟨rfl,h⟩⟩

theorem Layout.only_prior (i j : Option Label.{u}) :
    (allMarks Ω).prior ((δ,b),i) ((δ,b),j) ↔ b.graph.prior i j :=
  ⟨fun h => h.elim And.right (fun a => ((lt_irrefl δ) a.1).elim),fun h => Or.inl ⟨rfl,h⟩⟩

def Layout.atIso (w : L = promiseSet b.listed) :
    RouteIso (G.wrap L) (b.atSite δ).graph where
  index := Equiv.ofBijective (b.singlePoint δ e) (b.single_bij δ e)
  items := by rintro (⟨⟩|j); exact w; exact e.items j
  main := by rintro (⟨⟩|j) <;> rfl
  seen := by
    rintro (⟨⟩|i) (⟨⟩|j)
    · exact (b.only_seen δ none none).symm
    · exact (e.main j).trans (b.only_seen δ none (some (e.index j).val)).symm
    · exact (b.only_seen δ (some (e.index i).val) none).symm
    exact (e.seen i j).trans (b.only_seen δ (some (e.index i).val) (some (e.index j).val)).symm
  prior := by
    rintro (⟨⟩|i) (⟨⟩|j)
    · exact (b.only_prior δ none none).symm
    · exact (b.only_prior δ none (some (e.index j).val)).symm
    · exact (b.only_prior δ (some (e.index i).val) none).symm
    exact (e.prior i j).trans (b.only_prior δ (some (e.index i).val) (some (e.index j).val)).symm

def Layout.single (e : RouteIso G b.active) (w : L = promiseSet b.listed) :
    Address Ω (G.wrap L) := ⟨b.atSite δ,b.atIso δ e w⟩

theorem Layout.single_loc (w : L = promiseSet b.listed) (i : Option I) :
    (b.single δ e w).loc i = δ := by cases i <;> rfl

def Layout.sampler (l : b.listed = false) :
    Address Ω (b.active.wrap (ULift.{u} Empty)) :=
  b.single δ (RouteIso.refl b.active) (by rw [l]; rfl)

def Layout.noSlots : RouteIso Routes.empty.{u} Layout.listing.active :=
  letI : IsEmpty Layout.listing.{u}.slots := ⟨fun j => j.property⟩
  ⟨Equiv.equivOfIsEmpty _ _,isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim⟩

def Layout.nullSite (δ : Ω) : Address Ω (Routes.empty.wrap Label.{u}) :=
  Layout.listing.single δ Layout.noSlots rfl


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
