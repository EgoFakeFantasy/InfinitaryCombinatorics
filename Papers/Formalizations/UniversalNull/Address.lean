import Formalizations.UniversalNull.SupportSplit

/-! An address for an abstract diagram consists of its actual
support and an incidence-preserving enumeration of all occurrences. -/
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

def RouteIso.refl (G : Routes I) : RouteIso G G :=
  ⟨Equiv.refl I,fun _ => rfl,fun _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

def RouteIso.stack {L : Type u} {M : Routes L} (e : RouteIso G F) (f : RouteIso H M) :
    RouteIso (G.stack H) (F.stack M) where
  index := Equiv.sumCongr e.index f.index
  items := by rintro (i|i); exact e.items i; exact f.items i
  main := by rintro (i|i); exact e.main i; exact f.main i
  seen := by
    rintro (i|i) (j|j)
    · exact e.seen i j
    · rfl
    · exact e.main j
    exact f.seen i j
  prior := by
    rintro (i|i) (j|j)
    · exact e.prior i j
    · exact e.main i
    · rfl
    exact f.prior i j

structure Address (Ω : Type u) [LinearOrder Ω] (G : Routes I) where
  support : MarkSupport Ω
  iso : RouteIso G support.graph

def MarkSupport.address (S : MarkSupport Ω) : Address Ω S.graph := ⟨S,RouteIso.refl _⟩

variable (a : Address Ω G) (b : Address Ω F) (c : Address Ω H)

def Address.mark (i : I) : Occurrence Ω := (a.iso.index i).val
def Address.loc (i : I) : Ω := (a.mark i).1.1

theorem Address.injective : Function.Injective a.mark :=
  Subtype.val_injective.comp a.iso.index.injective

theorem Address.cover (x : Position Ω) (h : x ∈ a.support.sites) :
    ∃ i, (a.mark i).1 = x := by
  obtain ⟨i,e⟩ := a.iso.index.surjective (a.support.head ⟨x,h⟩)
  exact ⟨i,congrArg (fun z => z.val.1) e⟩

def Address.Before := a.support.Before b.support

theorem Address.lt_of_before (h : a.Before b) (i j) : a.loc i < b.loc j :=
  MarkSupport.Before.lt h _ _

theorem Address.before_of_lt (h : ∀ i j, a.loc i < b.loc j) : a.Before b := by
  intro x m y n
  obtain ⟨i,rfl⟩ := a.cover x m
  obtain ⟨j,rfl⟩ := b.cover y n
  exact h i j

def Address.stack (h : a.Before b) : Address Ω (G.stack F) :=
  ⟨MarkSupport.merge h,(a.iso.stack b.iso).trans (MarkSupport.Before.pair h).iso⟩

theorem Address.stack_mark (h : a.Before b) :
    (a.stack b h).mark = Sum.elim a.mark b.mark := by funext i; cases i <;> rfl

theorem Address.stack_loc (h : a.Before b) :
    (a.stack b h).loc = Sum.elim a.loc b.loc := by funext i; cases i <;> rfl

def Address.Matches (f : RouteMap G F) :=
  f.Plain ∧ ∀ i, b.mark (f.atMark i) = a.mark i

variable {a b c}

theorem Address.Matches.trans {f : RouteMap G F} {g : RouteMap F H}
    (p : a.Matches b f) (q : b.Matches c g) : a.Matches c (f.thenMap g) :=
  ⟨p.1.trans q.1,fun i => (q.2 _).trans (p.2 i)⟩

theorem Address.Matches.sub {f : RouteMap G F} (p : a.Matches b f) :
    a.support.sites ⊆ b.support.sites := by
  intro j h
  obtain ⟨i,rfl⟩ := a.cover j h
  rw [← p.2 i]
  exact (b.iso.index _).property.1

theorem Address.Matches.map {f : RouteMap G F} (p : a.Matches b f) :
    (a.iso.symm.go.thenMap f).thenMap b.iso.go = MarkSupport.inclusion p.sub := by
  apply ((a.iso.symm.plain.trans p.1).trans b.iso.plain).eq (RouteMap.plain_pull _ _)
  intro i
  apply Subtype.ext
  exact (p.2 (a.iso.index.symm i)).trans (congrArg Subtype.val (a.iso.index.apply_symm_apply i))

theorem Address.Matches.pull {f : RouteMap G F} (p : a.Matches b f) :
    a.iso.go.thenMap (MarkSupport.inclusion p.sub) = f.thenMap b.iso.go := by
  apply (a.iso.plain.trans (RouteMap.plain_pull b.support.graph (MarkSupport.embed p.sub))).eq (p.1.trans b.iso.plain)
  intro i
  exact Subtype.ext (p.2 i).symm


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
