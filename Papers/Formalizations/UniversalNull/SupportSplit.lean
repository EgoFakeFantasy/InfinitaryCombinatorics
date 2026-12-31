import Formalizations.UniversalNull.RouteEquivalence
import Formalizations.UniversalNull.MarkSupport

/-! Splitting or joining a support at an ordinal boundary. The
spatial order of the two sets of positions determines precisely
the extra incidences in the stack of their diagrams. -/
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

def MarkSupport.Before (S T : MarkSupport Ω) :=
  ∀ i ∈ S.sites, ∀ j ∈ T.sites, i.1 < j.1

theorem MarkSupport.Before.lt (h : S.Before T) (i : S.nodes) (j : T.nodes) :
    S.loc i < T.loc j := h _ i.property.1 _ j.property.1

theorem MarkSupport.Before.ne (h : S.Before T) (i : S.nodes) (j : T.nodes) :
    i.val.1 ≠ j.val.1 := fun e => (h.lt i j).ne (congrArg Prod.fst e)

def MarkSupport.merge (h : S.Before T) : MarkSupport Ω where
  sites := S.sites ∪ T.sites
  unique := by
    rintro i (a|a) j (b|b) e
    · exact S.unique a b e
    · exact ((h i a j b).ne e).elim
    · exact ((h j b i a).ne e.symm).elim
    exact T.unique a b e
  small := small_union S.small T.small

structure MarkSupport.Pair (S T U : MarkSupport Ω) : Prop where
  sep : S.Before T
  union : U.sites = S.sites ∪ T.sites

theorem MarkSupport.Before.pair (h : S.Before T) : S.Pair T (MarkSupport.merge h) := ⟨h,rfl⟩

def MarkSupport.part (S : MarkSupport Ω) (p : Position Ω → Prop) : MarkSupport Ω where
  sites := {i ∈ S.sites | p i}
  unique := fun _ a _ b => S.unique a.1 b.1
  small := (mk_le_mk_of_subset (show {i ∈ S.sites | p i} ⊆ S.sites from fun _ h => h.1)).trans S.small

def MarkSupport.before (S : MarkSupport Ω) (β : Ω) := S.part (fun i => i.1 < β)
def MarkSupport.after (S : MarkSupport Ω) (β : Ω) := S.part (fun i => β ≤ i.1)

theorem MarkSupport.split (S : MarkSupport Ω) (β : Ω) : (S.before β).Pair (S.after β) S where
  sep _ i _ j := i.2.trans_le j.2
  union := by
    ext i
    exact ⟨fun e => (lt_or_ge i.1 β).imp (fun h => ⟨e,h⟩) (fun h => ⟨e,h⟩),
      fun h => h.elim (fun h => h.1) (fun h => h.1)⟩

variable (p : S.Pair T U)

include p in
theorem MarkSupport.Pair.left : S.sites ⊆ U.sites := p.union.symm ▸ subset_union_left
include p in
theorem MarkSupport.Pair.right : T.sites ⊆ U.sites := p.union.symm ▸ subset_union_right

def MarkSupport.Pair.enter : S.nodes ⊕ T.nodes → U.nodes :=
  Sum.elim (MarkSupport.embed p.left) (MarkSupport.embed p.right)

theorem MarkSupport.Pair.bij : Function.Bijective p.enter := by
  constructor
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun a : U.nodes => a.val) e))
    · exact (p.sep.ne i j (congrArg (fun z => z.val.1) e)).elim
    · exact (p.sep.ne j i (congrArg (fun z => z.val.1) e.symm)).elim
    exact congrArg Sum.inr (Subtype.ext (congrArg (fun a : U.nodes => a.val) e))
  intro i
  have a : i.val.1 ∈ S.sites ∪ T.sites := p.union ▸ i.property.1
  rcases a with l|r
  · exact ⟨.inl ⟨i.val,l,i.property.2⟩,rfl⟩
  exact ⟨.inr ⟨i.val,r,i.property.2⟩,rfl⟩

def MarkSupport.Pair.iso : RouteIso (S.graph.stack T.graph) U.graph where
  index := Equiv.ofBijective p.enter p.bij
  items := by rintro (i|i) <;> rfl
  main := by rintro (i|i) <;> rfl
  seen := by
    rintro (i|i) (j|j)
    · rfl
    · exact ⟨False.elim,fun h => h.elim (fun a => p.sep.ne i j a.1)
        (fun a => (p.sep.lt i j).not_gt a.1)⟩
    · exact ⟨fun k => Or.inr ⟨p.sep.lt j i,k⟩,
        fun h => h.elim (fun a => (p.sep.ne j i a.1.symm).elim) And.right⟩
    rfl
  prior := by
    rintro (i|i) (j|j)
    · rfl
    · exact ⟨fun k => Or.inr ⟨p.sep.lt i j,k⟩,
        fun h => h.elim (fun a => (p.sep.ne i j a.1).elim) And.right⟩
    · exact ⟨False.elim,fun h => h.elim (fun a => p.sep.ne j i a.1.symm)
        (fun a => (p.sep.lt j i).not_gt a.1)⟩
    rfl


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
