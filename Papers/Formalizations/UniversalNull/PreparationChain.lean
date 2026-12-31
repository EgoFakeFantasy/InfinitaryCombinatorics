import Formalizations.UniversalNull.GrowingDiagram
import Formalizations.UniversalNull.PreparationOrder

/-! Chains in the preparation use actual compatible arrows. The
absolute and the local continuity clauses are expressed by density
at genuine limit stages. -/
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

variable {κ : Type u} [LinearOrder κ] {P : κ → Prep s Ω}

theorem PrepArrow.ext (a b : PrepArrow p q) (h : a.act = b.act) : a = b := by
  cases a; cases b
  congr

theorem PrepArrow.assoc {t : Prep s Ω} (a : PrepArrow p q) (b : PrepArrow q r)
    (c : PrepArrow r t) : (a.thenMap b).thenMap c = a.thenMap (b.thenMap c) := rfl

theorem PrepArrow.left_id (a : PrepArrow p q) : (PrepArrow.ident p).thenMap a = a := rfl
theorem PrepArrow.right_id (a : PrepArrow p q) : a.thenMap (PrepArrow.ident q) = a := rfl

structure PrepChain (P : κ → Prep s Ω) where
  step : ∀ {r t}, r ≤ t → PrepArrow (P r) (P t)
  self : ∀ r, step (le_refl r) = PrepArrow.ident _
  comp : ∀ {r t v} (h : r ≤ t) (k : t ≤ v),
    (step h).thenMap (step k) = step (h.trans k)

def Middle (t : κ) : Prop :=
  (∃ r, r < t) ∧ ∀ j, j < t → ∃ k, j < k ∧ k < t

variable (E : PrepChain P) (size : #κ ≤ 𝔠)

def PrepChain.union : MarkSupport Ω where
  sites := ⋃ t, (P t).support.sites
  unique := by
    intro i a j b e
    obtain ⟨r,x⟩ := mem_iUnion.mp a
    obtain ⟨t,y⟩ := mem_iUnion.mp b
    obtain ⟨v,h,k⟩ := exists_ge_ge r t
    exact (P v).support.unique ((E.step h).sub x) ((E.step k).sub y) e
  small := small_iUnion size (fun i => (P i).support.small)

theorem PrepChain.sub (t) : (P t).support.sites ⊆ (E.union size).sites :=
  subset_iUnion (fun r => (P r).support.sites) t

def PrepChain.schedule : Schedule κ (E.union size).nodes where
  active t := {i | i.val ∈ (P t).support.nodes}
  mono _ _ h _ p := MarkSupport.sub (E.step h).sub p
  covers i := by
    obtain ⟨t,p⟩ := mem_iUnion.mp i.property.1
    exact ⟨t,p,i.property.2⟩

def PrepChain.back (r : κ) : (E.schedule size).active r → (P r).support.nodes :=
  fun i => ⟨i.val.val,i.property⟩

def PrepChain.place (r : κ) : (P r).support.nodes → (E.schedule size).active r :=
  fun i => ⟨⟨i.val,MarkSupport.sub (E.sub size r) i.property⟩,i.property⟩

def PrepChain.stage (r : κ) :
    Diagram s ((E.union size).graph.pull ((E.schedule size).atStage r)) (P r).Q :=
  (P r).diagram.pull (E.back size r)

def PrepChain.growing : Growing (E.stage size) where
  good r := (P r).good.pull (E.back size r)
  step {r t} h := (E.step h).act.pull (E.back size r)
  self r := congrArg (fun m : PrepArrow (P r) (P r) =>
    show DiagramMap (E.stage size r) (E.stage size r) from m.act.pull (E.back size r)) (E.self r)
  comp {r t v} h k := congrArg (fun m : PrepArrow (P r) (P v) =>
    show DiagramMap (E.stage size r) ((E.stage size v).pull ((E.schedule size).later (h.trans k))) from
      m.act.pull (E.back size r)) (E.comp h k)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
