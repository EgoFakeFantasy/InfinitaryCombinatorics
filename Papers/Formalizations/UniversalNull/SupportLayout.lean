import Formalizations.UniversalNull.AddressInstall

/-! Every small support has a presentation by a single layout.
Both the labelled and empty promise types are retained. This same
presentation will be the child of the installed sampler. -/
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

abbrev Layout.active (b : Layout.{u}) : Routes b.slots := b.inner.pull Subtype.val

open Classical in
def Layout.pack (A : Set Label.{u}) (G : Routes A) (p : A → Bool) : Layout.{u} where
  listed := false
  slots := A
  promised i := if e : i ∈ A then p ⟨i,e⟩ else false
  main i := ∀ e : i ∈ A, G.main ⟨i,e⟩
  seen i j := ∀ (h : i ∈ A) (k : j ∈ A), G.seen ⟨i,h⟩ ⟨j,k⟩
  prior i j := ∀ (h : i ∈ A) (k : j ∈ A), G.prior ⟨i,h⟩ ⟨j,k⟩
  self i h _ := G.self ⟨i,h⟩
  past z h k := G.past (z k h)

open Classical in
def Layout.identify (A : Set Label.{u}) (e : A ≃ I) (G : Routes I) (p : I → Bool)
    (h : ∀ i, G.items i = promiseSet (p i)) :
    RouteIso (Layout.pack A (G.pull e) (p ∘ e)).active G where
  index := e
  items i := by
    rw [h]
    change promiseSet (if u : i.val ∈ A then p (e ⟨i.val,u⟩) else false) = _
    exact congrArg promiseSet (dif_pos (show i.val ∈ A from i.property))
  main i := ⟨fun h => h i.property,fun h _ => h⟩
  seen i j := ⟨fun h => h i.property j.property,fun h _ _ => h⟩
  prior i j := ⟨fun h => h i.property j.property,fun h _ _ => h⟩

def MarkSupport.flag (S : MarkSupport Ω) (i : S.nodes) :=
  match i.val.2 with
  | none => i.val.1.2.listed
  | some k => i.val.1.2.promised k

theorem MarkSupport.promise (S : MarkSupport Ω) (i : S.nodes) :
    S.graph.items i = promiseSet (S.flag i) := by
  obtain ⟨⟨j,k⟩,_⟩ := i
  cases k <;> rfl

theorem MarkSupport.layout (S : MarkSupport Ω) :
    ∃ b : Layout.{u}, b.listed = false ∧ Nonempty (RouteIso b.active S.graph) := by
  let f : S.nodes ↪ Label.{u} :=
    Classical.choice (show #S.nodes ≤ #Label.{u} from S.node_size.trans_eq label_size.symm)
  let e := (Equiv.ofInjective f f.injective).symm
  exact ⟨Layout.pack (range f) (S.graph.pull e) (S.flag ∘ e),rfl,
    ⟨Layout.identify (range f) e S.graph S.flag S.promise⟩⟩

theorem Layout.slot_size (b : Layout.{u}) : #b.slots ≤ 𝔠 :=
  (mk_set_le b.slots).trans_eq label_size


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
