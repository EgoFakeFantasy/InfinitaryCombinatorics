import Formalizations.UniversalNull.SamplerStage

/-! Split any subsequent condition at the selected site. Uniqueness
of the layout at a position identifies exactly the original sampler,
including all its internal marks. -/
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

variable [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω]

variable {κ : Cardinal.{u}} (c : WideOrder Ω κ)

variable {p q : Prep s Ω} {β γ : Ω}

variable {Y : Label.{u} → RealFamily (Completion (Joint s Ω))} {v : p.Q}
    {L M : Layout.{u}} {A : Address Ω L.active} {C : Set Ω} {α : Ω}

variable {f : Label.{u} → Ω} {t : WitnessTable s L M} {δ : Ω}

variable (a : Cohort Y v A C M f t δ)
    (z : Exhibit Y v A C M β) {i : M.slots} (h : M.active.First i)

variable {a z h} (w : SamplerStage a z h) (j : q ≤ w.stage)

abbrev Prep.front (q : Prep s Ω) (δ : Ω) := q.support.before δ
abbrev Prep.back (q : Prep s Ω) (δ : Ω) := q.support.part (fun i => δ < i.1)

include j in
theorem SamplerStage.present : (δ,M) ∈ q.support.sites :=
  Prep.sites j (Or.inr (show (δ,M) ∈ (M.atSite δ).sites from rfl))

include j in
theorem SamplerStage.prefix_sub : A.support.sites ⊆ (q.front δ).sites := by
  intro x l
  exact ⟨Prep.sites j (Or.inl l),a.before _ l (δ,M) rfl⟩

include j in
theorem SamplerStage.remainder :
    (M.atSite δ).Pair (q.back δ) (q.support.after δ) := by
  constructor
  · rintro x (rfl : x = (δ,M)) y b
    exact b.2
  ext x
  constructor
  · rintro ⟨l,e⟩
    rcases e.eq_or_lt with e|e
    · exact Or.inl (q.support.unique l (w.present j) e.symm)
    exact Or.inr ⟨l,e⟩
  rintro ((rfl : x = (δ,M))|l)
  · exact ⟨w.present j,le_rfl⟩
  exact ⟨l.1,l.2.le⟩

def SamplerStage.side :
    Address Ω ((M.active.wrap (ULift.{u} Empty)).stack (q.back δ).graph) :=
  ⟨q.support.after δ,(M.sampler δ a.unlisted).join (q.back δ).address (w.remainder j)⟩

def SamplerStage.order :=
  (q.front δ).address.join (w.side j) (q.support.split δ)

def SamplerStage.view := q.diagram.along (w.order j).go

theorem SamplerStage.view_good : (w.view j).Good := q.good.along _

theorem SamplerStage.view_sound : q.tags.Sound (w.view j)
    (Sum.elim (q.front δ).loc (w.side j).loc) :=
  Address.join_sound (a := (q.front δ).address) (b := w.side j) (q.support.split δ)

theorem SamplerStage.side_loc : (w.side j).loc (.inl none) = δ := rfl

def SamplerStage.frontMap :=
  A.iso.go.thenMap (MarkSupport.inclusion (w.prefix_sub j))

theorem SamplerStage.front_match : A.Matches (q.front δ).address (w.frontMap j) :=
  ⟨A.iso.plain.trans (RouteMap.plain_pull _ _),fun _ => rfl⟩

theorem SamplerStage.factor :
    ((w.frontMap j).stack (RouteMap.inl (M.active.wrap (ULift.{u} Empty))
      (q.back δ).graph)).thenMap (w.order j).go =
        a.site.iso.go.thenMap (MarkSupport.inclusion (Prep.sites j)) := by
  apply (((w.front_match j).1.stack (RouteMap.plain_left _ _)).trans (w.order j).plain).eq
    (a.site.iso.plain.trans (RouteMap.plain_pull _ _))
  rintro (k|k) <;> exact Subtype.ext rfl

theorem SamplerStage.map :
    ∃ m : DiagramMap (z.born h) ((w.view j).along ((w.frontMap j).stack
      (RouteMap.inl (M.active.wrap (ULift.{u} Empty)) (q.back δ).graph))),
      m.out = Prep.up j := by
  have b := w.inherited j
  rw [← w.factor j] at b
  exact b

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
