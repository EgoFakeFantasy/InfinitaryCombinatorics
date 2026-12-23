import Formalizations.UniversalNull.PetalGap

/-! The two embeddings into the inserted condition respect actual
occurrences. In particular they act identically on the addresses
of every sampler in the common support. -/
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

variable (y : Exhibit Y v A C M γ)

variable {y} (b : Petal a q y)

theorem Address.back_match {S : MarkSupport Ω} {J : Type u} {F : Routes J}
    {B : Address Ω F} (r : RouteIso G S.graph) {k : RouteMap G F}
    (pl : k.Plain) (mk : ∀ i, B.mark (k.atMark i) = (r.index i).val) :
    S.address.Matches B (r.symm.go.thenMap k) :=
  ⟨r.symm.plain.trans pl,fun i =>
    (mk _).trans (congrArg Subtype.val (r.index.apply_symm_apply i))⟩

abbrev SamplerStage.trailing (j : q ≤ w.stage) :=
  (M.active.wrap (ULift.{u} Empty)).stack (q.back δ).graph

def SamplerStage.retain := (w.order j).symm.go.thenMap
  ((q.front δ).graph.keepAfter M.active (w.trailing j))

def SamplerStage.receive (y : Exhibit Y v A C M γ) := y.iso.symm.go.thenMap
  (((w.frontMap j).stack (RouteMap.ident M.active)).thenMap
    ((q.front δ).graph.keepBefore M.active (w.trailing j)))

theorem Petal.retain : q.support.address.Matches (b.target w j) (w.retain j) := by
  apply Address.back_match (w.order j)
    ((RouteMap.plain_id _).stack (RouteMap.plain_right _ _))
  rintro (r|r) <;> rfl

theorem Petal.receive : y.w.next.support.address.Matches (b.target w j) (w.receive j y) := by
  apply Address.back_match y.iso
    (((w.front_match j).1.stack (RouteMap.plain_id _)).trans
      ((RouteMap.plain_id _).stack (RouteMap.plain_left _ _)))
  rintro (r|r) <;> rfl

def SamplerStage.incl := ((w.view j).wholeOld (w.view_good j)).out

theorem SamplerStage.retain_map :
    q.diagram.Placed (w.view j).completeInsert (w.retain j) (w.incl j) :=
  ((w.order j).lift q.diagram q.good).trans ((w.view j).place_old (w.view_good j))

variable (m : DiagramMap (z.born h) ((w.view j).along ((w.frontMap j).stack
      (RouteMap.inl (M.active.wrap (ULift.{u} Empty)) (q.back δ).graph))))

variable (e : y.code f = z.code f)

def SamplerStage.entrance :=
  z.diagram.arrival h z.good (w.frontMap j) m (w.view_good j)

def SamplerStage.copyIn :=
  (Exhibit.link e).out.thenMap (w.entrance j m)

theorem SamplerStage.receive_map :
    y.w.next.diagram.Placed (w.view j).completeInsert (w.receive j y) (w.copyIn j m e) := by
  have l : y.w.next.diagram.Placed z.diagram y.iso.symm.go (Exhibit.link e).out :=
    by
      obtain ⟨k,o⟩ := y.iso.lift y.w.next.diagram y.w.next.good
      exact ⟨k.thenMap ((Exhibit.link e).along y.iso.symm.go),
        congrArg (fun a => a.thenMap (Exhibit.link e).out) o⟩
  exact l.trans (z.diagram.arrives h z.good (w.frontMap j) m (w.view_good j))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
