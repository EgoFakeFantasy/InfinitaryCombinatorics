import Formalizations.UniversalNull.ExhibitLink

/-! The sampler is installed as a condition of the same preparation.
The old condition embeds into it, with all tags in the common
domain agreeing with the retained initial segment. -/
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

theorem Layout.sampler_loc (l : M.listed = false) :
    (M.sampler δ l).loc = fun _ => δ := by funext j; cases j <;> rfl

theorem Cohort.before : A.Before (M.sampler δ a.unlisted) := by
  obtain ⟨γ,u,_,y,_,_⟩ := a.choose p
  apply Address.before_of_lt
  intro j k
  rw [Layout.sampler_loc]
  exact (y.low j).trans u

def Cohort.site := A.stack (M.sampler δ a.unlisted) a.before

theorem Cohort.site_loc : a.site.loc = Sum.elim A.loc (fun _ => δ) := by
  rw [Cohort.site,Address.stack_loc,Layout.sampler_loc]

abbrev Exhibit.born := z.diagram.birth h z.good

structure SamplerStage (a : Cohort Y v A C M f t δ) (z : Exhibit Y v A C M β)
    {i : M.slots} (h : M.active.First i) where
  tag : TagBook Ω (z.diagram.later.bud h (z.good.pull Sum.inr)).Y
  full : tag.Full
  sound : tag.Sound (z.born h) a.site.loc
  shared : ∀ j ∈ C, j ∈ tag.dom ∧ ∃ u, z.w.next.tags.val j =
    (z.diagram.later.firstBase h).start.map u ∧ tag.val j = (z.diagram.commonBirth h z.good).map u
  below : a.site.install (z.born h) (z.diagram.birth_good h z.good) tag full sound ≤ p

variable {a z h}

def SamplerStage.stage (w : SamplerStage a z h) : Prep s Ω :=
  a.site.install (z.born h) (z.diagram.birth_good h z.good) w.tag w.full w.sound

variable (a z h)

theorem Cohort.seed (room : Room Ω) : Nonempty (SamplerStage a z h) := by
  obtain ⟨d,u,l,k,r,m,n,b⟩ := z.root_birth a h room
  have e : d.Sound (z.born h) a.site.loc := a.site_loc.symm ▸ l
  have x := m.trans (A.matched_left _ a.before)
  exact ⟨⟨d,u,e,k,Address.unpack x ⟨n,rfl⟩ (z.diagram.birth_good h z.good) u e b⟩⟩

variable {a z h} (w : SamplerStage a z h)

theorem SamplerStage.extends : w.stage ≤ p := w.below

theorem SamplerStage.inherited (j : q ≤ w.stage) :
    (z.born h).Placed q.diagram (a.site.iso.go.thenMap (MarkSupport.inclusion (Prep.sites j)))
      (Prep.up j) :=
  a.site.inherited (z.diagram.birth_good h z.good) w.full w.sound j

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
