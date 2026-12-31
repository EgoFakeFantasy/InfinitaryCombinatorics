import Formalizations.UniversalNull.PetalInsertion
import Formalizations.UniversalNull.EscapeSample

/-! A single measure code and one fixed countable part suffice for
all subsequent compact tests. The test, positive condition and
preparation extension are chosen *after* the sampler. -/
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

variable (m : DiagramMap (z.born h) ((w.view j).along ((w.frontMap j).stack
      (RouteMap.inl (M.active.wrap (ULift.{u} Empty)) (q.back δ).graph))))

variable (e : y.code f = z.code f)

def Prep.Captures (p : Prep s Ω) (B : RealFamily (Completion (Joint s Ω)))
    (v : p.Q) (ν : CantorCode p.Q) :=
  ∀ (q : Prep s Ω) (j : q ≤ p) (T : CompactTree q.Q) (r : q.Q),
    r ≠ ⊥ → (ν.up (Prep.up j).map).positive T s.b r →
    ∃ d : Prep s Ω, ∃ k : d ≤ q, ∃ x : ℕ → d.Q,
      d.Member B ((Prep.up (k.trans j)).map v) x ∧
      (Prep.up k).map r ⊓ inTree (pushTree (Prep.up k).map T) x ≠ ⊥

theorem SamplerStage.capture (room : Room Ω) (d : z.code f = t)
    {ν : CantorCode (z.diagram.later.bud h (z.good.pull Sum.inr)).Y}
    (tr : Tracks (z.diagram.later.bud h (z.good.pull Sum.inr)).frame
      (z.diagram.later.budRead h (z.good.pull Sum.inr) ∘ z.w.point) ν) :
    w.stage.Captures (RealFamily.part Y z.w.part) ((Prep.up w.extends).map v) ν := by
  intro q j T r nr pos
  obtain ⟨γ,y,b⟩ := a.petal q
  have e := b.same.trans d.symm
  obtain ⟨m,o⟩ := w.map j
  obtain ⟨l,F,S,P,U⟩ := b.tags w j m e room o
  obtain ⟨k,k',u,u'⟩ := b.extensions w j m e l F S P U
  let D := b.install w j l F S
  refine ⟨D,k,(Prep.up k').map ∘ y.w.point,?_,?_⟩
  · have z' := y.w.member.up k'
    rw [Prep.up_apply,Exhibit.link_part e] at z'
    rw [Prep.up_apply]
    exact z'
  have pp : (ν.up ((w.view j).later.atTop.map.comp (m.mark (.inr none)).arrow.y)).positive
      T s.b r := by erw [w.top j m o]; exact pos
  obtain ⟨x,n,hx,hy⟩ := z.diagram.arrival_hit h z.good (w.frontMap j) m (w.view_good j)
    z.w.point tr T r pp nr le_rfl
  erw [u,u',w.copy_bits j m e]
  exact fun he => n (bot_unique ((le_inf hx hy).trans he.le))

theorem Cohort.captures (a : Cohort Y v A C M f t δ) (room : Room Ω) :
    ∃ d : Prep s Ω, ∃ k : d ≤ p, ∃ J : Set Label.{u}, J.Countable ∧
      ∃ ν : CantorCode d.Q,
        (∀ᶠ x in residual (Point d.Q), NoAtoms ((bits s.b).map (ν.val x))) ∧
        d.Captures (RealFamily.part Y J) ((Prep.up k).map v) ν := by
  obtain ⟨β,_,_,z,l,_⟩ := a.choose p
  obtain ⟨i,h⟩ := z.first
  obtain ⟨j,u,n⟩ := z.fresh
  obtain ⟨ν,b,r,_⟩ := Diagram.Fresh.sampler h (z.good.pull Sum.inr) n
  obtain ⟨w⟩ := a.seed z h room
  exact ⟨w.stage,w.extends,z.w.part,z.w.count,ν,b,w.capture room l r⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
