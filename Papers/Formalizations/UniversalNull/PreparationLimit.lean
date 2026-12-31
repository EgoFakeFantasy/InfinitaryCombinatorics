import Formalizations.UniversalNull.PreparationDensity
import Formalizations.UniversalNull.GrowingCompatible
import Formalizations.UniversalNull.GrowingDensity
import Formalizations.UniversalNull.TagLimit

/-! Actual upper cones of coherent continuous histories in the
preparation preorder, with the density clauses for continuing the
construction through further limits. -/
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
    (E : PrepChain P) (size : #κ ≤ 𝔠)

variable [WellFoundedLT κ] (d : E.Continuous)

theorem PrepChain.coherent_tags : (E.growing size).Tags (fun r => (P r).tags) :=
  fun h => (E.step h).tags

theorem PrepChain.final_book (o : κ) (room : Room Ω) :
    ∃ b : TagBook Ω (E.growing size).tops.limit, b.Full ∧
      b.Sound (E.growing size).limit (E.union size).loc ∧
      ∀ r, (P r).tags.Maps b ((E.growing size).into (E.regular size d) r).out :=
  (E.growing size).tag_supply (E.union size).loc (E.coherent_tags size) size
    (fun r => (P r).sound.along
      ((P r).support.graph.restriction (E.back size r)))
    room (E.union size).node_size o (E.regular size d)

structure PrepCone (E : PrepChain P) where
  point : Prep s Ω
  into : ∀ r, PrepArrow (P r) point
  comm : ∀ {r t} (h : r ≤ t), (E.step h).thenMap (into t) = into r
  dense : Exhausts (fun i => ⟨P i,into i⟩ : κ → Incoming point)

include d size in
theorem PrepChain.cone (o : κ) (room : Room Ω) : Nonempty (PrepCone E) := by
  let A := E.growing size
  let k := E.regular size d
  obtain ⟨b,f,sound,y⟩ := E.final_book size d o room
  let p : Prep s Ω :=
    ⟨E.union size,A.tops.limit,A.limit,A.good_limit k o size,b,f,sound⟩
  let u (r : κ) : PrepArrow (P r) p :=
    ⟨E.sub size r,(A.into k r).pull (E.place size r),y r⟩
  refine ⟨⟨p,u,?_,?_⟩⟩
  · intro r t h
    apply PrepArrow.ext
    exact congrArg (fun m => m.pull (E.place size r)) (A.into_step k h)
  constructor
  · exact A.dense_top k
  · intro i z n
    obtain ⟨r,x,h⟩ := A.dense_y i z n
    exact ⟨r.val,r.property,x,h⟩
  intro i z n
  obtain ⟨r,x,h⟩ := A.dense_pos i Unit z n
  exact ⟨r.val,r.property,x,h⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
