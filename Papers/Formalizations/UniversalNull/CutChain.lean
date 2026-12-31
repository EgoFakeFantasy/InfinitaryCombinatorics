import Formalizations.UniversalNull.CutMoves
import Formalizations.UniversalNull.ChainSamplerData

/-! Completing all component algebras of one cut together.
Correctness of the lower square is forced by equivariance. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

variable {s : CutLaw} {L : Type u} {P Q T : CutMark s L}

variable {κ : Type u} [Preorder κ] {B : κ → CutMark s L}

structure CutChain (B : κ → CutMark s L) where
  maps : ∀ {i j}, i ≤ j → CutMap (B i) (B j)
  base_id : ∀ i x, (maps (le_refl i)).arrow.y x = x
  pos_id : ∀ i F [PinSet F] z, (maps (le_refl i)).arrow.pos F z = z
  base_comp : ∀ {i j k} (h : i ≤ j) (l : j ≤ k),
    (maps l).arrow.y.comp (maps h).arrow.y = (maps (h.trans l)).arrow.y
  pos_comp : ∀ {i j k} (h : i ≤ j) (l : j ≤ k) F [PinSet F],
    ((maps l).arrow.pos F).comp ((maps h).arrow.pos F) = (maps (h.trans l)).arrow.pos F

variable (E : CutChain B)

def CutChain.sampler : SamplerChain (fun i => (B i).frame) (fun i => (B i).data) where
  arrow h := (E.maps h).arrow
  preserve h := (E.maps h).preserve
  base_id := E.base_id
  pos_id := E.pos_id
  base_comp := E.base_comp
  pos_comp := E.pos_comp


def CutChain.xChain : BooleanChain (fun i => (B i).X) where
  step h := (E.maps h).base
  inj h := (E.maps h).inj
  self i x := (B i).inj (((E.maps le_rfl).comm x).symm.trans (E.base_id _ _))
  comp := by
    intro i j k h l
    apply CompleteLatticeHom.ext
    intro x
    apply (B k).inj
    rw [CompleteLatticeHom.comp_apply,← (E.maps l).comm,← (E.maps h).comm,
      ← (E.maps (h.trans l)).comm]
    exact DFunLike.congr_fun (E.base_comp h l) _

def CutChain.link : ChainMap E.xChain E.sampler.yChain where
  atStage i := (B i).lower
  inj i := (B i).inj
  comm h := (E.maps h).comm
  correct h := (E.maps h).correct

variable [IsDirectedOrder κ] [Nonempty κ]

theorem CutChain.fixed (v : E.sampler.endY) :
    v ∈ range E.link.induced ↔ ∀ g, E.sampler.frame.baseAct.map g v = v := by
  obtain ⟨u,_,a,m⟩ := E.xChain.onto_ground E.sampler.yChain E.sampler.yAct
    E.link.atStage E.link.inj E.link.comm (fun j => (B j).fixed)
  have eq : E.link.induced = u := E.xChain.ext_limit _ _
    (fun i x => (E.link.induced_old i x).trans (a i x).symm)
  rw [eq]
  exact m _

theorem CutChain.list_eq (o i : κ) (r : L) :
    ((B i).list r).up (E.xChain.into i) = ((B o).list r).up (E.xChain.into o) := by
  apply BoundedHull.ext
  · intro j n W
    exact E.xChain.constant_value (fun k => ((B k).list r).shell.val j n W)
      (fun h => congrArg (fun q => q.shell.val j n W) ((E.maps h).list r)) i o
  intro j W
  exact E.xChain.constant_value (fun k => ((B k).list r).bound.allow j W)
    (fun h => congrArg (fun q => q.bound.allow j W) ((E.maps h).list r)) i o

theorem CutChain.code_eq (o i : κ) :
    (B i).digits.up (E.sampler.yChain.into i) =
      (B o).digits.up (E.sampler.yChain.into o) := by
  apply Digits.ext
  intro j n
  exact E.sampler.yChain.constant_value (fun k => (B k).digits.val j n)
    (fun h => congrArg (fun q => q.val j n) (E.maps h).code) i o

def CutChain.mark (o : κ) : CutMark s L where
  X := E.xChain.limit
  Y := E.sampler.endY
  A := E.sampler.endA
  U := E.sampler.endU
  lower := E.link.induced
  inj := E.link.induced_inj
  frame := E.sampler.frame
  data := E.sampler.data
  fixed := E.fixed
  list r := ((B o).list r).up (E.xChain.into o)
  digits := (B o).digits.up (E.sampler.yChain.into o)
  tests h := by
    obtain ⟨p,d,v,k,l⟩ := bound_threads E.link (fun i => (B i).list) (fun i => (B i).digits)
      (fun e => (E.maps e).list) (fun e => (E.maps e).code) (fun j => (B j).tests h) o
    rw [← funext (k o),← l o] at v
    exact v

def CutChain.into (o i : κ) : CutMap (B i) (E.mark o) where
  base := E.xChain.into i
  arrow := E.sampler.into i
  preserve := E.sampler.preserves i
  comm t := (E.link.induced_old i t).symm
  list := E.list_eq o i
  code := E.code_eq o i

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
