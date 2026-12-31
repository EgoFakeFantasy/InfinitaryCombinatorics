import Formalizations.UniversalNull.CoherentHistory
import Formalizations.UniversalNull.PreparationLimit

/-! Continuity transfers from incoming records to the actual chain.
The resulting cone is a permissible new record at a limit. -/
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

variable {S₀ : Set κ} {X : ∀ r : S₀, HistoryStage s Ω r.val}

variable (H : History X)
include H in
theorem History.middle (t : S₀) (m : Middle t) : Middle t.val := by
  obtain ⟨⟨r,h⟩,p⟩ := m
  refine ⟨⟨r.val,h⟩,fun j l => ?_⟩
  obtain ⟨k,u,v⟩ := p ⟨j,H.prior l t.property⟩ l
  exact ⟨k.val,u,v⟩

theorem History.continuous : H.chain.Continuous := by
  intro t m
  let f : Set.Iio t.val → Set.Iio t := fun i =>
    ⟨⟨i.val,H.prior i.property t.property⟩,i.property⟩
  exact (H.smooth t (H.middle t m)).pre (H.chain.incoming t) f
    (fun i => (H.get (show (f i).val < t from (f i).property)).symm)

variable {t : κ} {Y : ∀ r : Set.Iio t, HistoryStage s Ω r.val} (B : History Y)

def History.cap (d : PrepCone B.chain) : HistoryStage s Ω t :=
  ⟨d.point,fun i => ⟨(Y i).now,d.into i⟩⟩

theorem History.smooth_cap (d : PrepCone B.chain) : (B.cap d).Smooth :=
  fun _ => d.dense

theorem History.link_cap (d : PrepCone B.chain) (i : Set.Iio t) :
    (Y i).Link (B.cap d) i.property := by
  refine ⟨d.into i,rfl,?_⟩
  intro j
  let r : Set.Iio t := ⟨j.val,lt_trans j.property i.property⟩
  have h : r < i := j.property
  rw [show (Y i).prev j = ⟨(Y r).now,B.step h.le⟩ from B.get h]
  exact congrArg (fun a => (⟨(Y r).now,a⟩ : Incoming d.point)) (d.comm h.le).symm

include B in
theorem History.extend_limit [WellFoundedLT κ] (n : #κ ≤ 𝔠) (room : Room Ω)
    (l : Middle t) : ∃ z : HistoryStage s Ω t, z.Smooth ∧ ∀ i : Set.Iio t,
      (Y i).Link z i.property := by
  obtain ⟨r,h⟩ := l.1
  obtain ⟨d⟩ := B.chain.cone ((mk_subtype_le _).trans n) B.continuous ⟨r,h⟩ room
  exact ⟨B.cap d,B.smooth_cap d,B.link_cap d⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
