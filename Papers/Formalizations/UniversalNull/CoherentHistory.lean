import Formalizations.UniversalNull.HistoryStage

/-! Recover a genuine chain of conditions from pairwise compatible
histories. Uniqueness here is equality of the recorded arrows, not
an independence assumption on the choice of auxiliary maps. -/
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

structure History {S₀ : Set κ} (X : ∀ r : S₀, HistoryStage s Ω r.val) : Prop where
  prior : ∀ {r t : κ}, r < t → t ∈ S₀ → r ∈ S₀
  link : ∀ {r t : S₀} (h : r < t), (X r).Link (X t) h
  smooth : ∀ t : S₀, (X t).Smooth

variable (H : History X)
include H in
theorem History.arrows {r t : S₀} (h : r ≤ t) :
    ∃ a : PrepArrow (X r).now (X t).now,
      (∀ e : r = t, HEq a (PrepArrow.ident (X r).now)) ∧
      (∀ l : r < t, (X t).prev ⟨r.val,l⟩ = ⟨(X r).now,a⟩) ∧
      ∀ j : Set.Iio r.val, (X t).prev ⟨j.val,lt_of_lt_of_le j.property h⟩ =
        ((X r).prev j).push a := by
  rcases h.eq_or_lt with k|k
  · subst t
    exact ⟨PrepArrow.ident _,fun _ => HEq.rfl,fun l => (lt_irrefl _ l).elim,fun _ => rfl⟩
  obtain ⟨a,b,c⟩ := H.link k
  exact ⟨a,fun e => (k.ne e).elim,fun _ => b,c⟩

def History.step {r t : S₀} (h : r ≤ t) := (H.arrows h).choose

include H in
theorem History.get {r t : S₀} (h : r < t) :
    (X t).prev ⟨r.val,h⟩ = ⟨(X r).now,H.step h.le⟩ :=
  (H.arrows h.le).choose_spec.2.1 h

def History.chain : PrepChain (fun r => (X r).now) where
  step h := H.step h
  self r := eq_of_heq ((H.arrows (le_refl r)).choose_spec.1 rfl)
  comp := by
    intro r t v h k
    rcases h.eq_or_lt with e|e
    · subst t
      have a : H.step (le_refl r) = PrepArrow.ident _ :=
        eq_of_heq ((H.arrows (le_refl r)).choose_spec.1 rfl)
      rw [a]; rfl
    apply Incoming.ext_arrow
    exact ((H.get (e.trans_le k)).symm.trans
      (((H.arrows k).choose_spec.2.2 ⟨r.val,e⟩).trans
        (congrArg (fun z => z.push (H.step k)) (H.get e)))).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
