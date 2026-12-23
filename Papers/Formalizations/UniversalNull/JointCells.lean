import Formalizations.UniversalNull.JointOrder

/-! Local Boolean values as events in the actual completion. -/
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

variable {B C : Completion (Joint s Ω)}

def Prep.cell (p : Prep s Ω) (a : p.Q) : Completion (Joint s Ω) :=
  ⨆ h : a ≠ ⊥, cone (⟨p,a,h⟩ : Joint s Ω)

def Prep.zone (p : Prep s Ω) := cone p.unitJoint

theorem Prep.cell_pos {a : p.Q} (h : a ≠ ⊥) :
    p.cell a = cone (⟨p,a,h⟩ : Joint s Ω) := by
  unfold cell
  exact le_antisymm (iSup_le fun _ => le_rfl) (le_iSup (fun z : a ≠ ⊥ => cone (⟨p,a,z⟩ : Joint s Ω)) h)

theorem Prep.cell_bot (p : Prep s Ω) : p.cell ⊥ = ⊥ :=
  bot_unique (iSup_le fun h => (h rfl).elim)

theorem Prep.cell_top (p : Prep s Ω) : p.cell ⊤ = p.zone :=
  Prep.cell_pos p.ne_bot

theorem Prep.cell_zero {a : p.Q} : p.cell a = ⊥ ↔ a = ⊥ := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ p.cell_bot⟩
  by_contra n
  exact cone_pos _ ((Prep.cell_pos n).symm.trans h)

theorem Prep.cell_le {a : q.Q} {b : p.Q} (h : q ≤ p) (l : a ≤ (Prep.up h).map b) :
    q.cell a ≤ p.cell b := by
  refine iSup_le fun e => ?_
  have pos : b ≠ ⊥ := by
    intro n
    rw [n,BotHomClass.map_bot] at l
    exact e (bot_unique l)
  rw [Prep.cell_pos pos]
  exact cone_mono ⟨h,l⟩

theorem Prep.cell_mono (p : Prep s Ω) : Monotone p.cell := by
  intro a b l
  apply Prep.cell_le (le_refl p)
  rw [Prep.up_self]
  exact l

theorem Prep.cell_zone (p : Prep s Ω) (a : p.Q) : p.cell a ≤ p.zone :=
  (p.cell_mono le_top).trans_eq p.cell_top

theorem Prep.zone_mono (h : q ≤ p) : q.zone ≤ p.zone :=
  cone_mono (q.unitJoint.below h)

theorem Joint.cell_val (x : Joint s Ω) : x.base.cell x.val = cone x :=
  Prep.cell_pos x.pos

theorem Joint.shared {x : Joint s Ω} (z : cone x ⊓ B ≠ ⊥) :
    ∃ y ≤ x, cone y ≤ B := by
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := cone_dense.2 _ z
  have comp : Compatible s x := cone_compat.mp (fun e =>
    cone_pos s (bot_unique ((le_inf le_rfl (hs.trans inf_le_left)).trans_eq e)))
  obtain ⟨y,h,k⟩ := comp
  exact ⟨y,k,(cone_mono h).trans (hs.trans inf_le_right)⟩

theorem Joint.inf_le {x y : Joint s Ω}
    (d : ∀ z, z ≤ x → z ≤ y → cone z ≤ B) : cone x ⊓ cone y ≤ B := by
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra h
  rw [inf_assoc] at h
  obtain ⟨z,k,t⟩ := Joint.shared h
  have c : Compatible z y := cone_compat.mp (fun e =>
    cone_pos z (bot_unique ((le_inf le_rfl (t.trans inf_le_left)).trans_eq e)))
  obtain ⟨v,l,w⟩ := c
  exact cone_pos v (bot_unique ((le_inf (d v (l.trans k) w)
    ((cone_mono l).trans (t.trans inf_le_right))).trans inf_compl_eq_bot.le))


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
