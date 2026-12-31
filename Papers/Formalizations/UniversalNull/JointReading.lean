import Formalizations.UniversalNull.JointEmbedding
import Formalizations.UniversalNull.PreparationStable

/-! The greatest local event contained in a final Boolean value
increases under extension. Stability implies equality on the entire
zone. This argument works for an arbitrary value in the completion. -/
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

def Prep.inside (p : Prep s Ω) (B : Completion (Joint s Ω)) : p.Q :=
  ⨆ x : {a : p.Q // p.cell a ≤ B}, x.val

def Prep.Read (p : Prep s Ω) (B : Completion (Joint s Ω)) (a : p.Q) :=
  p.zone ⊓ B = p.cell a

theorem Prep.inside_le (p : Prep s Ω) (B : Completion (Joint s Ω)) :
    p.cell (p.inside B) ≤ B := by
  rw [inside,Prep.cell_iSup]
  exact iSup_le fun x => x.property

theorem Prep.le_inside {a : p.Q} (l : p.cell a ≤ B) : a ≤ p.inside B :=
  le_iSup (fun x : {x : p.Q // p.cell x ≤ B} => x.val) ⟨a,l⟩

theorem Prep.inside_mono (B : Completion (Joint s Ω)) (h : q ≤ p) :
    (Prep.up h).map (p.inside B) ≤ q.inside B := by
  apply Prep.le_inside
  rw [← Prep.cell_step h]
  exact inf_le_right.trans (p.inside_le B)

theorem Prep.read_of_stable {a : p.Q}
    (w : ∀ q (h : q ≤ p), (Prep.up h).map a = q.inside B) : p.Read B a := by
  have e := w p le_rfl
  rw [Prep.up_self] at e
  refine le_antisymm ?_ (le_inf (p.cell_zone a) ((p.cell_mono e.le).trans (p.inside_le B)))
  rw [← disjoint_compl_right_iff,disjoint_iff,inf_assoc]
  by_contra t
  obtain ⟨z,⟨h,_⟩,u⟩ := Joint.shared (x := p.unitJoint) t
  change z.base ≤ p at h
  have l : z.val ≤ z.base.inside B := Prep.le_inside
    (z.cell_val.le.trans (u.trans inf_le_left))
  rw [← w z.base h] at l
  have k := z.cell_val.ge.trans (Prep.cell_le h l)
  exact cone_pos z (bot_unique ((le_inf k (u.trans inf_le_right)).trans inf_compl_eq_bot.le))

theorem Prep.read_dense (room : Room Ω) (B : Completion (Joint s Ω)) (p : Prep s Ω) :
    ∃ q ≤ p, ∃ a, q.Read B a := by
  obtain ⟨q,h,t⟩ := Prep.stabilize room (fun r => r.inside B) (Prep.inside_mono B) p
  exact ⟨q,h,_,Prep.read_of_stable t⟩

theorem Prep.Read.up {a : p.Q} (t : p.Read B a) (h : q ≤ p) :
    q.Read B ((Prep.up h).map a) := by
  unfold Read
  rw [← Prep.cell_step h,← t,← inf_assoc,inf_eq_left.mpr (Prep.zone_mono h)]

theorem Prep.read_many (room : Room Ω) (n : #I ≤ 𝔠)
    (F : I → Completion (Joint s Ω)) (p : Prep s Ω) :
    ∃ q ≤ p, ∃ a : I → q.Q, ∀ i, q.Read (F i) (a i) := by
  obtain ⟨q,h,k⟩ := Prep.meet n room (fun i => Prep.read_dense room (F i)) p
  choose r l a d using k
  exact ⟨q,h,_,fun i => (d i).up (l i)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
