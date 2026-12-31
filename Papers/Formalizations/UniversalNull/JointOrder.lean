import Formalizations.UniversalNull.PreparationZero
import Formalizations.UniversalNull.ChargedIntervals

/-! A dense presentation of the two stages by pairs with an
actual nonzero element in the current top. The second coordinate
is compared by the unique map determined by the tags. -/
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

structure Joint (s : CutLaw) (Ω : Type u) [LinearOrder Ω] where
  base : Prep s Ω
  val : base.Q
  pos : val ≠ ⊥

instance : Preorder (Joint s Ω) where
  le b a := ∃ h : b.base ≤ a.base, b.val ≤ (Prep.up h).map a.val
  le_refl a := ⟨le_rfl,by rw [Prep.up_self]; exact le_rfl⟩
  le_trans _ _ _ := by
    rintro ⟨h,x⟩ ⟨k,y⟩
    exact ⟨h.trans k,(x.trans (OrderHomClass.mono _ y)).trans_eq (Prep.up_apply k h _)⟩

theorem Prep.ne_bot (p : Prep s Ω) : (⊤ : p.Q) ≠ ⊥ := by
  obtain ⟨m,h,_⟩ := p.good.charged
  intro e
  exact one_ne_zero (h.2.1.symm.trans ((congrArg m e).trans h.1))

def Prep.unitJoint (p : Prep s Ω) : Joint s Ω := ⟨p,⊤,p.ne_bot⟩

theorem Joint.nonempty (s : CutLaw) (room : Room Ω) : Nonempty (Joint s Ω) :=
  (Prep.exists_initial s room).map Prep.unitJoint

theorem Joint.below (x : Joint s Ω) (h : x.base ≤ p) : x ≤ p.unitJoint :=
  ⟨h,by change x.val ≤ (Prep.up h).map ⊤; rw [TopHomClass.map_top]; exact le_top⟩

theorem Joint.same {a b : p.Q} {x : a ≠ ⊥} {y : b ≠ ⊥} (e : a ≤ b) :
    (⟨p,a,x⟩ : Joint s Ω) ≤ ⟨p,b,y⟩ :=
  ⟨le_rfl,by change a ≤ (Prep.up (le_refl p)).map b; rw [Prep.up_self]; exact e⟩

theorem Endpoint.pos_map (i : Endpoint Q R) {x : Q} (h : x ≠ ⊥) : i.map x ≠ ⊥ := by
  rwa [ne_eq,← BotHomClass.map_bot i.map,i.inj.eq_iff]

def Joint.lift (x : Joint s Ω) (h : q ≤ x.base) : Joint s Ω :=
  ⟨q,(Prep.up h).map x.val,(Prep.up h).pos_map x.pos⟩

theorem Joint.lift_le (x : Joint s Ω) (h : q ≤ x.base) : x.lift h ≤ x :=
  ⟨h,le_rfl⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
