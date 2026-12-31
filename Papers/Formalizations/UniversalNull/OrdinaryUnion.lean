import Formalizations.UniversalNull.GroundLimsup
import Formalizations.UniversalNull.CaptureCriterion

/-! The same label set indexes an ordinary null family whose union
has no null hull below any positive terminal condition. -/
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

variable {p q r : Prep s Ω} {B D₀ : Completion (Joint s Ω)}
    {Y : Label.{u} → RealFamily (Completion (Joint s Ω))} {v : p.Q}

def labelEquiv : Label.{u} ≃ (ℕ → ℕ) := by
  have e : #(Set ℕ) = #(ℕ → ℕ) := by
    rw [mk_set_nat,mk_arrow,mk_nat,lift_id,aleph0_power_aleph0]
  exact Equiv.ulift.trans (Classical.choice (Cardinal.eq.mp e))

def oldNullFamily (s : CutLaw) (Ω : Type u) [LinearOrder Ω] :
    Label.{u} → RealFamily (Completion (Joint s Ω)) :=
  fun i => groundLimsup _ (bits s.b) (labelEquiv i)

theorem CutLaw.diffuse (s : CutLaw) : NoAtoms (bits s.b) := by
  letI := bits_no_point s.b s.a s.hb s.ha
  exact Transport.atomless_of_null_singletons _

def ordinaryBound (s : CutLaw) (Ω : Type u) [LinearOrder Ω] :=
  WindowBound.constant (Completion (Joint s Ω)) (bits s.b)

theorem oldNullFamily_null (s : CutLaw) (Ω : Type u) [LinearOrder Ω] (i : Label.{u}) :
    (oldNullFamily s Ω i).NullAt (ordinaryBound s Ω) ⊤ := by
  letI := s.diffuse
  exact groundLimsup_null _ _ _

theorem Prep.read_ground (p : Prep s Ω) (g : ℕ → ℕ) (y : ℕ → p.Q) :
    p.Read ((groundLimsup _ (bits s.b) g).val (p.cell ∘ y))
      ((groundLimsup _ (bits s.b) g).val y) := by
  have t : p.ReadDigits (Digits.ground _ g) (Digits.ground _ g) := by
    intro j n
    by_cases e : g j = n
    · simp only [Digits.ground,if_pos e]; exact p.read_top
    simp only [Digits.ground,if_neg e]; exact p.read_bot
  have w : p.ReadBound (ordinaryBound s Ω) (WindowBound.constant p.Q (bits s.b)) := by
    intro j V
    by_cases e : bits s.b (V : Set Bits) ≤ budget j
    · simp only [ordinaryBound,WindowBound.constant,if_pos e]; exact p.read_top
    simp only [ordinaryBound,WindowBound.constant,if_neg e]; exact p.read_bot
  exact t.bounded w (fun i => p.read_cell (y i))

theorem ordinary_union_full (room : Room Ω)
    (h : (RealFamily.union (oldNullFamily s Ω)).NullAt (ordinaryBound s Ω) B) :
    B = ⊥ := by
  by_contra pos
  obtain ⟨p,v,k,t⟩ := Prep.read_positive room pos
  obtain ⟨H,r,c⟩ := h
  obtain ⟨q,j,L,d⟩ := Prep.read_bounded room H p
  have e : L.bound = WindowBound.constant q.Q (bits s.b) := by
    have m := d.2
    rw [r] at m
    apply WindowBound.unique
    intro i W
    apply (m i W).unique
    by_cases g : bits s.b (W : Set Bits) ≤ budget i
    · simp only [ordinaryBound,WindowBound.constant,if_pos g]; exact q.read_top
    simp only [ordinaryBound,WindowBound.constant,if_neg g]; exact q.read_bot
  letI := bits_no_point s.b s.a s.hb s.ha
  obtain ⟨g,y,u,l⟩ := L.escape_ground s.b e q.good.charged
  obtain ⟨i,w⟩ := labelEquiv.{u}.surjective g
  have b := (t.up j).inf (q.read_ground g y)
  have z := d.1.member (fun i => q.read_cell (y i))
  have f := b.mono z (le_trans (inf_le_inf_left _ (le_iSup_of_le i
    (show (groundLimsup _ (bits s.b) g).val (q.cell ∘ y) ≤
       (oldNullFamily s Ω i).val (q.cell ∘ y) from by rw [← w]; exact le_rfl))) (c _))
  rw [u,l,inf_top_eq] at f
  exact (Prep.up j).pos_map k (bot_unique f)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
