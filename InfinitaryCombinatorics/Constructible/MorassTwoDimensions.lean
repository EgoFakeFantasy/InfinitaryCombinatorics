import InfinitaryCombinatorics.Constructible.MorassTwoStages
import InfinitaryCombinatorics.Constructible.MorassDimensions
import MorassTwoStatement

/-! # One represented native diagram on two successor ordinals

The three ordinals here may be cardinals only in the coded model.
In particular the size of a family of codes is measured there, not
by counting arbitrary functions on the ambient ordinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {H θ : Ordinal.{u}} {D : M.Domain}
variable {E : Ordinals.{u,v} M}

variable {α β γ : Ordinal.{u}} {U : M.Domain}

namespace Chart

/-- The lower rows strictly before the *first* base are small already
at that base. This is separate from the size conditions at its successor. -/
def LowRows (C : Chart E D (Order.succ β) γ) (α : Ordinal.{u}) : Prop :=
  ∀ i, M.mem (E.point i) (E.val α) → typeLT (C.L i) < α

theorem low_iff (C : Chart E D (Order.succ β) γ) (l : α ≤ β) :
    Low_d (E.val α) D ↔ C.LowRows α := by
  constructor
  · intro m i hi
    have p := m _ hi _ _ (C.cell i)
    rw [C.width_eq_type] at p
    exact E.lt.mp p
  intro h x hx w A c
  have z := E.le.mpr (l.trans (Order.lt_succ _).le) _ hx
  obtain ⟨i,rfl⟩ := E.points z
  rw [(C.table.eq z c (C.cell _)).1,C.width_eq_type]
  exact E.into (h _ hx)

end Chart

/-- Precise terminal height, low stage widths and internal map counts. -/
structure UpperSizes (E : Ordinals.{u,v} M) (U : M.Domain)
    (T : (Order.succ α).ToType → (Order.succ β).ToType) : Prop where
  bound : ∀ i, M.mem (E.point i) (E.val α) →
    typein (α := (Order.succ β).ToType) (· < ·) (T i) < α
  light : ∀ i, M.mem i (E.val α) → Light_d (pairs E.zf) (E.val α) U i
  top : ∀ i, E.point i = E.val α → E.point (T i) = E.val β

namespace Chart
variable (C : Chart E D (Order.succ β) γ) (h : C.Laws)

/-- The same upper table on the two sides. -/
theorem upper_iff (l : α ≤ β) :
    Upper_d (pairs E.zf) (E.val α) (E.val β) D U ↔
      ∃ S : Stages (C.native h) (Order.succ α).ToType,
        C.ReadsFamily h U S.θ S.F ∧ UpperSizes E U S.θ := by
  have s := E.successor α
  have z := s.predecessor_mem
  constructor
  · rintro ⟨⟨J,u,d⟩,low,light,A,last⟩
    have eq : J = E.val (Order.succ α) :=
      E.zf.1.eq_of_same_members _ _ fun x => (u x).trans (s x).symm
    subst J
    have top {x B} (p : Cell_d U (E.val α) x B) : x = E.val β :=
      (d.1.eq z p last).1
    have bound i (m : M.mem i (E.val (Order.succ α))) w V (c : Cell_d U i w V) :
        M.mem w (E.val (Order.succ β)) := by
      rcases pred_cases E.zf s m with rfl|q
      · rw [top c]
        exact (E.successor β).predecessor_mem
      exact E.le.mpr (l.trans (Order.lt_succ _).le) _ (low _ q _ _ c)
    obtain ⟨S,B⟩ := (C.stages_iff h bound).mp d
    refine ⟨S,B,?_,light,?_⟩
    · intro i m
      obtain ⟨_,c⟩ := B.cell i
      exact E.lt.mp (low _ m _ _ c)
    intro i hi
    obtain ⟨_,c⟩ := B.cell i
    change Cell_d U (E.point i) (E.point (S.θ i)) _ at c
    rw [hi] at c
    exact top c
  rintro ⟨S,B,w⟩
  refine ⟨⟨_,s,B.write⟩,?_,w.light,?_⟩
  · intro x m y A c
    obtain ⟨i,rfl⟩ := E.points ((E.ordinal _).transitive _ z _ m)
    rw [B.width c]
    exact E.into (w.bound i m)
  obtain ⟨i,t⟩ := E.points z
  obtain ⟨_,c⟩ := B.cell i
  change Cell_d U (E.point i) (E.point (S.θ i)) _ at c
  rw [w.top i t.symm,← t] at c
  exact ⟨_,c⟩

end Chart

def TwoOnCode (E : Ordinals.{u,v} M) (α β γ : Ordinal.{u}) (D U : M.Domain) : Prop :=
  ∃ C : Chart E D (Order.succ β) γ, ∃ h : C.Laws,
    ∃ S : Stages (C.native h) (Order.succ α).ToType, C.ReadsFamily h U S.θ S.F ∧
      C.Dimensions ∧ C.LowRows α ∧ UpperSizes E U S.θ

theorem two_code_iff (base : Base E.zf (E.val omega0) (E.val α))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val β) (E.val α)) (l : β ≤ γ) :
    System_d (pairs E.zf) (E.val α) (E.val β) (E.val γ) D U ↔
      TwoOnCode E α β γ D U := by
  have ab := (E.lt.mp (base.next ht).1).le
  rw [system_iff base ht]
  constructor
  · rintro ⟨d,n,u⟩
    obtain ⟨C,h,q⟩ := Chart.of_frame l d
    obtain ⟨S,B,w⟩ := (C.upper_iff h ab).mp u
    exact ⟨C,h,S,B,q,(C.low_iff ab).mp n,w⟩
  rintro ⟨C,h,S,B,q,v,w⟩
  exact ⟨C.frame h q,(C.low_iff ab).mpr v,(C.upper_iff h ab).mpr ⟨S,B,w⟩⟩

def NativeMorassTwo (E : Ordinals.{u,v} M) (α β γ : Ordinal.{u}) : Prop :=
  ∃ D U, TwoOnCode E α β γ D U

theorem native_two_iff (base : Base E.zf (E.val omega0) (E.val α))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val β) (E.val α)) (l : β ≤ γ) :
    NativeMorassTwo E α β γ ↔
      ExistsTwo_d (pairs E.zf) (E.val α) (E.val β) (E.val γ) :=
  exists_congr fun _ => exists_congr fun _ => (two_code_iff base ht l).symm

end InfinitaryCombinatorics.Constructible
