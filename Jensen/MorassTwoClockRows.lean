import MorassTwoStemMarks

/-! # One internal table of all lifted marks

Collect the unique lifted lists by replacement. The table is fixed
before choosing a particular connecting arrow between two levels.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate ClockRow_d / morassTwoClockRow_m (C κ F ξ d p t i r) in M :=
  ⟪∃ a σ A m n, rd_entry0_sat_l(i,a,p) ∧ Cell_d(C,i,σ,A) ∧ Map_d(C,i,κ,m) ∧
    StemLeg_d(F,κ,ξ,d,a,ξ,n) ∧ RowMark_d(F,a,σ,r) ∧ MarkPullback_d(m,r,t,n)⟫

set_predicate ClockBook_d / morassTwoClockBook_m (C κ F ξ d p t R) in M :=
  ⟪(∃ X, fn0_sat_l(κ,X,R)) ∧ ∀ i r, rd_entry0_sat_l(i,r,R) ↔ ClockRow_d(C,κ,F,ξ,d,p,t,i,r)⟫

structure ClockDiagram (Z : M.Models ZF) (κ θ γ Γ C F N ξ d q p t : M.Domain) : Prop where
  ctx : Timing Z κ γ F N ξ q
  ok : M.IsOrdinal κ
  plan : TerminalPlan_d κ θ γ Γ C
  leg : Leg_d F κ ξ d
  hits : HitsMarks_d q d
  clock : SlotClock_d C κ F ξ q p
  last : RowMark_d F ξ γ t
  timed : TimedMark_d C κ F ξ q p t

namespace ClockDiagram
variable (w₀ : ClockDiagram Z κ θ γ Γ C F N ξ d q p t)
include w₀

theoremₛ unique (u₀ : ClockRow_d C κ F ξ d p t i r)
    (v₀ : ClockRow_d C κ F ξ d p t i s) : r = s := by
  obtain ⟨_,_,_,_,_,e,c,l,m,w,a⟩ := u₀
  obtain ⟨_,_,_,_,_,v,ca,l',m',w',a'⟩ := v₀
  obtain rfl := w₀.clock.1.eq e v
  obtain ⟨rfl,_⟩ := w₀.plan.2.1.rows.eq (w₀.clock.1.fn.bound_l e).1 c ca
  have last := w₀.plan.1.predecessor_mem
  obtain rfl := w₀.plan.2.2.1.unique last l l'
  obtain ⟨_,ck⟩ := w₀.plan.2.2.2
  exact a.same_row a' w₀.ctx.st w₀.ctx.ξn m.1 m'.1
    (w₀.plan.2.2.1.arrow last c ck l) w w' w₀.last

theoremₛ row (ik : M.mem i κ) : ∃ r, ClockRow_d C κ F ξ d p t i r := by
  obtain ⟨_,e⟩ := w₀.clock.1.get ik
  obtain ⟨_,_,c⟩ := w₀.plan.2.1.rows.cell ik
  obtain ⟨_,l⟩ := w₀.plan.2.2.1.leg w₀.plan.1.predecessor_mem ik
  obtain ⟨_,_,_,m,_⟩ := (Stem_d.last w₀.leg).factor w₀.ctx.st w₀.ctx.ξn
    (w₀.clock.2.1 _ _ e) (w₀.clock.1.fn.bound_l e).2
  obtain ⟨_,u,h⟩ := w₀.timed.lift w₀.ctx w₀.ok w₀.plan w₀.clock w₀.last e c l m.1
    (m.hits w₀.ctx.st w₀.ctx.ξn w₀.leg w₀.hits)
  exact ⟨_,_,_,_,_,_,e,c,l,m,u,h⟩

theoremₛ book : ∃ R, ClockBook_d C κ F ξ d p t R := by
  let I := pairs Z
  obtainₛ X, _x, R, fn, read := ⟪i ∈ κ ↦ r | ClockRow_d(C,κ,F,ξ,d,p,t,i,r)⟫ using I
  case total => exact fun _ ik => w₀.row ik
  case unique => exact fun _ _ _ _ => w₀.unique
  refine ⟨R,⟨X,fn0_of_function_l (ZF.modelsKP Z) fn⟩,fun i r =>
    (read _ _).trans ⟨And.right,?_⟩⟩
  intro b
  obtain ⟨_,_,_,_,_,_,_,l,_⟩ := id b
  exact ⟨l.1,b⟩

theoremₛ read (r₀ : ClockRow_d C κ F ξ d p t i r) (ia : Rd_entry_d i a p)
    (ci : Cell_d C i σ A) (m₀ : Map_d C i κ m) (n₀ : StemLeg_d F κ ξ d a ξ n) :
    RowMark_d F a σ r ∧ MarkPullback_d m r t n := by
  obtain ⟨_,u,h⟩ := w₀.timed.lift w₀.ctx w₀.ok w₀.plan w₀.clock w₀.last ia ci m₀ n₀.1
    (n₀.hits w₀.ctx.st w₀.ctx.ξn w₀.leg w₀.hits)
  obtain rfl := w₀.unique r₀ ⟨_,_,_,_,_,ia,ci,m₀,n₀,u,h⟩
  exact ⟨u,h⟩

end ClockDiagram

end InfinitaryCombinatorics.Jensen.MorassTwo
