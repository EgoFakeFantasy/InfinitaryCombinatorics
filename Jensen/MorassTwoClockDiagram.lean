import MorassTwoClockLimits

/-! # Exact pullbacks throughout a prescribed continuous diagram

Supply one table and check the squares for every choice of
connecting arrows. Both intermediate squares and the squares
ending at the original target row are included.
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

set_predicate ClockSquares_d / morassTwoClockSquares_m (C κ F ξ d p t R) in M :=
  ⟪(∀ i a r m n, rd_entry0_sat_l(i,a,p) → rd_entry0_sat_l(i,r,R) →
      Map_d(C,i,κ,m) → StemLeg_d(F,κ,ξ,d,a,ξ,n) → MarkPullback_d(m,r,t,n)) ∧
    ∀ i j a b r s m n, rd_entry0_sat_l(i,a,p) → rd_entry0_sat_l(j,b,p) →
      rd_entry0_sat_l(i,r,R) → rd_entry0_sat_l(j,s,R) → Map_d(C,i,j,m) →
        StemLeg_d(F,κ,ξ,d,a,b,n) → MarkPullback_d(m,r,s,n)⟫

set_predicate TimedPlan_d / morassTwoTimedPlan_m (C κ γ F ξ d q p t R) in M :=
  ⟪SlotClock_d(C,κ,F,ξ,q,p) ∧ RowMark_d(F,ξ,γ,t) ∧ TimedMark_d(C,κ,F,ξ,q,p,t) ∧
    ClockBook_d(C,κ,F,ξ,d,p,t,R) ∧ ClockSquares_d(C,κ,F,ξ,d,p,t,R) ∧
    ClockCoverage_d(κ,F,ξ,d,p)⟫

theoremₛ ClockDiagram.squares (w₀ : ClockDiagram Z κ θ γ Γ C F N ξ d q p t)
    (book : ClockBook_d C κ F ξ d p t R) : ClockSquares_d C κ F ξ d p t R := by
  constructor
  · intro i a r m n ia ir u v
    obtain ⟨_,_,ci⟩ := w₀.plan.2.1.rows.cell u.1
    exact (w₀.read ((book.2 _ _).mp ir) ia ci u v).2
  intro i j a b r s m n ia jb ir js
  exact w₀.link ((book.2 _ _).mp ir) ((book.2 _ _).mp js) ia jb

theoremₛ Timing.realize (ctx : Timing Z κ γ F N ξ q) (base : Base Z ω κ)
    (og : M.IsOrdinal γ) (leg : Leg_d F κ ξ d) (hits : HitsMarks_d q d)
    (plan : TerminalPlan_d κ θ γ Γ C) :
    ∃ p t R, TimedPlan_d C κ γ F ξ d q p t R := by
  obtain ⟨_,clock⟩ := ctx.clock base plan
  obtain ⟨_,last,timed⟩ := ctx.timed base.lim og plan clock leg hits
  have w₀ : ClockDiagram Z κ θ γ Γ C F N ξ d q _ _ :=
    ⟨ctx,base.ord,plan,leg,hits,clock,last,timed⟩
  obtain ⟨_,book⟩ := w₀.book
  exact ⟨_,_,_,clock,last,timed,book,w₀.squares book,
    clock.coverage ctx.long.1.1 leg (stem_family ctx.st ctx.ξn leg)⟩

theoremₛ LateTop_d.timing (h : LateTop_d (pairs Z) κ θ γ F V ξ g q d)
    (ot : M.IsOrdinal θ) :
    (∃ N, Timing Z κ γ F N ξ q) ∧ HitsMarks_d q d := by
  obtain ⟨⟨⟨⟨tower,_,old⟩,kξ,⟨_,_,c,m⟩,new⟩,leg,mul,_⟩,long⟩ := h
  obtain ⟨_,_,top,_⟩ := tower.top c
  have st := (top.upper ot).low
  have ξn := st.down top.2.1.predecessor_mem m
  refine ⟨⟨_,st,ξn,kξ,new,long⟩,?_⟩
  obtain ⟨_,_,ca,ag⟩ := old
  obtain ⟨_,_,cb,aq⟩ := new
  intro j y jy
  obtain ⟨_,_,e⟩ := mul.middle ag.fn (st.arrow ξn ca cb leg).fn aq.fn jy
  exact ⟨_,e⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
