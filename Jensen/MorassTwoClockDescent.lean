import MorassTwoClockWindow

/-! # Permanent ancestors at every limit time after entry

For each source below a limit choose a later clock time at which
the label has already appeared. The next time is still below the
limit, so the least bound is visible at the limit itself.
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

theoremₛ SlotClock_d.cofinal_bounds (clock : SlotClock_d C κ F ξ q p)
    (ctx : Timing Z κ γ F N ξ q) (plan : TerminalPlan_d κ θ γ Γ C)
    (jb : Rd_entry_d j b p) (lim : M.IsLimitOrdinal j)
    (mark : InPlan_d C κ j l) (ly : Rd_entry_d l y q) : CofinalBounds_d F b ξ y := by
  have jk := (clock.1.fn.bound_l jb).1
  have ok := plan.2.2.1.1.mem plan.1.predecessor_mem
  obtain ⟨i,ij,early⟩ := mark.before_limit plan lim
  intro s sb
  obtain ⟨r,rj,_,e,lt⟩ := clock.2.2.2.1 _ _ jb lim _ sb
  have upper : ∃ h, M.mem h j ∧ M.mem i h ∧ M.mem r h := by
    rcases lim.1.compare_eq_l Z.1 ij rj with rfl|ir|ri
    · obtain ⟨_,m,u⟩ := lim.2.2 _ ij
      exact ⟨_,m,u,u⟩
    · obtain ⟨_,m,u⟩ := lim.2.2 _ rj
      exact ⟨_,m,(lim.1.mem m).transitive _ u _ ir,u⟩
    obtain ⟨_,m,u⟩ := lim.2.2 _ ij
    exact ⟨_,m,u,(lim.1.mem m).transitive _ u _ ri⟩
  obtain ⟨h,hj,ih,rh⟩ := upper
  obtain ⟨_,_,sh⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (lim.1.mem hj)
  have nj := below_limit Z lim hj sh
  have label := early.later plan ((lim.1.mem nj).transitive _ sh.predecessor_mem _ ih)
    (ok.transitive _ jk _ nj)
  obtain ⟨a,ha⟩ := clock.1.get (ok.transitive _ jk _ hj)
  obtain ⟨v,cut⟩ := ctx.cut ly (clock.1.fn.bound_l ha).2
  have sa := (ctx.long.1.1.mem (clock.1.fn.bound_l ha).2).transitive _
    ((clock.1.strict e ha).mp rh) _ lt
  exact ⟨a,(clock.1.strict ha jb).mp hj,sa,v,cut.1,cut.2.1,
    clock.seen ctx.st ctx.ξn ok ha jb hj ⟨_,sh,label⟩ ly cut⟩

theoremₛ SlotClock_d.permanent (clock : SlotClock_d C κ F ξ q p)
    (ctx : Timing Z κ γ F N ξ q) (plan : TerminalPlan_d κ θ γ Γ C)
    (jb : Rd_entry_d j b p) (lim : M.IsLimitOrdinal j) (lb : M.IsLimitOrdinal b)
    (mark : InPlan_d C κ j l) (ly : Rd_entry_d l y q) (edge : Edge_d F b x ξ y) :
    PermanentGap_d F b x := by
  obtain ⟨_,leg,xy⟩ := edge
  exact (permanent_iff_bounds ctx.st ctx.ξn lb leg xy).mpr
    (clock.cofinal_bounds ctx plan jb lim mark ly)

end InfinitaryCombinatorics.Jensen.MorassTwo
