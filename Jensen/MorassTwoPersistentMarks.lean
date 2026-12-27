import MorassTwoGapProfile
import MorassTwoAnchorLaw

/-! # Permanently skipped marks on one horizontal leg

For each earlier piece of the plan the gaps can be produced beyond
any given level. Compute the cofinality of the level first, and then
apply the same argument to every final value of the marks.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate LongMarks_d / morassTwoLongMarks_m (κ F ξ q) in M using I :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(ξ) ∧ Formula.satisfies_isCofinality_iff(κ,ξ) ∧
    PermanentMarks_d(F,ξ,q) ∧ ∀ i y, rd_entry0_sat_l(i,y,q) → GapProfile_d(F,ξ,y,κ)⟫

set_predicate LateTop_d / morassTwoLateTop_m (κ θ γ F V ξ g q d) in M using I :=
  ⟪AnchorTop_d(κ,θ,γ,F,V,ξ,g,q,d) ∧ LongMarks_d(κ,F,ξ,q)⟫

set_predicate LateDiagram_d / morassTwoLateDiagram_m (κ θ B F V ξ g q d) in M using I :=
  ⟪AnchoredDiagram_d(κ,θ,B,F,V,ξ,g,q,d) ∧ RecurringLeg_d(B,κ,F,κ,ξ,d,g) ∧
    LongMarks_d(κ,F,ξ,q)⟫

end

theoremₛ AnchorEnd.long_marks (ctx : AnchorEnd Z κ θ B a r P Γ Λ F V k b g ξ q)
    (lim : M.IsLimitOrdinal Γ) (cf : M.IsCofinality (pairs Z) δ k)
    (mul : Product_d g n q) (recurs : RecurringLeg_d B Γ F b ξ n g) :
    LongMarks_d (pairs Z) δ F ξ q := by
  obtain ⟨lξ,cξ⟩ := ctx.right_cofinality lim cf
  obtain ⟨_,_,_,tower,_⟩ := ctx.top.1.1
  have up := tower.upper ctx.ot
  obtain ⟨_,_,ck,pt⟩ := ctx.top.2.2.1
  have ξn := up.low.down (up.bound _ tower.2.2.2.2.2.1.predecessor_mem _ _ ck) pt
  obtain ⟨_,_,cw⟩ := ctx.plan.rows.cell ctx.last
  have new := ctx.top.2.2.2 _ _ cw
  have gaps := recurs.permanent ctx.plan ctx.last lim cw up.low ξn mul
    (ctx.top.1.2.2.2 _ _ cw) new
  refine ⟨lξ,cξ,gaps,?_⟩
  intro i y e
  obtain ⟨_,_,c,aq⟩ := new
  exact (gaps _ _ e).profile up.low ξn lξ ⟨_,_,c,(aq.fn.bound_l e).2⟩ cξ

theoremₛ LateDiagram_d.top (h : LateDiagram_d (pairs Z) κ θ B F V ξ g q d)
    (plan : TerminalPlan_d κ θ γ Γ B) : LateTop_d (pairs Z) κ θ γ F V ξ g q d :=
  ⟨h.1.top plan,h.2.2⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
