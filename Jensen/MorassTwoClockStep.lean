import MorassTwoVisibleLabels

/-! # A continuous choice of intermediate levels

At a successor, move far enough to see the previous cuts for
the labels visible at the new stage. At a limit, use the least
strict bound of the previous levels.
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

set_predicate ClockBound_d / morassTwoClockBound_m (p a) in M :=
  ⟪∀ l b, rd_entry0_sat_l(l,b,p) → b ∈ a⟫

set_predicate ClockJoin_d / morassTwoClockJoin_m (C κ F ξ q i b a) in M :=
  ⟪∀ j y z, InPlan_d(C,κ,i,j) → rd_entry0_sat_l(j,y,q) →
    JointCut_d(F,b,ξ,y,z) → JointAt_d(F,a,ξ,z,y)⟫

set_predicate ClockStep_d / morassTwoClockStep_m (C κ F ξ q s p i a) in M :=
  ⟪a ∈ ξ ∧ κ ∈ a ∧ ClockBound_d(p,a) ∧
    (Formula.satisfies_isLimitOrdinal_iff(i) →
      ∀ r ∈ a, ∃ k b, rd_entry0_sat_l(k,b,p) ∧ r ∈ b) ∧
    ∀ k b, Formula.satisfies_isSuccessor_iff(i,k) → rd_entry0_sat_l(k,b,p) →
      (∀ v, rd_entry0_sat_l(k,v,s) → v ∈ a) ∧ ClockJoin_d(C,κ,F,ξ,q,i,b,a)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ClockMove_d / morassTwoClockMove_m (C κ F ξ q s p a) in M using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,p) ∧ ClockStep_d(C,κ,F,ξ,q,s,p,i,a)⟫

theoremₛ Timing.join_after (ctx : Timing Z κ γ F N ξ q) (choice : M.Models ZFC)
    (plan : TerminalPlan_d κ θ γ Γ C) (ik : M.mem i κ) (bξ : M.mem b ξ) :
    ∃ r, M.mem r ξ ∧ ∀ a, M.mem r a → M.mem a ξ → ClockJoin_d C κ F ξ q i b a := by
  have last := plan.1.predecessor_mem
  obtain ⟨_,_,ci⟩ := plan.2.1.rows.cell ik
  obtain ⟨_,c⟩ := plan.2.2.2
  obtain ⟨_,leg⟩ := plan.2.2.1.leg last ik
  have at₀ := plan.2.2.1.arrow last ci c leg
  obtain ⟨_,l,up⟩ := ctx.piece choice (plan.2.1.small ik ci) at₀ bξ
  refine ⟨_,l,?_⟩
  intro a ra aξ j y z visible jy cut
  obtain ⟨_,e⟩ := visible.read plan leg
  exact up a ra aξ _ (at₀.fn.bound_l e).1 _ _ _ e jy cut

theoremₛ clock_limit_point (Z : M.Models ZF) (cf : M.IsCofinality (pairs Z) κ ξ)
    (lim : M.IsLimitOrdinal i) (ik : M.mem i κ) (fn : M.IsSetFunctionFromTo (pairs Z) p i ξ)
    (high : ∀ k b, Rd_entry_d k b p → M.mem κ b)
    (inc : ∀ k l b c, Rd_entry_d k b p → Rd_entry_d l c p → M.mem k l → M.mem b c)
    (C F q s : M.Domain) : ∃ a, ClockStep_d C κ F ξ q s p i a := by
  obtain ⟨_,seq⟩ := cf.2.1
  obtain ⟨_,l,upper⟩ := short_time_bound Z cf ik fn
  obtainₛ A, read := ⟪a ∈ ξ | ClockBound_d(p,a)⟫
  obtain ⟨a,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨_,(read _).mpr ⟨l,upper⟩⟩
  obtain ⟨aξ,bd⟩ := (read _).mp m
  obtain ⟨_,k⟩ := lim.2.1
  obtain ⟨_,_,e⟩ := fn.2.2 _ k
  have oa := seq.1.1.mem aξ
  refine ⟨a,aξ,oa.transitive _ (bd _ _ e) _ (high _ _ e),bd,?_,?_⟩
  · intro _ r ra
    apply Classical.byContradiction
    intro no
    apply min _ ((read _).mpr ⟨seq.1.1.transitive _ aξ _ ra,?_⟩) ra
    intro j b jb
    obtain ⟨_,li,jl⟩ := lim.2.2 _ (fn.input_mem_of_pairMember jb)
    obtain ⟨_,_,lc⟩ := fn.2.2 _ li
    have bc := inc _ _ _ _ jb lc jl
    rcases oa.compare_eq_l Z.1 (bd _ _ lc) ra with rfl|cr|rc
    · exact bc
    · exact (oa.mem ra).transitive _ cr _ bc
    exact (no ⟨_,_,lc,rc⟩).elim
  exact fun _ _ pred => (Fine.no_succ Z lim pred).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
