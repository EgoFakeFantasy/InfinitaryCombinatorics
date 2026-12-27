import MorassTwoSlotClock

/-! # The point assigned to each label of a second plan

Keep the original mark for a label present from the start. For
each new label take the canonical cut at the last stage before
it appears.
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

set_predicate BirthCut_d / morassTwoBirthCut_m (C κ F ξ p j y z) in M :=
  ⟪(Same_d(y,z) ∧ ∀ l ∈ κ, InPlan_d(C,κ,l,j)) ∨
    ∃ i k b, FirstPlan_d(C,κ,i,j) ∧ Formula.satisfies_isSuccessor_iff(i,k) ∧
      rd_entry0_sat_l(k,b,p) ∧ JointCut_d(F,b,ξ,y,z)⟫

set_predicate Activation_d / morassTwoActivation_m (C κ F ξ q p j z) in M :=
  ⟪∃ y, rd_entry0_sat_l(j,y,q) ∧ BirthCut_d(C,κ,F,ξ,p,j,y,z)⟫

set_predicate TimedMark_d / morassTwoTimedMark_m (C κ F ξ q p t) in M :=
  ⟪∀ j z, rd_entry0_sat_l(j,z,t) ↔ Activation_d(C,κ,F,ξ,q,p,j,z)⟫

theoremₛ BirthCut_d.le (h : BirthCut_d C κ F ξ p j y z) : Le_d z y := by
  rcases h with ⟨rfl,_⟩|⟨_,_,_,_,_,_,c⟩
  · exact .inl rfl
  exact .inr c.1

theoremₛ BirthCut_d.unique (h : BirthCut_d C κ F ξ p j y z)
    (h' : BirthCut_d C κ F ξ p j y u)
    (Z : M.Models ZF) (ok : M.IsOrdinal κ) (oy : M.IsOrdinal y)
    (ap : Arrow_d κ ξ p) : z = u := by
  rcases h with ⟨rfl,all⟩|⟨i,k,_,first,s,e,c⟩
  · rcases h' with ⟨eq,_⟩|⟨_,_,_,f',r,_⟩
    · exact eq
    exact (f'.2 _ r.predecessor_mem
      (all _ (ok.transitive _ f'.1.index _ r.predecessor_mem))).elim
  rcases h' with ⟨_,all⟩|⟨_,_,_,f',r,v,d⟩
  · exact (first.2 _ s.predecessor_mem (all _ (ap.fn.bound_l e).1)).elim
  obtain rfl := first.unique f' Z ok
  obtain rfl := s.predecessor_eq Z.1 (ok.mem (ap.fn.bound_l e).1) r
  obtain rfl := ap.eq e v
  exact c.unique d Z oy

theoremₛ Timing.activate (ctx : Timing Z κ γ F N ξ q)
    (lk : M.IsLimitOrdinal κ) (plan : TerminalPlan_d κ θ γ Γ C)
    (clock : SlotClock_d C κ F ξ q p) (jy : Rd_entry_d j y q) :
    ∃ z, BirthCut_d C κ F ξ p j y z := by
  obtain ⟨_,_,_,aq⟩ := ctx.mark
  obtain ⟨i,first⟩ := plan.first_label Z lk (aq.fn.bound_l jy).1
  by_cases ne : ∃ k, M.mem k i
  · rcases Fine.ordinal_step Z (lk.1.mem first.1.index) ne with ⟨_,ki,s⟩|lim
    · obtain ⟨_,e⟩ := clock.1.get (lk.1.transitive _ first.1.index _ ki)
      obtain ⟨_,v⟩ := ctx.cut jy (clock.1.fn.bound_l e).2
      exact ⟨_,.inr ⟨_,_,_,first,s,e,v⟩⟩
    exact (first.no_limit plan lim).elim
  refine ⟨y,.inl ⟨rfl,?_⟩⟩
  intro l lκ
  rcases lk.1.compare_eq_l Z.1 first.1.index lκ with rfl|il|li
  · exact first.1
  · exact first.1.later plan il lκ
  exact (ne ⟨_,li⟩).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
