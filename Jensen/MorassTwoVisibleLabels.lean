import MorassTwoPieceBound

/-! # First appearance of a label in a terminal plan

Visibility increases along the plan. Continuity rules out first
appearance at a nonzero limit, even when the label itself is a
limit ordinal.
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

set_predicate InPlan_d / morassTwoInPlan_m (C κ i j) in M :=
  ⟪∃ u, Edge_d(C,i,u,κ,j)⟫

set_predicate FirstPlan_d / morassTwoFirstPlan_m (C κ i j) in M :=
  ⟪InPlan_d(C,κ,i,j) ∧ ∀ k ∈ i, ¬ InPlan_d(C,κ,k,j)⟫

theoremₛ InPlan_d.index (h : InPlan_d C κ i j) : M.mem i κ := by
  obtain ⟨_,_,p,_⟩ := h
  exact p.1

theoremₛ InPlan_d.read (h : InPlan_d C κ i j) (plan : TerminalPlan_d κ θ γ Γ C)
    (m : Map_d C i κ t) : ∃ l, Rd_entry_d l j t := by
  obtain ⟨_,_,p,e⟩ := h
  obtain rfl := plan.2.2.1.unique plan.1.predecessor_mem p m
  exact ⟨_,e⟩

theoremₛ InPlan_d.later (h : InPlan_d C κ i j) (plan : TerminalPlan_d κ θ γ Γ C)
    (ik : M.mem i k) (kk : M.mem k κ) : InPlan_d C κ k j := by
  obtain ⟨_,_,p,e⟩ := h
  have s := plan.2.2.1
  have last := plan.1.predecessor_mem
  have kg := s.1.transitive _ last _ kk
  obtain ⟨_,_,ci⟩ := s.rows.cell (s.1.transitive _ last _ p.1)
  obtain ⟨_,_,ck⟩ := s.rows.cell kg
  obtain ⟨_,c⟩ := plan.2.2.2
  obtain ⟨_,u⟩ := s.leg kg ik
  obtain ⟨_,v⟩ := s.leg last kk
  obtain ⟨_,_,out⟩ := (s.product last u v p).middle (s.arrow kg ci ck u).fn
    (s.arrow last ck c v).fn (s.arrow last ci c p).fn e
  exact ⟨_,_,v,out⟩

theoremₛ FirstPlan_d.unique (h : FirstPlan_d C κ i j) (h' : FirstPlan_d C κ k j)
    (Z : M.Models ZF) (ok : M.IsOrdinal κ) : i = k := by
  rcases ok.compare_eq_l Z.1 h.1.index h'.1.index with e|l|l
  · exact e
  · exact (h'.2 _ l h.1).elim
  exact (h.2 _ l h'.1).elim

theoremₛ FirstPlan_d.no_limit (h : FirstPlan_d C κ i j) (plan : TerminalPlan_d κ θ γ Γ C)
    (lim : M.IsLimitOrdinal i) : False := by
  obtain ⟨⟨_,_,p,e⟩,past⟩ := h
  have s := plan.2.2.1
  have last := plan.1.predecessor_mem
  have ig := s.1.transitive _ last _ p.1
  obtain ⟨_,_,ci⟩ := s.rows.cell ig
  obtain ⟨_,c⟩ := plan.2.2.2
  obtain ⟨_,_,_,u,f'⟩ := s.covers ig lim ci ((s.arrow last ci c p).fn.bound_l e).1
  have kk := (s.1.mem last).transitive _ p.1 _ u.1
  obtain ⟨_,v⟩ := s.leg last kk
  exact past _ u.1 ⟨_,_,v,s.product last u p v _ _ _ f' e⟩

theoremₛ TerminalPlan_d.first_label (plan : TerminalPlan_d κ θ γ Γ C)
    (Z : M.Models ZF) (lk : M.IsLimitOrdinal κ) (jg : M.mem j γ) :
    ∃ i, FirstPlan_d C κ i j := by
  obtain ⟨_,c⟩ := plan.2.2.2
  obtain ⟨_,_,_,p,e⟩ := plan.2.2.1.covers plan.1.predecessor_mem lk c jg
  obtainₛ S, read := ⟪i ∈ κ | InPlan_d(C,κ,i,j)⟫
  obtain ⟨_,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨_,(read _).mpr ⟨p.1,_,_,p,e⟩⟩
  exact ⟨_,((read _).mp m).2,fun _ l h => min _ ((read _).mpr ⟨h.index,h⟩) l⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
