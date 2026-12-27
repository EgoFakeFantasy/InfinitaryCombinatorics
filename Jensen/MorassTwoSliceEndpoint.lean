import MorassTwoSlicePlan

/-! # Prescribing the terminal order at κ

The same graph gives a κ-small plan before κ and a κ⁺-small plan including
κ. Its last ordinal is exactly δ, with no restriction on the cofinality of δ.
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

set_predicate TerminalPlan_d / morassTwoTerminalPlan_m (κ θ δ Γ B) in M :=
  ⟪Formula.satisfies_isSuccessor_iff(Γ,κ) ∧ OrdinalPlan_d(κ,κ,B) ∧
    OrdinalPlan_d(θ,Γ,B) ∧ ∃ C, Cell_d(B,κ,δ,C)⟫

theoremₛ SliceTable.terminal (ctx : SliceTable Z δ r Γ B) (base : Base Z ω κ)
    (ot : M.IsOrdinal θ) (kt : M.mem κ θ) (dt : M.mem δ θ) (s : M.SuccessorOf Γ κ)
    (rr : Fn0_d δ κ r) (inj : ∀ x y z, Rd_entry_d x z r → Rd_entry_d y z r → x = y) :
    TerminalPlan_d κ θ δ Γ B := by
  have kg := s.predecessor_mem
  have below := ctx.below base.ord kg
  have small : NarrowLevels_d B κ κ := by
    intro i ik a A c
    obtain ⟨_,_,p⟩ := (below.read _ ik _ _ c).1
    exact p.narrow base rr inj ik
  obtain ⟨b,C,ck⟩ := ctx.rows.cell kg
  obtain ⟨_,_,q⟩ := (ctx.read _ kg _ _ ck).1
  obtain ⟨_,a⟩ := RankSlice_d.all Z ctx.od rr
  obtain rfl := (q.unique Z a).2.1
  refine ⟨s,below.plan (fun _ m => m) small,ctx.plan ?_ ?_,C,ck⟩
  · intro i ig
    rcases pred_cases Z s ig with rfl|ik
    · exact kt
    exact ot.transitive _ kt _ ik
  intro i ig w A c
  rcases pred_cases Z s ig with rfl|ik
  · exact (ctx.rows.eq kg ck c).1 ▸ dt
  exact ot.transitive _ kt _ (small _ ik _ _ c)

theoremₛ terminal_plan (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (dt : M.mem δ θ) : ∃ Γ B, TerminalPlan_d κ θ δ Γ B := by
  obtain ⟨kt,_⟩ := base.next ht
  obtain ⟨Γ,o,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) base.ord
  obtain ⟨r,fn,inj⟩ := (ht.2 _ (ht.1.mem dt)).mp dt
  obtain ⟨B,v⟩ := SliceTable.make Z (ht.1.mem dt) r o
  exact ⟨Γ,B,v.terminal base ht.1 kt dt s (fn0_of_function_l (ZF.modelsKP Z) fn) inj⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
