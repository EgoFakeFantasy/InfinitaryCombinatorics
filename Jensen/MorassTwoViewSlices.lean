import MorassTwoPlanView

/-! # A common terminal diagram for all suborders

The ranks and the diagram of the larger ordinal are chosen first.
Pulling the same rank function back along any order embedding produces
a smaller diagram and a cartesian map with exactly the given last value.
No bound on the source needs to be postulated.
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

set_predicate FullPlan_d / morassTwoFullPlan_m (κ θ γ Γ C) in M :=
  ⟪TerminalPlan_d(κ,θ,γ,Γ,C) ∧ ∀ δ m, Formula.satisfies_isOrdinal_iff(δ) →
    Arrow_d(δ,γ,m) → δ ∈ θ ∧ ∃ B J, TerminalPlan_d(κ,θ,δ,Γ,B) ∧
      PlanView_d(B,C,Γ,J) ∧ rd_entry0_sat_l(κ,m,J)⟫

theoremₛ full_plan (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (gt : M.mem γ θ) : ∃ Γ C, FullPlan_d κ θ γ Γ C := by
  have kp := ZF.modelsKP Z
  obtain ⟨kt,_⟩ := base.next ht
  obtain ⟨Γ,o,h⟩ := KP.ordinal_successor_l kp base.ord
  obtain ⟨s,fn,inj⟩ := (ht.2 _ (ht.1.mem gt)).mp gt
  have v := fn0_of_function_l kp fn
  obtain ⟨C,dst⟩ := SliceTable.make Z (ht.1.mem gt) s o
  refine ⟨Γ,C,dst.terminal base ht.1 kt gt h v inj,?_⟩
  intro δ m od am
  obtain ⟨r,fnr,read⟩ := ZF.exists_compositionFunction Z (pairs Z) (fn0_function_l kp am.fn) fn
  have u := fn0_of_function_l kp fnr
  have mul : Product_d m s r := fun _ _ _ e d => (read _ _).mpr ⟨(am.fn.bound_l e).1,_,e,d⟩
  have uniq (x y z) (a : Rd_entry_d x z r) (b : Rd_entry_d y z r) : x = y := by
    obtain ⟨_,_,e,d⟩ := (read _ _).mp a
    obtain ⟨_,_,k,l⟩ := (read _ _).mp b
    obtain rfl := inj _ _ _ d l
    exact am.inj Z od e k
  have dt := (ht.2 _ od).mpr ⟨r,fnr,uniq⟩
  obtain ⟨B,src⟩ := SliceTable.make Z od r o
  obtain ⟨J,view,entry⟩ := src.view dst am u v mul h.predecessor_mem
  exact ⟨dt,B,J,src.terminal base ht.1 kt dt h u uniq,view,entry⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
