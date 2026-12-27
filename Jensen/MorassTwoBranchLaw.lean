import MorassTwoBranchExtension

/-! # Object theorems for horizontal branching

The proof on a given limit diagram takes place in ZF. For a tower
with a last row, ZFC supplies a longer diagram inside the same model.
Both statements also relativize to the constructible universe over ZF.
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

set_predicate BranchLaw_d / morassTwoBranchLaw_m () in M :=
  ⟪∀ D N U H, Formula.satisfies_isLimitOrdinal_iff(N) → Diagram_d(D,N) →
    Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) → NarrowLevels_d(U,H,N) →
    ∀ j ∈ H, BranchAction_d(D,U,j)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TowerBranchLaw_d / morassTwoTowerBranchLaw_m () in M using I :=
  ⟪∀ ω κ D U j, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → TowerAt_d(κ,D,U,j) → BranchAction_d(D,U,j)⟫

def branchLaw : Sentence := ⟨morassTwoBranchLaw_m,morassTwoBranchLaw_m_freeClosed⟩

def towerBranchLaw : Sentence :=
  ⟨morassTwoTowerBranchLaw_m,morassTwoTowerBranchLaw_m_freeClosed⟩

theoremₛ branchLaw_models (Z : M.Models ZF) : M.SatisfiesSentence branchLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoBranchLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U H ln d oh s bound _ jh
  have ctx : UpperDiagram Z D N U H := ⟨⟨ln.1,d⟩,oh,s,bound⟩
  exact ctx.branch_action ln jh

theoremₛ branchLaw_derives : Derives ZF branchLaw :=
  of_models .extensionality fun _ => branchLaw_models

theoremₛ branchLaw_in_L_derives : Derives ZF (inL branchLaw) :=
  in_L _ fun _ h => branchLaw_models (lZF h)

theoremₛ towerBranchLaw_models (h : M.Models ZFC) : M.SatisfiesSentence towerBranchLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoTowerBranchLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro _ _ _ _ _ hw wk reg top
  exact top.branch_action ⟨h,hw,wk,reg⟩

theoremₛ towerBranchLaw_derives : Derives ZFC towerBranchLaw :=
  of_models (.zf .extensionality) fun _ => towerBranchLaw_models

theoremₛ towerBranchLaw_in_L_derives : Derives ZF (inL towerBranchLaw) :=
  in_L _ fun _ h => towerBranchLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
