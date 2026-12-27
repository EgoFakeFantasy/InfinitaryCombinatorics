import MorassTwoMarkTable

/-! # A single table for all the marked amalgamations

The gap test characterizes existence with the prescribed
cut convention. Ordinary commuting squares alone need not
satisfy the test. The table selects compatible answers at
every key and has no entries on other keys.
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

set_predicate AllMarks_d / morassTwoAllMarks_m (u w α m) in M :=
  ⟪(∃ R, MarkTable_d(u,w,α,m,R)) ∧
    ∀ σ β f t, Formula.satisfies_isOrdinal_iff(σ) → Formula.satisfies_isOrdinal_iff(β) →
    (∀ z ∈ β, z ∈ α) → Arrow_d(σ,u,f) → Arrow_d(σ,β,t) →
    (FitsMarks_d(m,f,t) ↔ ∃ g, CleanMarks_d(u,β,w,m,f,t,g)) ∧
    ∀ g, CleanMarks_d(u,β,w,m,f,t,g) → ∀ x z y,
      rd_entry0_sat_l(x,y,m) → rd_entry0_sat_l(z,y,g) →
      ∃ i, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,z,t)⟫

theoremₛ Roomy_d.all_marks (a : Roomy_d u w α m)
    (Z : M.Models ZF) (ou : M.IsOrdinal u) (ow : M.IsOrdinal w) :
    AllMarks_d u w α m := by
  refine ⟨a.table Z ou ow,?_⟩
  intro σ β f t os ob ba old new
  have ctx : MarkSpan Z σ u β f t := ⟨os,ou,ob,old,new⟩
  exact ⟨ctx.clean_iff ow ba a,fun _ g _ _ _ => ctx.intersection ow a.1 g⟩

set_predicate AmalgamLaw_d / morassTwoAmalgamLaw_m () in M :=
  ⟪∀ u w α m, Formula.satisfies_isOrdinal_iff(u) → Formula.satisfies_isOrdinal_iff(w) →
    Roomy_d(u,w,α,m) → AllMarks_d(u,w,α,m) ∧
    ∀ R, MarkTable_d(u,w,α,m,R) → ∀ i σ β f t j δ γ a b g h z y l x,
      TrackCode_d(i,σ,β,f,t) → TrackCode_d(j,δ,γ,a,b) →
      rd_entry0_sat_l(i,g,R) → rd_entry0_sat_l(j,h,R) →
      rd_entry0_sat_l(z,y,g) → rd_entry0_sat_l(z,l,h) →
      MarkCut_d(u,f,t,z,x) → MarkCut_d(u,a,b,z,x) → Same_d(y,l)⟫

def amalgamLaw : Sentence := ⟨morassTwoAmalgamLaw_m,morassTwoAmalgamLaw_m_freeClosed⟩

theoremₛ amalgamLaw_models (Z : M.Models ZF) : M.SatisfiesSentence amalgamLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro h
  apply (morassTwoAmalgamLaw_sat_l Z.1 (⟨Fin.elim0,h⟩ : Env M 0)).mpr
  intro _ _ _ _ ou ow a
  refine ⟨a.all_marks Z ou ow,?_⟩
  intro _ p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact p.shared Z ow

theoremₛ amalgamLaw_derives : Derives ZF amalgamLaw :=
  of_models .extensionality fun _ => amalgamLaw_models

theoremₛ amalgamLaw_in_L_derives : Derives ZF (inL amalgamLaw) :=
  in_L _ fun _ h => amalgamLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
