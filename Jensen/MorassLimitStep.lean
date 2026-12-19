import MorassLimitRow

/-! # The limit construction as a theorem of ZF

The new width is the order type of the specified path family. All
quantifiers, including the subsets in the minimum test, are internal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Family_d / family_m (D h P) in M :=
  ⟪(∃ p, p ∈ P) ∧ (∀ p ∈ P, Path_d(D,h,p)) ∧
    (∀ p q, q ∈ P → Path_d(D,h,p) → Below_d(D,p,q) → p ∈ P) ∧
    (∀ p ∈ P, ∀ q ∈ P, Same_d(p,q) ∨ Below_d(D,p,q) ∨ Below_d(D,q,p)) ∧
    ∀ A, Formula.satisfies_subset_iff(A,P) → (∃ p, p ∈ A) →
      ∃ p ∈ A, ∀ q ∈ A, UnderPath_d(D,p,q)⟫

set_predicate Enumeration_d / enumeration_m (D P T w) in M :=
  ⟪fn0_sat_l(P,w,T) ∧ (∀ x ∈ w, ∃ p ∈ P, rd_entry0_sat_l(p,x,T)) ∧
    (∀ p q x, rd_entry0_sat_l(p,x,T) → rd_entry0_sat_l(q,x,T) → Same_d(p,q)) ∧
    ∀ p q x y, rd_entry0_sat_l(p,x,T) → rd_entry0_sat_l(q,y,T) →
      (Below_d(D,p,q) ↔ x ∈ y)⟫

set_predicate LimitStep_d / limitStep_m () in M :=
  ⟪∀ D h P, Formula.satisfies_isLimitOrdinal_iff(h) → Diagram_d(D,h) →
    Family_d(D,h,P) → Room_d(D,h,P) →
    ∃ w T A, Enumeration_d(D,P,T,w) ∧ Row_d(D,h,w,A) ∧
      ∀ i f, rd_entry0_sat_l(i,f,A) ↔ Gate_d(D,h,P,T,w,i,f)⟫

def limitStep : Sentence := ⟨limitStep_m,limitStep_m_freeClosed⟩

theoremₛ limitStep_models (Z : M.Models ZF) : M.SatisfiesSentence limitStep := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (limitStep_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D h P l d a r
  obtain ⟨ne,path,closed,cmp,min⟩ := a
  have line : Line Z D h P := ⟨⟨⟨l.1,d⟩,l⟩,ne,fun {_} m => path _ m,
    fun {_ _} m => closed _ _ m,fun {_ _} m n => cmp _ m _ n,min⟩
  obtain ⟨T,w,b⟩ := line.enumerate
  have ext : Extension Z D h P T w := ⟨b,r⟩
  obtain ⟨A,row,read⟩ := ext.build
  exact ⟨w,T,A,⟨b.fn,fun _ m => b.preimage m,fun _ _ _ m n => b.inj m n,
    fun _ _ _ _ m n => b.order m n⟩,row,read⟩

theoremₛ limitStep_derives : Derives ZF limitStep :=
  of_models .extensionality fun _ => limitStep_models

theoremₛ limitStep_in_L_derives : Derives ZF (inL limitStep) :=
  in_L _ fun _ h => limitStep_models (lZF h)

end InfinitaryCombinatorics.Jensen.Morass
