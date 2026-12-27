import MorassTwoStemDirected

/-! # The factor system of a horizontal arrow in ZF

Every intervening row has a unique prefix. All arrows preserving
prefixes are kept, with composition and factorization in both
directions. At limits they supply common last factors even for
arbitrary incoming arrows of the original diagram.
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

set_predicate StemCoverage_d / morassTwoStemCoverage_m (F κ ξ d b) in M :=
  ⟪∀ i j f g, Leg_d(F,i,b,f) → Leg_d(F,j,b,g) →
    ∃ r ∈ b, ∀ c ∈ b, r ∈ c → ∃ u w n,
      Leg_d(F,i,c,u) ∧ Leg_d(F,j,c,w) ∧ StemLeg_d(F,κ,ξ,d,c,b,n) ∧
        Product_d(u,n,f) ∧ Product_d(w,n,g)⟫

set_predicate StemFamily_d / morassTwoStemFamily_m (F κ ξ d) in M :=
  ⟪(∀ b, κ ∈ b → Le_d(b,ξ) →
      (∃ g, Stem_d(F,κ,ξ,d,b,g) ∧ ∀ h, Stem_d(F,κ,ξ,d,b,h) → Same_d(g,h)) ∧
      (∀ a ∈ b, κ ∈ a → ∃ m, StemLeg_d(F,κ,ξ,d,a,b,m)) ∧
      (Formula.satisfies_isLimitOrdinal_iff(b) → StemCoverage_d(F,κ,ξ,d,b))) ∧
    ∀ a b c m n r, Leg_d(F,a,b,m) → Leg_d(F,b,c,n) → Leg_d(F,a,c,r) →
      Product_d(m,n,r) → (StemLeg_d(F,κ,ξ,d,a,c,r) ↔
        StemLeg_d(F,κ,ξ,d,a,b,m) ∧ StemLeg_d(F,κ,ξ,d,b,c,n))⟫

set_predicate StemLaw_d / morassTwoStemLaw_m () in M :=
  ⟪∀ F N κ ξ d, Formula.satisfies_isOrdinal_iff(N) → Diagram_d(F,N) → ξ ∈ N →
    Leg_d(F,κ,ξ,d) → StemFamily_d(F,κ,ξ,d)⟫

def stemLaw : Sentence := ⟨morassTwoStemLaw_m,morassTwoStemLaw_m_freeClosed⟩

theoremₛ stem_family (st : Stage Z F N) (ξn : M.mem ξ N) (d₀ : Leg_d F κ ξ d) :
    StemFamily_d F κ ξ d := by
  constructor
  · intro b kb bξ
    obtain ⟨_,v⟩ := Stem_d.exists_at st ξn d₀ kb bξ
    refine ⟨⟨_,v,fun _ w => v.unique w st ξn d₀⟩,?_,?_⟩
    · intro a ab ka
      obtain ⟨_,_,_,p,_⟩ := v.factor st ξn ka ab
      exact ⟨_,p⟩
    intro lim i j f g l m
    obtain ⟨_,rb,u⟩ := v.common st ξn lim l m
    exact ⟨_,rb,fun _ cb rc => u _ rc cb⟩
  intro a b c m n r l u w z
  exact ⟨fun p => p.split st ξn l u z,fun h => h.1.compose h.2 st ξn d₀ w z⟩

theoremₛ stemLaw_models (Z : M.Models ZF) : M.SatisfiesSentence stemLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoStemLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  exact fun _ _ _ _ _ o diag => stem_family (show Stage Z _ _ from ⟨o,diag⟩)

theoremₛ stemLaw_derives : Derives ZF stemLaw :=
  of_models .extensionality fun _ => stemLaw_models

theoremₛ stemLaw_in_L_derives : Derives ZF (inL stemLaw) :=
  in_L _ fun _ h => stemLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
