import MorassTwoAlternateStep

/-! # A gap criterion in an ordinary morass diagram

The criterion uses the full domain of an alternative map. It holds
already in ZF, without a terminal width or a regular cardinal.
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

theoremₛ alternate_iff (st : Stage Z D N) (jn : M.mem j N) (m : Map_d D i j f) :
    ArrowGap_d f x ↔ ∃ g, Map_d D i j g ∧ Alternate_d f g x := by
  refine ⟨alternatives st jn _ _ _ m,?_⟩
  rintro ⟨_,u,y,xy,p,h⟩
  obtain ⟨z,xz⟩ := st.get jn u (st.bounds jn m xy).1
  exact ⟨y,xy,z,h _ _ xz,fun _ l _ e => (st.strict jn u (p _ l _ e) xz).mp l⟩

set_predicate AlternateLaw_d / morassTwoAlternateLaw_m () in M :=
  ⟪∀ D N, Formula.satisfies_isOrdinal_iff(N) → Diagram_d(D,N) →
    ∀ j ∈ N, ∀ i f x, Map_d(D,i,j,f) →
      (ArrowGap_d(f,x) ↔ ∃ g, Map_d(D,i,j,g) ∧ Alternate_d(f,g,x))⟫

def alternateLaw : Sentence := ⟨morassTwoAlternateLaw_m,morassTwoAlternateLaw_m_freeClosed⟩

theoremₛ alternateLaw_models (Z : M.Models ZF) : M.SatisfiesSentence alternateLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoAlternateLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N o d j jn i g x m
  exact alternate_iff (show Stage Z D N from ⟨o,d⟩) jn m

theoremₛ alternateLaw_derives : Derives ZF alternateLaw :=
  of_models .extensionality fun _ => alternateLaw_models

theoremₛ alternateLaw_in_L_derives : Derives ZF (inL alternateLaw) :=
  in_L _ fun _ h => alternateLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
