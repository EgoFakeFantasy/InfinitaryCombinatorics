import MorassTwoColumnRows

/-! # When a projected limit admits its point rows

ZF gives an exact criterion and agreement on every old point.
With choice, boundedness of internal countable sequences suffices
at any limit. The boundedness hypothesis is internal to the model.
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


set_predicate ColumnLaw_d / morassTwoColumnLaw_m () in M :=
  ⟪∀ D N U V H L θ, ProjectionAt_d(D,N,U,V,H,L,θ) →
    ((∃ R, ColumnRows_d(D,U,V,H,θ,R)) ↔ AllMin_d(D,U,V,H,θ)) ∧
    ∀ R, ColumnRows_d(D,U,V,H,θ,R) → ∀ i ∈ H, ∀ a A, Cell_d(U,i,a,A) →
      ∀ x ∈ a, ∀ w B v T, Cell_d(D,x,w,B) → Cell_d(R,x,v,T) →
        v = w ∧ ∀ u, Label_d(D,x,u) → AtColumn_d(T,i,u,u)⟫

set_predicate BoundedColumnLaw_d / morassTwoBoundedColumnLaw_m () in M :=
  ⟪∀ ω D N U V H L θ, Formula.satisfies_isOmega_iff(ω) → BoundedOmega_d(ω,H) →
    ProjectionAt_d(D,N,U,V,H,L,θ) → ∃ R, ColumnRows_d(D,U,V,H,θ,R)⟫

def columnLaw : Sentence := ⟨morassTwoColumnLaw_m,morassTwoColumnLaw_m_freeClosed⟩

def boundedColumnLaw : Sentence :=
  ⟨morassTwoBoundedColumnLaw_m,morassTwoBoundedColumnLaw_m_freeClosed⟩

theoremₛ columnLaw_models (Z : M.Models ZF) : M.SatisfiesSentence columnLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoColumnLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U V H L θ h
  have g := (projectionAt_iff Z).mp h
  refine ⟨g.rows_iff,?_⟩
  intro R c i ih a A m x l w B v T d r
  obtain ⟨rfl,e⟩ := g.old c ih m l d r
  exact ⟨fun _ => Iff.rfl,e⟩

theoremₛ columnLaw_derives : Derives ZF columnLaw :=
  of_models .extensionality fun _ => columnLaw_models

theoremₛ columnLaw_in_L_derives : Derives ZF (inL columnLaw) :=
  in_L _ fun _ h => columnLaw_models (lZF h)

theoremₛ boundedColumnLaw_models (h : M.Models ZFC) : M.SatisfiesSentence boundedColumnLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoBoundedColumnLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω D N U V H L θ w b g
  exact ((projectionAt_iff Z).mp g).rows h w b

theoremₛ boundedColumnLaw_derives : Derives ZFC boundedColumnLaw :=
  of_models (.zf .extensionality) fun _ => boundedColumnLaw_models

theoremₛ boundedColumnLaw_in_L_derives : Derives ZF (inL boundedColumnLaw) :=
  in_L _ fun _ h => boundedColumnLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
