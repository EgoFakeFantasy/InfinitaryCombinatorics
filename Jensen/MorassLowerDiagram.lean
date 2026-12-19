import MorassSchedule
import MorassCofinal

/-! # A single lower diagram for every height at most κ

Each successor honors a legal cut if one has been prescribed.
At each row all requested maps are included together if some legal
row over the prefix includes them together. The theorem makes no
assertion about the number of cofinal branches.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LowerDiagram_d / lowerDiagram_m () in M using I :=
  ⟪∀ ω κ l R S, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Formula.satisfies_isOrdinal_iff(l) →
    Formula.satisfies_subset_iff(l,κ) →
    ∃ D, Diagram_d(D,l) ∧ NarrowLevels_d(D,l,κ) ∧ Inclusions_d(D,l) ∧
      Policy_d(R,D,l) ∧ ∀ j ∈ l, Realized_d(κ,R,S,D,j)⟫

def lowerDiagram : Sentence := ⟨lowerDiagram_m,lowerDiagram_m_freeClosed⟩

theoremₛ lowerDiagram_models (H : M.Models ZFC) : M.SatisfiesSentence lowerDiagram := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (lowerDiagram_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ l R S hw wk reg o sub
  obtain ⟨D,ctx,a⟩ := Base.lower_diagram (Z := Z) ⟨H,hw,wk,reg⟩ R S o sub
  exact ⟨D,ctx.diag,a⟩

theoremₛ lowerDiagram_derives : Derives ZFC lowerDiagram :=
  of_models (.zf .extensionality) fun _ => lowerDiagram_models

theoremₛ lowerDiagram_in_L_derives : Derives ZF (inL lowerDiagram) :=
  in_L _ fun _ h => lowerDiagram_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
