import MorassPatchComparison

/-! # Terminal extension from local comparisons

The only comparisons assumed are along repetitions of a chart's
anchor. Joint occurrences do not need prescribed heights.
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
set_predicate LocalTop_d / localTop_m () in M using I :=
  ⟪∀ ω κ θ D R S, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Diagram_d(D,κ) → NarrowLevels_d(D,κ,κ) → LocalCharts_d(D,κ,R,S) →
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(S,κ) →
    ∃ E A, Append_d(D,κ,E,θ,A) ∧ Simplified_d(κ,θ,E)⟫

def localTop : Sentence := ⟨localTop_m,localTop_m_freeClosed⟩

theoremₛ localTop_models (H : M.Models ZFC) : M.SatisfiesSentence localTop := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (localTop_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ D R S hw wk reg ht d width r big
  have base : Base Z ω κ := ⟨H,hw,wk,reg⟩
  have ne : ∃ t, M.mem t S := Classical.byContradiction fun no =>
    big (ZF.exists_inclusionInjection Z (pairs Z) fun _ m => (no ⟨_,m⟩).elim)
  exact (r.directed (Z := Z) ⟨⟨base.ord,d⟩,base.lim⟩ ne).complete base ht d width big

theoremₛ localTop_derives : Derives ZFC localTop :=
  of_models (.zf .extensionality) fun _ => localTop_models

theoremₛ localTop_in_L_derives : Derives ZF (inL localTop) :=
  in_L _ fun _ h => localTop_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
