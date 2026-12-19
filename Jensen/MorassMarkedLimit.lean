import MorassTransport

/-! # Intermediate extension at an arbitrary limit below κ

The hypotheses are on the marks and their projections in the old
diagram. No regularity of the limit, or choice of its cofinality,
is required.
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
set_predicate MarkedLimit_d / markedLimit_m () in M using I :=
  ⟪∀ ω κ D h Q l, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    Formula.satisfies_isLimitOrdinal_iff(h) → h ∈ κ →
    Formula.satisfies_isSuccessor_iff(l,h) → Diagram_d(D,h) →
    NarrowLevels_d(D,h,κ) → Chain_d(D,h,Q) → Few_d(κ,Q) →
    OrderedMarks_d(D,Q) → StableMarks_d(D,h,Q) → CofinalJumps_d(D,h,Q) →
    ∃ E w A P T, Append_d(D,h,E,w,A) ∧ Diagram_d(E,l) ∧ NarrowLevels_d(E,l,κ) ∧
      Closure_d(D,h,Q,P) ∧ Enumeration_d(D,P,T,w) ∧ Carries_d(D,P,T,A)⟫

def markedLimit : Sentence := ⟨markedLimit_m,markedLimit_m_freeClosed⟩

theoremₛ markedLimit_models (H : M.Models ZFC) : M.SatisfiesSentence markedLimit := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (markedLimit_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D h Q l hw wk reg lim hk s d width chain size ord stable jumps
  obtain ⟨E,w,A,P,T,a,stage,r⟩ :=
    chain.intermediate ⟨⟨lim.1,d⟩,lim⟩ ⟨H,hw,wk,reg⟩ hk width size ord stable jumps s
  exact ⟨E,w,A,P,T,a,stage.diag,r⟩

theoremₛ markedLimit_derives : Derives ZFC markedLimit :=
  of_models (.zf .extensionality) fun _ => markedLimit_models

theoremₛ markedLimit_in_L_derives : Derives ZF (inL markedLimit) :=
  in_L _ fun _ h => markedLimit_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
