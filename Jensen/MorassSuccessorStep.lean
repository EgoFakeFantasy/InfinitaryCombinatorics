import MorassFinite

/-! # Successor extension at any prescribed cut

The existing rows are unchanged. Any cut below the previous width
is possible, and its image is exactly that width.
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
set_predicate SuccessorStep_d / successorStep_m () in M using I :=
  ⟪∀ ω κ D k h l u B d, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Formula.satisfies_isSuccessor_iff(h,k) →
    Formula.satisfies_isSuccessor_iff(l,h) → Formula.satisfies_isOrdinal_iff(h) →
    Diagram_d(D,h) → NarrowLevels_d(D,h,κ) → Cell_d(D,k,u,B) → d ∈ u →
    ∃ E w A g, Append_d(D,h,E,w,A) ∧ Diagram_d(E,l) ∧ NarrowLevels_d(E,l,κ) ∧
      (Straighten_d(D,h) → Straighten_d(E,l)) ∧ Map_d(E,k,h,g) ∧ Fixed_d(d,g) ∧ rd_entry0_sat_l(d,u,g) ∧ u ∈ w⟫

def successorStep : Sentence := ⟨successorStep_m,successorStep_m_freeClosed⟩

theoremₛ successorStep_models (H : M.Models ZFC) : M.SatisfiesSentence successorStep := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (successorStep_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D k h l u B d hw wk reg s t o diag width c du
  have ctx : Stage Z D h := ⟨o,diag⟩
  obtain ⟨E,w,A,g,a,r,h'⟩ := ctx.successor ⟨H,hw,wk,reg⟩ s t width c du
  exact ⟨E,w,A,g,a,r.diag,h'⟩

theoremₛ successorStep_derives : Derives ZFC successorStep :=
  of_models (.zf .extensionality) fun _ => successorStep_models

theoremₛ successorStep_in_L_derives : Derives ZF (inL successorStep) :=
  in_L _ fun _ h => successorStep_models (js_zfc_l (lZF h) (h.2 _ .constructible))

variable (I : kpair_convention_l.Interpretation M) in
set_predicate FiniteRuns_d / finiteRuns_m () in M using I :=
  ⟪∀ ω κ R n, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → n ∈ ω → Run_d(κ,R,n)⟫

def finiteRuns : Sentence := ⟨finiteRuns_m,finiteRuns_m_freeClosed⟩

theoremₛ finiteRuns_models (H : M.Models ZFC) : M.SatisfiesSentence finiteRuns := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (finiteRuns_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ R n hw wk reg nw
  exact Base.run (Z := Z) ⟨H,hw,wk,reg⟩ R nw

theoremₛ finiteRuns_derives : Derives ZFC finiteRuns :=
  of_models (.zf .extensionality) fun _ => finiteRuns_models

theoremₛ finiteRuns_in_L_derives : Derives ZF (inL finiteRuns) :=
  in_L _ fun _ h => finiteRuns_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
