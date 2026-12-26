import MorassTwoLargeAtlas

/-! # Eliminating both terminal rows

The ancestor bound is a theorem of ZF. The proofs of the two
construction statements below also consume the native terminal
construction, in Constructible.MorassTwoBothRows.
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


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate AncestorLaw_d / morassTwoAncestorLaw_m () in M using I :=
  ⟪∀ D H θ w A, Formula.satisfies_isOrdinal_iff(H) → Diagram_d(D,H) →
    θ ∈ H → Formula.satisfies_isLimitOrdinal_iff(θ) → Cell_d(D,θ,w,A) →
    ∃ Q, Chain_d(D,θ,Q) ∧ Formula.satisfies_cardinalLessOrEqual_iff(w,Q)⟫

set_predicate PathLaw_d / morassTwoPathLaw_m () in M using I :=
  ⟪∀ ω θ D p q, Formula.satisfies_isOmega_iff(ω) → ω ∈ θ →
    Formula.satisfies_isRegularCardinal_iff(θ) → Diagram_d(D,θ) → Path_d(D,θ,p) → Path_d(D,θ,q) →
    (∀ k ∈ θ, ∃ i ∈ θ, k ∈ i ∧ TogetherFrom_d(D,p,q,i)) ∧
      (Same_d(p,q) ∨ Below_d(D,p,q) ∨ Below_d(D,q,p))⟫

set_predicate BothRows_d / morassTwoBothRows_m () in M using I :=
  ⟪∀ ω κ θ μ D U V Q, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    LargeAtlas_d(κ,θ,D,U,V,Q) →
    ∃ E A T F, Append_d(D,θ,E,μ,A) ∧ Append_d(U,κ,T,θ,F) ∧ System_d(κ,θ,μ,E,T)⟫

set_predicate LargeCriterion_d / morassTwoLargeCriterion_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    ((∃ D U V Q, LargeAtlas_d(κ,θ,D,U,V,Q)) ↔ ExistsTwo_d(κ,θ,μ))⟫

set_predicate LargeStatement_d / morassTwoLargeStatement_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ D U V Q, LargeAtlas_d(κ,θ,D,U,V,Q)⟫

end

def ancestorLaw : Sentence := ⟨morassTwoAncestorLaw_m,morassTwoAncestorLaw_m_freeClosed⟩

def pathLaw : Sentence := ⟨morassTwoPathLaw_m,morassTwoPathLaw_m_freeClosed⟩

def bothRows : Sentence := ⟨morassTwoBothRows_m,morassTwoBothRows_m_freeClosed⟩

def largeCriterion : Sentence := ⟨morassTwoLargeCriterion_m,morassTwoLargeCriterion_m_freeClosed⟩

def largeStatement : Sentence := ⟨morassTwoLargeStatement_m,morassTwoLargeStatement_m_freeClosed⟩

theoremₛ ancestorLaw_models (Z : M.Models ZF) : M.SatisfiesSentence ancestorLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoAncestorLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D H θ w A o d th l t
  exact ancestor_chain ⟨o,d⟩ th l t

theoremₛ ancestorLaw_derives : Derives ZF ancestorLaw :=
  of_models .extensionality fun _ => ancestorLaw_models

theoremₛ ancestorLaw_in_L_derives : Derives ZF (inL ancestorLaw) :=
  in_L _ fun _ h => ancestorLaw_models (lZF h)

theoremₛ pathLaw_models (h : M.Models ZFC) : M.SatisfiesSentence pathLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoPathLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω θ D p q hw wt reg d u v
  have b : Base Z ω θ := ⟨h,hw,wt,reg⟩
  exact ⟨fun _ => TogetherFrom_d.cofinal b d u v,compare_paths b d u v⟩

theoremₛ pathLaw_derives : Derives ZFC pathLaw :=
  of_models (.zf .extensionality) fun _ => pathLaw_models

theoremₛ pathLaw_in_L_derives : Derives ZF (inL pathLaw) :=
  in_L _ fun _ h => pathLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ largeStatement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence largeStatement ↔ ∀ ω κ θ, M.IsOmega ω → M.mem ω κ →
      M.IsRegularCardinal (pairs Z) κ → M.IsHartogsNumber (pairs Z) θ κ →
      ∃ D U V Q, LargeAtlas_d (pairs Z) κ θ D U V Q := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoLargeStatement_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
