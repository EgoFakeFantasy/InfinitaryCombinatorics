import MorassTwoMarkCriterion

/-! # The stationary mark law in the object language

The equivalence is uniform in the stationary set. The completion
statement additionally records both old tables. Its proof consumes
the terminal construction in Constructible.MorassTwoMarkedCompletion.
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

set_predicate MarkLaw_d / morassTwoMarkLaw_m () in M using I :=
  ⟪∀ ω κ θ μ D U V L S, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    OpenProjection_d(κ,θ,D,U,V,L) → Oc_stationary_d(θ,S) →
    (LiftedLarge_d(κ,θ,D,U,V) ↔ StationaryMarks_d(D,U,V,κ,θ,S))⟫

set_predicate MarkedCompletion_d / morassTwoMarkedCompletion_m () in M using I :=
  ⟪∀ ω κ θ μ D U V L, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    OpenProjection_d(κ,θ,D,U,V,L) → ManyMarks_d(D,U,V,κ,θ) →
    ∃ R E A F B T C, InducedLimit_d(D,U,V,κ,θ,R,E,A) ∧
      Append_d(E,θ,F,μ,B) ∧ Append_d(U,κ,T,θ,C) ∧ Copies_d(κ,D,F) ∧
      System_d(κ,θ,μ,F,T)⟫

set_predicate MarkedConstruction_d / morassTwoMarkedConstruction_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ D U V L, OpenProjection_d(κ,θ,D,U,V,L) ∧ ManyMarks_d(D,U,V,κ,θ)⟫

end

def markLaw : Sentence := ⟨morassTwoMarkLaw_m,morassTwoMarkLaw_m_freeClosed⟩

def markedCompletion : Sentence :=
  ⟨morassTwoMarkedCompletion_m,morassTwoMarkedCompletion_m_freeClosed⟩

def markedConstruction : Sentence :=
  ⟨morassTwoMarkedConstruction_m,morassTwoMarkedConstruction_m_freeClosed⟩

theoremₛ markLaw_models (h : M.Models ZFC) : M.SatisfiesSentence markLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoMarkLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ D U V L S hw wk r ht hu a s
  exact ((openProjection_iff Z).mp a).large_iff_stationary ⟨h,hw,wk,r⟩ ht hu s

theoremₛ markLaw_derives : Derives ZFC markLaw :=
  of_models (.zf .extensionality) fun _ => markLaw_models

theoremₛ markLaw_in_L_derives : Derives ZF (inL markLaw) :=
  in_L _ fun _ h => markLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ markedConstruction_iff (Z : M.Models ZF) :
    M.SatisfiesSentence markedConstruction ↔ ∀ ω κ θ, M.IsOmega ω → M.mem ω κ →
      M.IsRegularCardinal (pairs Z) κ → M.IsHartogsNumber (pairs Z) θ κ →
      ∃ D U V L, OpenProjection_d (pairs Z) κ θ D U V L ∧ ManyMarks_d (pairs Z) D U V κ θ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoMarkedConstruction_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
