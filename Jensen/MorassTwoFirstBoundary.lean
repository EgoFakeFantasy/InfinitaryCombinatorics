import MorassTwoClimbing
import MorassTwoLocalLaw

/-! # Initial ranks and the first boundary in the object language

Construction of all ranks below θ in every induced diagram uses the
direct horizontal row, not any high path hypothesis. At θ the exact
condition changes to the existence of a single climbing mark.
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

theoremₛ AtTop.initial (ctx : AtTop Z κ θ D U V L) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (m : M.mem β θ) :
    Reachable_d (pairs Z) κ θ β := by
  obtain ⟨R,E,A,g⟩ := ctx.induce_regular base
  have c : PanelLimit Z D κ U V κ L θ R E := ⟨⟨ctx.toLimitProjection,g.1⟩,g.2.1⟩
  obtain ⟨p,h,_⟩ := initial_path (base.next ht).2 c.diagram (ctx.panel_bounds base ht g).2.2 m
  exact ⟨D,U,V,L,R,E,A,p,(openProjection_iff Z).mpr ctx,g,h⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate FirstBoundary_d / morassTwoFirstBoundary_m () in M using I :=
  ⟪∀ ω κ θ S, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → Oc_stationary_d(θ,S) →
    (ClimbingMark_d(κ,θ,S) ↔ Reachable_d(κ,θ,θ))⟫

set_predicate InitialRanks_d / morassTwoInitialRanks_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∀ β ∈ θ, Reachable_d(κ,θ,β)⟫

end

def firstBoundary : Sentence := ⟨morassTwoFirstBoundary_m,morassTwoFirstBoundary_m_freeClosed⟩

def initialRanks : Sentence := ⟨morassTwoInitialRanks_m,morassTwoInitialRanks_m_freeClosed⟩

theoremₛ firstBoundary_models (h : M.Models ZFC) : M.SatisfiesSentence firstBoundary := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoFirstBoundary_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ S hw wk reg ht stat
  exact climbing_iff (Z := Z) (ω := ω) ⟨h,hw,wk,reg⟩ ht stat

theoremₛ firstBoundary_derives : Derives ZFC firstBoundary :=
  of_models (.zf .extensionality) fun _ => firstBoundary_models

theoremₛ initialRanks_iff (Z : M.Models ZF) :
    M.SatisfiesSentence initialRanks ↔ ∀ ω κ θ, M.IsOmega ω → M.mem ω κ →
      M.IsRegularCardinal (pairs Z) κ → M.IsHartogsNumber (pairs Z) θ κ →
      ∀ β, M.mem β θ → Reachable_d (pairs Z) κ θ β := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoInitialRanks_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
