import MorassTwoReferenceTests

/-! # Object laws for stationary comparison and single marks

The comparison and the local equivalence are theorems of ZFC alone.
In the constructible universe a reference diagram exists at every
required height. It is an ordinary gap-one morass.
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

theoremₛ Position_d.equal_iff (left : Position_d D θ p β) (right : Position_d F θ q γ)
    (base : Base Z ω θ) (d : Diagram_d D θ) (e : Diagram_d F θ)
    (n : NarrowLevels_d D θ θ) (m : NarrowLevels_d F θ θ) :
    ClubEQ_d θ p q ↔ β = γ := by
  refine ⟨?_,left.club_eq right base d e n m⟩
  rintro ⟨C,c,h⟩
  have a : ClubLE_d θ p q := ⟨C,c,fun _ l _ _ u v => .inl (h _ l _ _ u v)⟩
  have b : ClubLE_d θ q p := ⟨C,c,fun _ l _ _ u v => .inl (h _ l _ _ v u).symm⟩
  exact ((left.club_iff right base d e n m).mp a).antisymm Z (right.ordinal Z)
    ((right.club_iff left base e d m n).mp b)

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate RankOrderLaw_d / morassTwoRankOrderLaw_m () in M using I :=
  ⟪∀ ω θ D F p q β γ, Formula.satisfies_isOmega_iff(ω) → ω ∈ θ →
    Formula.satisfies_isRegularCardinal_iff(θ) → Diagram_d(D,θ) → Diagram_d(F,θ) →
    NarrowLevels_d(D,θ,θ) → NarrowLevels_d(F,θ,θ) → Position_d(D,θ,p,β) → Position_d(F,θ,q,γ) →
    (OftenLE_d(θ,p,q) ↔ Le_d(β,γ)) ∧ (ClubLE_d(θ,p,q) ↔ Le_d(β,γ)) ∧
    (ClubEQ_d(θ,p,q) ↔ Same_d(β,γ))⟫

set_predicate SingleMarkLaw_d / morassTwoSingleMarkLaw_m () in M using I :=
  ⟪∀ ω κ θ S G q β, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Oc_stationary_d(θ,S) → Diagram_d(G,θ) → NarrowLevels_d(G,θ,θ) → Position_d(G,θ,q,β) →
    (LocalTest_d(κ,θ,S,q) ↔ Reachable_d(κ,θ,β))⟫

set_predicate ReferenceLaw_d / morassTwoReferenceLaw_m () in M using I :=
  ⟪∀ ω κ θ μ S G, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Oc_stationary_d(θ,S) → Simplified_d(θ,μ,G) →
    (ReferenceTests_d(κ,θ,μ,S,G) ↔ UnboundedRanks_d(κ,θ,μ))⟫

set_predicate LocalSuccess_d / morassTwoLocalSuccess_m (κ θ μ) in M using I :=
  ⟪∃ S G, Oc_stationary_d(θ,S) ∧ Simplified_d(θ,μ,G) ∧ ReferenceTests_d(κ,θ,μ,S,G)⟫

set_predicate LocalGoal_d / morassTwoLocalGoal_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    LocalSuccess_d(κ,θ,μ)⟫

set_predicate LocalCriterion_d / morassTwoLocalCriterion_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    (∃ G, Simplified_d(θ,μ,G)) ∧ (LocalSuccess_d(κ,θ,μ) ↔ UnboundedRanks_d(κ,θ,μ)) ∧
      (LocalSuccess_d(κ,θ,μ) → ExistsTwo_d(κ,θ,μ))⟫

end

def rankOrderLaw : Sentence := ⟨morassTwoRankOrderLaw_m,morassTwoRankOrderLaw_m_freeClosed⟩

def singleMarkLaw : Sentence := ⟨morassTwoSingleMarkLaw_m,morassTwoSingleMarkLaw_m_freeClosed⟩

def referenceLaw : Sentence := ⟨morassTwoReferenceLaw_m,morassTwoReferenceLaw_m_freeClosed⟩

def localCriterion : Sentence := ⟨morassTwoLocalCriterion_m,morassTwoLocalCriterion_m_freeClosed⟩

def localGoal : Sentence := ⟨morassTwoLocalGoal_m,morassTwoLocalGoal_m_freeClosed⟩

theoremₛ rankOrderLaw_models (h : M.Models ZFC) : M.SatisfiesSentence rankOrderLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoRankOrderLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω θ D F p q β γ hw wt reg d e n m k l
  have t : Base Z ω θ := ⟨h,hw,wt,reg⟩
  exact ⟨k.often_iff l t d e n m,k.club_iff l t d e n m,k.equal_iff l t d e n m⟩

theoremₛ singleMarkLaw_models (h : M.Models ZFC) : M.SatisfiesSentence singleMarkLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoSingleMarkLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ S G q β hw wk reg ht stat d n k
  exact localTest_iff (Z := Z) (ω := ω) ⟨h,hw,wk,reg⟩ ht stat d n k

theoremₛ referenceLaw_models (h : M.Models ZFC) : M.SatisfiesSentence referenceLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoReferenceLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ S G hw wk reg ht stat g
  exact referenceTests_iff (Z := Z) (ω := ω) ⟨h,hw,wk,reg⟩ ht stat g

theoremₛ rankOrderLaw_derives : Derives ZFC rankOrderLaw :=
  of_models (.zf .extensionality) fun _ => rankOrderLaw_models

theoremₛ singleMarkLaw_derives : Derives ZFC singleMarkLaw :=
  of_models (.zf .extensionality) fun _ => singleMarkLaw_models

theoremₛ referenceLaw_derives : Derives ZFC referenceLaw :=
  of_models (.zf .extensionality) fun _ => referenceLaw_models

theoremₛ localGoal_iff (Z : M.Models ZF) :
    M.SatisfiesSentence localGoal ↔ ∀ ω κ θ μ, M.IsOmega ω → M.mem ω κ →
      M.IsRegularCardinal (pairs Z) κ → M.IsHartogsNumber (pairs Z) θ κ →
      M.IsHartogsNumber (pairs Z) μ θ → LocalSuccess_d (pairs Z) κ θ μ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoLocalGoal_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
