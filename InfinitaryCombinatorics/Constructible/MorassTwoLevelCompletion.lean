import MorassTwoLevelPieces
import InfinitaryCombinatorics.Constructible.MorassTwoDerives

/-! # Completing a prepared lower morass from level coverage

At fixed κ and θ this keeps the whole lower diagram, all proper cells
of the given upper table and the two internal successor cardinals.
No continuity or well-foundedness of the model in the metatheory is
needed. Only the forward direction uses the marking hypothesis.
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

theoremₛ LevelPieces_d.finish (p : LevelPieces_d (pairs Z) D U V κ θ)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (d : Simplified_d (pairs Z) θ μ D) (low : Low_d κ D) (pat : Pattern_d D θ) :
    ∃ T F, Append_d U κ T θ F ∧ System_d (pairs Z) κ θ μ D T := by
  have h := (levels_iff base ht d pat).mp p
  obtain ⟨H,s,a⟩ := d.1
  obtain ⟨T,F,keep,t⟩ := h.fill base ht s a
  exact ⟨T,F,keep,d,low,t⟩

theoremₛ level_criterion (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (d : Simplified_d (pairs Z) θ μ D) (low : Low_d κ D) (pat : Pattern_d D θ) :
    (∃ U V, LevelPieces_d (pairs Z) D U V κ θ) ↔ ∃ T, System_d (pairs Z) κ θ μ D T := by
  constructor
  · rintro ⟨U,V,p⟩
    obtain ⟨T,_,_,s⟩ := p.finish base ht d low pat
    exact ⟨T,s⟩
  rintro ⟨T,_,_,s⟩
  obtain ⟨V,p⟩ := s.proper base.lim
  exact ⟨T,V,p.levels⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate LevelCompletion_d / morassTwoLevelCompletion_m () in M using I :=
  ⟪∀ ω κ θ μ D, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Simplified_d(θ,μ,D) → Low_d(κ,D) → Pattern_d(D,θ) →
    ((∀ U V, LevelPieces_d(D,U,V,κ,θ) →
        ∃ T F, Append_d(U,κ,T,θ,F) ∧ System_d(κ,θ,μ,D,T)) ∧
      ((∃ U V, LevelPieces_d(D,U,V,κ,θ)) ↔ ∃ T, System_d(κ,θ,μ,D,T)))⟫

end

def levelCompletion : Sentence :=
  ⟨morassTwoLevelCompletion_m,morassTwoLevelCompletion_m_freeClosed⟩

theoremₛ levelCompletion_models (h : M.Models ZFC) : M.SatisfiesSentence levelCompletion := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoLevelCompletion_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ D hw wk reg ht d low pat
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact ⟨fun _ _ p => p.finish base ht d low pat,level_criterion base ht d low pat⟩

theoremₛ levelCompletion_derives : Derives ZFC levelCompletion :=
  of_models (.zf .extensionality) fun _ => levelCompletion_models

theoremₛ levelCompletion_in_L_derives : Derives ZF (inL levelCompletion) :=
  in_L _ fun _ h => levelCompletion_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
