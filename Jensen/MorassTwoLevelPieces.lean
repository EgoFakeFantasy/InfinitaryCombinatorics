import MorassTwoPrepare
import MorassTwoCriterion

/-! # Only levels have to be covered on a prepared diagram

On the diagrams constructed in L the lower points and arrows can be
recovered from bounded pieces. Apply this criterion with the *same*
upper table and pieces throughout.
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

set_predicate LevelPieces_d / morassTwoLevelPieces_m (D U V κ θ) in M using I :=
  ⟪Panels_d(D,U,V,κ,θ) ∧ Low_d(κ,U) ∧ ∀ j ∈ κ, Light_d(κ,U,j)⟫

set_predicate LevelTest_d / morassTwoLevelTest_m () in M using I :=
  ⟪∀ ω κ θ μ D U V, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Simplified_d(θ,μ,D) → Pattern_d(D,θ) →
    (LevelPieces_d(D,U,V,κ,θ) ↔ Proper_d(D,U,V,κ,θ))⟫

end

theoremₛ Proper_d.levels (p : Proper_d (pairs Z) D U V κ θ) :
    LevelPieces_d (pairs Z) D U V κ θ :=
  ⟨⟨p.1.1,p.1.2.1,p.1.2.2.1⟩,p.2⟩

theoremₛ levels_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (d : Simplified_d (pairs Z) θ μ D) (pat : Pattern_d D θ) :
    LevelPieces_d (pairs Z) D U V κ θ ↔ Proper_d (pairs Z) D U V κ θ := by
  refine ⟨?_,fun p => p.levels⟩
  intro lp
  obtain ⟨H,s,a⟩ := d.1
  obtain ⟨kt,next⟩ := base.next ht
  have sub := (KP.successor_isOrdinal (ZF.modelsKP Z) ht.1 s).transitive _ s.predecessor_mem
  have st : Stage Z D θ := ⟨ht.1,⟨⟨fun _ m => a.1.1 _ (sub _ m),
    fun _ m => a.1.2 _ (sub _ m)⟩,fun _ m => a.2 _ (sub _ m)⟩⟩
  have c : Panels Z D U V κ θ := ⟨base.ord,next.lim,kt,st,lp.2.1,lp.1⟩
  exact ⟨c.atlas pat.1.marked (pat.2.resets.short st),lp.2⟩

def levelTest : Sentence := ⟨morassTwoLevelTest_m,morassTwoLevelTest_m_freeClosed⟩

theoremₛ levelTest_models (h : M.Models ZFC) : M.SatisfiesSentence levelTest := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoLevelTest_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ μ D U V hw wk reg ht d p
  exact levels_iff ⟨h,hw,wk,reg⟩ ht d p

theoremₛ levelTest_derives : Derives ZFC levelTest :=
  of_models (.zf .extensionality) fun _ => levelTest_models

theoremₛ levelTest_in_L_derives : Derives ZF (inL levelTest) :=
  in_L _ fun _ h => levelTest_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
