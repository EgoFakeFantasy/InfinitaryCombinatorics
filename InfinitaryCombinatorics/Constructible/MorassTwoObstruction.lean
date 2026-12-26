import MorassTwoWidthGap
import InfinitaryCombinatorics.Constructible.MorassTwoPrepared

/-! # Which marked lower diagrams cannot be completed?

The level criterion still applies to every marked lower diagram.
The particular witnesses in the paired preparation fail its left
side as well as its right side. This also provides counterexamples
to any assertion that markings and pauses alone suffice.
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

theoremₛ Copies_d.no_upper (c : Copies_d κ V D) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (v : Simplified_d (pairs Z) κ θ V)
    (d : Simplified_d (pairs Z) θ μ D) (low : Low_d κ D) :
    ¬ ∃ U, Upper_d (pairs Z) κ θ D U := by
  rintro ⟨U,u⟩
  exact System_d.no_copies (show System_d (pairs Z) κ θ μ D U from ⟨d,low,u⟩) base ht v c

theoremₛ Copies_d.no_level_pieces (c : Copies_d κ V D) (base : Base Z ω κ)
    (ht : M.IsHartogsNumber (pairs Z) θ κ) (v : Simplified_d (pairs Z) κ θ V)
    (d : Simplified_d (pairs Z) θ μ D) (low : Low_d κ D) (p : Pattern_d D θ) :
    ¬ ∃ U W, LevelPieces_d (pairs Z) D U W κ θ := by
  intro q
  obtain ⟨_,sys⟩ := (level_criterion base ht d low p).mp q
  exact sys.no_copies base ht v c

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate BlockedPair_d / morassTwoBlockedPair_m (κ θ μ V D) in M using I :=
  ⟪Simplified_d(κ,θ,V) ∧ Pattern_d(V,κ) ∧ Lower_d(κ,θ,μ,D) ∧
    Pattern_d(D,θ) ∧ Copies_d(κ,V,D) ∧
    ¬ (∃ U, Upper_d(κ,θ,D,U)) ∧ ¬ (∃ U W, LevelPieces_d(D,U,W,κ,θ))⟫

set_predicate BlockedLaw_d / morassTwoBlockedLaw_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) → ∃ V D, BlockedPair_d(κ,θ,μ,V,D)⟫

end

def blocked : Sentence := ⟨morassTwoBlockedLaw_m,morassTwoBlockedLaw_m_freeClosed⟩

theoremₛ blocked_iff (Z : M.Models ZF) :
    M.SatisfiesSentence blocked ↔ ∀ ω κ θ μ, M.IsOmega ω → M.mem ω κ →
      M.IsRegularCardinal (pairs Z) κ → M.IsHartogsNumber (pairs Z) θ κ →
      M.IsHartogsNumber (pairs Z) μ θ → ∃ V D, BlockedPair_d (pairs Z) κ θ μ V D := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoBlockedLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ blocked_models (h : M.Models ZFL) : M.SatisfiesSentence blocked := by
  let Z := lZF h
  apply (blocked_iff Z).mpr
  intro ω κ θ μ hw wk reg ht hu
  have base : Base Z ω κ := ⟨js_zfc_l Z (h.2 _ .constructible),hw,wk,reg⟩
  have prep := (prepare_iff Z).mp (prepare_models h) ω κ θ μ hw ⟨reg.isCardinal,wk⟩ reg ht hu
  obtain ⟨V,D,v,p,d,q,c⟩ := prep.2
  exact ⟨V,D,v,p,d,q,c,c.no_upper base ht v d.1 d.2.1,
    c.no_level_pieces base ht v d.1 d.2.1 q⟩

theoremₛ blocked_derives : Derives ZFL blocked :=
  of_models (.zf .extensionality) fun _ => blocked_models

theoremₛ blocked_in_L_derives : Derives ZF (inL blocked) :=
  in_L _ fun _ => blocked_models

end InfinitaryCombinatorics.Jensen.MorassTwo

namespace InfinitaryCombinatorics.Constructible.Universe
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.MorassTwo

universe u
variable {α β γ : Ordinal.{u}}

/-- Read the negative example with both successors computed in L. -/
theorem blocked_pair (h : RegularInL α) (s : SuccessorInL α β) (t : SuccessorInL β γ) :
    ∃ V D : L.{u}.Domain, BlockedPair_d (Square.pairs innerZF) (inner.val α) (inner.val β)
      (inner.val γ) V D := by
  have m := FirstOrderSemantics.sound_l zf blocked_in_L_derives
  exact (blocked_iff innerZF).mp ((relativized_iff _).mp m) _ _ _ _ inner.omega
    (inner.into h.1) h.2 ((successor_iff _ _).mpr s) ((successor_iff _ _).mpr t)

end InfinitaryCombinatorics.Constructible.Universe
