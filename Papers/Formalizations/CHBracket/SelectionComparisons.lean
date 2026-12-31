import Formalizations.CHBracket.SelectionLastBit
import Formalizations.CHBracket.SelectionJoined
import Formalizations.CHBracket.SelectionClocks

/-!
# Preservation of every ordered comparison and both colors

Extend previous finite witnesses by closeness and handle a first
difference at the last input bit by the new oriented split.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

namespace Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}

set_predicate Compared_d / selectionCompared_m (k D K α H T a b l F G) in S :=
  ⟪∀ x y u v, selectionJoined_sat_l(F,G,x,u) → selectionJoined_sat_l(F,G,y,v) →
    (∀ i ∈ k, arrayAgree_sat_l(D,i,x,y) → arrayBefore_sat_l(D,i,x,y) →
      selectionTimed_sat_l(K,i,l,u,v)) ∧
    (selectionFirstBit_sat_l(D,α,x,y) → selectionAtColor_sat_l(α,H,K,T,l,u,v,a) ∧
      selectionAtColor_sat_l(α,H,K,T,l,v,u,b))⟫

theorem empty_compared (Z : S.Models ZFC) (zero : ∀ x, ¬ S.mem x n)
    (f : Labels_d (S := S) k D K α N H₀ n₀ s n X F G) (H T a b l : S.Domain) :
    Compared_d (S := S) k D K α H T a b l F G := by
  intro x y u v _ d
  have sy := joined_input Z f d
  constructor
  · rintro _ _ _ ⟨r,_,_,g,_⟩
    exact (zero _ (sy _ g)).elim
  rintro ⟨r,_,_,g,_⟩
  exact (zero _ (sy _ g)).elim

theorem advance_compared (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H)
    (hn : S.mem n w) (sc : S.SuccessorOf m n) (hl' : S.mem l₀ w) (ll : S.mem l l₀)
    (fn : Fn0_d w π.k D) (e : Rd_entry_d n i D)
    (f : Labels_d (S := S) π.k D K τ.α N H₀ n₀ s n X F G)
    (g : Labels_d (S := S) π.k D K τ.α N H₀ n₀ s m Y J L)
    (step : Movement (S := S) D K τ.α C a b n l i F G J L)
    (old : Compared_d (S := S) π.k D K τ.α H T a b l F G)
    (see : ∀ x y u v, Joined_d (S := S) J L x u → Joined_d (S := S) J L y v →
      Visible_d (S := S) τ.α H K T C i a b u v l₀) :
    Compared_d (S := S) π.k D K τ.α H T a b l₀ J L := by
  intro x y u v j h
  obtain ⟨x',p'⟩ := truncate π.z n x
  obtain ⟨y',q'⟩ := truncate π.z n y
  obtain ⟨u',c'⟩ := joined π.z f (trunc_sub p')
  obtain ⟨v',d'⟩ := joined π.z f (trunc_sub q')
  have sy := joined_input π.z g h
  have px := step.close p' c' j
  have py := step.close q' d' h
  have prior := old _ _ _ _ c' d'
  have vl := see _ _ _ _ j h
  have ol := t.ordinal.mem hl'
  constructor
  · intro r rk ag b'
    have ag' := agree_cut ag p' q'
    rcases before_last π.z (t.ordinal.mem hn) sc sy p' q' b' with o|⟨r',l',m',eq⟩
    · exact timed_up (ol.mem ll) (ol.transitive.memberSubset ll) (prior.1 _ rk ag' o) px py
    obtain rfl := fixed π.z fn e r'
    exact vl.1 (step.split p' q' ⟨ag',eq⟩ l' m' j h).1
  intro first
  rcases first_last π.z (t.ordinal.mem hn) sc sy p' q' first with o|⟨r',l',m',eq⟩
  · obtain ⟨b',c⟩ := prior.2 o
    exact ⟨extend_decision t sq part hl' ll (color_near b' px py),
      extend_decision t sq part hl' ll (color_near c py px)⟩
  subst y'
  obtain ⟨b',c⟩ := (step.split p' q' (same_through _ _ _) l' m' j h).2 (fixed π.z fn e r') rfl
  exact ⟨vl.2.1 b',vl.2.2 c⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
