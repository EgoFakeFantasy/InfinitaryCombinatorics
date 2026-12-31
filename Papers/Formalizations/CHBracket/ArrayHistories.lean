import Formalizations.CHBracket.QuotientSquare
import Formalizations.CHBracket.TailOrder

/-!
# Binary histories and truncation

All lengths and histories belong to the ambient model. Truncation is
intersection with the ordinal length, including for infinite inputs.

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

set_predicate Trunc_d / historyTrunc_m (n y x) in S :=
  ⟪∀ r, r ∈ x ↔ r ∈ y ∧ r ∈ n⟫

theorem truncate (Z : S.Models ZFC) (n y : S.Domain) : ∃ x, Trunc_d (S := S) n y x := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ x,t := ⟪r ∈ y | r ∈ n⟫
  exact ⟨x,t⟩

theorem prefix_unique (Z : S.Models ZFC) (a : Trunc_d (S := S) n y x)
    (b : Trunc_d (S := S) n y z) : x = z :=
  Z.1.eq_of_same_members _ _ fun r => (a r).trans (b r).symm

theorem trunc_sub (t : Trunc_d (S := S) n y x) : S.MemberSubset x n :=
  fun _ h => ((t _).mp h).2

theorem trunc_on (t : Trunc_d (S := S) n y x) (m : S.mem r n) : S.mem r x ↔ S.mem r y :=
  (t _).trans (and_iff_left m)

theorem trunc_id (h : S.MemberSubset x n) : Trunc_d (S := S) n x x :=
  fun _ => ⟨fun e => ⟨e,h _ e⟩,And.left⟩

theorem trunc_comp (s : S.MemberSubset n m) (t : Trunc_d (S := S) m z y)
    (u : Trunc_d (S := S) n y x) : Trunc_d (S := S) n z x := by
  intro r
  refine (u _).trans ⟨fun h => ⟨((t _).mp h.1).1,h.2⟩,?_⟩
  exact fun h => ⟨(t _).mpr ⟨h.1,s _ h.2⟩,h.2⟩

theorem trunc_between (s : S.MemberSubset n m) (t : Trunc_d (S := S) m z y)
    (u : Trunc_d (S := S) n z x) : Trunc_d (S := S) n y x := by
  intro r
  refine (u _).trans ⟨?_,fun h => ⟨((t _).mp h.1).1,h.2⟩⟩
  exact fun h => ⟨(t _).mpr ⟨h.1,s _ h.2⟩,h.2⟩

theorem succ_mem (Z : S.Models ZFC) (sc : S.SuccessorOf m n) (e : S.mem r m) :
    S.mem r n ∨ r = n := ((sc _).mp e).imp_right fun f => Z.1.eq_of_same_members _ _ f

theorem succ_sub (sc : S.SuccessorOf m n) : S.MemberSubset n m :=
  fun _ h => (sc _).mpr (.inl h)

theorem add_bit (Z : S.Models ZFC) (sc : S.SuccessorOf m n) (h : S.MemberSubset x n) :
    ∃ y, S.MemberSubset y m ∧ Trunc_d (S := S) n y x ∧ S.mem n y := by
  have kp' := ZF.modelsKP (ZFC.models_zf_l Z)
  obtain ⟨y,t⟩ := KP.exists_insert kp' x n
  refine ⟨y,?_,?_,(t _).mpr (.inr rfl)⟩
  · intro r hr
    rcases (t _).mp hr with u|rfl
    · exact succ_sub sc _ (h _ u)
    exact sc.predecessor_mem
  intro r
  refine ⟨fun e => ⟨(t _).mpr (.inl e),h _ e⟩,fun e => ?_⟩
  rcases (t _).mp e.1 with u|rfl
  · exact u
  exact (KP.mem_irrefl_d kp' _ e.2).elim

theorem no_bit (Z : S.Models ZFC) (h : S.MemberSubset x n) : ¬ S.mem n x :=
  fun e => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) _ (h _ e)

theorem last_bit (Z : S.Models ZFC) (sc : S.SuccessorOf m n) (h : S.MemberSubset y m)
    (s : S.MemberSubset z m) (a : Trunc_d (S := S) n y x) (b : Trunc_d (S := S) n z x)
    (e : S.mem n y ↔ S.mem n z) : y = z := by
  apply Z.1.eq_of_same_members
  intro r
  by_cases rn : S.mem r n
  · exact (trunc_on a rn).symm.trans (trunc_on b rn)
  exact ⟨fun u => by
    obtain rfl := (succ_mem Z sc (h _ u)).resolve_left rn
    exact e.mp u,fun u => by
    obtain rfl := (succ_mem Z sc (s _ u)).resolve_left rn
    exact e.mpr u⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
