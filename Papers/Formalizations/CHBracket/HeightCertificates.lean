import Formalizations.CHBracket.StageLabels

/-!
# Split height as a relation with finite witnesses

Use a set of witnessed pairs of depths and conditions. Every
nonzero depth has a predecessor witnessed at the parent of a
canonical split. The witnesses need not be single valued. This
makes adjoining the next depth possible in KP.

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
namespace Heights
variable {D₂ G₂ C₂ H₃ N₂ h₁ H' M₁ A₁ A₂ v₀ c₁ k' i₂ U₂ W₁ R₂ w' r₁ u₁ G' h₂ d : S.Domain}

set_predicate Step_d / heightStep_m (B R M i u p) in S :=
  ⟪∃ q ∈ B, ∃ r ∈ B, cell_sat_l(M,i,u,q,r) ∧
    (rd_entry0_sat_l(p,q,R) ∨ rd_entry0_sat_l(p,r,R))⟫

set_predicate Valid_d / heightValid_m (w B R M i F) in S :=
  ⟪∀ n ∈ w, ∀ p ∈ B, rd_entry0_sat_l(n,p,F) →
    ∀ m ∈ w, nextIndex_sat_l(m,n) → ∃ u ∈ B, rd_entry0_sat_l(m,u,F) ∧ Step_d(B,R,M,i,u,p)⟫

set_predicate Witness_d / heightWitness_m (w B R M i n p) in S :=
  ⟪∃ F, rd_entry0_sat_l(n,p,F) ∧ Valid_d(w,B,R,M,i,F)⟫

theorem witness_zero (kp' : S.Models KP) (empty : ∀ x, ¬ S.mem x n)
    (w B R M i p : S.Domain) : Witness_d (S := S) w B R M i n p := by
  obtain ⟨z,t⟩ := (kp_pair_l kp').total n p
  obtain ⟨F,f⟩ := KP.exists_insert kp' n z
  refine ⟨F,⟨z,t,(f _).mpr (.inr rfl)⟩,?_⟩
  rintro j _ _ _ ⟨_,g,b⟩ _ _ h
  rcases (f _).mp b with q|rfl
  · exact (empty _ q).elim
  obtain rfl := (kpair_injective_l _ t g).1
  exact (empty _ h.1).elim

theorem witness_succ (kp' : S.Models KP) (ow : S.IsOrdinal w)
    (hi : S.mem m w) (hn : S.mem n w) (sc : NextIndex_d (S := S) m n) (hp : S.mem p B) :
    Witness_d (S := S) w B R M i n p ↔
      ∃ u, S.mem u B ∧ Witness_d (S := S) w B R M i m u ∧ Step_d (S := S) B R M i u p := by
  constructor
  · rintro ⟨F,c,h⟩
    obtain ⟨u,a,b,d⟩ := h _ hn _ hp c _ hi sc
    exact ⟨u,a,⟨F,b,h⟩,d⟩
  rintro ⟨u,hu,⟨F,c,h⟩,d⟩
  obtain ⟨z,t⟩ := (kp_pair_l kp').total n p
  obtain ⟨G,g⟩ := KP.exists_insert kp' F z
  have incl {a b} (e : Rd_entry_d a b F) : Rd_entry_d a b G := by
    obtain ⟨r,f,l⟩ := e
    exact ⟨r,f,(g _).mpr (.inl l)⟩
  refine ⟨G,⟨z,t,(g _).mpr (.inr rfl)⟩,?_⟩
  rintro j hj q hq ⟨r,f,l⟩ k hk v
  rcases (g _).mp l with m'|rfl
  · obtain ⟨_,a,b,e⟩ := h _ hj _ hq ⟨r,f,m'⟩ _ hk v
    exact ⟨_,a,incl b,e⟩
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ t f
  obtain rfl := Structure.SuccessorOf.predecessor_eq kp'.1 (ow.mem hi) ((next_index kp'.1 (ow.mem hn)).mp sc)
    ((next_index kp'.1 (ow.mem hn)).mp v)
  exact ⟨u,hu,incl c,d⟩

end Heights
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
