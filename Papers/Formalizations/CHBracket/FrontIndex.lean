import Formalizations.CHBracket.TailReduction

/-!
# Grouping all protected levels at their first active coordinate

A nonempty mask is processed at its least marked coordinate. The empty
mask has the terminal index, the length of the iteration.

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

set_predicate First_d / frontIndex_m (k w E A i) in S :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,k) ∧ Formula.satisfies_isEmpty_iff(A)) ∨
    (i ∈ E ∧ (∃ n ∈ w, rd_entry0_sat_l(i,n,A)) ∧
      ∀ j ∈ E, ∀ m ∈ w, rd_entry0_sat_l(j,m,A) → ¬ j ∈ i)⟫

namespace Grades
variable (g₀ : Grades π w)

abbrev First (A i) := First_d (S := S) π.k w g₀.E A i

theorem peel_first (h : g₀.Peel A C i m n) : g₀.First A i := by
  obtain ⟨ei,_,hn,_,⟨z,b,t,_⟩,u,_⟩ := h
  exact .inr ⟨ei,⟨n,hn,_,t,b⟩,u⟩

theorem first (hw : S.IsOmega w) (h : g₀.Budget A) : ∃ i, g₀.First A i := by
  by_cases ne : ∃ z, S.mem z A
  · obtain ⟨_,i,_,_,u,_⟩ := g₀.peel hw h.1 h.2 ne
    exact ⟨i,g₀.peel_first u⟩
  exact ⟨π.k,.inl ⟨rfl,fun _ m => ne ⟨_,m⟩⟩⟩

theorem first_valid (v : g₀.First A i) : π.Valid i :=
  v.elim (fun u => .inl u.1) (fun u => .inr (g₀.below u.1))

theorem first_back (v : g₀.First A i) : g₀.BackOf i A := by
  rintro j ej m hm ⟨z,y,b⟩
  rcases v with ⟨_,e⟩|⟨ei,_,u⟩
  · exact (e _ b).elim
  rcases π.ord.compare_eq_l π.z.1 (g₀.below ei) (g₀.below ej) with h|h|h
  · exact .inl h
  · exact .inr h
  exact (u _ ej _ hm ⟨_,y,b⟩ h).elim

theorem first_le (v : g₀.First A i) (ak : S.mem α π.k) (b : g₀.BackOf α A) :
    α = i ∨ S.mem α i := by
  rcases v with ⟨rfl,_⟩|⟨ei,⟨_,hn,e⟩,_⟩
  · exact .inr ak
  exact b _ ei _ hn e

theorem first_empty (v : g₀.First A π.k) : ∀ z, ¬ S.mem z A := by
  rcases v with ⟨_,e⟩|⟨u,_⟩
  · exact e
  exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l π.z)) _ (g₀.below u)).elim

theorem first_unique (v : g₀.First A i) (u : g₀.First A j) : i = j := by
  rcases v with ⟨rfl,e⟩|⟨ei,⟨_,hn,h⟩,l⟩
  · rcases u with ⟨rfl,_⟩|⟨_,⟨_,_,_,_,m⟩,_⟩
    · rfl
    exact (e _ m).elim
  rcases u with ⟨rfl,e⟩|⟨ej,⟨_,hm,t⟩,s⟩
  · exact (e _ h.choose_spec.2).elim
  exact (π.ord.compare_eq_l π.z.1 (g₀.below ei) (g₀.below ej)).resolve_right
    (fun d => d.elim (s _ ei _ hn h) (l _ ej _ hm t))

theorem back_sub (h : g₀.BackOf α A) (s : S.MemberSubset C A) : g₀.BackOf α C :=
  fun _ ei _ hn e => h _ ei _ hn (TailSystem.carry s e)

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
