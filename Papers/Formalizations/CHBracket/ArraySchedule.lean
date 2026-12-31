import Formalizations.CHBracket.ArrayHistories
import Formalizations.CHBracket.ArrayLevels

/-!
# A finite schedule of active tail coordinates

Each bit is allocated to a coordinate. Extending the schedule by one
position preserves the old comparisons and refines just the comparisons
strictly above the chosen coordinate.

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

set_predicate Schedule_d / arraySchedule_m (α E n J) in S :=
  ⟪fn0_sat_l(n,E,J) ∧ ∀ r i, rd_entry0_sat_l(r,i,J) → ¬ i ∈ α⟫

set_predicate Append_d / arrayAppend_m (n i J K) in S :=
  ⟪∀ r j, rd_entry0_sat_l(r,j,K) ↔ rd_entry0_sat_l(r,j,J) ∨
    (Formula.satisfies_extensionalEq_iff_eq(r,n) ∧ Formula.satisfies_extensionalEq_iff_eq(j,i))⟫

abbrev Schedule (τ : TailSystem π) (g₀ : Grades π w) (n J) :=
  Schedule_d (S := S) τ.α g₀.E n J

theorem axes_of (s : Schedule τ g₀ n J) (pw : S.IsPowerSetOf X n) : Axes τ X J := by
  refine ⟨fun _ _ e => ⟨g₀.below (coords π.z s.1 e).2,s.2 _ _ e⟩,?_⟩
  intro x mx y my ne
  by_contra o
  apply ne
  apply π.z.1.eq_of_same_members
  intro r
  by_cases rn : S.mem r n
  · obtain ⟨i,h,e⟩ := s.1.2.1 _ rn
    exact by_contra fun t => o ⟨i,g₀.below h,r,e,t⟩
  exact ⟨fun h => (rn ((pw _).mp mx _ h)).elim,fun h => (rn ((pw _).mp my _ h)).elim⟩

set_predicate PushAt_d / arrayPushAt_m (n i J r j) in S :=
  ⟪rd_entry0_sat_l(r,j,J) ∨ (Formula.satisfies_extensionalEq_iff_eq(r,n) ∧
    Formula.satisfies_extensionalEq_iff_eq(j,i))⟫

theorem push (s : Schedule τ g₀ n J) (sc : S.SuccessorOf m n)
    (ei : g₀.Active i) (ia : ¬ S.mem i τ.α) :
    ∃ K, Schedule τ g₀ m K ∧ Append_d (S := S) n i J K := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨T,t⟩ := KP.kprod_exists_l kp' m g₀.E
  obtainₛ K,u := ⟪z ∈ T | ∃ r j, kpair0_sat_l(z,r,j) ∧
    arrayPushAt_sat_l(n,i,J,r,j)⟫
  have v : Table m g₀.E K (fun r j => Rd_entry_d r j J ∨ (r = n ∧ j = i)) := cut_table kp' t u
  have e : Append_d (S := S) n i J K := by
    refine fun r j => (v.2 _ _).trans ⟨fun h => h.2.2,fun h => ⟨?_,?_,h⟩⟩
    · rcases h with b|⟨rfl,rfl⟩
      · exact succ_sub sc _ (coords π.z s.1 b).1
      exact sc.predecessor_mem
    rcases h with b|⟨rfl,rfl⟩
    · exact (coords π.z s.1 b).2
    exact ei
  refine ⟨K,⟨v.graph ?_ ?_,?_⟩,e⟩
  · intro r h
    rcases succ_mem π.z sc h with rn|rfl
    · obtain ⟨j,b,c⟩ := s.1.2.1 _ rn
      exact ⟨j,b,.inl c⟩
    exact ⟨i,ei,.inr ⟨rfl,rfl⟩⟩
  · intro r _ j _ l _ a b
    have ne : ∀ j, Rd_entry_d r j J → r ≠ n := by
      rintro _ f rfl
      exact KP.mem_irrefl_d kp' _ (coords π.z s.1 f).1
    rcases a with f|⟨g₁,g₂⟩ <;> rcases b with t'|⟨h₁,h₂⟩
    · exact fixed π.z s.1 f t'
    · exact (ne _ f h₁).elim
    · exact (ne _ t' g₁).elim
    exact g₂.trans h₂.symm
  intro r j h
  rcases (e _ _).mp h with b|⟨_,rfl⟩
  · exact s.2 _ _ b
  exact ia

theorem previous (s : Schedule τ g₀ n J) (e : Append_d (S := S) n i J K)
    (a : Trunc_d (S := S) n x x') (b : Trunc_d (S := S) n y y')
    (v : Agree_d (S := S) K j x y) : Agree_d (S := S) J j x' y' := by
  intro t tj r h
  have rn := (coords π.z s.1 h).1
  exact (trunc_on a rn).trans ((v _ tj _ ((e _ _).mpr (.inl h))).trans (trunc_on b rn).symm)

theorem bit_eq (e : Append_d (S := S) n i J K) (ij : S.mem i j)
    (v : Agree_d (S := S) K j x y) : S.mem n x ↔ S.mem n y :=
  v _ ij _ ((e _ _).mpr (.inr ⟨rfl,rfl⟩))

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
