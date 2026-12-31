import Formalizations.CHBracket.SelectionCover
import Formalizations.CHBracket.ArrayProduct

/-!
# The first address and the remaining coordinates

An address is a subset of the internal naturals. Its two parts are
the bits assigned to the first coordinate and those assigned to
strictly later coordinates.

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

structure Coordinates (w k α K A B : S.Domain) : Prop where
  z : S.Models ZFC
  hw : S.IsOmega w
  ord : S.IsOrdinal k
  cut : S.mem α k
  fn : Fn0_d w k K
  tail : ∀ r i, Rd_entry_d r i K → ¬ S.mem i α
  first : Returns_d (S := S) w K α
  repeats : ∀ r i, Rd_entry_d r i K → Returns_d (S := S) w K i
  initial : ∀ r, S.mem r A ↔ Rd_entry_d r α K
  rest : ∀ r, S.mem r B ↔ S.mem r w ∧ ¬ S.mem r A

theorem coordinates (t : ReadingTree τ g₀ H p K T) :
    ∃ A B, Coordinates (S := S) w π.k τ.α K A B := by
  have zf' := ZFC.models_zf_l π.z
  let α := τ.α
  obtainₛ A,a := ⟪r ∈ w | rd_entry0_sat_l(r,α,K)⟫
  obtainₛ B,b := ⟪r ∈ w | ¬ r ∈ A⟫
  have f := t.schedule.1
  refine ⟨A,B,π.z,t.omega,π.ord,τ.cut,⟨?_,?_,?_⟩,t.schedule.2,t.first,
    fun _ _ e => t.repeats e,fun r => (a _).trans
      ⟨And.right,fun e => ⟨(coords π.z f e).1,e⟩⟩,b⟩
  · intro z m
    obtain ⟨x,h,y,u,c⟩ := f.1 _ m
    exact ⟨x,h,y,g₀.below u,c⟩
  · intro x m
    obtain ⟨i,u,c⟩ := f.2.1 _ m
    exact ⟨i,g₀.below u,c⟩
  exact fun _ _ _ _ _ _ e c => fixed π.z f e c

namespace Coordinates
variable (h : Coordinates (S := S) w k α K A B)
include h

theorem ow : S.IsOrdinal w := h.hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l h.z))

theorem first_sub : S.MemberSubset A w := fun _ e => (coords h.z h.fn ((h.initial _).mp e)).1

theorem tail_sub : S.MemberSubset B w := fun _ e => ((h.rest _).mp e).1

theorem later (e : Rd_entry_d r i K) (m : S.mem r B) : S.mem α i := by
  rcases h.ord.compare_eq_l h.z.1 h.cut (coords h.z h.fn e).2 with rfl|t|t
  · exact (((h.rest _).mp m).2 ((h.initial _).mpr e)).elim
  · exact t
  exact (h.tail _ _ e t).elim

theorem in_tail (e : Rd_entry_d r i K) (l : S.mem α i) : S.mem r B := by
  refine (h.rest _).mpr ⟨(coords h.z h.fn e).1,?_⟩
  intro m
  obtain rfl := fixed h.z h.fn e ((h.initial _).mp m)
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l h.z)) _ l

theorem separated (x₁ : S.MemberSubset x A) (y₁ : S.MemberSubset y B) (m : S.mem r x) :
    ¬ S.mem r y := fun a => ((h.rest _).mp (y₁ _ a)).2 (x₁ _ m)

theorem united (x₁ : S.MemberSubset x A) (y₁ : S.MemberSubset y B) (t : S.IsUnionOfTwo u x y) :
    S.MemberSubset u w := by
  intro r m
  exact ((t _).mp m).elim (fun e => h.first_sub _ (x₁ _ e)) (fun e => h.tail_sub _ (y₁ _ e))

theorem union_first (y₁ : S.MemberSubset y B) (t : S.IsUnionOfTwo u x y) (e : Rd_entry_d r α K) :
    S.mem r u ↔ S.mem r x :=
  (t _).trans (or_iff_left (fun m => ((h.rest _).mp (y₁ _ m)).2 ((h.initial _).mpr e)))

theorem union_tail (x₁ : S.MemberSubset x A) (t : S.IsUnionOfTwo u x y)
    (e : Rd_entry_d r i K) (l : S.mem α i) : S.mem r u ↔ S.mem r y :=
  (t _).trans (or_iff_right (fun m => ((h.rest _).mp (h.in_tail e l)).2 (x₁ _ m)))

end Coordinates
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
