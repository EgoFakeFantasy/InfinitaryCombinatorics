import Formalizations.CHBracket.SelectionVisibility

/-!
# Old and new first differences

Two orders matter here. The first differing bit at a given axis
controls pruning. The first differing bit in time controls the color
when it belongs to the first axis.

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

set_predicate FirstBit_d / selectionFirstBit_m (D i x y) in S :=
  ⟪∃ r, rd_entry0_sat_l(r,i,D) ∧ ¬ r ∈ x ∧ r ∈ y ∧ selectionNear_sat_l(r,x,y)⟫

theorem first_before (h : FirstBit_d (S := S) D i x y) : Before_d (S := S) D i x y := by
  obtain ⟨r,e,d,g,b⟩ := h
  exact ⟨r,e,d,g,fun _ m _ => b _ m⟩

theorem before_last (Z : S.Models ZFC) (on' : S.IsOrdinal n) (sc : S.SuccessorOf m n)
    (sy : S.MemberSubset y m) (t : Trunc_d (S := S) n x u) (q : Trunc_d (S := S) n y v)
    (h : Before_d (S := S) D i x y) :
    Before_d (S := S) D i u v ∨
      (Rd_entry_d n i D ∧ ¬ S.mem n x ∧ S.mem n y ∧ EqualAt_d (S := S) D i u v) := by
  obtain ⟨r,e,d,g,b⟩ := h
  rcases succ_mem Z sc (sy _ g) with rn|rfl
  · refine .inl ⟨r,e,mt (trunc_on t rn).mp d,(trunc_on q rn).mpr g,?_⟩
    intro s j a
    have m' := on'.transitive _ rn _ j
    exact (trunc_on t m').trans ((b _ j a).trans (trunc_on q m').symm)
  refine .inr ⟨e,d,g,?_⟩
  intro s l'
  exact (t _).trans (Iff.trans
    ⟨fun a => ⟨(b _ a.2 l').mp a.1,a.2⟩,fun a => ⟨(b _ a.2 l').mpr a.1,a.2⟩⟩ (q _).symm)

theorem first_last (Z : S.Models ZFC) (on' : S.IsOrdinal n) (sc : S.SuccessorOf m n)
    (sy : S.MemberSubset y m) (t : Trunc_d (S := S) n x u) (q : Trunc_d (S := S) n y v)
    (h : FirstBit_d (S := S) D i x y) :
    FirstBit_d (S := S) D i u v ∨ (Rd_entry_d n i D ∧ ¬ S.mem n x ∧ S.mem n y ∧ u = v) := by
  obtain ⟨r,e,d,g,b⟩ := h
  rcases succ_mem Z sc (sy _ g) with rn|rfl
  · refine .inl ⟨r,e,mt (trunc_on t rn).mp d,(trunc_on q rn).mpr g,?_⟩
    intro s j
    have m' := on'.transitive _ rn _ j
    exact (trunc_on t m').trans ((b _ j).trans (trunc_on q m').symm)
  exact .inr ⟨e,d,g,prefix_unique Z (near_trunc b t) q⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
