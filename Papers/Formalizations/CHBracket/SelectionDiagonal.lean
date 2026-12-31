import Formalizations.CHBracket.SelectionExclusions
import Formalizations.CHBracket.SelectionCoordinates
import Formalizations.CHBracket.SelectionSlots

/-!
# Diagonal choice of a new value at one coordinate

Use a different bit for each exclusion index. At that bit take
the complement of the value specified by the current prefix,
leaving every earlier coordinate unchanged.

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

set_predicate Flip_d / selectionFlip_m (D K F i x r) in S :=
  ⟪∃ z y, rd_entry0_sat_l(z,r,F) ∧ selectionForbid_sat_l(D,z,i,y) ∧
    arrayAgree_sat_l(K,i,x,y) ∧ ¬ r ∈ y⟫

namespace Coordinates
variable (h : Coordinates (S := S) w k α K A B)
include h

theorem diagonal (s : S.CardinalLessOrEqual (pairing h.z) J w)
    (v : Exclusions (S := S) K α J D) (sx : S.MemberSubset x B) (i : S.Domain) :
    ∃ u, S.MemberSubset u B ∧ Agree_d (S := S) K i x u ∧ Avoids_d (S := S) D K i u := by
  by_cases b : ∃ z y, Forbid_d (S := S) D z i y
  swap
  · exact ⟨x,sx,fun _ _ _ _ => Iff.rfl,fun _ _ e => (b ⟨_,_,e⟩).elim⟩
  obtain ⟨_,_,f⟩ := b
  obtain ⟨_,ai,l,q⟩ := v.small f
  have zf' := ZFC.models_zf_l h.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨U,F,t,g⟩ := slots h.z h.hw (h.repeats _ _ q) s
  obtainₛ u,c := ⟪r ∈ B | (r ∈ x ∧ ¬ rd_entry0_sat_l(r,i,K)) ∨
    selectionFlip_sat_l(D,K,F,i,x,r)⟫
  have d : Agree_d (S := S) K i x u := by
    intro j ji r e
    have ne : ¬ Rd_entry_d r i K := by
      intro a
      obtain rfl := fixed h.z h.fn e a
      exact KP.mem_irrefl_d kp' _ ji
    refine ⟨fun m => (c _).mpr ⟨sx _ m,.inl ⟨m,ne⟩⟩,fun m => ?_⟩
    rcases ((c _).mp m).2 with t'|⟨_,_,b',_⟩
    · exact t'.1
    exact (ne ((t _).mp (g.1.output_mem_of_pairMember b')).2).elim
  refine ⟨u,fun _ m => ((c _).mp m).1,d,?_⟩
  intro z y e a
  have y' := combine d a.1
  obtain ⟨r,m,w'⟩ := g.1.2.2 _ (v.small e).1
  have ri := ((t _).mp m).2
  have rb := h.in_tail ri ai
  have ry : S.mem r y := by
    by_contra no
    exact no ((a.2 _ ri).mp ((c _).mpr ⟨rb,.inr ⟨z,y,w',e,y',no⟩⟩))
  have ru := (a.2 _ ri).mpr ry
  rcases ((c _).mp ru).2 with t'|⟨_,_,e',l',m',n'⟩
  · exact t'.2 ri
  obtain rfl := g.2 _ _ _ w' e'
  exact n' ((v.unique e l' (combine (symmetric y') m') _ ri).mp ry)

end Coordinates
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
