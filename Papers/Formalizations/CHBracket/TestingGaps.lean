import Formalizations.CHBracket.TestingSpacing

/-!
# Order and the reserved predecessor of a position

The predecessor of a data position cannot itself be a data
position. We can reserve all such bits for the first axis.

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

namespace Testing
open Arrays.Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}
variable {𝒰 𝒱 ℓ ϕ χ ι Δ₀ Ω₀ Ω₁ ι' θ' N₀ Q₂ N₁ Z₂ k₁ d₁ e₁ f₁ g₁ k' w' i₂ k₂ m₁ F₂ G₂ S₀ S₁ R₁ R₂ D₂ : S.Domain}

theorem reserve (Z : S.Models ZFC) (hw : S.IsOmega w) : ∃ F, Spaced (S := S) w F := by
  have kp' := ZF.modelsKP (ZFC.models_zf_l Z)
  obtain ⟨R,t⟩ := KP.kprod_exists_l kp' w w
  obtain ⟨F,f,_⟩ := spacing Z hw (R := R) (by
    intro n hn l hl
    obtain ⟨m,sc,hm⟩ := hw.1.2 _ hl
    obtain ⟨p,k'⟩ := (pairing Z).total n m
    exact ⟨m,hm,sc.predecessor_mem,p,k',(t _).mpr ⟨_,hn,_,hm,k'⟩⟩)
  exact ⟨F,f⟩

namespace Spaced
variable (v₀ : Spaced (S := S) w F)
include v₀

theorem lt (Z : S.Models ZFC) (ow : S.IsOrdinal w)
    (nm : S.mem n m) (u : Rd_entry_d n x F) (v : Rd_entry_d m y F) : S.mem x y := by
  obtain ⟨r,a,b⟩ := v₀.gap nm u v
  exact (ow.mem (coords Z v₀.fn v).2).transitive _ a _ b

theorem inject (Z : S.Models ZFC) (ow : S.IsOrdinal w)
    (u : Rd_entry_d n x F) (v : Rd_entry_d m x F) : n = m := by
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) x
  rcases ow.compare_eq_l Z.1 (coords Z v₀.fn u).1 (coords Z v₀.fn v).1 with e|e|e
  · exact e
  · exact (irr (v₀.lt Z ow e u v)).elim
  exact (irr (v₀.lt Z ow e v u)).elim

theorem reflect (Z : S.Models ZFC) (ow : S.IsOrdinal w)
    (u : Rd_entry_d n x F) (v : Rd_entry_d m y F) (xy : S.mem x y) : S.mem n m := by
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) x
  rcases ow.compare_eq_l Z.1 (coords Z v₀.fn u).1 (coords Z v₀.fn v).1 with rfl|e|e
  · obtain rfl := fixed Z v₀.fn u v
    exact (irr xy).elim
  · exact e
  exact (irr ((ow.mem (coords Z v₀.fn u).2).transitive _ (v₀.lt Z ow e v u) _ xy)).elim

theorem not_adjacent (Z : S.Models ZFC) (ow : S.IsOrdinal w)
    (u : Rd_entry_d n x F) (v : Rd_entry_d m y F) (sc : S.SuccessorOf y x) : False := by
  obtain ⟨r,a,b⟩ := v₀.gap (v₀.reflect Z ow u v sc.predecessor_mem) u v
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) x
  rcases succ_mem Z sc a with rx|rfl
  · exact irr ((ow.mem (coords Z v₀.fn u).2).transitive _ rx _ b)
  exact irr b

theorem previous (Z : S.Models ZFC) (hw : S.IsOmega w)
    (u : Rd_entry_d n x F) : ∃ r, S.mem r w ∧ S.SuccessorOf x r :=
  hw.exists_predecessor_of_mem_of_nonempty (ZFC.models_zf_l Z) (coords Z v₀.fn u).2
    ⟨_,v₀.late u⟩

end Spaced

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
