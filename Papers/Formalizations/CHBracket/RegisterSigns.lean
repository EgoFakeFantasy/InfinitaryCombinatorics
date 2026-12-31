import Formalizations.CHBracket.RegisterLabels
import Formalizations.CHBracket.PoolOptions
import Formalizations.CHBracket.TestingExtensions

/-!
# Compatibility and seed restrictions for the two sign tables

A sign is read from an ordinary row. A seed row records one
chosen condition, so every compatible sign occurs in its family.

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
open Cuts.Reading
variable {H₃ 𝒜 𝒝 𝒞 I O r₃ s₃ n₃ y₃ w₃ q₃ j₃ z₃ : S.Domain}

namespace Register
variable (v₀ : TestTree τ g₀ H p K T E D R J a b)
variable (reg : Register τ w X E T D R J I Z₀ O F G)
include v₀ reg

theorem separated : Pool.Separated X E τ.Q π.R Z₀ F G := by
  rintro r hr t ht ⟨s,hs,⟨q,_,rq,sq⟩,v,_,tv,sv⟩ c hc f g
  obtain ⟨n,x,m,u⟩ := (reg.yes hr hc).mp f
  obtain ⟨l,y,m',d'⟩ := (reg.no ht hc).mp g
  exact v₀.compatible ((reg.row m).mp rq) ((reg.row m').mp tv) m.2.2.1 m'.2.2.1 hs sq sv u d'

theorem restrict_seed (h : Seed τ w T D R J p U q)
    (one : ∀ v, Rd_entry_d r v Z₀ → v = q) : Pool.Restriction X E τ.Q π.R Z₀ F G r U := by
  rintro t ht ⟨s,hs,⟨v,_,rv,sv⟩,u,_,tu,su⟩ c hc f
  obtain rfl := one v rv
  rcases f with f|g
  · obtain ⟨n,x,m,t',d',_⟩ := (reg.yes ht hc).mp f
    exact v₀.uses h ((reg.row m).mp tu) hs sv su _ _ d'
  obtain ⟨n,x,m,t',d',_⟩ := (reg.no ht hc).mp g
  exact v₀.uses h ((reg.row m).mp tu) hs sv su _ _ d'

theorem preliminary (h : Seed τ w T D R J p U q) :
    Pool.Preliminary_d (S := S) X τ.Q π.R Z₀ O q := by
  intro u hu r hr rq
  obtain ⟨n,hn,l⟩ : ∃ n, S.mem n w ∧ (S.mem u w → u = n) := by
    by_cases m : S.mem u w
    · exact ⟨u,m,fun _ => rfl⟩
    obtain ⟨o,_,ho⟩ := v₀.tree.omega.1.1
    exact ⟨o,ho,fun e => (m e).elim⟩
  obtain ⟨s,hs,sr,m,x,v,nm,d',_,e,sv⟩ := h.2.2 _ hn r hr rq
  obtain ⟨hm,sx,hv⟩ := v₀.point e
  obtain ⟨t,ht,k'⟩ := reg.name _ hm _ sx d'
  exact ⟨s,hs,sr,t,ht,(reg.answer hu ht).mpr ⟨m,x,k',fun a' => (l a').symm ▸ nm⟩,
    v,hv,(reg.row k').mpr e,sv⟩

end Register
end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
