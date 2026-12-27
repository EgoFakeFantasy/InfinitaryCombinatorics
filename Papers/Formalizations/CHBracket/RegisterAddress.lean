import Formalizations.CHBracket.RegisterPrefix

/-!
# Ordinary answers form a directed set of terminal tests

Keep the ordinary labels of an address. They occur arbitrarily deep.
A pair of terminal tests is refined by the one with the longer history.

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

def Cofinal (τ : TailSystem π) (w D R I Y : S.Domain) :=
  ∀ l, S.mem l w → ∃ r, S.mem r Y ∧ ∃ n x, S.mem l n ∧ Word τ w D R I r n x

theorem directed (h : Address τ X Z₀ O Y) (U : S.Domain) :
    ∃ Y₀, S.MemberSubset Y₀ Y ∧ Cofinal τ w D R I Y₀ ∧
      τ.DirectedTests X E Z₀ F G Y₀ U := by
  have zf' := ZFC.models_zf_l π.z
  let α := τ.α
  obtainₛ Y₀,m := ⟪r ∈ Y | ∃ n x, registerWord_sat_l(w,α,D,R,I,r,n,x)⟫
  have cof : Cofinal τ w D R I Y₀ := by
    intro l hl
    obtain ⟨r,hr,t⟩ := h.2.2 l (reg.sub _ hl)
    obtain ⟨n,x,e,k'⟩ := (reg.answer (reg.sub _ hl) (h.1 _ hr)).mp t
    exact ⟨_,(m _).mpr ⟨hr,_,_,e⟩,_,_,k' hl,e⟩
  obtain ⟨_,_,ho⟩ := v₀.tree.omega.1.1
  obtain ⟨r,hr,_⟩ := cof _ ho
  refine ⟨Y₀,fun _ u => ((m _).mp u).1,cof,⟨_,hr⟩,?_⟩
  intro s hs t ht
  obtain ⟨sy,n,x,e⟩ := (m _).mp hs
  obtain ⟨ty,l,y,f⟩ := (m _).mp ht
  rcases v₀.tree.ordinal.compare_eq_l π.z.1 e.1 f.1 with j'|j'|j'
  · exact ⟨t,ht,fun _ _ => Or.rec
      (inherit_test v₀ reg (h.1 _ sy) (h.1 _ ty) e f (.inl j') (h.2.1 _ sy _ ty)) id⟩
  · exact ⟨t,ht,fun _ _ => Or.rec
      (inherit_test v₀ reg (h.1 _ sy) (h.1 _ ty) e f (.inr j') (h.2.1 _ sy _ ty)) id⟩
  exact ⟨s,hs,fun _ _ => Or.rec id
    (inherit_test v₀ reg (h.1 _ ty) (h.1 _ sy) f e (.inr j') (h.2.1 _ ty _ sy))⟩

end Register
end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
