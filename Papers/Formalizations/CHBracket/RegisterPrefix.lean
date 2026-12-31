import Formalizations.CHBracket.RegisterSigns
import Formalizations.CHBracket.FrontNeighborhoods

/-!
# Monotonicity of requests along a coherent address

Passing to a longer compatible word shrinks its open set
and preserves every previously visible sign.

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

/-- The address may also contain seed labels. -/
def Address (τ : TailSystem π) (X Z O Y : S.Domain) :=
  S.MemberSubset Y X ∧
    (∀ r, S.mem r Y → ∀ t, S.mem t Y → Together_d (S := S) τ.Q π.R Z r t) ∧
    ∀ u, S.mem u X → ∃ r, S.mem r Y ∧ Rd_entry_d u r O

omit reg in
theorem located_unique (e : Located_d (S := S) T J n x q) (f : Located_d (S := S) T J n x r) :
    q = r := by
  obtain ⟨_,_,a',c'⟩ := e
  obtain ⟨_,_,b',d'⟩ := f
  obtain ⟨rfl,rfl⟩ := v₀.good.pruning.unique a' b'
  exact v₀.tree.only c' d'

theorem refines (hr : S.mem r X) (ht : S.mem t X)
    (e : Word τ w D R I r n x) (f : Word τ w D R I t m y)
    (nm : n = m ∨ S.mem n m) (u : Together_d (S := S) τ.Q π.R Z₀ r t) :
    (∀ q, S.mem q τ.Q → InOpen_d (S := S) τ.Q π.R Z₀ t q → InOpen_d (S := S) τ.Q π.R Z₀ r q) ∧
    (∀ c, S.mem c E → Rd_entry_d r c F → Rd_entry_d t c F) ∧
    (∀ c, S.mem c E → Rd_entry_d r c G → Rd_entry_d t c G) := by
  obtain ⟨s,hs,⟨q,hq,rq,sq⟩,v,hv,tv,sv⟩ := u
  obtain ⟨vq,g,h⟩ := v₀.extension ((reg.row e).mp rq) ((reg.row f).mp tv) nm hs sq sv
  refine ⟨?_,?_,?_⟩
  · rintro z hz ⟨v',_,tv',zv⟩
    obtain rfl := located_unique v₀ ((reg.row f).mp tv) ((reg.row f).mp tv')
    exact ⟨q,hq,rq,π.trans (τ.has hz) (τ.has hv) (τ.has hq) zv vq⟩
  · intro c hc k'
    obtain ⟨_,_,e',a'⟩ := (reg.yes hr hc).mp k'
    obtain ⟨rfl,rfl⟩ := reg.unique e e'
    exact (reg.yes ht hc).mpr ⟨_,_,f,g _ a'⟩
  intro c hc k'
  obtain ⟨_,_,e',a'⟩ := (reg.no hr hc).mp k'
  obtain ⟨rfl,rfl⟩ := reg.unique e e'
  exact (reg.no ht hc).mpr ⟨_,_,f,h _ a'⟩


theorem inherit_test (hr : S.mem r X) (ht : S.mem t X)
    (e : Word τ w D R I r n x) (f : Word τ w D R I t m y)
    (nm : n = m ∨ S.mem n m) (u : Together_d (S := S) τ.Q π.R Z₀ r t)
    (k' : τ.Test X E Z₀ F G r U s) : τ.Test X E Z₀ F G t U s := by
  obtain ⟨i,hi,b',d'⟩ := k'
  obtain ⟨o',l',r'⟩ := refines v₀ reg hr ht e f nm u
  refine ⟨i,hi,b',d'.imp (fun v _ h h' => v _ h (o' _ h h')) ?_⟩
  rintro ⟨z,hz,g⟩
  exact ⟨z,hz,g.imp (fun c' => ⟨l' _ hz c'.1,c'.2⟩) (fun c' => ⟨r' _ hz c'.1,c'.2⟩)⟩

end Register
end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
