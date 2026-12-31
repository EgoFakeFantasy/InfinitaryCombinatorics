import Formalizations.CHBracket.RegisterTerminal
import Formalizations.CHBracket.FrontOpen

/-!
# Density of terminal answers below a preliminary condition

The first-coordinate bound is chosen before reading the address.
An extension escapes the selected image and can then be placed under
a strictly longer legal image, so their words must diverge.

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

theorem density (h₃ : Heights.Control τ g₀ j H₃) (sq : Square (S := S) τ.Q π.R B V)
    (part : Partition_d (S := S) d B V H) (ju : Independent.Join_d (S := S) B V H W U)
    (ha : S.mem a W) (hb : S.mem b W) (sub : S.MemberSubset Y X) (cof : Cofinal τ w D R I Y)
    (pre : Pool.Preliminary_d (S := S) X τ.Q π.R Z₀ O q) (hq : S.mem q τ.Q)
    (hs : S.mem s τ.Q) (sq' : π.Le s q) :
    ∃ z, S.mem z τ.Q ∧ π.Le z s ∧ ∃ r, S.mem r Y ∧ τ.Test X E Z₀ F G r U z := by
  obtain ⟨l,hl,avoid⟩ := v₀.avoid_image h₃ hs
  obtain ⟨r,hr,n,x,ln,e⟩ := cof _ hl
  obtain ⟨u,i'⟩ := v₀.locate e.1 e.2.1
  obtain ⟨v,hv,vs,vu⟩ := avoid _ ln _ _ i'
  have hn := reg.sub _ e.1
  obtain ⟨z,hz,zv,t,ht,o',y,_,ty,zy⟩ := pre _ hn _ hv
    (π.trans (τ.has hv) (τ.has hs) (τ.has hq) vs sq')
  obtain ⟨m,x',f,nm⟩ := (reg.answer hn ht).mp o'
  exact ⟨z,hz,π.trans (τ.has hz) (τ.has hv) (τ.has hs) zv vs,r,hr,
    terminal v₀ reg sq part ju ha hb (sub _ hr) ht e f i' ((reg.row f).mp ty)
      (nm e.1) hz zy (vu _ (τ.has hz) zv)⟩

theorem request (h₃ : Heights.Control τ g₀ j H₃) (comb : π.Combines) (iv : g₀.Intervals)
    (sq : Square (S := S) τ.Q π.R B V) (part : Partition_d (S := S) d B V H)
    (ju : Independent.Join_d (S := S) B V H W U)
    (ha : S.mem a W) (hb : S.mem b W) (addr : Address τ X Z₀ O Y)
    (pre : Pool.Preliminary_d (S := S) X τ.Q π.R Z₀ O q) (hq : S.mem q τ.Q)
    (bud : g₀.Budget A) (back : g₀.BackOf τ.α A) :
    ∃ r, S.mem r Y ∧ τ.Meets g₀ q A (τ.Test X E Z₀ F G r U) := by
  obtain ⟨Y₀,sub,cof,dir⟩ := directed v₀ reg addr U
  obtain ⟨r,hr,l⟩ := τ.resolve v₀.tree.omega comb iv sq (sq.poset π.z) ju hq bud back dir
    (fun _ ms => density v₀ reg h₃ sq part ju ha hb (fun _ m => addr.1 _ (sub _ m)) cof pre hq ms)
  exact ⟨r,sub _ hr,l⟩

end Register
end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
