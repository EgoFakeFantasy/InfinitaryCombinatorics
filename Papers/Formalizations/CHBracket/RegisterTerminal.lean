import Formalizations.CHBracket.RegisterAddress
import Formalizations.CHBracket.TestingDivergence

/-!
# Turning a divergence into a terminal request

Opposite signs are recorded in the two tables. In the color case
the whole rectangle lies in the Boolean sum of the chosen colors.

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

omit v₀ in
theorem signed (hr : S.mem r X) (ht : S.mem t X)
    (e : Word τ w D R I r n x) (f : Word τ w D R I t m y)
    (u : Conflict (S := S) E τ.α D R n x m y) :
    Last.Opposite_d (S := S) E F G r t := by
  obtain ⟨c,hc,g⟩ := u
  refine ⟨c,hc,g.imp ?_ ?_⟩
  · exact fun z => ⟨(reg.yes hr hc).mpr ⟨_,_,e,z.1⟩,(reg.no ht hc).mpr ⟨_,_,f,z.2⟩⟩
  exact fun z => ⟨(reg.no hr hc).mpr ⟨_,_,e,z.1⟩,(reg.yes ht hc).mpr ⟨_,_,f,z.2⟩⟩

theorem rectangle (sq : Square (S := S) τ.Q π.R B V)
    (part : Partition_d (S := S) d B V H) (ju : Independent.Join_d (S := S) B V H W U)
    (e : Word τ w D R I r n x) (i' : Located_d (S := S) T J n x q)
    (hs : S.mem s τ.Q) (sv : π.Le s v) (h : Paint_d (S := S) H q v c) (hc : S.mem c W) :
    Rectangle_d (S := S) τ.Q π.R Z₀ r s U := by
  rintro u hu ⟨_,_,ru,l⟩ p' o'
  obtain rfl := located_unique v₀ i' ((reg.row e).mp ru)
  exact in_sum π.z sq part ju (downward π.z sq part h hu hs l sv) hc o'

theorem terminal (sq : Square (S := S) τ.Q π.R B V)
    (part : Partition_d (S := S) d B V H) (ju : Independent.Join_d (S := S) B V H W U)
    (ha : S.mem a W) (hb : S.mem b W) (hr : S.mem r X) (ht : S.mem t X)
    (e : Word τ w D R I r n x) (f : Word τ w D R I t m y)
    (i' : Located_d (S := S) T J n x q) (j' : Located_d (S := S) T J m y v)
    (nm : S.mem n m) (hs : S.mem s τ.Q) (sv : π.Le s v) (bad : ¬ π.Le s q) :
    τ.Test X E Z₀ F G r U s := by
  have ne : ¬ Trunc_d (S := S) n y x := fun h =>
    bad (π.trans (τ.has hs) (τ.has (v₀.point j').2.2) (τ.has (v₀.point i').2.2) sv
      (descends v₀.tree v₀.good.pruning i' j' (.inr nm) h))
  refine ⟨t,ht,⟨v,(v₀.point j').2.2,(reg.row f).mpr j',sv⟩,?_⟩
  rcases v₀.divergence sq part i' j' e.2.2.1 f.2.2.1 (.inr nm) ne with h|h|h
  · exact .inr (signed reg hr ht e f h)
  · exact .inl (rectangle v₀ reg sq part ju e i' hs sv h ha)
  exact .inl (rectangle v₀ reg sq part ju e i' hs sv h hb)

end Register
end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
