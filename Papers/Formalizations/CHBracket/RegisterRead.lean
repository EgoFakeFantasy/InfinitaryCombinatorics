import Formalizations.CHBracket.RegisterTables
import Formalizations.CHBracket.RegisterPrefix

/-!
# Reading back ordinary and special rows

The underlying word or family is determined by the label.
Consequently the size of the graph is bounded by the label set.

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

namespace Tables
variable (v₀ : TestTree τ g₀ H p K T E D R J a b) (idx : Index (S := S) w X L I)
variable (tab : Tables τ w X E D R T J L I C Z₀ O F G)
include v₀ idx tab

theorem read : Register τ w X E T D R J I Z₀ O F G := by
  refine ⟨idx.sub,?_,fun u v => idx.unique u v,?_,?_,?_,?_⟩
  · intro n hn x sx e
    obtain ⟨r,hr,h⟩ := idx.history _ hn _ sx
    exact ⟨r,hr,hn,sx,e,h⟩
  · intro r n x u q
    refine (tab.rows.2 _ _).trans ⟨fun h => (idx.regular u).mp h.2.2,fun h => ?_⟩
    obtain ⟨_,_,l⟩ := u.2.2.2
    exact ⟨idx.bound l,(v₀.point h).2.2,(idx.regular u).mpr h⟩
  · exact fun hu hr => (tab.tickets.2 _ _).trans ⟨fun l => l.2.2,fun l => ⟨hu,hr,l⟩⟩
  · exact fun hr hc => (tab.yes.2 _ _).trans ⟨fun l => l.2.2,fun l => ⟨hr,hc,l⟩⟩
  exact fun hr hc => (tab.no.2 _ _).trans ⟨fun l => l.2.2,fun l => ⟨hr,hc,l⟩⟩

theorem small (fn : Fn0_d L Y C) : S.CardinalLessOrEqual (pairing π.z) Z₀ X := by
  refine small_rows π.z tab.rows.1 ?_
  intro r q s rq rs
  have f := ((tab.rows.2 _ _).mp rs).2.2
  rcases ((tab.rows.2 _ _).mp rq).2.2 with ⟨_,_,u,e⟩|⟨_,u,e⟩
  · exact Register.located_unique v₀ e ((idx.regular u).mp f)
  exact fixed π.z fn e ((idx.special u).mp f)

theorem seed (fn : Fn0_d L Y C) (ok : ∀ U q, Rd_entry_d U q C → Seed τ w T D R J p U q)
    (hu : S.mem U L) :
    ∃ q, S.mem q τ.Q ∧ π.Le q p ∧ Pool.Preliminary_d (S := S) X τ.Q π.R Z₀ O q ∧
      ∃ r, S.mem r X ∧ InOpen_d (S := S) τ.Q π.R Z₀ r q ∧
        Pool.Restriction X E τ.Q π.R Z₀ F G r U := by
  obtain ⟨r,hr,z,h,e⟩ := idx.seed _ hu
  have s : Special_d (S := S) w L I r U := ⟨hu,z,h,e⟩
  obtain ⟨q,_,f⟩ := fn.2.1 _ hu
  have i' := ok _ _ f
  have reg := read v₀ idx tab
  exact ⟨q,i'.1,i'.2.1,Register.preliminary v₀ reg i',r,hr,
    ⟨q,i'.1,(tab.rows.2 _ _).mpr ⟨hr,i'.1,(idx.special s).mpr f⟩,π.refl (τ.has i'.1)⟩,
    Register.restrict_seed v₀ reg i' fun _ l =>
      fixed π.z fn ((idx.special s).mp ((tab.rows.2 _ _).mp l).2.2) f⟩

end Tables
end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
