import Formalizations.CHBracket.PoolCoherence
import Formalizations.CHBracket.ArrayWords
import Formalizations.CHBracket.SelectionBasis

/-!
# Coding histories and seed labels in the first uncountable ordinal

Reserve the extra depth ω for seeds. One injection then handles
the two types of labels, including the case when their data coincide.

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

structure Index (w X L I : S.Domain) : Prop where
  sub : S.MemberSubset w X
  history : ∀ n, S.mem n w → ∀ x, S.MemberSubset x n →
    ∃ r, S.mem r X ∧ ∃ z, KPair_d S z n x ∧ Rd_entry_d z r I
  seed : ∀ U, S.mem U L → ∃ r, S.mem r X ∧ ∃ z, KPair_d S z w U ∧ Rd_entry_d z r I
  inject : ∀ {z v r}, Rd_entry_d z r I → Rd_entry_d v r I → z = v
  bound : ∀ {z r}, Rd_entry_d z r I → S.mem r X

theorem index (Z : S.Models ZFC) (hw : S.IsOmega w)
    (hx : S.IsHartogsNumber (pairing Z) X w) (sz : S.CardinalLessOrEqual (pairing Z) L X) :
    ∃ I, Index (S := S) w X L I := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  have inf := (Pool.first Z hw hx).1
  obtain ⟨U,u,q⟩ := words Z hw
  obtain ⟨V,v⟩ := KP.exists_unionOfTwo kp' U L
  have sm := ZF.infinite_union_two_l (pairing Z) zf' hw inf (le_comp zf' q inf.2) sz v
  obtain ⟨W,f,t⟩ := Pool.insert_small Z hw inf inf.2 w
  obtain ⟨B,b⟩ := KP.kprod_exists_l kp' W V
  obtain ⟨I,k'⟩ := ZF.infinite_product_l (pairing Z) zf' hw inf f sm b
  have get n (hn : S.mem n W) x (h : S.mem x V) :
      ∃ r, S.mem r X ∧ ∃ z, KPair_d S z n x ∧ Rd_entry_d z r I := by
    obtain ⟨z,p'⟩ := (pairing Z).total n x
    obtain ⟨r,hr,e⟩ := k'.1.2.2 z ((b _).mpr ⟨_,hn,_,h,p'⟩)
    exact ⟨r,hr,z,p',e⟩
  have ww : S.CardinalLessOrEqual (pairing Z) w w :=
    ZF.exists_inclusionInjection zf' _ (fun _ m => m)
  have sub := hx.1.transitive.memberSubset ((hx.2 w (hw.isOrdinal kp')).mpr ww)
  exact ⟨I,sub,fun n hn x h => get _ ((t _).mpr (.inl hn)) _
    ((v _).mpr (.inl ((u _).mpr ⟨_,hn,h⟩))),
    fun _ h => get _ ((t _).mpr (.inr rfl)) _ ((v _).mpr (.inr h)),
    fun e e' => k'.2 _ _ _ e e', fun e => k'.1.output_mem_of_pairMember e⟩

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
