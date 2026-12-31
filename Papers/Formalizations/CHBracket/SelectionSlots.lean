import Formalizations.CHBracket.SelectionSaturation
import Formalizations.CHBracket.ArrayReturns

/-!
# Fresh bits at a recurrent coordinate

At a coordinate used cofinally, a separate slot can be reserved
for each member of any internally countable index set.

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

theorem omega_into (Z : S.Models ZFC) (hw : S.IsOmega w) (inf : ¬ Finite_d (pairing Z) w X) :
    S.CardinalLessOrEqual (pairing Z) w X := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨l,m,e⟩ := ZFC.cardinal_rep_l (pairing Z) Z X
  have sub : S.MemberSubset w l := by
    rcases KP.ordinal_trichotomy_l kp' (hw.isOrdinal kp') m.1 with rfl|h|h
    · exact fun _ c => c
    · exact m.1.transitive _ h
    obtain ⟨f,b⟩ := Structure.Equinumerous.symm zf' (pairing Z) e
    exact (inf ⟨l,h,f,b.1⟩).elim
  obtain ⟨f,b⟩ := e
  exact le_comp zf' (ZF.exists_inclusionInjection zf' (pairing Z) sub) ⟨f,b.1⟩

theorem slots (Z : S.Models ZFC) (hw : S.IsOmega w)
    (rep : Returns_d (S := S) w K i) (small : S.CardinalLessOrEqual (pairing Z) J w) :
    ∃ U F, (∀ r, S.mem r U ↔ S.mem r w ∧ Rd_entry_d r i K) ∧
      S.IsSetInjectionFromTo (pairing Z) F J U := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtainₛ U,u := ⟪r ∈ w | rd_entry0_sat_l(r,i,K)⟫
  have b : ¬ Finite_d (pairing Z) w U := by
    intro f
    obtain ⟨r,hr,s⟩ := ZF.finite_nat_bound_l (pairing Z) zf' hw f (fun _ m => ((u _).mp m).1)
    obtain ⟨t,ht,rt,e⟩ := rep r hr
    exact KP.mem_irrefl_d kp' _ (((hw.isOrdinal kp').mem ht).transitive _ rt _
      (s _ ((u _).mpr ⟨ht,e⟩)))
  obtain ⟨F,g⟩ := le_comp zf' small (omega_into Z hw b)
  exact ⟨U,F,u,g⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
