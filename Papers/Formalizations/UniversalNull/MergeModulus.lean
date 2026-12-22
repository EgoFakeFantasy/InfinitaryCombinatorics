import Formalizations.UniversalNull.BitMarkov

/-! A finite prefix of packed output is determined by uniformly bounded prefixes of both input coordinates. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
local_alias "plus" => M.IsOrdinalAddition pairs
variable {x₀ x₁ y₀ y₁ z₀ z₁ : M.Domain}

variable (M : Structure.{u}) in
set_predicate SourceBit_d / sourceBit_m (i k f g) bound in M :=
  ⟪entry_sat_l(i,k,f) ∨ entry_sat_l(i,k,g)⟫

variable (split : BitSplit_d pairs w f g)
include hw split

theoremₛ merge_bound (hn : M.mem n w) :
    ∃ m, M.mem m w ∧ ∀ k, M.mem k n →
      ∃ i, M.mem i m ∧ (ent i k f ∨ ent i k g) := by
  let ρ := ((Definable.nilEnv w).push g).push f
  let φ : BinarySchema 2 := {code := closedₛ[sourceBit_m_freeClosed] sourceBit_m}
  have spec k i : φ.denote ρ k i ↔ SourceBit_d M i k f g :=
    readₛ sourceBit_sat_l M Z.1 ((ρ.push k).push i)
  obtain_dep ⟨m,hm,bound⟩ := finite_threshold Z hw ⟨n,hn,refl Z n⟩ φ ρ (by
    intro k hk
    rcases split.2.2.2 k ((hw.isOrdinal kp).transitive n hn k hk) with ⟨i,ik⟩ | ⟨i,ik⟩
    · exact ⟨i,split.1.1.input_mem_of_pairMember ik,(spec k i).mpr (.inl ik)⟩
    exact ⟨i,split.2.1.1.input_mem_of_pairMember ik,(spec k i).mpr (.inr ik)⟩)
  refine ⟨m,hm,?_⟩
  intro k hk
  obtain_dep ⟨i,_,hi,src⟩ := bound k hk
  exact ⟨i,hi,(spec k i).mp src⟩

omit hw split in
theoremₛ merge_agreement (bound : ∀ k, M.mem k n →
    ∃ i, M.mem i m ∧ (ent i k f ∨ ent i k g))
    (ax : BitRead_d M w f z x) (ay : BitRead_d M w g z y)
    (bx : BitRead_d M w f t a) (by' : BitRead_d M w g t b)
    (xa : Agree_d M m x a) (yb : Agree_d M m y b) : Agree_d M n z t := by
  intro k hk
  obtain_dep ⟨i,hi,src⟩ := bound k hk
  rcases src with ik | ik
  · exact (ax.2 i k ik).trans ((xa i hi).trans (bx.2 i k ik).symm)
  exact (ay.2 i k ik).trans ((yb i hi).trans (by'.2 i k ik).symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
