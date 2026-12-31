import Formalizations.UniversalNull.BitImage
import Formalizations.UniversalNull.TraceEscape

/-! Collect one internal family of vertical open tests in the intermediate extension. The first random input supplies a small member at every internal scale. -/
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
open Forest Insertion
open RandomInput Prefix
variable (random : Full_d pairs w P D V)
    {M' : Structure.{u}} (Z' : M'.Models ZFC) (ι : M.Domain → M'.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, M'.mem y (ι x) ↔ ∃ t, M.mem t x ∧ ι t = y)
    (nat : M'.IsOmega (ι w)) {P' x' r' : M'.Domain} (py' : M'.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l M' Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l ι inj all
local_alias "traceAt" => fun K => InTree_d M' (ι w) (ι K) x'
variable {O' X' Y' C' I' V' U' y' z' : M'.Domain}
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "vert" => VerticalOpen_d M' (ι w) P' (ι P) (ι f) (ι g) (ι U) x' O'

variable (split : BitSplit_d pairs w f g)
    (pt : M'.mem x' P') (safe : EscapesTests Z ι w P x')
    (test : ∀ i, M.mem i w → ∃ U, M.mem U H ∧ Error_d pairs w P i U)
include hw py split Z' inj all nat py' pt safe test

theoremₛ small_section (hr : M.mem r w) :
    ∃ U O, M.mem U H ∧ VerticalOpen_d M' (ι w) P' (ι P) (ι f) (ι g) (ι U) x' O ∧
      Error_d tar (ι w) P' (ι r) O := by
  obtainₛ I,cut := ⟪B ∈ 𝒫(P) | ∃ U ∈ H, highSection_sat_l(w,P,f,g,U,r,B)⟫ using pairs
  obtain_dep ⟨B,hb,avoid⟩ := safe I (by
    intro k hk
    obtain_dep ⟨l,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs k ((hw.isOrdinal kp).mem hr)
    obtain_dep ⟨U,hu,err⟩ := test l (ZF.ordinalAddition_mem_omega zf pairs hw hk hr sum)
    obtain_dep ⟨B,high⟩ := high_section Z w P f g U r
    have small := section_markov Z hw py split hk hr sum err.2 high
    exact ⟨B,(cut _).mpr ⟨small.1.1,U,hu,high⟩,small⟩)
  obtain_dep ⟨_,U,hu,high⟩ := (cut B).mp hb
  obtain_dep ⟨O,vo⟩ := vertical_exists Z' (ι w) P' (ι P) (ι f) (ι g) (ι U) x'
  exact ⟨U,O,hu,vo,vertical_light Z hw py Z' ι inj all nat py' pt vo hr high avoid⟩

theoremₛ vertical_tests :
    ∃ J, (∀ r, M'.mem r (ι w) → ∃ O, M'.mem O J ∧ Error_d tar (ι w) P' r O) ∧
      ∀ O, M'.mem O J → ∃ U, M.mem U H ∧
        VerticalOpen_d M' (ι w) P' (ι P) (ι f) (ι g) (ι U) x' O := by
  let w' := ι w
  let Q' := ι P
  let f' := ι f
  let g' := ι g
  let H' := ι H
  obtainₛ J,cut := ⟪O ∈ 𝒫(P') | ∃ U ∈ H', verticalOpen_sat_l(w',P',Q',f',g',U,x',O)⟫
  refine ⟨J,?_,?_⟩
  · intro k hk
    obtain_dep ⟨r,hr,rfl⟩ := (all w k).mp hk
    obtain_dep ⟨U,O,hu,vo,err⟩ := small_section Z hw py Z' ι inj all nat py' split pt safe test hr
    exact ⟨O,(cut O).mpr ⟨err.1.1,ι U,(mem).mpr hu,vo⟩,err⟩
  intro O ho
  obtain_dep ⟨_,V,hv,vo⟩ := (cut O).mp ho
  obtain_dep ⟨U,hu,rfl⟩ := (all H V).mp hv
  exact ⟨U,hu,vo⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
