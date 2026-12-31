import Formalizations.UniversalNull.RateSheets
import Formalizations.UniversalNull.DirectedState

/-! A relation F of maps and evaluated rate names suffices. Several names may correspond to the same stage map. -/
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
open Forest Insertion Samples
open Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh

include hw in
theoremₛ assemble_rates (od : Cond_order_d M D V D)
    (ne : ∃ J H, ent J H F)
    (src : ∀ J H, ent J H F → RatesFrom_d pairs w D V J H)
    (dir : ∀ J H L K, ent J H F → ent L K F →
      ∃ U A, ent U A F ∧ SheetExtends_d M J H U A ∧ SheetExtends_d M L K U A)
    (dense : ∀ y, M.mem y D → ∃ J H p x r, ent J H F ∧ ent p x J ∧ ent p r H ∧ ent x y V) :
    ∃ K, Rating_d pairs w D V K ∧ ∀ J H, ent J H F → Agrees_d M H J K := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ Q,pr := ⟪D × P⟫ using pairs
  obtainₛ I,cut := ⟪G ∈ 𝒫(Q) | ∃ J H, entry_sat_l(J,H,F) ∧ rateSheet_sat_l(J,H,G)⟫
  have lift J H (jh : ent J H F) : ∃ G, M.mem G I ∧ RateSheet_d M J H G := by
    obtain_dep ⟨G,sub,law⟩ := make_sheet Z (src _ _ jh) space pr
    exact ⟨G,(cut _).mpr ⟨sub,J,H,jh,law⟩,law⟩
  have get G (gi : M.mem G I) := ((cut _).mp gi).2
  have real G (gi : M.mem G I) x r (xr : ent x r G) : UnitReal_d pairs w r := by
    obtain_dep ⟨J,H,jh,sheet⟩ := get _ gi
    obtain_dep ⟨p,_,pr⟩ := (sheet _ _).mp xr
    exact (src _ _ jh).1 _ _ pr
  have inh : ∃ G, M.mem G I := by
    obtain_dep ⟨J,H,jh⟩ := ne
    obtain_dep ⟨G,gi,_⟩ := lift _ _ jh
    exact ⟨G,gi⟩
  have upper G B (gi : M.mem G I) (bi : M.mem B I) :
      ∃ A, M.mem A I ∧ Continues_d M G A ∧ Continues_d M B A := by
    obtain_dep ⟨J,H,jh,one⟩ := get _ gi
    obtain_dep ⟨L,K,lk,two⟩ := get _ bi
    obtain_dep ⟨U,A,ua,inc₀,inc₁⟩ := dir _ _ _ _ jh lk
    obtain_dep ⟨T,ti,three⟩ := lift _ _ ua
    exact ⟨T,ti,sheet_continue inc₀ one three,sheet_continue inc₁ two three⟩
  have prices G (gi : M.mem G I) : CapturedRates_d pairs w D V G := by
    obtain_dep ⟨J,H,jh,one⟩ := get _ gi
    exact sheet_capture Z (src _ _ jh) one
  obtain_dep ⟨K,rate,keep⟩ := directed_state Z hw od real inh upper prices (by
    intro y hy
    obtain_dep ⟨J,H,p,x,r,jh,px,pr,xy⟩ := dense _ hy
    obtain_dep ⟨G,gi,sheet⟩ := lift _ _ jh
    exact ⟨G,gi,x,r,(sheet _ _).mpr ⟨p,px,pr⟩,xy⟩)
  refine ⟨K,rate,?_⟩
  intro J H jh p x r px pr
  obtain_dep ⟨G,gi,sheet⟩ := lift _ _ jh
  exact keep _ gi _ _ ((sheet _ _).mpr ⟨p,px,pr⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
