import Formalizations.UniversalNull.StageRefinement
import Formalizations.UniversalNull.MatrixCapture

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
open Forest RandomInput
variable {Γ Ω Λ Γ₀ Γ₁ : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
variable (hu : M.mem u D) (above : ∀ x y, ent x y J ↔ M.mem x u ∧ M.mem y u ∧ ent x y R)
    (gu : Generic_d M u J u Λ) (agrees : ∀ x, M.mem x u → (Ω x ↔ Λ x))
local_alias "Ult" => extension_l M zf B R B Ω
local_alias "New" => extension_l M zf u J u Λ
local_alias "Start" => extension_l M zf e V e Γ₀
local_alias "zl" => preserves_zfc_l (prep.sys.restricted_order Z hu above) Z gu
local_alias "zu" => preserves_zfc_l prep.sys.order Z gen

def Earlier (M : Structure.{u}) (R : M.Domain) (Λ : M.Domain → Prop) (p : M.Domain) :=
  ∃ x, Λ x ∧ Entry_d M x p R

include prep gen hu gu agrees in
theoremₛ obtained_earlier (hd : M.mem d D) (ud : ent u d S) (hp : M.mem p d) :
    Ω p ↔ Earlier M R Λ p := by
  obtain_dep ⟨q,gq⟩ := gu.inhabited
  have hq := (gu.proper _ gq).1
  constructor
  · intro gp
    obtain_dep ⟨r,gr,rp⟩ := prep.sys.refine_hit Z gen hu
      ⟨q,hq,(agrees _ hq).mpr gq⟩ hd ud hp gp
    exact ⟨r,(agrees _ gr.1).mp gr.2,rp⟩
  rintro ⟨r,gr,rp⟩
  exact gen.upward _ _ ((agrees _ (gu.proper _ gr).1).mpr gr) (prep.sys.inside _ hd _ hp).1 rp

include prep gen hu gu agrees in
theoremₛ obtained_row (hd : M.mem d D) (ud : ent u d S) (read : ReadsIndex_d M w B R H d i)
    (hn : M.mem n w) (low : Lower_d M B R B (fun p => RowBit_d M H i n p)) :
    (∃ p, M.mem p d ∧ Earlier M R Λ p ∧ RowBit_d M H i n p) ↔ ∃ p, Ω p ∧ RowBit_d M H i n p := by
  obtain_dep ⟨q,gq⟩ := gu.inhabited
  have hq := (gu.proper _ gq).1
  have hit := prep.sys.earlier_hit Z gen hu ⟨q,hq,(agrees _ hq).mpr gq⟩ hd ud
  rw [index_read Z prep gen hd hit read hn low]
  have law := fun p (hp : M.mem p d) => obtained_earlier Z prep gen hu gu agrees hd ud hp
  exact ⟨fun ⟨p,hp,gp,a⟩ => ⟨p,⟨hp,(law p hp).mpr gp⟩,a⟩,
    fun ⟨p,⟨hp,gp⟩,a⟩ => ⟨p,hp,(law p hp).mp gp,a⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
