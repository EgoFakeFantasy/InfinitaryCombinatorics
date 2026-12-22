import Formalizations.UniversalNull.StateSquare
import Formalizations.UniversalNull.ChainAgreement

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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
local_alias "atD" => extension_l M zf D V D
local_alias "atC" => extension_l M zf C S C
variable (sec : Section_d pairs C S D V f L)
local_alias "Ω₀" => projected M D V f Ξ
local_alias "smallExt" => atD (projected M D V f Ξ)
local_alias "largeExt" => atC Ξ
variable (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)

def UnitName (b w t : M.Domain) : Prop :=
  ∀ Ω, ∀ g : Generic_d M D V D Ω, ∀ e : M.Domain → (atD Ω).Domain,
    (∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)) →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ H, Qval_d M D V D Ω t H → UnitTable (preserves_zfc_l od Z g) (e w) H

include hb top in
theoremₛ named_unit (nr : NamedRate_d M w D V b C S f t) : UnitName Z od b w t := by
  intro Ω gs e chk inj full H vh
  obtain_dep ⟨_,_,rate⟩ := name_at Z od gs hb top nr e chk inj full vh
  exact fun x r xr => rated_real (preserves_zfc_l od Z gs) rate xr

include hw pr hb top sec hc high in
theoremₛ mapped_unit (nt : Name_d M D t) (unit : UnitName Z od b w t) (tv : Nmap_d M L t v) :
    UnitName Z oc c w v := by
  intro Ξ g e ce ei all K vk
  obtain_dep ⟨x,gx⟩ := g.inhabited
  have gc := g.upward _ _ gx hc (high _ (g.proper _ gx).1)
  have gs := project_generic Z od pr g
  obtain_dep ⟨j,cj,ji,full,m,mi,mf,same,vals⟩ :=
    section_extension Z od oc pr hb top g sec gc e ce
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := projected M D V f Ξ) nt
  have jz := preserves_zfc_l od Z gs
  have hn := image_omega_kp_l j ji full zf (ZF.modelsKP (ZFC.models_zf_l jz)) hw
  rw [← same w,qval_unique_l vk (vals _ _ _ vh tv)]
  exact transfer_table jz (preserves_zfc_l oc Z g) m mi mf hn (unit _ gs j cj ji full _ vh)

include od oc pr hb top sec hc high in
theoremₛ mapped_agreement (ag : NamedAgreement_d M D V b t I u)
    (tv : Nmap_d M L t v) (us : Nmap_d M L u s) : AgreementView M zf C S c v I s := by
  intro Ξ g e ce _ _ K G vk vg
  obtain_dep ⟨x,gx⟩ := g.inhabited
  have gc := g.upward _ _ gx hc (high _ (g.proper _ gx).1)
  have gs := project_generic Z od pr g
  obtain_dep ⟨j,cj,ji,full,m,mi,mf,same,vals⟩ :=
    section_extension Z od oc pr hb top g sec gc e ce
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := projected M D V f Ξ) ag.1
  obtain_dep ⟨B,vb⟩ := name_value_l (R := V) (z := D) (U := projected M D V f Ξ) ag.2.1
  rw [← same I,qval_unique_l vk (vals _ _ _ vh tv),qval_unique_l vg (vals _ _ _ vb us)]
  exact transfer_agreement (preserves_zfc_l od Z gs) (preserves_zfc_l oc Z g) m mi mf
    (read_agreement Z od hb top ag _ gs j cj ji full _ _ vh vb)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
