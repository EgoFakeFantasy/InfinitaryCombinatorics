import Formalizations.UniversalNull.AcrossSection
import Formalizations.UniversalNull.ChangeMoments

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
open Forest Insertion RandomInput Samples Samples.Pricing Samples.Average Birth
open YesMetaZFC.SetTheory.InnerModel Samples.Disintegration
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable {N₁ : Structure.{u}} (Z₁ : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (ei : Function.Injective e) (ef : ∀ x y, N₁.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (j : N₁.Domain → N₂.Domain)
    (ji : Function.Injective j) (jf : ∀ a y, N₂.mem y (j a) ↔ ∃ x, N₁.mem x a ∧ j x = y)
    (ι : M.Domain → N₂.Domain) (inj : Function.Injective ι)
    (all : ∀ x y, N₂.mem y (ι x) ↔ ∃ a, M.mem a x ∧ ι a = y)
    (comm : ∀ x, j (e x) = ι x)

variable (nat : N₁.IsOmega (e w)) (nat₂ : N₂.IsOmega (ι w))
    {K₃ H₀ χ₀ χ h₀ : M.Domain}
    {σ' f' : N₁.Domain} {τ' g' : N₂.Domain}
    (cs : Charge_d (ip Z₁) (e w) (e K₃) (e H₀) (e o) σ')
    (ct : Charge_d (ip Z₂) (ι w) (ι K) (ι H) (ι z) τ')
    (marg : Marginal_d N₂ (ι L) (j σ') τ')
    (left : SectionIntegral_d (ip Z₁) (e w) (e K₃) (e H₀) (e o) σ' (e X₀) f')
    (right : SectionIntegral_d (ip Z₂) (ι w) (ι K) (ι H) (ι z) τ' (ι X₁) g')
    (al : AlignedIntegrals_d (ip Z₂) (ι w) (ι K₃) (ι H₀) (ι o) (ι K) (ι H) (ι z)
      (ι X₀) (ι X₁) (ι L) (ι h))
variable {h₁ : M.Domain}
    (cf : Charge_d (ip Z₁) (e w) (e K₀) (e E₀) (e o) f')
    (cg : Charge_d (ip Z₂) (ι w) (ι D) (ι V) (ι z) g')
    (hom : BooleanZF.Bh_d pairs K₀ E₀ o D V z h)
    (alg : BooleanZF.Cba_d pairs K₀ E₀ o)
    (cuts : ∀ x, M.mem x K₀ → ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w K₃ H₀ o X₀ x n V)
    (columns : ∀ a, M.mem a I → ∃ X Y, ent a X h₀ ∧ ent a Y h₁ ∧ ent X Y h)
    (change : ∀ x y, ent x y h → ∃ X Y, ent x X χ₀ ∧ ent y Y χ ∧ ent X Y h)

include Z Z₁ Z₂ ei ef ji jf inj all comm nat nat₂ cs ct marg left right al cf cg hom alg
    cuts columns change in
theoremₛ across_boxes (xy : ent x y h) (ai : M.mem a I) :
    ∃ r s, BoxCost_d (ip Z₁) (e K₀) (e E₀) (e h₀) (e χ₀) f' (e x) (e a) r ∧
      BoxCost_d (ip Z₂) (ι D) (ι V) (ι h₁) (ι χ) g' (ι y) (ι a) s ∧ ValueEq_d N₂ (j r) s := by
  obtain_dep ⟨X,Y,xX,yY,XY⟩ := change _ _ xy
  obtain_dep ⟨U,W,aU,aW,UW⟩ := columns _ ai
  obtain_dep ⟨d,meet⟩ := alg.meet _ _ (hom.function.input_mem_of_pairMember XY)
    (hom.function.input_mem_of_pairMember UW)
  obtain_dep ⟨v,hv,dv⟩ := hom.function.2.2 _ meet.1
  have meet' := hom.meet _ _ _ _ _ _ XY UW dv meet
  obtain_dep ⟨r,_,dr⟩ := cf.1.choose_spec.2.2.2 _ ((image_member_l e ei ef).mpr meet.1)
  obtain_dep ⟨s,_,vs⟩ := cg.1.choose_spec.2.2.2 _ ((image_member_l ι inj all).mpr hv)
  have ed := image_entry_iff_l e ei ef (KP.exists_pair kp) Z₁.1
  have ed' := image_entry_iff_l ι inj all (KP.exists_pair kp) Z₂.1
  exact ⟨r,s,⟨e X,e U,e d,(ed _ _ _).mp xX,(ed _ _ _).mp aU,checked_meet Z Z₁ e ei ef meet,dr⟩,
    ⟨ι Y,ι W,ι v,(ed' _ _ _).mp yY,(ed' _ _ _).mp aW,checked_meet Z Z₂ ι inj all meet',vs⟩,
    across_section Z Z₁ e ei ef Z₂ j ji jf ι inj all comm nat nat₂ cs ct marg left right al
      (cuts _ meet.1) dv dr vs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
