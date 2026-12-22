import Formalizations.UniversalNull.AlignedIntegrals
import Formalizations.UniversalNull.CheckedExpectation
import Formalizations.UniversalNull.PanelSwap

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

include Z Z₁ Z₂ ei ef ji jf inj all comm nat nat₂ cs ct marg left right al in
theoremₛ across_section
    (cuts : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w K₃ H₀ o X₀ x n V)
    {a : N₁.Domain} {b' : N₂.Domain}
    (xy : ent x y h) (xa : Entry_d N₁ (e x) a f') (yb : Entry_d N₂ (ι y) b' g') :
    ValueEq_d N₂ (j a) b' := by
  have jc := transfer_charge Z₁ Z₂ j ji jf nat cs
  have jc' := jc
  rw [comm,comm,comm,comm] at jc'
  have im := (image_entry_iff_l ι inj all (KP.exists_pair kp) Z₂.1 _ _ _).mp xy
  have est := ((al _ _ jc' ct marg).1 _ _ _ im (section_expected Z₂ nat₂ right yb)).1
  have avail : ∀ n, N₁.mem n (e w) → ∃ V, DigitCuts_d (ip Z₁) (e w) (e K₃) (e H₀)
      (e o) (e X₀) (e x) n V := by
    intro n hn
    obtain ⟨n,hn₀,rfl⟩ := (ef _ _).mp hn
    obtain ⟨V,cv⟩ := cuts _ hn₀
    exact ⟨e V,checked_digit_cuts Z Z₁ e ei ef cv⟩
  apply checked_expectation Z₁ nat Z₂ j ji jf (show N₂.IsOmega (j (e w)) by rw [comm]; exact nat₂)
    cs (section_expected Z₁ nat left xa) avail jc
  · intro v r s vr vs
    obtain rfl := jc.1.choose_spec.2.1.2 _ _ _ vr vs
    exact same_digit_value Z₂ (jc.2.1 _ _ vr).1
  simp only [comm]
  exact est

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
