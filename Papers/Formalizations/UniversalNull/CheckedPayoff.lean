import Formalizations.UniversalNull.StateCode
import Formalizations.UniversalNull.CheckedPrice

/-! The payoff code of a state remains a payoff code in a larger model, on its checked domain. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth

theoremₛ law_charge (law : PayLaw_d pairs w A R o L G t) :
    ∃ f, Charge_d pairs w A R o f ∧ StateCode_d pairs t f w A := by
  obtainₛ P,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ f,ff,read := ⟪x ∈ A ↦ r ∈ P | payoff_sat_l(w,t,x,r)⟫ using pairs
  case total => exact law.1
  case unique => exact fun _ _ _ _ h g => unique_payoff Z h g
  case bound => exact fun _ _ _ h => (space _).mpr h.1.1
  refine ⟨f,⟨⟨P,space,ff⟩,?_,?_⟩,fun x hx r =>
    ⟨fun h => (read _ _).mpr ⟨hx,h⟩,fun h => ((read _ _).mp h).2⟩⟩
  · intro x r xr
    obtain ⟨hx,p⟩ := (read _ _).mp xr
    have ends := law.2.1 x hx r p
    exact ⟨p.1,ends.1,ends.2.1⟩
  intro x y a r s u xr ys au m j
  obtain ⟨hx,p⟩ := (read _ _).mp xr
  obtain ⟨hy,q⟩ := (read _ _).mp ys
  exact law.2.2 x hx y hy a r s u m j p q ((read _ _).mp au).2

include inj full hw in
theoremₛ checked_payoff (pay : Payoff_d pairs w t x r) :
    Payoff_d target (ι w) (ι t) (ι x) (ι r) := by
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  refine ⟨transfer_real Z Z' ι inj full hw nat pay.1,?_⟩
  intro n hn k hk
  obtain ⟨i,hi,rfl⟩ := (full _ _).mp hn
  obtain ⟨j,hj,rfl⟩ := (full _ _).mp hk
  obtain ⟨a,d,id,ad⟩ := label_exists Z x i j
  have lab : Pricing.Label_d N₁ (ι a) (ι x) (ι i) (ι j) := ⟨ι d,image_kpair_l ι full id,image_kpair_l ι full ad⟩
  rw [← edge _ _ _,pay.2 _ hi _ hj]
  constructor
  · rintro ⟨b,hb,key⟩
    exact ⟨_,(im).mpr (label_unique Z key ⟨d,id,ad⟩ ▸ hb),lab⟩
  rintro ⟨b,hb,key⟩
  exact ⟨a,(im).mp (label_unique Z' key lab ▸ hb),d,id,ad⟩

include inj full hw in
theoremₛ checked_pay_law (law : PayLaw_d pairs w A R o L G t)
    {z' : N₁.Domain} (em : ∀ a, ¬ N₁.mem a z') (Γ : N₁.Domain) :
    PayLaw_d target (ι w) (ι A) (ι R) (ι o) z' Γ (ι t) := by
  obtain_dep ⟨f,pf,code⟩ := law_charge Z law
  apply charge_law Z' (transfer_charge Z Z' ι inj full hw pf) _ em Γ
  intro x hx u
  obtain ⟨y,hy,rfl⟩ := (full _ _).mp hx
  obtain ⟨r,p⟩ := law.1 _ hy
  have ip := checked_payoff Z hw Z' ι inj full p
  have eq := (edge _ _ _).mp ((code _ hy _).mp p)
  obtain_dep ⟨P,_,f₀⟩ := pf.1
  have ff : N₁.IsSetFunctionFromTo target (ι f) (ι A) (ι P) := image_function_l ι inj full f₀
  exact ⟨fun h => unique_payoff Z' ip h ▸ eq,fun h => ff.1.2 _ _ _ eq h ▸ ip⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
