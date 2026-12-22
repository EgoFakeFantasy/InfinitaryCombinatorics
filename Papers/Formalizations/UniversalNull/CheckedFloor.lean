import Formalizations.UniversalNull.FloorPrice

/-! A lower bound encoded by old marks pays for arbitrary new charges on the checked algebra. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Average Samples.Mesh Birth
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N₀.mem y (ι x) ↔ ∃ a, M.mem a x ∧ ι a = y)
local_alias "im" => image_member_l ι inj all
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))

include Z Z' inj all in
theoremₛ checked_floor (floor : MarkFloor_d M w T x Y) :
    MarkFloor_d N₀ (ι w) (ι T) (ι x) (ι Y) := by
  obtain_dep ⟨n,hn,test⟩ := floor
  refine ⟨ι n,(im).mpr hn,?_⟩
  rintro k' hk Y' mk ⟨p,py,pw⟩
  obtain_dep ⟨k,kh,rfl⟩ := (all _ _).mp hk
  obtain_dep ⟨W,wm,rfl⟩ := (checked_mark Z Z' ι inj all).mp mk
  obtain_dep ⟨q,qy,rfl⟩ := (all _ _).mp py
  obtain_dep ⟨i,hi⟩ := test _ kh _ wm ⟨q,qy,(im).mp pw⟩
  exact ⟨ι i,(im).mpr hi⟩

include Z Z' inj all in
theoremₛ checked_opens (reg : Forest.Regular_d M B R K H z) :
    OrderedOpens_d N₀ (ι H) (ι z) := by
  constructor
  · intro x hx
    obtain_dep ⟨p,hp,_⟩ := (all _ _).mp hx
    exact reg.2.1 _ hp
  intro X Y xy
  obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all xy
  intro p hp
  obtain_dep ⟨q,hq,rfl⟩ := (all _ _).mp hp
  exact (im).mpr (((reg.2.2 _ _).mp ab).2.2 _ hq)

include Z Z' inj all in
theoremₛ checked_floor_price {σ' f' : N₀.Domain} (nat : N₀.IsOmega (ι w))
    (base : Forest.Regular_d M B R K H z)
    (cost : Charge_d tar (ι w) (ι K) (ι H) (ι z) σ')
    (price : Charge_d tar (ι w) (ι D) (ι V) (ι z) f')
    (integral : SectionIntegral_d tar (ι w) (ι K) (ι H) (ι z) σ' (ι T) f')
    (floor : MarkFloor_d M w T x Y) (hx : M.mem x D)
    (paid : ChargeHit_d N₀ σ' (ι Y)) : ChargeHit_d N₀ f' (ι x) := by
  obtain_dep ⟨r,_,xr⟩ := price.1.choose_spec.2.2.2 _ ((im).mpr hx)
  exact ⟨r,xr,floor_price Z' nat (checked_opens Z Z' ι inj all base) cost integral
    (checked_floor Z Z' ι inj all floor) paid xr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
