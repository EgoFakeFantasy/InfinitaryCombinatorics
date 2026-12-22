import Formalizations.UniversalNull.AcrossSection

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

variable {δ₀ : M.Domain}
    {s' σ' : N₁.Domain} {t' τ' : N₂.Domain}

include Z Z₁ Z₂ ei ef ji jf inj all comm in
theoremₛ marginal_square
    (back : M.IsSetFunctionFromTo pairs δ₀ A C)
    (up : M.IsSetFunctionFromTo pairs δ B D)
    (square : ∀ x y, ent x y L → ∃ p q, ent x p δ₀ ∧ ent y q δ ∧ ent p q m)
    (ls : Composite_d N₁ (e δ₀) s' σ') (rs : Composite_d N₂ (ι δ) t' τ')
    (marg : Marginal_d N₂ (ι m) (j s') t') : Marginal_d N₂ (ι L) (j σ') τ' := by
  intro a d r s ad ar ds
  obtain_dep ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l kp Z₂.1 ι inj all ad
  obtain_dep ⟨p,q,xp,yq,pq⟩ := square _ _ xy
  rw [← comm] at ar
  obtain_dep ⟨v,u,vu,eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP (ZFC.models_zf_l Z₁)) Z₂.1 j ji jf ar
  obtain rfl := ji eq
  obtain_dep ⟨p',p₁,p₂⟩ := (ls _ _).mp vu
  obtain_dep ⟨q',q₁,q₂⟩ := (rs _ _).mp ds
  have ed' := image_entry_iff_l ι inj all (KP.exists_pair kp) Z₂.1
  obtain_dep ⟨x',a,xa,xx,rfl⟩ := image_entry_pull_l kp Z₁.1 e ei ef p₁
  obtain rfl := ei xx
  obtain rfl := back.1.2 _ _ _ xa xp
  obtain_dep ⟨y',b,yb,yy,rfl⟩ := image_entry_pull_l kp Z₂.1 ι inj all q₁
  obtain rfl := inj yy
  obtain rfl := up.1.2 _ _ _ yb yq
  have jp := (image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z₁))) Z₂.1 _ _ _).mp p₂
  rw [comm] at jp
  exact marg _ _ _ _ ((ed' _ _ _).mp pq) jp q₂

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
