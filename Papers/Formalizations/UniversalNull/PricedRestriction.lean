import Formalizations.UniversalNull.AssembleRates
import Formalizations.UniversalNull.RatePullback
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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
open Samples
local_alias "im" => image_member_l e inj full
include inj full

include hw in
theoremₛ priced_restriction (oc : Cond_order_d M C S C) (rate : Rating_d pairs w C S H)
    {F' I' : N₁.Domain} (ff : N₁.IsSetFunctionFromTo target F' (e C) Q')
    (mon : ∀ p q x y, Entry_d N₁ p x F' → Entry_d N₁ q y F' →
      Entry_d N₁ p q (e S) → Entry_d N₁ x y R')
    (cmp : ∀ p q x y, Entry_d N₁ p x F' → Entry_d N₁ q y F' →
      Cmp_d N₁ Q' R' Q' x y → Cmp_d N₁ (e C) (e S) (e C) p q)
    (read : ∀ p x, Entry_d N₁ p x F' ↔ N₁.mem p (e C) ∧ Entry_d N₁ p x I') :
    RatesFrom_d target (e w) Q' R' I' (e H) ∧
      ∀ p, N₁.mem p (e C) ↔ ∃ r, Entry_d N₁ p r (e H) := by
  have ord := image_cond_order_l kp Z'.1 e inj full oc
  obtain_dep ⟨K,new,agree⟩ := larger_rating Z hw Z' e inj full oc rate
  have dom p : N₁.mem p (e C) ↔ ∃ r, Entry_d N₁ p r (e H) := by
    constructor
    · intro hp
      obtain_dep ⟨q,hq,rfl⟩ := (full _ _).mp hp
      obtain_dep ⟨s,qs⟩ := rating_total Z oc rate hq
      exact ⟨e s,(edge _ _ _).mp qs⟩
    rintro ⟨r,pr⟩
    obtain_dep ⟨q,s,qs,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full pr
    exact (im).mpr (rated_input Z rate qs)
  have val : UnitTable Z w H := fun _ _ => rating_real Z rate
  refine ⟨⟨transfer_table Z Z' e inj full hw val,e C,e S,K,F',ord,new,ff,mon,cmp,?_⟩,dom⟩
  intro p x r px pr
  have hp := (dom _).mpr ⟨r,pr⟩
  obtain_dep ⟨s,ps⟩ := rating_total Z' ord new hp
  refine ⟨(read _ _).mpr ⟨hp,px⟩,s,ps,?_⟩
  obtain_dep ⟨q,t,qt,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full pr
  exact agree _ _ _ qt ps

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
