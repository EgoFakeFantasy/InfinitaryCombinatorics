import Formalizations.UniversalNull.CheckedSums
import Formalizations.UniversalNull.ChainAgreement
import Formalizations.UniversalNull.CheckBands
import Formalizations.UniversalNull.MeanComparison

/-! A bounded expectation is preserved by a full check map even if the representing panel is replaced in the extension. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (nat : N₀.IsOmega (ι w))
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj all
local_alias "mv" => move Z Z' ι inj all hw nat
include Z Z' inj all

variable (cost : Charge_d pairs w B S z σ) (est : Expected_d pairs w B S z σ T x r)
    {σ' s' : N₀.Domain}
include hw nat cost est

theoremₛ checked_estimate (cuts : DigitCuts_d pairs w B S z T x n.val V) :
    ∃ h, ∃ pr : Profile_d tar (ι w) ((mv) n).val h,
      Insertion.Composite_d N₀ (ι V) (ι σ) h ∧
      Near (digit (transfer_real Z Z' ι inj all hw nat est.1) ((mv) n) * ((mv) n))
        (total Z' pr ((mv) n) (fun _ h => h) ((mv) n).small)
        ((1+(1+(1+1)))*((mv) n)) := by
  obtain_dep ⟨h,pr,co⟩ := cut_profile Z hw n cuts cost
  refine ⟨ι h,checked_profile Z hw Z' ι inj all nat pr,
    transfer_composite Z Z' ι inj all (I := V) (J := σ) (L := h) co,?_⟩
  have approx := move_near Z Z' ι inj all hw nat (expected_estimate Z hw n cuts pr co est)
  rw [move_mul,checked_total Z hw n Z' ι inj all nat pr,move_add,move_add,move_add] at approx
  rw [moved_digit Z Z' ι inj all hw nat n (digit est.1 n)
    (transfer_real Z Z' ι inj all hw nat est.1) ((edge _ _ _).mp (digit_entry est.1 n))]
  rw [add_mul,add_mul,add_mul,one_mul]
  exact approx

theoremₛ checked_expectation
    (avail : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w B S z T x n V)
    (cost' : Charge_d tar (ι w) (ι B) (ι S) (ι z) σ')
    (agree : ∀ v a b, Entry_d N₀ v a (ι σ) → Entry_d N₀ v b σ' → ValueEq_d N₀ a b)
    (other : Expected_d tar (ι w) (ι B) (ι S) (ι z) σ' (ι T) (ι x) s') :
    ValueEq_d N₀ (ι r) s' := by
  apply compare_means Z' nat (transfer_real Z Z' ι inj all hw nat est.1) other.1
    (1+(1+(1+1))) (1+(1+(1+1)))
  intro m
  obtain_dep ⟨n,rfl⟩ := move_onto Z Z' ι inj all hw nat m
  obtain_dep ⟨V,cuts⟩ := avail _ n.mem
  have checked := checked_digit_cuts Z Z' ι inj all cuts
  obtain_dep ⟨g,p,cg,close⟩ := checked_estimate Z hw n Z' ι inj all nat cost est cuts
  obtain_dep ⟨f,q,cf⟩ := cut_profile Z' nat ((mv) n) checked cost'
  refine ⟨g,f,p,q,close,?_,?_⟩
  · simpa only [add_mul,one_mul] using expected_estimate Z' nat ((mv) n) checked q cf other
  intro i _ a b ia ib
  obtain_dep ⟨v,iv,va⟩ := (cg _ _).mp ia
  obtain_dep ⟨u,iu,ub⟩ := (cf _ _).mp ib
  obtain rfl := checked.1.1.2 _ _ _ iv iu
  exact agree _ _ _ va ub

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
