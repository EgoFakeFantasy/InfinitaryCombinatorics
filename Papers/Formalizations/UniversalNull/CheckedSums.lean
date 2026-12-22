import Formalizations.UniversalNull.ExpectedSections
import Formalizations.UniversalNull.CheckBands
import Formalizations.UniversalNull.CheckedMarks

/-! Transport the finite estimates by a full check embedding. Neither a new supremum nor maximality of the old trial filter is required. -/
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

theoremₛ checked_strip (strip : Strip_d (M := M) D f m X) :
    Strip_d (M := N₀) (ι D) (ι f) (ι m) (ι X) := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨a,ha,rfl⟩ := (all _ _).mp hx
    obtain_dep ⟨j,hj,r,k,jr,mk,i,ik,ji⟩ := (strip a).mp ha
    exact ⟨ι j,(im).mpr hj,ι r,ι k,(edge _ _ _).mp jr,(edge _ _ _).mp mk,
      ι i,(im).mpr ik,image_kpair_l ι all ji⟩
  rintro ⟨j,hj,r,k,jr,mk,i,ik,ji⟩
  obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all jr
  obtain_dep ⟨c,d,cd,e,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all mk
  obtain rfl := inj e
  obtain_dep ⟨i,hi,rfl⟩ := (all _ _).mp ik
  obtain_dep ⟨u,ui⟩ := (pairs).total a i
  have eq := (tar).unique ji (image_kpair_l ι all ui)
  exact eq.symm ▸ (im).mpr ((strip u).mpr ⟨a,(im).mp hj,b,d,ab,cd,i,hi,ui⟩)

include hw nat in
theoremₛ checked_profile (p : Profile_d pairs w J f) :
    Profile_d tar (ι w) (ι J) (ι f) := by
  intro v hv
  obtain_dep ⟨j,hj,rfl⟩ := (all _ _).mp hv
  obtain_dep ⟨r,jr,hr,one⟩ := p _ hj
  refine ⟨ι r,(edge _ _ _).mp jr,transfer_real Z Z' ι inj all hw nat hr,?_⟩
  intro s js
  obtain_dep ⟨a,b,ab,e,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all js
  obtain rfl := inj e
  exact congrArg ι (one _ ab)

include hw nat in
theoremₛ checked_total (p : Profile_d pairs w n.val f) :
    (mv) (total Z p n (fun _ h => h) n.small) =
      total Z' (checked_profile Z hw Z' ι inj all nat p) ((mv) n) (fun _ h => h) ((mv) n).small := by
  obtain_dep ⟨X,strip,sz⟩ := total_spec Z p n (fun _ h => h) n.small
  exact (Mesh.ext (total_eq Z' (checked_profile Z hw Z' ι inj all nat p) ((mv) n) (fun _ h => h)
    ((mv) n).small ⟨ι X,checked_strip Z Z' ι inj all strip,move_card Z Z' ι inj all hw nat sz⟩)).symm

theoremₛ checked_digit_cuts (cuts : DigitCuts_d pairs w B S z T x m V) :
    DigitCuts_d tar (ι w) (ι B) (ι S) (ι z) (ι T) (ι x) (ι m) (ι V) := by
  refine ⟨image_function_l ι inj all cuts.1,?_⟩
  intro i v iv k hk Y hy mark
  obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all iv
  obtain_dep ⟨l,hl,rfl⟩ := (all _ _).mp hk
  obtain_dep ⟨W,wm,rfl⟩ := (checked_mark Z Z' ι inj all).mp mark
  obtain ⟨yes,no⟩ := cuts.2 _ _ ab _ hl _ ((im).mp hy) wm
  exact ⟨fun h => (edge _ _ _).mp (yes ((im).mp h)),fun h =>
    Birth.checked_meet Z Z' ι inj all (no fun e => h ((im).mpr e))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
