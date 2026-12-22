import Formalizations.UniversalNull.BlendedPrice

/-! Equality of the threshold prices fixes the value of a bounded name. In particular, evaluating an average of charges obeys the tower identity. -/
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
variable (cuts : DigitCuts_d pairs w B S z T x n.val V)
    (pan : Panel_d pairs B S z J F)
    (col : Column_d pairs w J F T x f)
    (cost : Charge_d pairs w B S z σ)
    (paid : Profile_d pairs w n.val h)
    (read : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)

theoremₛ compare_profiles (lh : Profile_d pairs w n.val f) (rh : Profile_d pairs w n.val g)
    (same : ∀ i, M.mem i n.val → ∀ a b, ent i a f → ent i b g → ValueEq_d M a b) :
    Near (total Z lh n (fun _ h => h) n.small) (total Z rh n (fun _ h => h) n.small) n := by
  have close (i : M.Domain) (hi : M.mem i n.val) := close_digit (voter_real Z lh hi)
    (voter_real Z rh hi) (same i hi _ _ (voter_entry Z lh hi) (voter_entry Z rh hi)) n
  have a := total_transfer Z lh rh n 1 (fun _ h => h) n.small (fun i hi => (close i hi).1)
  have b := total_transfer Z rh lh n 1 (fun _ h => h) n.small (fun i hi => (close i hi).2)
  rw [size_self,mul_one] at a b
  exact ⟨a,b⟩

theoremₛ compare_means (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (c d : Mesh Z hw)
    (tests : ∀ n : Mesh Z hw, ∃ f g, ∃ lh : Profile_d pairs w n.val f, ∃ rh : Profile_d pairs w n.val g,
      Near (digit hr n * n) (total Z lh n (fun _ h => h) n.small) (c*n) ∧
      Near (digit hs n * n) (total Z rh n (fun _ h => h) n.small) (d*n) ∧
      ∀ i, M.mem i n.val → ∀ a b, ent i a f → ent i b g → ValueEq_d M a b) :
    ValueEq_d M r s := by
  apply from_near hr hs (c+1+d)
  intro n
  rcases n.nonneg.eq_or_lt with zero | pos
  · have a := le_antisymm (le_trans (digit_le hr n) zero.ge) (Mesh.nonneg _)
    have b := le_antisymm (le_trans (digit_le hs n) zero.ge) (Mesh.nonneg _)
    rw [a,b,Near,zero_add]
    exact ⟨Mesh.nonneg _,Mesh.nonneg _⟩
  obtain_dep ⟨f,g,lh,rh,h,k,same⟩ := tests n
  apply Near.cancel _ pos
  rw [add_mul,add_mul,one_mul]
  exact (h.trans (compare_profiles Z hw n lh rh same)).trans k.symm

include hw cost in
theoremₛ blend_tower (available : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w B S z T x n V)
    (left : Blended_d pairs w B S z σ T x r) (right : Expected_d pairs w B S z σ T x s) :
    ValueEq_d M r s := by
  apply compare_means Z hw left.1 right.1 (1+(1+(1+(1+(1+1)))+(1+1))) (1+(1+(1+1)))
  intro n
  obtain_dep ⟨V,cuts⟩ := available n.val n.mem
  obtain_dep ⟨h,pr,co⟩ := cut_profile Z hw n cuts cost
  refine ⟨h,h,pr,pr,blended_estimate Z hw n cuts pr co left,?_,?_⟩
  · simpa only [add_mul,one_mul] using expected_estimate Z hw n cuts pr co right
  intro i hi a b ia ib
  have ea : a = atVoter Z pr hi := (pr i hi).choose_spec.2.2 a ia
  have eb : b = atVoter Z pr hi := (pr i hi).choose_spec.2.2 b ib
  subst a b
  exact from_near (voter_real Z pr hi) (voter_real Z pr hi) (0 : Mesh Z hw)
    (fun m => Near.refl _)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
